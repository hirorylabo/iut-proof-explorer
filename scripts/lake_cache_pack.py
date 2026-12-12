#!/usr/bin/env python3
"""Pack the local Lake outputs of the LANA dependencies and Iut, and publish them.

The archives use the object layout described in scripts/lake_cache_format.py and are read
by scripts/lake_cache_fetch.py (and by `scripts/lake_cache.sh restore` of pull request #6
from a file:// copy). Packing leaves out Lake's *.setup.json files, which hold the
absolute path of every import and are written again before Lean runs, and Finder's
.DS_Store files. In each *.trace it
replaces the build machine's checkout and home directory, which Lake keeps only as a log
of the command it ran and as captions of the inputs, with "<workspace>" and "<home>".
Lake compares the trace's input hash, which does not depend on those paths, so the
outputs stay up to date in any checkout; archive members carry no owner names either.

Pack only outputs whose build passed the gates (`./scripts/local_check.sh full` or
scripts/cloud_ci.sh), from a clean checkout of the commit that the record names.

Usage:
  lake_cache_pack.py pack OUTDIR      write manifest.json and the objects into OUTDIR
  lake_cache_pack.py publish OUTDIR   upload them to the GitHub release (gh), then
                                      remove objects that the new manifest no longer names

Environment: IUT_CACHE_REPO (default hirorylabo/iut-proof-explorer), IUT_CACHE_TAG
(default "lake-cache"), IUT_CACHE_ZSTD_LEVEL (default 17: on an M1, 26% of the input size
against 31% for level 3, at 15 MB/s per thread; level 19 saves 2% more at a third of the
speed).
"""

import concurrent.futures
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import threading
import time
import uuid

from lake_cache_format import (BLOCK, DEFAULT_REPO, DEFAULT_TAG, FORMAT, MANIFEST,
                               PART_BYTES, PARTS, check_record, deps_key, git_head, log,
                               objects, repo_root)

ZSTD_LEVEL = 17
# A 128 MiB window stays within the default limit of every zstd decoder (`tar --zstd`).
ZSTD_WINDOW_LOG = 27
WORKSPACE_TOKEN = "<workspace>"
HOME_TOKEN = "<home>"
RELEASE_TITLE = "Prebuilt Lake outputs (LANA dependencies and Iut)"
UPLOAD_JOBS = 8


def path_replacements(root):
    found = set()
    for old, new in ((str(Path(root).resolve()), WORKSPACE_TOKEN),
                     (str(Path.home().resolve()), HOME_TOKEN)):
        if len(old) > 1:
            found |= {(old, new), (json.dumps(old)[1:-1], new)}
    return sorted(found, key=lambda pair: -len(pair[0]))


def sanitize_trace(data, replacements):
    text = data.decode("utf-8")
    for old, new in replacements:
        text = text.replace(old, new)
    if any(old in text for old, _ in replacements):
        raise ValueError("a trace still names a local directory")
    return text.encode("utf-8")


def part_roots(root, part):
    """The build directories of a part, relative to the checkout."""
    if part == "iut":
        return [Path(".lake/build")] if (root / ".lake/build").is_dir() else []
    skip = {"mathlib"}
    pins = root / ".lake/packages/mathlib/lake-manifest.json"
    if pins.exists():
        skip |= {p["name"].strip("«»") for p in json.loads(pins.read_text())["packages"]}
    packages = root / ".lake/packages"
    names = sorted(os.listdir(packages)) if packages.is_dir() else []
    return [Path(".lake/packages", n, ".lake/build") for n in names
            if n not in skip and (packages / n / ".lake/build").is_dir()]


def excluded(name):
    """Lake's *.setup.json files, and Finder metadata (.DS_Store, AppleDouble ._*)."""
    return name.endswith(".setup.json") or name == ".DS_Store" or name.startswith("._")


def anonymous(info):
    info.uid = info.gid = 0
    info.uname = info.gname = ""
    return info


def add_file(tar, root, path, replacements):
    arcname = str(path.relative_to(root))
    if path.suffix != ".trace" or path.is_symlink():
        tar.add(str(path), arcname, recursive=False, filter=anonymous)
        return
    data = sanitize_trace(path.read_bytes(), replacements)
    info = anonymous(tar.gettarinfo(str(path), arcname))
    info.size = len(data)
    tar.addfile(info, io.BytesIO(data))


def write_tar(stream, root, roots, errors):
    replacements = path_replacements(root)
    try:
        with tarfile.open(fileobj=stream, mode="w|", format=tarfile.PAX_FORMAT) as tar:
            for rel in roots:
                for directory, dirs, files in os.walk(root / rel):
                    dirs.sort()
                    here = Path(directory)
                    tar.add(str(here), str(here.relative_to(root)), recursive=False,
                            filter=anonymous)
                    for name in sorted(files):
                        if not excluded(name):
                            add_file(tar, root, here / name, replacements)
    except BaseException as exc:  # a dying zstd shows up here as a broken pipe
        errors.append(exc)
    finally:
        stream.close()


def split_stream(stream, outdir, stem, part_bytes):
    """Cut a stream into objects of part_bytes, hashing each and the whole."""
    whole, hashes, size = hashlib.sha256(), [], 0
    while True:
        target = outdir / f"{stem}.tar.zst.{len(hashes):03d}"
        piece, written = hashlib.sha256(), 0
        with target.open("wb") as out:
            while written < part_bytes:
                block = stream.read(min(BLOCK, part_bytes - written))
                if not block:
                    break
                out.write(block)
                piece.update(block)
                whole.update(block)
                written += len(block)
        if not written:
            target.unlink()
            return whole.hexdigest(), hashes, size
        hashes.append(piece.hexdigest())
        size += written


def write_objects(root, roots, outdir, part, level, part_bytes):
    generation, errors = uuid.uuid4().hex, []
    zstd = subprocess.Popen(["zstd", "-q", "-T0", f"-{level}", f"--long={ZSTD_WINDOW_LOG}",
                             "-c"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    writer = threading.Thread(target=write_tar, daemon=True,
                              args=(zstd.stdin, root, roots, errors))
    writer.start()
    try:
        sha256, hashes, size = split_stream(zstd.stdout, outdir, f"{part}.{generation}",
                                            part_bytes)
    finally:
        zstd.stdout.close()
    writer.join()
    if zstd.wait() or errors or not size:
        raise OSError(f"{part}: packing failed: {errors[0] if errors else 'zstd error'}")
    return {"bytes": size, "sha256": sha256, "parts": len(hashes), "generation": generation,
            "part_bytes": part_bytes, "object_sha256": hashes}


def check_committed(root):
    """The record names HEAD, so the build inputs must not differ from it."""
    changed = subprocess.run(["git", "status", "--porcelain", "--", "*.lean", "lakefile.toml",
                              "lake-manifest.json", "lean-toolchain"], cwd=root, check=True,
                             stdout=subprocess.PIPE, text=True).stdout
    if changed.strip():
        raise ValueError("uncommitted changes to Lean sources or the Lake configuration:\n"
                         + changed)


def pack(root, outdir, parts=PARTS, level=ZSTD_LEVEL, part_bytes=PART_BYTES):
    check_committed(root)
    outdir.mkdir(parents=True, exist_ok=True)
    common = {"format": FORMAT, "commit": git_head(root), "key": deps_key(root),
              "toolchain": (root / "lean-toolchain").read_text().strip(),
              "saved": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}
    records = {}
    for part in parts:
        roots = part_roots(root, part)
        if not roots:
            log(f"{part}: no build outputs to pack")
            continue
        started = time.time()
        rec = write_objects(root, roots, outdir, part, level, part_bytes)
        records[part] = check_record(dict(common, **rec))
        log(f"{part}: {len(roots)} build directories, {rec['bytes']} bytes in "
            f"{rec['parts']} objects, sha256 {rec['sha256']}, {time.time() - started:.0f} s")
    manifest = {"version": FORMAT, "active": records, "garbage": {}}
    (outdir / MANIFEST).write_text(json.dumps(manifest, indent=1, sort_keys=True) + "\n")
    return records


def gh(*args, capture=False):
    result = subprocess.run(["gh", *args], check=True, text=True,
                            stdout=subprocess.PIPE if capture else None)
    return result.stdout if capture else None


def release_notes(records):
    lines = ["Prebuilt Lake outputs for `./scripts/local_check.sh setup`. Lake reuses an "
             "output only when the input hash in its trace matches the checkout; a "
             "restored `.olean` is not rechecked by the kernel.", "",
             "| Part | Commit | Toolchain | Bytes | SHA-256 |", "|---|---|---|---:|---|"]
    for part, rec in sorted(records.items()):
        lines.append(f"| {part} | `{rec['commit'][:12]}` | {rec['toolchain']} | "
                     f"{rec['bytes']} | `{rec['sha256']}` |")
    return "\n".join(lines) + "\n"


def publish(outdir, repo, tag):
    records = json.loads((outdir / MANIFEST).read_text())["active"]
    names = [name for part, rec in records.items() for name in objects(part, rec)]
    commit = next(iter(records.values()))["commit"]
    try:
        listing = gh("release", "view", tag, "-R", repo, "--json", "assets", capture=True)
        existing = [asset["name"] for asset in json.loads(listing)["assets"]]
    except subprocess.CalledProcessError:
        gh("release", "create", tag, "-R", repo, "--prerelease", "--target", commit,
           "--title", RELEASE_TITLE, "--notes", release_notes(records))
        existing = []
    new = [str(outdir / name) for name in names if name not in existing]
    # One gh process per object: like downloads, uploads are limited per connection.
    with concurrent.futures.ThreadPoolExecutor(max_workers=UPLOAD_JOBS) as pool:
        for future in [pool.submit(gh, "release", "upload", tag, "-R", repo, path)
                       for path in new]:
            future.result()
    # The manifest goes last: until it is replaced, readers still get the old objects.
    gh("release", "upload", tag, "-R", repo, "--clobber", str(outdir / MANIFEST))
    gh("release", "edit", tag, "-R", repo, "--notes", release_notes(records))
    for name in existing:
        if name not in names and name != MANIFEST:
            gh("release", "delete-asset", tag, name, "-R", repo, "-y")
    log(f"published {len(names)} objects to {repo}@{tag}")


def main(argv):
    if len(argv) != 2 or argv[0] not in ("pack", "publish"):
        print("usage: lake_cache_pack.py pack OUTDIR | publish OUTDIR", file=sys.stderr)
        return 2
    outdir = Path(argv[1]).resolve()
    if argv[0] == "pack":
        level = int(os.environ.get("IUT_CACHE_ZSTD_LEVEL") or ZSTD_LEVEL)
        pack(repo_root(), outdir, level=level)
    else:
        publish(outdir, os.environ.get("IUT_CACHE_REPO") or DEFAULT_REPO,
                os.environ.get("IUT_CACHE_TAG") or DEFAULT_TAG)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        log(f"failed: {error}")
        sys.exit(1)
