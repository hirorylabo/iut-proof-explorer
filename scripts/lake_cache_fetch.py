#!/usr/bin/env python3
"""Download, verify and unpack prebuilt Lake outputs of the LANA dependencies and Iut.

`lake exe cache get` provides Mathlib; this provides the rest, in the object layout
described in scripts/lake_cache_format.py. Lake reuses an output only when the input hash
in its trace matches the checkout, so a stale archive costs build time, never
correctness. That hash does not depend on the operating system or on absolute paths: on
2026-12-06, Lake 4.32 on x86_64 Linux found all 12,390 jobs of an M1 build up to date.

Trust: a restored .olean is not rechecked by the kernel. Before a release, or before
writing that something is verified, run the gates without restored outputs.

Usage:
  lake_cache_fetch.py fetch STAGE     download the archives into STAGE, check SHA-256
  lake_cache_fetch.py install STAGE   unpack them into .lake (after `lake exe cache get`
                                      has cloned the dependencies)
  lake_cache_fetch.py info            print the source's records

Source: IUT_LAKE_CACHE_URL with IUT_LAKE_CACHE_PREFIX (default "lake/v1/"), the store of
scripts/lake_cache.sh: an https URL, which is never printed, or a file:// directory.
Otherwise the GitHub release IUT_CACHE_TAG (default "lake-cache") of IUT_CACHE_REPO
(default hirorylabo/iut-proof-explorer), through the gh CLI's login if there is one, so
that a private repository works. IUT_FETCH_JOBS sets the number of parallel range
requests (default 32). GitHub release downloads are limited per connection, not by the
line: from an M1 in Japan on 2026-12-06, one 213 MiB object came at 3.6 MiB/s over 16
connections, 6.4 over 32, 8.0 over 48 and 9.8 over 64 (a speed test reached 31 MB/s on
one connection). The default stays well below GitHub's limit of 100 concurrent requests.
"""

import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from urllib.parse import unquote, urlsplit

from lake_cache_format import (BLOCK, DEFAULT_REPO, DEFAULT_TAG, EXIT_NO_CACHE, MIB,
                               PART_BYTES, PARTS, Missing, deps_key, git_head,
                               load_records, log, objects, repo_root)

RECORDS = "records.json"
RANGE_BYTES = 8 * MIB
DEFAULT_JOBS = 32
DEFAULT_PREFIX = "lake/v1/"
RETRIES = 4
PROGRESS_SECONDS = 10


def curl(args, quiet=False):
    return ["curl", "--silent", "--location", "--connect-timeout", "20",
            *([] if quiet else ["--show-error"]), *args]


def stream_command(command, write, quiet=False):
    """Run a command, pass its standard output to write in blocks, check its status."""
    proc = subprocess.Popen(command, stdout=subprocess.PIPE,
                            stderr=subprocess.DEVNULL if quiet else None)
    try:
        while True:
            block = proc.stdout.read(BLOCK)
            if not block:
                break
            write(block)
    finally:
        proc.stdout.close()
        status = proc.wait()
    if status:
        raise OSError(f"curl exit {status}")


class FileSource:
    """A file:// directory in the layout of scripts/lake_cache.sh."""

    def __init__(self, directory, stem=""):
        self.directory, self.stem = Path(directory), stem

    def describe(self):
        return "file:// store (IUT_LAKE_CACHE_URL)"

    def read(self, name):
        try:
            return (self.directory / (self.stem + name)).read_bytes()
        except FileNotFoundError:
            raise Missing(name) from None

    def copy_range(self, name, start, end, write):
        with (self.directory / (self.stem + name)).open("rb") as stream:
            stream.seek(start)
            left = end - start + 1
            while left:
                block = stream.read(min(BLOCK, left))
                if not block:
                    raise OSError(f"{name}: shorter than recorded")
                write(block)
                left -= len(block)


class HttpSource:
    """An https store such as an OCI pre-authenticated request URL. The URL is a
    credential, so neither it nor curl's messages about it are printed."""

    def __init__(self, base, temp):
        self.base, self.temp = base, temp

    def describe(self):
        return "object store (IUT_LAKE_CACHE_URL)"

    def read(self, name):
        out = self.temp / "small"
        status = subprocess.run(curl(["--output", str(out), "--write-out", "%{http_code}",
                                      self.base + name], quiet=True),
                                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        if status.stdout == "404":
            raise Missing(name)
        if status.returncode or not status.stdout.startswith("2"):
            raise OSError(f"{name}: HTTP {status.stdout or 'error'}")
        return out.read_bytes()

    def copy_range(self, name, start, end, write):
        stream_command(curl(["--fail", "--range", f"{start}-{end}", self.base + name],
                            quiet=True), write, quiet=True)


def gh_token():
    try:
        out = subprocess.run(["gh", "auth", "token"], stdout=subprocess.PIPE,
                             stderr=subprocess.DEVNULL, text=True)
    except FileNotFoundError:
        return None
    return out.stdout.strip() if out.returncode == 0 and out.stdout.strip() else None


class ReleaseSource:
    """A GitHub release, through the API with the gh login (private repositories) or
    through the public download URLs. Every request asks GitHub for a fresh signed
    redirect, so a long download does not outlive its URL; curl does not send the
    Authorization header on to the redirect's host."""

    def __init__(self, repo, tag, temp):
        self.repo, self.tag, self.header = repo, tag, None
        token = gh_token()
        if token:
            self.header = temp / "github-header"
            descriptor = os.open(self.header, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            with os.fdopen(descriptor, "w") as stream:
                stream.write(f"Authorization: Bearer {token}\n")
        release = json.loads(self.api_get(f"repos/{repo}/releases/tags/{tag}"))
        self.assets = {asset["name"]: asset for asset in release.get("assets", [])}

    def describe(self):
        return f"GitHub release {self.repo}@{self.tag}"

    def auth(self):
        return ["--header", f"@{self.header}"] if self.header else []

    def api_get(self, path):
        """A GitHub API response. Only a 404 means that there is no such release."""
        with tempfile.NamedTemporaryFile(prefix="lake-cache-api.") as scratch:
            status = subprocess.run(
                curl([*self.auth(), "--header", "Accept: application/vnd.github+json",
                      "--output", scratch.name, "--write-out", "%{http_code}",
                      f"https://api.github.com/{path}"], quiet=True),
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
            if status.stdout == "404":
                raise Missing(f"{self.describe()} not found (private: run gh auth login)")
            if status.returncode or not status.stdout.startswith("2"):
                raise OSError(f"GitHub API: HTTP {status.stdout or 'error'} for {self.describe()}")
            return Path(scratch.name).read_bytes()

    def asset_args(self, name):
        asset = self.assets.get(name)
        if asset is None:
            raise Missing(name)
        if self.header:
            return [*self.auth(), "--header", "Accept: application/octet-stream", asset["url"]]
        return [asset["browser_download_url"]]

    def read(self, name):
        chunks = []
        stream_command(curl(["--fail", *self.asset_args(name)]), chunks.append)
        return b"".join(chunks)

    def copy_range(self, name, start, end, write):
        stream_command(curl(["--fail", "--range", f"{start}-{end}", *self.asset_args(name)]),
                       write)


def make_source(temp):
    url = os.environ.get("IUT_LAKE_CACHE_URL")
    if not url:
        return ReleaseSource(os.environ.get("IUT_CACHE_REPO") or DEFAULT_REPO,
                             os.environ.get("IUT_CACHE_TAG") or DEFAULT_TAG, temp)
    base = url.rstrip("/") + "/" + (os.environ.get("IUT_LAKE_CACHE_PREFIX") or DEFAULT_PREFIX)
    location = urlsplit(base)
    if location.scheme == "file":
        directory, stem = os.path.split(unquote(location.path))
        return FileSource(directory, stem)
    if location.scheme != "https":
        raise ValueError("IUT_LAKE_CACHE_URL must be an https or a file:// URL")
    return HttpSource(base, temp)


class Progress:
    def __init__(self, total):
        self.total, self.done, self.start, self.last = total, 0, time.time(), 0.0
        self.lock = threading.Lock()

    def add(self, count):
        with self.lock:
            self.done += count
            now = time.time()
            if now - self.last >= PROGRESS_SECONDS or self.done == self.total:
                self.last = now
                rate = self.done / max(now - self.start, 1e-6) / MIB
                log(f"fetched {self.done // MIB}/{self.total // MIB} MiB, {rate:.1f} MiB/s")


def plan_ranges(part, rec, range_bytes=RANGE_BYTES):
    """(object name, archive offset, first byte, last byte) of every range request."""
    part_bytes = rec.get("part_bytes", PART_BYTES)
    plan = []
    for index, name in enumerate(objects(part, rec)):
        base = index * part_bytes
        size = min(part_bytes, rec["bytes"] - base)
        for start in range(0, size, range_bytes):
            plan.append((name, base + start, start, min(start + range_bytes, size) - 1))
    return plan


def fetch_range(source, descriptor, task, progress):
    name, offset, start, end = task
    size, error = end - start + 1, None
    for attempt in range(RETRIES):
        written = [0]

        def write(block):
            # A server that ignores the range would otherwise overwrite the next ranges.
            if written[0] + len(block) > size:
                raise OSError("more bytes than requested; the range was ignored")
            os.pwrite(descriptor, block, offset + written[0])
            written[0] += len(block)

        try:
            source.copy_range(name, start, end, write)
            if written[0] == size:
                progress.add(written[0])
                return
            error = OSError(f"got {written[0]} of {size} bytes")
        except OSError as exc:
            error = exc
        time.sleep(2 ** attempt)
    raise OSError(f"{name} bytes {start}-{end}: {error}")


def verify(path, part, rec):
    """Check the archive's size and SHA-256, and those of its objects when recorded."""
    part_bytes = rec.get("part_bytes", PART_BYTES)
    whole, bad = hashlib.sha256(), []
    with path.open("rb") as stream:
        for index, expected in enumerate(rec.get("object_sha256") or [None] * rec["parts"]):
            piece, left = hashlib.sha256(), min(part_bytes, rec["bytes"] - index * part_bytes)
            while left:
                block = stream.read(min(BLOCK, left))
                if not block:
                    break
                piece.update(block)
                whole.update(block)
                left -= len(block)
            if expected and piece.hexdigest() != expected:
                bad.append(index)
    if path.stat().st_size != rec["bytes"] or whole.hexdigest() != rec["sha256"] or bad:
        raise ValueError(f"{part}: size or SHA-256 mismatch (objects {bad or 'unknown'})")
    log(f"{part}: {rec['bytes']} bytes, sha256 {rec['sha256']} verified")


def select_records(records, root):
    toolchain = (root / "lean-toolchain").read_text().strip()
    key, head = deps_key(root), git_head(root)
    chosen = {}
    for part, rec in records.items():
        if rec["toolchain"] != toolchain:
            log(f"{part}: built with {rec['toolchain']}, this checkout uses {toolchain}; skipped")
            continue
        if part == "deps" and rec["key"] != key:
            log("deps: the dependency pins differ from the cache; Lake rebuilds what changed")
        if rec["commit"] != head:
            log(f"{part}: outputs of {rec['commit'][:12]}; Lake rebuilds what changed since")
        chosen[part] = rec
    if not chosen:
        raise Missing("no archive matches this checkout's toolchain")
    return chosen


def download(source, records, stage, jobs, range_bytes):
    tasks, descriptors = [], {}
    for part, rec in records.items():
        path = stage / f"{part}.tar.zst"
        with path.open("wb") as stream:
            stream.truncate(rec["bytes"])
        descriptors[part] = os.open(path, os.O_WRONLY)
        tasks += [(part, task) for task in plan_ranges(part, rec, range_bytes)]
    progress = Progress(sum(rec["bytes"] for rec in records.values()))
    pool = concurrent.futures.ThreadPoolExecutor(max_workers=jobs)
    try:
        futures = [pool.submit(fetch_range, source, descriptors[part], task, progress)
                   for part, task in tasks]
        for future in concurrent.futures.as_completed(futures):
            future.result()
    finally:
        pool.shutdown(wait=True, cancel_futures=True)
        for descriptor in descriptors.values():
            os.close(descriptor)


def fetch(source, stage, root, jobs=DEFAULT_JOBS, range_bytes=RANGE_BYTES):
    started = time.time()
    records = select_records(load_records(source), root)
    stage.mkdir(parents=True, exist_ok=True)
    total = sum(rec["bytes"] for rec in records.values())
    log(f"downloading {total // MIB} MiB from {source.describe()} with {jobs} connections")
    download(source, records, stage, jobs, range_bytes)
    elapsed = time.time() - started
    for part, rec in records.items():
        verify(stage / f"{part}.tar.zst", part, rec)
    summary = {"source": source.describe(), "records": records, "bytes": total,
               "download_seconds": round(elapsed, 1), "connections": jobs}
    (stage / RECORDS).write_text(json.dumps(summary, indent=1, sort_keys=True) + "\n")
    log(f"fetched and verified {total // MIB} MiB in {elapsed:.0f} s "
        f"({total / max(elapsed, 1e-6) / MIB:.1f} MiB/s)")
    return summary


def build_roots(parent, part):
    pattern = ".lake/build" if part == "iut" else ".lake/packages/*/.lake/build"
    return [p.relative_to(parent) for p in sorted(parent.glob(pattern))
            if p.is_dir() and not p.is_symlink()]


def reject_links(tree):
    """Build outputs contain no symbolic links. One in an archive could make Lake write
    outside the checkout once the directory is moved into place, so refuse the archive."""
    for directory, dirs, files in os.walk(tree):
        for name in dirs + files:
            if os.path.islink(os.path.join(directory, name)):
                raise ValueError(f"the archive contains a symbolic link: {name}")


def unpack(archive, destination):
    decompress = subprocess.Popen(["zstd", "-q", "-d", "-c", str(archive)],
                                  stdout=subprocess.PIPE)
    extract = subprocess.Popen(["tar", "-x", "-f", "-", "-C", str(destination)],
                               stdin=decompress.stdout)
    decompress.stdout.close()
    return decompress, extract


def put_back(work, root):
    """Return the build directories that an interrupted install had moved aside."""
    old = work / "old"
    for part in PARTS:
        for rel in build_roots(old, part):
            if not (root / rel).exists():
                (old / rel).rename(root / rel)


def move_into_place(roots, unpacked, work, root):
    moved = 0
    for rel in roots:
        if not (root / rel).parent.parent.is_dir():
            log(f"{rel.parent.parent}: not in this checkout; skipped")
            continue
        if (root / rel).exists():
            (work / "old" / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).rename(work / "old" / rel)
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (unpacked / rel).rename(root / rel)
        moved += 1
    return moved


def install(stage, root):
    summary = json.loads((stage / RECORDS).read_text())
    work = root / ".lake" / "lake-cache-fetch.work"
    if work.exists():
        put_back(work, root)
        shutil.rmtree(work)
    unpacked = work / "unpacked"
    unpacked.mkdir(parents=True)
    procs = [unpack(stage / f"{part}.tar.zst", unpacked) for part in summary["records"]]
    statuses = [proc.wait() for pair in procs for proc in pair]
    if any(statuses):
        shutil.rmtree(work)
        raise OSError("zstd or tar failed while unpacking")
    try:
        reject_links(unpacked)
    except ValueError:
        shutil.rmtree(work)
        raise
    roots = [rel for part in summary["records"] for rel in build_roots(unpacked, part)]
    try:
        moved = move_into_place(roots, unpacked, work, root)
    except BaseException:
        put_back(work, root)
        raise
    shutil.rmtree(work)
    for part in summary["records"]:
        (stage / f"{part}.tar.zst").unlink()
    log(f"installed {moved} build directories")


def info(source, root):
    print(json.dumps({"source": source.describe(),
                      "records": select_records(load_records(source), root)},
                     indent=1, sort_keys=True))


def main(argv):
    usage = "usage: lake_cache_fetch.py fetch STAGE | install STAGE | info"
    if not argv or argv[0] not in ("fetch", "install", "info") or \
            len(argv) != (1 if argv[0] == "info" else 2):
        print(usage, file=sys.stderr)
        return 2
    root = repo_root()
    if argv[0] == "install":
        install(Path(argv[1]).resolve(), root)
        return 0
    jobs = int(os.environ.get("IUT_FETCH_JOBS") or DEFAULT_JOBS)
    with tempfile.TemporaryDirectory(prefix="lake-cache-fetch.") as temp:
        source = make_source(Path(temp))
        if argv[0] == "info":
            info(source, root)
        else:
            fetch(source, Path(argv[1]).resolve(), root, jobs=max(1, jobs))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Missing as error:
        log(f"no prebuilt outputs: {error}")
        sys.exit(EXIT_NO_CACHE)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        log(f"failed: {error}")
        sys.exit(1)
