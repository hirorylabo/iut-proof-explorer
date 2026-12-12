"""Read and publish Lake archives through an OCI read/write PAR or a local directory."""

import contextlib
import fcntl
import filecmp
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from urllib.parse import unquote, urlsplit
import uuid


FORMAT = 2
PARTS = ("deps", "iut")
MANIFEST = "manifest.json"
SCRIPT = Path(__file__).with_name("lake_cache.sh").resolve()
# A single remote transfer times out well before a writer's lease can expire.
TRANSFER_TIMEOUT = 180
RETRY_WINDOW = 120
LEASE_SECONDS = 900


def log(message):
    print(f"lake_cache: {message}", flush=True)


class Missing(Exception):
    pass


class PreconditionFailed(OSError):
    pass


class OverBudget(Exception):
    pass


@contextlib.contextmanager
def directory_lock(path, exclusive):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX if exclusive else fcntl.LOCK_SH)
        yield
    finally:
        os.close(fd)


class Store:
    def __init__(self, url, prefix, temp):
        self.url = url.rstrip("/") + "/" + prefix
        self.temp = temp
        location = urlsplit(self.url)
        self.local = None
        self.stem = ""
        if location.scheme == "file":
            if location.netloc not in ("", "localhost") or location.query or location.fragment:
                raise ValueError("expected a local file:// directory")
            directory, self.stem = os.path.split(unquote(location.path))
            self.local = Path(directory)

    def lock(self, exclusive):
        if self.local is None:
            return contextlib.nullcontext()
        if exclusive:
            self.local.mkdir(parents=True, exist_ok=True)
        if not self.local.is_dir():
            return contextlib.nullcontext()
        return directory_lock(self.local, exclusive)

    def request(self, name, path, upload, condition=None):
        # Do not expose the PAR in errors or output. Use curl's normal proxy and TLS settings.
        headers = self.temp / "headers"
        args = ["curl", "--silent", "--show-error", "--location", "--connect-timeout", "20",
                "--max-time", str(TRANSFER_TIMEOUT), "--dump-header", str(headers),
                "--write-out", "%{http_code}"]
        if upload:
            args += ["--upload-file", str(path), "--output", os.devnull]
            if condition is not None:
                args += ["--header", condition]
        else:
            args += ["--output", str(path)]
        if not upload or name != MANIFEST:
            args += ["--retry", "3", "--retry-delay", "5", "--retry-max-time", str(RETRY_WINDOW)]
        result = subprocess.run([*args, self.url + name], stdout=subprocess.PIPE,
                                stderr=subprocess.DEVNULL, text=True)
        if result.returncode:
            raise OSError(f"{name}: curl exit {result.returncode}")
        if result.stdout == "404" and not upload:
            raise Missing(name)
        if result.stdout == "412":
            raise PreconditionFailed(f"{name}: HTTP 412")
        if not result.stdout.startswith("2"):
            raise OSError(f"{name}: HTTP {result.stdout}")
        tags = re.findall(r"^etag:[ \t]*(.+?)\s*$", headers.read_text(encoding="latin1"),
                          re.IGNORECASE | re.MULTILINE)
        return tags[-1] if tags else None

    def get(self, name, dest):
        if self.local is None:
            return self.request(name, dest, False)
        src = self.local / (self.stem + name)
        try:
            with src.open("rb") as reader, dest.open("wb") as writer:
                shutil.copyfileobj(reader, writer, 1024 * 1024)
        except FileNotFoundError:
            if not src.exists():
                raise Missing(name) from None
            raise

    def stored_bytes(self, name):
        # Retired chunks can only shrink. A successful cleanup leaves an empty
        # object. The normal PAR read also works if HEAD is unavailable.
        if self.local is not None:
            try:
                return (self.local / (self.stem + name)).stat().st_size
            except FileNotFoundError:
                return 0
        probe = self.temp / "retired-chunk"
        try:
            self.get(name, probe)
            return probe.stat().st_size
        except Missing:
            return 0
        finally:
            probe.unlink(missing_ok=True)

    def put(self, name, src, condition=None):
        if self.local is None:
            try:
                return self.request(name, src, True, condition)
            except PreconditionFailed:
                if name == MANIFEST or condition != "If-None-Match: *":
                    raise
                # The first PUT may have succeeded but lost its reply. A retired
                # generation instead has an empty tombstone and must stay empty.
                existing = self.temp / "confirm-chunk"
                self.get(name, existing)
                if not filecmp.cmp(src, existing, shallow=False):
                    raise
                return
        dest = self.local / (self.stem + name)
        if name != MANIFEST:
            with src.open("rb") as reader, dest.open("xb" if condition else "wb") as writer:
                shutil.copyfileobj(reader, writer, 1024 * 1024)
            return
        # Readers must see a whole old or new manifest, including on a write error.
        with tempfile.NamedTemporaryFile(dir=self.local, delete=False) as writer:
            temp = Path(writer.name)
            try:
                writer.write(src.read_bytes())
                writer.flush()
                os.fsync(writer.fileno())
                os.replace(temp, dest)
            finally:
                temp.unlink(missing_ok=True)


def read_meta(path):
    record = dict(line.split("=", 1) for line in path.read_text().splitlines())
    record["bytes"] = int(record["bytes"])
    record["parts"] = int(record["parts"])
    record["format"] = int(record.get("format", 1))
    check_record(record)
    return record


def check_record(rec):
    if (not re.fullmatch("[0-9a-f]{64}", rec["sha256"]) or rec["bytes"] <= 0
            or not 1 <= rec["parts"] <= 1000 or not rec["key"]
            or not rec["commit"] or not rec["saved"]):
        raise ValueError("invalid archive metadata")
    if "generation" in rec and not re.fullmatch("[0-9a-f]{32}", rec["generation"]):
        raise ValueError("invalid generation")


def objects(part, rec):
    if part not in PARTS:
        raise ValueError("unknown archive")
    prefix = f"{part}.{rec['generation']}" if "generation" in rec else part
    return [f"{prefix}.tar.zst.{i:03d}" for i in range(rec["parts"])]


class Manifest:
    def __init__(self, store):
        self.store = store
        self.etag = None
        path = store.temp / "read-manifest"
        try:
            self.etag = store.get(MANIFEST, path)
        except Missing:
            active = {}
            for part in PARTS:
                try:
                    store.get(part + ".meta", path)
                except Missing:
                    continue
                active[part] = read_meta(path)
            self.data = {"version": FORMAT, "active": active, "garbage": {}}
        else:
            self.data = json.loads(path.read_text())
            if self.data["version"] != FORMAT:
                raise ValueError("unsupported cache manifest")
            for group in (self.data["active"], self.data["garbage"], self.data.get("retired", {})):
                for part, rec in group.items():
                    check_record(rec)
                    objects(part, rec)
            if store.local is None and not self.etag:
                raise OSError("manifest has no ETag; cannot conditionally update it")

    def write(self, **changes):
        state = dict(self.data, **changes)
        path = self.store.temp / "write-manifest"
        path.write_text(json.dumps(state, sort_keys=True) + "\n")
        cond = "If-Match: " + self.etag if self.etag else "If-None-Match: *"
        tag = self.store.put(MANIFEST, path, cond)
        if self.store.local is None and not tag:
            check = self.store.temp / "confirm-manifest"
            tag = self.store.get(MANIFEST, check)
            if not tag or check.read_bytes() != path.read_bytes():
                raise OSError("could not confirm the conditional manifest update")
        self.data, self.etag = state, tag


def deps_key():
    digest = hashlib.sha256(f"iut-lake-cache-format={FORMAT}\n".encode())
    for path in ("lean-toolchain", "lake-manifest.json"):
        digest.update(Path(path).read_bytes())
    return digest.hexdigest()


def save(store, parts):
    with store.lock(exclusive=True):
        manifest = Manifest(store)
        active = manifest.data["active"]
        garbage = manifest.data["garbage"]
        retired = manifest.data.get("retired", {})
        lease = manifest.data.get("writer")
        if store.local is None and lease and time.time() < lease["until"]:
            raise OSError("another writer holds this prefix; retry after its lease")
        selected = list(parts)
        dep = active.get("deps", {})
        if "deps" in selected and dep.get("generation") and dep["key"] == deps_key():
            selected.remove("deps")
            log(f"deps: kept existing generation ({dep['bytes']} bytes)")
        packed = store.temp / "out"
        if selected:
            subprocess.run([str(SCRIPT), "pack", str(packed)], check=True,
                           env=dict(os.environ, IUT_LAKE_CACHE_PARTS=" ".join(selected)))
        changed = {}
        for part in selected:
            meta = packed / (part + ".meta")
            if meta.exists():
                rec = read_meta(meta)
                old = active.get(part, {})
                if old.get("generation") and old["sha256"] == rec["sha256"] and old["key"] == rec["key"]:
                    log(f"{part}: kept identical archive")
                else:
                    changed[part] = dict(rec, generation=uuid.uuid4().hex)

        # Garbage is drained before uploading. A journal entry reserves the maximum size
        # of its generation even if a previous writer stopped halfway through the upload.
        used = sum(r["bytes"] for r in active.values())
        retired_bytes = sum(store.stored_bytes(name) for part, rec in retired.items()
                            for name in objects(part, rec))
        peak = used + max(retired_bytes + sum(r["bytes"] for r in garbage.values()),
                          sum(r["bytes"] for r in changed.values()))
        final = sum(r["bytes"] for r in dict(active, **changed).values())
        log(f"peak archive payload {peak} bytes; committed payload after save {final} bytes")
        budget = os.environ.get("IUT_LAKE_CACHE_BUDGET_BYTES")
        if budget and peak > int(budget):
            raise OverBudget(f"peak exceeds budget of {budget} bytes; nothing uploaded")
        if not changed and not garbage and not retired_bytes:
            return

        owner = uuid.uuid4().hex
        def claim(**changes):
            manifest.write(writer={"id": owner, "until": time.time() + LEASE_SECONDS}, **changes)

        def renew():
            margin = TRANSFER_TIMEOUT + RETRY_WINDOW + 30
            if store.local is None and time.time() + margin >= manifest.data["writer"]["until"]:
                claim()

        empty = store.temp / "empty"
        empty.touch()
        def reclaim(records, refresh_lease):
            for part, rec in records.items():
                for name in objects(part, rec):
                    if refresh_lease:
                        renew()
                    store.put(name, empty)

        claim()
        try:
            if retired_bytes:
                reclaim(retired, True)
            reclaim(garbage, True)
            # Readers consult active only. The journal tracks every new chunk before any PUT.
            claim(garbage=changed, retired={})
            for part, rec in changed.items():
                for i, name in enumerate(objects(part, rec)):
                    renew()
                    store.put(name, packed / f"{part}.tar.zst.{i:03d}", "If-None-Match: *")
            replaced = {p: active[p] for p in changed if p in active}
            final_state = dict(active=dict(active, **changed), garbage={}, retired=replaced, writer=None)
            # Release the writer and publish all parts in the same final metadata PUT.
            # A lost reply can be distinguished from a failed commit by reading it back.
            try:
                manifest.write(**final_state)
            except OSError:
                confirmed = Manifest(store).data
                if any(confirmed.get(k) != value for k, value in final_state.items()):
                    raise
        except BaseException:
            # A lost reply may mean the server already advanced the manifest. The ETag
            # prevents this best-effort release from rolling it back.
            with contextlib.suppress(OSError, Missing):
                manifest.write(writer=None)
            raise
        for part, rec in changed.items():
            log(f"{part}: committed {rec['bytes']} bytes, sha256 {rec['sha256']}")
        # Retired names never become active again. Cleanup can overlap a newer
        # writer safely. Its outstanding bytes remain accounted for on every save.
        try:
            reclaim(replaced, False)
        except OSError as error:
            log(f"generation committed; retired data cleanup deferred: {error}")


def download(store, part, rec, stage):
    archive = store.temp / "download.tar.zst"
    chunk = store.temp / "chunk"
    digest = hashlib.sha256()
    with archive.open("wb") as out:
        for name in objects(part, rec):
            store.get(name, chunk)
            with chunk.open("rb") as stream:
                while block := stream.read(1024 * 1024):
                    digest.update(block)
                    out.write(block)
    chunk.unlink()
    if archive.stat().st_size != rec["bytes"] or digest.hexdigest() != rec["sha256"]:
        raise ValueError(f"{part}: archive size or SHA-256 mismatch")
    # GNU tar reports a failing decompressor as well as file write failures.
    subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", str(stage)], check=True)
    archive.unlink()
    roots = build_roots(stage, part)
    if not roots:
        raise ValueError(f"{part}: archive contains no expected build directory")
    log(f"{part}: verified {rec['bytes']} bytes, sha256 {rec['sha256']}")
    return roots


def build_roots(parent, part):
    pattern = ".lake/build" if part == "iut" else ".lake/packages/*/.lake/build"
    return [path.relative_to(parent) for path in sorted(parent.glob(pattern)) if path.is_dir()]


def restore_backups(work):
    old = work / "old"
    for part in PARTS:
        for dest in build_roots(old, part):
            if not dest.exists():
                dest.parent.mkdir(parents=True, exist_ok=True)
                (old / dest).rename(dest)


def restore(store, parts, force):
    lake = Path(".lake")
    lake.mkdir(exist_ok=True)
    with directory_lock(lake, exclusive=True), store.lock(exclusive=False):
        work = lake / "lake-cache-restore.work"
        interrupted = work.exists()
        if interrupted:
            restore_backups(work)
            shutil.rmtree(work)
        if not force and not interrupted and (lake / "build/lib").is_dir():
            # An interrupted legacy extraction could already have created build/lib.
            check = subprocess.run(["lake", "build", "--no-build"], stdout=subprocess.DEVNULL,
                                   stderr=subprocess.DEVNULL)
            if check.returncode == 0:
                log("local build is up to date; skipping restore (use --force to overwrite)")
                return
        subprocess.run(["lake", "env", "true"], check=True)
        work.mkdir()
        try:
            for attempt in range(2):
                active = Manifest(store).data["active"]
                needed = {p: active[p] for p in parts if p in active}
                for p in parts:
                    if p not in needed:
                        log(f"{p}: cache miss")
                stage = work / "stage"
                stage.mkdir()
                roots = []
                try:
                    for part, rec in needed.items():
                        roots.extend(download(store, part, rec, stage))
                except (Missing, OSError, ValueError):
                    # A remote reader can overlap retirement of its generation. Read the
                    # new manifest once before reporting a miss or a damaged archive.
                    if attempt or Manifest(store).data["active"] == active:
                        raise
                    shutil.rmtree(stage)
                    continue
                break
            for dest in roots:
                dest.parent.mkdir(parents=True, exist_ok=True)
                if dest.exists():
                    backup = work / "old" / dest
                    backup.parent.mkdir(parents=True, exist_ok=True)
                    dest.rename(backup)
                (stage / dest).rename(dest)
            for part, rec in needed.items():
                log(f"{part}: sha256 matches; unpacked outputs of {rec['commit']} saved {rec['saved']}")
        except BaseException:
            # Keep an interruption marker so that a retry finishes all selected parts.
            # Each installed directory contains a complete build; a missing one can
            # be recovered from old even after an interruption between the two renames.
            restore_backups(work)
            if (work / "stage").is_dir():
                shutil.rmtree(work / "stage")
            raise
        shutil.rmtree(work)


def main():
    args = sys.argv[1:]
    if args == ["key"]:
        print(deps_key())
        return
    parts = (os.environ.get("IUT_LAKE_CACHE_PARTS") or "deps iut").split()
    if not parts or len(set(parts)) != len(parts) or any(p not in PARTS for p in parts):
        raise ValueError("expected 'deps', 'iut' or 'deps iut'")
    with tempfile.TemporaryDirectory(prefix="lake-cache-") as directory:
        store = Store(os.environ["IUT_LAKE_CACHE_URL"],
                      os.environ.get("IUT_LAKE_CACHE_PREFIX") or "lake/v1/", Path(directory))
        if args == ["save"]:
            save(store, parts)
        elif args in (["restore"], ["restore", "--force"]):
            restore(store, parts, "--force" in args)
        else:
            raise ValueError("expected save or restore [--force]")


if __name__ == "__main__":
    try:
        main()
    except OverBudget as error:
        log(str(error))
        sys.exit(3)
    except (KeyError, TypeError, ValueError, OSError, Missing, subprocess.SubprocessError) as error:
        log(str(error))
        sys.exit(1)
