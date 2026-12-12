"""Offline regression tests. Run with the project's pinned Lean and Lake on PATH."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
import lake_cache_store as cache


def run(*args, cwd=None, check=True, input=None, env=None):
    result = subprocess.run(args, cwd=cwd, input=input, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if check and result.returncode:
        raise AssertionError(f"{args} exited {result.returncode}\n{result.stdout}")
    return result


def init(repo):
    repo.mkdir()
    run("git", "init", "-q", cwd=repo)
    (repo / ".gitignore").write_text("/.lake\n/.cache-home\n")
    (repo / "lean-toolchain").write_text("leanprover/lean4:v4.32.0\n")


def commit(repo):
    run("git", "add", ".", cwd=repo)
    run("git", "-c", "user.name=Cache Test", "-c", "user.email=cache@example.invalid",
        "commit", "-qm", "fixture", cwd=repo)
    return run("git", "rev-parse", "HEAD", cwd=repo).stdout.strip()


def executable(path, source):
    path.write_text("#!/bin/sh\n" + source)
    path.chmod(0o755)


def set_xattr(path):
    """Give the file an extended attribute; False where this system cannot."""
    try:
        if hasattr(os, "setxattr"):
            os.setxattr(path, "user.lake-cache-test", b"1")
        elif shutil.which("xattr"):
            run("xattr", "-w", "com.example.lake-cache-test", "1", str(path))
        else:
            return False
    except (OSError, AssertionError):
        return False
    return True


def archive_members(directory, name):
    """The members of the archive that `lake_cache.sh pack` wrote as directory/name.tar.zst.NNN."""
    parts = sorted(directory.glob(f"{name}.tar.zst.[0-9][0-9][0-9]"))
    packed = b"".join(part.read_bytes() for part in parts)
    data = subprocess.run(["zstd", "-q", "-d", "-c"], input=packed,
                          stdout=subprocess.PIPE, check=True).stdout
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        return archive.getmembers()


class CacheTest(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.repo = self.root / "project"
        self.bucket = self.root / "bucket"
        self.prefix = self.bucket / "lake/v1"
        self.bin = self.root / "bin"
        self.bin.mkdir()
        init(self.repo)
        old = Path.cwd()
        self.addCleanup(os.chdir, old)
        os.chdir(self.repo)
        self.enterContext(patch.dict(os.environ, {
            "IUT_LAKE_CACHE_URL": self.bucket.as_uri(), "IUT_LAKE_CACHE_PREFIX": "lake/v1/",
            "IUT_LAKE_CACHE_PARTS": "deps iut", "IUT_LAKE_CACHE_BUDGET_BYTES": "",
            "GIT_ALLOW_PROTOCOL": "file", "PATH": str(self.bin) + os.pathsep + os.environ["PATH"]}))
        self.temp = self.root / "scratch"
        self.temp.mkdir()
        self.store = cache.Store(self.bucket.as_uri(), "lake/v1/", self.temp)

    def fixture(self):
        Path("lake-manifest.json").write_text('{"packages":[]}\n')
        commit(self.repo)
        # An optional local build freshness probe should report that this synthetic
        # project is not built. Dependency initialization itself succeeds.
        executable(self.bin / "lake", 'test "$1" = env\n')
        for path in (".lake/build/lib", ".lake/packages/dep/.lake/build/lib"):
            Path(path).mkdir(parents=True)
            (Path(path) / "payload").write_bytes(os.urandom(4096))
            (Path(path) / "old.setup.json").write_text("machine specific")

    def command(self, *args, check=True, **env):
        return run(str(cache.SCRIPT), *args, env=dict(os.environ, **env), check=check)

    def state(self):
        return json.loads((self.prefix / cache.MANIFEST).read_text())

    def test_failed_uploads_retain_a_restorable_generation(self):
        self.fixture()
        # Exercise a later physical chunk without generating 256 MiB for this test.
        split = shutil.which("split")
        executable(self.bin / "split", f'shift 2\nexec "{split}" -b 512 "$@"\n')
        self.command("save")
        before = self.state()["active"]
        old_payload = Path(".lake/build/lib/payload").read_bytes()
        for failure in ("chunk", "manifest"):
            with self.subTest(failure=failure):
                Path(".lake/build/lib/payload").write_bytes(os.urandom(4000))
                fired = []
                real_put = self.store.put
                def fault(name, src, condition=None):
                    if failure == "chunk" and name.startswith("iut.") and name.endswith(".001"):
                        (self.prefix / name).write_bytes(src.read_bytes()[:20])
                        fired.append(name)
                        raise OSError("injected chunk write error")
                    if failure == "manifest" and name == cache.MANIFEST and not fired:
                        desired = json.loads(src.read_text())
                        if desired["active"]["iut"] != before["iut"]:
                            fired.append(name)
                            raise OSError("injected final manifest write error")
                    return real_put(name, src, condition)
                with patch.object(self.store, "put", side_effect=fault):
                    with self.assertRaisesRegex(OSError, "injected"):
                        cache.save(self.store, ["iut"])
                self.assertTrue(fired)
                self.assertEqual(self.state()["active"], before)
                result = self.command("restore", "--force")
                self.assertIn(before["iut"]["sha256"], result.stdout)
                self.assertEqual(Path(".lake/build/lib/payload").read_bytes(), old_payload)
                self.command("save")
                self.assertFalse(self.state()["garbage"])

    def test_partial_restore_retries_and_ci_preserves_status(self):
        self.fixture()
        self.command("save")
        shutil.rmtree(".lake/build")
        real_tar = shutil.which("tar")
        executable(self.bin / "tar", 'if [ "$1" = --zstd ]; then\n'
                   '  mkdir -p "$5/.lake/build/lib"; touch "$5/.lake/build/lib/partial"; exit 2\n'
                   f'fi\nexec "{real_tar}" "$@"\n')
        result = self.command("restore", check=False)
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn("unpacked outputs", result.stdout)
        self.assertFalse(Path(".lake/build/lib/partial").exists())
        Path("scripts").mkdir()
        executable(Path("scripts/cloud_ci.sh"), 'echo ci-executed; exit 42\n')
        result = self.command("ci", check=False)
        self.assertIn("ci-executed", result.stdout)
        self.assertEqual(result.returncode, 42)
        executable(self.bin / "mktemp", "exit 9\n")
        result = self.command("ci", check=False)
        self.assertIn("ci-executed", result.stdout)
        self.assertEqual(result.returncode, 42)
        (self.bin / "mktemp").unlink()
        executable(Path("scripts/cloud_ci.sh"), 'echo "FAST PASS"\n')
        self.assertEqual(self.command("ci").returncode, 0)
        (self.bin / "tar").unlink()
        self.assertIn("unpacked outputs", self.command("restore").stdout)
        self.assertTrue(Path(".lake/build/lib/payload").is_file())
        self.assertFalse(Path(".lake/lake-cache-restore.work").exists())

    def test_last_metadata_write_is_the_commit_and_retirement_is_recoverable(self):
        self.fixture()
        self.command("save")
        old = self.state()["active"]
        payload = Path(".lake/build/lib/payload")
        original = payload.read_bytes()
        replacement = os.urandom(5000)
        real_put = self.store.put
        def fail_final(name, src, condition=None):
            if name == cache.MANIFEST:
                desired = json.loads(src.read_text())
                if desired.get("writer") is None and desired["active"]["iut"] != old["iut"]:
                    raise OSError("final metadata unavailable")
            return real_put(name, src, condition)

        payload.write_bytes(replacement)
        with patch.object(self.store, "put", side_effect=fail_final):
            with self.assertRaisesRegex(OSError, "final metadata unavailable"):
                cache.save(self.store, ["iut"])
        self.assertEqual(self.state()["active"], old)
        restored = self.command("restore", "--force")
        self.assertTrue(all(rec["sha256"] in restored.stdout for rec in old.values()))
        self.assertEqual(payload.read_bytes(), original)

        payload.write_bytes(replacement)
        old_names = cache.objects("iut", old["iut"])
        writes = []
        def lose_reply_and_cleanup(name, src, condition=None):
            if name in old_names:
                raise OSError("retired data still present")
            result = real_put(name, src, condition)
            if name == cache.MANIFEST:
                desired = json.loads(src.read_text())
                writes.append(desired)
                if desired.get("writer") is None and desired["active"]["iut"] != old["iut"]:
                    raise OSError("lost final reply")
            return result
        with patch.object(self.store, "put", side_effect=lose_reply_and_cleanup):
            cache.save(self.store, ["iut"])
        self.assertEqual(sum(m["writer"] is None for m in writes), 1)
        self.assertIsNone(writes[-1]["writer"])
        active = self.state()["active"]
        self.assertNotEqual(active["iut"]["sha256"], old["iut"]["sha256"])
        total = sum(r["bytes"] for r in active.values())
        before = (self.prefix / cache.MANIFEST).read_bytes()
        result = self.command("save", check=False, IUT_LAKE_CACHE_PARTS="deps",
                              IUT_LAKE_CACHE_BUDGET_BYTES=str(total))
        self.assertEqual(result.returncode, 3)
        self.assertEqual((self.prefix / cache.MANIFEST).read_bytes(), before)
        self.command("save", IUT_LAKE_CACHE_PARTS="deps",
                     IUT_LAKE_CACHE_BUDGET_BYTES=str(total + old["iut"]["bytes"]))
        self.command("save", IUT_LAKE_CACHE_PARTS="deps", IUT_LAKE_CACHE_BUDGET_BYTES=str(total))
        self.assertEqual(sum(f.stat().st_size for f in self.prefix.glob("*.tar.zst.*")), total)
        self.command("restore", "--force")
        self.assertEqual(payload.read_bytes(), replacement)

    def test_stopped_writer_can_be_recovered_and_writers_serialize(self):
        self.fixture()
        self.command("save")
        initial = self.state()["active"]
        Path(".lake/build/lib/payload").write_bytes(os.urandom(5000))
        pid = os.fork()
        if pid == 0:
            real_put = self.store.put
            def stop_after_data(name, src, condition=None):
                result = real_put(name, src, condition)
                if name.startswith("iut.") and name.endswith(".000"):
                    os._exit(74)
                return result
            try:
                with patch.object(self.store, "put", side_effect=stop_after_data):
                    cache.save(self.store, ["iut"])
            finally:
                os._exit(99)
        _, status = os.waitpid(pid, 0)
        self.assertEqual(os.waitstatus_to_exitcode(status), 74)
        self.assertEqual(self.state()["active"], initial)
        self.assertTrue(self.state()["garbage"])
        runners = [subprocess.Popen([str(cache.SCRIPT), "save"], stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT) for _ in range(2)]
        for runner in runners:
            output, _ = runner.communicate(timeout=30)
            self.assertEqual(runner.returncode, 0, output)
        self.assertFalse(self.state()["garbage"])
        self.assertIsNone(self.state()["writer"])
        digest = self.state()["active"]["iut"]["sha256"]
        self.assertIn(digest, self.command("restore", "--force").stdout)
        self.assertEqual(Path(".lake/build/lib/payload").stat().st_size, 5000)

    def test_late_put_cannot_repopulate_retired_chunks(self):
        self.fixture()
        # Model the object service's conditional writes with local files. Suspend
        # A immediately before its chunk PUT, let B recover its expired reservation,
        # and then deliver the delayed request. No object-store credentials are needed.
        self.prefix.mkdir(parents=True)
        def writer(label, before_put=None):
            scratch = self.root / label
            scratch.mkdir()
            store = cache.Store("https://unused.invalid/", "", scratch)
            def request(name, path, upload, condition=None):
                obj = self.prefix / name
                if upload and before_put and name.startswith("iut.") and path.stat().st_size:
                    before_put()
                old = obj.read_bytes() if obj.exists() else None
                tag = None if old is None else '"' + hashlib.sha256(old).hexdigest() + '"'
                if not upload:
                    if old is None:
                        raise cache.Missing(name)
                    path.write_bytes(old)
                    return tag
                if condition == "If-None-Match: *" and old is not None:
                    raise cache.PreconditionFailed("object already exists")
                if condition and condition.startswith("If-Match: ") and condition[10:] != tag:
                    raise cache.PreconditionFailed("manifest advanced")
                data = path.read_bytes()
                obj.write_bytes(data)
                return '"' + hashlib.sha256(data).hexdigest() + '"'
            store.request = request
            return store

        cache.save(writer("initial"), ["deps", "iut"])
        Path(".lake/build/lib/payload").write_bytes(os.urandom(5000))
        def takeover():
            Path(".lake/build/lib/payload").write_bytes(os.urandom(6000))
            with patch.object(time, "time", return_value=time.time() + cache.LEASE_SECONDS + 1):
                cache.save(writer("new-writer"), ["iut"])
        with self.assertRaises(cache.PreconditionFailed):
            cache.save(writer("late-writer", takeover), ["iut"])
        active = self.state()["active"]
        self.assertEqual(sum(p.stat().st_size for p in self.prefix.glob("*.tar.zst.*")),
                         sum(r["bytes"] for r in active.values()))
        self.command("restore", "--force")
        self.assertEqual(Path(".lake/build/lib/payload").stat().st_size, 6000)

    def test_budget_counts_retained_and_staged_payload(self):
        self.fixture()
        self.command("save")
        initial = self.state()["active"]
        def snapshot():
            return {p.name: hashlib.sha256(p.read_bytes()).digest() for p in self.prefix.iterdir()}
        original = snapshot()
        result = self.command("save", check=False, IUT_LAKE_CACHE_PARTS="iut",
                              IUT_LAKE_CACHE_BUDGET_BYTES=str(initial["iut"]["bytes"]))
        self.assertEqual(result.returncode, 3)
        self.assertEqual(original, snapshot())
        Path(".lake/build/lib/payload").write_bytes(os.urandom(8192))
        self.command("pack", str(self.temp), IUT_LAKE_CACHE_PARTS="iut")
        new_size = cache.read_meta(self.temp / "iut.meta")["bytes"]
        final = initial["deps"]["bytes"] + new_size
        peak = final + initial["iut"]["bytes"]
        result = self.command("save", check=False, IUT_LAKE_CACHE_PARTS="iut",
                              IUT_LAKE_CACHE_BUDGET_BYTES=str(peak - 1))
        self.assertEqual(result.returncode, 3)
        self.assertEqual(original, snapshot())
        self.command("save", IUT_LAKE_CACHE_PARTS="iut", IUT_LAKE_CACHE_BUDGET_BYTES=str(peak))
        self.assertEqual(sum(p.stat().st_size for p in self.prefix.glob("*.tar.zst.*")), final)

    def test_legacy_migration_and_deps_only_noop(self):
        self.fixture()
        self.prefix.mkdir(parents=True)
        path = self.prefix / "deps.tar.zst.000"
        run("tar", "--zstd", "-cf", str(path), ".lake/packages/dep/.lake/build")
        legacy = hashlib.sha256(Path("lean-toolchain").read_bytes() +
                                Path("lake-manifest.json").read_bytes()).hexdigest()
        (self.prefix / "deps.meta").write_text(
            f"commit=legacy\nsaved=legacy\nkey={legacy}\nparts=1\nbytes={path.stat().st_size}\n"
            f"sha256={hashlib.sha256(path.read_bytes()).hexdigest()}\n")
        self.command("restore", "--force", IUT_LAKE_CACHE_PARTS="deps")
        marker = Path(".lake/packages/dep/.lake/build/lib/old.setup.json")
        self.assertTrue(marker.exists())
        self.command("save", IUT_LAKE_CACHE_PARTS="deps")
        meta = self.state()["active"]["deps"]
        self.assertNotEqual(meta["key"], legacy)
        self.assertEqual(meta["format"], cache.FORMAT)
        self.assertEqual(path.stat().st_size, 0)
        self.command("restore", "--force", IUT_LAKE_CACHE_PARTS="deps")
        self.assertFalse(marker.exists())
        before = (self.prefix / cache.MANIFEST).read_bytes()
        result = self.command("save", IUT_LAKE_CACHE_PARTS="deps")
        self.assertIn("kept", result.stdout)
        self.assertEqual((self.prefix / cache.MANIFEST).read_bytes(), before)

    def test_pack_leaves_out_extended_attributes(self):
        # macOS tar stores each extended attribute (com.apple.provenance is on almost every
        # build output there) as a pax header and again in an AppleDouble "._" entry. Unpacked
        # by GNU tar, every output would get a "._" file beside it.
        self.fixture()
        payloads = [Path(".lake/build/lib/payload"),
                    Path(".lake/packages/dep/.lake/build/lib/payload")]
        if not all(set_xattr(path) for path in payloads):
            self.skipTest("cannot set an extended attribute on this filesystem")
        out = self.root / "packed"
        self.command("pack", str(out))
        for name in ("deps", "iut"):
            with self.subTest(archive=name):
                members = archive_members(out, name)
                self.assertIn("payload", {Path(m.name).name for m in members})
                self.assertEqual([m.name for m in members if Path(m.name).name.startswith("._")],
                                 [])
                self.assertEqual([(m.name, key) for m in members for key in m.pax_headers
                                  if "xattr" in key.lower()], [])

    def test_real_lean_restore_and_dependency_invalidation(self):
        dep = self.root / "dep"
        init(dep)
        (dep / "lakefile.toml").write_text('name = "reviewdep"\n[[lean_lib]]\nname = "ReviewDep"\n')
        (dep / "ReviewDep.lean").write_text("def ReviewDep.step (n : Nat) := n + 1\n")
        run("lake", "env", "true", cwd=dep)
        rev = commit(dep)
        Path("lakefile.toml").write_text(
            'name = "example"\ndefaultTargets = ["Review"]\n[[require]]\nname = "reviewdep"\n'
            f'git = "{dep}"\nrev = "{rev}"\n[[lean_lib]]\nname = "Review"\n')
        Path("Review").mkdir()
        Path("Review/Input.lean").write_text("def Review.input : Nat := 1\n")
        Path("Review/Stable.lean").write_text("def Review.stable : Nat := 9\n")
        Path("Review/Use.lean").write_text("import Review.Input\nimport ReviewDep\n"
                                           "def Review.result := ReviewDep.step Review.input\n")
        Path("Review.lean").write_text("import Review.Use\nimport Review.Stable\n")
        run("lake", "--no-cache", "build")
        commit(self.repo)
        self.command("save")
        target = self.root / "restored"
        run("git", "clone", "-q", str(self.repo), str(target))
        os.chdir(target)
        self.repo.rename(self.root / "source-offline")
        self.command("restore")
        def built():
            output = run("lake", "--no-cache", "build").stdout
            return sorted(re.findall(r"\] Built ([\w.]+)", output))
        self.assertEqual(built(), [])
        run("lake", "env", "lean", "--stdin", input="import Review\nexample : Review.result = 2 := rfl\n")
        Path("Review/Input.lean").write_text("def Review.input : Nat := 3\n")
        self.assertEqual(built(), ["Review", "Review.Input", "Review.Use"])
        run("lake", "env", "lean", "--stdin", input="import Review\nexample : Review.result = 4 := rfl\n")


if __name__ == "__main__":
    unittest.main(verbosity=2)
