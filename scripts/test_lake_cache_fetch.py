"""Round trips of scripts/lake_cache_pack.py and scripts/lake_cache_fetch.py on fake
checkouts, through a file:// store. Needs git, tar and zstd; not Lean."""

import contextlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import lake_cache_fetch as fetch  # noqa: E402
import lake_cache_format as fmt  # noqa: E402
import lake_cache_pack as pack  # noqa: E402

TOOLCHAIN = "leanprover/lean4:v4.32.0\n"
SMALL_PART = 128 * 1024
SMALL_RANGE = 40 * 1000


def make_checkout(root, with_outputs):
    root.mkdir(parents=True)
    (root / "lean-toolchain").write_text(TOOLCHAIN)
    (root / "lake-manifest.json").write_text('{"packages": []}\n')
    for args in (["init", "-q"], ["add", "."],
                 ["-c", "user.name=Test", "-c", "user.email=test@example.org",
                  "-c", "commit.gpgsign=false", "commit", "-qm", "fixture"]):
        subprocess.run(["git", *args], cwd=root, check=True)
    packages = root / ".lake/packages"
    for name in ("dep1", "batteries", "mathlib"):
        (packages / name).mkdir(parents=True)
    (packages / "mathlib/lake-manifest.json").write_text(
        json.dumps({"packages": [{"name": "«batteries»"}]}))
    if with_outputs:
        for build in (root / ".lake/build", packages / "dep1/.lake/build",
                      packages / "batteries/.lake/build"):
            write_outputs(root, build)


def write_outputs(root, build):
    lib = build / "lib/lean"
    lib.mkdir(parents=True)
    (lib / "Foo.olean").write_bytes(os.urandom(150_000))  # incompressible: several objects
    trace = {"depHash": "0123456789abcdef",
             "log": [{"message": f"{root}/Foo.lean {Path.home()}/.elan/bin/lean"}]}
    (lib / "Foo.trace").write_text(json.dumps(trace))
    (build / "ir").mkdir()
    (build / "ir/Foo.setup.json").write_text(json.dumps({"path": str(root)}))
    (build / "ir/Foo.c").write_text("int x;\n")
    (build / ".DS_Store").write_bytes(b"Bud1")


class RoundTripTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).resolve()
        self.built, self.fresh = self.base / "built", self.base / "fresh"
        make_checkout(self.built, with_outputs=True)
        make_checkout(self.fresh, with_outputs=False)
        self.store = self.base / "store"
        with contextlib.redirect_stdout(io.StringIO()):
            self.records = pack.pack(self.built, self.store, level=1, part_bytes=SMALL_PART)

    def fetch_into_fresh(self):
        stage = self.fresh / ".lake/setup/stage"
        with contextlib.redirect_stdout(io.StringIO()):
            fetch.fetch(fetch.FileSource(self.store), stage, self.fresh, jobs=4,
                        range_bytes=SMALL_RANGE)
        return stage

    def test_outputs_arrive_unchanged_except_traces(self):
        stage = self.fetch_into_fresh()
        with contextlib.redirect_stdout(io.StringIO()):
            fetch.install(stage, self.fresh)
        for rel in (".lake/build", ".lake/packages/dep1/.lake/build"):
            self.assertEqual((self.fresh / rel / "lib/lean/Foo.olean").read_bytes(),
                             (self.built / rel / "lib/lean/Foo.olean").read_bytes())
            self.assertFalse((self.fresh / rel / "ir/Foo.setup.json").exists())
            self.assertFalse((self.fresh / rel / ".DS_Store").exists())
            trace = (self.fresh / rel / "lib/lean/Foo.trace").read_text()
            self.assertIn("<workspace>/Foo.lean", trace)
            self.assertIn("<home>/.elan/bin/lean", trace)
            self.assertNotIn(str(self.built), trace)
            self.assertEqual(json.loads(trace)["depHash"], "0123456789abcdef")
        # Mathlib's own dependencies come from `lake exe cache get`, not from the archive.
        self.assertFalse((self.fresh / ".lake/packages/batteries/.lake/build").exists())
        self.assertEqual(list(stage.glob("*.tar.zst")), [])

    def test_records_describe_every_object(self):
        deps = self.records["deps"]
        self.assertGreater(deps["parts"], 1)
        self.assertEqual(deps["toolchain"], TOOLCHAIN.strip())
        self.assertEqual(deps["key"], fmt.deps_key(self.built))
        names = sorted(p.name for p in self.store.glob("deps.*"))
        self.assertEqual(names, sorted(fmt.objects("deps", deps)))

    def test_a_damaged_object_is_rejected(self):
        name = fmt.objects("iut", self.records["iut"])[0]
        data = bytearray((self.store / name).read_bytes())
        data[100] ^= 0xFF
        (self.store / name).write_bytes(bytes(data))
        with self.assertRaisesRegex(ValueError, r"iut: size or SHA-256 mismatch \(objects \[0\]\)"):
            self.fetch_into_fresh()
        self.assertFalse((self.fresh / ".lake/build").exists())

    def test_packages_missing_from_the_checkout_are_skipped(self):
        stage = self.fetch_into_fresh()
        (self.fresh / ".lake/packages/dep1").rmdir()
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            fetch.install(stage, self.fresh)
        self.assertIn("dep1: not in this checkout; skipped", out.getvalue())
        self.assertFalse((self.fresh / ".lake/packages/dep1").exists())
        self.assertTrue((self.fresh / ".lake/build/lib/lean/Foo.olean").exists())

    def test_an_existing_build_directory_is_replaced(self):
        old = self.fresh / ".lake/build/lib/lean"
        old.mkdir(parents=True)
        (old / "Stale.olean").write_text("stale")
        stage = self.fetch_into_fresh()
        with contextlib.redirect_stdout(io.StringIO()):
            fetch.install(stage, self.fresh)
        self.assertFalse((old / "Stale.olean").exists())
        self.assertTrue((old / "Foo.olean").exists())

    def test_uncommitted_lean_changes_block_packing(self):
        (self.built / "Changed.lean").write_text("theorem t : True := trivial\n")
        with self.assertRaisesRegex(ValueError, "Changed.lean"):
            pack.pack(self.built, self.base / "other-store", level=1)
        self.assertFalse((self.base / "other-store").exists())

    def test_another_toolchain_is_not_fetched(self):
        (self.fresh / "lean-toolchain").write_text("leanprover/lean4:v4.33.0\n")
        with contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaises(fmt.Missing):
                self.fetch_into_fresh()


class HostileInputTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).resolve()

    def test_an_archive_with_a_symbolic_link_is_refused(self):
        fresh = self.base / "fresh"
        make_checkout(fresh, with_outputs=False)
        outside = self.base / "outside"
        outside.mkdir()
        tree = self.base / "tree"
        (tree / ".lake").mkdir(parents=True)
        os.symlink(outside, tree / ".lake/build")
        stage = fresh / ".lake/setup/stage"
        stage.mkdir(parents=True)
        subprocess.run(f"tar -c -f - -C '{tree}' .lake | zstd -q -o '{stage}/iut.tar.zst'",
                       shell=True, check=True)
        (stage / "records.json").write_text(json.dumps({"records": {"iut": {}}}))
        with contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(ValueError, "symbolic link"):
                fetch.install(stage, fresh)
        self.assertFalse(os.path.lexists(fresh / ".lake/build"))
        self.assertFalse((fresh / ".lake/lake-cache-fetch.work").exists())

    def test_only_a_404_from_the_api_means_no_release(self):
        bin_dir = self.base / "bin"
        bin_dir.mkdir()
        (bin_dir / "gh").write_text("#!/bin/sh\nexit 1\n")
        for status in ("404", "500"):
            (bin_dir / "curl").write_text(f"#!/bin/sh\nprintf {status}\n")
            for tool in ("gh", "curl"):
                (bin_dir / tool).chmod(0o755)
            path = f"{bin_dir}:{os.environ['PATH']}"
            with mock.patch.dict(os.environ, {"PATH": path}):
                expected = fmt.Missing if status == "404" else OSError
                with self.subTest(status=status), self.assertRaises(expected):
                    fetch.ReleaseSource("owner/repo", "tag", self.base)


class FormatTest(unittest.TestCase):
    def test_format_1_meta_records_are_read(self):
        with tempfile.TemporaryDirectory() as temp:
            store = Path(temp)
            meta = {"commit": "c" * 40, "saved": "2026-12-04T00:00:00Z", "toolchain": "t",
                    "key": "k", "bytes": "10", "sha256": "a" * 64, "parts": "1"}
            (store / "deps.meta").write_text("".join(f"{k}={v}\n" for k, v in meta.items()))
            records = fmt.load_records(fetch.FileSource(store))
        self.assertEqual(list(records), ["deps"])
        self.assertEqual(fmt.objects("deps", records["deps"]), ["deps.tar.zst.000"])

    def test_inconsistent_part_counts_are_rejected(self):
        rec = {"commit": "c", "toolchain": "t", "key": "k", "sha256": "a" * 64,
               "bytes": 1000, "part_bytes": 300, "parts": 3}
        with self.assertRaises(ValueError):
            fmt.check_record(rec)
        self.assertEqual(fmt.check_record(dict(rec, parts=4))["parts"], 4)

    def test_a_server_that_ignores_the_range_cannot_overwrite_others(self):
        class WholeObject:
            def copy_range(self, name, start, end, write):
                write(b"x" * 100)  # the whole object, whatever the range

        class Quiet:
            def add(self, count):
                pass

        with tempfile.TemporaryFile() as out:
            out.write(b"\0" * 100)
            out.flush()
            fetch.RETRIES, saved = 1, fetch.RETRIES
            try:
                with self.assertRaisesRegex(OSError, "range was ignored"):
                    fetch.fetch_range(WholeObject(), out.fileno(), ("o", 10, 10, 19), Quiet())
            finally:
                fetch.RETRIES = saved
            out.seek(0)
            self.assertEqual(out.read(), b"\0" * 100)

    def test_ranges_cover_each_byte_once(self):
        rec = {"bytes": 1000, "part_bytes": 300, "parts": 4}
        plan = fetch.plan_ranges("iut", rec, range_bytes=128)
        covered = sorted((offset, offset + end - start) for _, offset, start, end in plan)
        self.assertEqual(covered[0][0], 0)
        self.assertEqual(covered[-1][1], 999)
        for (_, last), (first, _) in zip(covered, covered[1:]):
            self.assertEqual(first, last + 1)
        self.assertTrue(all(end < 300 for _, _, _, end in plan))

    def test_traces_lose_local_paths_in_both_spellings(self):
        root = Path("/" + "srv") / "checkout ü"
        replacements = pack.path_replacements(root)
        escaped = json.dumps(str(root))[1:-1]
        data = json.dumps({"a": f"{root}/X.lean"}, ensure_ascii=True).encode()
        self.assertIn(escaped.encode(), data)
        self.assertEqual(json.loads(pack.sanitize_trace(data, replacements))["a"],
                         "<workspace>/X.lean")


if __name__ == "__main__":
    unittest.main()
