"""Exercise the local checker's path handling and pruning in a disposable checkout."""

import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest


CHECKER = Path(__file__).resolve().with_name("local_check.sh")


class Fixture(unittest.TestCase):
    """A disposable git checkout with a stub lake and audit_trust.sh."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.bin = self.root / "bin"
        self.bin.mkdir()
        scripts = self.root / "scripts"
        scripts.mkdir()
        # These tests inspect which checks are invoked. The Lean gates run separately.
        for command in (self.bin / "lake", scripts / "audit_trust.sh"):
            command.write_text("#!/bin/sh\nexit 0\n")
            command.chmod(0o755)
        subprocess.run(["git", "init", "-q"], cwd=self.root, check=True)
        subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                        "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null",
                        "commit", "--allow-empty", "-qm", "fixture"], cwd=self.root, check=True)

    def check(self, *args, cwd=None):
        return subprocess.run([str(CHECKER), *args], cwd=cwd or self.root, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              env=dict(os.environ, PATH=f"{self.bin}:{os.environ['PATH']}",
                                       IUT_BASE="HEAD"))

class LocalCheckTest(Fixture):
    def test_equivalent_paths_get_the_library_checks(self):
        module = self.root / "Iut" / "Example.lean"
        module.parent.mkdir()
        module.touch()
        imports = self.root / "Iut.lean"
        for cwd, arg in [(self.root, "Iut/Example.lean"), (self.root, "./Iut/Example.lean"),
                         (self.root, str(module)), (module.parent, "Example.lean")]:
            with self.subTest(cwd=cwd, arg=arg):
                imports.write_text("import Iut.Example\n")
                result = self.check(arg, cwd=cwd)
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertIn("[4/6] lake build --wfail Iut.Example", result.stdout)
                self.assertIn("[6/6] axioms of Iut.Example", result.stdout)
                imports.write_text("import IutXExample\n")
                result = self.check(arg, cwd=cwd)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("Iut.Example is not imported by Iut.lean", result.stdout)

    def test_the_default_base_is_origin_main(self):
        module = self.root / "Iut" / "Example.lean"
        module.parent.mkdir()
        module.touch()
        (self.root / "Iut.lean").write_text("import Iut.Example\n")
        subprocess.run(["git", "update-ref", "refs/remotes/origin/main", "HEAD"],
                       cwd=self.root, check=True)
        env = {key: value for key, value in os.environ.items() if key != "IUT_BASE"}
        result = subprocess.run([str(CHECKER)], cwd=self.root, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                env=dict(env, PATH=f"{self.bin}:{env['PATH']}"))
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("touched: Iut.lean Iut/Example.lean", result.stdout)

    def test_git_discovers_unicode_module_names(self):
        module = self.root / "Iut" / "Θ.lean"
        module.parent.mkdir()
        module.touch()
        (self.root / "Iut.lean").write_text("import Iut.Θ\n")
        for staged in (False, True):
            with self.subTest(staged=staged):
                if staged:
                    subprocess.run(["git", "add", "Iut/Θ.lean"], cwd=self.root, check=True)
                result = self.check()
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertRegex(result.stdout, r"\[6/6\] axioms of [^\n]*Iut\.Θ")

    def test_prune_keeps_dependency_sources(self):
        for directory in [".lake/build/ir/A", ".lake/packages/p/.lake/build/ir",
                          ".lake/packages/p/test"]:
            path = self.root / directory
            path.mkdir(parents=True)
            (path / "Example.setup.json").touch()
        result = self.check("prune")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("deleted 2 *.setup.json", result.stdout)
        self.assertEqual(list(self.root.rglob("*.setup.json")),
                         [self.root / ".lake/packages/p/test/Example.setup.json"])

    def test_prune_reports_a_failed_removal(self):
        ir = self.root / ".lake/build/ir"
        ir.mkdir(parents=True)
        artifact = ir / "Example.setup.json"
        artifact.touch()
        # Simulate an unlink failure even when the test runner has elevated privileges.
        rm = self.bin / "rm"
        rm.write_text("#!/bin/sh\nexit 1\n")
        rm.chmod(0o755)
        result = self.check("prune")
        self.assertNotEqual(result.returncode, 0)
        self.assertTrue(artifact.exists())
        self.assertNotIn("PASS", result.stdout)


# A Lake that clones on `exe cache get`, reports the build state from a marker file and
# prints the reproduction's axioms. Every call is appended to lake.calls.
FAKE_LAKE = """#!/bin/sh
echo "$*" >> lake.calls
case "$*" in
  "exe cache get")
    [ -n "$LAKE_STUB_CACHE_FAIL" ] && exit 1
    mkdir -p .lake/packages/dep1 ;;
  "build --no-build")
    [ -f .lake/up-to-date ] || exit 3
    echo "All targets up-to-date (12 jobs)." ;;
  "build --wfail")
    echo "✔ [1/12] Built Foo (1s)"
    echo "Build completed successfully (12 jobs)."
    touch .lake/up-to-date ;;
  "env lean --stdin")
    cat > /dev/null
    for name in Iut.WallEquiv.gap_pos Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero; do
      echo "'$name' depends on axioms: ${LAKE_STUB_AXIOMS:-[propext, Classical.choice, Quot.sound]}"
    done ;;
esac
"""

# The downloader: a hit writes records.json, install marks the build as up to date.
FAKE_FETCH = """import json, os, sys, time
from pathlib import Path
command, stage = sys.argv[1], Path(sys.argv[2])
if command == "fetch":
    if os.environ.get("FETCH_STUB_SLOW"):
        Path(".lake/fetch.pid").write_text(str(os.getpid()))
        time.sleep(30)
    if os.environ.get("FETCH_STUB_MISS"):
        print("lake_cache: no prebuilt outputs: none in the release")
        sys.exit(4)
    if os.environ.get("FETCH_STUB_FAIL"):
        print("lake_cache: failed: curl exit 56")
        sys.exit(1)
    stage.mkdir(parents=True)
    record = {"commit": "c" * 40, "sha256": "a" * 64}
    (stage / "records.json").write_text(json.dumps({
        "source": "GitHub release test@lake-cache", "bytes": 3 * 2 ** 20,
        "download_seconds": 2, "connections": 16, "records": {"iut": record}}))
    print("lake_cache: fetched and verified 3 MiB")
else:
    Path(".lake/up-to-date").touch()
    print("lake_cache: installed 1 build directories")
"""


class SetupTest(Fixture):
    def setUp(self):
        super().setUp()
        lake = self.bin / "lake"
        lake.write_text(FAKE_LAKE)
        (self.bin / "zstd").write_text("#!/bin/sh\nexit 0\n")
        (self.bin / "zstd").chmod(0o755)
        scripts = self.root / "scripts"
        (scripts / "lake_cache_fetch.py").write_text(FAKE_FETCH)
        (scripts / "lean_toolchain_fetch.py").write_text(
            'print("lake_cache: leanprover/lean4:v4.32.0: already installed")\n')
        (scripts / "setup_record.py").write_text(CHECKER.with_name("setup_record.py").read_text())

    def calls(self):
        return (self.root / "lake.calls").read_text().splitlines()

    def record(self):
        return (self.root / ".lake/setup/record.md").read_text()

    def setup(self, **env):
        # The disk check is tested on its own; elsewhere the host's free space must not matter.
        env = dict({"IUT_SETUP_MIN_FREE_GIB": "0"}, **env)
        return subprocess.run([str(CHECKER), "setup"], cwd=self.root, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              env=dict(os.environ, PATH=f"{self.bin}:{os.environ['PATH']}",
                                       IUT_BASE="HEAD", **env))

    def test_prebuilt_outputs_leave_nothing_to_build(self):
        result = self.setup()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(self.calls(), ["exe cache get", "build --no-build", "env lean --stdin"])
        self.assertIn("unpack the prebuilt outputs: done", result.stdout)
        record = self.record()
        self.assertIn("all 12 jobs up to date, 0 modules rebuilt", record)
        self.assertIn("GitHub release test@lake-cache, 3 MiB", record)
        self.assertIn("standard axioms only", record)
        for stage in ("Preflight", "Lean toolchain", "Mathlib cache", "Prebuilt outputs",
                      "Unpack", "Total"):
            self.assertIn(stage, record)
        self.assertLess(result.stdout.index("already installed"),
                        result.stdout.index("lake exe cache get"))

    def test_without_outputs_only_the_missing_targets_are_built(self):
        result = self.setup(FETCH_STUB_MISS="1")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("no prebuilt outputs for this checkout", result.stdout)
        self.assertNotIn("unpack the prebuilt outputs", result.stdout)
        self.assertIn("build --wfail", self.calls())
        self.assertIn("Build: built, 1 modules rebuilt", self.record())
        self.assertIn("Prebuilt outputs: none", self.record())

    def test_a_failing_mathlib_fetch_stops_setup(self):
        result = self.setup(LAKE_STUB_CACHE_FAIL="1")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("lake exe cache get failed", result.stdout)
        self.assertNotIn("PASS", result.stdout)

    def test_no_build_cannot_pass_with_stale_targets_even_if_theorems_load(self):
        result = self.setup(FETCH_STUB_MISS="1", IUT_SETUP_BUILD="0")
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("build --wfail", self.calls())
        self.assertIn("out of date, not built", self.record())
        self.assertNotIn("built from source", self.record())

    def test_too_little_free_disk_stops_setup_before_any_download(self):
        result = self.setup(IUT_SETUP_MIN_FREE_GIB="1000000")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("setup needs about 1000000 GiB here", result.stdout)
        self.assertFalse((self.root / "lake.calls").exists())

    def test_a_failed_download_stops_setup(self):
        result = self.setup(FETCH_STUB_FAIL="1")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("fetching the prebuilt outputs failed (exit 1", result.stdout)
        self.assertNotIn("build --wfail", self.calls())

    def test_other_axioms_fail_setup(self):
        result = self.setup(LAKE_STUB_AXIOMS="[propext, sorryAx]")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("the reproduction check failed", result.stdout)
        self.assertIn("NON-STANDARD AXIOMS", self.record())

    def test_a_failing_mathlib_fetch_stops_the_download(self):
        started = time.time()
        result = self.setup(LAKE_STUB_CACHE_FAIL="1", FETCH_STUB_SLOW="1")
        self.assertNotEqual(result.returncode, 0)
        self.assertLess(time.time() - started, 25)
        pid_file = self.root / ".lake/fetch.pid"
        for _ in range(50):
            if pid_file.exists():
                break
            time.sleep(0.1)
        pid = int(pid_file.read_text())
        for _ in range(50):
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                return
            time.sleep(0.1)
        os.kill(pid, 9)
        self.fail("the download kept running after setup stopped")

    def test_an_up_to_date_checkout_skips_the_fetch(self):
        (self.root / ".lake/packages/mathlib/.lake/build").mkdir(parents=True)
        (self.root / ".lake/up-to-date").touch()
        result = self.setup()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("already up to date; skipping the fetch", result.stdout)
        self.assertNotIn("exe cache get", self.calls())
        self.assertIn("none fetched this run", self.record())
        self.assertNotIn("built from source", self.record())


if __name__ == "__main__":
    unittest.main()
