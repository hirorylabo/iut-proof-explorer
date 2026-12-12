"""scripts/lean_toolchain_fetch.py against a fake release asset served from a file:// URL.
Needs curl, tar and zstd; not Lean or the network."""

import contextlib
import hashlib
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import lean_toolchain_fetch as toolchain  # noqa: E402

NAME = "lean-4.32.0-darwin_aarch64.tar.zst"
SPEC = "leanprover/lean4:v4.32.0"


class ToolchainTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name).resolve()
        self.elan = self.base / "elan"
        patcher = mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan)})
        patcher.start()
        self.addCleanup(patcher.stop)
        tree = self.base / "release" / NAME[:-len(".tar.zst")] / "bin"
        tree.mkdir(parents=True)
        (tree / "lean").write_bytes(os.urandom(50_000))
        self.archive = self.base / NAME
        subprocess.run(f"tar -c -f - -C '{self.base / 'release'}' . | zstd -q -o '{self.archive}'",
                       shell=True, check=True)
        data = self.archive.read_bytes()
        self.asset = {"name": NAME, "size": len(data),
                      "digest": "sha256:" + hashlib.sha256(data).hexdigest(),
                      "browser_download_url": self.archive.as_uri()}

    def install(self, asset):
        with mock.patch.object(toolchain, "RANGE_BYTES", 4000), \
                contextlib.redirect_stdout(io.StringIO()):
            toolchain.install(asset, toolchain.toolchain_dir(SPEC), jobs=4)

    def test_elan_names_the_directory_after_the_toolchain(self):
        self.assertEqual(toolchain.toolchain_dir(SPEC),
                         self.elan / "toolchains" / "leanprover--lean4---v4.32.0")

    def test_the_asset_is_unpacked_where_elan_looks(self):
        self.install(self.asset)
        lean = toolchain.toolchain_dir(SPEC) / "bin" / "lean"
        source = self.base / "release" / NAME[:-len(".tar.zst")] / "bin" / "lean"
        self.assertEqual(lean.read_bytes(), source.read_bytes())
        self.assertEqual([p.name for p in (self.elan / "toolchains").iterdir()],
                         ["leanprover--lean4---v4.32.0"])

    def test_a_wrong_digest_installs_nothing(self):
        with self.assertRaisesRegex(ValueError, "differs from GitHub's digest"):
            self.install(dict(self.asset, digest="sha256:" + "0" * 64))
        self.assertEqual(list((self.elan / "toolchains").iterdir()), [])


if __name__ == "__main__":
    unittest.main()
