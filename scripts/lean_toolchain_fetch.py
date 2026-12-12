#!/usr/bin/env python3
"""Install the Lean toolchain named in lean-toolchain over parallel range requests.

elan downloads a toolchain over one connection. GitHub release downloads are limited per
connection: from an M1 in Japan on 2026-12-06 one connection gave about 0.3 MB/s, so the
550 MB macOS toolchain would take about half an hour that way. This fetches the same
release asset with the range requests of scripts/lake_cache_fetch.py, checks it against
the SHA-256 that GitHub records for the asset, and unpacks it where elan keeps
toolchains (ELAN_HOME/toolchains/<name>), as `elan toolchain install` does.

It does nothing when the toolchain is already installed, when lean-toolchain does not name
a leanprover/lean4 release, or when GitHub offers no asset or digest for this platform;
elan then installs the toolchain itself on the first `lake` call.

Usage: lean_toolchain_fetch.py   (in a checkout; IUT_FETCH_JOBS as for lake_cache_fetch.py)
"""

import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time

from lake_cache_fetch import (DEFAULT_JOBS, RANGE_BYTES, Progress, curl, fetch_range,
                              stream_command, unpack)
from lake_cache_format import BLOCK, MIB, log, repo_root

RELEASE = re.compile(r"leanprover/lean4:v(\d+\.\d+\.\d+(?:-rc\d+)?)")
RELEASE_API = "https://api.github.com/repos/leanprover/lean4/releases/tags/v{version}"
PLATFORMS = {("Darwin", "arm64"): "darwin_aarch64", ("Darwin", "x86_64"): "darwin",
             ("Linux", "x86_64"): "linux", ("Linux", "aarch64"): "linux_aarch64",
             ("Linux", "arm64"): "linux_aarch64"}


class PublicUrl:
    def __init__(self, url):
        self.url = url

    def copy_range(self, name, start, end, write):
        stream_command(curl(["--fail", "--range", f"{start}-{end}", self.url]), write)


def elan_home():
    return Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")


def toolchain_dir(spec):
    """Where elan keeps a toolchain: leanprover/lean4:v4.32.0 -> leanprover--lean4---v4.32.0."""
    return elan_home() / "toolchains" / spec.replace("/", "--").replace(":", "---")


def release_asset(version, suffix):
    out = subprocess.run(curl(["--fail", "--header", "Accept: application/vnd.github+json",
                               RELEASE_API.format(version=version)], quiet=True),
                         stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    if out.returncode:
        raise OSError("could not read the Lean release from the GitHub API")
    name = f"lean-{version}-{suffix}.tar.zst"
    return next((a for a in json.loads(out.stdout).get("assets", []) if a["name"] == name), None)


def download(url, size, path, jobs):
    with path.open("wb") as stream:
        stream.truncate(size)
    descriptor = os.open(path, os.O_WRONLY)
    source, progress = PublicUrl(url), Progress(size)
    tasks = [("toolchain", s, s, min(s + RANGE_BYTES, size) - 1) for s in range(0, size, RANGE_BYTES)]
    pool = concurrent.futures.ThreadPoolExecutor(max_workers=jobs)
    try:
        futures = [pool.submit(fetch_range, source, descriptor, task, progress) for task in tasks]
        for future in concurrent.futures.as_completed(futures):
            future.result()
    finally:
        pool.shutdown(wait=True, cancel_futures=True)
        os.close(descriptor)


def sha256_of(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        while True:
            block = stream.read(BLOCK)
            if not block:
                return digest.hexdigest()
            digest.update(block)


def install(asset, dest, jobs):
    """Download, verify and unpack the asset into dest, which must not exist yet."""
    dest.parent.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="lean-toolchain.", dir=dest.parent))
    try:
        archive = work / asset["name"]
        download(asset["browser_download_url"], asset["size"], archive, jobs)
        if "sha256:" + sha256_of(archive) != asset["digest"]:
            raise ValueError(f"{asset['name']}: SHA-256 differs from GitHub's digest")
        decompress, extract = unpack(archive, work)
        # Wait for both, so that tar no longer writes into work when it is removed.
        statuses = (decompress.wait(), extract.wait())
        if any(statuses):
            raise OSError("zstd or tar failed while unpacking the toolchain")
        (work / asset["name"][:-len(".tar.zst")]).rename(dest)
    finally:
        shutil.rmtree(work, ignore_errors=True)


def main():
    spec = (repo_root() / "lean-toolchain").read_text().strip()
    dest = toolchain_dir(spec)
    if dest.exists():
        log(f"{spec}: already installed")
        return 0
    match = RELEASE.fullmatch(spec)
    suffix = PLATFORMS.get((platform.system(), platform.machine()))
    asset = release_asset(match.group(1), suffix) if match and suffix else None
    if not asset or not str(asset.get("digest", "")).startswith("sha256:"):
        log(f"{spec}: no release asset with a digest for this platform; elan installs it")
        return 0
    started = time.time()
    jobs = max(1, int(os.environ.get("IUT_FETCH_JOBS") or DEFAULT_JOBS))
    log(f"{spec}: downloading {asset['size'] // MIB} MiB with {jobs} connections")
    install(asset, dest, jobs)
    log(f"{spec}: installed in {time.time() - started:.0f} s ({asset['digest']} verified)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        log(f"toolchain not installed: {error}")
        sys.exit(1)
