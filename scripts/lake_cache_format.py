"""The object layout shared by scripts/lake_cache_fetch.py and scripts/lake_cache_pack.py.

It is the layout of scripts/lake_cache_store.py (pull requests #5 and #6), so one set of
archives can be read from that object store, from a file:// directory or from a GitHub
release:

  manifest.json                       format 2: {"version": 2, "active": {part: record}}
  <part>.meta                         format 1: one record as key=value lines
  <part>[.<generation>].tar.zst.NNN   the archive, cut into objects of 256 MiB

The parts are "deps" (the build directories of the pinned LANA dependencies, which
`lake exe cache get` does not provide) and "iut" (this package's .lake/build). A record
names the commit and toolchain of the outputs and the size and SHA-256 of the archive;
archives packed by lake_cache_pack.py also record the SHA-256 of each object.
"""

import hashlib
import json
from pathlib import Path
import re
import subprocess

FORMAT = 2
PARTS = ("deps", "iut")
MANIFEST = "manifest.json"
MIB = 1024 * 1024
PART_BYTES = 256 * MIB
BLOCK = MIB
DEFAULT_REPO = "hirorylabo/iut-proof-explorer"
DEFAULT_TAG = "lake-cache"
EXIT_NO_CACHE = 4
HEX64 = re.compile("[0-9a-f]{64}")
HEX32 = re.compile("[0-9a-f]{32}")


def log(message):
    print(f"lake_cache: {message}", flush=True)


class Missing(Exception):
    """The source has no such object, or no cache at all."""


def check_record(record):
    """Validate a record from a manifest or a .meta file and normalize its numbers."""
    rec = dict(record)
    for key in ("bytes", "parts", "part_bytes", "format"):
        if key in rec:
            rec[key] = int(rec[key])
    part_bytes = rec.get("part_bytes", PART_BYTES)
    hashes = rec.get("object_sha256")
    valid = (HEX64.fullmatch(str(rec.get("sha256", ""))) and rec.get("bytes", 0) > 0
             and 1 <= rec.get("parts", 0) <= 1000 and part_bytes > 0
             and -(-rec["bytes"] // part_bytes) == rec["parts"]
             and all(rec.get(k) for k in ("commit", "key", "toolchain"))
             and (hashes is None or (len(hashes) == rec["parts"]
                                     and all(HEX64.fullmatch(h) for h in hashes)))
             and (rec.get("generation") is None or HEX32.fullmatch(rec["generation"])))
    if not valid:
        raise ValueError("invalid archive record")
    return rec


def parse_meta(text):
    return dict(line.split("=", 1) for line in text.splitlines() if "=" in line)


def objects(part, rec):
    stem = f"{part}.{rec['generation']}" if rec.get("generation") else part
    return [f"{stem}.tar.zst.{i:03d}" for i in range(rec["parts"])]


def load_records(source):
    """The active record of each part, from manifest.json or else from the .meta files."""
    try:
        data = json.loads(source.read(MANIFEST))
    except Missing:
        found = {}
        for part in PARTS:
            try:
                found[part] = parse_meta(source.read(part + ".meta").decode())
            except Missing:
                continue
        if not found:
            raise Missing("no manifest.json or .meta records") from None
        return {part: check_record(rec) for part, rec in found.items()}
    if data.get("version") != FORMAT:
        raise ValueError(f"unsupported manifest version {data.get('version')}")
    return {p: check_record(r) for p, r in data.get("active", {}).items() if p in PARTS}


def deps_key(root):
    """The key of scripts/lake_cache_store.py: the toolchain and the dependency pins."""
    digest = hashlib.sha256(f"iut-lake-cache-format={FORMAT}\n".encode())
    for name in ("lean-toolchain", "lake-manifest.json"):
        digest.update((Path(root) / name).read_bytes())
    return digest.hexdigest()


def git_head(root):
    return subprocess.run(["git", "rev-parse", "HEAD"], cwd=root, check=True,
                          stdout=subprocess.PIPE, text=True).stdout.strip()


def repo_root():
    out = subprocess.run(["git", "rev-parse", "--show-toplevel"], check=True,
                         stdout=subprocess.PIPE, text=True).stdout.strip()
    return Path(out).resolve()
