#!/usr/bin/env bash
# Carry the Lake build outputs from one Claude cloud session to the next through an
# object store, so that scripts/cloud_ci.sh rebuilds only what changed.
#
# A cloud session starts from a fresh container. Without this, every run of
# scripts/cloud_ci.sh builds the pinned LANA dependencies and Iut from source.
# Mathlib is not stored: `lake exe cache get` already downloads it.
#
# Usage:
#   ./scripts/lake_cache.sh restore [--force]  # download, verify and unpack the stored outputs
#   ./scripts/lake_cache.sh pack DIR           # write the archives and their metadata to DIR
#   ./scripts/lake_cache.sh save               # pack, check the budget, upload
#   ./scripts/lake_cache.sh ci [ARGS]          # restore, ./scripts/cloud_ci.sh ARGS, save on PASS
#   python3 scripts/test_lake_cache.py         # offline cache regression tests, with Lake on PATH
#
# Environment:
#   IUT_LAKE_CACHE_URL     the store: a pre-authenticated request (PAR) URL of an OCI Object
#                          Storage bucket that permits object reads and writes (it ends in
#                          "/o/"), or a file:// directory URL for a local test. The PAR URL is
#                          a credential: keep it in the cloud environment's settings, never
#                          commit it or print it. Without it, restore and save do nothing and
#                          ci runs scripts/cloud_ci.sh alone.
#   IUT_LAKE_CACHE_PREFIX  object name prefix (default "lake/v1/")
#   IUT_LAKE_CACHE_PARTS   which archives to store: "deps iut" (default), "deps" or "iut"
#   IUT_LAKE_CACHE_BUDGET_BYTES
#                          if set, save refuses to upload when the archives it would keep in
#                          the store add up to more than this many bytes
#
# Archives, each split into parts of at most 256 MiB so that one failed transfer is retried
# alone, and each described by a metadata object with its SHA-256:
#   deps  .lake/packages/*/.lake/build, except Mathlib and the packages it pins
#   iut   .lake/build of this package
# The *.setup.json files that Lake writes into ir/ are left out: Lake writes them again
# before it compiles a module and does not read them to decide what is up to date, and
# they hold absolute paths of the machine that built them. They are a third of the bytes.
# Each save writes new object names, then switches a single manifest for deps and iut.
# The budget covers peak archive payload bytes under this prefix, including old generations.
# Retired chunks are emptied because a PAR cannot delete objects. Use one prefix per project;
# discontinue v1 writers before migrating it. Existing v1 archives remain readable.
#
# Correctness: Lake reuses a restored output only when the input hash recorded in its trace
# matches the current sources and toolchain, and rebuilds everything else. So a stale store
# costs time, not correctness.
# Trust: a restored .olean is not rechecked by the kernel. Only this project's sessions hold
# the URL, and only a passing run saves. restore prints the commit the outputs came from;
# a pull request that used the store records it. Before a release, run without the store.

set -euo pipefail

script_dir="$(cd -- "$(dirname -- "$0")" && pwd)"
cd "$(git rev-parse --show-toplevel)"

if ! command -v lake >/dev/null 2>&1 && [ -x "$HOME/.elan/bin/lake" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

log() { echo "lake_cache: $*"; }

parts="${IUT_LAKE_CACHE_PARTS:-deps iut}"
part_size=$((256 * 1024 * 1024))

need_tools() {
  local t
  for t in zstd sha256sum split python3; do
    if ! command -v "$t" >/dev/null 2>&1; then
      log "$t not found (zstd: apt-get install -y zstd); skipping $1"
      return 1
    fi
  done
}

# Build directories of the dependencies that `lake exe cache get` does not provide.
dep_build_dirs() {
  python3 - <<'EOF'
import json, os
skip = {"mathlib"}
try:
    with open(".lake/packages/mathlib/lake-manifest.json") as f:
        skip |= {p["name"].strip("«»") for p in json.load(f)["packages"]}
except FileNotFoundError:
    pass
root = ".lake/packages"
for name in sorted(os.listdir(root)) if os.path.isdir(root) else []:
    build = os.path.join(root, name, ".lake", "build")
    if name not in skip and os.path.isdir(build):
        print(build)
EOF
}

# pack_one NAME OUTDIR PATH...: archive the paths into OUTDIR/NAME.tar.zst.NNN parts and
# write OUTDIR/NAME.meta.
pack_one() {
  local name="$1" out="$2"
  shift 2
  local archive="$tmp/$name.tar.zst"
  # Leave extended attributes out. macOS tar would otherwise store each one (almost every
  # build output there has com.apple.provenance) as a pax header and, unless
  # COPYFILE_DISABLE is set, again as an AppleDouble "._" entry that GNU tar unpacks as a file.
  COPYFILE_DISABLE=1 tar -c -f - --no-xattrs --exclude="*.setup.json" "$@" |
    zstd -q -T0 -3 -o "$archive"
  local bytes sha count f commit saved toolchain key
  bytes="$(wc -c < "$archive" | tr -d ' ')"
  sha="$(sha256sum "$archive" | cut -d' ' -f1)"
  split -b "$part_size" -d -a 3 "$archive" "$archive."
  rm -f "$archive"
  local chunks=( "$archive".[0-9][0-9][0-9] )
  count="${#chunks[@]}"
  # Publish a fresh part count even when a directory from a larger previous pack is reused.
  for f in "$out/$name.tar.zst."[0-9][0-9][0-9]; do
    if [[ -e "$f" && ! -f "$tmp/${f##*/}" ]]; then rm -f -- "$f"; fi
  done
  mv -- "${chunks[@]}" "$out/"
  commit="$(git rev-parse HEAD)"
  saved="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  toolchain="$(cat lean-toolchain)"
  key="$(python3 "$script_dir/lake_cache_store.py" key)"
  {
    echo "format=2"
    echo "commit=$commit"
    echo "saved=$saved"
    echo "toolchain=$toolchain"
    echo "key=$key"
    echo "bytes=$bytes"
    echo "sha256=$sha"
    echo "parts=$count"
  } > "$out/$name.meta"
  log "$name: packed $# paths into $bytes bytes in $count parts, sha256 $sha"
}

pack() {
  local out="$1"
  need_tools pack || return 1
  mkdir -p "$out"
  local part
  for part in $parts; do
    case "$part" in
      deps)
        local dirs=() line
        dep_build_dirs > "$tmp/dirs"
        # bash 3.2 (macOS /bin/bash) has no mapfile; read line by line.
        while IFS= read -r line; do
          dirs+=("$line")
        done < "$tmp/dirs"
        if [ "${#dirs[@]}" -gt 0 ]; then
          pack_one deps "$out" "${dirs[@]}"
        else
          log "deps: no dependency outputs to pack"
        fi
        ;;
      iut)
        if [ -d .lake/build ]; then
          pack_one iut "$out" .lake/build
        else
          log "iut: .lake/build does not exist"
        fi
        ;;
      *) log "unknown part '$part'"; return 2 ;;
    esac
  done
}

case "${1:-}" in
  pack)
    [ -n "${2:-}" ] || { echo "usage: $0 pack DIR" >&2; exit 2; }
    tmp="$(mktemp -d "${TMPDIR:-/tmp}/lake-cache.XXXXXX")"
    trap 'rm -rf "$tmp"' EXIT
    pack "$2"
    ;;
  restore | save)
    if [[ -z "${IUT_LAKE_CACHE_URL:-}" ]]; then
      log "IUT_LAKE_CACHE_URL is not set; skipping $1"
      exit 0
    fi
    exec python3 "$script_dir/lake_cache_store.py" "$@"
    ;;
  ci)
    shift
    "$script_dir/lake_cache.sh" restore || log "restore failed; continuing with a full build"
    if ! tmp="$(mktemp -d "${TMPDIR:-/tmp}/lake-cache.XXXXXX")"; then
      log "cannot create a cache log directory; running CI directly"
      exec ./scripts/cloud_ci.sh "$@"
    fi
    trap 'rm -rf "$tmp"' EXIT
    set +e
    ./scripts/cloud_ci.sh "$@" 2>&1 | tee "$tmp/ci.log"
    result=("${PIPESTATUS[@]}")
    set -e
    [[ "${result[0]}" -eq 0 ]] || exit "${result[0]}"
    [[ "${result[1]}" -eq 0 ]] || { log "could not record the passing CI; skipping save"; exit 0; }
    if grep -q 'FAST PASS' "$tmp/ci.log"; then
      log "documentation-only fast path: nothing was built, nothing to save"
    else
      "$script_dir/lake_cache.sh" save || log "save failed; the check itself passed"
    fi
    ;;
  *)
    echo "usage: $0 restore [--force] | pack DIR | save | ci [cloud_ci.sh arguments]" >&2
    exit 2
    ;;
esac
