#!/usr/bin/env bash
# Fast local iteration on a machine that keeps .lake between runs (for example an
# Apple silicon laptop), in place of rebuilding from a fresh container every time.
#
# Built from source, the 15 pinned LANA dependencies and Iut take hours (6 h 43 min on an
# M1). `setup` fetches prebuilt outputs instead, and afterwards Lake rebuilds only what
# changed, so checking the modules you touched takes seconds to minutes. This script
# checks just those modules; the full gate set stays with scripts/cloud_ci.sh, which
# `full` runs on this machine.
#
# Usage:
#   ./scripts/local_check.sh setup               # once, in a fresh clone: see below
#   ./scripts/local_check.sh [FILE.lean ...]     # paths may be absolute or relative to the caller
#   ./scripts/local_check.sh --all [FILE ...]    # the same, then `lake build --wfail` of all
#                                                # default targets (incremental)
#   ./scripts/local_check.sh full [BASE]         # the full gate set: scripts/cloud_ci.sh
#   ./scripts/local_check.sh prune               # delete Lake's per-module *.setup.json files
#
# setup, one command from a fresh clone to a checkout where every default target is up to
# date, timing each stage:
#   1. preflight: native arm64 shell on macOS, git, curl, tar, zstd and python3, and free
#      disk (about 12 GiB for a fresh clone, 4 GiB more without the toolchain);
#      then, if elan does not have the pinned toolchain yet, scripts/lean_toolchain_fetch.py
#      installs it over parallel range requests (elan alone uses one slow connection)
#   2. fetch, in parallel: `lake exe cache get` (clones the dependencies, then Mathlib)
#      and scripts/lake_cache_fetch.py, which downloads the prebuilt outputs of the LANA
#      dependencies and Iut (about 1 GB) with 32 parallel range requests and checks
#      their SHA-256
#   3. unpack them into .lake
#   4. `lake build --no-build`; if anything is out of date (the outputs come from an older
#      commit, or there were none), `lake build --wfail` builds only that
#   5. reproduce the two theorems of .github/README.md and print their axioms
#   6. print a record (revision, machine, cache SHA-256, stage times, rebuilt jobs,
#      axioms) and save it to .lake/setup/record.md, ready to paste into a report
# A checkout that is already up to date skips stages 2-3. IUT_SETUP_BUILD=0 fails when a
# source build would be needed. The outputs come from the GitHub release "lake-cache" (see
# scripts/lake_cache_fetch.py for IUT_LAKE_CACHE_URL and the other sources). Restored
# .olean files are not rechecked by the kernel; the gates (`full`) still decide merges.
#
# prune: Lake writes .lake/**/<Module>.setup.json (the absolute path of every transitive
# import artifact) right before it runs Lean on a module and does not read it afterwards;
# it is not part of the build trace. After the first full build these files took 12.4 GB
# of the 24 GB in .lake. Deleting them leaves every target up to date (checked with
# `lake build --no-build`); Lake writes a module's file again the next time it rebuilds it.
#
# A check of the touched files runs, in order:
#   1. git diff --check of the changes since the merge base with the base branch
#   2. scripts/audit_trust.sh (trust tokens, machine-local paths, credentials)
#   3. each new Iut/Iut4Sec1 module is imported by its root file
#   4. lake build --wfail of the touched library modules (and whatever they import)
#   5. lake env lean of touched files that are not library modules (scripts/*.lean)
#   6. the axioms of every public declaration in the touched library modules:
#      only propext, Classical.choice and Quot.sound are allowed
# With no FILE, the touched files are the .lean files that differ from the merge base
# with the base branch, committed or not, plus untracked ones. A pass here is not the
# full gate: before merging, run `full` (or scripts/cloud_ci.sh) on a clean tree.
#
# Environment:
#   IUT_BASE          base branch for the default file list
#                     (default origin/main)
#   IUT_LEAN_THREADS  exported as LEAN_NUM_THREADS: the thread count of each Lean process
#                     and of Lake's worker pool, which caps the number of Lean processes
#                     Lake runs at once. Unset: 4 on Apple silicon with at most 16 GiB of
#                     memory, otherwise Lake's default (one per core). On an M1 (4P+4E,
#                     16 GiB), elaborating 16 fixed Iut modules took 72-74 s with 4, 67-85 s
#                     with 6, 92-109 s with 8 and 113 s with 2 (2026-12-05).

set -euo pipefail

readonly default_base="origin/main"
# Lean name literals, written into the generated audit file as is.
# shellcheck disable=SC2016
readonly allowed_axioms='``propext, ``Quot.sound, ``Classical.choice'

readonly invocation_dir="$PWD"
cd -P "$(git rev-parse --show-toplevel)"

if ! command -v lake >/dev/null 2>&1 && [ -x "$HOME/.elan/bin/lake" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
  echo "local_check: lake not found. Install elan first, for example with Homebrew:" >&2
  echo "  brew install elan-init && elan-init -y --default-toolchain none" >&2
  exit 2
fi

# Same cache location as .orchestra/validation.sh, so the Mathlib cache is downloaded once.
export XDG_CACHE_HOME="$PWD/.cache-home"

readonly small_mac_threads=4
readonly small_mac_max_bytes=$((16 * 1024 * 1024 * 1024))
# setup keeps its working files and its record here (.lake is ignored by git).
readonly setup_dir=".lake/setup"
# Free disk that setup needs, measured on an M1 (2026-12-06): a fresh clone peaked at about
# 11 GiB (dependency clones and Mathlib, the LANA and Iut outputs, and the archives until
# they are unpacked), and installing the toolchain added about 3 GiB. Setup stops when
# less is free; IUT_SETUP_MIN_FREE_GIB sets the requirement instead (0 skips the check).
readonly setup_fetch_gib=12
readonly setup_toolchain_gib=4
# Set by fetch_in_parallel: the status of scripts/lake_cache_fetch.py fetch.
fetch_status=0
# What each reproduced theorem must print (grep basic regular expression).
readonly standard_axioms_line='depends on axioms: \[propext, Classical.choice, Quot.sound\]$'

# The measured default for small Apple silicon machines (see IUT_LEAN_THREADS above).
default_lean_threads() {
  local mem
  [ "$(uname -sm)" = "Darwin arm64" ] || return 0
  mem="$(sysctl -n hw.memsize 2>/dev/null || echo 0)"
  if [ "$mem" -gt 0 ] && [ "$mem" -le "$small_mac_max_bytes" ]; then
    echo "$small_mac_threads"
  fi
}

lean_threads="${IUT_LEAN_THREADS:-$(default_lean_threads)}"
if [ -n "$lean_threads" ]; then
  export LEAN_NUM_THREADS="$lean_threads"
fi

base="${IUT_BASE:-$default_base}"
script_start="$(date +%s)"

log() { echo "local_check: $*"; }

step() {
  local label="$1"
  shift
  local start
  start="$(date +%s)"
  log "$label"
  "$@"
  log "$label: done in $(( $(date +%s) - start )) s"
}

# The module name of a library source file, or nothing for a file outside the libraries.
module_of() {
  local path="$1"
  case "$path" in
    Comparator/*.lean) path="${path#Comparator/}" ;;
    Iut.lean | Iut/*.lean | Iut4Sec1.lean | Iut4Sec1/*.lean) ;;
    *) return 0 ;;
  esac
  path="${path%.lean}"
  echo "${path//\//.}"
}

# Iut and Iut4Sec1 modules are subject to the standard-axioms audit; the comparator
# roots are audited by scripts/audit_axioms.sh in their separate environments.
is_audited_module() {
  case "$1" in
    Iut | Iut.* | Iut4Sec1 | Iut4Sec1.*) return 0 ;;
    *) return 1 ;;
  esac
}

merge_base() {
  case "$base" in
    origin/*) git fetch -q origin "${base#origin/}" 2>/dev/null || true ;;
  esac
  git merge-base "$base" HEAD
}

touched_files() {
  local mb="$1"
  git diff -z --name-only --diff-filter=ACMR "$mb" -- '*.lean'
  git ls-files -z --others --exclude-standard -- '*.lean'
}

check_root_import() {
  local module="$1" root
  case "$module" in
    Iut4Sec1.*) root="Iut4Sec1.lean" ;;
    Iut.*) root="Iut.lean" ;;
    *) return 0 ;;
  esac
  if ! grep -Fxq "import $module" "$root"; then
    echo "local_check: $module is not imported by $root" >&2
    return 1
  fi
}

# Writes a Lean file that imports the modules and audits their public declarations.
write_axiom_audit() {
  local out="$1"
  shift
  local module names=""
  {
    echo "import Lean.Util.CollectAxioms"
    for module in "$@"; do echo "import $module"; done
    echo
    echo "open Lean Elab Command"
    echo
    for module in "$@"; do names="$names\`$module, "; done
    echo "private def auditedModules : List Name := [${names%, }]"
    echo "private def allowedAxioms : List Name := [$allowed_axioms]"
    cat <<'LEAN'

run_cmd liftCoreM do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut violations : Array String := #[]
  for h : moduleIdx in *...env.header.moduleNames.size do
    let moduleName := env.header.moduleNames[moduleIdx]
    if auditedModules.contains moduleName then
      for declName in env.header.moduleData[moduleIdx]!.constNames do
        if !isPrivateName declName && !isReservedName env declName then
          audited := audited + 1
          let forbidden := (← collectAxioms declName).filter (!allowedAxioms.contains ·)
          unless forbidden.isEmpty do
            violations := violations.push s!"{declName}: {forbidden.toList}"
  unless violations.isEmpty do
    throwError "disallowed axioms:\n{String.intercalate "\n" violations.toList}"
  logInfo m!"local_check: {audited} public declaration(s) use only standard axioms"
LEAN
  } > "$out"
}

audit_axioms_of() {
  local tmp_dir
  tmp_dir="$(mktemp -d "${TMPDIR:-/tmp}/iut-local-axioms.XXXXXX")"
  write_axiom_audit "$tmp_dir/AuditTouched.lean" "$@"
  local status=0
  lake env lean "$tmp_dir/AuditTouched.lean" || status=$?
  rm -rf "$tmp_dir"
  return "$status"
}

check_touched() {
  local mb file module
  mb="$(merge_base)"
  local files=()
  if [ "$#" -eq 0 ]; then
    while IFS= read -r -d '' file; do files+=("$file"); done < <(touched_files "$mb")
  else
    for file in "$@"; do
      case "$file" in
        /*) ;;
        *) file="$invocation_dir/$file" ;;
      esac
      file="$(realpath "$file")"
      files+=("${file#"$PWD"/}")
    done
  fi
  step "[1/6] git diff --check since $(git rev-parse --short "$mb")" git diff --check "$mb"
  step "[2/6] scripts/audit_trust.sh" ./scripts/audit_trust.sh
  if [ "${#files[@]}" -eq 0 ]; then
    log "no touched .lean files (base $base)"
    return 0
  fi
  local modules=() audited=() others=()
  for file in "${files[@]}"; do
    [ -f "$file" ] || { echo "local_check: no such file: $file" >&2; return 1; }
    module="$(module_of "$file")"
    if [ -z "$module" ]; then others+=("$file"); continue; fi
    modules+=("$module")
    if is_audited_module "$module"; then audited+=("$module"); fi
  done
  log "touched: ${files[*]}"
  if [ "${#modules[@]}" -gt 0 ]; then
    for module in "${modules[@]}"; do check_root_import "$module"; done
    log "[3/6] root imports: ok"
    step "[4/6] lake build --wfail ${modules[*]}" \
      lake build --wfail "${modules[@]/#/+}"
  fi
  for file in ${others[@]+"${others[@]}"}; do
    step "[5/6] lake env lean $file" lake env lean "$file"
  done
  if [ "${#audited[@]}" -gt 0 ]; then
    step "[6/6] axioms of ${audited[*]}" audit_axioms_of "${audited[@]}"
  fi
}

setup_preflight() {
  if [ "$(sysctl -n sysctl.proc_translated 2>/dev/null || echo 0)" = 1 ]; then
    echo "local_check: running under Rosetta; use a native arm64 shell and toolchain" >&2
    return 1
  fi
  local tool missing=""
  for tool in git curl tar zstd python3; do
    command -v "$tool" >/dev/null 2>&1 || missing="$missing $tool"
  done
  if [ -n "$missing" ]; then
    echo "local_check: missing:$missing (macOS: brew install$missing)" >&2
    return 2
  fi
  local need free_kib
  need="${IUT_SETUP_MIN_FREE_GIB:-$(setup_disk_need_gib)}"
  free_kib="$(df -Pk . | awk 'NR == 2 { print $4 }')"
  if [ "${free_kib:-0}" -lt $((need * 1024 * 1024)) ]; then
    echo "local_check: $((free_kib / 1024 / 1024)) GiB free, but setup needs about $need GiB" \
      "here; free some space, or set IUT_SETUP_MIN_FREE_GIB" >&2
    return 3
  fi
}

toolchain_installed() {
  local name
  [ -f lean-toolchain ] || return 0
  name="$(tr -d '[:space:]' < lean-toolchain)"
  name="${name//\//--}"
  [ -d "${ELAN_HOME:-$HOME/.elan}/toolchains/${name//:/---}" ]
}

# GiB of free disk this checkout's setup needs: nothing if it is set up and elan has the
# toolchain.
setup_disk_need_gib() {
  local need=0
  [ -d .lake/packages/mathlib/.lake/build ] || need=$((need + setup_fetch_gib))
  toolchain_installed || need=$((need + setup_toolchain_gib))
  echo "$need"
}

# Appends "<stage>\t<seconds since START>" to the timing file.
record_time() {
  printf '%s\t%s\n' "$1" "$(($(date +%s) - $2))" >> "$setup_dir/timings.tsv"
}

jobs_of() {
  grep -oE '[0-9]+ jobs' "$1" | tail -n 1 | grep -oE '[0-9]+' || echo "?"
}

# The two theorems of .github/README.md, with their axioms.
reproduce() {
  lake env lean --stdin <<'LEAN'
import Iut.WallEquiv.Ind2Fidelity
#print axioms Iut.WallEquiv.gap_pos
#print axioms Iut.WallEquiv.Ind2Fidelity.gapOpenStable_eq_zero
LEAN
}

# Builds what is out of date and writes status, jobs and rebuilt (key=value) to FACTS.
build_missing() {
  local facts="$1" out="$setup_dir/build.log" status=0
  if lake build --no-build > "$out" 2>&1; then
    printf 'status=up-to-date\njobs=%s\nrebuilt=0\n' "$(jobs_of "$out")" > "$facts"
    log "every default target is up to date ($(jobs_of "$out") jobs); nothing to build"
    return 0
  fi
  if [ "${IUT_SETUP_BUILD:-1}" = 0 ]; then
    printf 'status=out of date, not built (IUT_SETUP_BUILD=0)\nrebuilt=0\n' > "$facts"
    log "some targets are out of date; IUT_SETUP_BUILD=0, so nothing is built"
    return 1
  fi
  log "building what is out of date: lake build --wfail"
  lake build --wfail 2>&1 | tee "$out" || status=$?
  printf 'status=%s\njobs=%s\nrebuilt=%s\n' \
    "$([ "$status" -eq 0 ] && echo built || echo "build failed (exit $status)")" \
    "$(jobs_of "$out")" "$(grep -c '] Built ' "$out" || true)" > "$facts"
  return "$status"
}

# Stage 2: `lake exe cache get` and the download of the prebuilt outputs, side by side.
# Exits the script if `lake exe cache get` fails. Sets fetch_status to the downloader's
# status: 0, or 4 when the source has no outputs for this checkout.
fetch_in_parallel() {
  local t fetch_pid mathlib_status=0
  t="$(date +%s)"
  log "fetching the Mathlib cache and the prebuilt outputs in parallel"
  (
    s="$(date +%s)"
    child=""
    # Killing this subshell (the EXIT trap below) must stop the download too.
    trap 'if [ -n "$child" ]; then kill "$child" 2>/dev/null; fi; exit 143' TERM
    python3 scripts/lake_cache_fetch.py fetch "$setup_dir/stage" > "$setup_dir/fetch.log" 2>&1 &
    child=$!
    rc=0
    wait "$child" || rc=$?
    echo "$(($(date +%s) - s))" > "$setup_dir/fetch.seconds"
    exit "$rc"
  ) &
  fetch_pid=$!
  # shellcheck disable=SC2064 # expand fetch_pid now
  trap "kill $fetch_pid 2>/dev/null || true" EXIT
  log "lake exe cache get (dependency clones, then Mathlib)"
  lake exe cache get || mathlib_status=$?
  record_time mathlib "$t"
  if [ "$mathlib_status" -ne 0 ]; then
    echo "local_check: lake exe cache get failed (exit $mathlib_status)" >&2
    exit 1
  fi
  # Show the downloader's progress every 10 s while it runs on after Mathlib.
  local shown="" latest ticks=0
  while kill -0 "$fetch_pid" 2>/dev/null; do
    latest="$(tail -n 1 "$setup_dir/fetch.log" 2>/dev/null || true)"
    if [ $((ticks % 10)) -eq 0 ] && [ -n "$latest" ] && [ "$latest" != "$shown" ]; then
      echo "  $latest"
      shown="$latest"
    fi
    ticks=$((ticks + 1))
    sleep 1
  done
  fetch_status=0
  wait "$fetch_pid" || fetch_status=$?
  trap - EXIT
  printf 'outputs\t%s\n' "$(cat "$setup_dir/fetch.seconds" 2>/dev/null || echo '?')" \
    >> "$setup_dir/timings.tsv"
  record_time fetch "$t"
  echo "local_check: prebuilt outputs (scripts/lake_cache_fetch.py):"
  sed 's/^/  /' "$setup_dir/fetch.log"
}

run_setup() {
  local started t
  started="$(date +%s)"
  rm -rf "$setup_dir"
  mkdir -p "$setup_dir"
  t="$(date +%s)"
  setup_preflight
  record_time preflight "$t"
  # Before the first `lake`, which would make elan download the toolchain over one
  # connection.
  t="$(date +%s)"
  if [ "${IUT_SETUP_TOOLCHAIN:-1}" != 0 ]; then
    python3 scripts/lean_toolchain_fetch.py ||
      log "could not prefetch the toolchain; elan downloads it on the first lake call"
  fi
  record_time toolchain "$t"
  if [ -d .lake/packages/mathlib/.lake/build ] && lake build --no-build >/dev/null 2>&1; then
    log "this checkout is already up to date; skipping the fetch"
  else
    fetch_in_parallel
    if [ "$fetch_status" -eq 0 ]; then
      t="$(date +%s)"
      step "unpack the prebuilt outputs" python3 scripts/lake_cache_fetch.py install "$setup_dir/stage"
      record_time unpack "$t"
    elif [ "$fetch_status" -eq 4 ]; then
      log "no prebuilt outputs for this checkout (see above); the LANA dependencies and" \
        "Iut would be built from source, which takes hours (IUT_SETUP_BUILD=0 stops before)"
    else
      echo "local_check: fetching the prebuilt outputs failed (exit $fetch_status, see above);" \
        "run setup again" >&2
      exit 1
    fi
  fi
  local failed=0
  t="$(date +%s)"
  build_missing "$setup_dir/build.facts" || failed=1
  record_time build "$t"
  t="$(date +%s)"
  local standard=0
  if reproduce > "$setup_dir/reproduce.log" 2>&1; then
    standard="$(grep -c "$standard_axioms_line" "$setup_dir/reproduce.log" || true)"
  fi
  if [ "$standard" != 2 ]; then
    log "the reproduction check failed: the two theorems must report exactly the standard" \
      "axioms"
    sed 's/^/  /' "$setup_dir/reproduce.log"
    failed=1
  fi
  record_time reproduce "$t"
  record_time total "$started"
  python3 scripts/setup_record.py "$setup_dir/timings.tsv" "$setup_dir/stage" \
    "$setup_dir/build.facts" "$setup_dir/reproduce.log" > "$setup_dir/record.md"
  echo
  cat "$setup_dir/record.md"
  echo
  log "record saved to $setup_dir/record.md; paste it into a reproduction report"
  if grep -q '^status=built' "$setup_dir/build.facts"; then
    run_prune
  fi
  return "$failed"
}

run_prune() {
  local dir count=0
  local dirs=()
  for dir in .lake/build/ir .lake/packages/*/.lake/build/ir; do
    if [ -d "$dir" ]; then dirs+=("$dir"); fi
  done
  if [ "${#dirs[@]}" -gt 0 ]; then
    # The batched -exec propagates rm failures on both BSD and GNU find.
    count="$(find "${dirs[@]}" -type f -name '*.setup.json' -exec rm {} + -print0 |
      LC_ALL=C tr -cd '\000' | wc -c | tr -d ' ')"
  fi
  log "deleted $count *.setup.json file(s) under .lake"
  step "lake build --no-build (every default target must still be up to date)" \
    lake build --no-build
}

main() {
  case "${1:-}" in
    -h | --help)
      sed -n '2,/^set -euo/p' "$0" | sed '$d' | sed 's/^# \{0,1\}//'
      return 0
      ;;
  esac
  log "LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-unset (one per core)}"
  case "${1:-}" in
    setup) run_setup ;;
    prune) run_prune ;;
    full) shift; exec ./scripts/cloud_ci.sh "$@" ;;
    --all)
      shift
      check_touched "$@"
      step "lake build --wfail (all default targets)" lake build --wfail
      ;;
    *) check_touched "$@" ;;
  esac
  log "PASS in $(( $(date +%s) - script_start )) s"
}

main "$@"
