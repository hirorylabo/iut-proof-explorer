#!/usr/bin/env bash
# Modified in IUT Proof Explorer: once the libraries are built, the Lean audit runs start
# side by side instead of one after another. Every check of the original is kept, and any
# failing or killed run fails the script.

set -euo pipefail

repo_root="$(git rev-parse --show-toplevel)"
cd "$repo_root"

# Build what the audits import first, one target at a time, so that Lake never runs twice
# on the same workspace. After `lake build` these only replay.
lake build Iut4Sec1
if [[ -f Comparator/Challenge.lean ]]; then
  lake build Challenge
fi
# Corollary 3.12 variant strand (taxis #33): the same audit for the Iut library.
lake build Iut

tmp_dir="$(mktemp -d "${TMPDIR:-/tmp}/iut4-sec1-axioms.XXXXXX")"
pids=()
cleanup() {
  if [[ ${#pids[@]} -gt 0 ]]; then
    kill "${pids[@]}" 2>/dev/null || true
  fi
  rm -rf "$tmp_dir"
}
trap cleanup EXIT
manifest="$tmp_dir/compiled-manifest.txt"
visited="$tmp_dir/visited-manifest.txt"
iut_manifest="$tmp_dir/iut-compiled-manifest.txt"
iut_visited="$tmp_dir/iut-visited-manifest.txt"

# Each audit run only reads the built environment, so the runs can overlap.
# IUT_AUDIT_JOBS caps how many run at once (default: the number of cores; 1 runs them in turn).
max_jobs="${IUT_AUDIT_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 1)}"
if ! [[ "$max_jobs" =~ ^[1-9][0-9]*$ ]]; then
  echo "audit_axioms: IUT_AUDIT_JOBS must be a positive integer, got '$max_jobs'" >&2
  exit 2
fi
# `wait -n` needs bash 4.3; an older bash waits for the whole batch instead.
have_wait_n=0
if (( BASH_VERSINFO[0] > 4 || (BASH_VERSINFO[0] == 4 && BASH_VERSINFO[1] >= 3) )); then
  have_wait_n=1
fi
running=0

# start_audit NAME COMMAND...: run COMMAND in the background, with its output in NAME.log
# and its exit status in NAME.rc.
start_audit() {
  local name="$1"
  shift
  if (( running >= max_jobs )); then
    if (( have_wait_n )); then
      wait -n || true
      running=$((running - 1))
    else
      wait || true
      running=0
    fi
  fi
  ( set +e; "$@" >"$tmp_dir/$name.log" 2>&1; echo "$?" >"$tmp_dir/$name.rc" ) &
  pids+=("$!")
  running=$((running + 1))
}

# finish_audit NAME: print the output of a finished run and stop on its failure. A run
# without an exit status (killed, or out of memory) counts as a failure.
finish_audit() {
  local name="$1" rc
  cat "$tmp_dir/$name.log"
  rc="$(cat "$tmp_dir/$name.rc" 2>/dev/null || echo missing)"
  if [[ "$rc" != 0 ]]; then
    echo "audit_axioms: $name failed (exit status $rc)" >&2
    exit 1
  fi
}

# Longest runs first, so that the overlap shortens the total most.
# Each dependency audit writes the names it checks for comparison with the compiled manifest.
start_audit iut-audit env IUT_AUDIT_VISITED_OUTPUT="$iut_visited" \
  lake env lean scripts/AuditIutAxioms.lean
start_audit iut-manifest env IUT_AUDIT_MODE=manifest IUT_AUDIT_OUTPUT="$iut_manifest" \
  lake env lean scripts/AuditIutAxioms.lean
start_audit audit env IUT4_SEC1_AUDIT_VISITED_OUTPUT="$visited" \
  lake env lean scripts/AuditAxioms.lean
start_audit manifest env IUT4_SEC1_AUDIT_MODE=manifest IUT4_SEC1_AUDIT_OUTPUT="$manifest" \
  lake env lean scripts/AuditAxioms.lean
if [[ -f Comparator/Solution.lean ]]; then
  start_audit solution lake env lean scripts/AuditComparatorSolution.lean
fi
if [[ -f Comparator/Challenge.lean ]]; then
  # The comparator trusts the challenge's import closure: it must be statement-only and
  # free of sorryAx and of axioms other than propext, Classical.choice and Quot.sound.
  start_audit challenge lake env lean scripts/AuditComparatorChallenge.lean
fi
wait || true
pids=()

# Report in the order of the original script.
finish_audit manifest
finish_audit audit

if [[ ! -s "$manifest" || ! -s "$visited" ]]; then
  echo "audit_axioms: declaration coverage is empty" >&2
  exit 1
fi

if ! diff -u "$manifest" "$visited"; then
  echo "audit_axioms: compiled and visited declaration manifests differ" >&2
  exit 1
fi

echo "audit_axioms: manifest covers $(wc -l < "$manifest" | tr -d ' ') declaration(s)"

if [[ -f Comparator/Solution.lean ]]; then
  echo "audit_axioms: auditing Comparator/Solution.lean in its separate environment"
  finish_audit solution
fi

if [[ -f Comparator/Challenge.lean ]]; then
  echo "audit_axioms: auditing the trusted closure of Comparator/Challenge.lean"
  finish_audit challenge
fi

finish_audit iut-manifest
finish_audit iut-audit

if [[ ! -s "$iut_manifest" || ! -s "$iut_visited" ]]; then
  echo "audit_axioms: Iut declaration coverage is empty" >&2
  exit 1
fi

if ! diff -u "$iut_manifest" "$iut_visited"; then
  echo "audit_axioms: Iut compiled and visited declaration manifests differ" >&2
  exit 1
fi

echo "audit_axioms: Iut manifest covers $(wc -l < "$iut_manifest" | tr -d ' ') declaration(s)"
