#!/usr/bin/env bash
# Run the full gate set of CONTRIBUTING.md section 3 on this machine, in place of
# GitHub Actions. Meant for a Claude cloud session; any machine with elan works.
#
# Steps, in the order of .github/workflows/lean_action_ci.yml:
#   1. whitespace of the changes since the merge base with BASE (git diff --check)
#   2. .orchestra/validation.sh: root imports, Mathlib cache, lake build --wfail,
#      shell lint, comparator signature, trust audit, axiom audit
#
# Usage:
#   ./scripts/cloud_ci.sh                  # BASE = origin/main
#   ./scripts/cloud_ci.sh origin/BRANCH    # another base
#   ./scripts/cloud_ci.sh --full [BASE]    # never take the documentation-only fast path
#
# Fast path: when some files changed since the merge base but none of them can change
# the Lean build or the gates (only Markdown, prior-art/*.tsv or .github/ files), the Lean
# environment is the one the base already passed with, so only the whitespace check
# and ./scripts/audit_trust.sh run. Use --full to run everything anyway.
#
# Time: `lake exe cache get` downloads Mathlib, but the 15 pinned LANA dependencies
# and Iut itself are built from source. On 4 cores a cold run took over 4 hours on
# 2026-12-02, and 9.5 hours of wall time in five parts on 2026-12-04: a Claude cloud
# session stops a background command after 2 hours and the modules being built at
# that moment start over, so rerun the same command; the build is incremental.
# A rerun in a checkout that has built before took 11 minutes (2026-12-04): about
# 15 seconds to replay the build, then the axiom audits of scripts/audit_axioms.sh,
# which run side by side (29 minutes one after another). Every output line is
# prefixed with the elapsed time, so the slow steps can be read off the log.
#
# The working tree must be clean. Record the printed commit and result in the pull
# request before merging.

set -euo pipefail

full=0
if [ "${1:-}" = "--full" ]; then
  full=1
  shift
fi
base="${1:-origin/main}"

cd "$(git rev-parse --show-toplevel)"

start="$(date +%s)"
stamp() {
  local s=$(( $(date +%s) - start ))
  printf '%d:%02d:%02d' $((s / 3600)) $((s % 3600 / 60)) $((s % 60))
}
log() { echo "[$(stamp)] cloud_ci: $*"; }

case "$base" in
  origin/*) git fetch -q origin "${base#origin/}" ;;
esac

head_sha="$(git rev-parse HEAD)"
merge_base="$(git merge-base "$base" HEAD)"

log "head $head_sha, base $base (merge base $(git rev-parse --short "$merge_base"))"

log "[1/2] whitespace in the changes under test"
git diff --check "$merge_base" HEAD

# Files whose change cannot affect the Lean build or the gates.
changed="$(git diff --name-only "$merge_base" HEAD)"
build_inputs="$(printf '%s\n' "$changed" |
  grep -v -E '^$|\.md$|^prior-art/[^/]+\.tsv$|^\.github/' || true)"
if [ "$full" = 0 ] && [ -n "$changed" ] && [ -z "$build_inputs" ]; then
  if [ -n "$(git status --porcelain)" ]; then
    echo "The working tree is not clean. Commit changes or discard if temporary."
    exit 1
  fi
  log "[2/2] fast path: no Lean or build input changed since the merge base"
  ./scripts/audit_trust.sh
  log "FAST PASS at $head_sha (documentation-only change; the Lean gates of $(git rev-parse --short "$merge_base") apply)"
  exit 0
fi

if ! command -v lake >/dev/null 2>&1 && [ -x "$HOME/.elan/bin/lake" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
  echo "cloud_ci: lake not found. Install elan first:" >&2
  echo "  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none" >&2
  exit 2
fi

log "[2/2] .orchestra/validation.sh"
bash .orchestra/validation.sh 2>&1 | while IFS= read -r line; do
  printf '[%s] %s\n' "$(stamp)" "$line"
done

log "PASS at $head_sha in $(stamp)"
