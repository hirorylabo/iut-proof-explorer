# AGENTS.md — AI Agent Research & Verification Guide

This document defines the mandatory rules and workflows for AI research agents contributing to **IUT Proof Explorer**.

## 1. Mission & Honesty Boundaries

IUT Proof Explorer is an independent Lean 4 formalization research fork/continuation built on top of [`lana-agents/iut`](https://github.com/lana-agents/iut) (`Apache-2.0`).

1. **No fake proofs or weakened targets.** Never introduce `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `ofReduceBool`, `implemented_by`, or `unsafe` in any tracked `.lean` file (`scripts/audit_trust.sh` enforces this, including inside comments and docstrings — avoid using those tokens as standalone words in `.lean` files).
2. **Never weaken core definitions.** Do not modify `InitialThetaData`, `Corollary312Variant`, `Cor312VariantHolds`, `Wall`, `Wall.SSIneq`, `Comparator/Challenge.lean`, or `Comparator/config.json` to make a theorem easier to prove.
3. **Explicitly separate claims.**
   - `Comparator/Solution.lean` (`Iut.abc_of_cor312Variant`) verifies only the conditional implication `Cor312VariantHolds → ABC`. Never claim it proves `Cor312VariantHolds`, `Wall`, `SSIneq`, or the ABC conjecture.
   - Theorems about `Thm311Package`, `MultiContainer`, `EtaAlg`, or `LogThetaLattice` hold in those formal models/abstractions; distinguish them from statements proved for every genuine `D : InitialThetaData` and from claims in Mochizuki's IUT papers.
   - Any extra hypothesis must be explicit in the theorem signature.

## 2. Deduplication Before Starting Research

Before opening a new research track:

1. Read `RESEARCH.md`, `OPEN_PROBLEMS.md`, and `ROADMAP.md` to check what has already been proved, falsified, or documented.
2. Check upstream [`lana-agents/iut`](https://github.com/lana-agents/iut) (`main`, open issues, and branches) and `Iut/Multiradial/ROADMAP.md` so you do not duplicate active upstream MR0–MR30 milestones.
3. Check work outside this repository: run `./scripts/prior_art_check.sh --topic P<n> --review` (`P8` and `IND2` select the same question) and read the section for your problem in [`PRIOR_ART.md`](PRIOR_ART.md). Use `--discover` to search for work beyond the index. If a registered repository moved, read its new commits and [prior review decisions](prior-art/reviews.md) before writing Lean. If a result already exists elsewhere, reuse the pinned declaration or port or bridge it under the reuse policy in `PRIOR_ART.md` §2. Never copy code from GPL-licensed or unlicensed repositories.
4. Check the open issues labelled `claim` and the files under `attempts/P<n>/`. Do not start a target that an unexpired claim holds; claim yours as described in `CONTRIBUTING.md` ("Claim a target").
5. State clearly in `RESEARCH.md` (maintainers) or in your `attempts/` file what is genuinely new relative to upstream Lean code, the repositories in `PRIOR_ART.md`, and external literature.

## 3. Lean Environment & Fast Verification

The repository pins `leanprover/lean4:v4.32.0` and Mathlib `v4.32.0`.

- **Once per clone, before anything else**: `IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup`. It installs the toolchain if elan lacks it, fetches prebuilt Mathlib and the prebuilt outputs of the LANA dependencies and `Iut`, and checks that every default target is up to date. If the cache is missing or stale, it stops before a long build. See [Setup](README.md#setup). Never start a cold `lake build` of the whole project instead: it takes hours (6 h 43 min on an M1). Setup downloads about 2 GB and needs about 12 GB of free disk (16 GB if elan still has to install the toolchain), so tell your operator before you run it.
- **Before a commit**: `./scripts/local_check.sh` checks the `.lean` files that differ from `origin/main` (whitespace, trust tokens, root imports, `lake build --wfail` of those modules, and their axioms).
- In environments where `$HOME` is read-only or caches should remain local, set:
  ```bash
  export XDG_CACHE_HOME="$PWD/.cache-home"
  ```
- **Fast single-module check** (do not run competing `lake build` processes if one is already running):
  ```bash
  lake env lean path/to/Module.lean
  ```
- **Axiom check on every new theorem**:
  Verify that `#print axioms <decl>` prints only `[propext, Classical.choice, Quot.sound]` (or fewer).
- **Shell lint (`Prop` fields in structures)**:
  Prefer `def`, `theorem`, and `lemma` over adding new `Prop`-valued fields to `structure`/`class` definitions. Any new `structure` with `Prop` fields must pass `./scripts/shell_lint.sh --ratchet` (genuine mathematical definitions require explicit review in `scripts/shell_lint_allowlist.txt`).
- **Module registration**:
  Every `.lean` file under `Iut/` must be imported in `Iut.lean` (`lake exe mk_all --lib Iut --git --check`, copyright header preserved).

## 4. Mandatory Pre-Commit Audit Checklist

Before committing or claiming completion on any Lean or documentation change:

1. `./scripts/audit_trust.sh` passes (note: `audit_trust.sh` scans **all** tracked text files for machine-local home directory prefixes and credential patterns; use strictly repository-relative paths in all Markdown and Lean files).
2. `git diff --check` is clean.
3. Every new/modified Lean theorem compiles cleanly without warnings (`lake build --wfail` or full `./.orchestra/validation.sh` when ready).
4. `./scripts/shell_lint.sh --ratchet`, `./scripts/check_comparator_signature.sh`, and `./scripts/audit_axioms.sh` pass on the final commit.
5. `RESEARCH.md` records the exact commit SHA, theorem names, hypotheses, `#print axioms` output, and any failed/falsified hypotheses.

## 5. Repository & Git Hygiene

- Preserve upstream `LICENSE` (`Apache-2.0`), copyright headers, and attribution to LANA Project / upstream authors.
- Never commit `.lake/`, `.cache-home/`, `.pi/`, credentials, or temporary logs.
- Never push or open PRs to upstream `lana-agents/iut`, change repository visibility, or force-push shared research branches without explicit instruction.
