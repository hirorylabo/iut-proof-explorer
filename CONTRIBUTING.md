# Contributing to IUT Proof Explorer

A correction to a mathematical statement, a pointer to earlier work, a small Lean lemma or a scoped counterexample can each move this project forward. Review is best-effort and volunteer-run. Human and agent-assisted submissions use the same criteria. A maintainer checks the formal statement against the intended mathematics and reruns the applicable Lean checks before merging.

**For a source or attribution correction**, open one issue in this fork with the *Report a source or attribution correction* form. Give the declaration or file and revision, the paper section or earlier code, and the hypothesis or attribution that should change. An explanation in mathematical prose is sufficient. Optionally tell us what you understood the result to establish so we can fix a misleading summary. [Worked example](.github/README.md) · [Open an issue](https://github.com/hirorylabo/iut-proof-explorer/issues/new)

## 1. Scope and Relationship to Upstream

IUT Proof Explorer is an independent research fork/continuation of [`lana-agents/iut`](https://github.com/lana-agents/iut) (`Apache-2.0`). It is not affiliated with or endorsed by the LANA Project.

- Upstream `lana-agents/iut` covers the main `Cor312VariantHolds → ABC` implication, `Iut4Sec1`, and the MR0–MR30 multiradial reconstruction roadmap (`Iut/Multiradial/ROADMAP.md`). Do not duplicate active upstream milestones.
- **IUT Proof Explorer** covers complementary, under-explored proof paths, obstructions, and structural theorems around `Iut.Wall`, `Iut.WallEquiv`, `Iut.Concrete`, `Ind2` indeterminacies, container log-volumes, and non-derivability barriers.
- Preserve all upstream copyright notices, Apache-2.0 license headers, and author attributions.
- Send pull requests to this repository. Do not open PRs or issues on upstream `lana-agents/iut` about this fork's work.
- **Honesty boundary:** nothing here verifies IUT or proves `Cor312VariantHolds`, `Iut.Wall`, `Wall.SSIneq`, or the ABC conjecture. Do not describe a contribution as doing so.

## 2. Contribute a lemma or counterexample

Use a clone of the project with `main` available as `origin/main`. If you cloned your own fork, set `IUT_BASE` to the fetched upstream branch for local checks. Submit changes to the Explorer’s `main` branch. The [Japanese guide](docs/ja.md) also describes the review process.

1. **Set up once** (`elan` picks up `lean-toolchain` = `leanprover/lean4:v4.32.0`; the script needs git, curl, tar, `zstd` and python3):
   ```bash
   IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup
   ```
   It fetches the Mathlib cache and the prebuilt outputs of the 15 pinned LANA dependencies and `Iut` in parallel, checks their SHA-256, confirms with `lake build --no-build` that the targets are current, reproduces the two theorems of the [review page](.github/README.md) and prints a record of every stage. If a build is needed, the command above stops. Omit `IUT_SETUP_BUILD=0` to allow it. Built from source, the dependencies and `Iut` take over 4 hours on 4 cloud cores and 6 h 43 min on an M1. Your first contribution can be the record itself: see [Setup](README.md#setup). [Measured setup and build costs](Plans/LocalBuildAcceleration.md)
2. **Pick one target** from [`OPEN_PROBLEMS.md`](OPEN_PROBLEMS.md), either a whole problem or one sub-lemma. Check the [research log](RESEARCH.md) and [roadmap](ROADMAP.md) for earlier attempts. Look up your problem in the [external work index](PRIOR_ART.md) and run `./scripts/prior_art_check.sh --topic P8 --review` with your problem number. Use `--discover` to look for new repositories. A link to an existing declaration with its hypotheses and the remaining local comparison is a useful contribution on its own. Then read `attempts/P<n>/` and [claim the target](#claim-a-target) so that no one else starts the same statement. [Worked examples](prior-art/reviews.md)
3. **State the claim** with its domain and hypotheses. If you use a coding agent, the [optional starter prompt](README.md#run-a-small-example-or-contribute-a-lemma) and [agent instructions](AGENTS.md) give it the same scope.
4. **Verify fast, locally:**
   ```bash
   lake build --wfail +Iut.WallEquiv.Ind2Fidelity
   ./scripts/audit_trust.sh
   git diff --check
   ```
   The build line uses a real module as an example. Use the module you changed when preparing a PR. Temporarily add `#print axioms YourTheorem` to a Lean input and confirm that the output is only `[propext, Classical.choice, Quot.sound]` (or fewer). Remove the line before committing. `./scripts/local_check.sh` runs all of this for the `.lean` files that differ from `origin/main`, including the axiom audit of their public declarations. With Claude Code, the project skills `claim`, `check` and `pr` (`.claude/skills/`) follow these steps, and `.mcp.json` offers the `lean-lsp` language server for the edit loop.
5. **Open a PR** using the template in section 6. Before merge, a maintainer runs `./scripts/cloud_ci.sh` (section 3) on a clean checkout. A PR that changes only Markdown, `prior-art/*.tsv` or `.github/` files takes the script's fast path (whitespace check and `./scripts/audit_trust.sh` only, seconds); anything else, or `--full`, runs the full Lean build and the audits. In a fresh checkout that takes hours (4 cores, 2026-12-04: 9.5 hours of wall time in five resumed 2-hour parts); in a checkout that has built before it took 11 minutes on 4 cloud cores (2026-12-04), almost all of it the axiom audits, which run side by side. (A warm M1 run took 14 minutes on 2026-12-05 with the audits still one after another.) GitHub Actions does not run on pushes or PRs; the workflow is kept for manual runs only.

**Stopping partway through a proof?** A partial result is still useful. Commit only code that compiles with no placeholders, and add a file under [`attempts/`](attempts/README.md) giving the exact remaining goal, the approaches you tried, and why they failed. The next session can resume from there. Maintainers fold merged results into `RESEARCH.md`.

<a id="claim-a-target"></a>

### Claim a target

A claim keeps two people, or two agents, from proving the same statement at the same time.

- **Check first.** Search the open issues labelled `claim` for your problem and read `attempts/P<n>/`. If someone holds the target, comment on their claim instead of starting a parallel attempt.
- **Claim.** Open an issue with the *Claim a target* form and give the exact Lean statement you will prove or refute. Hold one open claim at a time; an agent session counts as its operator's claim.
- **Keep it alive.** A claim lapses 72 hours after its last progress comment. A progress comment says what compiles and what the current goal is.
- **Take over a lapsed claim.** Say so in a comment on the lapsed claim, then open your own claim that links it. Start from the earlier attempt file if there is one.
- **Finish.** Link the claim from your pull request (`Closes #<n>`), or close it with a link to your attempt file. A refuted statement or a recorded dead end is a valid way to close a claim.

Ideas that are not ready for a claim go in an issue with the *Propose an idea or a route* form.

## 3. Acceptance Criteria for Contributions

Every Lean contribution must satisfy all of the following gates:

1. **Zero trust violations (`./scripts/audit_trust.sh`)**:
   - No `sorry`, `admit`, `axiom`, `constant`, `native_decide`, `ofReduceBool`, `implemented_by`, or `unsafe` anywhere in `.lean` files, including comments and docstrings. The only exception is the single reviewed placeholder in `Comparator/Challenge.lean`.
   - No machine-local absolute user paths or credential-like tokens in any tracked text file. Use repository-relative paths only.
2. **Standard axioms only (`./scripts/audit_axioms.sh` and `#print axioms`)**:
   - Every public declaration in `Iut` and `Iut4Sec1` may depend only on `propext`, `Classical.choice`, and `Quot.sound`.
3. **No hidden shells (`./scripts/shell_lint.sh --ratchet`)**:
   - No unreviewed `Prop`-valued fields in `structure` or `class` definitions in `Iut`'s import closure. Prefer `def` / `theorem` / `lemma`.
4. **Clean full build & root imports**:
   - All modules under `Iut/` are listed in `Iut.lean` (`lake exe mk_all --lib Iut --git --check`; `.orchestra/validation.sh` also runs this check).
   - `lake build --wfail` builds with zero warnings.
5. **Comparator integrity (`./scripts/check_comparator_signature.sh`)**:
   - `Comparator/Challenge.lean`, `Comparator/Solution.lean`, and `Comparator/config.json` remain untouched and passing.
6. **No weakened targets**:
   - Do not modify `InitialThetaData`, `Corollary312Variant`, `Cor312VariantHolds`, `Wall`, or `Wall.SSIneq` to make a theorem easier to prove. Every extra hypothesis must appear explicitly in the theorem signature.
7. **Accurate documentation**:
   - Module docstrings and `RESEARCH.md` state each new theorem's hypotheses, its domain of validity (genuine `InitialThetaData`, a `Thm311Package` / `MultiContainer` model, or a paper heuristic), and its relationship to IUT I–IV and `[LANA]`.

## 4. Negative Results and Counterexamples

Counterexamples, separation theorems, non-derivability proofs, and formalizations showing why a naive proof route fails are **first-class research outputs** when:

- The statement is formally proved in Lean without modifying existing definitions (`Wall`, `SSIneq`, `Corollary312Variant`, `InitialThetaData`).
- The documentation states the counterexample's scope explicitly (e.g., `Thm311Package` abstraction vs. genuine `InitialThetaData`).

## 5. Pull Request / Commit Checklist

- [ ] New `.lean` files have the standard Apache-2.0 header and are registered in `Iut.lean`.
- [ ] `lake env lean` passes on every new or modified module, with no warnings.
- [ ] `./scripts/audit_trust.sh` and `git diff --check` pass.
- [ ] `#print axioms` output for new main theorems is recorded in `RESEARCH.md` or the PR description.
- [ ] An `attempts/P<n>/` file records the outcome (maintainers update `RESEARCH.md` instead), and `OPEN_PROBLEMS.md` is updated if an open problem is resolved or newly decomposed.
- [ ] The PR links the claim issue, if there is one.
- [ ] (Maintainers / before merge) `./scripts/cloud_ci.sh` passes on a clean git working tree (whitespace of the changes against the base, then `.orchestra/validation.sh`), and the PR records the commit it ran on and the result.
- [ ] (Maintainers / after a merge that changes Lean files or the dependency pins) Refresh the prebuilt outputs that `./scripts/local_check.sh setup` downloads, from a clean checkout of the merged commit where `./scripts/local_check.sh full` passed: `python3 scripts/lake_cache_pack.py pack <dir>`, then `python3 scripts/lake_cache_pack.py publish <dir>`. Until then setup still works; Lake rebuilds only the modules changed since the outputs were packed.

## 6. PR Description Template

```markdown
**Problem:** OPEN_PROBLEMS.md Problem N (sub-lemma: ...)
**Claim:** Closes #<claim issue>, or none
**Prior work:** source theorem, paper section or earlier implementation and revision
**Result:** lemma / counterexample / partial progress
**Theorems:** `Namespace.theorem_name` (file: Iut/...)
**Hypotheses & scope:** genuine InitialThetaData / Thm311Package model / ...
**#print axioms:** [propext, Classical.choice, Quot.sound]
**Verified at:** commit SHA, command(s) run, result
**Agent used (optional):** Claude Code / Cursor / Codex / none
**What remains open:** ...
```
