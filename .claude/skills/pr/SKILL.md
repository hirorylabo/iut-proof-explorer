---
name: pr
description: Open a pull request to IUT Proof Explorer for a checked lemma, counterexample or partial result, with the branch, commit message, attempt record, claim link and the PR template of CONTRIBUTING.md section 6. Use when a change has passed ./scripts/local_check.sh and the user wants to submit it.
argument-hint: "[claim issue number]"
---

# Open a pull request

1. Confirm that `./scripts/local_check.sh` passed on the final tree and that `git status` lists only intended files: never `.lake/`, `.cache-home/`, logs or credentials.
2. Work on a branch from `main` (in this repository or a fork of it). Never push to, or open issues or pull requests on, upstream `lana-agents/iut`.
3. Commit messages: `<type>: <description>`, with type one of feat, fix, refactor, docs, test, chore, perf, ci.
4. Add or update `attempts/P<n>/<YYYY-MM-DD>-<slug>.md` with the outcome (proved, refuted, partial or abandoned). Change OPEN_PROBLEMS.md only if a problem is resolved or newly split.
5. Fill the template of CONTRIBUTING.md §6: problem, claim (`Closes #<n>`), prior work, result, theorems and files, hypotheses and scope (every genuine `InitialThetaData`, or a formal model such as `Thm311Package`), the `#print axioms` output, the commit and command the check ran on, the agent, and what remains open. Never write that it proves IUT, `Cor312VariantHolds`, `Wall`, `Wall.SSIneq` or ABC.
6. Show the title and description to the user. After they confirm, push and open it:
   ```sh
   git push -u origin <branch>
   gh pr create --base main --title "<title>" --body-file <description file>
   ```
