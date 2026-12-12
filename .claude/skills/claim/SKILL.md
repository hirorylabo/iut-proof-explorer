---
name: claim
description: Reserve one open problem or sub-lemma of IUT Proof Explorer before writing Lean for it. Checks open claims, attempt records and prior art, fixes the exact Lean statement, and drafts the claim issue. Use when the user wants to start on a problem from OPEN_PROBLEMS.md.
argument-hint: "[P<n> and the sub-lemma, if known]"
---

# Claim a target

A claim keeps two people, or two agents, from proving the same statement at the same time. The rules are in CONTRIBUTING.md, section "Claim a target": one open claim per person (an agent session counts as its operator's), and a claim lapses 72 hours after its last progress comment.

1. Agree on the problem `P<n>` with the user. Read its section of OPEN_PROBLEMS.md, every file under `attempts/P<n>/`, and RESEARCH.md §4 (results) and §5 (failed routes).
2. Look for an open claim: `gh issue list --label claim --state open --search "P<n>"`. If someone holds the target, stop and suggest a comment on their claim instead.
3. Run `./scripts/prior_art_check.sh --topic P<n> --review` and read the problem's section of PRIOR_ART.md. Reuse or bridge an existing declaration under PRIOR_ART.md §2 rather than reproving it.
4. Write the exact Lean statement with every hypothesis in the signature, or its negation if you expect a counterexample. Never weaken `InitialThetaData`, `Corollary312Variant`, `Cor312VariantHolds`, `Wall` or `Wall.SSIneq` to make it provable.
5. Draft the issue with the fields of `.github/ISSUE_TEMPLATE/1-claim.yml`: problem, exact Lean statement, what you checked, planned route, coding agent. Show the draft to the user and open it only after they confirm:
   ```sh
   gh issue create --title "Claim: P<n> <target>" --body-file <draft file>
   ```
6. While working, the claim needs a progress comment at least every 72 hours (what compiles, the current goal). When you stop, record the outcome in `attempts/P<n>/<YYYY-MM-DD>-<slug>.md` (copy `attempts/TEMPLATE.md`); the claim is closed from the pull request (`Closes #<n>`) or with a link to the attempt file. Draft each comment or closing note, show it to the user, and post it (`gh issue comment`, `gh issue close`) only after they confirm.
