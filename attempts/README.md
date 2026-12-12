# Attempt records

Each attempt on an open problem gets its own file, so parallel contributors never edit the same file. Read the files for your problem before you start, and add one when you stop, whether the attempt proved the statement, refuted it or stopped partway.

Records from before 2026-12-06 are in [`RESEARCH.md`](../RESEARCH.md): results in §4, failed routes and falsified hypotheses in §5.

## File name

`attempts/P<n>/<YYYY-MM-DD>-<short-slug>.md`, numbered as in [`OPEN_PROBLEMS.md`](../OPEN_PROBLEMS.md). Use `P0` for a target that is not listed there. Example: [`P8/2026-12-05-ism-log-steps-1-2.md`](P8/2026-12-05-ism-log-steps-1-2.md).

## Content

Copy [`TEMPLATE.md`](TEMPLATE.md). The parts the next person needs are the exact statement, the outcome and, for an unfinished attempt, the exact remaining goal. The outcome is one of:

- **proved**: the statement compiles with only `[propext, Classical.choice, Quot.sound]`; give the commit or pull request.
- **refuted**: the negation, or a counterexample, is proved in Lean.
- **partial**: some steps compile; the remaining goal is stated exactly.
- **abandoned**: no Lean progress; the obstruction is described.

An attempt file is a record, not a proof. What it says counts only as far as the Lean code at the stated commit checks it. If you claimed the target, link the claim issue (see [Claim a target](../CONTRIBUTING.md#claim-a-target)).
