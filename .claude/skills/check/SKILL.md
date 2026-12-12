---
name: check
description: Check Lean changes in IUT Proof Explorer on this machine. Sets up a fresh clone from prebuilt outputs, then checks the touched modules (whitespace, trust tokens, root imports, lake build --wfail, axioms) and reads the results. Use after editing .lean files, before a commit, or when the user asks whether a change compiles.
argument-hint: "[file.lean ...]"
---

# Check a change

1. **First time in this clone** (no `.lake/packages/mathlib/.lake/build`): `./scripts/local_check.sh setup` installs the toolchain if elan lacks it, fetches the Mathlib cache and the prebuilt outputs of the LANA dependencies and `Iut`, checks their SHA-256, and ends with every default target up to date and a record in `.lake/setup/record.md`. It downloads about 2 GB and needs about 12 GB of free disk (16 GB without the toolchain), so tell the user and run it after they confirm. Never start a full `lake build` from source instead: it takes hours.
2. **Inner loop.** On the file you are editing, use the `lean-lsp` MCP tools (diagnostics, goal states) if this session has them; otherwise `lake env lean <file>`. Keep one Lake process per checkout: the language server and a build do not share well on 16 GB.
3. **Before a commit**, run `./scripts/local_check.sh` (with no arguments it checks every `.lean` file that differs from `origin/main`, plus untracked ones; or pass the files). In order: `git diff --check`, `scripts/audit_trust.sh`, the root imports of new modules, `lake build --wfail` of the touched modules, and the axiom audit of their public declarations. Each theorem may depend only on `[propext, Classical.choice, Quot.sound]`.
4. **New modules** under `Iut/` need the Apache-2.0 header and `import Iut.<Module>` in `Iut.lean`.
5. **Report** the command, its exit status, the touched modules and the axiom line. A pass here is not the full gate: before a merge a maintainer runs `./scripts/local_check.sh full` (scripts/cloud_ci.sh).
6. **Stopping partway**: commit only code that compiles with no placeholders, and write the exact remaining goal into `attempts/P<n>/` from `attempts/TEMPLATE.md`.
