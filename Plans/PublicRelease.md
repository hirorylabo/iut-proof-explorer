# Preparing the beta source distribution

Updated 2026-12-12. The [release notes](../RELEASE_NOTES.md) describe the scientific scope. This checklist supersedes the December 7 schedule. The beta's staging date, the date of a source snapshot and the day of public access are separate events.

## What to distribute

- Use the reviewed two-commit history on `main`. The first commit preserves the pinned LANA baseline except for the paper and extracts. The second contains this fork’s changes. This keeps the project diff reviewable, including the workflow’s whitespace check, without editing upstream Lean files for whitespace. Keep both development repositories private. Their branches, existing tags and historical objects include earlier copies of IUT IV. Removing a file in a later commit leaves those objects reachable. The [reading guide](../references/README.md) replaces the copies.
- Preserve `LICENSE`, `NOTICE`, all source headers, the [history key](../docs/history-map.tsv) and the [research record](../RESEARCH.md). Do not use a mirror push or transfer pull request discussions and session links.
- The intended project URL is `https://github.com/hirorylabo/iut-proof-explorer`. Confirm which repository will occupy it before publishing. If the URL changes, update the clone instructions, issue links, citation metadata, agent instructions and `DEFAULT_REPO` in `scripts/lake_cache_format.py`.
- Reuse the beta's existing Lean and Mathlib pins for this snapshot. A patched-kernel run requires its own compiled outputs and verification record.

## Check the candidate

1. Compare the Lean files, Comparator configuration, toolchain and Lake pins with the beta source revision in the release notes. Confirm the diff from the LANA baseline agrees with `NOTICE`.
2. Run `python3 -B -m unittest discover -s scripts` with Python 3.11 or later, `git diff --check` and `./scripts/audit_trust.sh`. Run the full Lean checks on a clean checkout with `IUT_AUDIT_JOBS=2 ./scripts/cloud_ci.sh --full HEAD`. Record whether outputs were already present.
3. Clone the distribution bundle into an empty directory. Confirm `git rev-list --all --count` is two, `git show --check HEAD` passes, `git fsck --full` succeeds and `git ls-files references` lists only `references/README.md`. Verify the source archive against the same tree. Inspect secret-scan results, links, issue forms, attribution and citation metadata.
4. Confirm which cache the installer will read. The December 9 manifest identifies build `0ed4b10397a31f062e3504f7900649504fa8e372`. It covers three dependency parts and one project part. Check each digest and the complete archive hashes. A Git bundle does not include release assets.

## Publication and follow-up

Repository creation, renaming, publishing, tags, releases, visibility changes and announcements require the owner's explicit approval. Do not overwrite an existing tag or overwrite the staging history.

- Stage the standalone source in an empty repository. Set the default branch to `main` and enable issues. Check for `claim`, `idea`, `correction` and `report` labels. Confirm the workflow is manual. Inspect the public description and the README rendered from `.github/README.md`.
- Create the `lake-cache` prerelease against the new `main` commit. The manifest records the historical build ID, which is absent from the new history. Attach the verified prebuilt parts, with `manifest.json` last. Keep source and cache release notes distinct. Use links that resolve from the release page.
- After public access is enabled, verify a fresh clone, release assets and `IUT_SETUP_BUILD=0 ./scripts/local_check.sh setup` without credentials. Check the two axiom lists, form links, license and citation. Record the actual date of public availability and the verified commit before announcing.
