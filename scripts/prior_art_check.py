"""Find existing IUT work and inspect changes since the last recorded source review."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from urllib.error import HTTPError
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_SEARCH = 'IUT "Corollary 3.12"'
SEARCHES = {
    "P1": 'IUT "log-shell"', "P2": 'IUT "different"', "P3": 'IUT "wild"',
    "P4": 'IUT "archimedean"', "P5": 'IUT "Step (xi)"', "P6": DEFAULT_SEARCH,
    "P7": 'IUT "explicit estimates"', "IND2": 'IUT "Ind2"',
    "STAGE3": 'IUT "3.11"', "STAGE4": 'anabelian Lean',
    "STAGE5": 'IUT "explicit estimates"', "ALL": DEFAULT_SEARCH, "OTHER": DEFAULT_SEARCH,
}
SHA = re.compile(r"[0-9a-f]{40}")


def read_table(name):
    with (ROOT / "prior-art" / name).open(encoding="utf-8", newline="") as source:
        return list(csv.DictReader((line for line in source if line.strip() and not line.startswith("#")),
                                   delimiter="\t"))


def lake_pins():
    packages = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    pins = {}
    for package in packages:
        url = package.get("url", "")
        if url.startswith("https://github.com/"):
            name = url[len("https://github.com/"):].rstrip("/")
            pins[re.sub(r"\.git$", "", name).lower()] = package["rev"]
    return pins


def includes_topic(row, topic):
    tags = row["topics"].split(",")
    return not topic or topic in tags or "ALL" in tags


def branch_head(row):
    ref = "refs/heads/" + row["branch"]
    try:
        result = subprocess.run(
            ["git", "-c", "credential.helper=", "-c", "core.askPass=", "ls-remote",
             "--exit-code", "https://github.com/" + row["repo"], ref],
            env=dict(os.environ, GIT_TERMINAL_PROMPT="0"), timeout=25, check=True,
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True,
        )
    except (OSError, subprocess.SubprocessError):
        return None
    for line in result.stdout.splitlines():
        fields = line.split()
        if len(fields) == 2 and fields[1] == ref and SHA.fullmatch(fields[0]):
            return fields[0]
    return None


def github(route, **params):
    url = "https://api.github.com/" + route
    if params:
        url += "?" + urlencode(params)
    request = Request(url, headers={"Accept": "application/vnd.github+json",
                                    "User-Agent": "iut-proof-explorer-prior-art"})
    with urlopen(request, timeout=25) as response:
        return json.load(response)


def discover(words, registry):
    query = words + " in:name,description,readme is:public fork:true"
    search_url = "https://github.com/search?" + urlencode(
        {"type": "repositories", "q": query, "s": "updated", "o": "desc"})
    print("Repository search:", search_url)
    result = github("search/repositories", q=query, sort="updated", order="desc", per_page=30)
    known = {row["repo"].lower() for row in registry}
    known.add("hirorylabo/iut-proof-explorer")
    items = result["items"]
    candidates = [item for item in items if item["full_name"].lower() not in known]
    print(f"Unregistered candidates: {len(candidates)}. Inspected {len(items)} results"
          f" ({result['total_count']} reported matches).")
    for item in candidates:
        print("  CANDIDATE", item["html_url"], "branch", item["default_branch"])
    if result["incomplete_results"]:
        print("Search incomplete. Retry the query or open the search link.", file=sys.stderr)
        return 2
    return 0


def compare_focus(repo, base, head, path):
    route = "repos/" + repo + "/contents/" + quote(path)
    blobs = []
    for ref in (base, head):
        try:
            entry = github(route, ref=ref)
        except HTTPError as error:
            if error.code != 404:
                raise
            blobs.append(None)
            continue
        if not isinstance(entry, dict) or entry.get("type") != "file" or not SHA.fullmatch(entry.get("sha", "")):
            raise ValueError("expected a file with a blob SHA at " + ref)
        blobs.append(entry["sha"])
    old, new = blobs
    if old is None and new is None:
        raise ValueError("path missing at both endpoints")
    if old is None:
        change = "present at head only"
    elif new is None:
        change = "present at base only (check for a rename)"
    else:
        change = "same blob" if old == new else "changed blob"
    revision = head if new else base
    print(f"  {change}: https://github.com/{repo}/blob/{revision}/{quote(path)}")


def review(row, head, paths):
    repo, base = row["repo"], row["checked_sha"]
    comparison = github(f"repos/{repo}/compare/{base}...{head}", per_page=1)
    status = comparison["status"]
    files = comparison["files"]
    print(f"  {status} (+{comparison['ahead_by']}/-{comparison['behind_by']} commits),"
          f" {len(files)} changed paths returned")
    if status != "ahead":
        print("  History is not a forward update. Inspect both endpoints before moving the review baseline.")
    if len(files) >= 300:
        print("  GitHub file list may be truncated at 300. See PRIOR_ART.md §1 for the full Git diff.")
    for entry in sorted(files, key=lambda f: not f["filename"].endswith(".lean"))[:4]:
        print("   ", entry["status"], entry["filename"])
    complete = True
    for path in paths:
        try:
            compare_focus(repo, base, head, path)
        except (OSError, ValueError) as error:
            print(f"  Unresolved focus path {path}: {error}. Check removal or rename in the diff.")
            complete = False
    return complete


def run(args):
    registry = read_table("registry.tsv")
    if args.discover is not None:
        return discover(args.discover or SEARCHES.get(args.topic, DEFAULT_SEARCH), registry)
    rows = [row for row in registry if includes_topic(row, args.topic)
            and (args.include_skip or row["reuse"] != "skip")]
    pins = lake_pins()
    paths = defaultdict(list)
    if args.list or args.review:
        for entry in read_table("focus.tsv"):
            if includes_topic(entry, args.topic):
                paths[entry["repo"]].append(entry["path"])
    if args.list:
        for row in rows:
            repo = row["repo"]
            print(f"{repo}  [{row['topics']}]  {row['reuse']}  {row['license']}  {row['toolchain']}")
            print(f"  reviewed {row['checked_date']}: https://github.com/{repo}/tree/{row['checked_sha']}")
            if repo.lower() in pins:
                print("  Lake pin:", pins[repo.lower()])
            for path in paths[repo]:
                print(f"  focus on branch: https://github.com/{repo}/blob/{quote(row['branch'])}/{quote(path)}")
        print(f"{len(rows)} indexed repositories.")
        return 0

    counts = Counter()
    incomplete = False
    print(f"{'status':<10} {'checked':<12} {'reuse':<8} repository")
    with ThreadPoolExecutor(max_workers=4) as pool:
        for row, head in zip(rows, pool.map(branch_head, rows)):
            repo = row["repo"]
            if head is None:
                status = "UNREACHED"
            elif head == row["checked_sha"]:
                status = "ok"
            else:
                status = "MOVED"
            counts[status] += 1
            print(f"{status:<10} {row['checked_date']:<12} {row['reuse']:<8} {repo}")
            if status == "UNREACHED":
                print("  Check network access and branch:", row["branch"])
            if status == "MOVED":
                print(f"  https://github.com/{repo}/compare/{row['checked_sha']}...{head}")
                if args.review:
                    print(f"  Last reviewed: {row['license']}, {row['toolchain']}.",
                          "Lake pin:", pins.get(repo.lower(), "none"))
                    try:
                        if not review(row, head, paths[repo]):
                            incomplete = True
                    except (OSError, ValueError) as error:
                        print(f"  Comparison unavailable: {error}. Use the fixed comparison link above.")
                        incomplete = True
    print(f"prior_art_check: {len(rows)} checked, {counts['ok']} unchanged, "
          f"{counts['MOVED']} moved, {counts['UNREACHED']} unreachable")
    if counts["MOVED"]:
        print("See prior-art/reviews.md for decisions already made on these ranges.")
    if incomplete or counts["UNREACHED"]:
        return 2
    return int(args.strict and counts["MOVED"] > 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--topic", type=str.upper, choices=sorted(set(SEARCHES) | {"P8"}),
                        help="research problem or survey stage (P8 and IND2 are equivalent)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true", help="read the local index and Lake pins offline")
    mode.add_argument("--review", action="store_true", help="inspect changed files and compare tracked file blobs")
    mode.add_argument("--discover", nargs="?", const="", metavar="WORDS",
                      help="search outside the registry, optionally supplying your own search words")
    parser.add_argument("--include-skip", action="store_true", help="include set-aside repositories")
    parser.add_argument("--strict", action="store_true", help="also exit 1 for a successfully detected move")
    args = parser.parse_args()
    if args.topic == "P8":
        args.topic = "IND2"
    try:
        return run(args)
    except (OSError, ValueError) as error:
        print(f"prior_art_check: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
