#!/usr/bin/env python3
"""Print the record of a `./scripts/local_check.sh setup` run as Markdown.

The record is what a reproduction report needs: the revision, the machine, where the
prebuilt outputs came from (with their SHA-256), the time of each stage, whether every
default target was up to date, and the axioms of the two reviewed theorems. It names no
local path, user or host, so it can be pasted into an issue as it is.

Usage: setup_record.py TIMINGS STAGE BUILD REPRODUCTION
  TIMINGS        lines "<stage>\t<seconds>", in order
  STAGE          the directory of lake_cache_fetch.py fetch (records.json, if any)
  BUILD          lines "key=value": jobs, rebuilt, status
  REPRODUCTION   the output of the reproduction check
"""

import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys

STANDARD_AXIOMS = "[propext, Classical.choice, Quot.sound]"
STAGE_TITLES = {
    "preflight": "Preflight (tools, disk)",
    "toolchain": "Lean toolchain, if elan did not have it",
    "mathlib": "Mathlib cache and dependency clones (`lake exe cache get`)",
    "outputs": "Prebuilt outputs: download and SHA-256 (in parallel with the above)",
    "fetch": "Fetch stage, wall time",
    "unpack": "Unpack into `.lake`",
    "build": "Build check (`lake build --no-build`, then only what is missing)",
    "reproduce": "Reproduction of the two theorems",
    "total": "Total",
}


def output(*command):
    try:
        return subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              text=True).stdout.strip()
    except OSError:
        return ""


def machine():
    if platform.system() == "Darwin":
        system = f"macOS {output('sw_vers', '-productVersion')}"
        cpu = output("sysctl", "-n", "machdep.cpu.brand_string")
        memory = int(output("sysctl", "-n", "hw.memsize") or 0)
    else:
        text = Path("/etc/os-release").read_text() if Path("/etc/os-release").exists() else ""
        found = re.search(r'^PRETTY_NAME="?([^"\n]*)', text, re.MULTILINE)
        system = found.group(1) if found else platform.platform()
        cpuinfo = Path("/proc/cpuinfo").read_text() if Path("/proc/cpuinfo").exists() else ""
        found = re.search(r"^model name\s*:\s*(.*)$", cpuinfo, re.MULTILINE)
        cpu = found.group(1) if found else platform.processor()
        meminfo = Path("/proc/meminfo").read_text() if Path("/proc/meminfo").exists() else ""
        found = re.search(r"^MemTotal:\s*(\d+)", meminfo, re.MULTILINE)
        memory = int(found.group(1)) * 1024 if found else 0
    gib = f"{memory / 2 ** 30:.0f} GiB" if memory else "memory unknown"
    return f"{system}, {platform.machine()}, {cpu or 'CPU unknown'}, {os.cpu_count()} cores, {gib}"


def read_pairs(path):
    pairs = {}
    if path.exists():
        for line in path.read_text().splitlines():
            key, _, value = line.partition("=")
            pairs[key.strip()] = value.strip()
    return pairs


def outputs_lines(stage):
    path = stage / "records.json"
    if not path.exists():
        # An up-to-date checkout skips the download, even on a restored build.
        return ["- Prebuilt outputs: none fetched this run. Origin of existing outputs unknown."]
    summary = json.loads(path.read_text())
    seconds = summary.get("download_seconds") or 0
    rate = summary["bytes"] / max(seconds, 1e-6) / 2 ** 20
    lines = [f"- Prebuilt outputs: {summary['source']}, {summary['bytes'] / 2 ** 20:.0f} MiB "
             f"in {seconds:.0f} s ({rate:.1f} MiB/s, {summary.get('connections')} connections)"]
    for part, rec in sorted(summary["records"].items()):
        lines.append(f"  - {part}: built at `{rec['commit'][:12]}`, sha256 `{rec['sha256']}`")
    return lines


def reproduction_lines(path):
    text = path.read_text() if path.exists() else ""
    found = re.findall(r"'([^']+)' depends on axioms: (\[[^\]]*\])", text)
    if not found:
        return ["- Reproduction: no axiom output (see the setup log)"]
    verdict = "standard axioms only" if all(a == STANDARD_AXIOMS for _, a in found) \
        else "NON-STANDARD AXIOMS"
    return [f"- Reproduction ({verdict}):"] + [f"  - `{n}`: {a}" for n, a in found]


def timing_table(path):
    rows = ["| Stage | Seconds |", "|---|---:|"]
    for line in path.read_text().splitlines() if path.exists() else []:
        stage, _, seconds = line.partition("\t")
        rows.append(f"| {STAGE_TITLES.get(stage, stage)} | {seconds} |")
    return rows


def record(timings, stage, build, reproduction):
    head = output("git", "rev-parse", "HEAD")
    lean = output("lean", "--version")
    facts = read_pairs(build)
    up_to_date = facts.get("status") == "up-to-date"
    build_line = (f"- `lake build --no-build`: all {facts.get('jobs', '?')} jobs up to date, "
                  f"{facts.get('rebuilt', '?')} modules rebuilt" if up_to_date else
                  f"- Build: {facts.get('status', 'unknown')}, "
                  f"{facts.get('rebuilt', '?')} modules rebuilt")
    lines = ["### Setup record", "",
             f"- Revision: `{head}`",
             f"- Machine: {machine()}",
             f"- Lean: {lean or 'unknown'}; LEAN_NUM_THREADS="
             f"{os.environ.get('LEAN_NUM_THREADS', 'unset')}",
             *outputs_lines(stage), build_line, *reproduction_lines(reproduction), "",
             *timing_table(timings)]
    return "\n".join(lines) + "\n"


def main(argv):
    if len(argv) != 4:
        print("usage: setup_record.py TIMINGS STAGE BUILD REPRODUCTION", file=sys.stderr)
        return 2
    sys.stdout.write(record(*(Path(arg) for arg in argv)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
