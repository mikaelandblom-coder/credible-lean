#!/usr/bin/env python3
"""Run CI's checks that need neither Lean nor TeX, before a push.

    python3 scripts/prepush_check.py

A failed check on `main` stops the site from being published. The list is read
from `.github/workflows/blueprint.yml`, so it cannot drift from CI: every plain
`python3 scripts/...` line of the step below, then the studies' guard. The app's
tests and the book's check (with the Python library's tests) run only when their files
differ from `origin/main`.
Not covered: what needs Lean (axioms, trivial theorems, declaration names) or TeX.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
STEP = "Check blueprint and handbook against Lean"


def ci_commands():
    workflow = (ROOT / ".github" / "workflows" / "blueprint.yml").read_text()
    block = workflow.partition(f"- name: {STEP}\n")[2]
    block = re.split(r"\n      - |\n  \w+:\n", block)[0]
    lines = [line.strip() for line in block.splitlines()]
    cmds = [line for line in lines if line.startswith("python3 scripts/") and ">" not in line]
    if not cmds:
        sys.exit(f"no checks found in the CI step '{STEP}': update scripts/prepush_check.py")
    return cmds


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True,
                          check=True).stdout.splitlines()


def main():
    changed = git("diff", "--name-only", "origin/main") + git("ls-files", "--others",
                                                             "--exclude-standard")
    cmds = ci_commands() + ["python3 scripts/studies.py --check", "python3 scripts/studies.py ci"]
    if any(f.startswith(("app/", "studies/runs/")) for f in changed):
        cmds.append("node --test app/*.test.js")
    if any(f.startswith(("book/", "python/")) for f in changed):
        cmds.append("make -C book check")
    failed = []
    for cmd in cmds:
        run = subprocess.run(cmd, shell=True, cwd=ROOT, capture_output=True, text=True)
        if run.returncode:
            failed.append(cmd)
            print(f"FAILED: {cmd}")
            print("\n".join((run.stdout + run.stderr).splitlines()[-15:]))
    print(f"prepush: {len(cmds) - len(failed)}/{len(cmds)} checks passed")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
