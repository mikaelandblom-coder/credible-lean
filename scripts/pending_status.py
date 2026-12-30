#!/usr/bin/env python3
"""Print the open errors in the documents that are no longer maintained
(CLAUDE.md, "Book only"). Run by the SessionStart hook, so every chat sees it.

Since v4.1.0 the paper, handbook, app, blueprint text and thesis proposal get no
updates, only corrections of wrong claims. An error waiting to be fixed is a
`- [ ] **Error:** …` item under "## Pending" in the document's list. Nothing else
there is counted (older items are record).
"""
import datetime as dt
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# (name, list that holds its errors)
DOCS = [
    ("paper", "paper/outline.md"),
    ("handbook", "handbook/outline.md"),
    ("app", "studies/PLAN.md"),
    ("thesis proposal", "studies/thesis-topics/outline.md"),
]
DATE = re.compile(r"20\d\d-\d\d-\d\d")


def errors(path):
    """The open error items of the "## Pending" section."""
    p = ROOT / path
    if not p.exists():
        return []
    found, on = [], False
    for line in p.read_text().splitlines():
        if line.startswith("## "):
            on = line.strip() == "## Pending"
        elif on and line.startswith("- [ ] **Error"):
            found.append(line)
    return found


def main():
    today = dt.date.today()
    lines = []
    for name, plist in DOCS:
        found = errors(plist)
        if not found:
            continue
        dates = [dt.date.fromisoformat(m.group()) for l in found if (m := DATE.search(l))]
        age = f", oldest {(today - min(dates)).days} days" if dates else ""
        lines.append(f"{name}: {len(found)} ({plist}{age})")
    print("Book only: paper, handbook, app, blueprint text and thesis proposal are not maintained; "
          "wrong claims are still corrected (CLAUDE.md). Open errors: " + (" | ".join(lines) or "none"))
    # Claims of novelty that prior art has overtaken (studies/novelty.md).
    subprocess.run(["python3", str(ROOT / "scripts/novelty_check.py"), "--brief"])
    subprocess.run(["python3", str(ROOT / "scripts/credit_check.py"), "--brief"])


if __name__ == "__main__":
    main()
