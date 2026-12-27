#!/usr/bin/env python3
"""Which statements "this is new" have gone stale? (register: studies/novelty.md)

Every claim of novelty has a row in the register, with the date (`Changed`) its status last
changed. Every place that makes the claim carries a tag in a comment beside it:

    % novelty: N7 2026-12-23          (TeX)
    <!-- novelty: N7 2026-12-23 -->   (Markdown)

The date says which state of the register the wording there agrees with. A place is STALE when
its date is older than the row's. So when prior art is found: change the row, and this script
names every place left to correct; correct the wording, then set the tag's date. Two changes on
one day: add a letter to the later one (2026-12-23b). A posted article is frozen and can't carry
a tag: the row's `Posted` cell lists it as `1@2026-12-23` (article 1, compared on that date).

  novelty_check.py          full report; exit 1 on a broken register or tag (CI). Stale places
                            are a queue, not an error: they are listed, exit 0.
  novelty_check.py --brief  one line for the SessionStart hook
  novelty_check.py --strict FILE...   exit 1 also if one of these files is stale (before posting)
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REGISTER = "studies/novelty.md"
STATUS = {"not found", "short step", "known"}
READ = {"full", "part", "abstracts"}
DATE = r"20\d\d-\d\d-\d\d[a-z]?"
TAG = re.compile(rf"novelty:\s*(N\d+)\s+({DATE})(?![\w-])")
ANYTAG = re.compile(r"(?:%|<!--)\s*novelty:.*")
# Wording that claims novelty; a hit without a tag near it is reported as unregistered.
CLAIM = re.compile(r"new here(?!'')|(?:was|were|not yet|have) not found|not found(?: in|:)|nothing found on|"
                   r"have not found|closed form is new|statement is ours", re.I)
LIVE = ["paper/paper.tex", "handbook/handbook.tex", "FINDINGS.md"]
NEAR = 12


def register():
    rows, errors = {}, []
    for n, line in enumerate((ROOT / REGISTER).read_text().splitlines(), 1):
        if not re.match(r"\|\s*N\d+\s*\|", line):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) != 7:
            errors.append(f"{REGISTER}:{n}: {len(cells)} cells, expected 7")
            continue
        i, claim, status, changed, read, posted, _ = cells
        if i in rows:
            errors.append(f"{REGISTER}:{n}: {i} twice")
        if status not in STATUS:
            errors.append(f"{REGISTER}:{n}: status '{status}' is not one of {sorted(STATUS)}")
        if read not in READ:
            errors.append(f"{REGISTER}:{n}: read '{read}' is not one of {sorted(READ)}")
        if not re.fullmatch(DATE, changed):
            errors.append(f"{REGISTER}:{n}: bad date '{changed}'")
        frozen = re.findall(rf"(\d+)@({DATE})", posted)
        if posted not in ("", "—") and not frozen:
            errors.append(f"{REGISTER}:{n}: posted cell '{posted}' is not like 1@2026-12-23")
        rows[i] = (claim, status, changed, read, frozen)
    return rows, errors


def files():
    out = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "*.tex", "*.md"],
                         cwd=ROOT, capture_output=True, text=True).stdout.split("\n")
    return [f for f in out if f and f not in (REGISTER, "CLAUDE.md") and not f.startswith("thesis/original/")
            and (ROOT / f).exists()]


def main():
    rows, errors = register()
    stale, seen, loose = [], set(), []
    for f in files():
        lines = (ROOT / f).read_text(errors="replace").splitlines()
        tagged = []
        for n, line in enumerate(lines, 1):
            if not ANYTAG.search(line):
                continue
            tags = TAG.findall(line)
            if not tags:
                errors.append(f"{f}:{n}: tag not readable: {line.strip()[:80]}")
            for i, date in tags:
                tagged.append(n)
                seen.add(i)
                if i not in rows:
                    errors.append(f"{f}:{n}: {i} is not in {REGISTER}")
                elif date > rows[i][2]:
                    errors.append(f"{f}:{n}: {i} dated {date}, after the register ({rows[i][2]})")
                elif date < rows[i][2]:
                    stale.append((f, f"{f}:{n}: {i} ({rows[i][1]} since {rows[i][2]}): {rows[i][0]}"))
        if f in LIVE or re.fullmatch(r"paper/journal/(?:a\d+|v\d+)/article\.tex", f):
            loose += [f"{f}:{n}" for n, line in enumerate(lines, 1)
                      if CLAIM.search(line) and not any(abs(n - t) <= NEAR for t in tagged)]
    for i, (claim, status, changed, _, frozen) in rows.items():
        for art, date in frozen:
            seen.add(i)
            if date < changed:
                stale.append(("posted", f"posted article {art}: {i} ({status} since {changed}): {claim}"
                              " -> new version or note"))
    errors += [f"{REGISTER}: {i} has no tag anywhere" for i in rows if i not in seen]

    unread = sum(r[1] != "known" and r[3] != "full" for r in rows.values())
    openrows = sum(r[1] != "known" for r in rows.values())
    head = (f"Novelty: {len(rows)} claims, {len(stale)} stale places, "
            f"{unread} of {openrows} open claims rest on work not read in full, {len(loose)} untagged phrases")
    if "--brief" in sys.argv:
        print(head + ("  <- correct the stale places (scripts/novelty_check.py)" if stale or errors else ""))
        return 0
    print(head)
    for title, items in (("STALE", [s for _, s in stale]), ("UNTAGGED", loose), ("ERROR", errors)):
        for x in items:
            print(f"  {title} {x}")
    if "--strict" in sys.argv:
        want = sys.argv[sys.argv.index("--strict") + 1:]
        if any(f in want for f, _ in stale):
            return 1
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
