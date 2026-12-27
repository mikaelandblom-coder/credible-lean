#!/usr/bin/env python3
"""Does every new Finding say who deserves the credit, and every new paper which results it bears on?

Two rules (owner, 2026-12-27; notes/decisions.md has the measure they are judged by):
1. Every Finding has a credit line in its entry in FINDINGS.md, a line of its own:
       *Credit:* known (Farebrother 1984).
       *Credit:* short step (Farebrother 1984, eq. (7)).
       *Credit:* not found; closest Poon and Lu (2015).     (needs its row in studies/novelty.md)
       *Credit:* not assessed.                              (an honest answer; never a guess)
   Several parts: the statuses follow each other, "known (a: Wang 2000); not found (b)". If the register
   has rows for the Finding, their statuses must appear in the line.
2. Every paper entry in studies/literature.md, a bullet that starts "**Authors (year)**" (or the same without bold), ends with
       Credits: Finding 133 (short step), Finding 141 (closest).
       Credits: none.
   The kinds are known, short step, closest. "other (words)" is for a result that is not a Finding.
   A paper bullet nested inside another paper's bullet may not carry its own Credits: the outer paper would
   take them as its own. Move it out to a top-level bullet.

What was there before the rules is in studies/credit-backlog.json, which may only shrink: an item leaves it
when its line is written (`--prune` takes it out). An old Finding leaves only with a real assessment, not
with "not assessed"; one with a row in the register needs no line.

  credit_check.py          exit 1 if a rule is broken (CI). Also lists the queue, which is not an error:
                           Findings whose credit does not name a paper that says it should be credited.
  credit_check.py --prune  take the finished items out of the backlog
  credit_check.py --brief  one line for the SessionStart hook
"""
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prior_work import CITED, CREDIT, STATUS, register, statuses  # noqa: E402
from progress import ENTRY, ROOT  # noqa: E402

BACKLOG = ROOT / "studies" / "credit-backlog.json"
LAST_OLD, OLD_PAPERS = 201, 507  # the backlog when the rules began: Findings 1 to 201, this many paper entries
YEAR = r"\((?:1[6-9]|20)\d\d[a-z]?"
# "**Authors (year)**", or without bold "Authors (year), ..." / "Authors (year, ..."; "Authors (year): ..." is a remark
PAPER = re.compile(r"^(\s*)[-*] (?:\*\*(?=[^*\n]*?" + YEAR + r"\))|(?=[^\W\d_][^*:;`\n]{0,90}?" + YEAR + r"\)?,))([^*\n]*?" + YEAR + ")")
ITEM = re.compile(r"Finding (\d+) \((known|short step|closest)\)|other \([^()]+\)")
CREDITS = re.compile(r"\bCredits:\**\s*(.*)", re.S)


def findings():
    text = (ROOT / "FINDINGS.md").read_text()
    marks = list(ENTRY.finditer(text))
    return {int(a[1]): text[a.start():b] for a, b in zip(marks, [m.start() for m in marks[1:]] + [len(text)])}


def papers():
    """[(id, line number, entry text)]; the id is "section | Authors (year)"."""
    lines = (ROOT / "studies" / "literature.md").read_text().splitlines()
    out, sec = [], "top"
    for i, line in enumerate(lines):
        if h := re.match(r"#{2,3} (\S+)", line):
            sec = h[1].rstrip(".")
        if not (m := PAPER.match(line)):
            continue
        j = i + 1
        while j < len(lines) and not lines[j].startswith("#"):
            b = re.match(r"(\s*)[-*] ", lines[j])
            if (b and len(b[1]) <= len(m[1])) or (lines[j].strip() and not lines[j].startswith(" ")):
                break
            j += 1
        out.append((f"{sec} | {m[2]}", i + 1, " ".join(" ".join(lines[i:j]).split())))
    return out


def nested(lines):
    """[(line number, inner paper, outer paper)]: a paper bullet with Credits inside another paper's bullet."""
    out, stack = [], []  # stack: (indent, paper or None) of the bullets we are inside
    for i, line in enumerate(lines):
        if not (b := re.match(r"(\s*)[-*] ", line)):
            if line.startswith("#") or (line.strip() and not line.startswith(" ")):
                stack = []
            continue
        while stack and stack[-1][0] >= len(b[1]):
            stack.pop()
        m = PAPER.match(line)
        outer = next((p for _, p in reversed(stack) if p), None)
        stack.append((len(b[1]), m and m[2]))
        if not (m and outer):
            continue
        j = i + 1
        while j < len(lines) and not lines[j].startswith("#"):
            c = re.match(r"(\s*)[-*] ", lines[j])
            if (c and len(c[1]) <= len(b[1])) or (lines[j].strip() and not lines[j].startswith(" ")):
                break
            j += 1
        if CREDITS.search(" ".join(lines[i:j])):
            out.append((i + 1, m[2], outer))
    return out


def check_line(n, line, rows):
    """What is wrong with the credit line of Finding n."""
    said, bad = statuses(line), []
    if not said or not re.match("|".join([*STATUS, "not assessed"]), line):
        return [f"Finding {n}: the credit line must start with known, short step, not found or not assessed"]
    if {"known", "short step"} & said and not (CITED.search(line) or "thesis" in line):
        bad.append(f"Finding {n}: known and short step need a source, author and year")
    if "not found" in said and not rows:
        bad.append(f"Finding {n}: 'not found' needs a row in studies/novelty.md that names the Finding")
    for r in rows:
        if r[2] not in said:
            bad.append(f"Finding {n}: the register says '{r[2]}' ({r[0]}), the credit line does not")
    return bad


def main():
    old = json.loads(BACKLOG.read_text())
    entries, reg, errors, queue = findings(), register(), [], []
    todo, done, open_new = set(old["findings"]), [], []
    lines = {n: " ".join(m[1].split()) for n, e in entries.items() if (m := CREDIT.search(e))}
    if bad := [n for n in todo if n > LAST_OLD or n not in entries]:
        errors.append(f"backlog: Findings {bad} were not in it when the rules began; write their credit line")
    if len(old["papers"]) > OLD_PAPERS or len(set(old["papers"])) != len(old["papers"]):
        errors.append("backlog: it may only shrink; write the paper's Credits instead of adding it")
    for n, e in entries.items():
        rows, line = reg.get(n, []), lines.get(n)
        if line is not None:
            errors += check_line(n, line, rows)
        assessed = bool(rows) or bool(line and statuses(line) - {"not assessed"})
        if n > LAST_OLD:
            if line is None:
                errors.append(f"Finding {n}: no credit line (*Credit:* ..., see scripts/credit_check.py)")
            elif not assessed:
                open_new.append(n)
        elif assessed and n in todo:
            done.append(n)
        elif not assessed and n not in todo:
            errors.append(f"Finding {n}: not assessed, and not in the backlog")

    known, finished, seen = set(old["papers"]), set(), set()
    for key, at, text in papers():
        seen.add(key)
        where = f"studies/literature.md:{at}: {key.split(' | ')[1]})"
        m = CREDITS.search(text)
        if not m:
            if key not in known:
                errors.append(f"{where}: no 'Credits:' (Finding n (known | short step | closest), or none)")
            continue
        finished.add(key)
        said = m[1].strip(" .*")
        if said == "none":
            continue
        if ITEM.sub("", said).strip(" ,;"):
            errors.append(f"{where}: Credits not readable: {said[:80]}")
        year = re.search(r"\((\d{4})", key)[1]
        name = re.split(r",| & | and | et al|–| \(", key.split(" | ")[1])[0].split()[-1]
        for i in ITEM.finditer(said):
            if not i[1]:
                continue
            n = int(i[1])
            if n not in entries:
                errors.append(f"{where}: there is no Finding {n}")
                continue
            text_n = " ".join([lines.get(n, "")] + [r[4] for r in reg.get(n, [])])
            if not re.search(re.escape(name) + r"\b[^;]{0,80}?" + year, text_n):
                queue.append(f"Finding {n}: its credit does not name {name} ({year}); {i[2]} according to {where}")
    gone = known - seen
    for at, inner, outer in nested((ROOT / "studies" / "literature.md").read_text().splitlines()):
        errors.append(f"studies/literature.md:{at}: {inner} has Credits inside the bullet of {outer}, which takes "
                      "them as its own; move it out to a top-level bullet")

    if "--prune" in sys.argv:
        old["findings"] = sorted(todo - set(done))
        old["papers"] = [p for p in old["papers"] if p not in finished | gone]
        BACKLOG.write_text(json.dumps(old, ensure_ascii=False, indent=0) + "\n")
        print(f"took out {len(done)} Findings and {len(known & finished) + len(gone)} papers")
        return 0
    if done or known & finished:
        errors.append(f"backlog: {len(done)} Findings and {len(known & finished)} papers are finished; "
                      "run scripts/credit_check.py --prune")
    if gone:
        errors.append(f"backlog: no such paper entry any more: {sorted(gone)[:5]}; if a section or name changed, "
                      "change it in studies/credit-backlog.json too, or --prune")
    head = (f"Credit: {len(todo)} old and {len(open_new)} new Findings not assessed, {len(known)} old paper entries "
            f"without Credits, {len(queue)} credits to carry over to a Finding")
    if "--brief" in sys.argv:
        print(head + (f", {len(errors)} errors  <- scripts/credit_check.py" if errors else ""))
        return 0
    print(head)
    for title, items in (("QUEUE", queue), ("ERROR", errors)):
        for x in items:
            print(f"  {title} {x}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
