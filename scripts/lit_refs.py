#!/usr/bin/env python3
"""Papers cited in studies/literature.md but missing from paper/references.tex.

    python3 scripts/lit_refs.py            # missing papers, most-mentioned first
    python3 scripts/lit_refs.py --min 2    # only papers mentioned in 2+ places
    python3 scripts/lit_refs.py --stats    # counts only

Heuristic and informational (not a CI check): literature.md is prose, so a
citation is any "Surname (year)" / "A, B & C (year)" / "Surname et al. (year)".
A citation counts as covered when ANY surname in it matches an entry of
references.tex with the same year (lenient: fewer false alarms). The output is a
worklist: "mentioned in the notes" is not "used by the paper", so the owner
decides which ones become entries. Exit code is always 0.
"""
import re
import sys
from collections import OrderedDict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIT = ROOT / "studies" / "literature.md"
REFS = ROOT / "paper" / "references.tex"

NAME = re.compile(r"^[A-ZÄÖÜÅÉ][\w'’\-äöüåéèíóúñç]+$")
SKIP = {"Finding", "Findings", "Section", "Step", "Steps", "Study", "Table", "Handbook",
        "Figure", "Week", "Part", "Question", "Used", "Also", "See", "The", "In", "And",
        "With", "From", "By", "Cf", "Note", "Notes", "Not", "But", "Our", "Their", "This",
        "That", "Each", "Added", "Checked", "Derived", "Used:", "Version", "Appendix"}
CONNECT = {"&", "and", "et", "al.", "de", "van", "von", "der", "den", "du", "le", "la", "di"}
CITE = re.compile(r"\(((?:19|20)\d\d)(?!-\d)[a-z]?(?:[–,;)\s]|$)")
HEAD = re.compile(r"^#{2,3} (\S+)")


def surnames_of(chain):
    out = []
    for t in chain:
        t = t.strip(",;*_")
        if NAME.match(t) and t not in SKIP:
            out.append(t)
    return out


def chain_before(text, end):
    """Name tokens (and connectors, initials) just before position `end`."""
    toks = text[max(0, end - 120):end].replace("**", " ").replace("*", " ").split()
    chain = []
    for t in reversed(toks):
        core = t.strip(",;:")
        if (NAME.match(core.rstrip(".")) or core in CONNECT or re.fullmatch(r"[A-Z]\.", core)
                or core.rstrip(",") == "&"):
            chain.append(core)
            continue
        break
    chain.reverse()
    while chain and chain[0] in CONNECT:
        chain.pop(0)
    return chain


def ref_keys():
    keys = set()
    for m in re.finditer(r"\\bib\{(.*?)\((\d{4})\)", REFS.read_text(), re.S):
        for n in re.findall(r"[A-ZÄÖÜÅÉ][\wäöüåéèíóúñç'’\-]+", m.group(1)):
            keys.add((n, m.group(2)))
    return keys


def main():
    keys = ref_keys()
    cites = OrderedDict()   # (first surname, year) -> [chain text, [sections]]
    covered = set()
    section = "top"
    for line in LIT.read_text().splitlines():
        h = HEAD.match(line)
        if h:
            section = h.group(1).rstrip(".")
        for m in CITE.finditer(line):
            chain = chain_before(line, m.start())
            names = surnames_of(chain)
            if not names:
                continue
            yr = m.group(1)
            key = (names[0], yr)
            if any((n, yr) in keys for n in names):
                covered.add(key)
                continue
            ent = cites.setdefault(key, [" ".join(chain), []])
            if section not in ent[1]:
                ent[1].append(section)
    minn = int(sys.argv[sys.argv.index("--min") + 1]) if "--min" in sys.argv else 1
    rows = sorted(cites.items(), key=lambda kv: (-len(kv[1][1]), kv[0][1], kv[0][0]))
    rows = [r for r in rows if len(r[1][1]) >= minn]
    print(f"literature.md: {len(covered) + len(cites)} distinct cited papers; "
          f"{len(covered)} in references.tex, {len(cites)} not "
          f"({len(rows)} shown, in {minn}+ sections)")
    if "--stats" in sys.argv:
        return
    for (n, yr), (txt, secs) in rows:
        print(f"{txt} ({yr})  [{len(secs)}: {', '.join(secs[:4])}{'…' if len(secs) > 4 else ''}]")


if __name__ == "__main__":
    main()
