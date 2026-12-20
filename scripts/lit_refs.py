#!/usr/bin/env python3
"""Papers cited in studies/literature.md, against paper/references.tex, plus a generated index.

    python3 scripts/lit_refs.py            # missing papers, most-mentioned first
    python3 scripts/lit_refs.py --min 2    # only papers mentioned in 2+ places
    python3 scripts/lit_refs.py --stats    # counts only
    python3 scripts/lit_refs.py --index    # write studies/literature-index.md
    python3 scripts/lit_refs.py --check    # CI: fail if that file is out of date, a section
                                           # number repeats, or a section is not in the topic map
    python3 scripts/lit_refs.py --find tweedie common shock
                                           # papers whose authors, title or notes hold all words,
                                           # then matching items of the weekly digests and FINDINGS.md

Heuristic and informational (not a CI check, except --check): literature.md is prose, so a
citation is any "Surname (year)" / "A, B & C (year)" / "Surname et al. (year)".
A citation counts as covered when ANY surname in it matches an entry of
references.tex with the same year (lenient: fewer false alarms). The output is a
worklist: "mentioned in the notes" is not "used by the paper", so the owner
decides which ones become entries. Exit code is always 0 (except --check).

Distinct paper = (first surname, year); a/b year suffixes are merged. A token run of
capitalised words needs commas, "&" or "and" between the names; a bare "Then Mack (1993)"
keeps only "Mack". Sentence-starting words that survive go into SKIP.

--index writes one row per distinct paper: authors as cited, year, the literature.md
sections that mention it (heading numbers, in file order), read status, and whether it
is in references.tex. Read status is taken from the wording nearest each mention, first
hit wins, in this order of places: (1) the text right after the citation, up to the next
citation ("not read", "abstract only"); (2) the bullet or paragraph that holds it;
(3) the bullets above it in the nesting; (4) the section heading and the lines before its
first bullet; (5) for sections 1 to 4 only, the file's opening sentence ("from abstracts and
summaries, full texts not read yet") ("abstracts only", "read in full", "from memory, not fetched"). Values:
full text / abstract only / not read / not stated (no wording found). A paper mentioned
in several sections gets its best status. Wording like "read in full except X" or "not
read" about another paper in the same bullet can still fool it: the index is a finding
aid, the sections are the record.

--index and --check are deterministic (no dates, sorted rows), so CI can compare. After
you change literature.md, rerun --index and commit both files.
"""
import re
import sys
from collections import OrderedDict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIT = ROOT / "studies" / "literature.md"
REFS = ROOT / "paper" / "references.tex"
INDEX = ROOT / "studies" / "literature-index.md"
FINDINGS = ROOT / "FINDINGS.md"
DIGESTS = ROOT / "studies" / "weekly"

NAME = re.compile(r"^[A-ZÄÖÜÅÉ][\w'’\-–äöüåéèíóúñç]+$")
SKIP = {"Finding", "Findings", "Section", "Step", "Steps", "Study", "Table", "Handbook",
        "Figure", "Week", "Part", "Question", "Used", "Also", "See", "The", "In", "And",
        "With", "From", "By", "Cf", "Note", "Notes", "Not", "But", "Our", "Their", "This",
        "That", "Each", "Added", "Checked", "Derived", "Used:", "Version", "Appendix",
        "Then", "Both", "Moreover", "Since", "Compare", "Source", "Sources", "Replaces",
        "Replaced", "Unlike", "After", "Before", "For", "As", "At", "Of", "On", "It", "We",
        "Its", "Cites", "Cited", "Following", "Via", "Per", "Like", "Which", "Where",
        "Only", "First", "Second", "Third", "Later", "Earlier", "Original", "Thesis",
        "Paper", "Proposal", "Lean", "App", "Pending", "Done", "New", "Old", "Same",
        "Authors", "JASA", "EBLUP", "BLUP", "Z-Dip"}
CONNECT = {"&", "and", "et", "al.", "de", "van", "von", "der", "den", "du", "le", "la", "di"}
PARTICLES = {"de", "van", "von", "der", "den", "du", "le", "la", "di"}
AND = {"&", "and", "et"}
CITE = re.compile(r"\(((?:19|20)\d\d)(?!-\d)[a-z]?(?:[–,;)\s]|$)")
HEAD = re.compile(r"^(#{2,3}) (\S+)")
BULLET = re.compile(r"^\s*[-*] ")


def is_initial(c):
    return re.fullmatch(r"[A-Z]\.", c) is not None


def is_plain(core):
    return core not in CONNECT and not is_initial(core)


def chain_before(text, end):
    """Author tokens just before position `end`, as [(token, followed_by_comma)]."""
    toks = text[max(0, end - 160):end].replace("**", " ").replace("*", " ").split()
    chain = []
    for t in reversed(toks):
        comma = t.endswith(",")
        core = re.sub(r"['’]s$", "", t.strip(",;:").lstrip("(["))
        if core in CONNECT or is_initial(core):
            chain.append((core, comma))
        elif core.endswith("."):
            break                       # "Truncation." ends the previous sentence
        elif NAME.match(core) and not re.search(r"\d", core):
            chain.append((core, comma))
        else:
            break
    chain.reverse()
    cut = 0
    for i, (c, comma) in enumerate(chain):
        if not is_plain(c) or i + 1 >= len(chain):
            continue
        nxt = chain[i + 1][0]
        if not is_plain(nxt):
            continue
        if not comma and c.lower() not in PARTICLES:
            cut = i + 1                 # two names, no separator: "Then Mack"
        elif comma and not any(x[0] in AND for x in chain[i + 1:]):
            cut = i + 1                 # "Moreover, Mack"
    chain = chain[cut:]
    while chain and ((chain[0][0] in CONNECT and chain[0][0] not in PARTICLES) or chain[0][0] in SKIP):
        chain.pop(0)
    return chain


def chain_text(chain):
    return " ".join(c + ("," if k and i < len(chain) - 1 else "")
                    for i, (c, k) in enumerate(chain))


def surnames_of(chain):
    """Surnames of a chain; a particle ("De", "Van") joins the name after it."""
    out, pend = [], ""
    for c, _ in chain:
        if c.lower() in PARTICLES:
            pend += c + " "
            continue
        if NAME.match(c) and c not in SKIP:
            out.append(pend + c)
        pend = ""
    return out


def words(names):
    """Individual words of surnames, split at spaces and en dashes (Fay–Herriot)."""
    return {w for n in names for w in re.split(r"[ –]", n) if w}


def ref_keys():
    keys = set()
    for m in re.finditer(r"\\bib\{(.*?)\((\d{4})\)", REFS.read_text(), re.S):
        for n in re.findall(r"[A-ZÄÖÜÅÉ][\wäöüåéèíóúñç'’\-]+", m.group(1)):
            keys.add((n, m.group(2)))
    return keys


# ---------- read status ----------
NOTREAD = re.compile(r"not read|not fetched|not opened|not seen|unread|from memory|nothing read"
                     r"|titles? only|metadata only")
ABSTRACT = re.compile(r"\babstracts?\b|snippets? only|listings? only")
FULL = re.compile(r"(?<!not )(?<!nothing )read in full|full[- ]texts? (?:seen|read|fetched|opened)"
                  r"|\bfull[- ]text\b|\bread the full")
REPLACED = re.compile(r"abstract[- ]only mentions?|\brepl(?:aces|aced|acing)\b[^.]*\.")
NEAR = ("notread", "abstract", "full")      # right after the citation: negatives first
WIDE = ("full", "abstract", "notread")      # block / heading: the stronger claim wins
RANK = {"full": 3, "abstract": 2, "notread": 1, None: 0}
LABEL = {"full": "full text", "abstract": "abstract only", "notread": "not read", None: "not stated"}


def classify(text, order):
    text = REPLACED.sub("", text.lower())
    hit = {"notread": NOTREAD.search(text), "abstract": ABSTRACT.search(text), "full": FULL.search(text)}
    for k in order:
        if hit[k]:
            return k
    return None


def block_of(lines, i):
    """(start, end) of the bullet or paragraph holding line i: end is exclusive."""
    s = i
    while s > 0 and not BULLET.match(lines[s]) and lines[s - 1].strip() and not lines[s - 1].startswith("#"):
        s -= 1
    e = i + 1
    while e < len(lines) and lines[e].strip() and not BULLET.match(lines[e]) and not lines[e].startswith("#"):
        e += 1
    return s, e


def ancestors_text(lines, s):
    """Texts of the bullets above line s with smaller indent, nearest first."""
    out, ind, j = [], len(lines[s]) - len(lines[s].lstrip()), s - 1
    while j >= 0 and ind > 0 and not lines[j].startswith("#"):
        if BULLET.match(lines[j]):
            jind = len(lines[j]) - len(lines[j].lstrip())
            if jind < ind:
                a, b = block_of(lines, j)
                out.append(" ".join(lines[a:b]))
                ind = jind
        j -= 1
    return out


def intro_text(lines, h):
    """Section heading plus the lines before its first bullet (at most 8)."""
    out = [lines[h]]
    for k in range(h + 1, min(h + 9, len(lines))):
        if lines[k].startswith("#") or BULLET.match(lines[k]):
            break
        out.append(lines[k])
    return " ".join(out)


EARLY = {"1", "2", "3", "4"}   # written with the preamble ("collected 2026-11-14 from abstracts and summaries")


def mentions():
    """Every "Surname (year)" in literature.md with its section and read status."""
    lines = LIT.read_text().splitlines()
    sec, head = "top", None
    out = []
    for i, line in enumerate(lines):
        h = HEAD.match(line)
        if h:
            sec, head = h.group(2).rstrip("."), i
            continue
        cites = list(CITE.finditer(line))
        near = []
        for n, m in enumerate(cites):
            stop = cites[n + 1].start() if n + 1 < len(cites) else len(line)
            w = line[m.end():min(stop, m.end() + 90)]
            near.append(re.split(r"\.\s+[A-Z]", w)[0])
        for n in range(len(cites) - 2, -1, -1):          # "A (1), B (2), not read": share the tail
            if classify(near[n], NEAR) is None and len(near[n]) < 45:
                near[n] = near[n + 1]
        for n, m in enumerate(cites):
            chain = chain_before(line, m.start())
            names = surnames_of(chain)
            if not names:
                continue
            st = classify(near[n], NEAR)
            if st is None:
                a, b = block_of(lines, i)
                levels = [" ".join(lines[a:b])] + ancestors_text(lines, a)
                if head is not None:
                    levels.append(intro_text(lines, head))
                if sec in EARLY:
                    levels.append(lines[2])             # preamble: "from abstracts and summaries"
                for t in levels:
                    st = classify(t, WIDE)
                    if st:
                        break
            a, b = block_of(lines, i)
            tail = " ".join(lines[i:min(i + 3, len(lines))])[m.end():]
            t = TITLE.match(tail)
            out.append({"names": names, "chain": chain, "year": m.group(1), "sec": sec, "status": st,
                        "title": " ".join(t.group(1).split()) if t else "", "block": " ".join(lines[a:b])})
    return out


TITLE = re.compile(r"^[\s*,:;]{0,8}\*(?!\*)([^*]{8,220}?)\*")


def collect():
    """Distinct papers: key (first surname, year) -> dict(text, secs, status, covered)."""
    keys = ref_keys()
    papers = OrderedDict()
    for m in mentions():
        yr = m["year"]
        p = papers.setdefault((m["names"][0].split("–")[0], yr),
                              {"text": "", "secs": [], "status": None, "covered": False, "names": set(),
                               "title": "", "blocks": []})
        txt = chain_text(m["chain"])
        if len(txt) > len(p["text"]):
            p["text"] = txt
        if m["title"] and not p["title"]:
            p["title"] = m["title"]
        if m["block"] not in p["blocks"]:
            p["blocks"].append(m["block"])
        if m["sec"] not in p["secs"]:
            p["secs"].append(m["sec"])
        if RANK[m["status"]] > RANK[p["status"]]:
            p["status"] = m["status"]
        p["names"] |= words(m["names"])
    for (n, yr), p in list(papers.items()):     # "Reinhard (1993)" is "Gisler & Reinhard (1993)"
        if len(p["names"]) != 1:
            continue
        hosts = [k for k, q in papers.items() if k != (n, yr) and k[1] == yr and n in q["names"]]
        if hosts:
            q = papers[sorted(hosts)[0]]
            q["secs"] += [x for x in p["secs"] if x not in q["secs"]]
            if RANK[p["status"]] > RANK[q["status"]]:
                q["status"] = p["status"]
            q["blocks"] += [x for x in p["blocks"] if x not in q["blocks"]]
            q["title"] = q["title"] or p["title"]
            del papers[(n, yr)]
    for (n, yr), p in papers.items():
        p["covered"] = any((w, yr) in keys for w in p["names"])
    return papers


def sec_label(s):
    return "preamble" if s == "top" else ("§" + s if s[0].isdigit() else s)


def build_index():
    papers = collect()
    rows = sorted(papers.items(), key=lambda kv: (kv[0][0].casefold(), kv[0][1], kv[1]["text"]))
    cnt = {k: sum(1 for _, p in rows if p["status"] == k) for k in LABEL}
    n_ref = sum(1 for _, p in rows if p["covered"])
    out = [
        "# Index of studies/literature.md (generated)",
        "",
        "Written by `python3 scripts/lit_refs.py --index`; CI runs `--check`. **Do not edit**: change",
        "`literature.md` and rerun. One row per distinct cited paper (first surname + year). Sections",
        "are heading numbers in `literature.md` (`grep -n '^#.* 10bp\\.'`). *Read* is taken from the",
        "wording nearest each mention (\"abstracts only\", \"read in full\", \"not read\", \"from memory\"),",
        "best status over all mentions; *not stated* means no such wording was found (mostly background",
        "citations in the early sections, e.g. Henderson 1963, Schur, Stein 1981, where the log says nothing on how",
        "the source was read; not a claim that it was not read). *In refs* means",
        "an entry of `paper/references.tex` has a matching surname and year. Heuristic: sentence-starting",
        "words can pass for authors, and a note about one paper in a bullet can colour its neighbour.",
        "*Title* is the first italic text right after a citation (empty when the log gives none).",
        "To look a paper up by topic or half-remembered title: `python3 scripts/lit_refs.py --find <words>`.",
        "",
        f"{len(rows)} papers: " + ", ".join(f"{cnt[k]} {LABEL[k]}" for k in LABEL)
        + f"; {n_ref} in references.tex.",
        "",
        "| Authors (as cited) | Year | Title | Sections | Read | In refs |",
        "|---|---|---|---|---|---|",
    ]
    for (n, yr), p in rows:
        title = p["title"].replace("|", "\\|")
        out.append(f"| {p['text']} | {yr} | {title} | {', '.join(sec_label(s) for s in p['secs'])} | "
                   f"{LABEL[p['status']]} | {'yes' if p['covered'] else 'no'} |")
    return "\n".join(out) + "\n"


def headings():
    """[(line number, section number, heading text)] of literature.md."""
    out = []
    for i, line in enumerate(LIT.read_text().splitlines()):
        h = HEAD.match(line)
        if h:
            out.append((i + 1, h.group(2).rstrip("."), line.lstrip("# ")))
    return out


def sec_order(s):
    """Sort key of a section number: 10bk -> (10, 'bk'); 'Bibliography' sorts last."""
    m = re.match(r"(\d+)([a-z]*)", s)
    return (int(m.group(1)), len(m.group(2)), m.group(2)) if m else (999, 0, s)


def structure_errors():
    """Duplicate section numbers, and sections the topic map at the top does not list."""
    heads = headings()
    errs, seen = [], {}
    for ln, s, _ in heads:
        if s in seen:
            errs.append(f"section {s} appears twice (lines {seen[s]} and {ln}): renumber one")
        seen[s] = ln
    first = heads[0][0] if heads else 0
    lines = LIT.read_text().splitlines()
    mapped = set()
    top = " ".join(l for l in lines[:next(ln for ln, _, _ in heads[1:])])
    for a, b in re.findall(r"§(\w[\w-]*) to §(\w[\w-]*)", top):
        lo, hi = sec_order(a), sec_order(b)
        mapped |= {s for s in seen if lo <= sec_order(s) <= hi}
    mapped |= set(re.findall(r"§(\w[\w-]*\w|\w)", top))
    mapped |= set(re.findall(r"\b(Bibliography) pass", top))
    for ln, s, _ in heads[1:]:
        if s not in mapped:
            errs.append(f"section {s} (line {ln}) is not in the topic map at the top of literature.md")
    return errs


def items(path):
    """[(line number, text)] of a Markdown file's top-level items: a line that starts at
    column 0 plus the indented lines under it (a numbered digest pick, a Finding, a table row)."""
    out, cur, start = [], [], 0
    for i, line in enumerate(path.read_text().splitlines()):
        if line.strip() and not line[0].isspace():
            if cur:
                out.append((start, " ".join(cur)))
            cur, start = [line.strip()], i + 1
        elif line.strip() and cur:
            cur.append(line.strip())
        elif not line.strip() and cur:
            out.append((start, " ".join(cur)))
            cur = []
    if cur:
        out.append((start, " ".join(cur)))
    return out


def find_in(paths, terms, label, limit=10):
    hits = []
    for path in paths:
        for ln, text in items(path):
            low = text.casefold()
            if all(t in low for t in terms):
                hits.append((-sum(low.count(t) for t in terms), str(path.relative_to(ROOT)), ln, text))
    hits.sort(key=lambda h: (h[0], h[1], h[2]))
    if hits:
        print(f"\n{label}:")
        for _, f, ln, text in hits[:limit]:
            print(f"  {f}:{ln}: {text[:160]}")
        if len(hits) > limit:
            print(f"  ... {len(hits) - limit} more; add a word to narrow")
    return bool(hits)


def find(terms):
    """Papers and sections whose text holds every term (case-insensitive)."""
    terms = [t.casefold() for t in terms]
    hits = []
    for (n, yr), p in collect().items():
        hay = " ".join([p["text"], yr, p["title"]] + p["blocks"]).casefold()
        if all(t in hay for t in terms):
            score = sum(hay.count(t) for t in terms)
            hits.append((-score, n, yr, p))
    hits.sort(key=lambda h: (h[0], h[1]))
    for _, n, yr, p in hits[:25]:
        t = f" *{p['title']}*" if p["title"] else ""
        print(f"{p['text']} ({yr}){t}  [{', '.join(sec_label(s) for s in p['secs'])}; "
              f"{LABEL[p['status']]}]")
    if len(hits) > 25:
        print(f"... {len(hits) - 25} more papers; add a word to narrow")
    secs = [(ln, h) for ln, s, h in headings() if all(t in h.casefold() for t in terms)]
    if secs:
        print("\nsections whose heading matches:")
        for ln, h in secs:
            print(f"  l.{ln}: {h[:150]}")
    digests = sorted(p for p in DIGESTS.glob("*.md") if p.name != "SCAN.md")
    more = find_in(digests, terms, "weekly digests (candidates; in literature.md only once used)")
    more |= find_in([FINDINGS], terms, "FINDINGS.md")
    if not hits and not secs and not more:
        print("nothing found; try fewer or shorter words, or grep studies/literature.md")


def main():
    if "--find" in sys.argv:
        find(sys.argv[sys.argv.index("--find") + 1:])
        return
    if "--index" in sys.argv:
        INDEX.write_text(build_index())
        print(f"wrote {INDEX.relative_to(ROOT)}")
        return
    if "--check" in sys.argv:
        errs = structure_errors()
        for e in errs:
            print(e)
        if not INDEX.exists() or INDEX.read_text() != build_index():
            print("studies/literature-index.md is out of date: run "
                  "python3 scripts/lit_refs.py --index and commit it")
            sys.exit(1)
        if errs:
            sys.exit(1)
        print("literature-index.md is current")
        return
    papers = collect()
    cites = OrderedDict((k, p) for k, p in papers.items() if not p["covered"])
    covered = [k for k, p in papers.items() if p["covered"]]
    minn = int(sys.argv[sys.argv.index("--min") + 1]) if "--min" in sys.argv else 1
    rows = sorted(cites.items(), key=lambda kv: (-len(kv[1]["secs"]), kv[0][1], kv[0][0]))
    rows = [r for r in rows if len(r[1]["secs"]) >= minn]
    print(f"literature.md: {len(covered) + len(cites)} distinct cited papers; "
          f"{len(covered)} in references.tex, {len(cites)} not "
          f"({len(rows)} shown, in {minn}+ sections)")
    if "--stats" in sys.argv:
        return
    for (n, yr), p in rows:
        secs = p["secs"]
        print(f"{p['text']} ({yr})  [{len(secs)}: {', '.join(secs[:4])}{'…' if len(secs) > 4 else ''}]")


if __name__ == "__main__":
    main()
