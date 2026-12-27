#!/usr/bin/env python3
"""Write blueprint/web/prior-work/index.html: for every Finding, what we know of earlier work.

One row per Finding: the claim, its Lean theorems, and what the repo records about credit.
Nothing is judged here; the page collects, in this order,
1. the rows of studies/novelty.md that name the Finding (searched, with a status), and the
   entry's own credit line (rules: scripts/credit_check.py);
2. the entry's own "Prior art" or "Literature" passage in FINDINGS.md, or, if it has none,
   its sentences that name a work with a year (a mention, not a checked attribution);
3. otherwise "Not assessed", which says nothing about whether the result is new.

    python3 scripts/prior_work.py          # after `leanblueprint web`
    python3 scripts/prior_work.py DIR      # -> DIR/index.html
    python3 scripts/prior_work.py --check  # counts, the Findings not assessed, no page
"""
import html
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from blueprint_find import REPO, ROOT, declarations  # noqa: E402
from progress import ENTRY, FIND, ROW  # noqa: E402

SITE = "https://mikaelandblom-coder.github.io/credible-lean"
STATUS = {"not found": "Searched, no earlier source found", "short step": "Short step from a named source",
          "known": "Known, in print"}
READ = {"full": "closest work read in full", "part": "closest work read in part",
        "abstracts": "closest work read only as abstracts"}
GROUPS = [("claim", "Credit assessed"), ("source", "Prior work discussed in the entry"),
          ("mention", "A work is named, credit not assessed"), ("none", "Not assessed")]
CITED = re.compile(r"[A-ZÄÖÜÅÉ][\w'’äöüåéèø–-]+(?: et al\.?)?,? \(?(?:1[6-9]|20)\d\d(?!-)\b")
LABEL = (r"(?:\*{1,2}(?:Prior art|Literature|Against the literature|Known vs new|Not new|What is new against the literature)\b"
         r"[^*]*\*{1,2}|Prior art:|Literature(?: \([^)]*\))?:)(?:\s*\((?:[^)]*literature\.md|§)[^)]*\))?:?")
CREDIT = re.compile(r"^\s*\*Credit:\*\s*(.*?)(?=\n\s*(?:\*|<!--)|\n\s*\n|\Z)", re.M | re.S)
MONTH = re.compile(r"(?:January|February|March|April|May|June|July|August|September|October|November|December) \d{4}")


def numbers(claim):
    """Finding numbers in a register claim: the parentheses that start with a number (or "Findings")."""
    out = []
    for m in re.finditer(r"\((?:Findings? )?\d[^()]*(?:\([a-z]\)[^()]*)*\)", claim):
        s = re.sub(r"`[^`]*`|(?:article|Theorem|Proposition|Lemma|§)\s*[\d.]+", "", m[0])
        for a, b in re.findall(r"(\d+)(?:[–-](\d+))?", s):
            out += range(int(a), int(b or a) + 1)
    return out


def statuses(line):
    """The statuses a credit line gives."""
    return set(re.findall(r"(?:^|;\s*)(known|short step|not found|not assessed)\b", line))


def register():
    """Finding number -> its register rows (id, claim, status, read, note)."""
    out = {}
    for line in (ROOT / "studies" / "novelty.md").read_text().splitlines():
        if re.match(r"\|\s*N\d+\s*\|", line):
            c = [x.strip() for x in line.strip().strip("|").split("|")]
            row = (c[0], c[1], c[2], c[4], c[6].strip("— "))
            found = numbers(c[1])
            if not found:
                raise SystemExit(f"studies/novelty.md: {c[0]} names no Finding")
            for n in dict.fromkeys(found):
                out.setdefault(n, []).append(row)
    return out


def credit(entry):
    """("source" | "mention" | "none", passages) from the text of one entry."""
    text = re.sub(r"<!--.*?-->", "", entry, flags=re.S)
    text = re.split(r"\*\*Lean:?\*\*", text)[0]
    # a passage starts at one of the labels in use and runs to the next italic or bold label
    found = re.findall(LABEL + r"\s*(.*?)(?=\s\*{1,2}[A-Z][^*]{2,60}[.:]\*|\n\s*\*{1,2}[A-Z(]|\n\n|\Z)", text, re.S)
    if found:
        return "source", [" ".join(f.split()) for f in found]
    flat = " ".join(text.split())
    said = [s for s in re.split(r"(?<!\beq\.)(?<!eqs\.)(?<!e\.g\.)(?<!al\.)(?<!cf\.)(?<!Thm\.)(?<=\.)\s+(?=[A-Z*(])", flat)
            if CITED.search(MONTH.sub("", s))]
    return ("mention", said) if said else ("none", [])


def md(s):
    """The little Markdown the index and the register use."""
    s = html.escape(s, quote=False)
    s = re.sub(r"~~(.*?)~~", r"<s>\1</s>", s)
    s = re.sub(r"`([^`]+)`", r"<code>\1</code>", s)

    def link(m):
        url = m[2] if re.match(r"https?:", m[2]) else f"{REPO}/{m[2]}"
        return f'<a href="{html.escape(url)}">{m[1]}</a>'
    s = re.sub(r"\[((?:[^\[\]]|\[[^\]]*\])+)\]\(([^)\s]+)\)", link, s)
    s = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", s)
    return re.sub(r"(?<![\w*])\*([^*\s][^*]*)\*", r"<i>\1</i>", s).replace("*", "")


def rows():
    text = (ROOT / "FINDINGS.md").read_text()
    marks = list(ENTRY.finditer(text))
    entries = {int(a[1]): (text[a.start():b], text.count("\n", 0, a.start()) + 1)
               for a, b in zip(marks, [m.start() for m in marks[1:]] + [len(text)])}
    claims, decls = register(), declarations()
    if bad := sorted(set(claims) - set(entries)):
        raise SystemExit(f"studies/novelty.md names Findings that do not exist: {bad}")
    short = {n.removeprefix("Credibility."): n for n in decls}
    out = []
    for m in sorted(ROW.finditer(text), key=lambda m: int(m[1])):
        n = int(m[1])
        entry, line = entries[n]
        entry, own = CREDIT.sub("", entry), CREDIT.search(entry)
        own = " ".join(own[1].split()) if own else ""
        kind, said = credit(entry)
        if n in claims or statuses(own) - {"not assessed"}:
            kind = "claim"
        lean = re.findall(re.escape(FIND) + r"([^)]+)\)", m[4])
        lean += [short[x] for x in re.findall(r"`([\w.'₀-₉]+)`", entry) if x in short]
        out.append({"n": n, "claim": m[2], "proved": m[3], "line": line, "kind": kind, "said": said, "own": own,
                    "register": claims.get(n, []), "lean": list(dict.fromkeys(lean))})
    return out


def cell(r):
    h = f"<p><b>Credit:</b> {md(r['own'])}</p>" if r["own"] else ""
    for i, claim, status, read, note in r["register"]:
        h += (f"<p><b>{STATUS[status]}</b> ({READ[read]}; {i}). <i>Claim:</i> {md(claim)}."
              + (f" <i>Closest work:</i> {md(note)}" if note else "") + "</p>")
    if r["said"]:
        head = "Named in the entry, credit not assessed" if r["kind"] == "mention" else "From the entry"
        body = "".join(f"<p>{md(s)}</p>" for s in r["said"])
        h += f"<details><summary>{head}</summary>{body}</details>" if r["kind"] == "claim" else f"<p><b>{head}:</b></p>{body}"
    return h or "<p>Not assessed. This does not mean that it is new.</p>"


PAGE = """<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Prior work, result by result</title>
<style>
body{font:16px/1.5 system-ui,sans-serif;max-width:60rem;margin:0 auto;padding:1rem;color:#1b1b1b;background:#fff}
a{color:#0b57a4}input,select{font:inherit;padding:.4rem;max-width:100%%;box-sizing:border-box}input{width:24rem}
article{border-top:1px solid #bbb;padding:.6rem 0}article p{margin:.35rem 0}code{font-size:.88em}
article,code{overflow-wrap:anywhere}h2{font-size:1rem;margin:.2rem 0;font-weight:600}
.lean{font-size:.88em}.credit{border-left:3px solid #999;padding-left:.7rem}
@media(prefers-color-scheme:dark){body{color:#e6e6e6;background:#161616}a{color:#8abaf0}article{border-color:#444}}
</style>
<h1>Prior work, result by result</h1>
<p>Each numbered result of <a href="%(site)s/latest/">credible-lean</a>, its Lean theorems, and what we have recorded
about earlier work. Search by theorem name, topic or author.</p>
<ul>
<li><b>Searched, no earlier source found</b> is a report on our search, not a claim that the result is new. Check how the closest work was read.</li>
<li><b>Short step</b>: not seen in print as stated, but a few lines from the named source.</li>
<li><b>Known</b>: in print; cite the source, not us.</li>
<li><b>Credit not assessed</b> and <b>Not assessed</b>: we have not recorded a judgement. The result may well be known.</li>
</ul>
<p>"Proved" means checked in Lean; it says nothing about who was first. A theorem that is not listed belongs to no numbered
result: much of it is textbook material or a helper step. The paper's
<a href="%(site)s/paper/">Related work</a> section credits the classical results by topic. Section
numbers such as §10da refer to our <a href="%(repo)s/studies/literature.md">literature log</a>. Know an earlier source?
<a href="https://github.com/mikaelandblom-coder/credible-lean/issues/new/choose">Tell us</a>.</p>
<p><input id="q" type="search" placeholder="Theorem, topic or author" aria-label="Search">
<select id="k" aria-label="Kind of record"><option value="">All %(total)d results</option>%(options)s</select> <span id="count" role="status"></span></p>
%(body)s
<script>
const q=document.getElementById('q'),k=document.getElementById('k'),A=[...document.querySelectorAll('article')];
const T=A.map(a=>a.textContent.toLowerCase());
function show(){const w=q.value.toLowerCase().split(/\\s+/).filter(Boolean);let c=0;
 A.forEach((a,i)=>{const on=(!k.value||a.dataset.k===k.value)&&w.every(x=>T[i].includes(x));a.hidden=!on;c+=on});
 document.getElementById('count').textContent=c+' shown'}
q.oninput=k.onchange=show;show();
</script></html>
"""


def page(data):
    body = []
    for r in data:
        lean = ", ".join(f'<a href="{FIND}{html.escape(x)}">{html.escape(x.removeprefix("Credibility."))}</a>' for x in r["lean"])
        body.append(f'<article id="f{r["n"]}" data-k="{r["kind"]}"><h2><a href="{REPO}/FINDINGS.md?plain=1#L{r["line"]}">'
                    f'Finding {r["n"]}</a> ({r["proved"]})</h2><p>{md(r["claim"])}</p><div class="credit">{cell(r)}</div>'
                    + (f'<p class="lean">Lean: {lean}</p>' if lean else "") + "</article>")
    options = "".join(f'<option value="{k}">{t} ({sum(r["kind"] == k for r in data)})</option>' for k, t in GROUPS)
    return PAGE % {"site": SITE, "repo": REPO, "total": len(data), "options": options, "body": "\n".join(body)}


def main():
    data = rows()
    if "--check" in sys.argv:
        for k, t in GROUPS:
            print(f"{t}: {sum(r['kind'] == k for r in data)}")
        for k in ("mention", "none"):
            print(f"{k}: " + ", ".join(str(r["n"]) for r in data if r["kind"] == k))
        return
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "blueprint" / "web" / "prior-work"
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(page(data))
    print(f"wrote {out}/index.html ({len(data)} Findings)")


if __name__ == "__main__":
    main()
