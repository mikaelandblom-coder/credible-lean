#!/usr/bin/env python3
"""Write the interactive theory map: blueprint/web/map/ (index.html + data.json).

Everything on the map is read from the blueprint chapters each time this runs:
statements, proofs, chapters, parts and every \\uses. Nothing is listed by hand,
so a new chapter or theorem appears by itself. The page is blueprint/map/index.html
and does the layout in the browser; this script only writes its data.

    python3 scripts/blueprint_map.py            # -> blueprint/web/map/
    python3 scripts/blueprint_map.py DIR        # -> DIR
    python3 scripts/blueprint_map.py --check    # convert only, list TeX it does not know
    python3 scripts/blueprint_map.py --loose    # statements that neither rest on a centre nor feed one, by chapter
    ... --site=FILE   # a dep_graph_document.html to take page names from (default: the built one)

The small TeX-to-HTML converter knows the commands the statements use outside
formulas (formulas go to MathJax as they are). An unknown one is shown as typed
and printed as a warning; it never stops the build.

Prior work is collected from what the repo already records, never judged here:
sentences with an author and a year, or a thesis equation, in the statement, its
proof or its Lean docstring; the blueprint remarks that \\uses the statement; and
the rows of studies/novelty.md those remarks are tagged with. A statement with
none of these has no source recorded, which says nothing about whether it is new.
"""
import html
import json
import re
import shutil
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from blueprint_check import CONTENT, INPUT, PROOF, ROOT  # noqa: E402
from blueprint_find import declarations  # noqa: E402
from novelty_check import register  # noqa: E402

PAGE = ROOT / "blueprint" / "map" / "index.html"
MACROS = ROOT / "blueprint" / "src" / "macros" / "common.tex"
SITE = "https://mikaelandblom-coder.github.io/credible-lean/"
KINDS = "theorem|lemma|proposition|corollary|definition|remark"  # one shared counter
TOKEN = re.compile(r"\\(part|chapter|section)\s*\{|\\begin\{(" + KINDS + r")\}(.*?)\\end\{\2\}", re.S)
MATH = re.compile(
    r"\$((?:\\text\{[^{}]*\}|\\\$|[^$])*)\$|\\\[(.*?)\\\]|\\\((.*?)\\\)"
    r"|(\\begin\{(align\*?|equation\*?)\}.*?\\end\{\5\})", re.S)
# The centres of the tree: the only statements named by hand (notes/theory-map.md says how they were
# chosen). What rests on each is computed from \\uses. A label that disappears gives a warning.
CENTRES = [
    {"name": "The data", "glyph": "X", "ids": ["def:Model", "def:invVarWeight", "def:Unequal", "def:Shock_Cells", "def:Factor_Cells"],
     "say": "What the world looks like: cohorts, years, volumes, shocks and shared factors. A model of the data fixes two "
            "things: \\(K\\), how the observations vary together, and \\(\\ell\\), how they move with what we want to predict."},
    {"name": "The best rule", "glyph": "d*", "ids": ["def:Blup", "def:Core_blup", "def:bestZ", "def:glsWeight", "def:errVar"],
     "say": "What to do if \\(K\\) and \\(\\ell\\) are known: the weights \\(d^*\\) that predict best. For unbiased weights, every "
            "other rule costs exactly its distance to it, "
            "\\[\\mathrm{mse}(d) = \\mathrm{mse}(d^*) + (d - d^*)^\\top K\\,(d - d^*).\\]"},
    {"name": "The estimates", "glyph": "K\u0302", "ids": ["def:core_unbiased_mean", "def:estimators", "def:henderson", "def:varQuad",
                                                   "def:covQuad", "lem:cumulants_integrable", "def:hasFourthCumulant"],
     "say": "What to do when \\(K\\) is not known: estimate it from the same data. Which estimators are right on average, "
            "and how much do they vary?"},
]
warnings = []


def content(path=CONTENT):
    """As blueprint_check.read_content, but a novelty tag (a comment) is kept as \\novelty{N7}."""
    text = re.sub(r"%\s*novelty:\s*(N\d+)[^\n]*", r"\\novelty{\1}", path.read_text())
    text = re.sub(r"(?<!\\)%.*", "", text)
    return INPUT.sub(lambda m: content(CONTENT.parent / (m[1] + ".tex")), text)


NAME = r"[A-Z][\w'’]+(?:[-–][A-Z][\w'’]+)*"
CITE = re.compile(NAME + r"(?:(?:, | and | & |, and )" + NAME + r")*(?: et al\.?)?(?:'s|’s)?,? \(?(?:1[89]|20)\d\d[a-z]?\b")
NOT_AUTHORS = re.compile(r"^(?:Finding|Findings|Section|January|February|March|April|May|June|July|August|September|October|"
                         r"November|December|Table|Study|In|The|Since|From|Lean|Mathlib)\b")


def docstrings():
    """Docstring of the declaration at 'path#Lline', read from the Lean source."""
    files = {}

    def get(url):
        path, line = url.split("/blob/main/")[1].split("#L")
        if path not in files:
            files[path] = (ROOT / path).read_text().splitlines()
        rows, i = files[path], int(line) - 2
        while i >= 0 and (rows[i].startswith("@[") or rows[i].startswith("set_option") or rows[i].startswith("omit")):
            i -= 1
        if i < 0 or not rows[i].rstrip().endswith("-/"):
            return ""
        j = i
        while j >= 0 and "/--" not in rows[j]:
            if j < i and "-/" in rows[j]:
                return ""
            j -= 1
        return " ".join(x.strip() for x in rows[j:i + 1]).replace("/--", "").replace("-/", "").strip() if j >= 0 else ""
    return get


def sources(plain):
    """(works named with a year, thesis equations, the sentences naming a work)."""
    cites, thesis, quotes = [], re.findall(r"\b[Tt]hesis\b[^.;()]{0,20}\((\d+)\)", plain), []
    for x in re.split(r"(?<!al)(?<!eqs)(?<!Eqs)(?<!eq)(?<!Eq)(?<!Thm)(?<!Prop)(?<!ch)(?<!Ch)(?<!cf)(?<!Sec)(?<=\.)\s+(?=[^a-z0-9(])", plain):
        found = [m[0] for m in CITE.finditer(x) if not NOT_AUTHORS.match(m[0])]
        if found:
            quotes.append(x.strip())
            cites += [re.sub(r",?\s*\(?(\d{4}[a-z]?)$", r" (\1)", re.sub(r"['’]s\b", "", f)).replace("&", "and") for f in found]
    return cites, thesis, quotes


def braced(text, i):
    """The group whose opening brace is text[i - 1], and the position after it."""
    depth, j = 1, i
    while depth:
        depth += {"{": 1, "}": -1}.get(text[j], 0) if text[j - 1] != "\\" else 0
        j += 1
    return text[i:j - 1], j


def optional(body):
    """The [title] of an environment and the rest of its body."""
    m = re.match(r"\s*\[", body)
    if not m:
        return "", body
    depth, j = 0, m.end()
    while body[j] != "]" or depth:  # a ] inside braces belongs to the title
        depth += {"{": 1, "}": -1}.get(body[j], 0)
        j += 1
    return body[m.end():j], body[j + 1:]


def args(cmd, text):
    return [x.strip() for g in re.findall(r"\\" + cmd + r"\{([^}]*)\}", text) for x in g.split(",") if x.strip()]


def unpdf(tex):
    return re.sub(r"\\texorpdfstring\{((?:[^{}]|\{[^{}]*\})*)\}\{(?:[^{}]|\{[^{}]*\})*\}", r"\1", tex)


def to_html(tex, labels, where):
    tex = re.sub(r"^\{(.*)\}$", r"\1", tex.strip(), flags=re.S).replace("{}", "")
    tex = re.sub(r"\\(?:label|lean|uses|proves|discussion|novelty)\{[^}]*\}|\\(?:leanok|mathlibok|notready)\b", "", unpdf(tex))
    math = []

    def keep(m):
        inline = m[1] if m[1] is not None else m[3]
        s = f"\\({inline}\\)" if inline is not None else f"\\[{m[2]}\\]" if m[2] is not None else m[4]
        math.append(html.escape(s))
        return f"\x00{len(math) - 1}\x00"

    s = html.escape(MATH.sub(keep, tex), quote=False)

    def ref(m):
        r = labels.get(m[1])
        if not r:
            warnings.append(f"{where}: \\ref to unknown label {m[1]}")
            return html.escape(m[1])
        if "node" in r:
            return f'<a href="#{html.escape(m[1])}" data-n="{r["node"]}">{r["num"]}</a>'
        return f'<a href="{html.escape(r["url"])}">{r["num"]}</a>'

    s = re.sub(r"\\ref\{([^}]*)\}", ref, s)
    s = re.sub(r"\\eqth\{([^}]*)\}", r"thesis&nbsp;(\1)", s)
    for _ in range(2):  # one level of nesting
        s = re.sub(r"\\(emph|textit)\{([^{}]*)\}", r"<em>\2</em>", s)
        s = re.sub(r"\\textbf\{([^{}]*)\}", r"<b>\1</b>", s)
        s = re.sub(r"\\texttt\{([^{}]*)\}", r"<code>\1</code>", s)
    s = re.sub(r'\\"\{?([A-Za-z])\}?', "\\1\u0308", s)
    s = re.sub(r"\\H\{?([A-Za-z])\}?", "\\1\u030b", s)
    s = re.sub(r"\\begin\{(itemize|enumerate)\}", lambda m: "<ul>" if m[1] == "itemize" else "<ol>", s)
    s = re.sub(r"\\end\{(itemize|enumerate)\}", lambda m: "</ul>" if m[1] == "itemize" else "</ol>", s)
    s = re.sub(r"\\item\b", "<li>", s)
    s = s.replace("\\ldots", "…").replace("\\dots", "…").replace("\\S", "§")
    s = re.sub(r"\\(&amp;|[_%#$ \n])", r"\1", s)
    s = s.replace("---", "—").replace("--", "–").replace("``", "“").replace("''", "”").replace("~", "&nbsp;").replace("\\,", "\u2009")
    if bad := re.findall(r"\\[A-Za-z]+|\\.|[{}]", s):
        warnings.append(f"{where}: shown as typed: {' '.join(dict.fromkeys(bad))}")
    s = re.sub(r"\n\s*\n", "<p>", s.strip())
    return re.sub("\x00(\\d+)\x00", lambda m: math[int(m[1])], s)


GREEK = dict(zip(
    "alpha beta gamma delta epsilon varepsilon zeta eta theta kappa lambda mu nu xi pi rho sigma tau upsilon phi varphi "
    "chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Phi Psi Omega".split(),
    "α β γ δ ε ε ζ η θ κ λ μ ν ξ π ρ σ τ υ φ φ χ ψ ω Γ Δ Θ Λ Ξ Π Σ Φ Ψ Ω".split()))
SIGNS = dict(GREEK, ell="ℓ", ge="≥", le="≤", ne="≠", neq="≠", times="×", cdot="·", succ="≻", succeq="⪰", preceq="⪯",
             mid="|", ast="*", top="ᵀ", pm="±", mapsto="↦", to="→", sum="∑", infty="∞", ldots="…", dots="…", sqrt="√",
             approx="≈", propto="∝", circ="∘", otimes="⊗", odot="⊙", prime="′", partial="∂", int="∫", emptyset="∅")
SIGNS["in"] = "∈"
ACCENTS = {"hat": "\u0302", "widehat": "\u0302", "tilde": "\u0303", "widetilde": "\u0303", "bar": "\u0304"}
SUP = str.maketrans("0123456789+-", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻")
SUB = str.maketrans("0123456789+-aehijklmnoprstuvxβγρφχ", "₀₁₂₃₄₅₆₇₈₉₊₋ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓᵦᵧᵨᵩᵪ")


def macros():
    """Argument-free formula macros of the blueprint, for MathJax and plain titles."""
    out = {}
    text = MACROS.read_text()
    for m in re.finditer(r"\\newcommand\{\\(\w+)\}\{", text):
        out[m[1]] = braced(text, m.end())[0]
    return out


def to_plain(tex, defs):
    """A title as plain text (the map is drawn on a canvas, where MathJax cannot go)."""
    s = unpdf(tex)
    for _ in range(3):
        s = re.sub(r"\\([A-Za-z]+)", lambda m: defs.get(m[1], m[0]), s)
    s = re.sub(r"\\eqth\{([^}]*)\}", r"thesis (\1)", s)
    s = re.sub(r"\\ref\{[^}]*\}", "", s)
    s = re.sub(r"\\operatorname\{(\w+)\}(?=\s*(\\?[A-Za-z])?)", lambda m: m[1] + (" " if m[2] else ""), s)
    s = re.sub(r"\\(?:operatorname|mathbb|mathbf|mathrm|mathcal|mathsf|text|emph|texttt|textbf)(?![A-Za-z])\s*", "", s)
    s = re.sub(r'\\"\{?([A-Za-z])\}?', "\\1\u0308", s)
    s = re.sub(r"\\[Bb]ig+[lr]?|\\left|\\right|\\[,;!:]", "", s)
    s = re.sub(r"\\([A-Za-z]+)", lambda m: SIGNS[m[1]] if m[1] in SIGNS else m[0], s)
    s = re.sub(r"\\(hat|widehat|tilde|widetilde|bar)\s*(?:\{(.)([^{}]*)\}|(.))",
               lambda m: (m[2] or m[4]) + ACCENTS[m[1]] + (m[3] or ""), s)
    for mark, chars, table in (("^", "0-9+-", SUP), ("_", "0-9+aehijklmnoprstuvxβγρφχ-", SUB)):
        s = re.sub(rf"{re.escape(mark)}(?:\{{([{chars}]+)\}}|([{chars}]))", lambda m: (m[1] or m[2]).translate(table), s)
    s = s.replace("^ᵀ", "ᵀ").replace("^*", "*").replace("^′", "′")
    s = re.sub(r"[\^_](?=\{)", "", s)
    s = re.sub(r"\\([A-Za-z]+)", r"\1", s).replace("\\", "")
    s = s.replace("---", "—").replace("--", "–").replace("``", "“").replace("''", "”").replace("~", " ")
    return re.sub(r"\s+", " ", re.sub(r"[{}$]", "", s)).strip()


def pages():
    """label -> page of the built site. A chapter without a \\label gets a page named by
    plasTeX (sect0007.html), so the names are read from the built dependency graph."""
    f = ROOT / "blueprint" / "web" / "dep_graph_document.html"
    for a in sys.argv[1:]:
        if a.startswith("--site="):
            f = Path(a[7:])
    return {lab: page for page, lab in re.findall(r'href="([\w-]+\.html)#([^"]+)"', f.read_text())} if f.exists() else {}


def register_rows():
    """Id -> claim, status, how the closest work was read, note (studies/novelty.md)."""
    out = {}
    for line in (ROOT / "studies" / "novelty.md").read_text().splitlines():
        if re.match(r"\|\s*N\d+\s*\|", line):
            c = [re.sub(r"[`*]", "", x.strip()) for x in line.strip().strip("|").split("|")]
            out[c[0]] = {"claim": c[1], "status": c[2], "read": c[4], "note": c[6].strip("—")}
    return out


def build():
    built = pages()
    text = content()
    defs, source = macros(), declarations()
    parts, chapters, raw, labels, remarks = [], [], [], {}, []
    num, page = 0, "index.html"
    for m in TOKEN.finditer(text):
        if m[1]:
            title, end = braced(text, m.end())
            lab = re.match(r"\s*\\label\{([^}]*)\}", text[end:])
            if m[1] == "part":
                parts.append(to_plain(title, defs))
            elif m[1] == "chapter":
                # plasTeX names a page after the chapter's label
                page = re.sub(r"[^A-Za-z0-9]+", "-", lab[1]) + ".html" if lab else ""
                chapters.append({"t": to_plain(title, defs), "part": max(len(parts) - 1, 0), "s": [], "url": SITE + page})
                if lab:
                    labels[lab[1]] = {"num": str(len(chapters)), "url": SITE + page}
            elif chapters:
                chapters[-1]["s"].append(to_plain(title, defs))
                if lab:
                    labels[lab[1]] = {"num": f"{len(chapters)}.{len(chapters[-1]['s'])}",
                                      "url": f"{SITE}{page}#{lab[1]}"}
            continue
        num += 1
        kind, (title, body) = m[2], optional(m[3])
        label = (re.search(r"\\label\{([^}]*)\}", m[3]) or [None, None])[1]
        at = built.get(label, page)
        url = f"{SITE}{at}#{label}" if at and label else SITE
        if label in labels:
            warnings.append(f"{label}: label used twice; links go to the first statement that has it")
            label = f"{label}-{num}"
        if label:
            labels[label] = {"num": str(num), "url": url}
        if kind == "remark" and args("uses", body):
            remarks.append((label or f"remark {num}", title, body, url))
        if kind == "remark" or not label or not chapters:
            continue
        labels[label]["node"] = len(raw)
        proof = PROOF.match(text, m.end()) if kind != "definition" else None
        raw.append((label, kind, num, title, body, proof[1] if proof else "", url, len(chapters) - 1, len(chapters[-1]["s"]) - 1))

    doc, rows = docstrings(), register()[0]
    notes, about = [], {}
    for label, title, body, url in remarks:
        tags = [t for t in args("novelty", body) if t in rows]
        for u in args("uses", body):
            if "node" in labels.get(u, {}):
                about.setdefault(labels[u]["node"], []).append(len(notes))
        notes.append({"h": to_html(title, labels, label), "st": to_html(body, labels, label), "url": url, "nov": tags})
    claims = register_rows()

    nodes = []
    for label, kind, num, title, body, proof, url, c, s in raw:
        lean = args("lean", body)

        def ids(src):
            found = []
            for u in args("uses", src):
                if "node" in labels.get(u, {}):
                    found.append(labels[u]["node"])
                else:
                    warnings.append(f"{label}: \\uses unknown label {u}")
            return found

        me = labels[label]["node"]
        st = [u for u in dict.fromkeys(ids(body)) if u != me]
        pf = [u for u in dict.fromkeys(ids(proof)) if u != me and u not in st]
        plain = to_plain(title, defs) or re.sub(r"^\w+:", "", label).replace("_", " ")
        nodes.append({
            "id": label, "k": kind, "n": num, "t": plain, "h": to_html(title, labels, label) if title else "",
            "c": c, "s": s, "st": to_html(body, labels, label), "pf": to_html(proof, labels, label),
            "u": st, "p": pf, "url": url, "ok": kind == "definition" or "\\leanok" in proof,
            "lean": [[n, source.get(n, "")] for n in lean]})
        node = nodes[-1]
        cites, thesis, quotes = [], [], []
        tex = re.sub(r"\\eqth\{([^}]*)\}", r"thesis (\1)", " ".join((title + ".", body, proof)))
        tex = to_plain(re.sub(r"\\(?:label|lean|uses)\{[^}]*\}|\\leanok", "", tex), defs)
        for k, src in enumerate([tex] + [doc(source[n]) for n in lean if n in source]):
            a, b, q = sources(src)
            cites, thesis, quotes = cites + a, thesis + b, quotes + (q if k else [])  # the sheet shows the text itself
        node["cite"], node["quote"] = sorted(set(cites)), list(dict.fromkeys(quotes))
        node["thesis"] = sorted(set(thesis), key=int)
        node["r"] = sorted(set(about.get(me, [])))
    ids = {n["id"]: i for i, n in enumerate(nodes)}
    for c in CENTRES:
        warnings.extend(f"centre {c['name']}: no statement {i}" for i in c["ids"] if i not in ids)
    centres = [dict(c, ids=[ids[i] for i in c["ids"] if i in ids]) for c in CENTRES]
    return {"centres": centres, "macros": {k: v for k, v in defs.items() if k != "eqth"}, "parts": parts, "chapters": chapters,
            "remarks": notes, "claims": {t: claims[t] for r in notes for t in r["nov"]}, "nodes": nodes}


def loose(data):
    """Print the statements that neither rest on a centre nor are used, directly or not, by one that does."""
    ns = data["nodes"]
    users = [[] for _ in ns]
    for i, n in enumerate(ns):
        for u in n["u"] + n["p"]:
            users[u].append(i)

    def closure(start, step):
        seen, todo = set(start), list(start)
        while todo:
            for v in step(todo.pop()):
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        return seen

    on = closure([i for c in data["centres"] for i in c["ids"]], lambda i: users[i])
    out = set(range(len(ns))) - closure(on, lambda i: ns[i]["u"] + ns[i]["p"])
    print(f"{len(ns) - len(on)} rest on no centre; {len(out)} of them are loose (feed none either)")
    for k, c in enumerate(data["chapters"]):
        mine = [n for i, n in enumerate(ns) if i in out and n["c"] == k]
        if mine:
            print(f"\n{c['t']}: {len(mine)} of {sum(n['c'] == k for n in ns)}")
            for n in mine:
                print(f"  {n['id']}  {n['t']}")


def main():
    data = build()
    if "--loose" in sys.argv:
        loose(data)
        return
    for w in warnings:
        print("warning:", w)
    edges = sum(len(n["u"]) + len(n["p"]) for n in data["nodes"])
    size = f"{len(data['nodes'])} statements, {edges} links, {len(data['chapters'])} chapters"
    if "--check" in sys.argv:
        ns = data["nodes"]
        novel = {i for i, n in enumerate(ns) if any(data["remarks"][r]["nov"] for r in n["r"])}
        named = {i for i, n in enumerate(ns) if n["cite"]}
        old = {i for i, n in enumerate(ns) if n["thesis"]}
        print(f"prior work: {len(named)} name a source, {len(old)} a thesis equation, {len(novel)} belong to a claim in the "
              f"register, {len(ns) - len(named | old | novel)} have none of these")
        print(size)
        return
    rest = [a for a in sys.argv[1:] if not a.startswith("--")]
    out = Path(rest[0]) if rest else ROOT / "blueprint" / "web" / "map"
    out.mkdir(parents=True, exist_ok=True)
    shutil.copy(PAGE, out / "index.html")
    # one statement per line, so the file can be read and compared
    head = json.dumps({k: v for k, v in data.items() if k != "nodes"}, ensure_ascii=False)
    rows = ",\n".join(json.dumps(n, ensure_ascii=False) for n in data["nodes"])
    (out / "data.json").write_text(f'{head[:-1]}, "nodes": [\n{rows}\n]}}\n')
    print(f"wrote {out} ({size})")


if __name__ == "__main__":
    main()
