#!/usr/bin/env python3
r"""Write the paper's ledger of study results (paper/studies.tex) from
studies/LOG.md and the paper's own study citations.

The paper cites a study observation as \study{n} (printed "Sn", linked to
studies/LOG.md). This script lists every cited observation in Appendix C,
grouped by its trust label in the log (exact, theory, numerical,
hypothesis) and with the sections that cite it, so what is proved and what
is numerical stay apart:

    python3 scripts/paper_studies.py           # rewrite paper/studies.tex
    python3 scripts/paper_studies.py --check   # CI: fail if it drifted

It also fails if paper.tex writes a study number by hand (a bare "S12"
instead of \study{12}), or cites one that LOG.md does not have.
"""
import re
import sys
import unicodedata
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPER = ROOT / "paper" / "paper.tex"
LOG = ROOT / "studies" / "LOG.md"
OUT = ROOT / "paper" / "studies.tex"

# Real data rather than a simulated world (by the study script's name).
REAL = ("hachemeister", "workerscomp", "lgpif", "rma-corn", "uzb-", "cas-schedulep", "article3-sizecurve", "article8-lag-year", "real-gain", "cas-realtime", "cas-bf",
        "article8-safe", "article10-fitted-k", "article10-k-error", "article10-heldout-loss", "article10-gain-refit")
# Simulation with a real-data hold-out in the same study.
MIXED = ("ultimate-se", "ultimates-pricing", "ultimates-persist", "ultimates-market", "article10-range")

# Plain text from LOG.md to LaTeX (the paper has no Unicode fonts).
UNI = {
    "θ": r"\theta", "ρ": r"\rho", "σ": r"\sigma", "τ": r"\tau",
    "λ": r"\lambda", "Λ": r"\Lambda", "Σ": r"\Sigma", "φ": r"\varphi",
    "κ": r"\kappa", "η": r"\eta", "ζ": r"\zeta", "β": r"\beta", "≥": r"\ge", "≤": r"\le", "≻": r"\succ",
    "±": r"\pm", "×": r"\times", "−": "-", "²": "^2", "₃": "_3",
    "ⱼ": "_j", "⁺": "^+", ">": ">", "<": "<", "∝": r"\propto", "∈": r"\in", "*": "^*",
    "ₜ": "_t", "δ": r"\delta", "γ": r"\gamma", "μ": r"\mu", "ν": r"\nu", "ψ": r"\psi",
    "α": r"\alpha", "ω": r"\omega", "Δ": r"\Delta", "Γ": r"\Gamma", "ε": r"\varepsilon", "ℓ": r"\ell",
    "≈": r"\approx", "≠": r"\ne", "→": r"\to", "∑": r"\sum", "∞": r"\infty",
    "₀": "_0", "₁": "_1", "₂": "_2", "ᵢ": "_i", "ₖ": "_k", "ₙ": "_n", "ₐ": "_a", "ᵦ": "_b",
    "ᵀ": "^T", "⁻": "^-", "¹": "^1", "³": "^3", "∼": r"\sim", "≪": r"\ll", "√": r"\surd",
}
TEXT = {"§": r"\S{}", "–": "--", "—": "---", "…": r"\ldots{}", "’": "'", "·": r"$\cdot$"}


def latex(s):
    """LaTeX for a LOG.md headline: Greek and symbols in math, a combining
    hat or tilde on the letter before it."""
    s = unicodedata.normalize("NFD", s).replace("`", "")
    # x^(k-s) is a superscript
    s = re.sub(r"\^\(([^)]*)\)", lambda m: "\x01^{" + m.group(1).replace("\u2212", "-") + "}\x01", s)
    s = re.sub(r"\*\*([^*]+)\*\*", r"\\emph{\1}", s)
    s = re.sub(r"\*([^*]+)\*", r"\\emph{\1}", s)
    # a one-letter symbol with a short subscript (v_j, w_max) goes into math
    s = re.sub(r"\b([A-Za-z])_([A-Za-z0-9]{1,3})\b", "$\\1\0{\\2}$", s)
    s = s.replace("%", r"\%").replace("&", r"\&").replace("_", r"\_").replace("\0", "_")
    out, i = [], 0
    while i < len(s):
        c = s[i]
        nxt = s[i + 1] if i + 1 < len(s) else ""
        if nxt == "\u0308" and c.isascii():  # umlaut, as in Bühlmann
            out.append(f'\\"{c}')
            i += 2
            continue
        if nxt in ("\u0302", "\u0303", "\u0304"):
            base = UNI.get(c, c)
            acc = {"\u0302": r"\hat", "\u0303": r"\tilde", "\u0304": r"\bar"}[nxt]
            out.append(f"${acc}{{{base}}}$")
            i += 2
            continue
        if c in UNI:
            out.append(f"${UNI[c]}$")
        elif c in TEXT:
            out.append(TEXT[c])
        elif ord(c) > 127:
            sys.exit(f"paper_studies.py: no LaTeX for {c!r} in {s!r}; add it to UNI or TEXT")
        else:
            out.append(c)
        i += 1
    # merge adjacent math: "$\sigma$$_j$" -> "$\sigma_j$"
    return re.sub(r"\$\$", "", "".join(out).replace("\x01", "$"))


def log_entries():
    """n -> (label, headline, script) from LOG.md's entries and index."""
    text = LOG.read_text()
    index = {}
    for m in re.finditer(r"^\| S(\d+) \| ([^|]*)\| ([^|]*)\|", text, re.M):
        index[int(m.group(1))] = (m.group(2).strip(), m.group(3).strip())
    entries = {}
    for m in re.finditer(r"^- S(\d+)\. \*\[([^\]]+)\]\*\s*(.*?)(?=\n\s*\n|\n- S\d+\.|\n#|\Z)",
                         text, re.M | re.S):
        n = int(m.group(1))
        body = " ".join(m.group(3).split())
        h = re.match(r"\*\*(.+?)\*\*", body)
        head = h.group(1) if h else re.split(r"(?<=[a-z0-9)])[.:] ", body)[0]
        head = head.rstrip(".:")
        script, ihead = index.get(n, ("", ""))
        if head.endswith(")") and "hypothesis" in head or len(head.split()) < 3 or head.startswith("Why ("):
            head = ihead or head
        # the General line and its indented continuation lines, up to the next field
        g = re.search(r"\*General:\*\s*(.*?)(?=\n\s*\n|\n {0,2}(?:\*\*|\*[A-Z][^*\n]*:\*|[-|#])|\Z)", m.group(3), re.S)
        gen = " ".join(g.group(1).split()).rstrip(".") if g else None
        entries[n] = (m.group(2), head, script, gen)
    for n, (script, ihead) in index.items():
        entries.setdefault(n, ("numerical", ihead, script, None))
    return entries


def group(label, script):
    if any(r in script for r in REAL):
        return "real"
    if any(r in script for r in MIXED):
        return "mixed"
    kinds = set(re.findall(r"exact|theory|derived|numerical|hypothesis", label))
    if kinds == {"exact"}:
        return "exact"
    if "exact" in kinds:
        return "exact+"
    if kinds & {"theory", "derived"}:
        return "theory"
    if kinds == {"hypothesis"}:
        return "hypothesis"
    return "numerical"


GROUPS = [
    ("exact", "Exact",
     "Computed from the second moments with the true parameters, or from a proved formula; "
     "no simulation error, and true for any noise with those moments. The numbers still "
     "depend on the worlds chosen."),
    ("exact+", "Exact in part",
     "One part is a formula (as above), the other a simulation; the log says which is which."),
    ("theory", "Explained by theory",
     "The direction or mechanism follows from a known result; its size is numerical."),
    ("numerical", "Numerical",
     "Seen in the simulated worlds only, within Monte Carlo error. May change with the world, "
     "the noise law or the fits. Such a study supports nothing by itself: the text cites it as an "
     "example, a counterexample or an open question."),
    ("hypothesis", "Hypothesis",
     "A proposed explanation, not checked on its own."),
    ("mixed", "Simulation and real data",
     "A simulated world and a hold-out on public data in the same study; the log says which "
     "number comes from which."),
    ("real", "On real data",
     "Held-out comparisons on public data sets: evidence about one portfolio, not a theorem "
     "and not a simulation."),
]


STATUS = ("proved", "partly", "refuted in general", "open", "none")


def general(text, hb):
    """LaTeX for a General: line, with handbook labels, Findings and studies as links."""
    out = []
    text = re.sub(r"\bhandbook `?(?=res:)", "", text)  # \\hb already prints "Handbook"
    # bookkeeping about the project's plan files is not for the paper's reader
    text = re.sub(r"\s*\.?\s*Not added to `?PLAN\.md`? Pending[^.]*(\.|$)", "", text)
    for part in re.split(r"(res:[A-Za-z0-9_]+|Finding \d+|\bS\d+\b)", text):
        if part.startswith("res:"):
            if part not in hb:
                sys.exit(f"paper_studies.py: {part} is not a handbook result")
            out.append(f"\\hb{{{part}}}{{{hb[part]}}}")
        elif part.startswith("Finding "):
            out.append(f"\\finding{{{part.split()[1]}}}")
        elif re.fullmatch(r"S\d+", part):
            out.append(f"\\study{{{part[1:]}}}")
        else:
            out.append(latex(part))
    return "".join(out)


def strip_comments(tex):
    return re.sub(r"(?<!\\)%.*", "", tex)


def citations(tex):
    """n -> list of section numbers citing \\study{n} (appendix sections as letters)."""
    tex = tex.split(r"\begin{document}", 1)[1]
    cites, sec, app = {}, 0, False
    pat = r"\\appendix|\\section\{|\\study\{(\d+)\}(?:--\\study\{(\d+)\})?"
    for m in re.finditer(pat, tex):
        if m.group(0) == r"\appendix":
            app, sec = True, 0
        elif m.group(0) == r"\section{":
            sec += 1
        else:
            name = chr(64 + sec) if app else str(sec)
            lo = int(m.group(1))
            hi = int(m.group(2)) if m.group(2) else lo
            for n in range(lo, hi + 1):  # a range S30--S32 cites S31 too
                lst = cites.setdefault(n, [])
                if name not in lst:
                    lst.append(name)
    return cites


def bare_numbers(tex):
    """Lines of paper.tex that write a study number by hand."""
    bad = []
    for i, line in enumerate(strip_comments(tex).splitlines(), 1):
        line = re.sub(r"\\study\{\d+\}", "", line)
        if re.search(r"(?<![\\\w])S\d{1,3}\b", line):
            bad.append(f"paper.tex:{i}: {line.strip()[:90]}")
    return bad


def render(entries, cites, hb):
    lines = [
        "% Generated by scripts/paper_studies.py from studies/LOG.md and the",
        "% \\study{} citations in paper.tex; do not edit.",
    ]
    counts = {s: sum(1 for n in cites if (entries[n][3] or "").startswith(s)) for s in STATUS}
    lines += ["", f"Of the {len(cites)} studies cited, a statement for every world covers"
              f" {counts['proved']} (\\emph{{proved}}) and part of {counts['partly']}"
              f" (\\emph{{partly}}); it contradicts {counts['refuted in general']}"
              f" (\\emph{{refuted in general}}); {counts['open']} are \\emph{{open}}, candidates"
              f" for one; for {counts['none']} none is expected (\\emph{{none}}: one data set,"
              " or the study design)."]
    for key, title, blurb in GROUPS:
        rows = [n for n in sorted(cites) if group(entries[n][0], entries[n][2]) == key]
        if not rows:
            continue
        lines += ["", f"\\paragraph{{{title} ({len(rows)}).}}", blurb,
                  "\\begin{itemize}\\setlength{\\itemsep}{0pt}"]
        for n in rows:
            label, head, script, gen = entries[n]
            if gen is None:
                sys.exit(f"paper_studies.py: S{n} is cited but has no *General:* line in studies/LOG.md")
            if not gen.startswith(STATUS):
                sys.exit(f"paper_studies.py: S{n}'s General line must start with one of {STATUS}")
            where = ", ".join(("\\S" if s.isdigit() else "App.~" if len(s) == 1 else "") + s
                              for s in cites[n])
            run = re.search(r"runs/([\w.-]+\.js)", script)
            if run and not (ROOT / "studies" / "runs" / run.group(1)).exists():
                sys.exit(f"paper_studies.py: S{n}'s script runs/{run.group(1)} is missing")
            if run:
                where += f"; \\href{{\\repo/studies/runs/{run.group(1)}}}{{\\texttt{{{run.group(1)}}}}}"
            head = latex(head)
            end = "" if head.endswith(("?", ".")) else "."
            lines.append(f"  \\item \\study{{{n}}} ({where}). {head}{end}"
                         f" \\emph{{General:}} {general(gen, hb)}.")
        lines.append("\\end{itemize}")
    return "\n".join(lines) + "\n"


def main():
    tex = PAPER.read_text()
    entries = log_entries()
    errors = bare_numbers(tex)
    cites = citations(strip_comments(tex))
    # a listed study that names another one in its headline or General line pulls it in
    # (one step), so no entry of Appendix C points at a study the appendix lacks
    for n in sorted(cites):
        _, head, _, gen = entries.get(n, ("", "", "", None))
        for m in sorted({int(x) for x in re.findall(r"\bS(\d+)\b", head + " " + (gen or ""))}):
            if m != n and m in entries and m not in cites:
                cites[m] = []
            if m in cites and not cites[m]:
                cites[m].append(f"cited by S{n}")
    errors += [f"\\study{{{n}}}: S{n} is not in studies/LOG.md" for n in cites if n not in entries]
    if errors:
        print("\n".join(errors))
        sys.exit("paper_studies.py: write study numbers as \\study{n}, for numbers LOG.md has")
    sys.path.insert(0, str(ROOT / "scripts"))
    from paper_check import handbook_numbers
    hb = {k: v for k, v in handbook_numbers().items() if k.startswith("res:")}
    out = render(entries, cites, hb)
    if "--check" in sys.argv:
        if not OUT.exists() or OUT.read_text() != out:
            sys.exit("paper_studies.py: paper/studies.tex is stale; run python3 scripts/paper_studies.py")
        print(f"paper_studies.py: ledger current ({len(cites)} studies cited)")
    else:
        OUT.write_text(out)
        print(f"paper_studies.py: wrote {OUT.relative_to(ROOT)} ({len(cites)} studies cited)")


if __name__ == "__main__":
    main()
