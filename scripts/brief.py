#!/usr/bin/env python3
"""One page on a finding, so that a Lean chat need not read whole files.

Prints the index row and entry of FINDINGS.md; for each Lean file the entry names, the module
docstrings, the scope lines (`namespace`, `variable`, `open`, `omit` ...) and every declaration's
docstring and statement, proofs left out (`:= … [n lines]`; definitions and structures in full);
and one line per place the finding is mentioned. Declarations named or linked in other files are
printed alone. Proofs are never needed to trust a statement here: it is copied, not rewritten.

    python3 scripts/brief.py 192 [193 ...]
    python3 scripts/brief.py --proof exact_pool_unbounded      # one declaration with its proof
    python3 scripts/brief.py --file Price/ShrinkRates          # outline one file
    python3 scripts/brief.py 192 --no lemmas,mentions          # leave parts out
    python3 scripts/brief.py 192 --part 2                      # the next part of a long brief
"""
import argparse
import re
import sys

import novelty_check
from blueprint_find import declarations
from progress import ENTRY, FIND, ROOT, ROW, SRC, lean_files

PARTS = ("index", "entry", "lean", "moddoc", "docs", "lemmas", "mentions")
LIMIT = 28000  # a longer output is cut off by the tool that runs the script
MODS = r"(?:(?:private|protected|noncomputable|scoped|local|nonrec|unsafe)\s+)*"
ATTR = r"(?:@\[[^\]]*\]\s*)*"
KINDS = "theorem|lemma|def|abbrev|structure|class|inductive|instance|example"
DECL = re.compile(rf"^{ATTR}{MODS}({KINDS})\b")
# a line that starts a new top-level command (in text with the comments blanked)
COMMAND = re.compile(rf"^(?:@\[|{MODS}(?:{KINDS}|section|namespace|end|variable|open|omit|include|"
                     r"set_option|attribute|universe|notation|macro|syntax|export|import)\b)", re.M)
OPENERS, CLOSERS = "([{⟨⦃⟮", ")]}⟩⦄⟯"


def mask(text):
    """Blank comments, strings and character literals, keeping every position and line."""
    outside = re.compile(r"""/-|--[^\n]*|"(?:\\.|[^"\\])*"|(?<![\w'])'(?:\\.|[^'\\\n])'""")
    inside = re.compile(r"/-|-/")  # a block comment (and docstring) may nest and may hold `--/`
    out, i, depth, start = list(text), 0, 0, 0
    while m := (inside if depth else outside).search(text, i):
        i = m.end()
        start = start if depth else m.start()
        depth += (m.group() == "/-") - (m.group() == "-/")
        if not depth:
            out[start:i] = re.sub(r"[^\n]", " ", text[start:i])
    if depth:
        out[start:] = re.sub(r"[^\n]", " ", text[start:])
    return "".join(out)


def cut(code):
    """Where the proof or body of a theorem starts: the first `:=`, `where` or `| … =>` line
    outside brackets that no `let`/`have` of the statement owns. None if there is none."""
    depth = lets = 0
    for m in re.finditer(r":=|\b(?:let|letI|haveI|have)\b|\bwhere\b|\n[ \t]*\|(?= [^|\n]*=>)|[^\w\n:]", code):
        t = m.group()
        if t in OPENERS:
            depth += 1
        elif t in CLOSERS:
            depth -= 1
        elif depth:
            continue
        elif t in ("let", "letI", "haveI", "have"):
            lets += 1
        elif t == ":=" and lets:
            lets -= 1
        elif t in (":=", "where") or t.startswith("\n") and not code[:m.start()].rstrip().endswith((":", "≤", "<", "=")):
            return m.start()
    return None


def blocks(path):
    """(line, kind, text, docstring, module docstrings before it) per top-level command."""
    text = path.read_text()
    code = mask(text)
    starts = [m.start() for m in COMMAND.finditer(code)]
    # a line with only attributes belongs to the declaration below it
    starts = [s for i, s in enumerate(starts)
              if not (i and re.fullmatch(rf"\s*{ATTR}\s*", code[starts[i - 1]:s]))]
    end, doc = 0, ""
    for s, stop in zip(starts, starts[1:] + [len(code)]):
        gap = text[end:s]
        mods = re.findall(r"/-!.*?-/", gap, re.S)
        found = re.findall(r"/--.*?-/", gap, re.S)
        doc = found[-1] if found else doc
        end = s + len(code[s:stop].rstrip())
        body = text[s:end]
        m = DECL.match(re.sub(r"^(?:(?:omit|open|set_option|include)\b.*?\bin\s+)+", "", code[s:end], flags=re.S))
        kind = m.group(1) if m else "scope"
        yield text.count("\n", 0, s) + 1, kind, body, doc if m else "", mods
        if m:
            doc = ""
    tail = re.findall(r"/-!.*?-/", text[end:], re.S)
    if tail:
        yield text.count("\n", 0, end) + 1, "scope", "", "", tail


def statement(kind, body):
    if kind not in ("theorem", "lemma", "instance", "example"):
        return body
    i = cut(mask(body))
    if i is None:
        return body
    n = body[i:].count("\n") + 1
    return f"{body[:i].rstrip()} := … [{n} line{'s' * (n > 1)} left out]"


def outline(path, skip, only=None):
    """The file without proofs. `only`: line numbers of the declarations to keep."""
    rel = path.relative_to(ROOT).as_posix()
    out, scopes, shown, ins = [f"### {rel}" + (" (only the declarations named; --file outlines all)" if only else "")], [[]], [], []
    for line, kind, body, doc, mods in blocks(path):
        if "moddoc" not in skip and only is None:
            out += mods
        if kind == "scope":
            word = (body.split() or [""])[0]
            if body.endswith(" in"):  # `omit`/`include … in`: part of the next declaration's statement
                ins.append(body)
            elif only is None:
                out += [f"-- imports: {', '.join(body.split()[1:])}" if word == "import" else body] if body else []
            elif word in ("namespace", "section") or body.startswith("noncomputable section"):
                scopes.append([body])
            elif word == "end" and len(scopes) > 1:
                scopes.pop()
            elif word in ("variable", "open", "universe", "include", "local", "notation"):
                scopes[-1].append(body)
            continue
        before, ins = ins, []
        if line not in only if only is not None else kind == "lemma" and "lemmas" in skip:
            continue
        if only is not None:
            now = [s for level in scopes for s in level]
            if now != shown:  # repeat the scope only when it has changed
                same = next((i for i, (a, b) in enumerate(zip(now, shown)) if a != b), min(len(now), len(shown)))
                out += ([f"-- (scope back to the first {same} lines)"] if same < len(shown) else []) + now[same:]
                shown = now
        out += before + [f"-- {rel}:{line}"] + ([doc] if doc and "docs" not in skip else []) + [statement(kind, body)]
    return out


def mentions(n):
    """One line per place that says "Finding n" or "→ n"; a bare number is not found."""
    files = [ROOT / "FINDINGS.md"] + [f for pat in (
        "notes/*.md", "blueprint/src/chapters/*.tex", "handbook/outline.md", "paper/outline.md",
        "studies/thesis-topics/outline.md", "studies/PLAN*.md", "studies/novelty.md",
        "studies/literature.md") for f in sorted(ROOT.glob(pat))]
    ref = re.compile(r"(?:Findings?|→)[\s~]+(\d+(?:(?:\s*(?:,|/|and|–|--|-)\s*)\d+)*)")
    out = []
    for f in files:
        for i, line in enumerate(f.read_text().splitlines(), 1):
            for m in ref.finditer(line):
                parts = re.split(r"\s*(?:,|/|and)\s*", m.group(1))
                spans = [[int(x) for x in re.findall(r"\d+", p)] for p in parts]
                if any(s[0] <= n <= s[-1] for s in spans):
                    start = max(0, m.start() - 40)
                    out.append(f"{f.relative_to(ROOT)}:{i}: {line[start:start + 150].strip()}")
                    break
    return out


def lookup(name, decls):
    """Full declaration names that are `name` or end in `.name`."""
    return [name] if name in decls else [d for d in decls if d.endswith("." + name)]


def place(url):
    path, line = url.split("/blob/main/")[1].split("#L")
    return ROOT / path, int(line)


def lean_part(entry, row, skip, decls):
    text = entry + row
    files, only, notes = [], {}, []
    for p in dict.fromkeys(re.findall(r"[\w/]+\.lean", text)):
        hit = [f for f in lean_files() if ("/" + f.as_posix()).endswith("/" + p)]
        files += [f for f in hit if f not in files]
        if not hit and not (ROOT / p).exists() and not (ROOT / "scripts" / p).exists():
            notes.append(f"!! {p}, named in the entry, is not in Credibility/ (renamed?)")
    linked = [u.split(")")[0] for u in text.split(FIND)[1:]]
    # short words in backticks are variables (`m`, `S`), not names
    quoted = [q for q in re.findall(r"`([A-Za-z_][\w.']*)`", entry) if len(q) > 5 or "_" in q or "." in q]
    for name in linked + quoted:
        hit = lookup(name, decls)
        if len(hit) == 1:
            f, line = place(decls[hit[0]])
            if f not in files:
                only.setdefault(f, set()).add(line)
        elif name in linked:
            notes.append(f"!! {name}: linked, but {len(hit)} declarations match")
    out = notes
    for f in files:
        out += outline(f, skip)
    for f, lines in sorted(only.items()):
        out += outline(f, skip, lines)
    return out or ["!! the entry names no Lean file or declaration"]


def brief(n, skip, decls):
    text = (ROOT / "FINDINGS.md").read_text()
    start = next((m.start() for m in ENTRY.finditer(text) if int(m.group(1)) == n), None)
    if start is None:
        sys.exit(f"no Finding {n} in FINDINGS.md")
    stop = re.compile(r"^(?:\d+\. \*\*|## )", re.M).search(text, start + 5)
    entry = text[start:stop.start() if stop else len(text)].rstrip()
    row = next((m.group() for m in ROW.finditer(text) if int(m.group(1)) == n), "!! no index row")
    line = text.count("\n", 0, start) + 1
    out = [f"## Finding {n}"]
    if "index" not in skip:
        out.append(re.sub(re.escape(FIND) + r"[^)]*", "", row).replace("]()", "]"))
    if "entry" not in skip:
        out += [f"-- FINDINGS.md:{line}", entry]
    if "lean" not in skip:
        out += lean_part(entry, row, skip, decls)
    if "mentions" not in skip:
        here = range(line, line + entry.count("\n") + 1)
        claims = novelty_check.register()[0]
        out += ['### mentioned in (as "Finding n" or "→ n"; bare numbers are not searched)']
        out += [f"studies/novelty.md {i} [{claims[i][1]}, read {claims[i][3]}, {claims[i][2]}]: {claims[i][0][:150]}"
                for i, _ in novelty_check.TAG.findall(entry) if i in claims]
        out += [m for m in mentions(n) if not (m.startswith("FINDINGS.md:") and int(m.split(":")[1]) in here)]
    return out


def proof(name, decls):
    hit = lookup(name, decls)
    if len(hit) != 1:
        sys.exit(f"{name}: {len(hit)} declarations match " + " ".join(sorted(hit)))
    path, line = place(decls[hit[0]])
    out = outline(path, set(), {line})[1:]
    body = next(b for i, _, b, _, _ in blocks(path) if i == line)
    return out[:-1] + [body]


def parts(text):
    """Split at line breaks into pieces the tool output does not cut."""
    out = [""]
    for line in text.splitlines(keepends=True):
        if out[-1] and len(out[-1]) + len(line) > LIMIT:
            out.append("")
        out[-1] += line
    return out


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("findings", type=int, nargs="*")
    a.add_argument("--proof", metavar="NAME", help="one declaration with its full proof")
    a.add_argument("--file", action="append", default=[], help="outline this Lean file (module path)")
    a.add_argument("--no", default="", help="parts to leave out: " + ",".join(PARTS))
    a.add_argument("--part", type=int, default=1)
    x = a.parse_args()
    skip = set(filter(None, x.no.split(",")))
    if skip - set(PARTS):
        sys.exit(f"--no takes {','.join(PARTS)}")
    decls = declarations()
    out = proof(x.proof, decls) if x.proof else []
    for p in x.file:
        hit = [f for f in lean_files() if ("/" + f.as_posix()).endswith("/" + p.removesuffix(".lean") + ".lean")]
        if not hit:
            sys.exit(f"no file {p} in {SRC.name}/")
        out += outline(hit[0], skip)
    for n in x.findings:
        out += brief(n, skip, decls)
    if not out:
        sys.exit("give finding numbers, --file or --proof")
    text = "\n".join(out) + "\n"
    ps = parts(text)
    if not 1 <= x.part <= len(ps):
        sys.exit(f"there are {len(ps)} parts")
    head = f"brief: {len(text)} characters"
    if len(ps) > 1:
        head += (f", part {x.part} of {len(ps)}; the rest: --part N, or leave parts out with "
                 f"--no {','.join(PARTS)}")
    print(head)
    print(ps[x.part - 1], end="")


if __name__ == "__main__":
    main()
