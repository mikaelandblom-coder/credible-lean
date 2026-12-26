#!/usr/bin/env python3
"""How much the Lean theorems build on each other, and which proofs are near-copies. Text matching, not Lean:
approximate (simp sets, instances and implicit uses are not seen). Numbers and limits: notes/reuse-measure.md.

    python3 scripts/reuse.py                  # the whole library, near-copies listed
    python3 scripts/reuse.py --since COMMIT   # only theorems whose name is not in COMMIT's library (full hash in a shallow clone)
    python3 scripts/reuse.py --find WORD ...  # declarations whose name, docstring or statement has every word
"""
import collections
import io
import re
import subprocess
import sys
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                  r"(theorem|lemma|def|abbrev|structure|instance)\s+([^\s:({\[]+)")
STOP = re.compile(r"^(@\[|private|protected|noncomputable|theorem|lemma|def|abbrev|structure|instance|end\b|"
                  r"namespace|section|open|variable|omit|set_option|example)")
IDENT = re.compile(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")
NEAR, NGRAM, MIN_TOKENS = 0.6, 6, 60  # a near-copy: proofs of 60+ tokens sharing 60 % of their 6-token runs


def strip(text):
    text = re.sub(r"/-.*?-/", lambda m: re.sub(r"[^\n]", "", m[0]), text, flags=re.S)
    return re.sub(r"--.*", "", text)


def files_at(commit=None):
    if commit is None:
        return {str(p.relative_to(ROOT)): p.read_text() for p in sorted((ROOT / "Credibility").rglob("*.lean"))}
    git = ["git", "-C", str(ROOT)]
    if subprocess.run(git + ["cat-file", "-e", commit + "^{commit}"], capture_output=True).returncode:
        subprocess.run(git + ["fetch", "-q", "--depth=1", "origin", commit], check=True)  # shallow clone
    tar = subprocess.run(git + ["archive", commit, "Credibility"], check=True, capture_output=True).stdout
    with tarfile.open(fileobj=io.BytesIO(tar)) as t:
        return {m.name: t.extractfile(m).read().decode() for m in t if m.name.endswith(".lean")}


def declarations(files):
    out = []
    for path, text in files.items():
        raw, lines = text.split("\n"), strip(text).split("\n")
        spaces, opened, i = [], set(), 0
        while i < len(lines):
            line = lines[i]
            if m := re.match(r"namespace\s+(\S+)", line):
                spaces.append(m[1])
            elif (m := re.match(r"end\s+(\S+)", line)) and spaces and spaces[-1] == m[1]:
                spaces.pop()
            elif m := re.match(r"open\s+(?:scoped\s+)?([^(]*)", line):
                opened |= {w for w in m[1].split() if w != "in"}
            elif m := DECL.match(line):
                j = i + 1
                while j < len(lines) and not STOP.match(lines[j]):
                    j += 1
                body = "\n".join(lines[i:j]).rstrip()
                k, doc = i, ""
                while k and not raw[k - 1].strip() == "" and not DECL.match(raw[k - 1]):
                    k -= 1
                doc = " ".join(raw[k:i])
                cut = body.find(":=")
                out.append(dict(file=path, line=i + 1, thm=m[1] in ("theorem", "lemma"), space=".".join(spaces),
                                opened=set(opened), name=".".join(spaces + [m[2]]), doc=doc,
                                head=body if cut < 0 else body[:cut], proof="" if cut < 0 else body[cut + 2:]))
                i = j
                continue
            i += 1
    return out


def uses(decls):
    """For each declaration, the project declarations its text refers to."""
    full = collections.defaultdict(list)
    leaf = collections.defaultdict(list)
    for k, d in enumerate(decls):
        full[d["name"]].append(k)
        leaf[d["name"].split(".")[-1]].append(k)
    out = []
    for k, d in enumerate(decls):
        parts = d["space"].split(".") if d["space"] else []
        scopes = [".".join(parts[:n]) for n in range(len(parts), -1, -1)]
        scopes += [".".join(filter(None, [s, o])) for o in d["opened"] for s in scopes[:]]
        found = set()
        for w in set(IDENT.findall(d["head"] + " " + d["proof"])):
            hit = next((full[n] for s in scopes if (n := f"{s}.{w}" if s else w) in full), None)
            if hit is None and "." in w and not w[0].isupper() or hit is None and re.match(r"[A-Z]\w?\.", w):
                # dot notation on a variable (`hK.foo`, `M.K_posDef`): the last part, if only one namespace has it
                cand = leaf.get(w.split(".")[-1], [])
                hit = cand if len({decls[c]["name"] for c in cand}) == 1 else \
                    [c for c in cand if decls[c]["file"] == d["file"]][:1]
            found |= {h for h in hit or [] if h != k}
        out.append(found)
    return out


def near_copies(decls):
    grams, index = {}, collections.defaultdict(list)
    for k, d in enumerate(decls):
        tok = re.findall(r"[\w'.]+|[^\s\w]", d["proof"])
        if d["thm"] and len(tok) >= MIN_TOKENS:
            grams[k] = {tuple(tok[i:i + NGRAM]) for i in range(len(tok) - NGRAM + 1)}
            for g in grams[k]:
                index[g].append(k)
    shared = collections.Counter()
    for ks in index.values():
        if len(ks) <= 25:
            shared.update((a, b) for i, a in enumerate(ks) for b in ks[i + 1:])
    pairs = ((c / len(grams[a] | grams[b]), a, b) for (a, b), c in shared.items())
    return sorted((p for p in pairs if p[0] >= NEAR), reverse=True), len(grams)


def main():
    args = sys.argv[1:]
    decls = declarations(files_at())
    if "--find" in args:
        words = [w.lower() for w in args[args.index("--find") + 1:]]
        for d in decls:
            if all(w in (d["name"] + d["doc"] + d["head"]).lower() for w in words):
                print(f"{d['file']}:{d['line']}  {d['name']}")
        return
    old = set()
    if "--since" in args:
        old = {d["name"] for d in declarations(files_at(args[args.index("--since") + 1]))}
    ref = uses(decls)
    new = [k for k, d in enumerate(decls) if d["thm"] and d["name"] not in old]
    if not new:
        print("no new theorems")
        return
    build = sum(any(decls[u]["thm"] and decls[u]["file"] != decls[k]["file"] for u in ref[k]) for k in new)
    times = collections.Counter(u for r in ref for u in r)
    print(f"theorems {len(new)}{' new' if old else ''}; build on a theorem of another file {build} ({build / len(new):.1%}); "
          f"used twice or more {sum(times[k] >= 2 for k in new) / len(new):.0%}")
    pairs, long = near_copies(decls)
    pairs = [p for p in pairs if {p[1], p[2]} & set(new)]
    cross = sum(decls[a]["file"] != decls[b]["file"] for _, a, b in pairs)
    print(f"near-copies: {len(pairs)} pairs, {cross} of them across files ({long} proofs of {MIN_TOKENS}+ tokens in the library)")
    for s, a, b in pairs:
        where = "across files" if decls[a]["file"] != decls[b]["file"] else "same file"
        print(f"  {s:.0%} {where}: {decls[a]['file']}:{decls[a]['line']} {decls[a]['name']} ~ "
              f"{decls[b]['file']}:{decls[b]['line']} {decls[b]['name']}")
    if "--top" in args:
        for k, c in times.most_common(12):
            print(c, decls[k]["name"])


main()
