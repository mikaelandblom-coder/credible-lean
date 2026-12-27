#!/usr/bin/env python3
"""Checks for the article series (paper/journal/series.json). CI runs it without options.

  (no option)      freeze guard + registry sanity + links the posted PDFs contain
  --list           print "n<TAB>tex path" for every article (the CI build step reads it); a working copy
                   of the next version ("next" in the registry) is listed as "n-next"
  --refreeze N     record the current file of article N as its next version (a deliberate act,
                   after the CHANGELOG entry and the new version line are written)

Freeze guard: a posted article (status "posted") must hash to its latest recorded version,
so nobody edits what is on SSRN by accident. A posted PDF also links into the repository
(blob/main/...): every such path must still exist, or the link in the PDF breaks.
"""
import hashlib, json, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REG = ROOT / "paper/journal/series.json"
STATUSES = {"draft", "posted", "retired"}  # retired: never posted, content folded elsewhere, files kept


def load():
    return json.loads(REG.read_text())


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check():
    errs = []
    arts = load()["articles"]
    ns = [a["n"] for a in arts]
    if len(set(ns)) != len(ns):
        errs.append("series.json: repeated article number")
    for a in arts:
        n, tex = a["n"], ROOT / a["tex"]
        if a["status"] not in STATUSES:
            errs.append(f"article {n}: status must be one of {sorted(STATUSES)}")
        if not tex.exists():
            errs.append(f"article {n}: {a['tex']} missing")
            continue
        if a.get("next") and not (ROOT / a["next"]).exists():
            errs.append(f"article {n}: {a['next']} (next version) missing")
        if a["status"] == "posted":
            if not a.get("versions"):
                errs.append(f"article {n}: posted but no version recorded")
                continue
            last = a["versions"][-1]
            if sha(tex) != last["sha256"]:
                errs.append(
                    f"article {n} is posted (version {last['v']}) and {a['tex']} changed. "
                    "Do not edit a posted article. For a new version: write the CHANGELOG entry and the "
                    f"version line, then run scripts/journal_check.py --refreeze {n}.")
            for m in re.finditer(r"https://github\.com/[\w.-]+/[\w.-]+/blob/main/([^\s}\\]+)", tex.read_text()):
                if not (ROOT / m.group(1)).exists():
                    errs.append(f"article {n}: the posted PDF links to {m.group(1)}, which no longer exists")
    return errs


def main(argv):
    if "--list" in argv:
        for a in load()["articles"]:
            print(f"{a['n']}\t{a['tex']}")
            if a.get("next"):
                print(f"{a['n']}-next\t{a['next']}")
        return 0
    if "--refreeze" in argv:
        n = int(argv[argv.index("--refreeze") + 1])
        reg = load()
        a = next(x for x in reg["articles"] if x["n"] == n)
        head = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
        v = (a["versions"][-1]["v"] + 1) if a.get("versions") else 1
        a.setdefault("versions", []).append({"v": v, "date": __import__("datetime").date.today().isoformat(),
                                             "commit": head, "sha256": sha(ROOT / a["tex"])})
        a["status"] = "posted"
        REG.write_text(json.dumps(reg, indent=2, ensure_ascii=False) + "\n")
        print(f"article {n}: version {v} recorded (commit {head}); fix the commit in the version line if it differs")
        return 0
    errs = check()
    for e in errs:
        print("journal_check:", e)
    if not errs:
        print("journal_check: ok")
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
