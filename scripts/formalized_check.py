#!/usr/bin/env python3
"""Check every citation in thesis/formalized/formalized.tex (the 2023 thesis,
formalized: the frozen companion to the paper), so its concordance never points
at a renamed, unfinished or renumbered result.

- \\lean{Name}: a proved declaration (no sorry), as in handbook_check.py.
- \\hb{label}{n} / \\hbsec{label}{n}: the label exists in handbook/handbook.tex
  and is currently number n (--fix rewrites stale numbers).
- \\finding{n}: item n exists in FINDINGS.md.
- \\psec{label} / \\papp{label}: the label exists in paper/paper.tex.
- Every entry of "Corrections and sharpenings" cites a Finding or the paper.

    python3 scripts/formalized_check.py          # check
    python3 scripts/formalized_check.py --fix    # rewrite stale handbook numbers
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(Path(__file__).resolve().parent))
from paper_check import handbook_numbers, strip_comments  # noqa: E402

DOC = ROOT / "thesis" / "formalized" / "formalized.tex"


def main():
    fix = "--fix" in sys.argv[1:]
    raw = DOC.read_text()
    body = strip_comments(raw).split(r"\begin{document}", 1)[1]
    bad = []

    proved = set(subprocess.run(
        [sys.executable, str(ROOT / "scripts" / "progress.py"), "--proved"],
        capture_output=True, text=True, check=True).stdout.split())
    names = re.findall(r"\\lean\{([^}]+)\}", body)
    bad += [f"\\lean{{{n}}} is not a proved declaration"
            for n in names if n not in proved]

    nums = handbook_numbers()
    stale = {}
    cites = re.findall(r"\\(hb|hbsec)\{([^}]+)\}\{([^}]+)\}", body)
    for kind, label, n in cites:
        want = "res:" if kind == "hb" else "sec:"
        if not label.startswith(want) or label not in nums:
            bad.append(f"\\{kind}{{{label}}}: no such handbook "
                       f"{'result' if kind == 'hb' else 'section'}")
        elif str(nums[label]) != n:
            stale[(kind, label, n)] = str(nums[label])
    if fix and stale:
        for (kind, label, n), new in stale.items():
            raw = raw.replace(f"\\{kind}{{{label}}}{{{n}}}",
                              f"\\{kind}{{{label}}}{{{new}}}")
        DOC.write_text(raw)
        print(f"formalized: rewrote {len(stale)} stale handbook numbers")
    else:
        bad += [f"\\{k}{{{l}}}{{{n}}}: the handbook now numbers it {new} "
                "(run with --fix)" for (k, l, n), new in stale.items()]

    findings = set(re.findall(r"^(\d+)\. \*\*",
                              (ROOT / "FINDINGS.md").read_text(), re.M))
    fcites = re.findall(r"\\finding\{([^}]+)\}", body)
    bad += [f"\\finding{{{n}}}: no such item in FINDINGS.md"
            for n in fcites if n not in findings]

    paper = strip_comments((ROOT / "paper" / "paper.tex").read_text())
    labels = set(re.findall(r"\\label\{([^}]+)\}", paper))
    pcites = re.findall(r"\\(?:psec|papp)\{([^}]+)\}", body)
    bad += [f"paper label {l} does not exist" for l in pcites if l not in labels]
    bad += [f"bare \\ref{{{l}}}: use \\psec or \\papp"
            for l in re.findall(r"\\ref\{([^}]+)\}", body)]

    # Every correction names its Finding or the paper section that explains it.
    sec = re.search(r"\\section\{Corrections and sharpenings\}(.*?)\\section\{",
                    body, re.S)
    if sec is None:
        bad.append("no 'Corrections and sharpenings' section")
    else:
        items = re.split(r"\\item\[", sec.group(1))[1:]
        for it in items:
            if "\\psec" not in it and "\\papp" not in it:
                bad.append("correction without a paper section: " + it[:50].strip())
            if "\\finding" not in it and "Notation" not in it[:12]:
                bad.append("correction without a Finding: " + it[:50].strip())

    for b in bad:
        print("formalized:", b)
    print(f"formalized: {len(names)} Lean names, {len(cites)} handbook citations, "
          f"{len(fcites)} findings, {len(pcites)} paper links; {len(bad)} problems")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
