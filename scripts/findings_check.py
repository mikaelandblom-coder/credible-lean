#!/usr/bin/env python3
"""Check that every Finding in FINDINGS.md can be verified from its index row.

Each row of the index tables ends with an Evidence cell:
- a Lean link `[`Name`](<site>/find/#doc/Full.Name)`: Full.Name must be a proved
  declaration (no sorry) with a source line, so the link opens its statement;
- a study link `[Sn](studies/runs/script)`: Sn must be in the index of
  studies/LOG.md with that script, and the script must exist;
- any other relative link (e.g. an app test): the file must exist.
A **proved** finding needs a Lean link, **partly** a Lean link (and, where the
rest has one, a script, test or note: rows without it are listed as a warning),
**numerical** a script or test. Every numbered entry needs exactly one row.
A claim marked `~~...~~ ⊂ n (link)` is a special case of Finding n: n must have a row,
and Lean links in a claim must be proved declarations too.

    python3 scripts/findings_check.py
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from blueprint_find import declarations  # noqa: E402

FIND = "https://mikaelandblom-coder.github.io/credible-lean/find/#doc/"
text = (ROOT / "FINDINGS.md").read_text()
log = (ROOT / "studies" / "LOG.md").read_text()
proved = set(subprocess.run(
    [sys.executable, str(ROOT / "scripts" / "progress.py"), "--proved"],
    capture_output=True, text=True, check=True).stdout.split())
decls = declarations()
studies = {}
for m in re.finditer(r"^\| S(\d+) \| ([^|]*)\|", log, re.M):
    studies[int(m.group(1))] = {"studies/" + p.split()[0].rstrip(",")
                                for p in re.findall(r"`([^`]+)`", m.group(2))}

errors = []
warnings = []
rows = {}
contained = []
for m in re.finditer(r"^\| (\d+) \| \w \| (.*) \| (\w+) \| (.*) \|$", text, re.M):
    n, claim, status, cell = int(m.group(1)), m.group(2), m.group(3), m.group(4)
    contained += [(n, int(k)) for k in re.findall(r"⊂ (\d+)", claim)]
    if claim.count("~~") % 2 or claim.count("~~") // 2 != claim.count("⊂"):
        errors.append(f"Finding {n}: each struck part needs one '⊂ n'")
    for name in re.findall(re.escape(FIND) + r"([^)]+)\)", claim):
        if name not in proved or name not in decls:
            errors.append(f"Finding {n}: {name} (in the claim) is not a proved declaration")
    if n in rows:
        errors.append(f"Finding {n}: two index rows")
    rows[n] = status
    lean = other = 0
    for label, url in re.findall(r"\[([^\]]+)\]\(([^)]+)\)", cell):
        if url.startswith(FIND):
            name = url[len(FIND):]
            lean += 1
            if name not in proved:
                errors.append(f"Finding {n}: {name} is not a proved declaration")
            elif name not in decls:
                errors.append(f"Finding {n}: no source line for {name}")
            continue
        other += 1
        if not (ROOT / url).is_file():
            errors.append(f"Finding {n}: {url} does not exist")
        if s := re.fullmatch(r"S(\d+)", label):
            if url not in studies.get(int(s.group(1)), ()):
                errors.append(f"Finding {n}: S{s.group(1)} is not run by {url} (studies/LOG.md)")
    if status == "partly" and lean and not other:
        warnings.append(n)
    need = {"proved": lean >= 1, "partly": lean >= 1,
            "numerical": other >= 1, "remark": lean + other >= 1}.get(status)
    if need is None:
        errors.append(f"Finding {n}: unknown status '{status}'")
    elif not need:
        errors.append(f"Finding {n} ({status}): evidence missing")

for n, k in contained:
    if k not in rows or k == n:
        errors.append(f"Finding {n}: contained in {k}, which has no row")
entries = {int(k) for k in re.findall(r"^(\d+)\. \*\*", text, re.M)}
for n in sorted(entries - rows.keys()):
    errors.append(f"Finding {n}: no index row")
for n in sorted(rows.keys() - entries):
    errors.append(f"Finding {n}: index row but no entry")

if warnings:
    print("partly, the non-Lean part argued in the entry only (no script or note): "
          + ", ".join(map(str, sorted(warnings))))
for e in errors:
    print(e)
print(f"findings: {len(rows)} rows, {len(errors)} problems")
sys.exit(1 if errors else 0)
