#!/usr/bin/env python3
"""Fail if a file outside Credibility/Distribution/ imports Credibility.Distribution.*.

The distribution layer (files assuming a noise family or law) is optional: nothing in
the core, models, moments, fitting, price or selection may depend on it. Credibility.lean
(the umbrella file) is the only exception. Run from the repo root.
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent
pat = re.compile(r"^import\s+Credibility\.Distribution\b", re.M)
bad = []
for p in sorted(list((root / "Credibility").rglob("*.lean")) + list((root / "scripts").glob("*.lean"))):
    rel = p.relative_to(root)
    if rel.parts[:2] == ("Credibility", "Distribution"):
        continue
    if pat.search(p.read_text()):
        bad.append(str(rel))
if bad:
    print("Files outside Credibility/Distribution/ import the distribution layer:")
    for b in bad:
        print("  ", b)
    sys.exit(1)
print("distribution layer: no outside imports")
