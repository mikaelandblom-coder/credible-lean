#!/usr/bin/env python3
"""Start the next article of the series: scripts/journal_new.py <n> <slug> "<title after the colon>"

Creates paper/journal/a<n>/ (article.tex from TEMPLATE.tex, CHANGELOG.md, concordance.md stubs)
and a "draft" entry in paper/journal/series.json. CI then builds it and /latest/ lists it
(/latest/?article-<n>). Nothing of article 1 is touched.
"""
import json, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
J = ROOT / "paper/journal"


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    n, slug, title = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    shown = title[:1].upper() + title[1:]  # registry/list title; the .tex keeps the lower case after the colon
    reg = json.loads((J / "series.json").read_text())
    if any(a["n"] == n for a in reg["articles"]):
        sys.exit(f"article {n} exists")
    d = J / f"a{n}"
    d.mkdir()
    (d / "article.tex").write_text((J / "TEMPLATE.tex").read_text().replace("@TITLE@", title))
    (d / "CHANGELOG.md").write_text(f"# Changelog of article {n}\n\nNewest first; one line per change a reader would notice. "
                                    "Each posted version has an entry (and a record in `paper/journal/series.json`).\n")
    (d / "concordance.md").write_text(f"# Article {n}: statement concordance\n\nEach numbered result of `article.tex` with its Lean declaration. "
                                      "Create it before posting: the PDF links to it on `main`, so it must never move.\n")
    reg["articles"].append({"n": n, "slug": slug, "title": shown, "tex": f"paper/journal/a{n}/article.tex",
                            "status": "draft", "ssrn": None, "versions": []})
    (J / "series.json").write_text(json.dumps(reg, indent=2, ensure_ascii=False) + "\n")
    print(f"created paper/journal/a{n}/; draft PDF at /latest/?article-{n} after the next CI run")


main()
