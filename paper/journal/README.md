# The article series: structure

Plan and titles: `SERIES.md`. This file is how the folder works.

| What | Where |
|------|-------|
| Registry (number, title, status, posted versions with hash) | `series.json` |
| Article 1 (posted on SSRN, **frozen**) | `article.tex`, `concordance.md`, `CHANGELOG.md` (kept in place: the posted PDF links to `concordance.md` on `main`) |
| Article 1, version 2 (**working copy**, not posted; `"next"` in the registry, PDF `/latest/?article-1-next`) | `v2/article.tex`; what changed and how to post it: `article1-next-version.md` |
| Article *n* ≥ 2 | `a<n>/article.tex`, `a<n>/CHANGELOG.md`, `a<n>/concordance.md` |
| How we write for the reader (draft, owner to decide) | `WRITING.md` |
| Template for a new one | `TEMPLATE.tex` (same preamble and macros, AI statement, reference style) |
| Posting checklists | `SSRN.md`, `ALPHAXIV.md` (which article goes where: its §1), `../ARXIV.md` |
| Review files | `../reviews/` (one per review, applied to the article directly) |

## Freeze rule (owner, 2026-12-20)
An article that is posted is not edited. `scripts/journal_check.py` (CI) stores the SHA-256 of
each posted version in `series.json` and fails if the file differs. It also fails if a path the
PDF links to on `main` (e.g. `concordance.md`) disappears. Do not move or rename those files.
- **A new version** (a correction the reader should see): write the CHANGELOG entry and the version
  line in the `.tex`, then `python3 scripts/journal_check.py --refreeze <n>` and fix the commit in
  the version line. The old version stays on SSRN under its own number.
- **Everything else** (typos, wording): wait until there is a reason for a version.
- Changes for article 1's next version go into its working copy `v2/article.tex` and are listed in `article1-next-version.md`; lessons go to `SERIES.md`. Nothing goes into `article.tex` before version 2 is posted.

## Starting an episode
1. `python3 scripts/journal_new.py <n> <slug> "<title after the colon>"` (title prefix is fixed:
   "Bühlmann–Straub credibility with correlated cohorts:").
2. Fill `a<n>/article.tex`; mind the lessons in `SERIES.md` (noise model, both sides of a comparison,
   every Finding in scope listed, printed numbers recomputed by a script in `studies/runs/`).
   Fragments already written wait in `next/` (e.g. `next/immature-years.tex` for article 3).
3. CI builds `a<n>/article.tex` alone, as arXiv would; draft PDF at `/latest/?article-<n>`.
4. Review, statement check, a look at every page of the built PDF, the reference list against the sources that the thesis and the Findings used build on; post (`SSRN.md` or `ALPHAXIV.md`), put the SSRN link in `series.json` (`"ssrn"`), set
   `"status": "posted"` via `--refreeze <n>`.

## Links
`/latest/` lists the series from `series.json` (posted: SSRN link and the build of the posted
version; draft: always the newest build; `"status": "retired"`: folded elsewhere, never posted, files and build kept). `/latest/?article-<n>` opens article *n*;
`/latest/?article` stays an alias of article 1.
