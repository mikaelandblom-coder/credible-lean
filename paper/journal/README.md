# The article series: structure

Plan and titles: `SERIES.md`. This file is how the folder works.

| What | Where |
|------|-------|
| Registry (number, title, status, posted versions with hash) | `series.json` |
| Article 1 (posted on SSRN, **frozen**) | `article.tex`, `concordance.md`, `CHANGELOG.md` (kept in place: the posted PDF links to `concordance.md` on `main`) |
| Article *n* ≥ 2 | `a<n>/article.tex`, `a<n>/CHANGELOG.md`, `a<n>/concordance.md` |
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
- Ideas for article 1 go to `SERIES.md` "Lessons" or to the article that needs them, not to `article.tex`.

## Starting an episode
1. `python3 scripts/journal_new.py <n> <slug> "<title after the colon>"` (title prefix is fixed:
   "Bühlmann–Straub credibility with correlated cohorts:").
2. Fill `a<n>/article.tex`; mind the lessons in `SERIES.md` (noise model, both sides of a comparison,
   every Finding in scope listed, printed numbers recomputed by a script in `studies/runs/`).
   Fragments already written wait in `next/` (e.g. `next/immature-years.tex` for article 3).
3. CI builds `a<n>/article.tex` alone, as arXiv would; draft PDF at `/latest/?article-<n>`.
4. Review, statement check, post (`SSRN.md` or `ALPHAXIV.md`), put the SSRN link in `series.json` (`"ssrn"`), set
   `"status": "posted"` via `--refreeze <n>`.

## Links
`/latest/` lists the series from `series.json` (posted: SSRN link and the build of the posted
version; draft: always the newest build; `"status": "retired"`: folded elsewhere, never posted, files and build kept). `/latest/?article-<n>` opens article *n*;
`/latest/?article` stays an alias of article 1.
