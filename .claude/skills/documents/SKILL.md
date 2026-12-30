---
name: documents
description: Load before editing or reviewing the book or an article in paper/journal, before applying a review, and before correcting an error in the paper, handbook, companion, blueprint text, thesis proposal or app (no longer maintained). Says what is maintained, which content belongs where, and how each document is built and checked.
---

# The documents

Moved from `CLAUDE.md` 2026-12-25, wording unchanged; `CLAUDE.md` still applies in full.

## Book only (owner, 2026-12-30)
`CLAUDE.md`, "Book only", says what is frozen, the one exception (article 1) and that wrong claims are still corrected.
- **The book** (`book/`, plan `notes/book-plan.md`, Lean map `notes/book-results.md`): `make -C book check` compares every
  printed number; CI builds the PDF, at `/latest/?book`.
- **Correcting a frozen document:** change what is wrong, in words ("Correct in the open"), and nothing around it. A correction in
  the paper also gets a line in `paper/CHANGELOG.md`; a posted article and the companion keep their own rules below.
- **What CI still asks of them,** which is upkeep of links and not of text: a renamed or moved declaration is followed in the
  `\lean{}` links, the app's comments and the other checked links; every new theorem gets a blueprint entry (short statement,
  `\lean{}`, `\leanok`, `\uses{}`), with no prose around it.

## Five documents, one home per kind of content (owner, 2026-11-16; companion added 2026-12-19)
Since 2026-12-30 the paper, handbook, app, blueprint text and proposal below are frozen: the descriptions serve corrections.
Words (owner, 2026-11-27): **thesis** means only the original 2023 thesis
(`thesis/original/`); **thesis proposal** is the draft for upcoming thesis work
(`studies/thesis-topics/proposal.tex`); **paper** was the main repo document until the book (2026-12-30)
below. The paper grew out of the thesis but is not "the thesis", and the
proposal is not "the thesis" either; **companion** is "The 2023 thesis, formalized"
(`thesis/formalized/`), the frozen record of what the formalization changed in it.
A formula lives in the handbook, an explanation in the paper, a proof in Lean
and the blueprint; the others point to it. Don't restate across them.
- **No claim on simulation alone** (owner, 2026-12-25): No claim in the book, the paper or an article rests on simulation alone.
  Each needs a proof, an exact calculation, a published source, or real data (then worded for those portfolios only).
  Simulation has three uses there: an example of a claim that is supported that way, labelled as an example; a
  counterexample to "always", claiming no more than that it can happen; and a hypothesis for future work, worded as an
  open question, with the worlds it was seen in and what would settle it, and never used as advice or as a step in an
  argument. Other rankings and sizes seen only in simulated worlds stay in `studies/LOG.md` and `studies/ENGINE.md`.
- **An article is reproducible without the repo** (owner, 2026-12-27): an outside reader must be able to check or recompute everything an
  article says from the article itself, the public sources it cites (with where to get the data) and general knowledge. So the text or an
  appendix gives: every proof that a claim rests on; for each number from data, the source file, filter, estimators, model, fitted values and scoring;
  for each simulation, the full design. A script, note, study number or Lean file in the repo may be named as an extra, never as the only place where
  something needed stands. What takes too much room to specify is shortened or left out. Check it before an article is called ready:
  for each number and each "proved", ask what a reader without the repo would need.
- **Simulation package before app** (owner, 2026-12-23; for the time being): theory is implemented first in the
  simulation package (the fits in `app/engine.js`, the study library `studies/runs/lib.js`) and documented in its guide
  `studies/ENGINE.md`. The package stays in use for studies; the app page is frozen (2026-12-30).
- **App** (`app/`, plan in `studies/PLAN.md`): an interactive app for
  practitioners showing the ideas at work, world model against fitted model
  (the fit never sees the true parameters). `engine.js`, Node tests
  `*.test.js` (one file per topic, run in parallel; shared helpers in
  `test-util.js`), page `index.html`, published at `/app/`.
- **Handbook** (`handbook/handbook.tex`, outline `handbook/outline.md`): every
  formula useful for credibility, own numbering, at most two lines of "use it" /
  "watch out" (some "why"), no proofs, each linked with `\lean{}`, each section
  citing the paper for context. `scripts/handbook_check.py` (CI) fails if a link
  is not a proved declaration: renaming or moving a linked theorem means
  updating the link. Built to `handbook.pdf`.
- **Paper** (`paper/paper.tex`, outline `paper/outline.md`): the main
  document before the book: concepts and key formulas, from the 2023 thesis
  on, and the first complete source for a reader. Explains concepts,
  organized for lookup; shows the ~10 formulas that carry the story and cites
  handbook numbers for the rest; no proofs and no Lean names (the handbook
  links them; the thesis equations' Lean names are in the companion below).
  `scripts/paper_check.py` (CI) checks citations; run
  it with `--fix` after renumbering the handbook. Study figures (pgfplots) live in
  `paper/figures/`, written by `scripts/paper_figures.py` from the `.out.txt`
  files; CI fails if they drift (`--check`). Study results are cited as
  `\study{n}`; `scripts/paper_studies.py` writes the ledger of Appendix C
  (`paper/studies.tex`) from `studies/LOG.md` (CI: `--check`). Built to `/paper/`.
- **Companion: "The 2023 thesis, formalized"** (`thesis/formalized/formalized.tex`,
  owner, 2026-12-19): what the thesis claims, the corrections and sharpenings
  the formalization made (each with its Finding number and the paper section that
  explains it) and the concordance thesis equation → handbook result → Lean
  declaration. Frozen: it records what the formalization did to the 2023 thesis and
  is not extended with new results (those go to the handbook, paper and
  blueprint). Edit it only when a correction turns out wrong: add a dated addendum
  below the list, keep the original entry, and log the error as a Finding.
  Renamed or moved Lean declarations and renumbered handbook results are followed
  as in the paper. `scripts/formalized_check.py` (CI; `--fix` rewrites stale
  handbook numbers) fails if a Lean name is not a proved declaration, a handbook
  or paper label is gone, or a correction lacks a Finding or paper section.
  Built after the handbook and the paper (their `.aux` files give the numbers) to
  `formalized.pdf`, with a version line; `/latest/?formalized`.
- PDF links (README, app, between documents) go through `/latest/?<name>`
  (`blueprint/latest/index.html`), which adds the deployed commit to the URL so
  no cache serves an old copy; handbook, paper, companion and proposal carry a version line.
- **Article series** (`paper/journal/`, registry `series.json`, how-to `README.md`, plan
  `SERIES.md`; owner, 2026-12-20): short self-contained articles, each posted on SSRN if the owner has read it
  properly, otherwise on alphaXiv's AI Track (owner, 2026-12-23; `ALPHAXIV.md`). A
  **posted article is frozen**: don't edit `article.tex` (article 1) or any later posted
  one; `scripts/journal_check.py` (CI) fails on a changed hash. A new version is deliberate
  (`--refreeze`). The posted PDFs link to `concordance.md` on `main`: never move it. A new
  episode: `scripts/journal_new.py`. Draft PDFs at `/latest/?article-<n>`.
  Before drafting or rewriting an article, read `paper/journal/WRITING.md`: how we write for the reader (one point, named conditions,
  abstract of 200 to 250 words, example first, a figure for the main result, rewrite instead of patching). `SERIES.md` holds what goes in and the lessons on correctness.
- **Blueprint** (`leanblueprint`): the proof ledger (statements, proofs,
  dependency graph, findings as remarks), a condensed §2 of the thesis. One
  file per chapter in `blueprint/src/chapters/` (`NN-topic.tex`, in reading
  order), listed in `content.tex`; a new chapter is a new file plus its
  `\input` line. Reached by link, not read front to back. `\lean{}` links go to
  the source line via `find/` (no doc-gen4). Deployed to GitHub Pages from
  `main`.

## Keeping the documents current
- Before every push that touches a document (owner, 2026-12-30): `python3 scripts/prepush_check.py` (CI's checks that need
  neither Lean nor TeX). After the push, look at the CI run's result before calling the work done.
- Install TeX and build locally only for figures, new macros, larger tables or build settings; CI compiles the rest.
- The "Pending" lists of the frozen documents hold errors only (`- [ ] **Error:** …`, with the date). The SessionStart hook
  runs `scripts/pending_status.py`, which counts them. Older items stay as record; there are no catch-up chats for these
  documents (owner, 2026-12-30).
- Feedback (owner, 2026-12-19): a review of a document (AI or human) is applied
  to the document directly, with no triage file. What it teaches beyond that
  document goes to a lessons list (articles: "Lessons from feedback" in
  `paper/journal/SERIES.md`). Say which points were not applied, and why.
