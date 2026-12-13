# Putting the paper on arXiv

Checklist for the first submission of `paper/paper.tex` (owner's order, 2026-12-13: arXiv
first, as the paper is plus the author statement; the journal article and the owner's hand
check of the statements come later, `paper/reviews/2026-12-13-chatgpt-review.md` C).
Written in a Default chat; TeX is not installed there, so nothing below was compiled
locally (see "Build check").

## 1. What changed in `paper.tex` for arXiv (2026-12-13)

- **Author statement on AI use**, in Section 1.1, paragraph "Who did what, and what was
  checked by hand", right after "What machine-checked means". Adapted from the triage
  (D): the owner wrote the 2023 thesis and directed the rest; derivations, Lean proofs,
  simulations and text since were produced with an AI assistant (Claude, Anthropic); what
  Lean, simulation and AI review each cover; the statements and proofs are **not yet
  checked by hand**. Edit that paragraph when the owner's statement check is done (the
  triage, C, proposes it before a journal submission).
- **"See" lines removed** (24 of them, one per topic) and the macros `\see`, `\notyet`
  deleted. The paragraph that announced them is gone; "Companion material" now names the
  handbook, blueprint and app once, with plain URLs, and says the paper can be read
  without them.
- **Repo navigation in the prose trimmed:** app step names (`\app{...}`), `PLAN.md`,
  `FINDINGS.md`, `CHANGELOG.md` and the handbook's Appendix A are now plain sentences or
  plain URLs. Kept on purpose: `\hb`, `\lean`, `\finding`, `\study` (about 900 short
  citations such as "Handbook (5)", "Finding 9", "S12"). They are citations to companion
  documents, defined once in Section 1.1, and the paper's results do not depend on
  following them. A few `\file{studies/...}` pointers stay in Related work and Appendix D
  for reproducibility.
- `paper/studies.tex` regenerated: the ledger now lists the 105 studies the text cites (126
  before; 21 were cited only in the removed "See" lines).

## 2. The arXiv source package

Upload these files, keeping the folder `figures/` (a flat `.tar.gz` or `.zip`; arXiv
compiles `paper.tex` at the top level):

| File | Role |
|---|---|
| `paper.tex` | main file |
| `references.tex` | the reference list, typed by hand (`\input`, no BibTeX, so no `.bbl` is needed) |
| `studies.tex` | Appendix D, the ledger of cited studies (`\input`) |
| `version.tex` | the version line on the title page (`\input`) |
| `figures/fig-blup.tex`, `figures/fig-balance.tex`, `figures/fig-crossed.tex` | pgfplots figures drawn in the document: no image files |

Not needed (leave out): `plastex.cfg`, `search.js` (web build), `outline.md`,
`CHANGELOG.md`, `reviews/`, `review-2026-12-07.md`, and all of `scripts/`.

Macros: all are defined in the preamble of `paper.tex` (`\hb`, `\lean`, `\finding`,
`\study`, `\file`, `\app`, `\site`, `\repo`, `\Var`, `\cov`, `\hmu`); there is no `.sty`
or `.cls`. Packages (`amsmath`, `amssymb`, `geometry`, `booktabs`, `xcolor`, `pgfplots` with
`groupplots`, `hyperref`) are all in arXiv's TeX Live. Unicode in the sources is only
`ü ä § ·`.

Links: every link is an absolute `https://` URL (`\site` = the GitHub Pages site, `\repo` =
the repository on GitHub); none is relative. The handbook, blueprint and app are also
written out as plain URLs in Section 1.1.

**Nothing depends on the repo's build scripts at compile time:**

- `version.tex` in the repo is a placeholder (`local build, \today`); CI overwrites it
  (`.github/workflows/blueprint.yml`, "Build paper"). For arXiv write it by hand:
  `\newcommand{\paperversion}{13 December 2026, commit abc1234}` (date and the commit
  that is uploaded).
- `figures/*.tex` and `studies.tex` are *written* by `scripts/paper_figures.py` and
  `scripts/paper_studies.py` but are committed, so compiling needs only the files.
- `scripts/paper_check.py`, `paper_figures.py --check`, `paper_studies.py --check` only
  check; plasTeX (`plastex.cfg`) builds the web page only.

**Engine.** CI builds with `xelatex`. arXiv builds with pdfLaTeX unless told otherwise. The
sources use nothing that needs XeTeX (no `fontspec`, only Latin-1 characters), so pdfLaTeX
should work, but this was not tested. The Blueprint workflow has a non-blocking step "arXiv
package check" that copies exactly the files above into an empty folder and builds them
with `latexmk -pdf`; if it is green on `main`, the package compiles with pdfLaTeX. Before
uploading, also use arXiv's own "Preview" of the submission and read the log.

## 3. Metadata for the form

- **Title:** Credibility for correlated data: one covariance matrix from pricing to
  reserving, checked in Lean
- **Authors:** M. Andblom (no affiliation: "Independent researcher"). No AI as author
  (arXiv policy, below).
- **Primary category:** `q-fin.RM` (Risk Management), which is where actuarial pricing and
  reserving work usually goes (owner's lean). The paper's statistics could also justify
  `math.ST` (an alias of `stat.TH`) as primary, since the core is a statement about
  best linear predictors from second moments; the moderators move a paper if they
  disagree. Recommendation: `q-fin.RM`, because the readers who want it (actuaries, risk
  people) follow that list and the data sets are insurance data.
- **Cross-lists:** `math.ST` or `stat.AP` (pick one or two; `stat.ME` fits the estimation
  sections), and optionally `cs.LO` for the Lean formalization (only a cross-list; as a
  primary it would be judged as logic). Two or three at most.
- **MSC class:** 62P05 (applications of statistics to actuarial science and financial
  mathematics); 91G05 optional. **ACM class:** optional, F.4.1 (mechanical theorem proving).
- **Comments (about 100 characters):** "About 90 pages, 3 figures. Every result called
  proved is machine-checked in Lean 4. Written with AI assistance: see Section 1.1."
- **License:** CC BY 4.0 is the usual choice (the repository's `LICENSE` is Apache 2.0, which is for the code; the
  paper's licence is a separate choice, the owner's). The arXiv non-exclusive licence is the
  alternative. A later journal accepts either.
- **Abstract** (plain text, TeX accents allowed, 1901 of 1920 characters; it is the
  paper's abstract shortened, with the AI sentence added):

```
Credibility blends a cohort's own experience with the portfolio's. Classical B\"uhlmann-Straub credibility assumes that cohorts' errors are independent, yet a storm, an inflation shock or a surge in demand moves every cohort in the same period. This paper develops credibility for correlated cohorts from first and second moments only. The model and its best linear predictor are Poon and Lu's (2015); the new part is the blend of a cohort's own estimate with the portfolio's: its credibility factor for any covariance, the exact price of the blend form against the best predictor, and which volumes balance it. Everything is read off one matrix, the covariance K of the cohort estimates, and B\"uhlmann-Straub is the case of zero correlation. With correlation the best credibility factor can exceed one or turn negative without anything having gone wrong, ignoring the correlation costs at most a factor known from the correlation table, and the best blend need not be balanceable by any positive volumes. The paper shows how to fit the model without hand-set parameters and what fitting from the same data costs, exactly and to first order, also for skewed and heavy-tailed claims. On four public data sets the correlation matters more for the risk of a total than for each cohort's rate. Unequal histories, group and crossed levels, monthly data with a persistent factor, several quantities per cohort, and claims reserving (chain ladder, Bornhuetter-Ferguson) are new covariance matrices for the same machinery. Every result called proved is machine-checked in the proof assistant Lean 4 with Mathlib; simulation and data results are reported as such. The work starts from the author's 2023 master thesis; the derivations, proofs, simulations and text since were produced with an AI assistant under the author's direction, and the formal statements have not yet been checked by hand (Section 1.1).
```

## 4. The endorsement step

First-time submitters to a category normally need an **endorsement** for it. Steps:

1. Create an arXiv account (use an address that stays valid, since arXiv writes to it).
2. Start a new submission and choose the primary category. If the account is not yet
   endorsed for it, arXiv says so and shows an *endorsement link and code*; nothing else
   is needed from the owner until someone endorses.
3. Send that link to an endorser: someone who has recently submitted to that category (or an
   archive area such as q-fin, math or stat). An endorsement says "this belongs in this
   category", not "this is correct", and the endorser does not review it. A good
   candidate is the thesis supervisor **Filip Lindskog** (Stockholm University; named in
   `thesis/original/main.tex`), who works close to `q-fin.RM` and `math.ST`; the paper is
   a continuation of the thesis he supervised. Send him the PDF and the short note below.
4. An institutional email speeds endorsement up; an independent researcher has none, so
   expect the personal route. If the endorser is slow, a second category (for example
   `stat.AP` as primary) can have a different endorser pool.
5. Then submit; moderation follows (below). Do not post the same text to other servers
   with different claims.

Note for the endorser (short): "The paper continues my 2023 master thesis. It develops
credibility theory for correlated cohorts and checks every result called proved in Lean.
It was written with AI assistance under my direction (statement in Section 1.1); I take full
responsibility for it. Could you endorse me for q-fin.RM?"

## 5. arXiv's policy on AI-generated content

**Source and date.** Summarised in `paper/reviews/2026-12-13-chatgpt-review.md` section E,
from arXiv's own documentation repository (`arXiv/arxiv-docs`, commit of 2026-12-04:
`source/help/moderation/index.md`, "Policy for authors' use of generative AI language
tools"; `source/help/endorsement.md`). `info.arxiv.org` is not on this environment's
network allowlist, so the live pages were **not re-read** for this file: read
<https://info.arxiv.org/help/moderation/index.html> and
<https://info.arxiv.org/help/endorsement.html> once before submitting, since arXiv changes
these rules.

**What it says:**

1. Significant use of text-to-text generative AI must be reported, as with other tools
   (in the methods or an equivalent place). The author statement in Section 1.1 is that
   report; the "Comments" field repeats it in one line.
2. Every author takes full responsibility for all the contents, "irrespective of how the
   contents were generated", including errors and wrong references.
3. An AI cannot be an author. The paper lists only the human author.
4. There is no ban on AI-written work and no requirement of a hand check.

**Moderation in general** (same page): arXiv is not peer review. Moderators may decline work
that lacks originality or significance, does not meet scholarly standards of form, or is "in
need of significant review and revision"; "general scrupulousness and care of
preparation are required"; extraneous personal statements are discouraged; a paper should
be self-contained. That last point is why the repo navigation was trimmed (section 1
above).

**Risks to weigh** (not policy, but what a moderator could notice):

- A claim of "every result machine-checked" next to "not checked by hand" is honest but
  invites a question. The wording in Section 1.1 says what Lean does and does not cover; do
  not shorten it.
- The paper is long (about 90 pages) and dense with citations to its own companion log
  (findings, studies). A moderator who finds it unreadable can ask for revision; the
  journal-article plan (triage B and C) is the remedy, not something to fix before
  posting.
- Wrong references are the author's responsibility under point 2. The references were
  checked against OpenAlex or an open copy on 2026-12-08 (`studies/literature.md` §10bi).

## 6. Order of work

1. Read the live arXiv policy pages (section 5) and re-check this file.
2. Check the Blueprint run on `main` for this commit (jobs `docs`; the step "arXiv package
   check" shows the pdfLaTeX build).
3. Write `version.tex`, build the package folder as in section 2, upload, and use
   "Preview".
4. Account, endorsement (section 4), submission, then a release tag so the Zenodo
   record matches the posted version (`CITATION.cff` cites the paper first).
5. After it is announced: put the arXiv identifier in `CITATION.cff`, the README and the
   paper's title page ("Latest version" line).
