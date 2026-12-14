# Putting the journal article on arXiv

**Decision (owner, 2026-12-14): SSRN first, arXiv later.** The article is posted on SSRN as
"Working paper, comments welcome" (checklist: `paper/journal/SSRN.md`); arXiv follows after
the owner's hand check of statement groups 5, 8, 10, 11, 12 (`paper/journal/PLAN.md` step 8).
The article is therefore **versioned**, not frozen (§1); the rest of this file is the arXiv
step, kept for later.

**Decision (owner, 2026-12-13):** arXiv gets the **journal article**, not `paper/paper.tex`.
The paper is a living document: it keeps its repo navigation ("See" lines, links into
handbook, blueprint and app), gets new versions, and is cited through its Zenodo DOI
(concept DOI 10.5281/zenodo.24054631). A journal article never changes once published, so
it is its own versioned, self-contained file (triage B and C in
`paper/reviews/2026-12-13-chatgpt-review.md`), and that file is what goes to arXiv. The
article is in progress: `paper/journal/article.tex`, plan in `paper/journal/PLAN.md` (CI builds it
alone with pdfLaTeX, draft PDF at `/latest/?article`). An earlier version of this
file, the same day, targeted `paper.tex` (commit 82e4ab9); that plan is superseded.

## 1. What the article needs to be arXiv-ready

- **Self-contained.** arXiv's moderation asks for it (section 5). So the article cites no
  repo logs: no "Finding n", "S12" or "Handbook (n)" as citations a reader must follow; it
  states what it uses, and cites the paper (by its Zenodo DOI and version) as the full
  account, the way any article cites a longer report.
- **Author statement on AI use.** Take the paragraph "Who did what, and what was checked by
  hand" from the paper's Section 1.1 (it is there too, since 2026-12-13), and update it once
  the owner's statement check is done (triage C).
- **Versioned** (owner, 2026-12-14; was "frozen"). The article's version line is fixed text
  (version number, date and commit), not written by CI. Each revision gets a new version
  line and an entry in `paper/journal/CHANGELOG.md` (newest first). A correction after posting
  is a new version (SSRN: a replaced PDF; arXiv: v2, v3, ...), never a silent edit.
- **Links** are plain absolute `https://` URLs (repository, the paper, the Lean release);
  no relative links and no macros that point into the repo's moving files.
- **Builds alone.** All macros in its own preamble (no `.sty` shared with the paper), no
  `\input` of files written by the repo's scripts unless they are committed with it,
  figures as committed `.tex` (pgfplots) or PDF files. arXiv compiles with pdfLaTeX by
  default, while CI builds the paper with xelatex: when the article exists, add a CI step
  that copies only its source files into an empty folder and builds them with
  `latexmk -pdf` (as tried for the paper in commit 82e4ab9, green in 5 seconds).

## 2. The arXiv source package

The article's folder (e.g. `paper/journal/`), uploaded as one `.tar.gz` or `.zip` with the
main `.tex` at the top level, plus its figures and any `\input` files. With references typed
by hand (as `paper/references.tex` is) no `.bbl` is needed; with BibTeX, include the `.bbl`.
Leave out anything only the repo's build uses (plasTeX config, check scripts).

**Strip before the upload** (`paper/journal/article.tex`, found 2026-12-14; arXiv keeps comments
in the source, so none may name repo files or planning). Upload `article.tex` alone, not the
folder: `PLAN.md`, `statement-check.md` and `CHANGELOG.md` name Findings and logs. By text,
since line numbers move (SSRN takes a PDF; the same list is in `paper/journal/SSRN.md` §2):
- The header comment at the top (names `PLAN.md`, `ARXIV.md`, `SSRN.md`, `paper/paper.tex`).
- The comment above `\date{…}` ("Fixed version line …"); and replace `COMMIT` in `\date{…}`
  by the source commit if still the placeholder. (The `% Title: owner to choose` comment was
  deleted 2026-12-14, the title being chosen.)
- The comment above the AI statement (names `paper/paper.tex` and `paper/reviews/…`); also
  drop "Update once the owner's statement check is done".
- The `% ===` and `% ---` rule lines carry no names and may stay.
`grep -n 'paper/\|PLAN\|ARXIV\|Finding' article.tex` must then print nothing.

## 3. Metadata for the form

- **Title:** the article's own (not the paper's; independent titles, no "Part I", triage F).
- **Authors:** M. Andblom (no affiliation: "Independent researcher"). No AI as author
  (arXiv policy, below).
- **Primary category (decided, owner, 2026-12-13): `q-fin.RM` primary, `math.ST` as cross-list.** `q-fin.RM` (Risk Management) is where actuarial pricing and
  reserving work usually goes (owner's lean). The paper's statistics could also justify
  `math.ST` (an alias of `stat.TH`) as primary, since the core is a statement about
  best linear predictors from second moments; the moderators move a paper if they
  disagree. Recommendation: `q-fin.RM`, because the readers who want it (actuaries, risk
  people) follow that list and the data sets are insurance data.
- **Cross-lists:** `math.ST` (decided); optionally also `stat.AP` (pick one or two in all; `stat.ME` fits the estimation
  sections), and optionally `cs.LO` for the Lean formalization (only a cross-list; as a
  primary it would be judged as logic). Two or three at most.
- **MSC class:** 62P05 (applications of statistics to actuarial science and financial
  mathematics); 91G05 optional. **ACM class:** optional, F.4.1 (mechanical theorem proving).
- **Comments (about 100 characters):** "N pages. Every result called proved is
  machine-checked in Lean 4. Written with AI assistance: see the author statement."
- **License:** CC BY 4.0 is the usual choice (the repository's `LICENSE` is Apache 2.0, which is for the code; the
  paper's licence is a separate choice, the owner's). The arXiv non-exclusive licence is the
  alternative. A later journal accepts either.
- **Abstract** (plain text, TeX accents allowed, at most 1920 characters): the article's
  own, written with it. It should end with one sentence on AI use, as in the paper's §1.1.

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
   `thesis/original/main.tex`), who works close to `q-fin.RM` and `math.ST`; the article is
   a continuation of the thesis he supervised. Send him the PDF and the short note below.
4. An institutional email speeds endorsement up; an independent researcher has none, so
   expect the personal route. If the endorser is slow, a second category (for example
   `stat.AP` as primary) can have a different endorser pool.
5. Then submit; moderation follows (below). Do not post the same text to other servers
   with different claims.

**If no endorser is found** (options listed 2026-12-14, Default chat; arXiv's live rules not
re-read, see §5):
- *Other endorsers.* Anyone who has posted recently in the archive can endorse: other
  actuarial or statistics staff at Stockholm University, or an author the article cites who
  posts on arXiv (credibility, reserving, small-area estimation; `studies/literature.md`).
  A short email with the PDF and the note below is normal practice.
- *Another primary category* (`stat.ME` or `stat.AP`): a different pool of endorsers;
  moderators can reclassify.
- *Elsewhere first, no endorsement needed:* SSRN (read in insurance and risk); CAS E-Forum
  (actuarial, not peer-reviewed); OSF Preprints or Research Square; the article as its own
  Zenodo record (dates it at once, beside the paper's DOI).
- *Journal first* (ASTIN Bulletin, Scand. Actuar. J.): an accepted paper makes the
  endorsement easy; against the 2026-12-13 decision "no journal for now".

**SSRN instead of arXiv? (decided, owner, 2026-12-14: SSRN first, arXiv later; checklist `paper/journal/SSRN.md`).** Motive: the
owner cannot hand-check every result before posting, and SSRN reads as a working-paper
server, so feedback can be folded into revisions. Facts to weigh:
- Both servers allow revisions. arXiv keeps every version public (v1, v2, ...) with its
  date; SSRN replaces the PDF on the same abstract page, which keeps the first posting date.
  So "frozen" in §1 is this repo's choice, not arXiv's rule; on either server an error
  can be corrected, but on arXiv the earlier version stays readable.
- SSRN: no endorsement, a light screening, readership in finance, insurance and
  economics; less read by statisticians and mathematicians. Indexed by Google Scholar, as
  arXiv is.
- The two do not exclude each other: SSRN (or Zenodo) now as a working paper, labelled as
  such ("working paper, comments welcome"; the AI statement says what was checked), and
  arXiv later, once the hand check of statement groups 5, 8, 10, 11, 12
  (`paper/journal/PLAN.md` step 8) is done and feedback is in.
Chosen: §1's "Frozen" became "versioned" (each revision gets a version line and a line in
`paper/journal/CHANGELOG.md`), and §6's order changed accordingly.

Note for the endorser (short): "The paper continues my 2023 master thesis. It develops
credibility theory for correlated cohorts and checks every result called proved in Lean.
It was written with AI assistance under my direction (statement in the article); I take full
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
   (in the methods or an equivalent place). The author statement in the article is that
   report; the "Comments" field repeats it in one line.
2. Every author takes full responsibility for all the contents, "irrespective of how the
   contents were generated", including errors and wrong references.
3. An AI cannot be an author. The paper lists only the human author.
4. There is no ban on AI-written work and no requirement of a hand check.

**Moderation in general** (same page): arXiv is not peer review. Moderators may decline work
that lacks originality or significance, does not meet scholarly standards of form, or is "in
need of significant review and revision"; "general scrupulousness and care of
preparation are required"; extraneous personal statements are discouraged; a paper should
be self-contained (section 1).

**Risks to weigh** (not policy, but what a moderator could notice):

- A claim of "every result machine-checked" next to "not checked by hand" is honest but
  invites a question. The paper's §1.1 wording says what Lean does and does not cover; do
  not shorten it.
- Length and self-citation: the paper (about 90 pages, about 900 citations into its own
  log) would risk "not self-contained"; that is one reason arXiv gets the article.
- Wrong references are the author's responsibility under point 2. The references were
  checked against OpenAlex or an open copy on 2026-12-08 (`studies/literature.md` §10bi).

## 6. Order of work

SSRN first, arXiv later (owner, 2026-12-14).

1. Write the article (triage B: one focused theory article, its own file, hand-written
   proofs from the blueprint's informal proofs). **Done**; it is versioned (§1).
2. **SSRN, working paper** (`paper/journal/SSRN.md`): working-paper label, version line and
   invitation to comment on the title page (done 2026-12-14); strip a copy, build the PDF,
   upload with the metadata of that file; then collect comments (issue tracker), fold them into
   new versions with a `paper/journal/CHANGELOG.md` line each.
3. Owner's hand check of statement groups 5, 8, 10, 11, 12 (`paper/journal/PLAN.md` step 8;
   triage C); update the AI statement and version line.
4. *The arXiv step, later:* read the live arXiv policy pages (section 5) and re-check this file.
5. The pdfLaTeX package check for the article's folder is in CI (step "Build the journal
   article"); check it on `main`.
6. Account, endorsement (section 4), submission with arXiv's "Preview", then a release tag
   so the Zenodo record matches the posted version.
7. After it is announced: put the arXiv identifier in `CITATION.cff`, the README and the
   paper's references; say in the arXiv comments field that an earlier version is on SSRN
   (no different claims on the two servers).
