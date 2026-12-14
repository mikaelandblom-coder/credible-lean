# Posting the journal article on SSRN

**Decision (owner, 2026-12-14):** `paper/journal/article.tex` goes on SSRN first, as
"Working paper, comments welcome"; arXiv later, after the owner's hand check of statement
groups 5, 8, 10, 11, 12 (`paper/journal/PLAN.md` step 8, arXiv checklist `paper/ARXIV.md`).
Why SSRN first: `paper/ARXIV.md` §4, "SSRN instead of arXiv?".

**Sources (2026-12-14).** The live site cannot be fetched from sessions (Cloudflare bot
challenge, HTTP 403 even with SSRN on the allowlist). Read instead, from PDFs the owner
attached: SSRN's one-page flyer "Your paper's journey" (submission checklist, five steps)
and the AEA's "JEL Classification System Guide" (code names below). Not read: SSRN's
"Detailed Submission Instructions", FAQ and terms of use, nor the form itself. Items
marked *to check on ssrn.com* are not covered by the flyer and must be looked at in the form
before submitting. Items marked *(flyer)* or *(JEL guide)* were read in those documents.

## 1. What to upload

- **One PDF** *(flyer: the paper, if uploaded, must be in PDF format)* built from `article.tex`: the CI step "Build the journal article" builds it with
  pdfLaTeX (`/latest/?article`); build it from the stripped copy (§2) so the PDF carries the
  final version line. SSRN takes the PDF, not the source. *File size and format limits: to
  check on ssrn.com.*
- Nothing else: not `PLAN.md`, `statement-check.md`, `ARXIV.md` or this file (they name Findings
  and logs).

## 2. Strip list (from `paper/ARXIV.md` §2), applied to SSRN

Comments do not appear in a PDF, but the same `article.tex` goes to arXiv later and the PDF is
the posted record, so keep one clean source. Work on a copy, never in the repo file:
- The header comment at the top of the file (names `PLAN.md`, `ARXIV.md`, `SSRN.md`,
  `CHANGELOG.md`, `paper/paper.tex`).
- The comment above `\date` ("Fixed version line ... paper/journal/CHANGELOG.md").
- The comment above the AI statement (names `paper/paper.tex` and `paper/reviews/…`), and its
  "Update once the owner's statement check is done".
- Replace `COMMIT` in `\date` by the source commit if it is still the placeholder.
- The `% ===` and `% ---` rule lines carry no names and may stay.
Check: `grep -n 'paper/\|PLAN\|ARXIV\|SSRN\|Finding' article.tex` prints nothing on the copy
except the `\url`s to the repository.
(The old line numbers of `ARXIV.md` §2 are out of date: the file changed on 2026-12-14.)

## 3. Metadata for the form

Field names as SSRN's form is remembered; *each to check on ssrn.com*.
- **Title:** Optimal credibility blending under correlated cohort noise: factor, efficiency and balance
- **Author:** M. Andblom; the form wants name, affiliation and **email address** of every author
  *(flyer)*: use an address that stays valid. Affiliation "Independent researcher" (*whether SSRN
  accepts that, and whether it wants a full first name: to check*). No AI as author.
- **Needed, all in English** *(flyer)*: title, date the paper was written, abstract; plus
  "copyright holder's permission (if applicable)": the author holds the copyright, nothing to
  clear. A free SSRN account is required *(flyer)*.
- **Process** *(flyer)*: submit, then SSRN processors check completeness and relevance,
  subject experts classify the paper into topic areas, and when appropriate it is announced to
  subscribers. So expect a delay before it appears; the Network and subject choice at
  submission is only a start. (*Document type / series:*)
- **Document type / series:** working paper (*SSRN's wording and any subject-network
  ("eJournal") choice: to check*). Suitable networks to look for: insurance, actuarial science,
  risk management.
- **Abstract** (plain text, 1720 characters; *SSRN's limit: to check*):

> Credibility theory prices a cohort by blending its own experience with that of the whole portfolio. Bühlmann-Straub theory assumes independent cohorts, but a storm, a hard winter or a burst of claims inflation moves all cohorts in the same period, so their estimates are correlated through their noise. We study the blend under such correlation from first and second moments only, through the covariance matrix K of the cohort estimates, and make three contributions. (1) For every positive definite K we give the best credibility factor, with Bühlmann-Straub as the diagonal case. It can exceed one or be negative and is then still right: for two cohorts it exceeds one when sigma_1 < rho*sigma_2, below a singularity past which it is negative. The total weight of a cohort's own estimate in its blend stays within tau^2/lambda_min(K) of its portfolio weight, and is the number to report. (2) Against the best linear unbiased predictor the blend form loses exactly a quadratic form in K, zero if and only if the cohort has the same covariance with every other cohort (outside the singularity); in a three-cohort example the blend of the most precise cohort has a third more error. (3) A blend balances total claims for given volumes if and only if a simple proportionality holds; under correlation the best blend need not be balanced by any positive volume measure, and the common shift used for benchmarking loses at most the volume-weighted price of the blend form. We also bound the cost of ignoring the correlation and give unbiased estimators of K. Every theorem, proposition, lemma and corollary is proved in Lean 4 (Appendix A). Written with an AI assistant under the author's direction (statement at the end).

  (Derived from the article's abstract on 2026-12-14; regenerate it if the abstract changes. For
  a working paper, consider adding "Working paper, comments welcome; the statements are not yet
  checked by hand (see the statement on the use of AI)." as a last sentence, if the length allows.)
- **Keywords** (SSRN asks for a few, comma-separated; *the count limit: to check*):
  credibility theory; Bühlmann-Straub; correlated risks; best linear unbiased predictor;
  generalized least squares; insurance pricing; experience rating; Lean 4.
- **JEL codes** (*whether SSRN's form asks for them: to check; the flyer does not mention
  keywords or JEL*). Code names confirmed in the AEA guide *(JEL guide)*: **G22** Insurance;
  Insurance Companies (the main one); **C11** Bayesian Analysis: General (credibility is
  empirical Bayes); **C13** Estimation: General; optionally **C02** Mathematical Methods.
  (Corrected 2026-12-14: G22's name is not "Actuarial Studies".) Keep the codes in the abstract
  page's keywords or the PDF's first page only if the form has no JEL field.
- **Date written:** 14 December 2026 (version 1).
- **Note / comments field**, if there is one: "Working paper, comments welcome. Every theorem,
  proposition, lemma and corollary is proved in Lean 4; written with AI assistance, see the
  statement at the end."
- **Licence / copyright:** the owner's choice (CC BY 4.0 is the usual one for arXiv, see
  `paper/ARXIV.md` §3); SSRN's terms of use and what licence the upload grants: *to check on
  ssrn.com* (terms not read).

## 4. Revisions

SSRN replaces the PDF on the same abstract page and keeps the first posting date (stated in
`paper/ARXIV.md` §4; *to check*). For each revision: bump the version line in `article.tex`,
add an entry to `paper/journal/CHANGELOG.md`, rebuild, upload the new PDF. A summary of changes
field, if SSRN offers one, repeats the changelog line.

## 5. After posting

Put the SSRN abstract URL and the date in `paper/journal/CHANGELOG.md` and `CITATION.cff`/README
only once the owner has chosen to (nothing else cites the article yet). The arXiv step stays as
in `paper/ARXIV.md` §6.
