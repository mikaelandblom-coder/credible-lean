# Posting the journal article on SSRN

**Posted (version 1, 2026-12-19); the file is frozen since 2026-12-20, see `README.md`.**

**Decision (owner, 2026-12-14):** `paper/journal/article.tex` goes on SSRN first, as
"Working paper, comments welcome"; arXiv later, after the owner's hand check of statement
groups 5, 8, 10, 11, 12 (`paper/journal/PLAN.md` step 8, arXiv checklist `paper/ARXIV.md`).
Why SSRN first: `paper/ARXIV.md` §4, "SSRN instead of arXiv?".

**Sources (2026-12-14).** The live site cannot be fetched from sessions (Cloudflare bot
challenge, HTTP 403 even with SSRN on the allowlist). Read instead, from files the owner
attached: SSRN Support Center, "What are SSRN's submission guidelines?" (last updated
12 Nov 2026; marked *(guidelines)* below), SSRN's one-page flyer "Your paper's journey" (submission checklist, five steps)
and the AEA's "JEL Classification System Guide" (code names below). Not read: SSRN's
terms of use, copyright policy page, the form itself. Items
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

## 2b. What SSRN requires and rejects *(guidelines)*

- **Eligible:** research with rigorous methodology and original findings; working papers and
  preprints. The article fits (theorems, proofs, references). Outside scope: frameworks, guides
  and how-tos, abstract-only, non-scholarly articles "with no references", published papers in
  some disciplines. Keep the abstract about theorems, not "a framework".
- **Full-text PDF** in English that **displays the title and all authors with their
  affiliations**: the title page does (M. Andblom, Independent researcher). "Independent
  researcher" as affiliation: the owner saw many SSRN authors use it (2026-12-14), so it is
  taken as fine; not confirmed by an SSRN rule.
- **Valid email address** of each author; an SSRN account with a **complete author profile**.
- **AI disclosure statement "if using AI", and it "must be included with the abstract and
  display on the PDF".** The PDF has the statement at the end and the abstract's last sentence
  names it; for the form, paste the statement's first paragraph (who did what, which checks) into
  the abstract field after the abstract, not only the one-sentence pointer. "Undisclosed
  substantial AI use ... may lead to rejections and account closure": do not shorten the
  statement.
- **Rejection is final, no reasons given, no appeals.** So submit once, polished: stripped copy,
  PDF checked, abstract and AI statement ready. Do not submit twice with different claims.
- Other fields it mentions: manuscript identification, working paper series (optional), citation
  if published (none).
- Revisions: SSRN has a "How do I revise a submission?" page (not read).

## 3. Metadata for the form

Field names as SSRN's form is remembered; *each to check on ssrn.com*.
- **Title:** Bühlmann–Straub credibility with correlated cohorts: factor, efficiency and balance (owner, 2026-12-15)
- **Author:** M. Andblom; the form wants name, affiliation and **email address** of every author
  *(flyer)*: use an address that stays valid. Affiliation "Independent researcher" (see §2b; *whether it wants a full first name: to check*). No AI as author.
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
- **Abstract** (plain text, 1828 characters; *SSRN's limit: to check*); the AI disclosure goes
  with it, see §2b:

> A storm, a hard winter or a burst of claims inflation hits every cohort of a portfolio in the same period, so the estimates of the cohorts' risk levels are correlated. The classical Bühlmann-Straub blend of a cohort's own experience with the portfolio's assumes independent cohorts, and is then no longer the best one. We study the blend from first and second moments only, through the covariance matrix K of the cohort estimates, and find three things. (1) For every positive definite K there is a best credibility factor, with Bühlmann-Straub as the case of independent cohorts. It can exceed one or be negative and is then still right: for two cohorts it exceeds one when the noise the two estimates share is larger than the first cohort's own noise, up to a singularity past which it is negative. Because the factor can jump, we propose to report the total weight of the cohort's own estimate in its rate: it never falls below the portfolio estimate's weight on that cohort and never exceeds it by more than one. (2) The best rate of the blend form can have markedly more mean squared error than the best linear unbiased predictor. We give the excess exactly; it is zero if and only if the cohort has the same covariance with every other cohort, and in a three-cohort example it is a third for the most precise cohort. (3) Under correlation the best blends need not reproduce the portfolio's total claims for any positive volume measure. Adding the same amount to every rate restores the total; its extra error over the best balancing correction is at most the volume-weighted excess error of the blend form. We also bound the cost of ignoring the correlation and give unbiased estimators of K. Every result is also machine-checked in Lean 4. Written with an AI assistant under the author's direction (statement at the end).

  (Derived from the article's abstract of version 1 on 2026-12-19 (plain text of `article.tex`'s abstract); regenerate it if the abstract changes. For
  a working paper, consider adding "Working paper, comments welcome; the statements are not yet
  checked by hand (see the statement on the use of AI)." as a last sentence, if the length allows.)
- **AI disclosure for the abstract field** (paste after the abstract; first paragraph of the article's statement, version 1):

> Statement on the use of AI. The author wrote the 2023 thesis this work starts from, and designed and directed what followed: which questions to ask, which results to aim for, and what to keep. The derivations, the Lean proofs and all of the text since the thesis were produced with an AI assistant (Claude, Anthropic) under the author's direction. The author takes full responsibility for the contents. The statement at the end of the paper lists the checks (Lean, simulation, AI review by ChatGPT, Gemini and Deep Review) and their limits; no human has checked by hand that the Lean statements say what the article claims.

- **Keywords** (SSRN asks for a few, comma-separated; *the count limit: to check*):
  credibility theory; Bühlmann-Straub; correlated risks; best linear unbiased predictor;
  generalized least squares; insurance pricing; experience rating.
- **JEL codes** (*whether SSRN's form asks for them: to check; the flyer does not mention
  keywords or JEL*). Code names confirmed in the AEA guide *(JEL guide)*: **G22** Insurance;
  Insurance Companies (the main one); **C11** Bayesian Analysis: General (credibility is
  empirical Bayes); **C13** Estimation: General; optionally **C02** Mathematical Methods.
  (Corrected 2026-12-14: G22's name is not "Actuarial Studies".) Keep the codes in the abstract
  page's keywords or the PDF's first page only if the form has no JEL field.
- **Date written:** 19 December 2026 (version 1, source commit ff0f100, release v4.0.0).
- **Note / comments field**, if there is one: "Working paper, comments welcome. Every theorem,
  proposition, lemma and corollary is proved in Lean 4; written with AI assistance, see the
  statement at the end."
- **Licence / copyright:** the owner's choice (CC BY 4.0 is the usual one for arXiv, see
  `paper/ARXIV.md` §3); SSRN's terms of use and what licence the upload grants: *to check on
  ssrn.com* (terms not read).

## 3b. How the article and the paper are cited, and the cadence (owner, 2026-12-15)

- The **article** is cited by its **SSRN DOI** (assigned when the abstract page goes live; put it
  in `CHANGELOG.md` and the README then, see §5). The **paper** (`paper/paper.tex`) is cited by
  its **Zenodo concept DOI** 10.5281/zenodo.24054631, as the article's reference list does.
- **No separate Zenodo record for the article**: one DOI per document, and the article's
  versions are replaced on SSRN (§4).
- **Cadence:** one article per one to two months (series plan: `paper/journal/SERIES.md`).
- The Lean concordance that used to be the article's Appendix A is `paper/journal/concordance.md`,
  linked from the article by its URL on `main`; it is not uploaded to SSRN.

## 3c. Submitted (owner, 2026-12-19)

Version 1 (source commit ff0f100, release v4.0.0) submitted on 19 December 2026; waiting for SSRN's
review email. Form answers, to reuse for later articles and arXiv:
- **Publication details / DOI:** left empty (not published elsewhere; SSRN assigns its own DOI; the
  Zenodo DOI belongs to the code and paper release, not the article).
- **Declaration of interest:** no competing interests; work done independently, outside any
  employment, not commissioned or reviewed by any organization; the AI assistant (Claude, Anthropic)
  used as a paid tool, no other relationship.
- **Funder:** none; carried out independently by the author.
- **Licence:** CC BY (matches the repository's Apache-2.0 for the source and `paper/ARXIV.md` §3;
  practitioners at commercial insurers may reuse it).

**Approved:** the owner reported it on 2027-01-02. DOI 10.2139/ssrn.7843078 (resolves, checked the same day). Abstract page: https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7843078. A revision can now be uploaded (§4).

## 4. Revisions

**SSRN's rules**, read 2026-12-27 ("How do I revise a submission?", SSRN Support Center, page dated 6 Nov 2026; two related help pages were gone, 404):
- A submission with status "Preliminary Upload" is under review and "not eligible for a revision during the review process". So version 2 waits for approval.
- The PDF is replaced from *My Papers*, "Revise": remove the old file, upload the new one. Title and abstract can be edited too (from a search summary of SSRN's help pages, not from the page itself).
- Not possible: changing the author list or the classifications; a licence can only become less restrictive. "Previous versions will not be saved": keep our own copy.
- **Not stated:** any limit on how much the content may change, whether a revision is reviewed again, and whether the abstract ID, DOI and posting date are kept.

SSRN replaces the PDF on the same abstract page and keeps the first posting date (stated in
`paper/ARXIV.md` §4; *to check*). For each revision: bump the version line in `article.tex`,
add an entry to `paper/journal/CHANGELOG.md`, rebuild, upload the new PDF. A summary of changes
field, if SSRN offers one, repeats the changelog line.

## 5. After posting

Put the SSRN abstract URL and the date in `paper/journal/CHANGELOG.md` and `CITATION.cff`/README
only once the owner has chosen to (nothing else cites the article yet). The arXiv step stays as
in `paper/ARXIV.md` §6.
