# Articles from the paper: draft series plan

Draft of 2026-12-14 (Default chat, for the owner to approve or reshape). Goal (owner): make the
theory accessible to others, and keep credit. The paper (`paper/paper.tex`, Zenodo concept DOI
10.5281/zenodo.24054631) is the complete, dated record; each article is a short, self-contained
entry point to one claim, on arXiv, citing the paper for the rest. Cadence: one article per one to two months; each is cited by its SSRN DOI, the paper by its Zenodo DOI (`paper/journal/SSRN.md` §3b). Titles share the prefix "Bühlmann–Straub credibility with correlated cohorts:" (owner, 2026-12-15). Rules for every article: those
of `paper/journal/PLAN.md` ("What the article is"): self-contained, journal voice, the paper's
notation, hand proofs plus a Lean concordance, builds alone.

A deeper pass (each article's claim checked against the literature, Lean coverage per result)
is still to be done; the lines below are from the paper's section list and the existing drafts.

| # | Working title | One-sentence claim | Paper source | Status |
|---|---------------|--------------------|--------------|--------|
| 1 | Bühlmann–Straub credibility with correlated cohorts: factor, efficiency and balance | The best factor, its range, the price of the blend form and balance, for any positive definite `K` | §§2–4, §6 (estimation, one page) | `article.tex`, two external reviews applied; owner's hand check, then arXiv |
| 2 | Bühlmann–Straub credibility with correlated cohorts: unbiased estimators, repair and the price of fitting | Unbiased estimators for unequal histories, a repaired plug-in, a fit with no hand-set constant, and the exact excess error of fitting | §5 "Estimating the parameters" (all paragraphs), §6 moments | Not started. Needs: what the article must prove anew vs cite; Lean coverage of "the error of a fitted model" |
| 3 | Bühlmann–Straub credibility with correlated cohorts: what aggregation costs, and immature years as pricing data | The predictor from all period data; the exact quadratic price of aggregating to cohort means (zero for stable shares or uncorrelated cohorts, Finding 92); immature years, chain ladder and Bornhuetter–Ferguson ultimates as data | §3 "Beyond the blend", "Restricted rules have an exact price"; `next/immature-years.tex`; §8 "Reserving" | Section drafted (`next/immature-years.tex`); answers review 2's scope point on article 1 |
| 4 | One covariance matrix for credibility extensions | Shared group levels, crossed levels, a common monthly factor, several quantities per cohort, totals, the Kalman form, multiplicative tariffs: each is a `K`, and article 1 applies | §8 "Extensions" (nine subsections) | Not started; likely too broad for one article: split by practitioner question (groups and tariffs; monthly factor and Kalman; several quantities) |
| 5 | Correlated credibility on four public data sets | What correlation changes on Hachemeister, workers' compensation, Wisconsin, US crop: portfolio-total risk more than individual rates | §9 "Four public data sets" | Not started; the honest negative result (paper §9) is the message |
| 6 | (optional) A formalized credibility theory in Lean 4 | How the theory was formalized, what Lean caught (thesis gaps, Findings) | Blueprint, `FINDINGS.md`, paper §1.1 | Optional; venue would be a formalization or CS audience |

## Suggested order

1 now. Then 3 (it closes the most visible scope gap of 1, and half of it exists). Then 2 (the
practitioner can't use 1 or 3 without fitting). 5 and 4 after; 6 only if the owner wants it.

## A book?

Not now. Credit is already timestamped by the Zenodo DOI; arXiv articles are what readers search
and cite. The paper is already book-length and organized for lookup; if a publisher (e.g. a
monograph series in actuarial science) asks later, the paper plus the published articles are the
manuscript. Revisit after articles 1–3.

## Open questions for the owner

- Is article 4 one article or two or three?
- Should article 2 and 3 go to a journal (ASTIN Bulletin, IME, Scand. Actuar. J.) or arXiv only, like 1?
- Article 6: wanted at all?
