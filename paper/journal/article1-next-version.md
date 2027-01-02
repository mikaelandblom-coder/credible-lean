# Article 1: changes waiting for the next version

**Status 2026-12-27:** drafted in full in `v2/article.tex` (owner's go-ahead the same day: prepare it now, upload after version 1 is approved). `article.tex` is untouched. Ticked = done in the draft;
where the wording differs from the text proposed here, the draft counts. New numbers: `studies/runs/article1-v2.py` (S249). PDF: `/latest/?article-1-next`. New points go to section F.

Article 1 (`article.tex`) is posted and frozen (`README.md`, "Freeze rule"). Collect here everything a new version should change, and apply it all at once (owner, 2026-12-25), after SSRN has approved
version 1. Line numbers are those of version 1 (commit ff0f100). Proposed texts are drafts, not reviewed. Sources: the claims audit of 2026-12-25
(`notes/simulation-claims.md`, last section), `SERIES.md` ("Found while drafting article 3"), Findings 49, 92 and 93.

No theorem, proposition, lemma or corollary is affected; every point is in the prose around them.

**Reader pass** (owner, 2026-12-27: another look at articles 1 and 3, now that `WRITING.md` exists; later). When the new version is made, rewrite abstract and introduction after `WRITING.md`, as was done for article 2:
from the list of claims, every sentence checked against its theorem *and* the model section (say that only the noise is correlated, not the true levels), and a figure for the main result. Until then nothing changes in `article.tex`.

## A. Wrong as written (the reason for a version)

- [x] **l. 764–765, Remark 4.10.** "For two cohorts the fitted rule still costs at most 1/(1 − ρ²) times the best." The bound holds with `τ²` at the *expected value* of its estimate; the Lean theorem says that.
  The fitted rule can cost more: at `ρ = 0`, where the bound is 1, it costs 1.10 to 1.30 times the best in a balanced normal example; with correlated cohorts it can also cost less (Finding 49, both corrections).
  *Text:* "With the estimate of `τ²` at its expected value, two cohorts still cost at most 1/(1 − ρ²) times the best, and three or more can exceed the bound of part (a); the bound does not cover the random estimate, which can cost more or less."
  For three or more there is now a bound, `A/a` (Finding 194, average noise covariance `≥ 0`).
- [x] **l. 426–427, after Lemma 3.1.** The excess of the two-stage predictor "vanishes when the volume shares are constant over time or the cohorts uncorrelated". True under (M2). Under a common shock the *volumes* must be constant, not only the shares, and
  uncorrelated cohorts with a shock of their own lose too (Finding 92; article 3, Corollary 3.2).
  *Text:* add "under (M2)"; "under a common shock it vanishes when the volumes themselves are constant".
- [x] **l. 427–428.** The excess "is small for moderate drift in the shares". Not at strong correlation: with one cohort growing 20 % a year it is 0.2, 0.9 and 6.9 % at correlation 0.3, 0.6 and 0.9.
  *Text:* give these three numbers, or cite article 3.

## B. Rests on simulation alone (breaks the rule of 2026-12-25)

- [x] **l. 983–985, end of Section 5.** "Against a nearly singular estimated K, damping is the better tool; if a sign rule is required, clipping z is." Only S145 compares the errors.
  *Text:* "Damping (Section 8) makes the estimated K invertible, and clipping puts the factor in [0, 1]; the constraint b ≥ 0 guarantees neither. Which has the smaller error is not known in general."

## C. Says more than its support

- [x] **l. 257–260 and 1477–1479.** "On four public data sets the correlation matters more for the risk of a portfolio total than for each cohort's rate." Totals were measured on the corn data only, for clusters of neighbouring counties (S113).
  The second half (no gain for the rates shown) stands for all four. *Text:* name the corn data for totals.
- [x] **l. 765.** "Slightly": 1.635 against 1.5625 is the largest found, for equal correlations; no bound is known. Drop the word (done in the text under A).
- [x] **l. 1448–1449 and 1467.** The price of the blend form "is far larger", "large" with strong correlation and unequal covariances. In the article's own examples some cohorts pay 1 to 2 %. *Text:* "can be far larger", "can be large", as l. 170 says.
- [x] **l. 1475.** "With estimated parameters … the error is larger than these formulas state." True on average for the best rule, normal data and an unbiased fit (Finding 126), not for every rule. *Text:* add those conditions, or say "can be larger".
- [x] **l. 1388–1390.** Near a singular `K̂` "that calls for stronger damping". Proved only that damping bounds the weights. *Text:* add "to keep the weights bounded".
- [x] **Abstract, l. 56–65.** "For every positive definite K" does not carry the two statements after it: "never exceeds it by more than one" needs `K ≥ τ²I` (Theorem 5.5 says so), and "zero if and only if" leaves out the case `b = e_j` (l. 170 has it).

## D. Without a source

- [x] Practice claims: l. 85 "how most insurers use it", l. 103–104 "what a regulator expects, and what every pricing system implements", l. 160 "as is common practice". Cite or soften.
- [x] l. 1368–1369: the estimate of `τ²` is "often negative". Give the exact shares: balanced normal data, `J = 3`, `T = 5`: 57, 53, 38, 18 % at `z` = 0.1, 0.2, 0.5, 0.8 (recompute with a committed script first).

## E. Updates

- [x] l. 1480–1483: "Two companion articles are planned". Titles and links as they then are (article 3 is now "what the cohort mean costs, and immature years as pricing data").
- [x] Check that each "companion paper" pointer (l. 379, 427, 766, 1070, 1392, 1476) still finds its claim: the paper was cut under the same rule on 2026-12-25.
- [x] Reference list and novelty: `python3 scripts/novelty_check.py --strict paper/journal/article.tex`; drafts since published.
- [ ] (at upload) `concordance.md`: the correction note at Remark 4.10 becomes ordinary text; keep the record in `CHANGELOG.md`.
- [ ] Feedback from readers of version 1: none logged yet.

## F. Found after 2026-12-27
- [x] The `sceptic` agent's 14 points on the draft (2026-12-27), all applied; its counterexamples 1 and 3 recomputed.
- [x] Section 10, normal data: read Kackar and Harville (1984) and cite it if it has the statement (`studies/literature.md` has it from memory only).
  Tried 2026-12-27: no open copy, so not cited. Das, Jiang and Rao (2004, eq. (1.5), arXiv) credit the identity to Kackar and Harville (1981). Owner's choice the same day: cite that account (done in the draft).
  **Read in full 2026-12-28** (PDF from the owner): Section 2.1 has the statement, for any translation-invariant variance estimator. Now cited directly; Das, Jiang and Rao (2004) and Kackar and Harville (1981) are out of the reference list.
- [x] Benchmarking, novelty table (2026-12-28): Bell, Datta and Ghosh (2013, Theorem 2), read in full, have the shift from the BLUP as best for any covariance matrices; version 1 credits this only to papers with independent areas or a posterior mean. Added to the draft.
- [x] The factor and its range (2026-12-28, check of old claims, `studies/literature.md` §10ej): a short step from Boor (1992), *Credibility based on accuracy*. Version 1 presents them as its own (abstract, introduction, table of
  contributions). Draft: Boor cited in the abstract's sentence, the table, the remark after the factor theorem (`rem:zreg`), changes list and references.
- [x] When the price of the blend is zero (2026-12-28, `studies/literature.md` §10el): two lines from the BLUP, so a short step; version 1 presents it as its own. Draft: abstract sentence, related-work text, table and changes list.
- [x] Common shift against the blend's price, and the per-pair count (2026-12-29, second review, `studies/literature.md` §10fb): short steps from Bell, Datta and Ghosh (2013) and from Poon and Lu (2015); version 1 presents both as its own. Draft: abstract sentence, table (Cai and Zhang 2016 added), changes list, references.
- [x] The per-pair count is in print (2026-12-29, §10fb): Andronov (2022, eq. (10)), read in full after the item above. Draft: own table row, changes list, references.
- [x] Results that had no register row (2026-12-29, `studies/literature.md` §10fd): the own-data weight is known in meta-analysis for independent estimates (Röver and Friede 2021), its bound a short step (N91); the balancing volumes are two lines (N92);
  the best balanced correction was in credibility before small areas (Neuhaus 1995, 1996). Draft: abstract, introduction, table, Sections 5 and 7, changes list, references. The other results are not claimed as new.
- [x] **The literature for article 1 is done**, with one gap: Neuhaus (1995) is closed and not read; his 1996 paper, read in full, restates its result. It does not hold version 2 up. *Gap closed 2026-12-30:* read in full, `studies/literature.md` §10fi.
- [x] After this every contribution of article 1 that was checked is a short step from a named source, or in print. Its score of 21 (N 4) predates that. Scored again 2026-12-29: 18 with N 2 (`SERIES.md`), below the gate on N; version 2 is exempt (below).
- [x] As an introduction to the framework (owner's idea, 2026-12-29: "maybe it could serve as an intro article"): paragraph "What this article is for", one sentence in the abstract, and Table `tab:models` (five models as `K = L + N`, and what applies to each). No new result.
- [x] Version 2 need not pass the score gate (owner, 2026-12-29): it corrects a posted article that claims too much. The score is still taken and recorded.
- [x] One `sceptic` round on the text changed since 2026-12-27 (2026-12-29): no false theorem, no wrong number; 12 points on the text, all applied, its counterexamples recomputed. The main one: four corrected statements of version 1 were missing from the changes list
  (Remark 2.4 on unequal volumes; "settles for every K"; exposures for all independent cohorts; the shift "not under correlation"). The text it led to has not been through another round.
- [x] ChatGPT's review of the draft, sent by the owner (2027-01-02), applied: conclusion on a factor above one, Parodi and Bonche (2010) cited (read in full 2026-12-19, see §10cb), Theorem 5.5 names its factor, table placement. Not applied: its wording "under the assumptions of Theorem 4.2" for Theorem 5.5
  (those give `K ⪰ τ²I`, so the general bound would say nothing more than `+1`; the bound is algebra and holds for every `K ≻ 0`). Version date and commit: at upload, step 2 below.
- [x] Deep Review of the draft, sent by the owner (2027-01-02), applied: the `b ≥ 0` example (`K − τ²I` was indefinite), `b ≠ eⱼ` in the same paragraph, clipping an estimated factor, and a note after Theorem 6.2 on the loss against period data. Not applied: the date of version 1 (19 December 2026 is right);
  the draft line (goes at upload, step 2 below); advice on choosing `θ` (Section 8 already refers it to the companion paper, and we have no proved rule to give). The other example matrices were checked for `K − τ²I ⪰ 0` the same day: all pass.
- [x] One `sceptic` round on the text changed since 2026-12-29 (2027-01-02): no false theorem, no wrong number. **Model check of every example and remark:** `K − τ²I ⪰ 0` in all of them (smallest eigenvalue 0.019, the `b ≥ 0` example), recomputed twice;
  Remark 6.6 (smaller `ρ`), the "all −1" estimated table and the group row of Table 2 say themselves that they leave it. Ten points on the text, all applied, one of them only in part: Neuhaus (1995) has the mean *estimated*; the retired articles 2 and 3 are no longer announced;
  Deep Review read a draft too; "over the best correction that restores it" (abstract); Andronov's divisor is `D_ij` up to a known factor, not the count `n_ij`; `τ²` named as known beside `K`; the estimators need `σ²_jt = σ²_j/w_jt`; clipping an estimated factor is "not covered", not "fails";
  the note after Theorem 6.2 moved behind its proof; and a missing line in the changes list: version 1's Remark 2.4 said that under a shock hitting all alike a positive price needs volume profiles that differ. In part: the agent also had a factor above one there; a search of 60 000 random
  three-cohort worlds with volumes in fixed proportion (exploration) found none, so the line claims only the price. The text this round led to has not been through another round.
- [ ] The owner's read.
- [ ] (at upload) `concordance.md`: name version 2, and drop or mark the rows "equal covariances need nearly equal volumes" and "the plug-in BLUP can lose to the plug-in blend": version 2 no longer says either. Version line and header comments of the article.

## How (when SSRN has approved version 1)

SSRN does not take a revision while a submission is under review (`SSRN.md` §4). After approval, and the owner's read of the draft:
1. Section F and readers' feedback into `v2/article.tex`; novelty `--strict`; drafts since published.
2. Copy it over `article.tex`; take the working-copy lines out of its header; version line with number, date and commit.
3. `CHANGELOG.md`: "Version 2" gets its date. `concordance.md`: the correction note at Remark 4.10 becomes ordinary text, and its header names version 2.
4. In `series.json` remove `"next"`; delete `v2/`; `python3 scripts/journal_check.py --refreeze 1`.
5. Upload the PDF that CI builds, and paste the new abstract in the form (`SSRN.md` §§3-4).
6. Then cite it in the book (owner's question, 2027-01-02): DOI 10.2139/ssrn.7843078, version 2, in `book/chapters/sources.tex` and where chapter 3 credits a result that was first printed there. Not before: version 1 claims too much.
