# Articles from the paper: draft series plan

**Closed 2027-01-02 (owner): only article 1 goes on** (version 2). Articles 2 and 3 are retired like 8 and 10; no other article is open.
If writing the book turns up something new, whether to write an article is asked again then. The plan and order below are the record.

Draft of 2026-12-14 (Default chat, for the owner to approve or reshape). Goal (owner): make the
theory accessible to others, and keep credit. The paper (`paper/paper.tex`, Zenodo concept DOI
10.5281/zenodo.24054631) is the complete, dated record; each article is a short, self-contained
entry point to one claim, on arXiv, citing the paper for the rest. Cadence: about one month between SSRN postings (owner, 2026-12-20); drafting is not paced by it: the whole series may be drafted in the repo ahead of time and polished (statement check, reviews, feedback lessons) until its posting date; each is cited by its SSRN DOI, the paper by its Zenodo DOI (`paper/journal/SSRN.md` §3b). Titles share the prefix "Bühlmann–Straub credibility with correlated cohorts:" (owner, 2026-12-15). Rules for every article: those
of `paper/journal/PLAN.md` ("What the article is"): self-contained, journal voice, the paper's
notation, hand proofs plus a Lean concordance, builds alone.

**Where each is posted (owner, 2026-12-23; replaces "SSRN for all"):** an article the owner has read properly goes to SSRN, the others to
alphaXiv's AI Track, one home and one DOI each. Article 3 is the trial. Rules and checklist: `ALPHAXIV.md`.

Structure (2026-12-20): the registry is `series.json`, how to add an episode and the freeze rule are in
`README.md`; a new episode starts with `scripts/journal_new.py`.

A deeper pass (each article's claim checked against the literature, Lean coverage per result)
is still to be done; the lines below are from the paper's section list and the existing drafts.

| # | Working title | One-sentence claim | Paper source | Status |
|---|---------------|--------------------|--------------|--------|
| 1 | Bühlmann–Straub credibility with correlated cohorts: factor, efficiency and balance | The best factor, its range, the price of the blend form and balance, for any positive definite `K` | §§2–4, §6 (estimation, one page) | `article.tex`; **posted on SSRN, version 1 (2026-12-19), frozen** (`README.md`); arXiv later after the owner's hand check |
| 2 | Bühlmann–Straub credibility with correlated cohorts: what fitting costs, and why not to test first | For normal data and many cohorts one number, `τ²` in standard errors of its estimate, decides for every cohort, volume and correlation whether the fitted rate beats the average (above 0.84); testing for it first is no better than always fitting, and a strict test is worse | `notes/worth-any-k.md`, §7 "Beyond second moments" | **Retired 2027-01-02 (owner), not to be posted:** material for the book, chapters 12 and 13. Before that: draft with new lead 2026-12-22 (`a2/article.tex`); external review next; Theorem 6.3 (any volumes, known noise pattern) added 2026-12-23 from article 10. The estimators and the repair wait in `next/estimators-and-repair.tex` for article 9 |
| 3 | Bühlmann–Straub credibility with correlated cohorts: what the cohort mean costs, and immature years as pricing data | The predictor from all period data; the exact quadratic price of aggregating to cohort means (zero for stable shares or uncorrelated cohorts, Finding 92); immature years, chain ladder and Bornhuetter–Ferguson ultimates as data | §3 "Beyond the blend", "Restricted rules have an exact price"; `next/immature-years.tex`; §8 "Reserving" | **Retired 2027-01-02 (owner), not to be posted:** material for the book, chapters 4 and 9. Before that: **Proof pass done 2026-12-20** (`a3/article.tex`; every hand proof checked and rewritten in steps, two claims corrected, see `a3/CHANGELOG.md`; statement check by AI in `a3/concordance.md`); external review: Gemini 2026-12-20, applied (`paper/reviews/2026-12-20-gemini-article3-review.md`; §5.5 bridged); ChatGPT 2026-12-20, applied (`paper/reviews/2026-12-20-chatgpt-article3-review.md`; Neuhaus 2026 read and cited); Google Deep Review 2026-12-20, applied (`paper/reviews/2026-12-20-deepreview-article3-review.md`); second Deep Review 2026-12-21, applied (`paper/reviews/2026-12-21-deepreview2-article3-review.md`; open: (S) on Hachemeister, year-effect specification, pattern estimation); **restructured 2026-12-20 after the three reviews' length points** (owner): the company-size material (Proposition 5.5, CAS size evidence) is article 8; Proposition 5.4 is a remark; Section 3's "Why cohort means can lose" merged into Remark 3.3; Section 4 cut (`a3/CHANGELOG.md`); **not frozen (owner, 2026-12-27)**, editing pass done 2026-12-22; only posting details left, posting around 2027-01-19 (below the score table); **2026-12-27:** border for `w` against `w·p` added (Proposition 5.5, Finding 201), triangle figures recomputed from the text and the public file (S251), `sceptic` run and applied (`a3/CHANGELOG.md`); goes to SSRN after the owner has read it, if SSRN approves article 1; answers review 2's scope point on article 1 |
| 4 | One covariance matrix for credibility extensions | Shared group levels, crossed levels, a common monthly factor, several quantities per cohort, totals, the Kalman form, multiplicative tariffs: each is a `K`, and article 1 applies | §8 "Extensions" (nine subsections) | **Closed 2026-12-28 (owner): into the paper, §8.** Last lead, not scored: "leave a shared term out, estimate it freely, or give it credibility?" (`next/article4-claims.md`): holds, but mostly our Findings 124, 134 and 146, so a synthesis at best. Before that: not started; likely too broad for one article: split by practitioner question (groups and tariffs; monthly factor and Kalman; several quantities) |
| 5 | Correlated credibility on four public data sets | What correlation changes on Hachemeister, workers' compensation, Wisconsin, US crop: portfolio-total risk more than individual rates | §9 "Four public data sets" | Not started; the honest negative result (paper §9) is the message |
| 6 | (optional) A formalized credibility theory in Lean 4 | How the theory was formalized, what Lean caught (thesis gaps, Findings) | Blueprint, `FINDINGS.md`, paper §1.1 | Optional; venue would be a formalization or CS audience |
| 8 | Bühlmann–Straub credibility with correlated cohorts: company size belongs in the factor, not in the year weights | For uncorrelated companies and a known mean, the error of a rule with year weights `v` and factor `z` is the best error plus a factor price and a year-weight price (exact, any law with these moments), so size goes in `z` and the year weights stay proportional to volume; on CAS Schedule P one exponent on the premium wins for small and loses for large companies, and a drifting level moves the best factor to `ρz*` | Split out of article 3 (2026-12-20): its former Proposition 5.5 and CAS size paragraph; Finding 121, 122, S183–S190, `notes/size-exponent.md` | **Retired 2026-12-23** (15 and 16, below the gate): folded into article 10, Section 6, itself retired; now in the paper, §8. `a8/` stays where it is, article 3 cites it. Not carried over: the price of wrong year weights, the lag-1 noise (both in the companion paper and in `a8/`) |
| 9 (planned, owner 2026-12-22; title open) | Bühlmann–Straub credibility with correlated cohorts: estimating the covariance table, and how much to damp it | Unbiased estimators of the noise table under both noise models, the repair of an indefinite one, and a guarantee for the *rate*, not only the table: the fit is no worse than the average if no difference between cohorts has more than twice the variance the table gives it, so with known `τ²` and noise variances `θ ≤ 1/2` never loses for independent cohorts | `next/estimators-and-repair.tex` (cut from article 2; its "How much to damp" optimizes the table, not the rate); Findings 131, 132, `notes/worth-estimated-table.md`, `notes/worth-damped-table.md` | Not started. In Lean: Finding 132 (a), (b) (`Credibility/Price/DampedTable.lean`). Needed first, or the guarantee misses typical data: (i) noise variances and `τ²` estimated (Finding 132 (c): with few periods the guarantee fails); (ii) the blend with one `z` per cohort. Then: the leave-one-period-out choice of `θ` (Finding 132 (e)), skewed claims, volume-weighted error. Not scored |
| 10 | Bühlmann–Straub credibility with correlated cohorts: how precisely must `k` be known? | The share of the gain that a wrong `k` costs is the squared relative error of a weight, `(1 − ẑ/z)²` against the average and the same with `1 − z` against own experience, as a mean over single cohorts, for every portfolio, target and known pattern; for a `k` fitted on the same normal data it is an exact mean of the same squares; on seven public portfolios `k` is often not known to a factor two; by the formula that costs little in four of them | Findings 141, 142 (133, 134, 121, 122); S218, S220–S224 | **Retired 2026-12-23** (17, below the gate after the prior art was read): folded into article 2 (Theorem 6.3), the paper (§§5, 8, 9) and the handbook; item by item in `a10/inventory.md`. The files stay, with the proofs of Findings 141 and 142 |
| 7 (candidate, owner to decide) | Bühlmann–Straub credibility with correlated cohorts: choosing the cohorts | Equal credibility is not grouping; merging two cohorts pays only when the true gap is small against the noise in the observed gap and the spread of levels (correlation makes merging harder); the best cohorts cut from many small units are intervals of the sorted levels for pooling and the blend with common noise, but not in general | §8.3 "Choosing the cohorts" (`sec:cohorts`; handbook `res:merge`, Finding 6) | Proposal only; answers a practitioner question (how to cut rating classes) and is nearly independent of 2–3. Needs: blueprint chapter 08-merging and 21-selection checked for Lean coverage of the interval result; whether it is one article or a section of article 4 |

## Common structure (owner, 2026-12-20)

Every article follows the frame of article 1, so the series reads as one framework: abstract with numbered
claims; introduction with *An example* (a concrete portfolio case first, article 1's travel cards where it
fits), the questions and the words error/cost/price, *Contributions*, *Related work* (a "Work / What it has /
What is added here" table), *Formalization* (link to the article's concordance), *Outline*; numbered results
with hand proofs; a *Conclusion* of numbered practical points plus *What is not settled*; the AI statement
with three bullets (Lean, computation or simulation, AI review: who reviewed, what kind of error they found,
their limits; no dated diary of reviews, the CHANGELOG keeps that). `TEMPLATE.tex` carries the skeleton.
Articles 3 and 8 aligned (2026-12-20, 2026-12-21).

## Contribution score (owner asked, 2026-12-21)

A gate on the claim, not the prose: scored once when the row's claim is written (before drafting) and again before
posting, against the external reviews' novelty verdicts. **Scored by Opus only** (owner, 2026-12-21): it is judgement, and one
model keeps the scale consistent; a Sonnet chat leaves the score to an Opus chat. Five criteria, 1–5 each:

- **N Novelty.** What a referee from the nearest field (credibility, reserving, linear models) would not find in print.
  Score per result; a correlated extension of a known one-row result is a 3.
- **P Practice.** Answers a question a pricing actuary asks, on typical data (unequal volumes, short histories).
- **G Generality.** A statement for every positive definite `K` (5) down to a ranking in a study's worlds (1).
- **S Change.** Does it change what a practitioner does, or overturn a habit? "The usual shortcut is fine" is worth less
  than "the usual factor is wrong", unless the data say the shortcut is often not fine.
- **F Focus.** One question, length matched to the new content.

**Our own articles count as prior art (owner, 2026-12-22).** Each result is credited in one article of the series only, the one posted
first (for drafts: the one due first in "Suggested order"); elsewhere it is a cited reference like any other. This includes indirect overlap: a special
case, or the same argument with new names, earns only what it adds. N, P, G and S are scored on what is left, and restating costs F. The
2023 thesis counts as prior art; the living paper (Zenodo) does not, since it is the full record that the articles are drawn from.

**Gate:** total ≥ 18 and N ≥ 3 to post. Below that, sharpen the claim or merge the article into a neighbour.

| Article | N | P | G | S | F | Total | Note |
|---|---|---|---|---|---|---|---|
| 1, version 2 (draft, 2026-12-29) | 2 | 4 | 5 | 4 | 3 | **18** | **Below the gate on N; exempt** (owner, 2026-12-29: it corrects a posted article). N 2: every main result is known or a few lines from a named source (N1, N3, N5, N6, N91, N92); what is left is one notation, the sizes in examples and the bounds under correlation. S 4, not 5: four public data sets show no gain for the rates. Scored by the chat that edited the draft and had seen the old score, not by a fresh scorer |
| 1 | 4 | 4 | 5 | 5 | 3 | **21** | reviews: no error in a numbered result; "promising" **Out of date since 2026-12-28/29:** N 4 counted the factor, the price of the blend, the shift and the per-pair count as not in print; three are now short steps and the count is in print (§10fb). Version 2 is scored in the row above |
| 2, after the second novelty review (2026-12-29) | 3 | 4 | 4 | 3 | 3 | **17** | **Below the gate.** Fresh scorer (Opus) that saw no earlier score; range 12 to 21. N 3 rests on the uniform error bound of Theorem 4.1 (N86) and Theorem 5.2 on skewed claims (N84), both weakly searched; the border for all cohorts and the cut-off result are now short steps (N24 fell). N did not move, so the fall from 20 is G, S and F, judged by another reader: normal data and known noise patterns (G 4); fitting with truncation is already usual, the 20 % test is nearly harmless and has the smaller largest regret in the limit (0.46 against 0.50) (S 3); many side topics (F 3). Text to correct: list under "Second novelty review" |
| 3, Piepho et al. (2012) read in full (2026-12-29) | 2 | 4 | 4 | 3 | 2 | **15** | **Below the gate on both counts (total, and N ≥ 3).** N 3→2 by the condition the fresh scorer set in the row below: the mathematics of Proposition 5.1 is in print (N71 known). The other scores are carried over. Not a new scoring |
| 3, after the second novelty review (2026-12-29) | 3 | 4 | 4 | 3 | 2 | **16** | **Below the gate.** Fresh scorer (Opus) that saw no earlier score; range 11 to 20. N 3 rests on Proposition 5.1 alone, itself a short step scored 3 by the rule for correlated extensions, and could be 2 once Piepho et al. (2012) is read. N74 does not lift it: the article shows only examples of it. S 3: Korn already advises it, and on later years `w p` did not win. F 2: two questions (cohort means; young years) and side topics, long for what is new. G 4: known pattern, proportional cell noise, no calendar effect. Text to correct: list under "Second novelty review" |
| 2, with Theorem 6.3 from article 10 (2026-12-23) | 3 | 4 | 5 | 4 | 4 | **20** | Unchanged. N stays 3: the balanced case is Peixoto and Harville (1986), the coordinates Reich and Hodges (2008), and "not found" for unequal volumes rests on part reading (Efron and Morris 1973 unread; N23). P stays 4: the condition is now exact for unequal volumes, but for normal data and a known noise pattern. F 4 at risk: 6 % more source words (13,785 to 14,654 by `wc`, a count other than the 10,900 below), for the same question; a stricter reader says 3, total 19, still over the gate. **Scored by the Opus session that made the change, not by a fresh scorer** |
| 2, N looked at again after Efron and Morris (1973) (2026-12-28) | 3 | 4 | 5 | 4 | 3 | **19** | **N stays 3, on a narrower base.** Theorem 6.3 no longer counts (a short step from their Lemma 2), nor do 0.84 (Hjort 1994), the balanced prices (Kackar and Harville 1984, Peixoto and Harville 1986) or the advice (Molina, Rao and Datta 2015). What carries it: the border is the same for every cohort, volume and noise correlation (Theorem 4.1), and no cut-off beats always fitting everywhere (Theorem 5.1(c)); N24, not found, part reading. That is the scale's "correlated extension of a known one-row result". N 2, so below the gate, if a referee calls Theorem 4.1 Hjort's limit put into a known split (the two pre-test papers named here as a risk, Han 1978 and Yancey, Judge and Bohrer 1989, were read the same day: neither has 5.1(c)). F 4→3: 17,827 words by `wc`, 22 % more than at the last score, for the same question. P, G, S carried over, not rescored. Not a fresh scorer |
| 2, with Theorem 5.2 on skewed claims (2026-12-28) | 3 | 4 | 5 | 4 | 3 | **19** | **Unchanged.** The advice now covers skewed claims, the first objection a pricing actuary would make, but only for the portfolio's total, independent cohorts, known noise variances and a slow limit, so P stays 4. N stays 3: a third result not found in print, by standard tools. F 3 at risk: 6.5 % more source words (17,924 to 19,095). Moving Section 7 to the paper could give F 4 (total 20). By the author of the theorem, not a fresh scorer |
| 2, Section 7 moved to the main paper (2026-12-28) | 3 | 4 | 5 | 4 | 4 | **20** | F 3→4: one question from start to end; 15,961 source words (from 19,095). G stays 5 on Theorem 4.1. N stays 3: the cross term did not carry it. By the chat that made the cut, not a fresh scorer |
| Tariff article, lead A (2026-12-28; nothing written) | 3 | 3 | 4 | 3 | 3 | **16** | Below the gate; `next/tariff-claims.md` has leads B (16) and C (15). The class gap needs `p > 1`, a clear `τ²` and classes with different credibility; the bus data do not show it. Not a fresh scorer |
| 3, before 2026-12-21 | 3 | 4 | 4 | 3 | 3 | **17** | reviews: "strong on practice, light on mathematical depth"; "methods paper, not a new theory"; "modest as theory for its length" |
| 3, young years lead (e0b5626) | 3 | 4 | 4 | 4 | 3 | **18** | S 3→4: headline is "do not drop the young years" (CAS, S181, S192) instead of 0.1 % prices. Opus check 2026-12-21: agrees; no margin, and the abstract grew, so F is at risk |
| 3, one compression criterion (2026-12-21) | 3 | 4 | 5 | 4 | 4 | **20** | G 4→5: Theorem 3.1(iv) holds for every `K̄ ≻ 0`, every compression and every target subspace `V ∋ 1`, and Corollary 3.2 and Proposition 5.1 are its instances (Lean `Core.blup_eq_mulVec_blup_aggregate_forall_iff`). F 3→4: the two halves now share one criterion and the article is slightly shorter. N stays 3: the family form is a short step from Isotalo and Puntanen (2006), and the article says so. Opus, before external re-review |
| 3, after the second Deep Review and the pooled-pattern price (2026-12-22) | 3 | 4 | 5 | 4 | 3 | **19** | F 4→3: the source grew from 10 386 to 11 368 words, much of it in the paragraph after Remark 5.4. Passes the gate; N is the ceiling and polishing does not move it. Opus, full read |
| 2, first full draft (2026-12-22, 029d36b) | 3 | 4 | 4 | 3 | 2 | **16** | Below the gate. N: the split, the first-order term and very likely the exact balanced price have precedents; Theorem 6.2(c), the fit-dependent cross term and the estimators for unequal histories under both noise models carry the 3. S: the headline is a list, the one habit-changing result (the fitted rate can lose to the portfolio average) comes last. F: 14 194 source words (article 3: 11 071), three topics, a dozen side results. Opus, full read; no external review yet |
| 2, "when is the fitted rate worth it?" leads (2026-12-22) | 3 | 4 | 4 | 4 | 3 | **18** | At the gate, no margin. S 3→4: the lead is a condition for *not* quoting the fitted rate, in closed form (Theorem 7.2). G stays 4 only because the comparison itself is exact for every `K` and every invariant fit (Proposition 7.1); the closed form is balanced and normal, unequal volumes by simulation. F 2→3: one question, 11,730 source words (from 14 194; target 11 000 not reached), a dozen side results cut. N stays 3 and is at risk: exact errors in the balanced independent case are in print (Peixoto 1988, abstract); if Peixoto and Harville (1986) also compare with the overall mean, Theorem 7.2 is new only for correlated cohorts. Scored by the session that made the changes |
| 2, net of article 1 (2026-12-22) | 3 | 4 | 4 | 4 | 3 | **18** | First score under the prior-art rule. Not credited: fixed-correlation estimators, the simple repair, the downward bias of the classical `τ̂²` (all article 1). N 3 rests on the fitted-against-average condition under correlation, the common-shock estimators, Theorem 6.2(c) and the fit-dependent cross term; a 2 if Peixoto and Harville (1986) have the condition for independent cohorts *and* a referee finds the step to equal correlation immediate, which would put the total at 17. F 3: 11,776 source words, over the 11 000 target. Scored by the session that made the changes |
| 2, Peixoto papers read (2026-12-22) | 3 | 4 | 4 | 4 | 3 | **18** | Unchanged, no margin, and the lead no longer carries N: the exact price is in print for independent cohorts *and* for a common shock, and the condition against the average, though not stated there, is one subtraction away. N 3 now rests on the common-shock estimators, Theorem 6.2(c) (when a rule on means keeps a zero cross term) and the fit-dependent cross term; a referee who judges by the lead would say 2 (total 17). P and S keep their score: the question and the answer are new to pricing. Same scorer as the row above; the external review decides N |
| 2, *if* Finding 129 leads (2026-12-22; projected, nothing written) | 3 | 4 | 5 | 4 | 3 | **19** | G 4→5: one statement for every noise covariance, volume and cohort under one checkable condition, with the balanced theorem as the exact example. N stays 3 until Datta, Hall and Mandal (2011) is read: the local regime (Stern and Welsh 2000) and the limit problem (a non-negative normal mean) are known, the reduction to it, the condition and the constant were not found; 4 (total 20) if that paper has none of them. S 4: "do not test for heterogeneity first" replaces a habit, but the advice is to do the usual fit. P 4, not 5: the limit is slow at the `J` of real portfolios, and skewed claims need a standard error we do not have. Below the earlier guess of 20 |
| 2, *if* Finding 129 leads, Datta, Hall and Mandal read (2026-12-22; projected, nothing written) | 4 | 4 | 5 | 4 | 3 | **20** | N 3→4 by the condition set in the row above: that paper has no threshold, limit or comparison of rules, and its advice is the one the article answers. At risk: Molina, Rao and Datta (2015) unread in full. S stays 4, not higher: against a mild 20 % test always fitting is only a near tie. The hand proofs have had no independent check. Rescore when written |
| 2, "why not to test first" leads, as written (2026-12-22) | 3 | 4 | 5 | 4 | 4 | **20** | G 4→5: Theorem 4.1 holds for every noise covariance, volume and cohort. F 3→4: one question; estimators and repair moved out; 10,900 source words (from 11,954). N stays 3, below the projected 4: Molina, Rao and Datta (2015) reach the *advice* by simulation, and the limit problem and the regime are classical; the threshold, its uniformity and Theorem 5.1 were not found in print, so a referee may say 4. P 4: exact numbers for six to thirty cohorts, but normal data and, for few cohorts, equal volumes. S 4: replaces "test for heterogeneity first"; a mild test is a near tie. Scored by the session that wrote it; no external review yet |
| 8, draft as it stands (2026-12-23) | 2 | 4 | 2 | 3 | 4 | **15** | Below the gate. The split is article 1's two lemmas for one company; Meyers (1985) and Gillam (1992) already let size enter `k`; new is only the exponent within against between companies, on one triangle. Fresh Opus scorer that read the claim sheet, not the author |
| 8, *if* the border and the safe size range are added (2026-12-23; projected, nothing written) | 2 | 4 | 4 | 3 | 3 | **16** | Below the gate. G 2→4: any reference, volume and year variances. N stays 2: the reference side is Meyers' `Z > 2Z_m` rewritten, the own-experience side is classical, the worst cases and the size range are short algebra; a referee may say 3, total 17, still below. S 3: no company loses to the collective mean, and 38 of 83 against the own mean has interval 0 to 71. The author's own guess before reading Meyers was 19. Same scorer |
| 10, after Farebrother, and Reich and Hodges, were read (2026-12-23) | 2 | 4 | 5 | 3 | 3 | **17** | **Below the gate.** N 3→2 by the condition both scorers set beforehand ("2 if the reduction to one cohort, or the bound against an estimated average, is found in the ridge or mixed-model literature"): the coordinates are Reich and Hodges (2008), and Farebrother's (1984) exact error differences to both ends give the share lost and its bounds in a few lines. Theorem 4.1 (fitted `k`, unequal volumes) alone would still be a 3, but it does not lead. Scored by the session that made the changes, not a fresh scorer |
| 10, the draft after three rounds of checks (2026-12-23) | 3 | 4 | 5 | 3 | 3 | **18** | At the gate, no margin; fresh Opus scorer that saw no earlier score. N 3: a correlated extension with half-page proofs. G could be 4 (normal data for Theorem 4.1; no guarantee against the plain volume-weighted average under shared noise). F 3: about 11,900 source words round two short theorems. To raise it: cut Section 5 and conclusion items 2–5 and make Proposition 3.5 a remark (F 4), or lead with "a `k` from 20 units often fails" (S 4). Strongest objection expected: elementary if the model is right, and the data suggest a wrong `k` is not the main problem |
| 10, claim sheet, lead A "share of the gain lost" (2026-12-23) | 3 | 4 | 5 | 3 | 3 | **18** | At the gate, no margin; two fresh Opus scorers, same five scores, net of prior art and of our articles. Other leads: B fitted factor 16 and 13, C safe ranges 15 and 15, D which way to err 17 and 17 (`a10/claims.md`). N 2 if the reduction to one cohort is found in the ridge or mixed-model literature |

### Second novelty review (2026-12-29): where the articles stand
Record: `notes/prior-art-gate.md`, derivations `studies/literature.md` §10fb. **Neither draft passes** (gate 18): article 2 has 17, article 3 has 16, and 15 once Piepho et al. (2012) was read later the same day. One scorer each; a point or two is within what scorers differ by, so 17 is near the gate; article 3 also fails on N (2, the gate asks 3).
Article 1 is posted; its claims checked so far are all short steps or in print (the per-pair count: Andronov 2022), and its 21 is out of date. No theorem was found false.

**What could lift them?** (owner's question, 2026-12-29; Claude's assessment, nothing tried)
- **Article 2: no rewrite needed to be close, but adding is the wrong direction.** N is 3, enough for the gate; S 3 and F 3 hold it at 17. Correcting and shortening the text could give F 4 (18), without margin. What would raise N is a stronger Theorem 5.2: skewed claims with noise variances *estimated from the same claims*,
  as an actuary has them (today they are known). New mathematics, outcome open; the gate with step 3b first. Before either: a proper search for N86 (Cunen, Walløe and Hjort 2020 read 2026-12-29: not there) and N84 (Stigler 1990: read 2026-12-29, the limit in Theorem 5.2 **fell** to a short step, its uniform statement stands, `studies/literature.md` §10fc; so N 3 now rests on two uniform error bounds and should be scored again); if one falls, N is at risk.
- **Article 3: a significant rewrite.** Two questions in one (F 2), N 2: its main result is in print as mathematics (Piepho et al. 2012). The one claim not found, the whole rate under `w` against `w p` (N74), is only shown by examples. A version that could pass: young years only, N74 as the main theorem, cohort means out.
  Even then N74 is weak (8 to 10 lines from textbook results), and the later years did not favour `w p`.
- Any rescoring: decide beforehand on two fresh scorers and their mean, once. Scoring again until it passes would be selection.

*Points on the text from the two scorers, not applied (the owner decides first whether the articles go on). Checked here only by the scorers.*
- **Article 2:** the title and conclusion item 1 say more than Theorem 5.1, which shows that no cut-off dominates, not that always fitting is best; Remark 4.2 "can fail" in the limit rests on a simulation and the abstract does not say so; the abstract's "not for its smallest cohorts" is one simulated example; "a habit many of us have" has no source; the abstract leaves out the moment bound for skewed claims; say that N86 had no search of its own.
- **Article 3:** the abstract sets 0.1–3.5 % (all companies) beside 3–27 % (largest third, `w p` only), and the first range is not in the body; "as mature" there means the model's variances with `p = 1`, not the practitioner's shortcut; "a year effect fitted for each company" is a pooled fit; "did not favour `w p`" is softer than Section 5; article 1, version 2, already states the sufficient conditions of Corollary 3.2 and one row of the table, which the article should say; Conclusion 1 should lead with "do not drop", not "use `w p`".

**Article 3, a lift in G and F without length (Opus, 2026-12-21; done 2026-12-21, see the table and `a3/CHANGELOG.md`).** Answers to the open
questions: the hypothesis is "`V ∋ 1` of dimension `m`, targets `ℓ ∈ V`", and the criterion is `K̄⁻¹V ⊆ col A`, i.e. the columns of
`K̄A` lie in `V`; for a finite family (the `J` levels) it suffices that their affine hull plus multiples of `1` is `V`. The Lean general
form (`Core.blup_eq_mulVec_blup_aggregate_forall_iff`) does not replace `Core.blup_cells_eq_cohortAgg_mulVec_forall_iff`, which stays as
the cohort instance (it reads as Corollary 3.2); its converse now goes through the general form. Original plan: Corollary 3.2 (cohort means) and
Proposition 5.1 (chain-ladder ultimates) are the same fact proved twice: a compression is free for a family of targets.
Goal: one general statement of when a compression `Aᵀx` keeps the best predictor for every target in a family, with
Corollary 3.2's criterion and Proposition 5.1 as instances, and dropping or mis-weighting young years read as Theorem 3.1(ii)
prices; length neutral or shorter. Open: the exact hypothesis on the family (Corollary 3.2's spanning step suggests the targets'
covariance vectors must span a space containing `1`), whether it is in the linear-sufficiency literature (Isotalo and Puntanen
2006 treat one target), and whether the Lean general form replaces `Core.blup_cells_eq_cohortAgg_mulVec_forall_iff`.
Suggested approach (unverified, approach is the next chat's): if `span L ∋ 1` and `dim span L = rank A`, lossless for all of `L`
iff `Σ · col(A) = span L`; for block means `span L` is the block-constant vectors, which is Corollary 3.2's "`K̄A` constant over each
cohort's periods".

### Article 2: what lifts it over the gate (Opus, 2026-12-22; proposal, owner to decide)

**Done 2026-12-22** (S201, Finding 128, `studies/literature.md` §10cn). (1) Exact errors for this model class are in print (abstracts only read): the article cites them and
claims no novelty for the independent case. Klugman (1985, ARCH) not found openly; Klugman (1987) read, no such formula. (2) The threshold is right, and holds unchanged
for equally correlated cohorts and a common shock; with unequal volumes it was safe in 48 of 48 simulated portfolios for a fit that models the correlation, in 45 of 48 for the classical one.
(3) Cut as listed, short of the 11 000 words. **Open:** the owner may get the PDFs of Peixoto and Harville (1986) and Peixoto (1988) to settle N; the title does not name the new lead. The plan as it was:

Goal: S 3→4 and F 2→3 (total 18), before external review. No new theory beyond item 2.

1. **Novelty check of Theorem 6.10 first.** Peixoto and Harville (1986), *Comparisons of alternative predictors under the balanced one-way
   random model*, JASA 81 (doi 10.1080/01621459.1986.10478287) compares the mean squared errors of two-stage predictors in this same model; abstract read
   only, not open access, not cited in the article or the repo. Also Klugman (1985, 1987) on the error of credibility estimators with
   unknown variances. If the formula is there, cite it and present the theorem as known, applied to credibility.
2. **Lead with "when is the fitted rate worth it?".** Section 7's comparison has a closed form. Balanced, normal, independent cohorts, `J > 3`,
   `c = 1 + (J−1)/(J(T−1))`: the *untruncated* fitted rate beats the portfolio average iff `z > 1/(1 + √((J−3)/(2c)))`. The truncated fit
   costs less, so this is a sufficient condition for the fit in use. At `T = 5`: `z > 0.47, 0.37, 0.23` for `J = 6, 10, 30`. By hand from
   Theorem 6.10; at the threshold a simulation (400 000 data sets) gives equal errors for average and untruncated fit. Open: whether
   anything of it survives correlation and unequal volumes (by simulation at least), which is the typical case.
3. **Cut side results** (candidates): Section 5.2–5.4 (common covariance, misstated variance, year effect) to one paragraph with pointers;
   "Any volumes" and "Fitting a correlation that is not there" in 6.3; Proposition 6.12 and its proof; most of 6.5. Target about 11 000 words.

### Article 2: a more ambitious lead (Opus, 2026-12-22; proposal, owner to decide)

Why: the lead (Theorem 7.2) needs equal volumes and normal data, and is a short step from Peixoto and Harville (1986). The owner does not want article
quality to fall from one article to the next (21, then 18 and 19).

Goal: one theorem for "is the fitted rate worth it?" that holds for unequal volumes, any correlation and any claims law, with a test an actuary can
run: compare `τ²` with the standard error of its estimate. Conjecture and first evidence: `studies/LOG.md` S202. If it holds, N and G could rise
(N 4, G 5: total 20, a guess before the literature is read), and the balanced theorem becomes the exact example.

**Steps 1–3 done 2026-12-22** (Finding 129, `notes/worth-any-k.md`, S203, `studies/literature.md` §10co).
1. *Literature: passed.* No threshold and no limit found; Datta, Hall and Mandal (2011) read in full 2026-12-22: neither is there, and it advises the opposite (test at 20 %, then drop). Closest unread: Molina, Rao and Datta (2015, Survey Methodology 41(1), free).
2. *Proof: holds for normal data* for every noise covariance and every cohort, under `‖P‖²/tr P² → 0` (no direction dominates); a big cohort needs no extra condition. Any claims law: true for the
   portfolio (squared distances) and for independent cohorts; **false** as "every cohort, any correlation, any law" (counterexample, a corner). A whole estimated covariance table: Finding 131.
3. *Usable version: yes, but it is not a test.* Always fit and truncate: at most `½ sd(τ̂²)²` (times the cohort's scale) worse than the average. Every rule that switches to the average on an estimated `h` loses to it over most of the range.
   So the goal's "test an actuary can run" is answered in the negative, and that is the message.

**Step 4 done 2026-12-22** (score row "as written"; Molina, Rao and Datta 2015 read). Left: external review with the prompt below; ask for Theorems 4.1 and 5.1 first. The recommendation as it was: go. Say plainly that a mild test (20 %, cut-off 0.84) nearly ties with always fitting and that the 5 % test is the costly one; the hospitals of Datta, Hall and Mandal (S204) show both. Lead: "Should you test for heterogeneity before using credibility? No." Order: the limit (Theorem A, normal data), always fit against switching (Theorem C), the balanced
theorem as the exact finite case with its table. Any law and the counterexample: one remark. State in the abstract: normal data, noise covariance known or known up to scale, many cohorts. To stay within the words, the common-shock estimators and Section 4 go to an
appendix or to another article. 

The plan as it was. Steps, stop after any that fails:
1. **Literature.** Datta, Hall and Mandal (2011, JASA, testing for small-area effects), Datta and Mandal (2015, JASA, uncertain random effects), Stern and Welsh
   (2000, Canad. J. Statist., small variance components): is the limit or the constant there? Abstracts only seen so far, none in `literature.md` as read.
2. **Proof.** Which conditions on the covariance matrices, the estimator and the claims law give the limit, per cohort and averaged? Open: a cohort with a large share of the
   estimate (big volume), estimated noise covariance, uniform integrability of the truncated fit. A counterexample is as useful as a proof.
3. **The usable version.** The actuary has `τ̂²` and an estimated standard error, not `τ²`. What does the rule promise then, and is switching to the average on it better than always fitting?
   Without an answer the theorem describes portfolios but does not give a rule. The standard error must hold for skewed claims (S202, "Watch out").
4. **Article.** New lead, Theorems 6.9 and 7.2 as the exact balanced case, cut other results to stay at or below the present 11 950 words; rescore.

### Overlap between the articles (Opus, 2026-12-22; from the theorem lists and contributions, not a line-by-line comparison)

- **2 against 1 (disclosed since 2026-12-22).** Article 1's Theorem 8.1 (posted) has the unbiased estimators under fixed correlation with unequal
  histories (article 2's Theorem 3.2, part of 3.6), its Proposition 8.2 the simple case of Proposition 4.1, and its Remark 4.10 states Corollary 3.7. Article 2 now cites
  each and claims none. New in article 2: the shock estimators, the damping condition for indefinite tables, the cross-term results, and when fitting pays.
- **3 against 1 (disclosed).** Article 3's price of a restricted rule is article 1's Theorem 6.2 one level down, and says so. Its lead (young years) is not in article 1.
- **8 against 3 and 1 (disclosed, indirect).** Proposition on company size = article 1's vertex form plus article 3's Theorem 3.1(ii); its novelty must rest on the
  reading and the CAS evidence. Scored 2026-12-23: below the gate.

### Article 3: pre-posting pass (owner, 2026-12-22; "content closed" lifted 2026-12-27, see "Not frozen" below)

No more work or review rounds on article 3 until just before posting (around 2027-01-19), unless someone finds an error or article 1
gets feedback that bears on it. No new results. The editing pass (text after Remark 5.4, concordance, repeated CAS numbers) was done 2026-12-22
(`a3/CHANGELOG.md`). Left for posting (on alphaXiv, owner, 2026-12-23; full list of changes: `ALPHAXIV.md` §3):

- [ ] Posting details: article 1's SSRN DOI (also in `a8/article.tex`), the version line, the AI statement (owner's decision on its wording).
- Reader pass after `WRITING.md` done 2026-12-27 (`a3/CHANGELOG.md`, `a3/statement-check.md`): abstract, introduction, conclusion, a figure, and an appendix that makes the real-data numbers recomputable.
- **Not frozen** (owner, 2026-12-27; replaces "content closed" above): work on article 3 was only parked because there seemed to be no more to do. An unpublished article is improved whenever we find something that can be better, content included; only posted articles are frozen.

### Prompt for external reviewers

Reviewers take a prompt with the PDF (owner, 2026-12-21). Send this, adapted per article:

> Review this working paper as a referee for an actuarial journal (ASTIN Bulletin, Insurance: Mathematics and Economics).
> 1. For each numbered result, grade its novelty against the literature: known (give the reference), known in a special case
> (which, and what is added), or new as far as you know. Give references only if you are sure they exist.
> 2. Which result would a pricing actuary use, and on what data? Which is a corner case?
> 3. Check every proof and every printed number you can; name each error with its location.
> 4. Is any claim in the abstract, contributions or conclusion stronger than the theorem it summarizes?
> 5. One paragraph: is the new content worth the length? What would you cut, and what single addition would most raise the
> contribution?
> Do not comment on the Lean code; the formal statements are checked separately.

## Lessons from feedback

Every review an article receives (owner, AI, later referees) is applied to the article directly;
what generalizes lands here, and later articles must not bring it back.

### ChatGPT's comparison of two versions of article 2 (2026-12-27)

- **Say what is correlated.** "Correlated cohorts" is the noise; the true levels are uncorrelated. The abstract and introduction of every article in the series say so (the title does not).
- **A condition that holds everywhere in the article is the easiest to leave out of the summary.** The sentence check looked at each theorem's own conditions and missed one from the model section. Check summaries against the model section too, and likewise examples and remarks: an example must be a case the model allows, not only one where the arithmetic works (article 1's `b ≥ 0` example had `K ≻ 0` but `K − τ²I` indefinite; Deep Review, 2027-01-02).
- **A threshold for a true parameter is not a rule for its estimate.** Say so where the number first appears.
- **Prose for the reader, a short list for the referee.** The contribution list came back, three items at the end of the closest work, and replaced the novelty sentences there.

### The audit of articles 2 and 3 (2026-12-26, `notes/audit-articles-2-3.md`)

The theorems held; what was wrong stood in the text around them.
- **A price printed for the other rules and not for ours.** Article 3 gave what dropping and "as mature" cost under a year effect, and left out what its own rule cost in the same output. Print our rule's row in every such comparison.
- **One name, one rule.** "As mature" meant volume `w` in one sentence and the model's variances with `p = 1` in the next.
- **Which average, which yardstick.** A guarantee "against the average" names the average (own weights or true ones); "test or fit" names the unit of the loss, and says if the order turns in another.
- **An example is copied from the code that was run**, not from memory of it (Remark 4.2 had the variant that shows nothing).
- **Search the limit problem in its own field.** 0.84 was in the model-selection literature, not in credibility or small-area estimation.
- **What was read is in `studies/literature.md`;** look there, do not ask the owner. When a source is read, a review applied or a plan dropped, search the open draft for what it says about that and change it in the same commit (article 1, version 2, 2027-01-02: three such sentences were out of date).
- **Check the corrections too.** Two of the audit's own replacement texts were wrong or misleading (article 3: the held-out rules, the reason for "do not drop"), and two agreed changes were not applied. After applying a list, compare it with the file, and read each new sentence against its source.

### Running an article in one session: what article 10 cost and taught (2026-12-23)

About 80 % of a five-hour window. The 28 agents whose size is known used 4.6 million tokens: prior art 1.4, first round of checks with its refuter 1.5, second 0.75, third 0.6, scoring 0.3, an early refuter 0.1.
- **Search our own Findings first.** Nobody asked whether `FINDINGS.md` already answered a question before it was simulated; 38 and 39 did, in Lean. The overlap check compared articles only. Make "which Finding or theorem covers this?" the first step of every study.
- **Spend on the claim, not on polishing.** The score was 18 before the draft and 18 after three rounds. Checks make a draft right, not more interesting. Stop after the gate and continue only with a claim that has a margin (20 or more).
- **Theorem before simulation.** Write the general statement a study would illustrate; simulate only where the proof attempt stopped, or to look for a counterexample.
- **Fewer, sharper checkers.** One round with four (proofs redone blind; numbers; hostile referee; actuary) and one recheck of the changes. The separate refuter overturned none of 20 objections in round 2; let the author check each objection against the source instead.
- **Two sessions, not one:** claim and score in the first, draft and checks in the second. The state is in `STATUS.md` anyway.

### Article 10 after the prior art (2026-12-23)

- **Carried out 2026-12-23** (`a10/inventory.md`, 60 items, each with its home). Theorem 4.1 is now article 2's Theorem 6.3. It fits: article 2 asks when the fitted rate beats the average, and its section on few cohorts said
  "for few cohorts of unequal size we have no theorem". Only the comparison with the average went in as the theorem, own experience as one sentence. The range for `k`, the share lost for a given `k` and the seven portfolios answer another question and went to the paper and the handbook.

- **Owner's decision (2026-12-23):** fold article 10 into article 2 and the paper, *without losing good work*. The paper need not state only new results: what is useful and right goes in, with its source credited.
- **Suggested:** move Theorem 4.1 (exact price of a `k` fitted on the same data, unequal volumes, known correlation) into article 2, whose section on
  few cohorts simulates unequal volumes; keep the share lost and the range for `k` in the paper and the handbook, where usefulness counts and
  novelty does not. Then no article 10. Open: whether article 2 keeps its focus.
- *Otherwise:* lead with the seven portfolios (how badly `k` is known in public data), for which no precedent was found; it then needs more portfolios.

### Why we find prior art late, and what to change (2026-12-23; proposal, owner to decide)

What happened, from `studies/literature.md` and the scores above:

| Claim | Precedent | Why it was missed |
|---|---|---|
| 133, own experience | Theobald (1974), Swindel (1976) | another field's words (ridge regression) |
| 133, tariff | Meyers (1985) | our own field, but under "efficiency", in a paper on experience rating |
| 133, whole portfolio; 141 | Farebrother (1984) | cited from its abstract; the formulas are in the body |
| 135 (a) | Brown and Cohen (1974) | another field's words (common mean, interblock information) |
| Article 2, exact price | Peixoto and Harville (1986) | searched after the draft was written; not open access |
| Article 2, "do not test first" | Molina, Rao and Datta (2015) | another field (small areas) |
| Articles 8 and 10, canonical cohorts | Meyers (1985); Reich and Hodges (2008) | read after the draft |

So: we search in credibility's words, after proving, in abstracts, and ask "is this sentence in print?" instead of "how far is it from print?".
Our core uses means and covariances only, the most worked-over part of statistics: expect a precedent until shown otherwise. Steps before a claim is scored:

1. **Say it without insurance.** One sentence and one formula in neutral words ("a linear predictor with the wrong variance ratio").
2. **Search it in each field's words:** ridge and prior information; mixed models and animal breeding (BLUP, heritability); kriging (misspecified
   covariance); small areas (composite estimators); signal processing (Wiener, Kalman, mismatched); forecast combination and portfolios; common mean and
   interblock information. Credibility last.
3. **Follow citations both ways** from the two or three nearest papers. This finds what words do not.
4. **Read those in full before drafting.** If one is closed, ask the owner for the PDF then, not after the draft.
5. **Measure the distance:** try to derive our result from the nearest paper's formulas. A few lines: `short step`, N at most 2. This, not the search, is the test.
6. **Score only then.** A `not found` resting on abstracts gives N at most 3, and the register says so.
7. **Lead with what others are unlikely to have:** public insurance data with a protocol, Lean proofs, results specific to cohorts, and one place where the scattered
   pieces are put together for actuaries. A synthesis that says it is one is a good article; the same text sold as new is a weak one.

### Our own three rounds on article 10 (2026-12-23)

- An interval for realized over predicted must refit the prediction too; one that holds it fixed is too narrow (S223, corrected in S226).
- A ratio of summed losses to summed gains is not an average share, and single draws can be far worse: say which it is.
- "The average" must be named: under shared noise the best-weighted and the volume-weighted average differ, and a guarantee against one is not one against the other.
- A recipe needs a yardstick for each check it asks for, and must say what happens when its assumption (here: `k` lies in the range) fails.

### Deep Review of article 2 (2026-12-22)

- **Round once, from the full number.** Four table entries were rounded from a script's three decimals (0.9048 → 0.905 → 0.91). Scripts print
  at least two decimals more than the article does.
- **Benchmark like the theorem.** A simulation that extends a theorem uses the theorem's reference rule; a second, practical reference is added
  beside it, not instead of it (GLS average against volume-weighted average).
- **An extension stated in a remark carries all its conditions there**, not only in the appendix, and later theorems say whether they cover it.
- **Designs go in an appendix table** (parameters, estimators, repair, data sets) when the simulation is run, not after a review.
- **Heavy tails: check the standard error between independent blocks.** One run understates it when the eighth moment is infinite.

### Statement check of article 2 (2026-12-22)

- **"Not identified" needs its class of estimators.** A limit of one cohort's own residuals was written as a limit of the data. Before
  writing that data cannot tell two things apart, test all contrasts, those between cohorts included.
- **"More data" says which data.** More cohorts, more periods and more volume remove different errors. Name the one meant.
- **A percentage from an example carries its parameters**, and an "it can be positive" example mentions the largest case found.
- **A repaired or damped fit names its reference rule** (here: the undamped rule with true parameters).

### Found while placing Findings 124 and 125 (2026-12-22)

- **A summary keeps what an effect belongs to.** Article 3's abstract, introduction and conclusion called the year effect "shared by the
  cohorts" where Section 5 fits one specific to each company and year. The two need different remedies (more weight on young years;
  a mean per accident year). Check every summary of a random effect against its index: company, year, or both.

### Second Deep Review of article 3 (2026-12-21)

- **Every summary line repeats its theorem's qualifiers.** Abstract, contributions and conclusion restate results in short form;
  each restatement keeps the noise model, the weighting ("volume-weighted means", missed four times in article 3) and the regime
  ("with mature noise") of its theorem. Grep the article for each headline before posting.

### Gemini's review of the paper (2026-12-19)

- **Recompute every printed number from a script.** Two hand-worked examples in the paper were
  stale (a parameter change not carried into the printed `b`, `z`) and one rounding was called
  "exact". An article prints a worked number only if a script in `studies/runs/` reproduces it.
- **Say what a share is a share of.** Numbers called "shares" that do not add to one read as an
  error even when they are right.

### The owner's read of article 1 (2026-12-16)

Gaps the owner found in article 1 (`paper/reviews/2026-12-16-owner-article-review.md`).

- **Say which noise model.** Article 1 states its estimators under (M2), fixed `ρᵢⱼ` with `σ²/w`,
  where the noise covariance falls with volume. A common shock does not (Finding 23). Article 2 is
  about estimators, so it must either use the shock model's estimators (`Shock.lean`,
  Finding 23) or say plainly that (M2) is assumed and that with changing volumes it misweights
  the periods. Never read a result as "a large cohort does X" unless it holds under both models.
- **Compare like with like.** A cost of Bühlmann–Straub must say whether its parameters are true
  or fitted with its own estimators (Findings 49, 50); a fitted model against a true-parameter one
  is not a fair comparison.
- **Name both sides of every comparison.** "Loses", "costs", "price": against which rule, in
  which error (excess MSE). Define them once, in words, in the introduction.
- **Best vs simple.** When a theorem gives the best rule and the text recommends a simpler one,
  say both, and why the simple one (robust, needs less of `K`, bounded excess).
- **Readable before the article.** Abstract and contributions in words; no symbol before it is
  defined; no jargon from a neighbouring field (benchmarking) without a gloss.
- **No promises of hand checks**, and keep the AI statement short.
- **Account for every Finding in scope.** Before drafting, list the Findings that bear on the
  article's claims, each with where it is used or why not; article 1 missed 23, 45, 49, 50, 56,
  93, 105 until the owner's read. For article 2 the review file names the candidates: 13, 35, 37–40,
  45, 46, 57, 58, 64, 94, 95, 108–110, and 23 (its estimators must fit the shock model).
- **Say how to read a cost:** square root for the typical error, and a data-equivalent yardstick
  (review file, follow-up 2).

### Gemini's review of article 1, version 1 (2026-12-19)

It found no mathematical error and recomputed every example. Its points were about how
easily a reader can follow the proofs:
- **A remark that changes an assumption shows the changed formula.** The `b ≥ 0` remark stated
  its conclusion, and a reader who checked it with the displayed eq. (7), which assumes GLS
  weights, saw a contradiction. When a remark leaves the setting of a displayed formula, it
  gives the formula that holds instead, or at least says that the displayed one does not apply.
- **A classical inequality used inside a proof is its own named step**, with a one-line plan
  before a lifted or auxiliary construction, and every "increases" or "clearly" gets its
  one-line reason.
- **No forward references in proofs.** If one is unavoidable, say why it is not circular.
- **A proof by substitution says where the formula comes from** (one sentence, e.g. Sherman–Morrison).
- **Reviews are of the PDF only** (owner, 2026-12-19: attaching several files is impractical), with the reviewer prompt above (2026-12-21).
  A reviewer checks the math and the prose; whether the Lean statements match the wording is
  covered by the owner's statement check (`statement-check.md`), not by external review. A
  reviewer's remark that it could not audit the Lean is expected and needs no action.

### Gemini's review of article 3 (2026-12-20)

- **A limit says what is held fixed.** "The factor price vanishes as `z*→1`" was false for a fixed factor and true only for a
  rule that mis-scales the noise. Every "vanishes as", "grows like" names the rule or quantity kept fixed.
- **Name the general theory a criterion specializes** (here linear prediction sufficiency), even when the article's
  elementary form is the point: a referee from statistics will otherwise read it as a rediscovery.
- **Don't call a held-out result "the same" when only its sign agrees.** Give the size against the model's, and say
  what the data can and cannot separate.

### ChatGPT's review of article 3 (2026-12-20)

- **Say per result what is classical and what is added**, with the reference, next to the result (not only in the
  introduction). A referee from reserving otherwise reads a correlated extension as a rediscovery of the single-row case.
- **A proposition's title names the use it is about.** "BF shrinks twice" read as a claim about BF as a reserve; the result is
  about a BF ultimate reused as independent data.
- **Verify every reference an AI review names before citing it.** Of five new references in this review, two had the wrong
  year and one conflated two papers; only abstract-checked ones (SciSpace) were cited.

### Google Deep Review of article 3 (2026-12-20)

- **"Best" and "any" are different claims.** A summary sentence that a restricted rule "is the best predictor" of its data is true only of
  the best rule on it; the price formula holds for every unbiased rule. Check each summary verb against the theorem's quantifier.
- **A qualifier stays with its claim everywhere.** "With volume-weighted means" was missing from the abstract a second time after the proof
  pass fixed it once: grep every restatement (abstract, contributions, conclusion) when a claim gains a qualifier.
- **One sign convention per sentence**, stated, and the script's own.
- **Count parameters, not entries.** A structured `JT×JT` covariance is not harder to estimate for its size; say what the model assumes.
- **Say how real-data numbers aggregate** (per company, premium-weighted) and what the held-out target is, next to the number.

### The length of article 3 (three reviews, 2026-12-20)

- **One article, one question.** All three reviews found article 3 long for its new content; the company-size result (a split of the error for one
  company's years, with its own evidence) answered a different question from the cohort mean and immature years, and became article 8. When a result
  needs its own setting (here: uncorrelated companies, known mean) and its own data, it is its own article; bridging it with a lead-in paragraph (the
  earlier fix) kept the length.
- **A result that is a corollary of a remark's proof is a remark.** Proposition 5.4 (pooled pattern) is a one-line covariance identity; it keeps its
  proof in the remark and its Lean link in the concordance.

### Found while drafting article 3 (2026-12-20)

- **The +10 % middle-third loss (Gemini review B; S190, Finding 122).** Cause: in the three-year split the 1988–90 company deviations hardly carry over to 1991–97 (held-out scale of R6's factor 0.40 over all companies, about 0 in the middle third; 1992–95 reverse them), spread over 16 of 24 companies; drift moves the best factor to `ρz*`, which penalises raising a factor that is already moderately close (middle sizes). Without drift a 5 % event under the fitted model, with the split's own drift 26 %. Applied to article 3, §5 (owner, 2026-12-20): *"There the companies' deviations in 1988--90 hardly carry over to the later years (held-out scale of the factor $0.40$ over all companies, about $0$ in the middle third, against $0.92$ and $1.57$ in the longer splits). A level that moves between the fitted and the scored years keeps the split of Proposition~5.5 but moves the best factor from $z^*_j$ to $\rho z^*_j$, with $\rho\tau^2$ the covariance of the two levels; raising the factor to $z^*_j$ then loses against a smaller one that is already close to it, as in the middle third. Under the fitted model a loss this large is a $5\%$ event without drift and a $26\%$ event with the split's own."* (Script `article3-midtercile.js` would join the list at the end of the paragraph.)
- **Size in the noise (Finding 121, S188, S189; `notes/size-exponent.md`).** Drafted into article 3 (2026-12-20) as Proposition 5.5 with the CAS evidence: the three-term split `MSE = best + (τ²+N*)(z−z*)² + z²(Nᵛ−N*)` (Lean `mse_vRule`) says a single noise exponent on the cell's premium fixes `z` and pays in the within-company weights, so it wins for small and loses for large companies. The selection rule for the fitted exponent (note §3) stays second order and out of the claim.

- **Proportional volumes are lossless for cohort means under (M2) only.** Under a common shock the cohort
  means need constant volumes (article 3, Corollary 3.2; S179). Article 1's sentence that the two-stage predictor's excess
  "vanishes when the volume shares are constant over time or the cohorts uncorrelated" is true for (M2); with a common
  shock and changing volumes it does not vanish even when shares are constant. Article 1 is frozen: this waits for a version
  or for article 3 to be read first.
- **"Under 1% for realistic drift" needs its correlation.** True for 20% growth at ρ ≤ 0.6; at ρ = 0.9 the same worlds cost 6.9% and 17%.
- Statements of an article that cite a Finding's sentence must be re-derived from the script, not copied: two summary sentences of Finding 92 were too strong.
- **A "lossless when uncorrelated" claim needs its weights.** Under a common shock, uncorrelated cohorts that carry an own shock lose with
  volume-weighted means (3.99 % in a crossing world, S179); only precision weights make them lossless. The proof pass found it in the abstract.
- **A data yardstick can be exact.** For one Bühlmann–Straub rate with factor `z`, an error ratio `1 + r` is the error of discarding the share
  `r/((1 + r)z)` of the cohort's data (article 3, Section 4); prefer it to the first-order `r/(z + r)` of the owner's review.

## Where recent results go (2026-12-22)

Placements for the outlines, not claims; no result here is an article of its own.

- **Finding 124, the price of a left-out shared term** (`notes/shared-term-price.md`).
  - *Article 4, main home:* "what do I lose if I leave this term out?" is one theorem for groups, crossed levels and the
    monthly factor, and could hold the article together. If it is used, the two open Lean corollaries
    (note §6, targets 4 and 5: balanced crossed table, factor ignored) become worth doing.
  - *Article 5:* the common accident-year effect on CAS Schedule P paid, with a mean per accident year as the remedy (S195, S196).
    CAS is not among that article's four data sets (its workers' compensation data are Klugman's), so this would be a fifth.
  - *Article 3:* already used for the pooled pattern (after Remark 5.4). At most one more sentence, on the common
    accident-year effect; its length is at risk.
- **Finding 125, the cost of choosing between rules** (`notes/model-comparison.md` §5).
  - *Article 5, main home:* the method for comparing fits on held-out years: balance them to the same volume-weighted mean first.
  - *Article 7, possible:* picking a grouping from data is choosing between rules; with many groupings the bound is weak.
  - *Limits to state:* an upper bound, about fifty times the actual cost in the note's worlds; rules refitted at each origin
    are not covered. Not measured: what balancing gains on realistic data (S198's worlds with and without it).

- **The safety goal: when is a rate with a wrong or fitted `k` still safe?** (`notes/goal-safety.md`, chosen 2026-12-22; in Lean, Findings 133–137; prior art
  `studies/literature.md` §10cs, §10cv.) So far: with `k` within a factor two, never worse than the tariff nor than own experience. No article has a statement that this makes wrong.
  - *Candidate of its own, not scored:* "how precisely must `k` be known?" One question, any correlation, any law. Weak point: with a given `k` the proof is a few lines and the
    own-experience half is known for ridge regression. Step S3 (Finding 135) is done and is what would carry it: the own-experience half is classical (§10cv), and so is the criterion for an independent fitted factor (Brown and Cohen 1974, for normal data; both read 2026-12-23). So lead with the tariff, the volume-weighted average cohort by cohort, and the common shock that breaks the criterion, with its repair. Tamaschke, Trenkler and Wei (1997, read) is the reference for the own-experience half; it does not have the tariff side.
    **Corrected 2026-12-23:** the tariff side is not free to lead with. Meyers (1985, PCAS 72, Appendix B) has it for one insured with a known mean: credibility `Z` beats no credibility iff `Z < 2Z_m` (`literature.md` §10cy). Left for article 10: every cohort, total and correlation at once with an exact range over portfolios, the volume-weighted average cohort by cohort, the model-by-model table, and the fitted factor with the common shock and its repair. So lead with the fitted factor under a common shock, or with "for every cohort and total"; score before drafting.
    *If article 8 is folded in:* its range of safe company sizes (one `k` is safe within a factor `2^(1/(1−κ))` of the size where it is right, `τ²` the same for all sizes, any volume) as the size row of the table, S218 as the worked example with its intervals, the split and the year-weight bound as a remark.
  - *Article 9:* its guarantee (Finding 132) rests on the same condition: the sum over cohorts against any average, where the goal has every cohort against a tariff. One of the two states the common theorem, the other cites it; settle this before 9 is drafted.
  - *Article 2:* not built on this (2026-12-23, after §10cv): at most one remark after Theorem 4.1. For small `τ²` a fit with a fixed `t` in place of `τ²` beats the average iff `t < 2τ²`; 0.84 is what that becomes when `t` is estimated. Also cite Mahler (1986) in the introduction.
  - *Lean, missing (from article 8's stage 1, by hand and checked numerically in S219):* the three-term split against any reference `B` with `cov(B, own noise) = 0` (now: known mean only, `mse_vRule`); the exact volume conditions `x < 1 − 2r` and `x > r/(r − 2)` and the worst cases `1/(4r(1−r))`, `r²/(4(r−1))` (from `BlendMoments.errVar_le_zero_iff`, `errVar_le_one_iff`); the range of safe sizes; Kantorovich's bound on `Nᵛ/N*`; Finding 123 (a) and (c). For a *lean* chat, once article 10's claim is fixed.
  - *Article 8:* one sentence after its proposition: the rule that misjudges only the noise level by a factor `a` is safe against both simple rates for `1/2 ≤ a ≤ 2`.
  - *Article 4:* a second common theorem beside Finding 124, if step S2 shows which extensions it covers. *Article 5:* possible check, how far `k̂` moves between years on the four data sets.
  - *Articles 1 (frozen) and 3:* nothing.
- **Article 10 drafted (2026-12-23): what it leaves for other chats.**
  - *Lean, missing* (a *lean* chat; statements and proofs in `a10/article.tex`, corrections in `a10/claims.md`): Theorem 3.1 (the mixture), Theorem 3.2 (a)–(d), Corollary 3.4, Proposition 3.5, Theorem 4.1 (normal data; the step without cross terms is a sign symmetry), all Findings 141 and 142. Then the converse in Corollary 3.3 for the average weighted by the noise, and the paragraph "The plain volume-weighted average" in Section 3 (no wrong `k` safe for every target; Finding 141 (e)). The older list under "The safety goal" below is then mostly covered.
  - *Article 3, before posting:* **done 2026-12-26** (dated version of the paper: the archived 4.0.0 is older than the paragraph). Was: it cites article 8 (Andblom 2026c, Section 4) three times for company size. Repoint to the companion paper, §8 (article 10 is retired), for the exponent and its consequence only; the fitted year effects are not there.
  - *Article 2:* **done 2026-12-23**, the theorem moved there (Theorem 6.3). Was: may cite article 10, Theorem 4.1, where it says that its balanced price is exact: unequal volumes are exact too, for the predictor with its own average, as a one-dimensional integral per canonical direction. Its Remark on Mahler (1986) can point there.
  - *Article 9:* Finding 132's condition is Proposition 3.5's with `γ = 1`; `a10/article.tex` has the proof; article 10 is retired, so 9 states it with its proof.
- **Finding 123 corrected (S217, 2026-12-23), for article 3 before it is posted; applied there 2026-12-25.** Article 3 says a year deviation "is carried whole by the projection" and that a large company's young year deserves "nearly a mature year's weight" (contributions, the paragraph after the CAS prices, conclusion). The completed square says: about 65 % is carried; a lag-1 year of a large company weighs about two thirds of a mature one (0.47–0.99), of a small one about a tenth (0.05–0.30); about half of the large companies' year deviation is common to all companies, which article 3's company-specific year effect does not model. Its direction (young years of large companies deserve more than `p`) stands, and its fitted range 0.5–0.95 covers the new figure. It also cites article 8, Section 4, for this: repoint if article 8 is folded or parked.

- **Article 10: general results that could replace its simulations (2026-12-23; a lead, nothing proved or checked beyond what is cited).**
  1. *Skewed claims.* S222 and S225 (D) simulate a question that Findings 38, 39 and 108–111 already answer to first order in the number of cohorts, for any distribution with fourth moments, 38 and 39 with Lean proofs (`Cumulants.crossTerm_bs_of_cumulants` for any volumes), 109–111 proved in part (any `K` linear in its parameters). Equal volumes: the total effect of kurtosis on the error of the fitted rate is `−(1 − 1/J)z(1 − z)(γL + γN/T)/J` relative to `(1 − z)τ²`, so heavy tails *lower* it. Finding 39: with volumes concentrated in one year the noise part can turn positive, so "27 of 27 designs" (even years only) is not a general statement. Open: state it as *share lost*, compare with S222's worlds, and find a condition on the volumes for the sign.
  2. *The range for `k`.* S225 shows that a bootstrap range is too narrow with few cohorts. For normal data and known patterns an exact confidence interval for `σ²/τ²` with unequal volumes is classical (Wald 1940; Harville and Fenech 1985, *Biometrics* 41, 137–152; the second read 2026-12-30, `literature.md` §10fj): the contrasts, weighted by their variances at a trial `k`, against the within sum have an F distribution. Meyers (1985, §7) inverts a test on insurance data. With Corollary 3.4 this gives a rule with a stated probability of being safe. Open: how wrong it is without normality.
  3. *How many cohorts are needed.* Turn the sentence after Theorem 4.1 (relative variance at least `2/Σzᵢ²`) into a bound on the share lost that holds for every estimator in a stated class, in place of "20 units often fail" on seven portfolios. Prior art to check first (van Trees and minimax bounds).
  What stays empirical: whether real portfolios follow the model at all (S220, S223, S226).

- **Findings 143–154 (checked against the articles 2026-12-24).** No article cites a study whose conclusion moved, the saved outputs behind articles 1 to 3 are identical on today's engine (`studies/manifest.json`), and no contradiction was found; this was a search for the claims concerned, not a full reread.
  - *Article 1 (frozen):* its sentence that the premium's own stated error is wrong to first order is about a wrong table with known parameters; Finding 144 is about a fitted one. Nothing to correct.
  - *Article 2, before posting:* Finding 144 fits after the split of the error (`thm:split`): the error a fitted rate *states* is too small on average, any distribution, and the exact gap is the price plus one more term. At most a proposition and two sentences, for the best linear predictor on unbiased moments only: the article's own rule sets a negative `τ̂²` to zero, where the statement can fail, and that must be said. Cite Zimmerman and Cressie (1992) and Prasad and Rao (1990). The first is read (2026-12-24, `literature.md` §10dd): its Theorem 3.2 is already the inequality for the best linear predictor on unbiased moments, without normality, so state it as known; its Theorem 3.4 has the exact factor two for normal data.
    Findings 148 and 150 answer "not settled" questions only in part; at most one sentence.
  - *Article 3:* nothing.
  - *Candidate of its own, **scored 2026-12-28: 16, below the gate** (claim sheet `next/tariff-claims.md`; recommendation: a section of article 4):* credibility on a GLM tariff (Findings 138, 139, 151): the level variance read too low by an exact amount, the loop's limit for claim counts, and the published loop underpricing every class for Tweedie and gamma. A pricing question on usual data. Gate: Ohlsson (2008) read 2026-12-28, none of the four results in it (literature §10ee); Ohlsson and Johansson (2010, §§4.2–4.5) read the same day: not in it either. Sundt (1987a), read the same day, **has** the corrected level variance: 138 is background to cite, not a result of ours. What is left as ours, as far as found: 139 and 151, with 160 as a short step. It uses the loop for severity with a gamma GLM, and its bus data (`busscase.txt`; fetched as `swbusscase` from CASdatasets, S258) suit the frequency results but do not show the underpricing. Limit to state: practice calibrates to the total, so the point is the gap between classes, and only for Tweedie and gamma.
  - *Article 10 (retired):* its line "proved by hand only" is out of date, Finding 141 is in Lean except the range for `k`. Left as it is.

- **Findings 164–198 (checked against articles 2 and 3, 2026-12-26; `notes/audit-articles-2-3.md` has the full audit and the exact wordings).** None contradicts a numbered result of either article.
  - *Article 2, before posting:* (applied the same day) 164 and 168: open question 4 is partly answered, "not always" (audit 2.15). 177: Theorem 6.3 covers one more case, an equal common shock with volumes proportional over time (2.16). 182 and 184: "a shock that hits all cohorts alike cancels" needs equal period weights (2.9). 196: the damping guarantee is against the fit's own average, not the article's (2.3). In support: 171, 173, 174; 194 and 195 for Section 7.4.
  - *Article 3:* nothing. 176 and 180 (rules that are not linear) do not touch it, since it fixes linear rules throughout.
  - *Article 1 (frozen):* not checked in this audit.

- **Five closed papers read (2026-12-28; literature §10ee).** *Article 2:* Theorem 6.3 is now a short step from Efron and Morris (1973, Lemma 2), no longer "not found"; the main result (0.84) is not touched. The score's N 3 leaned partly on that theorem: look at N again at the next scoring. *Article 3:* Theorem 3.1(iv) is Isotalo and Puntanen's criterion; the text already claimed only the readings. *Article 1, version 2:* Section 10 now cites Kackar and Harville (1984) directly.
- **Findings 199–205 (2026-12-28; index rows and a word search of the drafts, not a full reread).** No contradiction seen with articles 1 (version 2), 2 and 3. 201 is in article 3 (Proposition 5.5).
  203 (a) is the exact cost with a *known* mean; article 1's Proposition 4.9 bounds the cost with an estimated mean, so they are two settings. 204 and 205 have no article: the unbiased spread is a short step (N79) and did only partly well on real data (S257).
- **Credit for article 1, version 2 (2026-12-30, from the paper catch-up).** Section 8 could say that Wang, Fuller and Qu (2008, Theorem 1) already have the shift from the BLUP as best among all unbiased rules that keep the total (literature §10ef).

## Suggested order

*Replaced 2027-01-02: only article 1, version 2, is left. What follows is the record.*

1 now. Then 3 (it closes the most visible scope gap of 1, and half of it exists). Then 2 (the
practitioner can't use 1 or 3 without fitting). Articles 8 and 10 are retired (2026-12-23), their content is in the paper and article 2. 5 and 4 after; 6 only if the owner wants it.

Posting vs drafting (owner, 2026-12-20): post about one a month, in the order above (article 1
posted 2026-12-19, so the next around 2027-01-19). Drafts of all remaining articles may move ahead
in parallel; the one due next gets the polishing first.

## A book?

Not now. Credit is already timestamped by the Zenodo DOI; arXiv articles are what readers search
and cite. The paper is already book-length and organized for lookup; if a publisher (e.g. a
monograph series in actuarial science) asks later, the paper plus the published articles are the
manuscript. Revisit after articles 1–3.

## Parked candidates

Ideas for an episode, set aside by the owner; not in the order above. Return to one by giving it a
row in the table.

- *Parked (owner, 2026-12-20).* **A dictionary across four literatures.** The question was whether
  `studies/literature.md` is a research contribution in its own right. Answer: not as it stands. It
  is a working log in the order it was written, it holds housekeeping sections, and its reading base
  is thin for a survey (`literature-index.md`, 2026-12-20: 442 papers, 103 read in full, 228 from the
  abstract only, 85 not read). The asset in it is the
  bridge: one weighting problem appears as credibility weights `b`, as the global minimum-variance
  portfolio (§1), as EBLUP / Fay–Herriot in small-area estimation (§2, §4, §10l–§10q; the
  Chen–Lahiri–Rao link of Finding 109) and as covariance shrinkage (Ledoit–Wolf, Schäfer–Strimmer;
  §1, §6). A short article would give the dictionary: objects, estimators and known results mapped
  across the four fields, with the Lean results as anchors. `literature.md` stays the log. To
  resume: (1) a novelty search (SciSpace, alphaXiv) for an existing survey linking credibility with
  GMV or EBLUP, logged in `literature.md`; (2) a one-page outline here; (3) read the 20–30 papers
  it would cite in full. Who uses it: an actuary who meets these estimators under other names
  (portfolio, small-area) and wants to borrow their results; *exploration* until (1) shows a gap.
  Environment: Default; model: Sonnet.

## Open questions for the owner

- Is article 4 one article or two or three?
- Should article 2 and 3 go to a journal (ASTIN Bulletin, IME, Scand. Actuar. J.) or arXiv only, like 1?
- Article 6: wanted at all?
