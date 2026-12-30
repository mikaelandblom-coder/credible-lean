# The paper: outline (draft, 2026-11-16)

Title (chosen by the owner, 2026-12-07): *Credibility for correlated data: one
covariance matrix from pricing to reserving, checked in Lean*.

The paper is the main document of the project (it grew out of the 2023
thesis, but "the thesis" always means that original) and the first complete
source for a reader who wants to understand or cite the work. It explains
the concepts; it does not carry the formulas or the proofs.

## Who holds what

| Content | Home | The paper does |
|---|---|---|
| Statement and proof | Lean + blueprint | cites the handbook entry, which links Lean (no Lean names in the paper: they live in the companion `thesis/formalized/`; `paper_check.py` enforces) |
| Formula | handbook (all); the ~10 key ones also displayed in the paper | cites the handbook number |
| Explanation, intuition, when to use, what can go wrong | **paper** | — |
| Demonstration | app | names the step or switch to try |
| Dated log of gaps and new results | `FINDINGS.md` | explains the finding where it belongs |

Rules that keep this cheap to maintain:
- The formulas that carry the story are displayed in full (owner, 2026-11-25: the paper must
  stand alone as a preprint): the model, `K`, the inverse-variance and GLS weights, `z`,
  Bühlmann–Straub and two cohorts, the best linear predictor and its error, balance, the
  fitted error split, the credibility matrix. Every other formula: "Handbook (n)". The
  handbook holds all formulas, these included; the duplication is of formulas only, never of
  explanations (the handbook has none: each section cites the paper's for context).
- Sections are concepts, not results. A new result is normally a
  paragraph in an existing subsection.
- No proofs. A proof idea in one or two sentences is welcome when it is the
  explanation.
- Every topic ends with a **See** line: handbook numbers (not Lean names), app
  step, and the working note it came from.
- Numbers from simulations cite the study as `\study{n}` (printed in sans
  serif, linked to `studies/LOG.md`), never a bare "S12". Appendix C holds the
  simulated worlds and a ledger of every cited study by trust label, written
  by `scripts/paper_studies.py` into `paper/studies.tex` (CI: `--check`; rerun
  it after citing a new study or editing a cited headline in the log). The
  results themselves stay in the section of the concept they test (owner,
  2026-11-30).

## Structure (owner, 2026-11-20)

Laid out like a paper: ten sections, a few subsections each, and the topics
inside as run-in paragraphs (`\paragraph{…}`), not headings of their own. A new
result is normally a new paragraph in an existing subsection; a new extension
is a subsection of §8. Each topic (a subsection, or a section without
subsections) follows the template:

1. An opening sentence: what the concept is (`\oneline`, no heading).
2. **The idea**, in run-in paragraphs, one per topic. Plain words, a small
   example where it helps.
3. **What to watch out for** (`\watch`, a run-in paragraph): when it
   applies, what can go wrong.
4. **See.** Handbook (n) · `Lean.name` · app: step · note.

## Sections

Status: `—` not started, `src` source material exists to absorb, `draft`,
`done`. (2026-11-16: `paper/paper.tex` has every section as a heading with a
"not yet written" note; §1–6 drafted. Later the same day: §0, A and C
drafted, then §7–9, then §10–11. 2026-11-17: §12–14 and B drafted, and
paragraphs for Findings 18–20 in §5–6: the first draft is complete.
2026-11-20: the 15 sections (old §0–14) and ~90 subsections regrouped into 9 sections
with run-in paragraphs; the matrix blend added
as §7.4. 2026-11-25: review; new §3.4 "Beyond the blend" (the BLUP of any target, restricted
predictors, recency weighting) and new §7 "Beyond second moments" (cumulants, variance function,
normal theory, heavy tails), gathered from old §5–6 and §7.4; §9 rewritten (old §9 is now §10);
the shock model moved from §9 into §8.4; appendix A "Beyond the thesis" covers Findings 6–42.)

| # | Section (subsections) | Covers | Was (before 2026-11-20) | Status |
|---|---|---|---|---|
| 1 | Introduction (How to read this paper) | what credibility is, the best factor, what is new, what else is here; the four documents, machine-checked means what | §1, §0 | draft |
| 2 | The model (Cohorts, periods and error terms; From data to `K`) | error terms, correlation within a period, distribution-free, Bühlmann–Straub notation; the recipe, PD not PSD, two cohorts | §2, §3 | draft |
| 3 | The best blend (The weights; The credibility factor; Special cases; Beyond the blend) | inverse-variance and GLS weights; the proposed `z`, `z > 1`, the sign flip; Bühlmann–Straub, two cohorts, equal covariances, ignoring or damping correlation; the BLUP of any target with a design, the price of the blend and of restricted rules, recency weighting (S43–S45) | §4, §5, §6 | draft |
| 4 | Balance | when it holds for free, the cost of forcing it, balancing as a choice of portfolio level (Finding 46, S75–S76), how to balance | §7 | draft |
| 5 | Estimating the parameters | unbiased estimators, plug-in `K̂`, damping (S38–S42), tapering (S46–S48), a fit with no tuning, error of a fitted model, gain against price, estimated weights and skew (Finding 35, its first-order prediction) | §8 | draft |
| 6 | Why the moments are real | true covariances and MSE; consistent iff `ρ ⪰ 0`; what "best" means, given the levels (SURE, OBP mean) | §9 | draft |
| 7 | Beyond second moments | cumulants, independent sources, variance function (Tweedie), what "normal" means, when linear is enough, heavy tails and the cross term (Findings 38–40), symmetric and normal noise | new (from §5, §6) | draft |
| 8 | Extensions (Cohorts observed over different periods; Groups and shared levels; Choosing the cohorts; Monthly data with a common factor; Several quantities per cohort) | unequal lengths; shared levels and groups; merging and intervals; shocks that do not shrink (Finding 23), season, factor, relativities under a factor (Finding 31); the matrix blend, Hachemeister, a known trend (Finding 21), Finding 22, frequency × severity and the pure-premium bias (Findings 32–33) | §10, §11, §12, new | draft |
| 9 | Four public data sets (Hachemeister's states; Workers' compensation; The Wisconsin property fund; US crop insurance) | how they were scored; what each taught (trend as correlation, per-cohort variances, Finding 51; layers, bands, frequency × severity, GLM against credibility, tariff then experience, Findings 52–55); local noise correlation by distance, the forced pooled ρ̂, the level share, Findings 64–65; what the four agree on | new (2026-11-30; absorbs §5 "On real data") | draft |
| 10 | Related work | what is used from where | §14 | draft |
| 11 | Open directions | where to look first; fitting crossed levels, winner's curse, fits, time, short classical extensions, XoL, distribution layer, multiplicative tariffs | §13 | draft |
| 12 | Conclusion | what the framework establishes, what changes against BS, the costs at a glance, from data to a model, what is not settled | new (2026-11-25, external review; path and table 2026-12-02) | draft |
| A | Concept index | term → meaning → section | B | draft |
| B | Notation | symbols, Bühlmann–Straub translation | C | draft |
| C | The simulation studies | the simulated worlds (from §5), ledger of cited studies by trust label (generated) | new (2026-11-30) | draft |

Old section numbers in dated notes ("Absorbed into paper §n") use the old
numbering; the "Was" column translates them.

## Lean audit of §5–6 (2026-11-29, second external review, last item)

Every `\hb{}` cited in §5 (Estimating the parameters) and §6 (Why the moments are
real) was opened in the handbook, and each `\lean{}` declaration's hypotheses and
conclusion compared with the paper's sentence. Cited: Results 16, 18–23, 26–33, 39–42,
48, 54. No Lean statement changed and no new finding (the handbook entries already
state the hypotheses); the paper hid them. Nine mismatches, all fixed in the paper:

| § | Paper said | Lean has | Kind | Declaration |
|---|---|---|---|---|
| 5 | classical BS `τ̂²` unbiased in the uncorrelated case | also one common `σ`; biased with `σⱼ` per cohort | hidden hypothesis | `Model.tauHatBS_unbiased` (`_general`) |
| 5 | unequal lengths: `T − 2` becomes a count per pair | each overlapping pair needs a positive denominator (two shared periods suffice) | hidden hypothesis | `Unequal.tauHat_unbiasedMean` (Unequal), `den_pos_of_two_le` |
| 5 | damping has an "exact worst-case price" | an upper bound, for equal correlations or via the eigenvalue range; sharpness only in a docstring | says more | `Core.linMse_damped_equicorr_le`, `Core.Estimates.damped_mse_le` |
| 5 | `Wⱼ` has an exact unbiased correction | independent (i.i.d.) years, four moments, `T ≥ 4`, equal volumes; any volumes with the noise shape known up to two scales | hidden hypothesis | `VcW.integral_vcWCorr_equal`, `VcW.integral_vcWCorr` |
| 5 | BS cross term negative for heavy-tailed levels, any volumes | first-order cross term, noise without excess kurtosis, one `σ²` per unit volume | hidden hypothesis | `Cumulants.crossTerm_bs_level_nonpos` |
| 5 | fitting BS "costs about" `(2/J)·T/(T−1)·(1−z)/z`; own variances at most `z(1−z)·2/(T−1)` | first order, no excess kurtosis, an upper bound | hidden hypothesis | `Cumulants.bsPrice_le_of_balanced`, `ownPrice_sub_pooled_le_of_balanced` |
| 5 | estimated weights: bias = Σ cov(weight, estimate) | weights sum to one in every draw | hidden hypothesis | `Core.Estimates.integral_randomLin_sub` |
| 5 | cross-fitted level: bias only through the levels, any volumes | year weights common to all regions; weights independent of the held-out year's noise; zero bias needs weights uncorrelated with the levels | hidden hypothesis | `Core.Estimates.integral_crossFit_sub(_eq_zero)` |
| 6 | same `z` best for next year's outcome | next year's noise mean 0, uncorrelated with the data and the level | hidden hypothesis | `Core.Estimates.mse_forecast` |

Checked and matching: Results 18, 20, 21, 22, 23, 26 (equal lengths), 27,
29, 30, 32, 33, 40, 42, 48, 54 (the last two cited only as the method's name, not as
optimality of the fitted weights).

## Version and changelog (owner, 2026-11-27)

The title page says "version of <date>, commit <hash>" (`paper/version.tex`,
written by CI from the last commit to `paper.tex`) and links
`paper/CHANGELOG.md`, so a downloaded PDF can be checked against the latest.
Each change a reader would notice gets a dated line there, in the same commit.

## Absorbing the notes

When a section is drafted from a working note (`notes/*.md`,
`studies/LOG.md`), the note gets a first line "Absorbed into
paper §n on <date>; kept as the working record" and is not updated again.
`FINDINGS.md` stays the dated log.

## Pending

- §Balance speaks of the blend only: say that the full predictor with its fitted mean keeps the total on the volumes for any correlation of levels when the noise is uncorrelated with variance `∝ 1/volume` (Gisler 1987 for the hierarchical model; `literature.md` §10fi).
- (Cleared 2026-12-27: the finance price behind Finding 131; Findings 129 (Hjort), 132/196 (damping guarantee wording), 191–193, 195, 197, 198, 200, 201; credit for Korn and for Happ, Maier and Merz. Kan–Zhou (2007) and DeMiguel et al. (2009) are unread and not cited; the appendix's row on 35 and the §11 question were updated.)
- (Cleared 2026-12-23: Findings 141, 142 in §5 (four paragraphs after "When in doubt"), §8 and the new §9 subsection on seven portfolios.)
(Results, findings or changed statements since the last paper update that
may need a paragraph.)
- [ ] (2026-12-30) S271, at the open item on the range of `k` (§11, question 4 of `notes/simulation-claims.md`): the exact interval under normal noise does not keep 95 % on skewed claims in simulated worlds, and more cohorts mostly make it worse; the resampled range is short everywhere tried. A question and examples, not a claim (simulation only).
- [ ] (2026-12-30) Reading, no new result (`literature.md` §10fj): Harville and Fenech (1985) is read, so the open item on the range of `k` should say the exact interval exists under normal noise; Wang and Fuller's journal version is read (the Finding 35 row of the novelty table says it is not).
- [ ] (2026-12-28, owner) From article 4, now closed: "leave a shared term out, estimate it freely, or give it credibility" as one short passage in §8, with the table and claims 1 to 4 of `paper/journal/next/article4-claims.md` as corrected, each credited (Findings 124, 134 (d), 146; Toro-Vizcarrondo and Wallace 1968, Swindel 1976). No claim of novelty. The formulas go to the handbook first.
- [ ] (2026-12-28) Finding 206 (by hand; S260): one sentence in §8 at the published loop: the tariff itself is too low, by about `(p − 1)τ²` when `τ²` is common, and the refit in the weights `w(1 − z)` is Ma & Jørgensen's (2007) estimating function, not ours.
- [ ] (2026-12-28) Credit, no new result (`literature.md` §10ef): Bühlmann–Straub's `τ̂²` is in Cochran (1954, (10)), sixteen years earlier, for one estimate per experiment; a clause where §reserving or the estimation section presents it. In the appendix row on 35, add his p. 117 warning. In the row on 16, 18: Wang, Fuller and Qu (2008, Theorem 1, now read) has the shift from the BLUP as best among *all* unbiased rules that keep the total. Not in the articles yet either: article 1 version 2, Section 8, could say the last one. At `\finding{139}` ("It exists and is unique under a plain condition"): cite Gning and Pierre-Loti-Viaud (2013, Lemma 2).
- [ ] (2026-12-28) Findings 203, 204, 205 (203 (a) and 204 (a) in Lean: `Core.Estimates.mse_knownRate`, `Core.ignoredShare_bounds_of_eigenvalues`, `TotalSpread.integral_spreadError_shifted`; the rest by hand, S255, S256): the part on ignoring correlation gets the exact cost and "no border from few years"; the part on totals the honest spread and what `T` years cannot show. Say what failed: the always fitted shock.
- [ ] (2026-12-27) Finding 202: §11's question 1 (when pulling pays) is answered further: full pooling in the whole fit (a), (b); the reversal (c). Say at the default that its `τ̂²` step is the weak spot with few and rare very large claims (S253, exploration). Limit of 111's practice line: the noise table is known there.
- [ ] (2026-12-27) Stale, found in the handbook catch-up: the weak-points item ending "It has not been run on these data" (year-centred Bühlmann–Straub, `\hb{res:yearCentred}`) is wrong since S245: on the raw crop data it did not predict better than plain BS (103.8 against 99.8, difference 4.0 ± 2.6) and did not beat the pool. Correct it in words (Finding 143's corrected "for practice").
- [ ] (2026-12-27) Credit, no new result: in §reserving, at `Z^\ast` and `\finding{76}`, say the weight is Mack (2000), Theorem 2 with a fixed prior (also Neuhaus 2026, eq. (8)); the appendix row is already corrected. Where Findings 8, 32, 45, 54 and 69 are presented, cite Schur (1911), Zellner (1962), Das, Jiang and Rao (2004, eq. (3.4)), Lindskog and McNeil (2003, Prop. 7) and Bühlmann and Straub (1970).
- [ ] (2026-12-27) Credit, no new result: at `\finding{95}` (twice) cite Mahler (1986), of which the multiplicative half is a short step. Findings 11, 12 (Wen and Wu 2011, Lemma 2.1) and 42 (Goulet 1998): cite where the text presents them as ours; 67 is textbook (design effect).
- (Cleared 2026-12-25. In §5, four paragraphs after "k fitted on the same data": Findings 164, 170, 171, 186 (can a fitted `k` do badly, a budget as repair), 173, 174, 185 (what data can show), 187 (average level or next year's); 165 in §6; 163 beside the shrinking of the noise variances.
  *Left to the handbook's appendix "Findings"* (owner's scope): 167 to 169, 175 to 184, 188 to 190. *Judged not useful to a pricing actuary*, handbook only: 156 to 158, 162. S180: (a) the condition for a valid damped table is in §5; (b) the claim that the price can be read off the data is now "formulas that one data set can fill in"; (c) the sizes are simulation only and stay in the log. Finding 23 addendum: one clause in §8.3.)
- [ ] (2026-12-23, seen on the published page) Web version (`/paper/`): the TikZ figures (checked: Figures 1 and 4) come out as stacked labels, no drawing, and the SVGs are far too small; the PDF is fine. Likely the plasTeX imager (`paper/plastex.cfg`, dvisvgm; unverified); needs a CI run to test, TeX isn't in sessions.
- (Cleared 2026-12-23: Findings 133–137 in §5, "How wrong may k be?" and the three paragraphs after it.)
- (Cleared 2026-12-23: Findings 127–132 in §3 "Any number of cohorts" and §5 (exact price; fit against the portfolio average; whole and damped tables).)
- (Cleared 2026-12-20: Findings 92 (exact test, S179 corrections) and 119 in §3 "Restricted rules have an exact price".)
- (Cleared 2026-12-19: Finding 118 in §3 "Above one", the Parodi and Bonche mention and concordance (14).)
- (Cleared 2026-12-13: Findings 101 (S163), 108–111 in §8.3 "What the fit costs, and which fit to use" and the concordance; Rao (1971), Teunissen & Amiri-Simkooei (2008) added to the references.)
- (Cleared 2026-12-13: U6b `Kalman`, `KalmanMean`, `RatioUnits` now §8.8 "A persistent shock over many years: the Kalman form" and §8.9 "A multiplicative tariff as a change of units", both listed in the §8 intro; U1 (Henderson III as one generic estimator, in §8.3 "Estimating it" and the concordance); Findings 103, 104, also removed from the open list in §10 "Time".)
- (Cleared 2026-12-13: U6 items 1, `TotalRisk` and `CommonCov`: §8 intro now says most extensions, not all, are a new `K` and lists each subsection's part (A–G); new §8.7 "Totals over correlated cohorts, and one common covariance" (Findings 67, 56) and a concordance entry.)
- ChatGPT review (2026-12-08, `paper/reviews/2026-12-08-chatgpt-review.md`): A1–A11 and B12 done 2026-12-08 (B12 left only the non-open Poon & Lu pp. and Riegel text). Part C is the owner's decision.
- (Cleared 2026-12-07: Findings 83–90, U6, S140 in §8.4 "A triangle by cover and layer", "A standard error for every ultimate", "Ultimates as pricing data".)
- (Cleared 2026-12-06: Finding 71, in §8.5 "The pure premium" and the concordance entry "Beyond the thesis: split pricing against the totals": the product's MSE needs only the severity's second moments given the counts; product vs BS on totals as two formulas, sweep never lost, ranking needs the law of `N`.)
- (Cleared 2026-12-06: Finding 72, in §8.5 "Split pricing against the totals" and the concordance: split vs totals (best among `f(N) + g(N)T`; conjugate families; non-conjugate counterexamples), the span pricer and its closed form, S116–S121 (the span does not pay when fitted), sufficiency of `(N, Z)` and the Bayes-frequency split (`postMean_eq_postMeanNZ`, `split_le_affine_of_zeroModified`).)
- (Cleared 2026-12-06: Findings 68–70 in §6 "Fits" and the concordance entry "the variance blend"; Findings 74, 75 were already in the concordance.)
- (Cleared 2026-12-04: Bühlmann & Moriconi (2015) as the reserving precedent, in §1 item 1, §8.4 and the novelty table.)
- (Cleared 2026-12-01: §9 crop insurance subsection (S106, S107, Findings 64, 65); "What the four agree on"; Finding 65 in "Which fit to use".)
- (Cleared 2026-11-30: §9 The Wisconsin property fund, review closed: a summary paragraph "What the fund shows" and what is left open.)
- (Cleared 2026-11-30: Findings 59–61 and S103–S104, in §8.5 "Fitted layer moments", §9 and the held-out paragraph.)
- (Cleared 2026-11-30: Findings 52–54, a paragraph in §8.5 "Several quantities per cohort".)
- (Cleared 2026-11-30: Finding 55, in §9 and the concordance.)
- (Cleared 2026-11-29: Finding 51.)
- (Cleared 2026-11-28: Findings 47, 48, balance with volumes varying by year, the app's default world, clipping a held-out ẑ.)
- (Cleared 2026-11-22 for v3.0.0: plug-in MSE and unbiasedness, Finding 35 and balance, tapering
  in §8; the general target, season, factor model, its estimation, valid tables and choosing
  between fits on data in §10.4; known trend and serial correlation in §12. The items below are
  standing notes.)
- Appendix B (Notation): Bühlmann–Gisler notation checked against pp. 89–90 (Theorem 4.4)
  and 145–147 (owner's photos, 2026-11-17): all symbols match, after fixing the
  collective premium `μ_0` (was `m`; also in §3 and the handbook), `τ²` (was `a`),
  and the double hats of the homogeneous estimators. Only `κ` is unseen (the
  book writes `σ²/τ²` inside `α_i`); low priority.
- §11, §14: Bühlmann–Gisler ch. 6 is hierarchical credibility (checked,
  §6.2 p. 145: levels Ψ_g, Φ_h, Θ_i, X_ij; Bühlmann–Straub its two-level case;
  estimator bottom-up then top-down). The other references were checked
  by web search (2026-11-17, details in `studies/literature.md`): bibliographic
  details and abstracts only, not full texts.
- §10–11: when the app gets its "Unequal lengths" switch (`studies/PLAN.md` step 4), replace "(soon)" in
  the See line with the step (group levels done 2026-11-27).
- §14: the "new here" claims stand until a precedent turns up.
- §12: when the app gets a step for choosing cohorts (`studies/PLAN.md`, G5),
  add it to the See line. (The BLUP fit is in: §5 and §13 cite it, 2026-11-17.)
- Appendix A (Concept index): regenerate when sections change; the list is written by hand.
- The companion `thesis/formalized/formalized.tex` (2026-12-19; frozen) holds the corrections list and the concordance (formerly Appendix A, "Changes from the thesis"). It is not extended: new results are linked from the handbook, and Lean renames are followed by `scripts/formalized_check.py`. The paper's old "Beyond the thesis" list was dropped (it repeated the paper's own sections and their See lines).

## Order of work

1. Sections 1–6 (the thesis core), then A and C: this already replaces the
   thesis as the first thing to read.
2. Sections 7–9 (balance, estimation, moments): the parts practitioners ask
   about.
3. Sections 10–14 from the notes; B last, regenerated as sections land.
4. CI: build the paper as a searchable web page and a PDF next to the
   handbook; a `paper_check.py` like `handbook_check.py` (every Lean name
   and handbook number cited must exist and be proved). *Done 2026-11-16:*
   `/paper/` (one page, search box, `paper/search.js`) and `/paper.pdf`;
   cite with `\lean{Name}`, `\hb{res:label}{n}`, `\hbsec{sec:label}{n}`,
   `\finding{n}`, `\file{path}`, `\app{step}`. The handbook number is
   written next to its label; `paper_check.py --fix` rewrites stale numbers
   after the handbook is reordered.
5. A coverage report: proved results cited by none of handbook, paper, app,
   with an explicit "not needed" list.
6. ~~Use the paper as the arXiv preprint~~: superseded 2026-12-13; arXiv gets the
   journal article ("Publication plan" below). (README and
   `CITATION.cff` cite the paper as the primary reference since v3.0.0, 2026-11-30.)

## Publication plan (moved from the README, 2026-11-17)

1. **Citable repo** (done, v2.0.0; v3.0.0 2026-11-30 cites the paper first; v4.0.0 2026-12-19, cited by journal article 1): `CITATION.cff`; Zenodo archives each
   tagged release (concept DOI 10.5281/zenodo.24054631); GitHub topics
   `credibility-theory`, `actuarial-science`, `lean4`, `formalization`.
2. **Preprint on arXiv** (owner, 2026-12-13): the **journal article**, not this paper.
   This paper is a living document (repo navigation, See lines, new versions; cited
   through its Zenodo DOI); a journal article never changes once published, so it is
   its own frozen, self-contained file, posted to arXiv when it exists (q-fin.RM,
   cross-list math.ST or stat.AP). Checklist: `paper/ARXIV.md`. arXiv is indexed by
   Google Scholar; GitHub is not.
3. **Two audiences.** The credibility results to an actuarial journal
   (Scandinavian Actuarial Journal, ASTIN Bulletin, European Actuarial
   Journal, Variance). The formalization itself to CPP/ITP or *Annals of
   Formalized Mathematics*.
4. **General lemmas** stay in the repo: Mathlib asks for hand-written code
   and comments in contributors' own words (see `CLAUDE.md`).

## Decided (owner, 2026-11-16)

- **Source format.** LaTeX in `paper/paper.tex`, built by CI into a web page
  with search (plasTeX) and a PDF, next to the handbook.
- **Voice.** Looser than the thesis: plain words, "you", short sentences,
  examples before generality.
- **Title.** General enough to survive new theory (not tied to correlated
  cohorts or to the thesis).

## Open choices for the owner

- **Title**: chosen 2026-12-07: *Credibility for correlated data: one
  covariance matrix from pricing to reserving, checked in Lean*. Earlier
  candidates, for the record:
  - *Credibility from second moments: a guide*: names what stays fixed
    however the theory grows (only means and covariances are assumed).
  - *Credibility theory, machine-checked: a guide*: leads with the Lean
    proofs.
  - *A unified credibility framework: concepts and practice*: matches the
    handbook's "one unified framework".
