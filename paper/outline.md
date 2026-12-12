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
| Statement and proof | Lean + blueprint | cites the handbook entry, which links Lean (Lean names only in the concordance, App. A; `paper_check.py` enforces) |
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
  serif, linked to `studies/LOG.md`), never a bare "S12". Appendix D holds the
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
| A | Changes from the thesis | corrections, beyond the thesis, concordance | A | draft |
| B | Concept index | term → meaning → section | B | draft |
| C | Notation | symbols, Bühlmann–Straub translation | C | draft |
| D | The simulation studies | the simulated worlds (from §5), ledger of cited studies by trust label (generated) | new (2026-11-30) | draft |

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
| 5 | unequal lengths: `T − 2` becomes a count per pair | each overlapping pair needs a positive denominator (two shared periods suffice) | hidden hypothesis | `Model.tauHat_unbiased` (Unequal), `den_pos_of_two_le` |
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
(Results, findings or changed statements since the last paper update that
may need a paragraph.)
- Finding 102 (2026-12-12, Lean `CoreTotal`): next to the S158 sentence on totals: a fitted `K̂` affects a total's premium only through its error applied to the total's own weights (`ΔK ℓ̂_v`); the excess is bounded by that vector's `K⁻¹`-norm, exactly when computed on the fitted weights, only to first order on the true ones.
- S158 (2026-12-10, review lead L2): where the paper contrasts rates with totals (Abstract/§1, risk of totals), one sentence: a structured `K̂` (one-parameter distance decay) is worth about twice as much on the premium of a total as on a cohort's and mainly shows as a calibrated total risk (diagonal BS states it 3–7 times too low where shocks are same-sign); the realized error of next year's total improves ≤ 7%; random-sign factors cancel in the sum.
- Finding 101 (i) (2026-12-10, Lean): a sentence where the adjusted group credibility appears: the ratio `Ẑ_G` has no mean under normal noise for a fixed cut (`E Ẑ_G = −∞`), so only its truncation at `0` is a usable estimator; truncated, it is biased up by ≈ 0.15 at the null and down away from it.
- Finding 101 (2026-12-10, Lean): where the paper mentions the selection-adjusted group credibility, add that with `df` known the adjusted between sum of squares is unbiased for any noise law (`integral_cutGain_sub_df`, concordance), while `Ẑ_G` itself is not.
- Finding 91 (vi) (2026-12-09, S152): §8.4 "Ultimates as pricing data": a pooled pattern's cost in a next-year price is the cohort means' own covariance, about 3.5× the reserving parameter error under the chain-ladder mean (paid example); a sentence with (v)'s, `\study{152}` if cited.
- Finding 91 (v) (2026-12-09, S151): §8.4 "Ultimates as pricing data": the spurious shock from a pooled pattern has the sign of the triangle's dependence: positive under additive increments, negative under the chain-ladder mean (lognormal / Mack); the prediction error's factor is the same in both. A sentence, and `\study{151}` if cited.
- Reserving-error literature (2026-12-09, `studies/literature.md` §10bl): one paragraph in §8.4 "A standard error for every ultimate" if wanted: Mack's first-order estimation error vs the exact-product form of Buchwalder et al. / Murphy; the squares of consecutive chain-ladder factors are negatively correlated (Mack–Quarg–Braun 2006), so the product form overstates; Gisler (2006) shows the gap is the reference class of the average (over triangles given the data, or over true factors given the triangle). Also the one-year (claims development result) vs full run-off view (Merz–Wüthrich 2008). Citations only, no new result; the owner decides whether the paper needs it.
- ChatGPT review (2026-12-08, `paper/reviews/2026-12-08-chatgpt-review.md`): A1–A11 and B12 done 2026-12-08 (B12 left only the non-open Poon & Lu pp. and Riegel text). Part C is the owner's decision.
- (Cleared 2026-12-07: Findings 83–90, U6, S140 in §8.4 "A triangle by cover and layer", "A standard error for every ultimate", "Ultimates as pricing data".)
- (Cleared 2026-12-06: Finding 71, in §8.5 "The pure premium" and the concordance entry "Beyond the thesis: split pricing against the totals": the product's MSE needs only the severity's second moments given the counts; product vs BS on totals as two formulas, sweep never lost, ranking needs the law of `N`.)
- (Cleared 2026-12-06: Finding 72, in §8.5 "Split pricing against the totals" and the concordance: split vs totals (best among `f(N) + g(N)T`; conjugate families; non-conjugate counterexamples), the span pricer and its closed form, S116–S121 (the span does not pay when fitted), sufficiency of `(N, Z)` and the Bayes-frequency split (`postMean_eq_postMeanNZ`, `split_le_affine_of_zeroModified`).)
- (Cleared 2026-12-06: Findings 68–70 in §6 "Fits" and the concordance entry "the variance blend"; Findings 74, 75 were already in the concordance.)
- (Cleared 2026-12-04: Bühlmann & Moriconi (2015) as the reserving precedent, in §1 item 1, §8.4 and the novelty table.)
- Finding 69 / S115: a level-dependent variance (`σⱼ² = f(μⱼ)`) leaves BS's weights the best linear ones (only `E σⱼ²`
  enters), also across classes (GLS collective and BS blend stay optimal; `LevelNoisePortfolio`; other classes' individual cells add only noise, `bs_blend_optimal_cells_of_levelNoise`); the variance is a signal about the level, not a noise weight. Variance-credibility section; concordance.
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
- Appendix C: Bühlmann–Gisler notation checked against pp. 89–90 (Theorem 4.4)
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
- B: regenerate when sections change; the list is written by hand.
- Appendix A: the concordance lists the Lean names at drafting time
  (2026-11-16); add new thesis-facing theorems there as they come.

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
6. Use the paper as the arXiv preprint ("Publication plan" below). (README and
   `CITATION.cff` cite the paper as the primary reference since v3.0.0, 2026-11-30.)

## Publication plan (moved from the README, 2026-11-17)

1. **Citable repo** (done, v2.0.0; v3.0.0 2026-11-30 cites the paper first): `CITATION.cff`; Zenodo archives each
   tagged release (concept DOI 10.5281/zenodo.24054631); GitHub topics
   `credibility-theory`, `actuarial-science`, `lean4`, `formalization`.
2. **Preprint on arXiv**: this paper (q-fin.RM, cross-list stat.AP or
   math.ST), stating that every result is machine-checked and linking the
   repo. arXiv is indexed by Google Scholar; GitHub is not.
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
