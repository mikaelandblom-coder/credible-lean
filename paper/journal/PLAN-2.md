> Superseded 2026-12-22: article 2 has a new lead and title (`SERIES.md`, `a2/CHANGELOG.md`). The estimators planned here are in `next/estimators-and-repair.tex`.

# Article 2: plan (for the owner to approve)

Draft of 2026-12-20 (Default chat, docs only). Mirrors `PLAN.md` (article 1). Inputs: `SERIES.md` (row 2,
"Lessons from feedback"), `paper/reviews/2026-12-16-owner-article-review.md` (the Findings "for article 2"),
`paper/paper.tex` §5 "Estimating the parameters" and §7 "Beyond second moments", the blueprint chapters
06, 09, 10, 12, 20 and the Lean files named below. Source to be: `paper/journal/a2/article.tex`
(`scripts/journal_new.py 2 fitting "..."`). Rules of article 1 apply (self-contained, journal voice, the
paper's notation, hand proofs, Lean concordance in `concordance.md`, builds alone).

## Title

*Bühlmann–Straub credibility with correlated cohorts: unbiased estimators, repair and the price of fitting*
(`SERIES.md`). Article 1's frozen conclusion (`article.tex` line 1480) promises exactly three things:
unbiased estimators for unequal histories, a repaired plug-in, the exact excess error of fitting. The plan
delivers those three and nothing else is promised.

## Claim

Article 1 treats `K` as known. Here `K` is fitted from the data. We show (i) the noise covariances and `τ²`
have unbiased estimators for any distribution, for unequal histories, **under both noise models**
(fixed correlation `ρᵢⱼ`, called (M2), and a common period shock, Finding 23), with exact conditions on
when they exist; (ii) the plug-in `K̂` built from them is not usable as it stands, and a short repair
(truncate, damp, or one pooled correlation) makes it positive definite, with an exact rule for the damping
constant; (iii) the error of the fitted rule splits exactly, for every distribution with four moments, into
the known-parameter error, the price of estimating, and a cross term; the cross term is zero under joint
normality, has the sign of the excess kurtosis in the Bühlmann–Straub case, and in general depends on the
fit, not only on the model. The known-parameter error formulas of article 1 understate the fitted error
(by 13–50 % in the study), and the price is computable from one data set.

## Decisions to fix in the plan (lessons applied)

1. **Which noise model.** The estimators are stated for both. §2 introduces `K = Σ + τ²I` with the noise
   table `Σ` of the cohort estimates, and (M2) and the shock model as two ways to give `Σ` a form.
   Under (M2): pair cross-product estimators with the per-pair count (`Unequal`). Under the shock model:
   `Ĉ`, `ŝ²`, `τ̂²`, `K̂` (`Shock.lean`). Result differing between the models is said so each time. The
   shock model needs volume variation to separate `C_jj` from `s_j²` (`not_unbiased_s2_of_const`).
   **Checked (2026-12-22): `K̂` needs only the combination** `Σ_jj = (Σ_t a_jt²)C_jj +
   s_j²Σ_t a_jt²/w_jt`, and constant volumes identify it: `(Σ_t a_jt²)·Σ_t r_jt²/Σ_t d_jjt` is
   unbiased (`Shock.errVar_unbiasedMean_of_const`), so `T ≥ 2` is enough, as under (M2).
   With varying volumes use the two weightings (three periods under exposure weights,
   `rem:Shock_two_periods`), or any one weighting matching both coefficients of `Σ_jj`
   (`Shock.errVar_unbiasedMean`). So the article states no stronger requirement for constant
   volumes. The one gap: with two periods, exposure weights and *unequal* volumes a cohort's own residuals identify neither
   (hand derivation, not in Lean: one residual square `∝ 2C_jj + s_j²(1/w_1 + 1/w_2)`, not
   proportional to `Σ_jj`; period weights `1/2` do identify it). Contrasts with another cohort seen in both
   periods do identify them (`studies/runs/article2-check.py`).
   The shock-model estimators are in the main text (owner, 2026-12-22).
   No sentence of the form "a large cohort does X" unless it holds under both models.
2. **True or fitted parameters.** Every cost in the article names whether parameters are true or fitted,
   and which rule is the reference (Findings 49, 50). The reference for "price of fitting" is the same rule
   with true parameters.
3. **Best vs simple.** Where the exact result is for the BLUP and the recommendation is the blend (or the
   blend plus shift), both are stated.
4. **Words once.** "Price", "excess error": defined in the introduction, with the square-root and
   data-equivalent readings of `paper/reviews/2026-12-16-owner-article-review.md` follow-up 2.
5. **Numbers from a script.** Every printed number is reproduced by `studies/runs/article2-numbers.js`
   (to be written, as `article3-numbers.js` for article 3).
6. **Independent check.** The owner's follow-up in the review file (simulate from raw period data,
   non-normal noise, under (M2) and under a common shock) is made for this article: a study before the
   statements are frozen, checking the unbiasedness, the repair, and the decomposition with the cross term.
   Planned in `studies/PLAN.md`; the article cites its S-number only as "a simulation (Appendix)".

## Outline (pages approximate)

| § | Section | Content (paper section → article) | Proofs | pp. |
|---|---------|-----------------------------------|--------|-----|
| 1 | Introduction | Why fitting is the practitioner's problem; the three contributions in words; price and excess error defined once; relation to article 1 and the paper; the three Findings-driven warnings (see §6) | – | 2.5 |
| 2 | Data, `K` and two noise models | Unequal histories (cohort `j` observed in periods `T_j`); `K = Σ + τ²I`; (M2) and the common shock, side by side; what each says about volume; the note that no group levels are assumed (Finding 13 excluded) | – | 2 |
| 3 | Unbiased estimators | Pair estimators with the per-pair count; `τ̂²`; `K̂`; conditions (`T ≥ 2`, `J ≥ 2`, the per-pair denominator, `∑ x² ≠ 1`); the classical `τ̂²` as the special case (`1/J` for `1/T`, Finding 7); the shock model's `Ĉ`, `ŝ²`, `τ̂²`, `K̂`; constant volumes cannot separate shock from process noise, but `K̂` does not need them apart; proofs from one core statement (quadratic form unbiased at the level of `K`) | main text, short | 4 |
| 4 | From estimates to a usable `K̂` | Why unbiased is not enough (`τ̂² < 0`, indefinite table); truncate; damp (`K̂ ≻ 0` iff the table is PSD); exact optimal damping constant `θ = signal/(signal + noise)`; damping has a proved worst case between none and ignoring correlation (article 1, Prop. 4.9); `b̂ = e_j` caveat | main text and App. A | 3 |
| 5 | A fit with no hand-set constant | One correlation for all pairs, `K̂ ≻ 0` for `ρ̂ ∈ [0,1)`; the pooled `ρ̂` unbiased when true `σ_j` used; what is **not** proved (credibility-weighted `σ̃_j`, `ρ̂` biased up, Finding 48); why one correlation and not one covariance (Finding 56); misstated noise variance costs asymmetrically (Finding 95); the year-effect remark (Finding 64) | main text | 2.5 |
| 6 | The exact excess error of fitting | **Thm F**: `E(d̂ᵀx − Y)² = mse(d) + E B² + 2E[AB]` for every distribution; **Prop G**: joint normality and a fit that is unbiased and translation invariant give `E[AB] = 0`, so fitting can only cost; moment matching to order four is not enough (Finding 115); symmetric noise gives an unbiased plug-in; **Thm H**: first-order price of Bühlmann–Straub fitting in the balanced case, `(2/J)(T/(T−1))(1−z)/z` without excess kurtosis, and with kurtosis terms; the cross term flips the sign (Findings 37–39); **Thm I** (general): for `K` linear in its parameters fitted by Henderson III / MINQUE, `Cov(θ̂)` and `2E[AB]` in closed form; the cross term depends on the fit (Findings 108–110); the shock model's plug-in cross term (Finding 94); a zero correlation fitted costs `1/(JT−1)` of the price (Finding 57); the plug-in BLUP can lose to the plug-in blend (Finding 45) | App. A | 5 |
| 7 | Reading the price | The data-equivalent and root-MSE yardsticks; gain against price decided from one data set; worked example from `article2-numbers.js` (one noise model each: (M2) and a shock) | numbers | 1.5 |
| 8 | Conclusion | What changes in practice; what is not covered (skewed claims and balance, groups, immature years, level-dependent noise) and where it lives | – | 1 |
| – | Statement on the use of AI | As article 1, updated for the owner's statement check of this article | – | 0.5 |
| A | Proofs | Of §§3, 4, 6 from the blueprint; the cross-term proofs are long: sketch plus Lean reference | – | 3 |
| – | References | About 20, from `paper/references.tex`: Poon and Lu, Kackar and Harville, Prasad and Rao, Henderson, Rao (MINQUE), Ledoit and Wolf, Furrer–Genton–Nychka, Bühlmann–Gisler | – | 1 |

Total about 26 pages with appendix; the Lean concordance goes to `concordance.md` as for article 1.

**Trim candidates, in the order to cut:** (1) the year-effect and group remarks in §5; (2) the shock-model
plug-in cross term in §6 (Finding 94, partly numerical); (3) Thm I's Henderson/MINQUE generality (keep the
statement of the dependence on the fit, drop the closed form); (4) tapering (not in the outline at all);
(5) the worked example's second model.

## Results and their sources

Every Lean name below was grepped in `Credibility/` on 2026-12-20 (not rebuilt: Default environment, no
Lean). `scripts/handbook_check.py`-style verification of the blueprint ↔ Lean link is for the drafting chat.

| Article | Blueprint (informal proof) | Lean | Thesis / paper |
|---------|---------------------------|------|----------------|
| Thm 3.1 unbiased pair estimators, `τ̂²`, `K̂`, unequal histories (M2) | 09-unequal `thm:U_unbiased` | `Unequal.sigRhoHat_unbiasedMean`, `Unequal.tauHat_unbiasedMean`, `Unequal.KHat_unbiasedMean` (`Fitting/UnequalEstimation.lean`) | thesis §2.8; paper §5 |
| Classical `τ̂²` and the thesis typo | 06-estimation `thm:bs_tauHat_general`, `cor:bs_tauHat` | `Model.tauHatBS_unbiased`, `Model.tauHatBS_unbiased_general` (`Fitting/Estimation.lean`) | thesis eq. (13) |
| Shock model estimators | 12-shock `thm:Shock_unbiased`, `thm:Shock_tauHat` | `Shock.crossHat_unbiasedMean`, `Shock.s2Hat_unbiasedMean`, `Shock.CHat_unbiasedMean`, `Shock.tauHat_unbiasedMean`, `Shock.KHat_unbiasedMean`, `Shock.errVar_unbiasedMean_of_const`, `Shock.pooledShock_unbiasedMean` (`Models/Shock.lean`) | Finding 23 |
| Constant volumes cannot separate shock from process noise | 12-shock `thm:Shock_not_unbiased`, `rem:Shock_two_periods` | `Shock.not_unbiased_s2_of_const` | Finding 23 |
| Damping and `K̂ ≻ 0` | 06-estimation (damping) | `posDef_shrinkOffDiag` (`Fitting/OffDiagonal.lean`), `Unequal.dampedK_posDef` (`Models/Unequal.lean`) | thesis §2.8 (new in article 1 as Prop. 8.2) |
| Optimal damping constant | `Fitting/Damping.lean` | `Damping.bestTheta_optimal`, `Damping.safe_iff`, `Damping.posDef_shrinkOffDiag_bestTheta` | handbook `res:bestTheta` |
| One common covariance or correlation | 09-unequal `thm:U_pooled`; 06 `cor:pooled` | `Unequal.rhoPooled_unbiasedMean`, `Unequal.commonCovHat_unbiasedMean`, `Unequal.tauHatCommon_unbiasedMean` | Findings 48, 56 |
| Thm F error split | 10-moments (plug-in) | `Core.Target.integral_sq_plugIn` (`Price/PlugIn.lean`) | Kackar–Harville 1984 |
| Prop G normal / symmetric | 10-moments | `Core.Target.plugIn_mse_of_normal` (`Distribution/PlugInNormal.lean`), `Core.Target.plugIn_unbiased_of_symmetric`, `Core.Target.blup_plugIn_unbiased_of_symmetric` (`Distribution/PlugInSymmetric.lean`) | Finding 115 for the counterexamples (not in Lean as a theorem; check) |
| Thm H BS price, cross term | 20-cumulants `thm:bsPrice`, `thm:corrPrice` | `Cumulants.bsPrice_of_balanced`, `Cumulants.bsPrice_of_balanced_cumulants`, `Cumulants.crossTerm_of_balanced_cumulants`, `Cumulants.crossTerm_bs_pos_example`, `Cumulants.corrPrice_of_balanced` (`Price/`) | Findings 37–39, 57 |
| Thm I Henderson / MINQUE, cross term depends on the fit | 06-estimation `thm:core_henderson_unbiased`, `thm:crossTerm_henderson`, `thm:crossTerm_fit` | `Cumulants.covariance_henderson`, `Cumulants.crossTerm_henderson` (`Fitting/HendersonMoments.lean`), `Core.Target.crossTerm_fit_eq` (`Fitting/CrossTermFit.lean`) | Findings 108–110 |
| Shock plug-in cross term | 06-estimation `thm:ys_crossTerm` | `YearShock.crossTerm_yearShock` (`Fitting/YearShockCrossTerm.lean`) | Finding 94, 109 |
| Plug-in BLUP vs plug-in blend | 10-moments | `Core.blupWeight_sub_eq`, `Core.blendWeight_sub_eq` | Finding 45 (cited from article 1's concordance) |

Unverified or not in Lean (say so in the article): Thm H's first-order statement is the *first order*
price (the Lean statement is the exact moments, the expansion is the paper's); the heavy-tail sign
statements are proved only for balanced volumes; Findings 40 and 58 are numerical.

## Findings in scope, each used or excluded

The candidates named by the owner's review (13, 35, 37–40, 45, 46, 57, 58, 64, 94, 95, 108–110, 23),
plus the others found in §5 and §7 of the paper that bear on estimators and fitting.

| Finding | Claim (short) | Status | Where / why |
|---|---|---|---|
| 7 | Estimators need `T ≥ 2`, `J ≥ 2`; thesis typo `1/T` for `1/J` | **used** | §3, conditions and the classical case |
| 13 | `τ̂²` with group levels is biased by within-group pairs | **excluded** | Group levels are an extension (article 4); one sentence in §2 says none are assumed |
| 23 | A common shock does not shrink with volume | **used** | §2, §3: the second noise model; estimators for both |
| 35 | Skewed claims: estimated variances under-price; balance removes it | **trimmed to a pointer** | The exact bias `Σ cov(weight, estimate)` is a different topic than excess error; §8 says it is left out and where it lives (paper §5). First thing to restore if the owner wants it |
| 37 | Cohort spread uncorrelated with pooled noise only under three conditions | **used** | §6, Thm H's hypotheses |
| 38 | Estimating the noise variance flips the sign of its kurtosis term | **used** | §6, Thm H |
| 39 | Heavy-tailed noise can raise BS's plug-in MSE (volume in one year) | **used** | §6, the exception to 38 |
| 40 | Level part of the cross term has no sign for the BLUP | **used, labelled numerical** | §6, one sentence |
| 45 | On fitted `K̂` the plug-in BLUP can lose to the plug-in blend | **used** | §6, as a remark pointing to article 1's paragraph; neither ordering holds |
| 46 | Balancing swaps the fit's portfolio level for the target's | **excluded** | Balance belongs with the skewed-claim topic (see 35) |
| 47 | The app's `W_j` underestimates `Var σ̂_j²`; correcting it worsens the rates | **excluded** | An internal choice of the app's variance fit; paper §5 |
| 48 | corrBS's `ρ̂` is biased up by `σ̃_j²`; fixing it changes nothing | **used** | §5, what is not proved |
| 49 | Fitted BS on correlated cohorts: `τ̂²` biased; two cohorts still ≤ `1/(1−ρ²)` | **used** | §2 and §6: fitted against true parameters; the reference for every cost |
| 50 | Equal noise covariances: fitted BS under-weights own data | **used** | §6, with 49 |
| 51 | Volume-based variance credibility caps `ζ_j` at `(T_j−1)/(T_j+1)` | **excluded** | App fit detail; one clause in §5 at most |
| 56 | One common covariance needs nearly equal volumes | **used** | §5, why one correlation |
| 57 | A zero correlation costs `1/(JT−1)` of BS's price (equal volumes) | **used** | §6, a corollary of Thm H |
| 58 | With a volume spread that share can be 9–15 times larger | **used, labelled numerical** | §6, with 57 |
| 64 | Removing a year effect forces `ρ̂ ≈ −1/(J−1)` | **used** | §5, one remark (a fitted `ρ̂` is not market correlation once a year effect is removed) |
| 91 | A pooled development pattern reads as correlation | **excluded** | Immature years belong to article 3 (`a3`) |
| 94 | In-sample shock cancellation is false for equal volumes; the plug-in cross term is negative for every damping | **used (partly numerical)** | §6, the shock model's cross term; cut second if length bites |
| 95 | Misstating the noise variance costs the rates asymmetrically | **used** | §5, one remark |
| 105 | Errors are averages over cohorts | **used** | §1/§7, the "how to read a cost" caution |
| 108 | Henderson / MINQUE `Cov(θ̂)` for any data with four moments | **used** | §6, Thm I |
| 109 | The plug-in's first-order cross term for `K` linear in its parameters | **used** | §6, Thm I |
| 110 | The cross term depends on the fit, not only on the model | **used** | §6, Thm I, the main message of the section |
| 115 | Moments to order four do not give normality; counterexamples | **used** | §6, Prop G's caution ("normal" means the whole law) |
| 116 | Zero-heavy cohorts: per-cohort variances read level as noise | **excluded** | Level-dependent noise is outside the model; a scope sentence in §8 |
| 117 | A variance growing with the level biases the portfolio level | **excluded** | Same; scope sentence in §8 |

Not on the owner's list but in `paper.tex` §5 and §7: S18, S21, S9, S57, S101 (studies) are evidence only;
printed numbers come from `article2-numbers.js`. Findings 1–22, 24–34, 41–44 etc. are other model parts
(out of scope, as in the review's list).

## What stays out

Skewed claims and the balance of estimated weights (Findings 35, 46: a separate short article or a section
of article 4); tapering and the choice of damping by cross-validation; the app's variance-credibility fit
beyond one paragraph; groups, crossed levels, monthly factor (article 4); immature years (article 3);
jackknife and SURE estimates of the fitted error (one sentence); the four public data sets (article 5).

## Open questions for the owner

1. *Decided (owner, 2026-12-22):* the shock-model estimators are in the main text (§3).
2. **Is skewed claims (Findings 35, 46) in or out?** The plan says out (a pointer). It is the most
   practical topic omitted: right-skewed claims under-price with per-cohort variances.
   **Decided (owner, 2026-12-22): out, with a pointer.**
3. **Thm I (Henderson/MINQUE) in the article or only the statement that the cross term depends on the fit?**
   The closed form is long and mostly the paper's. The plan keeps the statement and cites the paper.
4. **Before drafting: the independent simulation** (owner's follow-up in the review file) as a study.
   Needs a Sonnet chat in Default: simulate raw cells, non-normal noise, both models, compare with the
   formulas.

## Steps

1. Plan (this file): owner approves or edits.
2. Study: raw-data simulation under (M2) and a common shock (Sonnet, Default); `article2-numbers.js`. **Done: S180.**
3. *Done 2026-12-22.* `K̂` needs only `Σ_jj` (decision 1). `Shock.tauHat_unbiasedMean` and
   `Shock.KHat_unbiasedMean` now take any entrywise unbiased `Σ̂`; added
   `Shock.errVar_unbiasedMean`, `Shock.errVar_unbiasedMean_of_const` (blueprint
   `thm:Shock_errVar`). The pooled estimator was missing:
   `Shock.pooledShock_unbiasedMean` (`thm:Shock_pooled`), `C_ij = c m_ij` for `i ≠ j` with known
   `m` (`m = 1` one covariance, `m_ij = σ_iσ_j` one correlation with given shock SDs; with
   unknown shock SDs nothing is claimed). Positive definiteness of a truncated pooled fit needs
   no new lemma: it is `Shock.K_posDef` at fitted `(C̃, s̃², τ̃²)` with `C̃ ⪰ 0`, `s̃² > 0`,
   `τ̃² > 0`.
4. *Done 2026-12-22.* `scripts/journal_new.py 2 fitting "..."`; §§2–5 drafted in `a2/article.tex`, concordance rows in
   `a2/concordance.md`. Left as stubs: abstract, §1, §§6–8, AI statement, appendix. Proofs of §§3–5 are in the
   text. Corrections to this plan found in drafting: `K̂^θ ≻ 0` is stated by `θR̂ + (1−θ)I ≻ 0` (PSD `R̂` is
   only sufficient; S180); hand-only, not in Lean: that condition, the shock estimators with unequal histories, the
   two-period gap. For step 6: verify the Schäfer–Strimmer and Ledoit–Wolf references; §4 cites article 1's
   Proposition 4.9 proof for the damped bound.
5. *Done 2026-12-22.* §6 and Appendix A drafted; numbers from `studies/runs/article2-price.py` (S200), S180, S165
   and the `zero-corr-unequal` runs. Corrections to this plan found in drafting: (i) the split needs two moments
   and `E B² < ∞`, not four; (ii) joint normality gives `E[AB] = 0` only for the best rule on **all the data the
   fit reads** (the cells); for the rule on cohort means Theorem 6.2(c) gives the condition (Finding 126);
   (iii) new: the exact balanced Bühlmann–Straub price for normal data (Theorem 6.10, Finding 127); (iv) "price of
   fitting" = excess error = `E B² + 2E[AB]`, and `E B²` alone is "the estimation term"; (v) not used: Finding 39's
   +19 % / +7.5 % (no script reproduces it) and the 13–50 % of the paper (S18). For step 6: use the terms of (iv) in
   §§1 and 7; the shock proposition and the any-volumes formula are the first to cut if the article is too long.
6. *Drafted 2026-12-22:* abstract, §§1, 7, 8, AI statement, concordance and a read-through; 24 pages, no trimming needed.
   §7 adds one hand result (balanced, normal: the fitted rate beats the portfolio average iff `P(1−z) < (1−1/J)z`,
   Finding 127); its numbers are in `studies/runs/article2-reading.py`. References checked against OpenAlex
   (Schäfer–Strimmer, Ledoit–Wolf, Henderson, Efron–Morris); Ledoit–Wolf's *Honey* shrinks towards constant
   correlation, corrected in §4. Both targets were then checked in the authors' free PDFs
   (Schäfer–Strimmer's target D leaves the variances and shrinks the covariances to zero).
   *Statement check done 2026-12-22* by an AI (Opus), at the owner's request instead of the owner: `a2/statement-check.md`; eleven
   corrections, two of them false sentences (§3.2 identification, §6.5 "more data"); no Lean statement contradicts the article.
   *Revised 2026-12-22:* new lead and cuts, see `SERIES.md` "Article 2: what lifts it over the gate"; result numbers above are the old ones.
   *Remaining:* external review (then add the AI-review bullet to the statement); post on
   SSRN (`SSRN.md`), after filling article 1's SSRN DOI in the references.
