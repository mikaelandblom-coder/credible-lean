# Lean concordance for the journal article

Companion to `paper/journal/article.tex` (*Bühlmann–Straub credibility with correlated
cohorts: factor, efficiency and balance*), version 1 and the changes listed in
`paper/journal/CHANGELOG.md`. It moved here from the article's Appendix A (owner, 2026-12-15)
and lists, for each numbered result of the article's Sections 2–8, the Lean declarations that
prove it. The numbers are the article's own (Section.item), which the article's build assigns;
they were computed by hand from the source on 2026-12-15, so check them against a PDF.

- All names lie in the namespace `Credibility` (omitted), in the repository
  <https://github.com/mikaelandblom-coder/credible-lean>. Lean 4 with Mathlib; the exact
  versions are in the cited release (Zenodo concept DOI 10.5281/zenodo.24054631, release
  `v4.0.0`).
- The continuous-integration build checks that every theorem of the table is free of unfinished
  proofs and of axioms beyond the standard three (`propext`, `Classical.choice`, `Quot.sound`).
- The names were compared with the repository's proof ledger (its blueprint) and checked to exist
  as completed declarations on 13 December 2026 (those added later, on 14 December).
- That a Lean statement says what the article's wording says was compared by AI reviewers (the
  assistant that wrote the article; a second pass by Claude Opus on 13 December 2026; a pass over
  the later additions by Claude Sonnet on 14 December, which found parts of statements that no
  declaration then covered, such as equality cases and the converse of Corollary 7.5; these have
  since been added and are listed below). It has not been checked by the author (see the article's
  statement on the use of AI).
- The Lean statements are often more general than the article's (a matrix `K` with the properties
  used, any target covariances `ℓ`, any weights). `Core` is the layer that needs only a positive
  definite matrix `K`; `Model` and `Unequal` are the models that supply it.
- Not in Lean: remarks and examples (their numbers were recomputed from the formulas).

## Section 2: the model

| Result | Lean declaration(s) |
|---|---|
| Proposition 2.2, $K = L + N$, $K \succ 0$ | for any weights summing to one: `Model.Kw_eq_errCovW` ($K = N + \tau^2 I$), `Model.Kw_apply`, `Model.errCovW_posSemidef` ($N \succeq 0$), `Model.Kw_sub_posSemidef` ($K \succeq \tau^2 I$), `Model.Kw_posDef`; for the inverse-variance weights `Model.K_apply`, `Model.K_posDef`, and for histories of different length `Unequal.K_apply`, `Unequal.K_posDef`. $\cov(\hmu_i,\mu_j)=\tau^2\delta_{ij}$ for any weights is `Unequal.Noise.cov_cohortLin_trueMean` |

## Section 3: weights

| Result | Lean declaration(s) |
|---|---|
| Lemma 3.1 (inverse-variance weights) | `invVarWeight_optimal`, `invVarWeight_value`, `invVarWeight_unique` (equality only for $d = a$), `invVarWeight_excess` (the identity in the proof) |
| Theorem 3.2 (GLS weights) | `glsWeight_optimal`, `glsWeight_value`, `sum_glsWeight`, `mulVec_glsWeight` ($Kb = s^2\one$), `glsWeight_excess` ($d^\top Kd = s^2 + (d-b)^\top K(d-b)$), `glsWeight_unique` (equality only for $d = b$) |

## Section 4: the best factor

| Result | Lean declaration(s) |
|---|---|
| Lemma 4.1 (vertex form) | `BlendMoments.variance_blend_sub` ($E(z) = \Var(zA + (1-z)B - Y)$ is the error variance $errVar$ of six moments, for random variables with any means), `BlendMoments.errVar_eq` (its vertex form), `BlendMoments.errVar_bestZ` ($E(z^*) = E(0) - g z^{*2}$), `BlendMoments.bestZ_optimal`, `BlendMoments.bestZ_unique`, `variance_blend_sub_of_variance_sub_eq_zero`, `BlendMoments.errVar_eq_of_gap_eq_zero` (the case $g = 0$, for random variables) |
| Theorem 4.2 (the best factor) | `Core.gap_eq`, `Core.bestZ_eq`, `Core.quadForm_single_sub_glsWeight` ($g_j = (e_j - b)^\top K(e_j - b)$), `Core.gap_nonneg`, `Core.gap_eq_zero_iff` ($g_j = 0 \Leftrightarrow b = e_j$), `Core.errVar_bestZ_eq` (the error at $z_j$, via `BlendMoments.errVar_bestZ`); the optimality of $z_j$ is `BlendMoments.bestZ_optimal` and `BlendMoments.bestZ_unique`; (iii) `Core.portEst_of_glsWeight_eq_single`, `Core.blend_of_glsWeight_eq_single` |
| Proposition 4.4 (correlated levels) | `Core.levelMoments_gap_eq` ($g_j = K_{jj} - s^2$), `Core.levelMoments_bestZ_eq` ($z_j$ for a level covariance $L$; the theorem is the case $L = \tau^2I$, `Core.moments_eq_levelMoments`), `Core.quadForm_single_sub_glsWeight` ($g_j = (e_j - b)^\top K(e_j - b)$), `BlendMoments.errVar_bestZ` (the error at $z_j$), `BlendMoments.bestZ_optimal`, `BlendMoments.bestZ_unique` |
| Corollary 4.5, no correlation | `Core.Kinv_one_of_diag`, `Core.b_of_diag`, `Core.bestZ_of_diag` |
| Corollary 4.5, equal covariances | `Core.b_eq_of_equalCov`, `Core.bestZ_of_equalCov`, `Core.glsWeight_ne_single_of_equalCov` ($J ≥ 2 \Rightarrow b \ne e_j$), `Core.invTotal_inv_of_equalCov` (the formula for $s^2$) |
| Corollary 4.5, two cohorts | `TwoCohorts.gls_two`, `TwoCohorts.z1_eq`, `TwoCohorts.bestZ_eq`, `TwoCohorts.b1_eq_z` |
| Proposition 4.7 (three cohorts) | `Core.exists_shift_of_b_eq_z`, `Core.equalCov_of_b_eq_z` |
| Lemma 4.8 (BLUP) | `Core.blupWeight_optimal`, `Core.sum_blupWeight`, `Core.mulVec_blupWeight`, `Core.predMse_eq_blupWeight_add` (the Pythagorean identity of the lemma) |
| Proposition 4.9 (cost of ignoring correlation) | (a) `Core.linMse_ignoreCorr_le_two_sided` (the factor $(\lambda_{\max}+\lambda_{\min})^2/(4\lambda_{\min}\lambda_{\max})$, with $\lambda_{\min} = 1-\delta_-$ and $\lambda_{\max} = 1+\delta_+$ given as quadratic-form bounds on the noise correlation, equivalent to the eigenvalues by Rayleigh), `Core.linMse_blupWeight_working_le` with `Core.wielandt_aux` (the Wielandt step of the proof, stated for the two directions used there), and `Core.linMse_ignoreCorr_le` for the factor $1/(1-\delta^2)$; (b) `Core.linMse_noiseWorking_stated`, `Core.linMse_ignoreCorr_stated_two_sided`; (c) `Core.linMse_ignoreCorr_le_two_cohorts` (the case $J = 2$ of `Core.linMse_ignoreCorr_le_of_offDiag`: the factor is $1/(1-r^2)$) |

## Section 5: when the factor leaves $[0,1]$

| Result | Lean declaration(s) |
|---|---|
| Theorem 5.1 (two cohorts) | (i) `TwoCohorts.D_pos`, `TwoCohorts.gls_two`; (ii) `TwoCohorts.z1_eq`; also `TwoCohorts.b1_eq_one_iff` ($b = e_1 \Leftrightarrow \rho = \rho^*$), `TwoCohorts.s2_eq`, `TwoCohorts.s2_le`, `TwoCohorts.s2_eq_iff`; (iii) `TwoCohorts.z1_mem_Ioc_iff`, `TwoCohorts.z1_gt_one_iff`, `TwoCohorts.z1_neg_iff`; (iv) `TwoCohorts.singularity_reachable_iff`. The Lean statements hold on $\|\rho\| ≤ 1$, as in the article (where needed; (iii) needs $\rho ≤ 1$ only) |
| Proposition 5.3 (own-data weight through the singularity) | `TwoCohorts.bestZ_mul_one_sub_b1` ($z_1(1-b_1) = \tau^2/D$; the formulas for $c_1$ and $c_1 > 1$: `TwoCohorts.blendWeight_eq`, `TwoCohorts.one_lt_blendWeight_iff`). The last sentence: `TwoCohorts.blupWeight_eq` (the BLUP weights $(c_1, 1 - c_1)$ for all $\|\rho\| ≤ 1$, $\rho^*$ included), `TwoCohorts.blendWeight_bestZ_eq_blupWeight` (the best blend is the BLUP for $\rho \ne \rho^*$), `TwoCohorts.not_exists_blendWeight_eq_blupWeight` (no blend is at $\rho^*$), and the limit, `TwoCohorts.tendsto_blendWeight_bestZ` |
| Definition 5.4, Theorem 5.5 (own-data weight) | `Core.abs_bestZ_mul_norm_le`, `Core.abs_bestZ_mul_one_sub_le`, and with eigenvalues `Core.abs_bestZ_mul_norm_le_eigenvalues`, `Core.abs_bestZ_mul_one_sub_le_eigenvalues`; the lower bound $c_j ≥ b_j$ is `Core.bestZ_mul_one_sub_nonneg` (from `Core.bestZ_eq` and `Core.gap_nonneg`) |
| Example 5.6 | numerical; no declaration |
| Proposition 5.7 (clipping) | `BlendMoments.errVar_clipZ_le_iff`, `BlendMoments.errVar_clipZ_bestZ`, `BlendMoments.errVar_clipZ_le`; the last sentence (a factor in $(1,2z_j-1)$) is `BlendMoments.errVar_lt_errVar_clipZ_of_one_lt`, and for $z_j<0$ `BlendMoments.errVar_lt_errVar_clipZ_of_lt_zero`. **Correction (2027-01-02):** this is for a fixed factor and known portfolio weights; the introduction and conclusion of version 1 say "an estimated factor", which the proposition does not cover. In the example after it (weights $b \ge 0$), $K_{33} = 30$ makes $K - \tau^2I$ indefinite, which the model does not allow; with $K_{33} = 52$ it is allowed and $z_3 = -3/43$. The sign statement there needs $b \ne e_j$ |

## Section 6: the price of the blend form

| Result | Lean declaration(s) |
|---|---|
| Lemma 6.1 (constant residual) | `Core.blupWeight_unique`, `Core.mulVec_blupWeight` |
| Theorem 6.2 (price of the blend) | `Core.errVar_eq_blupWeight_add`, `Core.blendWeight_eq_blupWeight_iff`, `Core.exists_blendWeight_eq_blupWeight_iff`, `Core.blendWeight_eq_blupWeight_of_equalCol`, `Core.blendWeight_ne_blupWeight_of_glsWeight_eq_single` (Remark 6.3: the price is positive at $b = e_j$) |
| Corollary 6.4 (towards the BLUP) | `Core.linMse_add_smul_blupWeight_sub` |
| Proposition 6.5 (three-term BLUP) | `Core.blupWeight_diag_add_rankOne`, `Core.one_add_mul_pos_of_posDef`, `Core.blupWeight_equicorr`, `Core.loadWeight_eq_glsWeight_of_const` (equal $\sigma_i$) |

## Section 7: balance

| Result | Lean declaration(s) |
|---|---|
| Definition 7.1, Theorem 7.2 | `Core.Balanced`, `Core.sum_mul_sub_blend`, `Core.balanced_iff` |
| Corollary 7.3 | `Core.balanced_iff_of_diag`; the classical balance of Bühlmann–Straub `bs_balance` |
| Theorem 7.4 (best correction) | `Core.imbalanceWeight`, `Core.imbalanceCov`, `Core.correctionLoss`, `Core.bestCorrectionC`, `Core.sum_imbalanceWeight`, `Core.sum_mul_bestCorrectionC`, `Core.bestCorrection_optimal`; the identity `Core.correctionLoss_eq_bestCorrection_add`, uniqueness `Core.bestCorrection_unique` |
| Corollary 7.5 (common shift) | `Core.commonShift_excess` (the exact excess), `Core.commonShift_optimal_iff` (the "if and only if"; the "if" half is `Core.commonShift_optimal`), `Core.imbalanceCov_of_diag` ($\psi_j = 0$ without correlation) |
| Theorem 7.7 (shift against the price) | `Core.commonShift_le_add`, `Core.imbalanceCov_eq_blendPrice_cov`, `Core.sq_dotProduct_mulVec_le`, `Core.commonShift_le_add_blendPrice` |

## Section 8: estimation

| Result | Lean declaration(s) |
|---|---|
| Theorem 8.1 (unbiased estimators) | `Unequal.unbiased_dev`, `Unequal.sigRhoHat_unbiasedMean`, `Unequal.cHat_unbiasedMean`, `Unequal.tauHat_unbiasedMean`, `Unequal.KHat_unbiasedMean`; the count and the denominators `Unequal.count_self`, `Unequal.den_pos_of_two_le`, `Unequal.den_of_overlap_singleton`; the diagonal `Unequal.sigRhoHat_self`; equal histories `Model.unbiased_dev`, `Model.sigRhoHat_self`. The Lean statements for $\hat\tau^2$ and $\hat K$ take $J ≥ 2$; the denominator is positive if and only if $J ≥ 2$ (`Unequal.wall_sub_pos_iff`). For equal histories $D_{ij} > 0$ if and only if $T ≥ 2$ (`Model.toUnequal_den_pos_iff`), and $D_{ij} = 0$ for $T = 1$ (`Model.toUnequal_den_eq_zero`) |
| Proposition 8.2 (damping) | `posDef_shrinkOffDiag`, and for the plug-in model `Unequal.dampedK_posDef` |

## Remarks and paragraphs with Lean support

Remarks are not numbered results, so the article does not claim Lean for them. Where a remark rests
on a proved declaration, it is listed here (added 2026-12-16, after the owner's read,
`paper/reviews/2026-12-16-owner-article-review.md`). "Not in Lean" marks what is derivation or
numerics only.

| Place in the article | Lean declaration(s), or what is not in Lean |
|---|---|
| Contributions: errors are averages over cohorts | `Core.integral_sq_blend_given_level`, `Core.integral_sq_blend_given_level_ratio` (ratio `z + (1 − z)ξ²`, Bühlmann–Straub base model) |
| Remark 2.4: a common shock gives a `K` of the same kind | `Shock.K_apply`, `Shock.K_posDef`, `Shock.bestZ_eq`, `Shock.crossHat_unbiasedMean`; equal covariances then fall under Corollary 4.5 |
| Remark 2.4: equal covariances need nearly equal volumes under (M2) | `CommonCov.avgCov_gt_iff`, `CommonCov.avgCov_le_of_ratio_le`, `CommonCov.avgCov_gt_of_dominant`, `CommonCov.exists_bigZ` |
| Remark 2.4: two cohorts under a shock with loadings, condition for `z₁ > 1` | `Shock.one_lt_bestZ_iff` (`v₁ < K₁₂ < τ² + v₁`), `TwoCohorts.one_lt_bestZ_iff` (any `K`), `Shock.errCov_lt_K_iff_loadings` (`λ₁(λ₂ − λ₁)c > s₁²/W₁`), `Shock.bestZ_mem_Ioo_of_equal_loadings` (equal loadings: every `z ∈ (0, 1)`); Finding 114 |
| Remark 4.10: fitted Bühlmann–Straub | `Model.tauHatBS_unbiased_corr` (bias of `τ̂²`), `TwoCohorts.linMse_pseudoTrue_le` (two cohorts, `1/(1 − ρ²)`), `Core.blupWeight_shift_self_le`, `Core.linMse_shift_diagonal_le` (equal covariances); three or more cohorts exceeding part (a): numerical only. **Correction (2026-12-25):** the two-cohort bound is for `τ̂²` at its expected value, as the Lean statement says, not for "the fitted rule"; the bound does not cover the random `τ̂²`, which can cost more or less (`FINDINGS.md`, 49, second correction). Three or more cohorts at the expected `τ̂²`: at most `A/a`, `Core.predMse_expectedFit_le` (Finding 194) |
| §5.2: the rate as `cⱼ` against the rest of the portfolio | `Core.blend_eq_ownWeight` (any `z`, `bⱼ ≠ 1`) |
| After Proposition 5.7: weights `b ≥ 0` do not remove negative factors | `Core.portMoments_bestZ_eq` (the formula `zⱼ = (τ²(1−bⱼ) − λⱼ)/g`), `Core.bestZ_nonneg_of_nnGLS`, `Core.bestZ_neg_iff_of_nnGLS` |
| After Corollary 6.4: the plug-in BLUP can lose to the plug-in blend | `Core.blupWeight_sub_eq`, `Core.blendWeight_sub_eq` (exact weight errors on a fitted `K`); that neither ordering holds is numerical (companion paper) |
