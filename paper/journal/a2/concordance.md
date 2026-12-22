# Article 2: statement concordance

Each numbered result of `article.tex` with its Lean declaration (names in `Credibility.`). Filled for §§2–5
(draft of 2026-12-22); §6 and the appendix follow. The PDF links to this file on `main`, so it must never move.
Numbers are those LaTeX assigns (one counter per section).

| Article | Lean | Note |
|---------|------|------|
| §2 `K ≻ 0` | `Unequal.K_posDef`, `Shock.K_posDef` | (S) Lean statements are for a full period table |
| Lemma 3.1 residual products | `Unequal.unbiased_dev`, `Shock.unbiasedMean_res` | |
| Theorem 3.2 (M2) noise table | `Unequal.sigRhoHat_unbiasedMean`, `Unequal.sigRhoHat_self`, `Unequal.den_pos_of_two_le`, `Unequal.den_of_overlap_singleton` | |
| Theorem 3.3 shock covariances | `Shock.crossHat_unbiasedMean`, `Shock.sum_d_pos` | Lean: full period table. Unequal histories (sums over shared periods, the positivity condition) are by hand; checked by simulation |
| Theorem 3.4 shock and process variances | `Shock.CdiagHat_unbiasedMean`, `Shock.s2Hat_unbiasedMean`, `Shock.det_expo_neg`, `Shock.errCovHat_unbiasedMean` | per cohort over its own periods |
| Proposition 3.5 constant volume | `Shock.not_unbiased_s2_of_const`, `Shock.errVar_unbiasedMean_of_const` | |
| §3.2 any weighting matching `Σⱼⱼ` | `Shock.errVar_unbiasedMean` | the two-period, unequal-volume gap is by hand, not in Lean |
| Theorem 3.6 `τ̂²`, `K̂` | `Shock.tauHat_unbiasedMean`, `Shock.KHat_unbiasedMean`, `Unequal.tauHat_unbiasedMean`, `Unequal.KHat_unbiasedMean` | |
| Corollary 3.7 classical estimator | `Model.tauHatBS_unbiased_corr`, `Model.tauHatBS_unbiased` | |
| Proposition 4.1 damped `K̂` | `Unequal.dampedK_posDef`, `posDef_shrinkOffDiag` | Lean: `R̂ ⪰ 0`. The eigenvalue condition (4.1) and the shock form are by hand. The three-cohort example: `posSemidef_shrinkOffDiag_negOne_iff` |
| Proposition 4.2 optimal damping | `Damping.loss_eq`, `Damping.bestTheta_optimal`, `Damping.safe_iff`, `Damping.posDef_shrinkOffDiag_bestTheta` | |
| §4.1 worst case of damping | `Core.linMse_damped_equicorr_le` | |
| §5.1 pooled `ρ̂`, one shock covariance | `Unequal.rhoPooled_unbiasedMean`, `Shock.pooledShock_unbiasedMean`, `VcW.rhoPooled_smul` | |
| Proposition 5.1 one correlation | — | the Schur-product step of Proposition 4.1 (`posDef_hadamard_of_corr`); no declaration states it for this fit |
| Proposition 5.2 one common covariance | `CommonCov.avgCov_gt_iff`, `avgCov_le_of_ratio_le`, `avgCov_gt_of_dominant`, `avgCov_gt_iff_two`, `exists_bigZ` | |
| Remark 5.3 misstated noise variance | `NoiseMisstated.sq_zOf_div_lt_iff` | |
| Proposition 5.4 year effect | `YearEffect.rhoPooled_removed`, `YearEffect.rhoPooled_removed_le` | |
