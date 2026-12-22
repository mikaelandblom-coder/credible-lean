# Article 2: statement concordance

Each numbered result of `article.tex` with its Lean declaration (names in `Credibility.`). Filled for §§2–6
and Appendix A, and §7 (draft of 2026-12-22). The PDF links to this file on `main`, so it must never move.
Numbers are those LaTeX assigns (one counter per section). §§1 and 8 restate results below and add none.
The wording was compared with these statements by an AI on 2026-12-22: `statement-check.md`.

| Article | Lean | Note |
|---------|------|------|
| §2 `K ≻ 0` | `Unequal.K_posDef`, `Shock.K_posDef` | (S) Lean statements are for a full period table |
| Lemma 3.1 residual products | `Unequal.unbiased_dev`, `Shock.unbiasedMean_res` | (S) Lean: full period table |
| Theorem 3.2 (M2) noise table | `Unequal.sigRhoHat_unbiasedMean`, `Unequal.sigRhoHat_self`, `Unequal.den_pos_of_two_le`, `Unequal.den_of_overlap_singleton` | |
| Theorem 3.3 shock covariances | `Shock.crossHat_unbiasedMean`, `Shock.sum_d_pos` | Lean: full period table. Unequal histories (sums over shared periods, the positivity condition) are by hand; checked by simulation |
| Theorem 3.4 shock and process variances | `Shock.CdiagHat_unbiasedMean`, `Shock.s2Hat_unbiasedMean`, `Shock.det_expo_neg`, `Shock.errCovHat_unbiasedMean` | per cohort over its own periods |
| Proposition 3.5 constant volume | `Shock.not_unbiased_s2_of_const`, `Shock.errVar_unbiasedMean_of_const` | |
| §3.2 any weighting matching `Σⱼⱼ` | `Shock.errVar_unbiasedMean` | two periods, volume weights, unequal volumes: by hand, `studies/runs/article2-check.py` parts 2 and 3 (own residuals do not identify `Σⱼⱼ`, contrasts with another cohort do) |
| Theorem 3.6 `τ̂²`, `K̂` | `Shock.tauHat_unbiasedMean`, `Shock.KHat_unbiasedMean`, `Unequal.tauHat_unbiasedMean`, `Unequal.KHat_unbiasedMean` | (S) Lean: any `x` and any unbiased table, full period table. (M2) Lean: unequal histories, `xⱼ = wⱼ*/w**`, the table of Theorem 3.2. The general statement is the proof in the text |
| Corollary 3.7 classical estimator | `Model.tauHatBS_unbiased_corr`, `Model.tauHatBS_unbiased` | |
| Proposition 4.1 damped `K̂` | `Unequal.dampedK_posDef`, `posDef_shrinkOffDiag` | Lean: `R̂ ⪰ 0`. The eigenvalue condition (2) and the shock form are by hand. The three-cohort example: `posSemidef_shrinkOffDiag_negOne_iff` |
| Proposition 4.2 optimal damping | `Damping.loss_eq`, `Damping.bestTheta_optimal`, `Damping.safe_iff`, `Damping.posDef_shrinkOffDiag_bestTheta` | |
| §4.1 worst case of damping | `Core.linMse_damped_equicorr_le` | |
| §5.1 pooled `ρ̂`, one shock covariance | `Unequal.rhoPooled_unbiasedMean`, `Shock.pooledShock_unbiasedMean`, `VcW.rhoPooled_smul` | |
| Proposition 5.1 one correlation | — | the Schur-product step of Proposition 4.1 (`posDef_hadamard_of_corr`); no declaration states it for this fit |
| Proposition 5.2 one common covariance | `CommonCov.avgCov_gt_iff`, `avgCov_le_of_ratio_le`, `avgCov_gt_of_dominant`, `avgCov_gt_iff_two`, `exists_bigZ` | |
| Remark 5.3 misstated noise variance | `NoiseMisstated.sq_zOf_div_lt_iff` | |
| Proposition 5.4 year effect | `YearEffect.rhoPooled_removed`, `YearEffect.rhoPooled_removed_le` | |
| Theorem 6.1 error of a fitted rule | `Core.Target.integral_sq_plugIn` | |
| Theorem 6.2 (a), (b) normal data | `Core.Target.plugIn_mse_of_normal`, `Core.Target.plugIn_mse_ge_of_normal` | Lean: (a), for the best rule on all the data the fit reads. (b) for any `A` uncorrelated with the contrasts is the same argument, by hand |
| Theorem 6.2 (c) rule on the cohort means | — | by hand; checked in S200 part 4. The Lean theorem does not cover a rule on means when the fit reads cells |
| Example 6.3 | — | S200 part 4 |
| Remark 6.4 | `Core.blupWeight_sub_eq`, `Core.blendWeight_sub_eq` | the comparison by distance to `d°` is part (a); Finding 45 |
| Remark 6.5 three-point law | — | by hand; S200 part 6 |
| Proposition 6.6 symmetric data | `Core.Target.plugIn_unbiased_of_symmetric`, `Core.Target.blup_plugIn_unbiased_of_symmetric` | |
| Theorem 6.7 covariance and cross term | `Cumulants.covariance_henderson`, `Cumulants.covariance_henderson_mul`, `Cumulants.crossTerm_henderson`, `Cumulants.crossTerm_henderson_of_orth`, `Core.Target.crossTerm_blup`, `Core.Target.crossTerm_blup_deriv` | exact for `B₁`; that `B ≈ B₁` is not bounded, in Lean or by hand |
| Equation (7) independent sources | `Cumulants.sum_kappa4_sources` | |
| Corollary 6.8 depends on the fit | `Core.Target.crossTerm_fit_eq`, `Core.Target.crossTerm_fit_sub`, `Core.Target.crossTerm_fit_surj` | |
| §6.2 example, two fits under a shock | `YearShock.crossTerm_yearShock`, `YearShock.crossTerm_yearShock_balanced`, `YearShock.crossTerm_yearShock_balanced_minque` | numbers: `studies/runs/yearshock-forms.out.txt` |
| Theorem 6.9 price of Bühlmann–Straub | `Cumulants.bsPrice_of_balanced`, `Cumulants.bsPrice_le_of_balanced`, `Cumulants.bsPrice_of_balanced_cells`, `Cumulants.bsPrice_of_balanced_cumulants`, `Cumulants.crossTerm_of_balanced_cumulants` | the Lean versions of the estimation term assume zero third cumulants; the proof in the article does not need it |
| Known noise variance (after Theorem 6.9) | `Cumulants.crossTerm_of_balanced_cumulants_known` | |
| Theorem 6.10 exact price, normal data | — | by hand; checked by quadrature and simulation, S200 part 2 |
| Proposition 6.11 any volumes | `Cumulants.crossTerm_bs_of_cumulants`, `Cumulants.crossTerm_bs_level_nonpos`, `Cumulants.crossTerm_bs_pos_example` | printed closed form checked against the general one in S200 part 3; the best-predictor case after it is an exact evaluation (`blup-level-sign.py`), not in Lean |
| Equation (10) zero correlation | `Cumulants.corrPrice_of_balanced`, `Cumulants.corrPrice_sub_bsPrice` | unequal volumes: `zero-corr-unequal*.out.txt` |
| Proposition 6.12 common shock | — | by hand; checked in S200 part 5. Finding 94 |
| Table 2 repaired fit | — | simulation, S180 |
| Proposition 6.13 two cohorts, classical fit | `TwoCohorts.linMse_pseudoTrue_le` | Lean: the bound; the exact ratio is by hand, S200 part 7. Its limit for long histories: `article2-check.py` part 5 |
| §7 data yardstick `q = r/((1+r)z)` | — | by hand (two lines in the text) |
| §7 fitted rate against the portfolio average | — | by hand, from Theorem 6.10; numbers: `studies/runs/article2-reading.py`, again by separate code in `article2-check.py` part 4 |
| Tables of §7 (price against gain; repaired fit) | — | `studies/runs/article2-reading.py`, from the outputs of S180 and S200 |
