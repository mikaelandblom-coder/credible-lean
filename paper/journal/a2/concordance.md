# Article 2: statement concordance

Each numbered result of `article.tex` with its Lean declaration (names in `Credibility.`). The PDF links to this file on `main`, so it must never move.
Numbers are those LaTeX assigns (one counter per section), for the restructured draft of 2026-12-22 (lead: Theorems 4.1 and 5.1). §§1 and 8 add no results (the §1 example is a computed number, listed last).
The estimators, the repair of `K̂` and the one-correlation fit left the article that day (`../next/estimators-and-repair.tex`; their Lean names are in this file as of commit 39fa72c).
`statement-check.md` refers to the older numbering.

| Article | Lean | Note |
|---------|------|------|
| §2 `K ≻ 0` | `Unequal.K_posDef`, `Shock.K_posDef` | Lean: `τ² > 0` (for `τ² = 0`, `K = Σ`). (S) Lean statements are for a full period table |
| Theorem 3.1 error of a fitted rule | `Core.Target.integral_sq_plugIn` | |
| Theorem 3.2 (a), (b) normal data | `Core.Target.plugIn_mse_of_normal`, `Core.Target.plugIn_mse_ge_of_normal` | Lean: (a), for the best rule on all the data the fit reads. (b) for any `A` uncorrelated with the contrasts is the same argument, by hand. Lean also assumes that the covariance matrix of the data the fit reads is positive definite; the article does not (it fails, for example, under (M2) with perfectly correlated noise and volumes constant over time) |
| Theorem 3.2 (c) rule on the cohort means | — | by hand; checked in S200 part 4. The Lean theorem does not cover a rule on means when the fit reads cells |
| §3 example, nonzero cross term | — | S200 part 4 |
| Remark 3.3 | `Core.blupWeight_sub_eq`, `Core.blendWeight_sub_eq` | these give only the two rules' weight errors on a fitted `K`; the remark's sentences are not Lean theorems (comparison by distance to `d°`: Theorem 3.2(a); Finding 45) |
| Proposition 3.4 price against gain | `Core.Target.plugIn_mse_of_normal` | Theorem 3.2(a), applied twice; the comparison itself is by hand; positive definite covariance matrix of the data in Lean, as for Theorem 3.2 |
| Theorem 4.1 one threshold: the limits | — | Finding 129 (a); by hand; proof re-derived and its identities and inequalities tested with separate code, S205. Numbers in the remarks: S203 `uniform` (example). Balanced borders in `h` (0.39 to 0.71): S201 part 1, truncated, `T = 5`, converted by `h = u/√(2(1+u)²/(J−1) + 2/(J(T−1)))`, `u = z/(1−z)` |
| Theorem 4.1 the number `h* = 0.8399…` | `SwitchNormal.existsUnique_rho_eq_sq`, `SwitchNormal.hStar_mem`, `SwitchNormal.rho_lt_sq_iff`; closed form of `ρ`: `SwitchNormal.rho_eq` | about the function `ρ` of one normal variable: one positive solution of `ρ(h) = h²`, `0.8399 < h* < 0.84`, and `ρ(h) < h²` iff `h > h*`. That price and gain tend to `ρ(h)` and `h²` is by hand |
| Remark 4.2 skewed claims, one cohort | — | Finding 129 (c); counterexample S203 `driver`; `notes/worth-any-k.md` |
| §4 a whole estimated table: slope `n/(n − J)` | — | Finding 131 (a); by hand, `notes/worth-estimated-table.md`; S207 |
| §4 a damped table; the "twice the variance" condition | `Core.sumMse_damped_indep_le_of_half`, `Core.sumMse_contrastFit_le` | Finding 132 (a), (b); Lean takes the table as given, which covers an estimate independent of the cohort means and the levels together; the average is the fit's own, from the same table, on both sides; the table has the true variances on its diagonal; `notes/worth-damped-table.md`; S208 |
| Theorem 5.1(a) switching, the limit | — | Finding 129 (d); by hand |
| Theorem 5.1(b), (c) | `SwitchNormal.rho_le_one`, `SwitchNormal.rho_le_sq_add_half`, `SwitchNormal.existsUnique_switch` | `SwitchNormal.risk c h` is `ρ_c(h)`, `SwitchNormal.rho` is `ρ = ρ₀` (`SwitchNormal.risk_zero`). About one normal variable, not about portfolios. The proof of (c) in Appendix A is the one in Lean. Not in Lean: that `ρ` tends to 1 |
| Theorem 5.1, other remarks and checks | — | the bound 1 in (b) and the minimax remark: Katz (1961), S209; classical estimator and estimated scale: S205, last line; proof re-derived and its identities and inequalities tested with separate code, S205 |
| Theorem 5.2 skewed claims, the whole portfolio | — | Finding 207; by hand; `notes/switch-skewed.md`; S262 (`studies/runs/switch-skewed.py`), part 1 with volumes 1:1 for the example |
| Table 1 | — | S203 `limit`, S205 |
| §5 standard errors for skewed claims | — | S203 `rule` |
| Table 2 hospitals | — | S204 (`studies/runs/hospitals.py`) |
| Theorem 6.1 exact price, normal data | — | by hand; case (I) by quadrature and simulation, S200 part 2; case (C) by quadrature and from raw data, S201 (`studies/runs/article2-worth.py`) parts 1, 2; both cases against the formulas of Peixoto and Harville (1986) and Peixoto (1988), truncated fit included, in `studies/runs/peixoto-harville-check.py` |
| Theorem 6.2 fitted rate against the portfolio average | — | by hand; S201 parts 1, 2. Unequal volumes with a fitted correlation: an open question (§9); S201 parts 3 (volume-weighted average) and 4 (the fit's own average) |
| Theorem 6.3 any volumes, known noise pattern | — | Finding 142; by hand; moved here 2026-12-23 from the retired article 10 (its Theorem 4.1, `../a10/article.tex`); S222 (`studies/runs/article10-same-data.py`), 54 of 54 comparisons within three standard errors, independent cohorts only |
| Table 3 borders | — | `studies/runs/article2-worth.py`, part 1 |
| Table 4 test first, few cohorts | — | S206 (`studies/runs/test-first.py`); relative losses, two periods: S246 (`studies/runs/article2-audit-numbers.py`) |
| §6 own mean | — | Finding 128 (d); `studies/runs/peixoto-harville-check.py` |
| Theorem 7.1 covariance and cross term | `Cumulants.covariance_henderson`, `Cumulants.covariance_henderson_mul`, `Cumulants.crossTerm_henderson`, `Cumulants.crossTerm_henderson_of_orth`, `Core.Target.crossTerm_blup`, `Core.Target.crossTerm_blup_deriv` | exact for `B₁`; that `B ≈ B₁` is not bounded, in Lean or by hand |
| §7.1 independent sources, (eq:sources) | `Cumulants.sum_kappa4_sources` | Lean takes the fourth-cumulant table of independent sources as a hypothesis |
| Corollary 7.2 depends on the fit | `Core.Target.crossTerm_fit_eq`, `Core.Target.crossTerm_fit_sub`, `Core.Target.crossTerm_fit_surj` | Lean: for the best linear predictor on the data the fit reads (with its `K` invertible); the article's statement for any rule whose first sum vanishes is the same linearity, by hand |
| §7.1 example, two fits under a shock | `YearShock.crossTerm_yearShock`, `YearShock.crossTerm_yearShock_balanced`, `YearShock.crossTerm_yearShock_balanced_minque` | numbers: `studies/runs/yearshock-forms.out.txt` |
| Theorem 7.3 price of Bühlmann–Straub | `Cumulants.bsPrice_of_balanced`, `Cumulants.bsPrice_le_of_balanced`, `Cumulants.bsPrice_of_balanced_cells`, `Cumulants.bsPrice_of_balanced_cumulants`, `Cumulants.crossTerm_of_balanced_cumulants` | the Lean versions of the estimation term assume zero third cumulants; the proof in the article does not need it. That the Lean expression (curvature times the delta-method variance of `ẑ`) equals the article's `V₁` is by hand |
| Known noise variance (after Theorem 7.3) | `Cumulants.crossTerm_of_balanced_cumulants_known` | |
| §7.2 cross term for any volumes (statement only) | `Cumulants.crossTerm_bs_of_cumulants`, `Cumulants.crossTerm_bs_level_nonpos`, `Cumulants.crossTerm_bs_pos_example` | S200 part 3 |
| §7.1 what the first order leaves out | — | order count by hand, no bound |
| Table 5 repaired fit | — | simulation, S180; errors of the heavy-tailed columns: `studies/runs/article2-blocks.out.txt` |
| §6 a common shock, volumes proportional over time | — | by hand (Finding 177) |
| §9 open questions | — | seen in S246 (rare large claims), S203 `rule`, S201 part 4, S222, S180, S209; nothing proved |
| Appendix C, designs | — | S180, S200, S201, S203 |
| §7.4 two cohorts, classical fit (bound only) | `TwoCohorts.linMse_pseudoTrue_le` | for `τ̂²` at its expected value, as the article says; not a limit for long histories, since two cohorts show one squared difference however many years (corrected 2026-12-25); `article2-check.py` part 5 |
| §8 item 2, largest losses in a fixed unit | — | exact calculation: `studies/runs/article2-yardsticks.py`; relative losses also S246 |
| Figure 1 | — | (a) the two limits of Theorem 4.1; (b) exact calculation, balanced and independent, `T = 5`: `studies/runs/article2-figure.py` |
| §1 example (gain and price at `J = 10`) | — | `studies/runs/article2-reading.py` part 2 |
