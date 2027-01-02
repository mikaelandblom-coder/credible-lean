# The book's results and Lean

Two lists, kept outside the book on purpose (`notes/book-plan.md` §5). The names were looked up by reading the files, not by running Lean, except those of `thm:price`,
`thm:linear`, `rem:compatible`, `thm:stairs`, `thm:wrong` and `thm:total`, which were built and checked 2026-12-30: a Lean chat should confirm the others when it takes up the second list. "Paper" means proved in the book, on paper only.

## 1. Result → Lean

### Chapter 1, One rate, too little data
| Book result | Lean | Not covered by Lean |
|---|---|---|
| Thm `thm:one`, the best mixture | `errVar_eq`, `bestZ_unique` (`Core/Blend.lean`), for given variances and covariances | the volume form `σ²/(w + κ)` as a statement of its own |
| Prop. `prop:safe`, factor two | `Core.forall_predMse_tariff_le_iff`, `Core.forall_predMse_blup_le_own_iff` (`Price/SafeFit.lean`), whole portfolios, "never worse"; for one cohort `errVar_le_zero_iff`, `errVar_le_one_iff`, `errVar_factorTwo` (`Core/Blend.lean`) | only that it is strictly better |
| Prop. `prop:kappa`, a wrong `κ` | `oneCohortMse_sub`, `Core.predMse_blup_sub_le_best` (`Price/WrongK.lean`) | when equality holds |
| Prop. `prop:sqrt`, full credibility at `8κ` | `isGreatest_relLoss_sqrtRule`, `one_eighth_le_sqrtRule_worst`, `sqrtRule_worst_eq_iff`; the loss from the variances: `relLoss_eq` (`Price/FullCredibility.lean`) | (known, Mahler 1986) |
| Cor. `cor:geo`, geometric mean | `isGreatest_relLoss_range`, `kappaLoss_sqrt_le`, `kappaLoss_eq_sqrt_iff` (`Price/FullCredibility.lean`) | |
| Prop. `prop:fixed`, one given cohort | `integral_sq_blend_given_level` (`Core/ObservedBest.lean`) | the condition on `a²` |

### Chapter 2, Error terms and the best rule
| Book result | Lean (namespace `Core`, `Credibility/Core/Blup.lean` unless said) | Not covered by Lean |
|---|---|---|
| Prop. `prop:add`, covariances add | none looked for beyond the moment layer | all: paper |
| Thm `thm:price`, best premium and price, any class closed under mixing | `isBest_iff_orthogonal`, `IsBest.sqErr_eq`, `IsBest.ae_eq`; equal means: `isBest_iff_cov`, `IsBest.sqErr_eq_var` (`Core/PremiumClass.lean`; definitions `sqErr`, `ClosedUnderMixing`, `IsBest`) | |
| Thm `thm:linear` (a) | `Target.unbiased_iff` (one law for each `β`), `Target.closedUnderMixing`, `Target.sub_eq_contrast` (`Moments/BestPremium.lean`) | |
| (b), any positive semidefinite `K` | `Target.isBest_iff_normal`, `Target.isBest_iff_isBest` (same weights for every `β`); in numbers `forall_predMse_le_iff_normal` (`Core/BlupSingular.lean`) | |
| (c) | `Target.exists_isBest`, `Target.isBest_ae_eq`, `Target.weights_unique_iff`; in numbers `exists_normal_iff` | |
| (d) | `Target.sqErr_eq_quad`, `Target.sqErr_of_normal` | |
| Remark `rem:compatible` | `not_exists_normal_example`, `no_minimum_example`, `isEmpty_target_example`, `normal_not_minimum_example` | the criterion with the positive semidefinite table (added 2026-12-30; not looked for) |
| Cor. `cor:formula` | the definition of `blup`, `predMse_blup`; the premium form `blup_dotProduct` | |
| Prop. `prop:targets` (a) | `isBest_sum_linPremiums` (`Moments/BestPremium.lean`; any classes: `IsBest.sum`, `Core/PremiumClass.lean`); weights for `K ≻ 0`: `blup_smul_add` | |
| (b) next year's outcome | `Target.sqErr_add_noise`; any class: `sqErr_add_target`, `isBest_add_target_iff` | |
| Prop. `prop:means` | `forall_predMse_meanWeights_le` (`Core/MeansSuffice.lean`): any years, any `L ⪰ 0`, any target uncorrelated with the noise (so any combination of the levels), `σ² ≥ 0`; the thesis's model with year correlation: `Core/CohortMeans.lean` | the covariance matrix of the cells is given as numbers, not derived from random variables |

### Chapter 3, Where the credibility factor comes from
| Book result | Lean | Not covered by Lean |
|---|---|---|
| Thm `thm:bs`, Bühlmann and Straub | `Core.predMse_blend_diag` (best and its error), `Core.blupWeight_diag_eq_blendWeight`; collective estimate: `Core.predMse_glsWeight` with `invTotal_inv_of_equalCov` at `c = 0` (all `Core/Core.lean`) | |
| Cor. `cor:bscells`, from single observations | `Core.forall_predMse_blend_cells_le` (`Core/MeansSuffice.lean`), cohorts with any years | |
| Cor. `cor:balance`, the total | `bs_balance` (`Core/Balance.lean`) | |
| Prop. `prop:common`, a term of the same shape as the mean | `blup_add_of_mem_range`, `predMse_blup_add_of_mem_range` | a target that contains the term; singular `K` |
| Thm `thm:equal`, equal covariances | `Core.predMse_blend_of_equalCov` (factors do not add up to zero, best, mean squared error), `Core.b_eq_of_equalCov`, `Core.bestZ_of_equalCov`, `blendWeight_eq_blupWeight_of_equalCol` | |
| Thm `thm:blend`, when the best rule is a blend | `exists_blendWeight_eq_blupWeight_iff` (uniqueness of the factor not seen as a separate statement) | |
| Prop. `prop:onecollective`, one collective estimate for everybody | none | all: paper |
| Prop. `prop:own`, own weight above one | `Core.one_sub_ownWeight`, `Core.one_lt_ownWeight_iff` (`Core/OwnWeight.lean`) | |

### Chapter 4, The staircase
| Book result | Lean | Not covered by Lean |
|---|---|---|
| Thm `thm:stairs` | `sqErr_eq_staircase` (`Price/Staircase.lean`); one step in matrix form: `predMse_affine_eq_add`, `predMse_affine_eq_blup_add` | |
| Prop. `prop:known`, known mean | none seen in this form | all: paper |
| Prop. `prop:bayes`, conditional mean | none looked for | all: paper |
| Prop. `prop:line`, best factor | `BlendMoments` (`Core/Blend.lean`), equal means | premiums with different means |
| Thm `thm:wrong` (b), a wrong table ((a) is its assumption) | `IsBest.sqErr_working_le` (`Price/Staircase.lean`); matrix form `Core.predMse_blup_working_le` (`Price/WorkingBound.lean`) | |
| Cor. `cor:wrong` (a) | `linMse_ignoreCorr_le_two_sided`, `linMse_ignoreCorr_equicorr_le` | |
| (b) wrong `κ` | `Core.predMse_blup_sub_le_best` (`Price/WrongK.lean`) | |
| (c) wrong variances | none | all: paper |
| Thm `thm:total` | (a) `Target.unbiased_total`, (b) `Target.sum_sqErr_total`; any classes: `sum_sqErr_eq_total`, `sum_sqErr_total_le`, `sum_sqErr_total_eq_iff` (`Price/Staircase.lean`); observed volume-weighted total: `balance_blup_cost` | |
| Bound for the best blend, `(1 + ρ₊)/ρ₋` (in the open question) | `Core.linMse_blend_gls_le` (`Core/Core.lean`; the factor `τ²/(τ² + vⱼ)`, so the best factor too) | |

### Chapter 5, Unequal histories, groups and crossed levels
Names found by reading the files 2026-12-31, not by running Lean, except those of `thm:levels` and `thm:groups`, built and checked the same day.

| Book result | Lean | Not covered by Lean |
|---|---|---|
| Prop. `prop:effective`, effective volumes | `forall_predMse_meanWeights_le` (`Core/MeansSuffice.lean`), with effective volumes as volumes, for any target uncorrelated with the noise | the covariance matrix of the cells is given as numbers |
| Cor. `cor:effective` (a) | `Core.forall_predMse_blend_cells_le`, `bs_balance`, same reading | |
| (b) the formula and the ceiling, (c) even years | `Core.div_effVol`, `Core.effVol_lt_self`, `Core.effVol_lt_w0`, `Core.factor_effVol_lt_ceiling`, `Core.ceiling_eq`, `Core.cellsCov_effVol`; (c) `Core.sum_effVol_le`, `Core.strictMonoOn_effVolBound`, `Core.tendsto_effVolBound` (`Core/EffectiveVolume.lean`) | |
| Thm `thm:levels` (a) own weight times own error variance | `Core.predMse_blupWeight_eq_own`, `Core.blupWeight_self_pos`, `Core.blupWeight_self_le_one` (`Core/LevelTotal.lean`) | the covariances are given as numbers |
| (b) the total | `Core.sum_mul_blupWeight_eq_iff`, with volumes `Core.sum_volume_mul_blupWeight` (`Core/LevelTotal.lean`) | the same |
| Thm `thm:groups` (a) | `Groups.collective_best` (`Models/GroupsTwoStep.lean`); with correlated errors inside a group, in the notation of the 2023 model: `Model.glsWeight_KG`, `Model.s2_KG` (`Models/Hierarchical.lean`) | the covariances are given as numbers |
| (b) rate of a group, `eq:groupmse` | `Groups.groupRate_best` | the same |
| (c) premium in two steps, `eq:twostepmse` | `Groups.twoStep_best`, `Groups.blupWeight_eq_twoStep` | the same |
| Cor. `cor:newcohort` | `Groups.newCohort_best` (a), `Groups.newGroup_best` (b) (`Models/GroupsTwoStep.lean`) | the covariances are given as numbers |
| Prop. `prop:alone`, `prop:ignore` | none | all: paper |
| Thm `thm:fulltable` | `Crossed.blup_balanced`; the error of one cell: `Crossed.predMse_blup_cell`; summed: `Crossed.sum_linMse_blup` (`Models/Crossed.lean`) | the covariances are given as numbers |
| Prop. `prop:emptycell` | `Crossed.missing_blup`; its error, not printed in the book: `Crossed.missing_predMse` | |

### Chapter 6, Common shocks
Names built and their statements compared with the book 2027-01-02. The covariances are given as numbers, not derived from random variables, except in `prop:multiply`.

| Book result | Lean | Not covered by Lean |
|---|---|---|
| Thm `thm:yeartotals`, only the year totals count | `EqualShock.predMse_shockCov`, `EqualShock.sum_sq_yearTotal`, `EqualShock.floor_le_predMse` (`Models/YearTotals.lean`); any shared columns: `Core.predMse_add_sandwich` (`Core/Blup.lean`) | |
| Thm `thm:shockfree`, ignoring an equal shock | (a) `EqualShock.best_eq_ignored_iff`, (b) `EqualShock.loss_ignored_le`, (c) `EqualShock.monotoneOn_loss_ignored`; the exact price as a maximum: `Core.isGreatest_predMse_sub_blup_add_sandwich` | |
| Thm `thm:yearout`, the year taken out | (a) `EqualShock.yearOut_best`; (b) is the definition `EqualShock.yearOut`; (c) `EqualShock.loss_yearOut_le`, `EqualShock.antitoneOn_loss_yearOut`, the limits `EqualShock.tendsto_loss_yearOut`, `EqualShock.tendsto_best`, with the rate `1/ω²` `EqualShock.loss_yearOut_le_div`; with a free mean per year any shared year term moves no weight: `PooledPattern.blup_add_perMat` (`Reserving/PooledPattern.lean`) | |
| Cor. `cor:yearfigures`, year figures | `EqualShock.existsUnique_yearFigures`, `EqualShock.yearOut_dotProduct_eq` (`Models/YearFigures.lean`), for any observations with a cohort, a year and a volume | the repetition that finds the year figures, said in the text after it |
| Cor. `cor:border` | `EqualShock.ignored_lt_yearOut_iff`, `EqualShock.border_pos`, `EqualShock.ignored_eq_yearOut_at_border`; equal year totals: `EqualShock.yearOut_eq_ignored` with `EqualShock.best_eq_ignored_iff` | |
| Thm `thm:growth`, volumes in proportion | (a) `EqualShock.ignored_eq`, `EqualShock.yearTotal_ignored`, `EqualShock.best_eq`, `EqualShock.yearOut_eq`, `EqualShock.yearTotal_add_yearShift`, as premiums `EqualShock.yearShift_dotProduct`; (b) `EqualShock.predMse_ignored`, `EqualShock.predMse_best`, `EqualShock.predMse_yearOut_eq`; (c) `EqualShock.border_eq` (`Models/ProportionalVolumes.lean`) | |
| Prop. `prop:loadings` | (a) `EqualShock.predMse_loadCov`; (b) `EqualShock.loadCov_const`: the covariances are those of an equal shock with variance `λ²ω²`, so every theorem about `shockCov` applies; (c) `EqualShock.exists_unreached_iff`, and "no shock can reach" as an unchanged error: `EqualShock.unreached_iff` (`Models/ShockLoadings.lean`) | |
| Prop. `prop:multiply`, a shock in per cent | `PercentShock.integral_obs`, `PercentShock.cov_obs_level`, `PercentShock.cov_obs` (`Moments/PercentShockMoments.lean`), for actual random variables; the text after it, "an equal shock with variance `μ²ω²`": `PercentShock.cov_obs_eq_shockCov` | |
| Prop. `prop:shockmeans`, means under a shock | `Shock.volumeMeans_best_iff` (`Models/ShockCells.lean`), with a noise variance per cohort and any shock covariance `C`, as the book states it; also for one cohort; for any weights: `Shock.blup_cells_eq_cohortAgg_mulVec_blupWeight_iff` | |
| Thm `thm:regionshock`, an error shared within regions | (a) `RegionShock.overall_best`, (b) `RegionShock.premium_best` (`Models/RegionShock.lean`); (a) with correlated errors inside a group, in the notation of the 2023 model: `Model.glsWeight_KG`, `Model.s2_KG` (`Models/Hierarchical.lean`) | |
| Cor. `cor:both` | `RegionShock.both_best` | |

## 2. What Lean should prove
In order of use to the book. Each is a known fact or a short proof that the book prints; nothing here is claimed as new.

1. **Done 2026-12-30** (`Core/PremiumClass.lean`). **The price theorem for square-integrable premiums** (backs `thm:price`, on which everything else rests). For `m`, and a set `𝒫` of functions in L² with `P + t(Q − P) ∈ 𝒫` for all real `t`:
   `P*` minimises `E(P − m)²` over `𝒫` iff `E[(P* − m)(P − P*)] = 0` for all `P ∈ 𝒫`; then `E(P − m)² = E(P* − m)² + E(P − P*)²`; the minimiser is a.e. unique. Mathlib's affine version (`EuclideanGeometry.orthogonalProjection`) needs a direction with an orthogonal projection; the theorem here takes the best premium as given and needs no completeness, so it is proved directly.
2. **Done 2026-12-30** (`Core/BlupSingular.lean`, `Moments/BestPremium.lean`). **The best unbiased linear rule for singular `K`** (backs `thm:linear` (b)–(d)). `K` positive semidefinite, `ℓ` in the range that comes from actual moments (hypothesis: the block matrix `[K ℓ; ℓᵀ v]` is positive semidefinite), `x₀` in the range of `Xᵀ`:
   a solution of the bordered system exists; every solution is a minimiser and the reverse; minimisers differ by `h` with `Xᵀh = 0`, `Kh = 0`; `MSE = v − ℓᵀd* + x₀ᵀλ`. With the counterexample `K = 0`, `ℓ = (1,0)` when the block matrix is not positive semidefinite.
3. **Done 2026-12-30** (`Core/MeansSuffice.lean`). **Volume-weighted means lose nothing, general form** (backs `prop:means`): unequal histories, any covariances of the levels, any target that is a combination of the levels.
4. **Done 2026-12-30** (`Core/PremiumClass.lean`, `Moments/BestPremium.lean`). **Any finite number of targets, and next year's outcome** (backs `prop:targets`).
5. **Done 2026-12-30** (`Core/Blup.lean`). **The premium form of the best rule** (backs the last line of `cor:formula`).
6. **When one collective estimate serves all cohorts** (backs `prop:onecollective`; found while writing, not in Lean in any form). With uncorrelated levels of variance `τ² > 0` and error covariance `V`: there are a weighted average `Q` and factors
   `zⱼ ≠ 0` with `zⱼȲⱼ + (1 − zⱼ)Q` best for every `j`, iff there are `uⱼ ≠ −τ²`, `Aⱼ`, `fⱼ` with `Vᵢⱼ = Aⱼ − uⱼfᵢ` for `i ≠ j` and `Vⱼⱼ = uⱼ + Aⱼ − uⱼfⱼ`. Worked example: `τ² = 900`, `v = (1300, 1100, 900)`, covariances `300, 200, 100`, all factors `1/2`, `Q = (2, 3, 4)/9`
   although the best estimate of the mean is `(5, 6, 7)/18`. No literature search has been made; do one before anything is called new.
7. **Done 2026-12-30** (`Core/Core.lean`). **The mean squared error of the Bühlmann–Straub premium** and of the premium under equal covariances (backs `eq:bsmse`, `thm:equal`): `c + τ²(1 − zⱼ) + τ²(1 − zⱼ)²/z•`, and `z• ≠ 0` under equal covariances.
8. **Done 2026-12-30** (`Price/Staircase.lean`). **The wrong-table bound in any class closed under mixing** (backs `thm:wrong`): two quadratic forms `N`, `Ñ` on the plane with `aÑ ≤ N ≤ AÑ`; the printed proof is ten lines and needs no matrices. Item 1 first.
9. **Done 2026-12-30** (`Price/Staircase.lean`). **The common shift is the only best way to reach a total** (backs `thm:total` (b)): the identity `Σ gⱼDⱼ² − B²/g• = Σ gⱼ(Dⱼ − B/g•)²` and item 1.
10. **Done 2026-12-30** (`Price/Staircase.lean`). **The staircase** (backs `thm:stairs`): induction on item 1.
11. **Done 2026-12-30** (`Core/Core.lean`). **A bound for the best blend** (backs the open question): `(1 + ρ₊)/ρ₋` times the best error. The book's statement and argument hold as printed. Not sharp: the largest ratio seen in 20,000 random cases was half of it.
12. **Done 2026-12-30** (`Price/FullCredibility.lean`). **Full credibility at `8κ`, and the geometric mean** (back `prop:sqrt`, `cor:geo`); both known or a short step from Mahler (1986). Both statements hold as printed.
13. **Done 2026-12-31** (`Models/GroupsTwoStep.lean`). **Groups in two steps** (backs `thm:groups`; result 3 of `notes/book-plan.md` §13). `K = diag(τ² + v) + γ² Σ_k 1_k1_kᵀ` with `τ², γ², v_j > 0`. With `z_j = τ²/(τ² + v_j)`, `Z_k = γ²/(γ² + τ²/z_(k))`: the best rule for `ℓ = γ²1_k` is `G_k`, for `ℓ = γ²1_k + τ²e_j` it is `z_jȲ_j + (1 − z_j)G_k`,
   with the errors `eq:groupmse` and `eq:twostepmse`. The printed proof checks the normal equations, so `Core.eq_blup_of_normal` should do. Known (Jewell 1975 as reported by Taylor 1979).
14. **Done 2026-12-31** (`Models/GroupsTwoStep.lean`). **A new cohort** (backs `cor:newcohort`; result 4): in a known group `τ² + MSE(G_k)`, in a new one `τ² + γ² + γ²/Z•`. In numbers: the new own part only adds its variance to the target, so no random variables are needed.
15. **Done 2026-12-31** (`Core/LevelTotal.lean`). **The total for any level covariances** (backs `thm:levels` (b); result 5): `K = C + diag(v)`, `C ⪰ 0`, `v_j > 0`, `d_j` best for `ℓ = Ce_j`: `Σ u_jd_j = u` iff `u_jv_j` is constant. Generalizes `bs_balance`. Known for the hierarchical model (Gisler 1987, without proof).
16. **Done 2026-12-31** (`Core/LevelTotal.lean`). **The error is the own weight times the own error variance** (backs `thm:levels` (a)): in the setting of 15, `MSE = d_jj v_j` and `0 < d_jj ≤ 1`. Three lines from the normal equations. 15 and 16 first: they are short and hold for every level structure.
17. **Leaving the groups out** (backs `prop:ignore`): (a), (b) from `IsBest.sqErr_working_le` with `θ₋ = 1 − ψ`, `θ₊ = 1 + (n − 1)ψ`; (c) the cap `(1 + ψ)/(1 − ψ)` for any group sizes, from non-negative weights; its sharpness for a new cohort is a limit and can wait. Not searched for in the literature: prior-art gate first if it is to be called more than a step.
18. **Each group on its own** (backs `prop:alone`): the best rule with weights that sum to one in the own group and to zero in the others, and its price.
19. **Done 2026-12-31** (`Core/EffectiveVolume.lean`, `Crossed.predMse_blup_cell`). **Effective volume** (backs `cor:effective` (b), (c)): `σ²/w + σ₀² = σ²/w^e`, the ceiling, and the bound by concavity. Easy; last. With it the error of one cell in `thm:fulltable` (from 16).
20. **Done 2026-12-31** (`Core/MeansSuffice.lean`). **Means are enough for any target uncorrelated with the noise** (backs `prop:effective` as widened 2026-12-31): `forall_predMse_meanWeights_le` with `ℓ` constant within each cohort instead of a combination of the levels. The Lean proof already gave it: the theorem is now stated in `ℓ` and in the sum of the weights, and the combination of the levels is the case `ℓ = Lg`.
21. **Done 2027-01-02** (`Models/YearTotals.lean`). **The year totals and the three rules** (backs `thm:yeartotals`, `thm:shockfree`, `thm:yearout` (a), (c) without the limit, `cor:border`). `K = K₀ + ω²·(same year)`, `K₀ ≻ 0`, any histories: `MSE = M₀ + ω²Σp_t²`, the floor, the zero-price test, both bounds, both monotone prices, the border. Short, and for every history: first.
22. **Done 2027-01-02** (`Models/YearTotals.lean`). **The limit of the best rule as `ω² → ∞`** (rest of `thm:yearout` (c)). Holds as printed. The Lean proof is not the printed one by compactness: completing the square bounds both the loss and `(d* − dᶠ)ᵀK₀(d* − dᶠ)` by `Σc_t²/ω²`, `c_t` the value of `K₀dᶠ − ℓ` in year `t`. So the loss falls at least as fast as `1/ω²`, which the book does not say.
23. **Done 2027-01-02** (`Models/RegionShock.lean`). **An error shared within regions** (backs `thm:regionshock`, `cor:both`): `K̄ = diag(τ² + v_j − c_k) + c_k` in blocks, `ℓ = τ²e_j`; by the test. Close to item 13 with `ℓ` changed.
24. **Done 2027-01-02** (`Models/ProportionalVolumes.lean`). **Volumes in proportion** (backs `thm:growth`), holds as printed: the common correction, the three errors, the border as a weighted average.
25. **Done 2027-01-02** (`Models/ShockLoadings.lean`, `Models/ShockCells.lean`). **Loadings: when the shock can be removed; means for all cohorts at once** (back `prop:loadings` (b), (c), `prop:shockmeans`). All hold as printed.
