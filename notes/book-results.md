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
| Prop. `prop:means` | `forall_predMse_meanWeights_le` (`Core/MeansSuffice.lean`): any years, any `L ⪰ 0`, any combination of the levels, `σ² ≥ 0`; the thesis's model with year correlation: `Core/CohortMeans.lean` | the covariance matrix of the cells is given as numbers, not derived from random variables |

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
