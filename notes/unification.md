# Unifying the framework: a plan

Owner question, 2026-12-12: "lots of cool extensions, but a bit all over the place; can we unify
and streamline?" This note is the answer and the plan. Each step below is one chat (or a few);
the roadmap (`notes/roadmap.md` §2f) points here.

## 1. Diagnosis

The mathematics is more unified than it looks. The Lean code already has one Core at the level
of `K` (`Core`, `Blup`: covariance `K`, level covariance `L`, design `X`, target `ℓ`), one moment
hub (`Core.Estimates`, `Core.Target`, which the model moment files instantiate), a general
Henderson III / MINQUE theorem (`Model.henderson_unbiased`, `FactorHenderson`), a general
first-order plug-in price (`BlupPrice`, Prasad–Rao `g₃`), and the paper's conclusion already
names the spine ("every departure from the best predictor is an excess MSE", the cost table in
`paper/paper.tex` §Conclusion).

What makes it feel scattered:

1. **Organised by history, not by role.** About 125 flat files in `Credibility/`, several named
   after the question that started them (`CutCurse`, `VcW`, `VcKappa`, `CorrPrice`,
   `ClipHeldOut`). The blueprint's 24 chapters are in the order work happened (`23-kalman` last).
   Four documents, four groupings (layout, blueprint, paper, `FINDINGS.md` index).
2. **Parallel APIs for one idea.** The MSE of a linear rule exists as `BlendMoments.errVar`
   (scalar), `VecBlendMoments.errVar` (vector), `Core.linMse` (common mean) and `Core.predMse`
   (design `X`), bridged by lemmas (`Core.linMse_blendWeight`, `CoreVector` l. 831–931), and each
   extension picks one.
3. **General tools in model namespaces.** Henderson III and `UnbiasedMean`/`UnbiasedCov`
   (`Expectation`) live under `Model` (the `J × T` table). `CrossedEstimation`,
   `LayerEstimation`, `SliceEstimation` do not import them and prove unbiasedness by hand;
   `Shock.CdiagHat`, `Shock.s2Hat` are "not yet derived from `Model.henderson_unbiased`
   (owner, 2026-11-21: at a third instance)": the third instance is long here.
4. **Restricted rules priced one by one.** The blend, Bühlmann–Straub ignoring correlation,
   balance and the common shift, merging and k-means, cohort means, split against matrix layers,
   BF / chain ladder / Benktander, nonnegative weights: each is "the best rule in a smaller class,
   and its price is its `K`-distance to the BLUP" (`Core.linMse_eq_blupWeight_add` is that
   Pythagoras for the common-mean case), but each file proves its own optimum and price.
5. **The estimation cost is general only in part.** `BlupPrice` is at Core level; the first-order
   cross term (`FitStatistics`, `FitCrossTerm`) is for Bühlmann–Straub (the paper's cost table:
   "first order, proved for Bühlmann–Straub").

## 2. The spine

One question: predict a target `t` from data `x` with `E x = Xβ`, `Cov x = K`,
`Cov(x, t) = ℓ`. One identity: for unbiased weights `d`,
`MSE(d) = MSE(d*) + (d − d*)ᵀ K (d − d*)`. Every file is one of seven parts:

| Part | Question | Files today (examples) |
|---|---|---|
| A. Models | which `K`, `L`, and why `K ≻ 0` | `Model`, `Unequal`, `Hierarchical`, `Crossed`, `Factor`, `Season`, `Shock`, `Kalman`, `Layers`, `BenktanderCells`, `Equicorr` |
| B. Best rule and restricted rules | `d*`, and the price of a smaller class | `Core`, `CoreVector`, `Blup`, `Blend`, `Weights`, `BuhlmannStraub`, `Balance*`, `CommonCov`, `CohortMeans`, `Merging`, `KMeans*`, `Benktander`, `NonnegWeights`, `TariffBlend` |
| C. The moments are real | `K`, `L` are true covariances of any variables | `CoreMoments`, `BlupMoments`, `*Moments`, `RandomWeights` |
| D. Fitting `K` | unbiased quadratic estimators, valid (PSD) estimates | `Expectation`, `*Estimation`, `FactorHenderson`, `BenktanderMinque`, `ConeProjection`, `OffDiagonal`, `Damping`, `YearEffect`, `LineResiduals`, `VcW` |
| E. The price of fitting | plug-in against true moments | `PlugIn`, `PlugInMix`, `BlupPrice`, `FitStatistics`, `FitCrossTerm`, `LayerPlugIn`, `CoreTotal`, `CorrPrice`, `NoiseMisstated` |
| F. Choosing from the data | selection, held-out scores | `CrossFit`, `CutCurse`, `ClipHeldOut` |
| G. Beyond second moments | cumulants, variance functions, distribution layer | `Cumulants`, `VcKappa`, `VarianceFunction`, `VarianceBlend`, every `*Normal` (also `PreTestNormal`, `CutCurseNormal`), `PlugInSymmetric`, `Linex*`, `FreqSev…` conjugate files |

Corrected in U0 (2026-12-12), after classifying every file (`notes/layout.md`) and Finding
(`FINDINGS.md` index): `CoreVector` is Core at the vector level, so B, not A; `CohortMeans` is the
price of a restricted class (aggregating), so B; `Damping` shrinks fitted `ŝᵢⱼ`, so D, not B; G
holds every distribution-layer file, whatever its question (`PreTestNormal` is G, not F). Files
that fit two parts are listed at the end of `notes/layout.md`.

A new extension then answers one line: which part, and which general result it instantiates.

## 3. Steps

Order: U0 first (cheap, fixes navigation and checks this table); then the Lean steps U1–U4,
one chat each, `lake build` after every change; U5–U6 last, when no other Lean chat runs, since
moving files touches every import. Nothing goes above the `K` level (no L² projections).
From 2026-12-12 the refactor steps follow §5 (health over compatibility): replace, don't twin.

- **U0. The map** (Default, Sonnet). Classify every file and every Finding into parts A–G (a
  `Part` column in `notes/layout.md` and in the `FINDINGS.md` index); flag files that fit no part
  or two. Add the spine (§2 above, shortened) to the top of `notes/layout.md` and to the
  blueprint intro (`00-intro.tex`). Propose to the owner one line for CLAUDE.md's "New extension"
  rule ("name its part"); the owner edits steering files.
- **U1. Fitting `K`, generic** (lean, Opus). Move Henderson III / MINQUE and
  `UnbiasedMean`/`UnbiasedCov` from `Model` to a Core-level statement: data `x` with
  `E x = Xβ`, `Cov x = Σₗ θₗ Vₗ`, invariant forms. Keep `Model.henderson_unbiased` as a
  corollary. Then, one per chat (Sonnet once the general statement exists): `Shock.CdiagHat`,
  `Shock.s2Hat`; `CrossedEstimation`; `LayerEstimation`, `SliceEstimation`;
  `UnequalEstimation`. A file whose estimator is not of that form gets a line saying why.
  *Status 2026-12-12:* the generic statement is done: `Credibility/Core/CoreHenderson.lean`
  (`Core.quad`, `Core.EcovMean`, `Core.UnbiasedMean`, `Core.linCov`, `Core.henderson_unbiased`,
  any finite index `n`); `Model.henderson_unbiased` is its `n = J × T` case, and
  `Model.UnbiasedMean` is `Core.UnbiasedMean` by `Iff.rfl` (`Model.unbiasedMean_iff_core`).
  *Second part, 2026-12-12:* the general tools are at Core level too (`CoreHenderson.lean`, any
  `n`): `EcovMean_congr`, `quad_mulVec`, `dotProduct_mulVec_self_eq_zero_iff`, `ecovMean_eq_iff`,
  `UnbiasedMean.{unique, congr, add, const_mul, sum, of_mul}`, `unbiasedMean_mul`, and the moment
  layer `integral_quad_of_mean`, `UnbiasedMean.integral_eq`. Each `Model` twin keeps its statement
  and is a one-line use of the Core version (`Model.Ecov_congr` too, via `EcovMean_congr`).
  Blueprint: `thm:core_unbiased_mean` (06-estimation), `thm:core_integral_quad_mean`
  (10-moments).
  *Third part, `LayerEstimation`, 2026-12-12:* both estimators are of the form (quadratic in the
  cells, mean `Xβ`, `K` linear in `(Λ, S)`): `Ŝ` and `Λ̂` are `Core.UnbiasedMean` instances on their
  own index `Idx` (observed cells × layers, any `T`): `withinSI_unbiased`, `lambdaHatI_unbiased`
  (`layerCov_eq_linCov`: the table is `Core.linCov`). New at Core level, in `CoreHenderson`:
  `Core.unbiasedMean_weighted_spread`, the weighted sum of squares of linear estimates that share
  one estimand (`Σₜ vₜ(aₜ − ā)(bₜ − b̄)` is unbiased for `(1/2V)ΣΣ vₜvₛ cov(ℓₜ − ℓₛ, ℓ'ₜ − ℓ'ₛ)`);
  `Ŝ` is its use over the cells of a cohort, the spread inside `Λ̂` over the cohort means. It is the
  generic form of Bühlmann–Straub's two sums of squares, so the scalar `Model` estimators
  (`Estimation`, `BuhlmannStraub`) and `SliceEstimation`'s `σ̂ₖ²`, `Λ̂` are candidates to become
  its corollaries. `Cells.lambdaHat_unbiased` is now `UnbiasedMean.integral_eq` of the Core
  statement (the old proof via `CoreVector.integral_correctedLambda` is gone); `withinS_unbiased`
  too since U1c (2026-12-12), both through `Cells.integral_cellData` (they take `Fintype P`, the
  index needs it). Not of the form:
  `cohortMean` (linear, an input) and the PSD projection of `Λ̂` (nonlinear).
  *Fourth part, `SliceEstimation`, 2026-12-12:* both `σ̂ₖ²` and `Λ̂` (any weights `π`, `Σπ = 1`) are of
  the form, on `LayerEstimation.Idx` (cells × slices) with the table `sliceCov` (`sliceCov_eq_linCov`:
  linear in `(Λ, σ²)`). `layerCov` does not hold the whole data: it has one volume per cell, a slice
  has its own `vⱼₜₖ`; but one slice alone is a one-layer `Cells`. So `σ̂ₖ²` is
  `LayerEstimation.withinSI_unbiased_common` restricted to the sub-index (`sigmaHatI_unbiased`), and
  `Λ̂` is `Core.unbiasedMean_weighted_spread` over the months with the chain-ladder ultimates `yⱼₖ`
  as the estimates (`spreadSI_unbiased`, new table-level `bil_ymv`: `cov(yⱼₖ, yᵢᵣ) =
  δⱼᵢ(Λₖᵣ + δₖᵣσₖ²/vⱼₖ)`) less `σ̂ₖ²` (`lambdaHatSI_unbiased`). New at Core level, in
  `CoreHenderson`: `Core.UnbiasedMean.comap` (restriction to a sub-index: `f` unbiased for the
  restricted table and design makes `y ↦ f (y ∘ φ)` unbiased), the one tool that lets a sub-model's
  estimator be reused inside a larger one. `Slices.sigmaHat_unbiased` and `Slices.lambdaHat_unbiased`
  are `UnbiasedMean.integral_eq` of the two instances since U1c (2026-12-12), through
  `Slices.integral_sliceData` (they take `Fintype P`; the old moment route `Slices.cov_lin`,
  `integral_y`, `cov_y`, `slice` … is deleted: `bil_ymv` is `cov_y` at table level). Not of the
  form: the ultimates `yⱼₖ`.
  *Fifth part, `Shock`, 2026-12-12:* every estimator is of the form, with no exception: the table
  is linear in `(C, s², τ²)` once `w` is known (`shockCov_eq_linCov`; raw table `shockCov`, defined for
  any real parameters) and the mean is one number (`oneMean`). So `unbiasedMean_res`,
  `crossHat_`, `sqSum_`, `CdiagHat_`, `s2Hat_`, `CHat_`, `between_`, `errCovHat_`, `tauHat_`, `KHat_unbiasedMean`
  are `Core.UnbiasedMean (shockCov M.w C s2 τ2) (oneMean J T)` for **every** real `(C, s2, τ2)`
  (`C ⪰ 0` and the signs are never used); the index is the data's own `J × T` (no sub-index: the
  between-cohort sums use all cohorts, and a per-cohort `comap` would only restate the same
  `unbiasedMean_mul`). The proofs are the old ones with `Model.UnbiasedCov.*` replaced by
  `Core.unbiasedMean_mul` and `Core.UnbiasedMean.{congr, add, const_mul, sum}`; each `Shock.*_unbiased`
  keeps its statement and is `unbiasedCov_of_mean` of the Core one. New raw definitions `covOf`,
  `errCovOf` (`K`, `Σ` at any parameters; `covOf_eq`: `K = Σ + τ²I`). The only negative result,
  `not_unbiased_s2_of_const`, is not an estimator of another shape: no form at all is unbiased
  (identifiability). Not derived from `Core.henderson_unbiased` (the closed forms are Cramer's
  rule on two weightings, a Henderson system with `A = 0`; deriving them is a third-instance
  question, `FactorHenderson`).
  *Sixth part, `CrossedEstimation`, 2026-12-12:* every estimator is of the form, with no exception:
  the table is linear in `(N, α², β², γ²)` once the volumes `w` are known (`crossedCov_eq_linCov`;
  raw table `crossedCov`, for **any** real noise table `N`, the thesis being `Nᵢⱼ = σᵢσⱼρᵢⱼ`) and the
  mean is one number (`oneMean`, moved from `Shock` to `Expectation` since two files now share it).
  `sigRhoHat`, `pairHat`, the pools, `crossed_unbiasedMean` (α̂², β̂², γ̂²) and `anovaStat` are
  `Core.UnbiasedMean (crossedCov row col w N α2 β2 γ2) (oneMean J T)` on the data's own `J × T`
  (`sigRhoHat_unbiasedMean`, `pairHat_unbiasedMean`, `pairPool_`, `sameRowPool_`, `sameColPool_`,
  `crossPool_`, `crossed_unbiasedMean`, `anovaStat_unbiasedMean`). The residual-product step is new
  and proved from `Core.unbiasedMean_mul` alone: a residual is a linear form on one cohort with
  coefficients summing to zero, so the levels and the mean drop out and only the noise remains
  (`unbiasedMean_res`, `qHat_unbiasedMean`; `sigRhoHat` has expectation `(Sᵢⱼ/(wᵢ*wⱼ*))Nᵢⱼ`);
  `(μ̂ᵢ − μ̂ⱼ)²` is a product of two such forms with expectation `Kᵢᵢ + Kⱼⱼ − Kᵢⱼ − Kⱼᵢ`
  (`muHat_sub_sq_unbiasedMean`), and subtracting the three noise estimators in `pairHat` leaves the
  levels. The pair estimators need `N` symmetric; the `Model` versions get it from `ρ_symm`
  (`noiseTable_symm`). *U1c (2026-12-12): the `Model.*_unbiasedX` twins, `Model.UnbiasedX` and
  `unbiasedX_of` (thesis expectation shifted by the noise-free patterns) are deleted; the thesis
  case is the Core theorem at `N = σσρ` (`obsCovX_eq_crossedCov`: `obsCovX` is `crossedCov` at
  `σⱼₜ = σⱼ/√wⱼₜ`), and the Goulet corollaries are `anovaStat_row_`, `anovaStat_grand_unbiasedMean`
  (+ `_of_uncorr`) at the Core level.* Not used: `Core.unbiasedMean_weighted_spread` (the ANOVA
  statistic's spread is rewritten as pair differences by the existing
  `Finset.sum_mul_sq_sub_noise_eq_pairs`, the weights `uₖuₗ/(2U²)` being pair weights, not cohort
  volumes of one estimand); the cohort-form pattern (`cohortForm`, `sum_cohort_pair`: a linear
  form on one cohort, and the double sum collapsing to that cohort) is the second instance, after
  the local `hpair` in `Shock.unbiasedMean_res`; the third is `UnequalEstimation` (seventh part),
  where it is lifted to `CoreHenderson`.
  *Seventh part, `UnequalEstimation`, 2026-12-12:* every estimator is of the form, with no exception:
  the table is linear in `(N, τ²)` once the volumes `w` are known (`unequalCov_eq_linCov`; raw table
  `unequalCov`, for **any** real noise table `N` and `τ²`, the thesis being `Nᵢⱼ = σᵢσⱼρᵢⱼ`,
  `cov_eq_unequalCov`) and the mean is one number (`oneMean`). Observed periods `Tⱼ ⊆ T` cost
  nothing: the table lives on all of `J × T`, and the cohort forms (`aw`, `cRes`) have zero
  coefficients outside `Tⱼ`. `qHat`, `sigRhoHat`, `cHat`, `commonCovHat`, `rhoPooled`, `tauHat`,
  `KHat`, `sigCommon`, `cHatCommon`, `tauHatCommon` are `Core.UnbiasedMean (unequalCov w N τ²)
  (oneMean J T)` on the data's own index (`qHat_unbiasedMean`, `sigRhoHat_unbiasedMean`, …,
  `tauHatCommon_unbiasedMean`); `Core.unbiasedMean_mul` is the only probabilistic step (a residual is
  a cohort form with coefficients summing to zero, `unbiasedMean_res`). The ratios are not
  exceptions: `sigRhoHat` divides by `den`, a constant of `w`, and `rhoPooled` by the **given**
  `Σ σᵢσⱼ(nᵢⱼ + Sᵢⱼ²/(wᵢ*wⱼ*))`; only plugging *estimated* `σ̃ⱼ` there (the app) leaves the quadratic
  forms. `tauHat` needs only `w** − Σ wⱼ*²/w** ≠ 0` (`wall_sub_ne_zero`: `J ≥ 2`) and no symmetry of
  `N` (`tau_alg`: `Σⱼ xⱼ(E dⱼ² − cⱼ) = τ²(1 − Σ xₖ²)` for any noise covariances). The
  thesis form of each (`Unequal.*_unbiased`, `Model.*_unbiased`) was deleted in U1c: the thesis table is
  `N = σσρ` (`cov_eq_unequalCov`);
  `muCov_eq`: `Sᵢⱼ/(wᵢ*wⱼ*)·Nᵢⱼ = σ²ᵢⱼρᵢⱼ` (`σ2ρ_special`). `unbiased_dev` (any `σ`, not the
  special case) is untouched: its table is `M.cov` with general `σ`, not `unequalCov`.
  Lifted to `CoreHenderson`: `Core.cohortForm`, `sum_cohortForm_mul`, `sum_cohortForm`,
  `sum_cohort_pair` (from `CrossedEstimation`); `LineResiduals` uses it (its own copy was deleted 2026-12-13). **Open third instances, for a refactor chat (Opus: design):**
  (a) the residual-product step now exists three times (`Shock`, `Model`, `Unequal`:
  `unbiasedMean_res`, `sum_cRes`, `qHat_unbiasedMean`, `sigRhoHat_unbiasedMean`; `progress.py
  --dupes` lists them): one lemma for tables of shape `[p.2 = q.2]·n(p.1, q.1, p.2) + L(p.1, q.1)`
  and cohort forms with coefficients summing to zero would serve all three; (b) `Shock.sum_sq_lt_one`
  and `Unequal.wall_sub_ne_zero` prove the same fact (`Σ xₖ² < 1`, shares of `J ≥ 2` cohorts).
  *Refactor of (a) and (b), 2026-12-12:* (a) is `Core.unbiasedMean_res` (`CoreHenderson`, next to
  `cohortForm`): for a table with `C((i,t),(j,s)) = [t = s]·n(i, j, t) + L(i, j)` (given as a
  hypothesis, so `crossedCov`/`unequalCov` with `√(wᵢₜwⱼₛ)` qualify) and two cohort forms, the first
  with `Σ cₛ = 0`, the product is unbiased for `Σₛ cₛdₛn(i, j, s)` under `oneMean` (moved from
  `Expectation` to `CoreHenderson` to state it). `Shock.`, `Model.` and `Unequal.unbiasedMean_res`
  are its corollaries with unchanged statements (blueprint `thm:core_cohort_res`, 06-estimation); the
  second form's hypothesis `Σ dₛ = 0` is no longer needed (`_hj`, kept in the statements). (b)
  `Unequal.wall_sub_ne_zero` now uses `Shock.sum_sq_lt_one` (`UnequalEstimation` imports `Shock`).
  *Closed 2026-12-12:* the `Model.`/`Unequal.` pairs `sum_cRes`, `sum_cRes_mul`,
  `sum_cohortForm_cRes`, `sum_aw`, `qHat_unbiasedMean`, `sigRhoHat_unbiasedMean` are corollaries of
  `Core.` lemmas on given observed sets `obs j` and any table `[t = s]Nᵢⱼ/√(wᵢₜwⱼₛ) + Lᵢⱼ`
  (`CoreHenderson` §ObservedSets, blueprint `thm:core_obs_res`): `Unequal` by `obs = M.obs`
  (definitional), `Model` by `obs = univ` with bridges `cRes_eq_core`, `sqrtSum_eq_core`,
  `qHat_eq_core`, `core_count_univ` (`T - 2`). Statements unchanged.
  This closes the per-file list of U1; open: the scalar `Estimation` / `BuhlmannStraub` estimators
  as `Core.unbiasedMean_weighted_spread` corollaries (third part), and `Hierarchical.lean`'s
  `unbiasedG_of` (not on the list; same form with group effects).
  Next: U2.
- **U2. Restricted classes, generic** (lean, Opus for the statement). At `predMse` level: for an
  affine class of unbiased weights `d₀ + Aθ`, the best `θ` solves the normal equations in the
  `K`-metric, and every rule in the class costs `MSE(d*) + ‖d_best − d*‖²_K + ‖d − d_best‖²_K`.
  Check first what `Blup.lean` §"Restricted predictors" and `Core.blendWeight_bestZ_optimal`
  already give. Then corollaries (Sonnet, one per chat): the blend, Bühlmann–Straub ignoring
  correlation, the balanced correction, cohort means (`CohortMeans`), split against matrix
  layers (`Layers`), Benktander's CL weight.
  *Done 2026-12-13 (U2):* the general statement is `Blup.lean` §"Restricted classes":
  `predMse_eq_add_of_orthogonal` (Pythagoras, bare: `(d - e)ᵀ(Ke - ℓ) = 0`; `predMse_eq_add_of_normal`
  is now its case), `predMse_affine_eq_add` / `_le` (family `d₀ + Aθ`, normal equations
  `Aᵀ(K(d₀ + Aθ*) - ℓ) = 0` ⇒ excess `‖A(θ - θ*)‖²_K`; `K ⪰ 0` suffices, no invertibility, so a
  degenerate direction such as balance's `S₂ = 0` is covered), `affineBest` / `affineBest_normal`
  (`θ* = (AᵀKA)⁻¹Aᵀ(ℓ - Kd₀)`), `predMse_affine_eq_blup_add` (family inside the unbiased weights:
  BLUP error + price of the class + distance in the class), `predMse_add_smul_eq_add` (one
  direction). Blueprint `thm:Blup_affine`, `cor:Blup_affine_price`. Corollaries now:
  `BlendMoments.errVar_eq` (eq. (7): the blends are the direction `(1, -1)` from `(0, 1)` on
  `(μ̂ⱼ, μ̂)`, `errVar_eq_predMse`), so `bestZ_optimal`/`_unique`, `Benktander.bestZ_optimal` and
  `Core.blendWeight_bestZ_optimal` go through it unchanged; `Core.bestBalanced_optimal` (the loss
  `Σφⱼ MSEⱼ` is `predMse` in `z` with metric `diag(φⱼgⱼ)`, `sum_errVar_eq_predMse`; its own
  completed-square step deleted); `Core.bestCorrection_optimal` (Wang–Fuller–Qu: metric `V diag φ`,
  design `u`, `predMse_eq_add_of_normal`; its own `hsplit` deleted). Not converted, with reason:
  `VecBlendMoments.errVar_eq` (a Loewner-order matrix parabola, stronger than any scalar `predMse`;
  `Layers.matrix_le_split`/`_unsplit` are already one-line corollaries of it); `CohortMeans` (already
  `Core.predMse_aggregate_eq_blup_add`, the linear class `Ac` *with* the unbiasedness constraint,
  i.e. a BLUP on `AᵀKA`); Bühlmann–Straub ignoring correlation (`linMse_ignoreCorr_le`: working-`K`
  weights, a Kantorovich bound, not a family). `Core.linMse_eq_add_of_mulVec` (a twin of
  `predMse_eq_add_of_normal` at `X = 1`) was removed in U3.
  Lean lines 44,070 → 44,213, theorems 2,153 → 2,161, backlog 9/98 → 9/98. The growth is the new
  general section (≈100 lines with docstrings: the restricted-class theorem and the price of a class
  did not exist) plus two bridges (`errVar_eq_predMse`, `sum_errVar_eq_predMse`): the per-file
  proofs it replaces were 4–6-line completed squares, so each conversion costs about what it saves.
  The gain is that the next restricted rule is a normal equation, not a file.
- **U3. One MSE primitive** (lean, Sonnet, after U2). `Core.predMse` is the primitive;
  `Core.linMse` is its case `X = 1`, `ℓ = Lⱼ`; `BlendMoments.errVar` and
  `VecBlendMoments.errVar` keep their thesis-facing statements, proved from it. Clears part of
  the refactoring backlog in `PROGRESS.md` (`blup_congr`, `blup_optimal`, `blend_eq`).
  *Done 2026-12-13.* `Core.linMse` deleted: its 200 uses are `predMse K (L j) (L j j) d`
  (`linMse_*` lemma names kept, they are statements, not twins; `linMse_eq_blupWeight_add` is now
  `predMse_eq_blupWeight_add`, `predMse_eq_blup_add` at `X = 1`). `linMse_eq_add_of_mulVec` deleted;
  `eq_blupWeight_of_mulVec` (moved from `Crossed.lean` to `Core.lean`) is `eq_blup_of_normal` at
  `X = 1`, and `blendWeight_eq_blupWeight_iff` uses it. Backlog groups: `Factor.blup_optimal` /
  `predMse_blup` are now direct corollaries of the Core ones; `Factor.blup_congr` (equal tables, a
  different statement) is `blup_eq_of_obsCov_eq`; `Benktander.blend_eq` (an identity of reals) is
  `blend_eq_affine`. Not converted: `VecBlendMoments.errVar_eq` (as in U2: a matrix identity over
  fixed matrices, proved by `noncomm_ring`; deriving it from the scalar `predMse` would need a
  polarization step that costs more than the 8 lines it replaces); `CoreVector.linMse` (matrix-valued,
  stays the matrix version). Lean lines −30, theorems 2,161 → 2,160, backlog 9/98 → 5/96.
- **U4. The cross term beyond Bühlmann–Straub** (lean, Opus; exploration until U4a says it is
  feasible). U4a: decide whether `FitCrossTerm`'s first-order `2E[AB]` lifts to `Core.Target`
  with any `K` and an unbiased `K̂` quadratic in the data (needs fourth moments, `Cumulants`). If
  yes, the cost table's "Estimation" row becomes general; if not, log why in `FINDINGS.md`.
- **U5. Folders by part** (lean, Sonnet, no other Lean chat running). `Credibility/Core/`,
  `Models/`, `Moments/`, `Fitting/`, `Price/`, `Selection/`, `Reserving/`, `Distribution/`
  (the `*Normal`, conjugate and LINEX files: the optional distribution layer, visibly apart).
  Module paths change, declaration names do not (so handbook and blueprint `\lean{}` links stay).
  Check the scripts walk subfolders (they do for `ForMathlib/`), regenerate `PROGRESS.md`, and
  tag a major release, since `require` users see new module paths. Optional, owner decides:
  rename story-named files (`CutCurse` → `Selection/DataChosenCut`, …).
- **U6. Blueprint and documents by part** (Default, Sonnet, after U5). Group the blueprint's
  chapters under seven `\part`s in the order of §2 (chapters keep their files); the paper's
  sections already follow roughly this order: check §8 "Extensions" against parts A and B and
  note mismatches in `paper/outline.md` Pending.

## 4. What this does not change

The breadth stays: the extensions are the project's value. No statement is weakened, no
distributional assumption enters the core, Findings keep their numbers. The gain is that each
extension reads as "a `K` in part A, priced by the general results of B–E", and that the next
estimator, restricted rule or plug-in price is a corollary, not a file.

## 5. Review after U0–U1: health over compatibility (owner, 2026-12-12)

U0 and U1 got the mathematics right: one `Core.UnbiasedMean` and one Henderson III for any index,
estimators that now hold for any noise table, one residual step for Shock, Crossed and Unequal.
But they were done additively. Between the plan (`711964b`) and the Mathlib bump (`a279ec6`):
Lean lines 42,768 → 45,039, theorems 2,112 → 2,254, open name clashes in `PROGRESS.md`'s backlog
10/96 → 15/123. A unification that grows the code is a sign of twins:
- every crossed estimator now has two theorems, `foo_unbiasedMean` (Core) and `foo_unbiasedX`
  (the old `Model.UnbiasedX` form, kept as a corollary); the same in `Shock` and
  `UnequalEstimation` (theorem counts 37 → 53, 27 → 53);
- `LayerEstimation` keeps its old random-variable route (`cov_lin`, `integral_within_cohort`,
  `withinS_unbiased`) beside the new Core instances (`withinSI_unbiased`, `lambdaHatI_unbiased`)
  (U1c: `Cells.withinS_unbiased` is now the Core instance; the `Hetero` moment lemmas stay, they
  serve `LayerLimits`);
- `Model.UnbiasedMean` survives as `Iff.rfl` to the Core one (deleted in U1c, see below).

The cause was the plan and the rules, not the chats: the plan said "keep as corollary",
"statements unchanged", and CLAUDE.md's "Thesis-facing theorems keep their exact statements"
was read as "every existing theorem is frozen".

**What is frozen, what is not** (proposed CLAUDE.md wording, owner to approve):
- *Frozen (the spec):* the mathematical claim of each thesis result (equation numbers in its
  docstring), each Finding's claim and number, no weakening, no distributional assumption in the
  core.
- *Not frozen (the code):* the Lean form of a statement (which predicate, which index type, which
  namespace), names, files, intermediate lemmas and extension theorems. A refactor states the
  claim once, in its general form, and deletes the old form; blueprint, handbook, paper
  concordance and app comments follow the new name (the check scripts find every broken link).
  A thesis result keeps a declaration with its equation number only where the general statement
  does not read as that equation.
- *Measure:* a refactor commit reports Lean lines, theorem count and the backlog line of
  `PROGRESS.md`; a step that grows them says why in its message.

**Revised steps** (before U2):
- **U1c. Remove the twins** (lean, Sonnet; one file per chat or one commit per file; `CrossedEstimation` family, `Shock`, `UnequalEstimation`, `Estimation`, `LayerEstimation`, `SliceEstimation` and `Expectation` done 2026-12-12):
  `CrossedEstimation` (+ `CrossedMoments`, `CrossedPoolWeights`, `CrossedSmall`, which cite
  `_unbiasedX`), `Shock`, `UnequalEstimation` + `Estimation` (the `Unequal.*_unbiased` and
  `Model.*_unbiased` twins are gone; `Model.unbiased_of_mean` was the bridge for `Hierarchical.lean` and
  `tauHatBS_unbiased_*` until U1d), `LayerEstimation` /
  `SliceEstimation` (`Cells.withinS_unbiased` and `Slices.sigmaHat_unbiased`, `lambdaHat_unbiased`
  from the Core instances via `Core.UnbiasedMean.integral_eq`; the `Slices` moment route deleted,
  `Slices.vtot_pos` merged into `LayerEstimation.vtot_pos`. Kept: `Hetero`'s moment lemmas, which
  `LayerLimits` needs for cards whose moments differ: not a `Core.UnbiasedMean` statement, the
  table has a `Λⱼ`, `Sⱼ` per cohort. Open: a per-cohort `layerCov` would let `Hetero.withinS_integral`
  be a Core statement too, and then `Cells.withinS_unbiased` its case; design question for a
  refactor chat), `Expectation` (done:
  `Model.UnbiasedMean`, `UnbiasedCov` and their lemmas are gone; `Unbiasedφ`/`UnbiasedG` are
  `Core.UnbiasedMean` at `oneMean J T`; `Model.unbiasedMean_diff_mul` and `unbiasedMean_add_design` stay for
  `FactorEstimation` / `FactorHenderson`; `UnbiasedX` was already gone). Repoint
  about 30 references in blueprint, handbook and paper. Target: net fewer lines and theorems.
- **U1d** (done 2026-12-12): `tauHatBS_unbiased_*`, `unbiased_dev`,
  `Hierarchical.unbiasedG_of`, `sigRhoHat_unbiasedG`, `tauHat_unbiasedG`, `pairHat_unbiased` are stated as
  `Core.UnbiasedMean M.cov (oneMean J T)`; `Model.unbiased_of_mean`, `Unequal.unbiased_iff_mean` and the
  `Model.Unbiased` wrapper are deleted (one `rw [hcov]` with `hcov : M.cov = unequalCov …` per proof).
  `Model.unbiased_mul` stays, in Core form.
- **Measured after U1c–U1d** (2026-12-12, commit `1ccf930`): Lean lines 42,768 (plan, `711964b`)
  → 45,039 (U1 peak) → 44,323; theorems 2,112 → 2,254 → 2,175; backlog 10/96 → 15/123 → 10/100.
  Twin removal took back about a third of U1's growth. What remains is partly real (`CoreHenderson`,
  710 lines; estimators now hold for any noise table, which needs a table-is-linear lemma per
  model) and partly a second tax, **twin definitions**: an estimator defined both on random
  variables and on a data vector, joined by bridges (`LayerEstimation`: `withinS`/`withinSI`,
  `lambdaHat`/`lambdaHatI`, `cohortMean_eq`, `withinS_eq`, `lambdaHat_eq`, and the random-variable
  route kept for `LayerLimits`; `CrossedEstimation`: `cRes_eq_core`, `sqrtSum_eq_core`,
  `qHat_eq_core`, `core_count_univ`; `FactorHenderson.henderson_eq_core`). Per file:
  `LayerEstimation` 356 → 781, `SliceEstimation` 266 → 527, `CrossedEstimation` 376 → 654.
- **U1e. One definition per estimator** (lean, Opus to design the `LayerEstimation` /
  `LayerLimits` part, which is the per-cohort `layerCov` question above; the rest Sonnet): each
  estimator is defined once, as a function of the data vector; its random version is that function
  applied to the cells (`cellData`), and its expectation comes from one generic lemma
  (`Core.UnbiasedMean.integral_eq`), not a per-file route. Model-level definitions that duplicate a
  Core one become the Core one (`abbrev` or direct use), so no `_eq_core` bridge is needed.
  Also: one index type and its sum lemmas (`Idx`, `sum_idx`, `sum_cmv`) shared by
  `LayerEstimation`, `SliceEstimation` and `LineResidualsMoments` if they repeat. Target:
  the estimation files back near their pre-U1 size.
  Islands: a bridge goes by making it unnecessary (the model uses the Core definition), never by
  deleting it while two definitions remain, which would cut the model's estimator off from the Core
  theorem. Blueprint edges that named a bridge are repointed to the Core node; run
  `scripts/blueprint_check.py --components` (CI fails on any island; 983 nodes, one component on
  2026-12-12). `SliceEstimation.lambdaHat_eq` (`lem:SE_lambdaHat_eq`, Finding 83's form) is content,
  not a bridge.
  *Status 2026-12-12, layer family done:* `layerCov` has a `Λⱼ`, `Sⱼ` per cohort (linear in them,
  `layerCov_eq_linCov` over `Bool × J × P × P`); `withinSI_unbiased` is unbiased for the pooled `S̄`
  (`sbar`), `lambdaHatI_unbiased` for Finding 96's value without the means term; the common case is
  `sbar_const` and one line. New in `CoreHenderson`: `UnbiasedMean.integral_eq_add` (cells with *any*
  means `μ`: `E f = θ + f(μ)`) and `apply_mulVec_eq_zero` (`f(Xβ) = 0`), so `Hetero.integral_cellData`
  is the one random-variable lemma and Finding 96's means term is `Λ̂` at the cards' means. Deleted:
  `cohortMean`, `withinSum`, `withinS`, `lambdaHat` (random), `Hetero`'s ten moment lemmas,
  `cohortMean_eq`, `withinS_eq`, `lambdaHat_eq`, `Cells.integral_cellData`, `sum_idx`, `sum_div_vtot`;
  in `SliceEstimation`: `y`, `sigmaHat`, `noiseHat`, `lambdaHat` (random) and the bridges
  `sigmaHat_eq_sigmaHatI`, `y_eq_yI`, `lambdaHat_eq_lambdaHatSI`; `lambdaHat_eq` now says `lambdaHatSI`
  is `CoreVector.correctedLambda`. `LayerEstimation` 781 → 600, `SliceEstimation` 527 → 468, `LayerLimits` 177 → 148 lines; blueprint
  983 → 981 nodes, one component. Open: `LineResidualsMoments` (its `Λ̂` still goes through
  `CoreVector.integral_correctedLambda` on random variables, index `J × T`, no `Idx` repeat).
  *Status 2026-12-13, bridges gone:* `FactorHenderson.linTable`, `hendersonMat`, `henderson` are
  abbreviations of `Core.linCov`, `Core.hendersonMat`, `Core.henderson` (`henderson_eq_core`,
  `linTable_eq_linCov` deleted). `Model.wtot`, `muHat`, `sqrtSum`, `qHat`, `cRes`, `aw` are
  abbreviations of the Core definitions with `obs = fun _ => univ`; `cRes_eq_core`, `sqrtSum_eq_core`,
  `qHat_eq_core`, `core_count_univ` are deleted, and what remains is the plain form of a sum over
  `univ` as `Core.sqrtSum_univ`, `qHat_univ`, `aw_univ`, `cRes_univ`, `count_univ` (`T - 2`, needs
  `wⱼ* ≠ 0`; the only place `σ²ᵢⱼρᵢⱼ^`'s `T - 2` meets the Core's `nᵢⱼ`). *Closed 2026-12-13, eq. (39)
  defined once:* `Core.wall`, `cHat`, `tauHat`, `KHat`, `commonCovHat`, `rhoPooled`, `sigCommon`,
  `cHatCommon`, `tauHatCommon` (`CoreHenderson` §ObservedSets, beside `Core.sigRhoHat`); every
  `Unequal.*` estimator (`wtot` … `cRes` too) is an abbreviation at `obs = M.obs`, every `Model.*` one
  at `obs = univ`, so `M.toUnequal.sigRhoHat w = sigRhoHat w` is `rfl`. `Model.sigRhoHat` is now
  `Core.sigRhoHat`; eq. (39) as printed (`T - 2`) is the theorem `Model.sigRhoHat_eq` (`w > 0`;
  blueprint `lem:sigRhoHat_eq`): the definitions differ only where some `wⱼ* = 0`, and every claim
  about them assumes `w > 0`. Deleted: `toUnequal_wtot`, `_wall`, `_muHat`, `_sqrtSum`,
  `_sigRhoHat`, `_tauHat`, `Unequal.count_of_full` (= `Core.count_univ`). Lean lines 44,072 →
  44,070, theorems 2,159 → 2,153, backlog 9/98 → 9/98 (the nine new Core definitions, 55 lines,
  cost what the deleted bodies and bridges saved).
  *Status 2026-12-13, lines on data:* `LineResidualsMoments` has no random variables left. `coef`,
  `noiseHat`, `lambdaHat` (`CoreVector.correctedLambda` at the data) are functions of the data
  vector; `unbiasedMean_lambdaHat` / `_pooled` say each entry of `Λ̂` is `Core.UnbiasedMean` for
  `Λₚᵣ` under `lineLevelCov = lineCov + D(I ⊗ Λ)Dᵀ` and the common-line design `D·stack` (not
  `blockDesign U` alone: with a free line per cohort the spread is not unbiased for `Λ`); the spread
  is `Core.unbiasedMean_weighted_spread`, its covariance `bil_fitW`. New hypothesis `Λᵀ = Λ` (the RV
  form derived it from the covariances; needed by `unbiasedMean_add_design`). Deleted: `LineData`
  and its `coef`, `memLp_coef`, `integral_coef`, `cov_coef`, `transpose_levelM`,
  `integrable_of_unbiasedMean`, `integral_correctedLambda_lines` / `_pooled`. Kept:
  `CoreVector.integral_correctedLambda` (any vector estimates, any `N̂`; handbook `res:vecSpread`),
  now with no Lean caller. `LineResidualsMoments` 215 → 228 lines (the spread's mean is now computed
  at table level, 2 theorems fewer). *Twins closed 2026-12-13:* `Model.quad` is `export Core (quad)` (no own definition); `LineResiduals.cohortForm`, `cohortForm_sum` deleted for `Core.cohortForm`, `Core.sum_cohortForm_mul`.
- **U2–U3** as in §3, with §5's rules: the per-file optimum proofs of the blend, balance,
  layers and Benktander are replaced by the general restricted-class theorem, not kept beside it.
- **U5** (folders) can move earlier: once names and namespaces may change, it is one mechanical
  chat; do it right after U1c, while few other chats run.
