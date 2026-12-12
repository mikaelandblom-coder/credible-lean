# Layout of `Credibility/`

Moved out of `CLAUDE.md` (2026-12-03) to keep the per-turn prompt short. Read this when you need
to find which file holds a topic; each file's module docstring has the details and Lean names.

- Thesis §2: `Blend` (§2.1.1, eq. 7), `Data` (§2.3, eq. 16), `Model` (§2.3–2.5,
  `K`, eqs. 21, 22, 26), `Weights` (§2.5, eqs. 23–25), `Core` (§2.5 at the `K`
  level, eq. 26; balance §2.9), `BalanceShift` (the common balance shift loses at most the
  blend's price against the BLUP), `BuhlmannStraub` (§2.6, eqs. 28–30),
  `TwoCohorts` (§2.7, eq. 32), `Expectation` (§2.8, expectation of quadratic
  estimators), `Estimation` (§2.8, eqs. 37–41), `Balance` (§2.9).
- Unequal lengths `Tⱼ`: `Unequal`, `UnequalEstimation`, `UnequalMoments`.
- Cells vs cohort means: `CohortMeans` (the cell covariance `K̄` over `J × T`, `K̄ ≻ 0` from `ρ ≻ 0`; the exact price of aggregating to cohort means; lossless when `σᵢₜ/σⱼₜ` is constant in `t` for correlated pairs; Finding 92).
- Moment layer: `CoreMoments`, `Moments`, `RandomWeights`, `Cumulants`
  (variance of quadratic estimators, order four), `VcW` (the app's `Wⱼ`, `β̂²`), `NoiseMisstated` (plugging a wrong noise variance into `z`: the loss is asymmetric, Finding 95), `VcKappa` (`Var σ̂ⱼ²` under a
  compound-Poisson cell, `ζⱼ` as Bühlmann's z), `VarianceBlend` (blend `(μⱼ, σⱼ²)` jointly: `Cov(σ̂², X̄) = κ₃/W`, `ζⱼ < Zⱼ`, rank-one and large-volume results; Finding 68; a level-dependent `σⱼ²` leaves BS best linear, Finding 69).
- BLUP of a general target: `Blup`, `BlupMoments`, `BlupNormal`, `Henderson`
  (mixed-model equations), `ObservedBest` (collective mean given the levels), `ObservedBestNormal` (coverage of the blend's interval given the level, under normal noise, Finding 105), `LinexNormal` (LINEX premium of the blend given the level and on average, under normal noise, Finding 106), `LinexMgf` (LINEX loss of a linear premium for any level law: mgf factorization, no exponential moment means infinite loss, Finding 107 (a)), `LinexGammaPoisson` (gamma mgf, gamma–Poisson conjugacy, Bayes LINEX premium `blend·g(azD/μ)`, under gamma levels and Poisson-type noise, Finding 107 (b)), `Equicorr` (one common correlation: the BLUP is a
  three-term blend, Sherman–Morrison), `EquicorrModel` (the thesis model with stable volume shares has that `K`), `TariffBlend` (ridge GLS tariff
  in credibility weights, then `zⱼ`, is the BLUP; Zellner/Copas γ; Finding 55).
- Plug-in BLUP (estimated moments): `PlugInSymmetric`, `PlugIn` (exact MSE),
  `PlugInNormal`, `PlugInMix` (part way from blend to BLUP), `BlupPrice` (first-order
  price of the BLUP's weights against the blend's on the same `K̂`), `CoreTotal` (plug-in BLUP of a total `Σⱼ vⱼμⱼ`: exact excess, weight error, gate; Finding 102).
- Hierarchical (groups): `Hierarchical`, `GroupWeights`, `HierarchicalMoments`, `GroupPoolWeights`
  (best pool of pair estimators for `φτ²`).
- Crossed levels: `Crossed`, `CrossedEstimation`, `CrossedMoments`,
  `CrossedPoolWeights`, `CrossedPoolNormal`.
- Card data (`notes/card-data.md`): `Season`, `Factor`, `FactorMoments`,
  `FactorRelativity`, `FactorEstimation`, `FactorHenderson` (Henderson III / MINQUE), `PatternMoments` (a development pattern shared by cohorts: exact cross-cohort moments and the shock-fit bias; Finding 91), `Shock`, `ShockMoments`, `Kalman` (the recursive form for a one-dimensional persistent shock, AR(1) or random walk: equals the closed-form predictor; weights `≥ 0` for `φ ≥ 0`; Finding 103), `KalmanMean` (its unknown-mean form: the filter on data and on the constant 1; Finding 104), `FreqSev`
  (frequency × severity), `FreqSevMse` (MSE of the pure premium `φ̂ψ̂`, severity volumes given the counts; Finding 71), `FreqSevConjugate` (distribution layer: split beats totals under conjugate frequency, any one-statistic exponential family; Finding 72), `FreqSevPoissonGamma` (distribution layer: under Poisson–gamma, `E[φ | N] = (α + N)/(β + W)`, the `hpost` of `FreqSevConjugate`; Finding 72), `FreqSevConjugatePriors` (distribution layer: the same under binomial–beta and negative binomial–beta; Finding 72), `FreqSevSufficiency` (distribution layer: `(N, Z)` sufficient under zero-modified (a, b, 1) counts of fixed shape; Finding 72), `FreqSevLoss` (distribution layer: how much split can lose to the totals for any count law; Finding 73), `Trend` (known common trend).
- Vector levels: `CoreVector`, `CoreVectorMoments`, `Layers` (claim-size layers: split, unsplit, matrix), `LayerMoments` (covariance of a cell's band totals), `LayerEstimation` (unbiased `Ŝ`, `Λ̂`, B&G 4.26), `SliceEstimation` (slices of a triangle with a volume per slice: unbiased `σ̂ₖ²`, `Λ̂` for any weights, Finding 83), `LayerLimits` (sums insured: the blend is unit-free, amounts or shares; pooled `Λ̂` over cards whose limits differ reads the spread of their means as level variance, Finding 96), `LayerPlugIn` (first-order price of fitted layer moments, matrix vs split), `LayerCut` (where to put a large-loss cap: the cut-derivative of Gisler's MSE, Finding 66).
- Fitting: `FitStatistics`, `FitCrossTerm` (first-order cross term of the plug-in), `LineResiduals`, `LineResidualsMoments` (per-cohort line fits, corrected `Λ̂`), `YearEffect` (removing a year index forces the pooled `ρ̂` to about `−1/(J − 1)`), `VarianceFunction`, `RatioUnits` (multiplicative tariff:
  ratios to it are cells with volume `w·m^(2−p)`, under a power variance function), `ConeProjection` (valid PSD
  estimates), `OffDiagonal`, `Damping`, `NonnegWeights` (portfolio weights `b ≥ 0` and the sign of `z`, Finding 93), `ClipHeldOut` (clipping a held-out `ẑ`).
- Field-neutral lemmas (Mathlib-style names, no credibility): `ForMathlib/`
  (`Matrix/Spectrum`, `Matrix/Hadamard`, `Probability/Covariance`, `Probability/VarianceSum`, `Probability/Integrable`, `Probability/LinearForms`, `Probability/Lyapunov`, `BigOperators/Pairs`, `BigOperators/Chebyshev`).
- Reserving: `Benktander` (BF, chain ladder and Benktander as one blend; best CL weight, Finding 76), `BenktanderMoments` (its moment layer: true MSE), `BenktanderCells` (seen/unseen as sums of cells of `Factor`'s `KL`), `BenktanderEstimation` (plug-in `Z*` from a triangle: Henderson III on `sᵀKs`, `sᵀℓ`), `BenktanderPooled` (pooled parameters: nonsingular on a paid triangle, Finding 78), `BenktanderMinque` (pooled MINQUE on the triangle's cells, Finding 79), `UltimateSE` (delta-method covariance of ultimates' errors, exact for affine estimators; needs uncorrelated targets, Finding 97).
- Totals: `TotalRisk` (the noise of a total over correlated cohorts, Finding 67).
- Cohorts and grouping: `Merging`, `KMeans`, `KMeansBridge`, `CrossFit` (held-out score of a
  chosen rule), `PreTestNormal` (merge iff the gap looks small, under normal noise), `CutCurse`
  (the floor of a data-chosen cut, Finding 99; mean gain and adjusted group credibility, Finding 101),
  `CutCurseNormal` (under normal noise: a fixed cut's `Ẑ_G` has no mean, Finding 101).


## The app (`app/`, not Lean)
- Page `index.html` keeps the markup, the shared helpers (sliders, tables, charts, tooltip) and the Regions world.
  Each other world's UI is moving to `ui-<world>.js` (PLAN-ultimates R1–R5): `UIDevelopment.init(ctx)` and
  `UIMonthly.init(ctx)`, `UILayers.init(ctx)`, `UICrossed.init(ctx)` and `UILines.init(ctx)` return `{start, redraw}` for the
  page's `WORLDS` table. The maths sits beside them (`development.js`, `slices.js`, `monthly.js`,
  `monthly-ultimates.js`, `ultimates.js`, …); new files go in `sw.js`.
