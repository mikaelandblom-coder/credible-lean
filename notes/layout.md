# Layout of `Credibility/`

Moved out of `CLAUDE.md` (2026-12-03) to keep the per-turn prompt short. Read this when you need
to find which file holds a topic; each file's module docstring has the details and Lean names.

**The spine** (`notes/unification.md` §2). One question: predict a target `t` from data `x` with
`E x = Xβ`, `Cov x = K`, `Cov(x, t) = ℓ`. One identity: for unbiased weights `d`,
`MSE(d) = MSE(d*) + (d − d*)ᵀ K (d − d*)`: every rule costs its `K`-distance to the best one `d*`.
Every file is one of seven parts, tagged `[A]`–`[G]` below:

| Part | Question |
|---|---|
| A. Models | which `K`, `L`, and why `K ≻ 0` |
| B. Best rule and restricted rules | `d*`, and the price of a smaller class (blend, ignoring correlation, balance, merging, …) |
| C. The moments are real | `K`, `L` are the true covariances of any variables with those moments |
| D. Fitting `K` | unbiased quadratic estimators, valid (PSD) estimates |
| E. The price of fitting | plug-in against true moments |
| F. Choosing from the data | selection, held-out scores |
| G. Beyond second moments | two folders: `HigherMoments/` (distribution-free: cumulant and variance-blend tables given as moments) and `Distribution/` (the optional distribution layer: every file that assumes a noise family or law, whatever its question) |

**Folders** (U5, 2026-12-13). `Credibility/` has one folder per part: `Models/` (A), `Core/` (B, plus
`CoreHenderson`), `Moments/` (C), `Fitting/` (D), `Price/` (E), `Selection/` (F), `HigherMoments/` (G, distribution-free: moments beyond order two as given tables), `Distribution/` (G, the
optional distribution layer; nothing outside it imports it, `scripts/check_distribution_layer.py`), `Reserving/` (`Benktander*`, `UltimateSE`, whatever their tag) and
`ForMathlib/`. The module of `Blend` is `Credibility.Core.Blend`; declaration names did not change.
`Credibility.lean` imports every file. The tag after a name below says the folder.

A new extension names its part and the general result it instantiates. Files that fit no part
or two are listed at the end.

- Thesis §2: `Blend` [B] (§2.1.1, eq. 7), `Data` [A] (§2.3, eq. 16), `Model` [A] (§2.3–2.5,
  `K`, eqs. 21, 22, 26), `Weights` [B] (§2.5, eqs. 23–25), `Core` [B] (§2.5 at the `K`
  level, eq. 26; balance §2.9), `BlupUpdate` [B] (a known part of the target; one more datum as a credibility update; Finding 113), `BalanceShift` [B] (the common balance shift loses at most the
  blend's price against the BLUP), `BalanceCost` [B] (the cost of balancing by one common shift), `BuhlmannStraub` [B] (§2.6, eqs. 28–30),
  `ClientMarket` [B] (a client blended with a market that contains it; the leave-one-out market; Finding 118), `TwoCohorts` [B] (§2.7, eq. 32), `Core/ExpectedFit` [B] and `Fitting/ExpectedFit` [D] (Bühlmann–Straub at the expected `τ̂²`, any number of correlated cohorts; Finding 194), `Price/FittedAgainstBest`, `FittedTwo`, `FittedEqual`, `FittedAnyLaw`, `FittedUnbiased`, `FittedHeavyTails` and `Distribution/FittedBestNormal`, `FittedNoBound` [E] (Bühlmann–Straub with its own random `τ̂²` against the best rule; Findings 195, 197), `CoreHenderson` [D] (Core level: unbiased quadratic estimators
  and Henderson III / MINQUE for any `Cov y = Σₗ θₗVₗ`, mean `Xβ`; U1), `Expectation` [D] (§2.8, expectation of quadratic
  estimators), `Estimation` [D] (§2.8, eqs. 37–41), `Balance` [B] (§2.9).
- One common covariance against unequal volumes: `CommonCov` [B] (Finding 56).
- Unequal lengths `Tⱼ`: `Unequal` [A], `UnequalEstimation` [D], `UnequalMoments` [C].
- Cells vs cohort means: `CohortMeans` [B] (the cell covariance `K̄` over `J × T`, `K̄ ≻ 0` from `ρ ≻ 0`; the exact price of aggregating to cohort means; lossless when `σᵢₜ/σⱼₜ` is constant in `t` for correlated pairs; Finding 92).
- Moment layer: `CoreMoments` [C], `Moments` [C], `RandomWeights` [C], `WeightSign` [E] (weights that fall with a cohort's own noise estimate: when the rates come out low; Finding 198; the fits in `Price/OwnVarianceSign`, counterexamples in `Price/OwnVarianceOverprices` [E], frequency–severity claims in `Distribution/CompoundPoisson`, `FreqSevCohort`, `FreqSevUnderprice` [F]), `IndependentWeights` [C] (weights independent of the data they multiply), `Cumulants` [G]
  (variance of quadratic estimators, order four), `VcW` [D] (the app's `Wⱼ`, `β̂²`), `NoiseMisstated` [E] (plugging a wrong noise variance into `z`: the loss is asymmetric, Finding 95), `VcKappa` [G] (`Var σ̂ⱼ²` under a
  compound-Poisson cell, `ζⱼ` as Bühlmann's z), `VarianceBlend` [G] (blend `(μⱼ, σⱼ²)` jointly: `Cov(σ̂², X̄) = κ₃/W`, `ζⱼ < Zⱼ`, rank-one and large-volume results; Finding 68; a level-dependent `σⱼ²` leaves BS best linear, Finding 69).
- BLUP of a general target: `Blup` [B], `JointCov` [B] (data and target as one vector), `BlupMoments` [C], `BlupNormal` [G], `Henderson` [B]
  (mixed-model equations), `ObservedBest` [B] (collective mean given the levels), `ObservedBestNormal` [G] (coverage of the blend's interval given the level, under normal noise, Finding 105), `LinexNormal` [G] (LINEX premium of the blend given the level and on average, under normal noise, Finding 106), `LinexMgf` [G] (LINEX loss of a linear premium for any level law: mgf factorization, no exponential moment means infinite loss, Finding 107 (a)), `LinexGammaPoisson` [G] (gamma mgf, gamma–Poisson conjugacy, Bayes LINEX premium `blend·g(azD/μ)`, under gamma levels and Poisson-type noise, Finding 107 (b)), `Equicorr` [A] (one common correlation: the BLUP is a
  three-term blend, Sherman–Morrison), `EquicorrModel` [A] (the thesis model with stable volume shares has that `K`), `TariffBlend` [B] (ridge GLS tariff
  in credibility weights, then `zⱼ`, is the BLUP; Zellner/Copas γ; Finding 55), `TariffLoop` [B] (the loop Poisson GLM with offset, then credibility: fixed points, one negative binomial GLM; Finding 139), `TariffLoopConverges` [B] (the loop at fixed `κ` is one GLM: at most one fixed point and convergence, any design, `1 ≤ p < 2`; Finding 160), `TariffLoopPower` [B] (the same loop for variance power `p`: it underprices for `p > 1`; Finding 151), `TariffLoopUnique` [B] (one-way tariff: exactly one fixed point for `1 ≤ p < 2`),
  `ColumnWorth` [B] (when a tariff column is worth its price, one border for every target; Finding 146), `NoiseMonotone` [B] (noisier data, less weight on them; Finding 154).
- Plug-in BLUP (estimated moments): `PlugInSymmetric` [G], `PlugIn` [E] (exact MSE),
  `PlugInNormal` [G], `PlugInMix` [E] (part way from blend to BLUP), `BlupPrice` [E] (first-order
  price of the BLUP's weights against the blend's on the same `K̂`), `SafeFit` [E] (when a rate on wrong second moments is still no worse than the tariff or own experience, any design; the stated error; Finding 133), `SafeFitModels` [E] (the same for groups, crossed levels, Kalman and matrix credibility; Finding 134), `SafeFitFitted` [E] (the factor fitted on the same portfolio without the cohort itself: the border, averages of the others, a common shock and its repair; Finding 135), `SafeFitAverage` [E] (one cohort against the average with the working weights: exact excess, which cohorts lose, `k̂ ≥ ¾k`; Finding 136), `SafeFitLayers` [E] (several level variances misjudged separately, against the tariff: groups, crossed, Kalman, counterexamples; Finding 137), `CrossedTotals` [E] (the same for any total in a two-way table; three crossed factors fail; Findings 159, 166), `CrossedMany` [E] (any number of crossed factors: cap `(1 + ρ)²/(4ρ)`, approached at a factor two; Finding 166), `ShrinkBorder` [E] (when shrinking noise variances pays, pool and weight from the same data; Finding 163; its normal-noise part `Distribution/ErrorEstimateNormal` [F]), `ShrinkRates` [E] and `ShrinkHeavyTails` [E] (when pulling a noise variance lowers the error of the rate; heavy tails; Finding 191), `ShrinkProportional` [E] (noise that grows with the level: the sign of a small trust in the own variance, in the skewness of level and claims; Finding 192), `ShrinkLarge` [E] and `ShrinkUndecided` [E] (a fixed larger pull: a ceiling and a condition in the same moments; two worlds with equal moments and opposite answers; Finding 193; Poisson claim counts in `Distribution/ShrinkPoisson` [F]), `PortfolioSafe` [E] (the volume-weighted total against an average from the same data, several levels; one cohort: a margin to compute, none for all; Finding 161), `DampedTable` [E] (when a rate fitted on any working `K̂` beats the plain average; damping an estimated table; Finding 132), `DampedBlend` [E] (the same for the blend with one factor per cohort; Finding 196), `CorrPrice` [E] (the price of fitting a correlation that is zero, Finding 57), `CoreTotal` [E] (plug-in BLUP of a total `Σⱼ vⱼμⱼ`: exact excess, weight error, gate; Finding 102).
- Price of fitting, general: `StatedError` [E] (the stated error is too small on average; Finding 144), `WrongK` [E] (share of the gain lost by a wrong `k` or covariance; Finding 141),
  `WorkingBound` [E] (BLUP on a wrong table against any rule; Finding 152), `NoiseShrink` [E] (shrinking a noise variance; Finding 150), `SafeShrink` [E] (a bounded pull is safe, nothing else is; when shrinking pays; Finding 155), `WeightError` [E] (a fit's weight error by its mismatch; Finding 156), `StatedErrorCorrected` [E] (stated error with a cut `τ̂²` or a refitted average; Finding 158), `SuperfluousParameters` [E, D] (a truly zero parameter; Finding 148),
  `DampingTarget` [D] (damping for the table or for the rates; Finding 149), `PrecisionTau2` [D] (Fay–Herriot `τ̂²` on estimated variances; Finding 145).
- Choosing between fits: `ChooseOrAverage` [F] (Finding 147), `ChooseByScore` [F] (regret of a choice by a score; Finding 153), `SafetyMultiplier` [F] (a factor with a guarantee for the portfolio; Finding 157), `PortfolioRegret` [F] (its price without the levels' size, reference and noise from the same data; Finding 162), `SpreadGuarantee` [F] (credibility with its own fitted `k̂`: a cap for any noise law with Fay–Herriot's; Finding 164), `MonotoneMax`, `ScorePath`, `ScorePrice` [F] (a `k` chosen by the unbiased score: price of order `√J`; Finding 167), `ScoreLog` [F] (with four moments only it need not vanish with the best rule's own error: a term of order `log J`; Finding 199), `OwnYears`, `ScoreOwn` [F] (the same with own noise variances; Finding 175), `AnyLaw` [F] (the same price for any law with a variance; Finding 178), `YearsGuard` [F] (a rule on separate years with a smaller guaranteed price than own experience; Finding 176), `ShockPrice` [F] (a common year shock; Finding 177), `ShockTimes` [F] (one that multiplies, and rates that keep the total; Finding 181), `TwoWayNoise` [F] (own noise estimates after a year effect; Finding 182), `YearsUnknown` [F] (176's guard without a known variance; Findings 183, 188 to 190), `KFloor`, `Distribution/KFloorNormal`, `LawFree` [F] (no rule for one `k` does better in order, and none on the own means for all claims laws; Finding 168), `OneValley` [F] (volumes within a factor four: one valley in `k`; Finding 169), `GainCertificate`, `GainKurtosis`, `GainPortfolio` [F] (a gain the data can show; Finding 173), `GainLimits` [F] (what no data can show; Finding 174), `YearIndex`, `RobustTable`, `CellNoise`, `TablePrice` [F] (one rule for volumes and shocks that change every year; Finding 184), `NextLevel` [F] (next year's level as the target; Finding 187), `NextYear` [F] (a gain shown by next year's claims; Finding 185), `OneCohort` [F] (what one cohort can lose, and two limits with a guarantee for any fit; Findings 170, 171), `Distribution/StatedErrorGamma` [F] (the identity behind a stated error with `σ²` estimated; Finding 172), `SmallCohort` [F] (no guarantee for the default, nor for Bühlmann–Straub's `τ̂²`; Findings 164, 186), `Distribution/SpreadPriceNormal` [F] (its exact error under normal noise and a safe stated one; Finding 165).
- Hierarchical (groups): `Hierarchical` [A], `GroupWeights` [D], `HierarchicalMoments` [C], `GroupPoolWeights` [D]
  (best pool of pair estimators for `φτ²`).
- Crossed levels: `Crossed` [A], `CrossedEstimation` [D], `CrossedMoments` [C],
  `CrossedPoolWeights` [D], `CrossedSmall` [D] (a 2×2 table cannot estimate its variances, Finding 44).
- `HendersonMoments` [D, with G]: the covariance of Henderson III / MINQUE from four moments, `H⁻¹ΓH⁻ᵀ` (Finding 108); `covQuad` itself is in `Cumulants`.
- `BlupCrossTerm` [E, with D and G]: the BLUP's plug-in cross term `2E[AB]` is a pure `κ₄` sum for any `K` linear in its parameters (Finding 109, U4b); the derivative of `Core.blup` in a covariance parameter (`hasDerivAt_blup`).
- `FayHerriotCrossTerm` [E, with D and G]: the Fay–Herriot instance (known sampling variances, Prasad–Rao `ψ̂` via `Core.hendersonKnown`): the cross term in closed form; with a known mean exactly Chen, Lahiri & Rao's `2g₄` (Finding 109, U4c).
- `YearShockCrossTerm` [E, with D and G]: the year-shock instance (cohort levels, one shock per period, cell noise; `(c, τ², s²)` by any Henderson forms): the cross term as a sum over cohorts, periods and cells (Finding 109, U4c part 2).
- `YearShockMinque` [E, with D]: balanced MINQUE at the true `K` recombines the ANOVA forms, so the balanced closed form holds for it too (Finding 109).
- Card data (`notes/card-data.md`): `Season` [A], `Factor` [A], `FactorMoments` [C],
  `FactorRelativity` [B], `FactorEstimation` [D], `FactorHenderson` [D] (Henderson III / MINQUE), `PatternMoments` [C] (a development pattern shared by cohorts: exact cross-cohort moments and the shock-fit bias; Finding 91), `Shock` [A], `ShockMoments` [C], `Kalman` [A] (the recursive form for a one-dimensional persistent shock, AR(1) or random walk: equals the closed-form predictor; weights `≥ 0` for `φ ≥ 0`; Finding 103), `KalmanMean` [A] (its unknown-mean form: the filter on data and on the constant 1; Finding 104), `FreqSev` [A]
  (frequency × severity), `FreqSevMse` [B] (MSE of the pure premium `φ̂ψ̂`, severity volumes given the counts; Finding 71), `FreqSevConjugate` [G] (distribution layer: split beats totals under conjugate frequency, any one-statistic exponential family; Finding 72), `FreqSevPoissonGamma` [G] (distribution layer: under Poisson–gamma, `E[φ | N] = (α + N)/(β + W)`, the `hpost` of `FreqSevConjugate`; Finding 72), `FreqSevConjugatePriors` [G] (distribution layer: the same under binomial–beta and negative binomial–beta; Finding 72), `FreqSevSufficiency` [G] (distribution layer: `(N, Z)` sufficient under zero-modified (a, b, 1) counts of fixed shape; Finding 72), `FreqSevLoss` [G] (distribution layer: how much split can lose to the totals for any count law; Finding 73), `Trend` [A] (known common trend).
- Vector levels: `CoreVector` [B], `CoreVectorMoments` [C], `Layers` [A] (claim-size layers: split, unsplit, matrix), `LayerMoments` [C] (covariance of a cell's band totals), `LayerEstimation` [D] (unbiased `Ŝ`, `Λ̂`, B&G 4.26), `SliceEstimation` [D] (slices of a triangle with a volume per slice: unbiased `σ̂ₖ²`, `Λ̂` for any weights, Finding 83), `LayerLimits` [D] (sums insured: the blend is unit-free, amounts or shares; pooled `Λ̂` over cards whose limits differ reads the spread of their means as level variance, Finding 96), `LayerPlugIn` [E] (first-order price of fitted layer moments, matrix vs split), `LayerCut` [B] (where to put a large-loss cap: the cut-derivative of Gisler's MSE, Finding 66).
- Fitting: `TariffTau2` [D] (`τ̂²` from the residuals of a tariff fitted on the same data: exact bias, leverage correction; Finding 138), `FitStatistics` [E], `FitCrossTerm` [E] (first-order cross term of the plug-in), `LineResiduals` [D], `LineResidualsMoments` [C] (per-cohort line fits, corrected `Λ̂`), `YearEffect` [D] (removing a year index forces the pooled `ρ̂` to about `−1/(J − 1)`), `YearShift` [D] (which fits are immune to a common year effect; eq. (39)'s `τ̂²` as Bühlmann–Straub with a year-centred `σ̂²`; Finding 143), `YearShiftOneRho` [D] (one `ρ̂` with own variances: weights unbounded; Finding 143), `VarianceFunction` [G], `RatioUnits` [G] (multiplicative tariff:
  ratios to it are cells with volume `w·m^(2−p)`, under a power variance function), `ConeProjection` [D] (valid PSD
  estimates), `OffDiagonal` [D], `Damping` [D], `NonnegWeights` [B] (portfolio weights `b ≥ 0` and the sign of `z`, Finding 93), `OwnWeight` [B] (when the own-data weight `cⱼ` leaves `[0, 1]`, any number of cohorts and portfolio weights; Finding 130), `ClipHeldOut` [F] (clipping a held-out `ẑ`).
- Field-neutral lemmas (Mathlib-style names, no credibility; no part): `ForMathlib/`
  (`Matrix/Spectrum`, `Matrix/Hadamard`, `Probability/Covariance`, `Probability/VarianceSum`, `Probability/Integrable`, `Probability/LinearForms`, `Probability/Lyapunov`, `BigOperators/Pairs`, `BigOperators/Chebyshev`, `BigOperators/SampleVariance`).
- Reserving: `Benktander` [B] (BF, chain ladder and Benktander as one blend; best CL weight, Finding 76), `BenktanderMoments` [C] (its moment layer: true MSE), `BenktanderCells` [A] (seen/unseen as sums of cells of `Factor`'s `KL`), `BenktanderEstimation` [D] (plug-in `Z*` from a triangle: Henderson III on `sᵀKs`, `sᵀℓ`), `BenktanderPooled` [D] (pooled parameters: nonsingular on a paid triangle, Finding 78), `BenktanderPooledMoments` [C] (Finding 80, T2), `BenktanderMinque` [D] (pooled MINQUE on the triangle's cells, Finding 79), `UltimateSE` [C] (delta-method covariance of ultimates' errors, exact for affine estimators; needs uncorrelated targets, Finding 97), `UltimatesPricing` [B] (CL loss ratios with volume `w·p` lose nothing against all cells, any level covariance, past and current years; Finding 89, T8), `UltimateBF` [B] (a year's true loss ratio: BF with the credibility prior, Mack's credible reserve exactly, the price of plain BF; Finding 113).
- Totals: `TotalRisk` [A] (the noise of a total over correlated cohorts, Finding 67).
- Cohorts and grouping: `Merging` [B], `KMeans` [B], `KMeansBridge` [B], `CrossFit` [F] (held-out score of a
  chosen rule), `PreTestNormal` [G] (merge iff the gap looks small, under normal noise), `CutCurse` [F]
  (the floor of a data-chosen cut, Finding 99; mean gain and adjusted group credibility, Finding 101),
  `ModelChoice` [F] (what choosing between any set of rules can cost; balanced rules, Finding 125),
  `CutCurseNormal` [G] (under normal noise: a fixed cut's `Ẑ_G` has no mean, Finding 101).


## Files that fit no part, or two

Tag shown above is the one the file is filed under; the other reading is given here.
- `ForMathlib/*`: field-neutral Mathlib-style lemmas, no part.
- `Equicorr` [A]: also B (its result, the BLUP as a three-term blend, is a best-rule statement; its `K` is the model).
- `CohortMeans` [B]: also A (it builds the cell covariance `K̄`); filed under B for the price of aggregating.
- `Layers` [A]: also B (split, unsplit and matrix blends are three rules compared on one `K`).
- `Kalman`, `KalmanMean` [A]: also B (a recursive form of the best predictor, equal to the closed form).
- `TotalRisk` [A]: a variance lemma for a total plus its model fact; no better home.
- `UltimateSE` [C]: also E (error covariance of fitted ultimates, exact for affine estimators).
- `CrossedSmall`, `CrossedPoolWeights` [D]: named as moment layers, but their question is fitting (identifiability, best pool).
- `LineResidualsMoments` [C]: also D (composes the corrected `Λ̂`).
- `Cumulants` [G, `HigherMoments/`]: also C (moment tables of order three and four); filed under G as it goes beyond second moments. `VcKappa`, `VarianceBlend` likewise.
- `PlugInSymmetric`, `PlugInNormal`, `PreTestNormal`, `CutCurseNormal`, `BlupNormal`, `ObservedBestNormal` [G]: distribution layer; their question is E, E, F, F, B, B (which of them need the full law: Finding 115).
- `RatioUnits` [G, `Distribution/`]: also A (a multiplicative tariff as a change of units; its cells need a power variance function, so it sits in the distribution layer).

## The app (`app/`, not Lean)
- Page `index.html` keeps the markup, the shared helpers (sliders, tables, charts, tooltip) and the Regions world.
  Each other world's UI is moving to `ui-<world>.js` (PLAN-ultimates R1–R5): `UIDevelopment.init(ctx)` and
  `UIMonthly.init(ctx)`, `UILayers.init(ctx)`, `UICrossed.init(ctx)` and `UILines.init(ctx)` return `{start, redraw}` for the
  page's `WORLDS` table. The maths sits beside them (`development.js`, `slices.js`, `monthly.js`,
  `monthly-ultimates.js`, `ultimates.js`, …); new files go in `sw.js`.
