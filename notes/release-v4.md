# Release v4.0.0 (2026-12-19)

Major version: **module paths changed** (every file moved into a folder by part). Declaration
names did not, apart from the twins listed below. Previous release: v3.0.0 (2026-11-30).
524 commits since; `git log v3.0.0..v4.0.0`.

| | v3.0.0 | v4.0.0 |
|---|---|---|
| Lean files in `Credibility/` | 73 | 131 |
| Lean lines | 30,628 | 48,275 |
| Theorems (`PROGRESS.md`), all proved, no `sorry` | 1,568 | 2,403 |
| Findings (`FINDINGS.md`) | 1–63 | 1–114 |
| Studies (`studies/LOG.md`) | S1–S105 | S1–S170 |
| Mathlib / Lean | `e293c420` / v4.36.0-rc2 | `7a77fffb` (master) / v4.37.0-rc2 |
| Blueprint chapters | 22 | 24, grouped under parts A–G |

## Breaking: module paths

`Credibility/` has one folder per part of the spine (`notes/unification.md` §2, `notes/layout.md`).
`import Credibility` is unchanged. Imports of single files change, e.g.
`Credibility.Blend` → `Credibility.Core.Blend`, `Credibility.Model` → `Credibility.Models.Model`.

| Folder | Part | Files moved from the old flat layout |
|---|---|---|
| `Models/` | A: which `K` | Crossed Data Factor FreqSev Hierarchical Layers Model Season Shock Trend Unequal |
| `Core/` | B: best rule, restricted rules | Balance BalanceCost Blend Blup BuhlmannStraub CommonCov Core CoreVector FactorRelativity Henderson KMeans KMeansBridge Merging ObservedBest TariffBlend TwoCohorts Weights |
| `Moments/` | C: the moments are real | BlupMoments CoreMoments CoreVectorMoments CrossedMoments FactorMoments HierarchicalMoments LayerMoments LineResidualsMoments Moments RandomWeights ShockMoments UnequalMoments |
| `Fitting/` | D: fitting `K` | ConeProjection CrossedEstimation CrossedPoolWeights CrossedSmall Damping Estimation FactorEstimation FactorHenderson GroupPoolWeights GroupWeights LineResiduals OffDiagonal UnequalEstimation VcW |
| `Price/` | E: the price of fitting | BlupPrice CorrPrice FitCrossTerm FitStatistics LayerPlugIn PlugIn PlugInMix |
| `Selection/` | F: choosing from the data | ClipHeldOut CrossFit |
| `HigherMoments/` | G: beyond order two, distribution-free | Cumulants VcKappa |
| `Distribution/` | G: the optional distribution layer (nothing outside it imports it; CI `check_distribution_layer.py`) | BlupNormal CrossedPoolNormal PlugInNormal PlugInSymmetric PreTestNormal VarianceFunction |
| `Reserving/` | Benktander and ultimates | (all new since v3.0.0) |
| `ForMathlib/` | field-neutral lemmas | (new) |

**Removed twins** (health over compatibility, `CLAUDE.md`): the claim of each result is unchanged, its Lean
form is stated once, in the general form. Gone: the `_unbiasedX` / `_unbiased` twins of the
Crossed, Shock, Unequal and Model estimators (now `Core.UnbiasedMean` instances),
`Model.UnbiasedMean`, `Model.UnbiasedCov`, `Model.Unbiased`, `Core.linMse` (use `Core.predMse`, the one MSE
primitive), and the twins named in `PROGRESS.md`'s refactoring backlog. Eq.-numbered thesis results keep
their declarations.

**Mathlib.** Pinned to master `7a77fffb27086fe8135fc2091e59e0f65ec018e5`, Lean `v4.37.0-rc2`
(`lake-manifest.json`, `lean-toolchain`); a library user needs the same Mathlib commit.
`lake exe cache get && lake build`.

## New since v3.0.0

**Unification** (`notes/unification.md`, U0–U6; U4 open). One spine, seven parts A–G; one Henderson III /
MINQUE for any index (`Core.UnbiasedMean`, `Core/CoreHenderson`); restricted classes priced in general
(`Blup.lean`, `Core.predMse_affine_eq_add`: every rule costs its `K`-distance to the best one);
blueprint, `FINDINGS.md` and paper §8 sorted by part.

**Ultimates for pricing** (`Reserving/`, Findings 76–81, 88–91, 97; `studies/PLAN-ultimates.md`).
BF, chain ladder and Benktander are one blend with best weight `Z*` (76); pooled MINQUE on a
triangle (77–81); standard errors of ultimates, exact for affine estimators (88, 97);
**chain-ladder loss ratios with volume `w·p` lose nothing against all cells, for any level
covariance, past and current year** (`UltimatesPricing`, Finding 89, T8); a pooled pattern is a common
factor in the loss ratios (91); a fitted market factor has no ranking for every world (90);
Gluck's Generalized Cape Cod pays exactly the fixed-weight price (S162).

**Models and totals** (A, B). Equicorrelation: the BLUP is a three-term blend (`Equicorr`,
`EquicorrModel`); noise of a total over correlated cohorts (`TotalRisk`, 67); cohort means against
cells (`CohortMeans`, 92); Kalman recursion for a persistent shock, with unknown mean (`Kalman`,
`KalmanMean`, 103–104); multiplicative tariff as a change of units (`RatioUnits`); nonnegative
weights do not remove negative `z` (`NonnegWeights`, 93); the balance shift's price (`BalanceShift`);
where to put a large-loss cap (`LayerCut`, 66); a cohort's error given its level (105).

**Fitting and price** (D, E). Unbiased estimators for slices, claim-size layers, sums insured
(`SliceEstimation`, `LayerEstimation`, `LayerLimits`, 83–87, 96); removing a year effect forces
`ρ̂ ≈ −1/(J−1)` (`YearEffect`, 64); the plug-in BLUP of a total (`CoreTotal`, 102); misstated noise
costs asymmetrically (`NoiseMisstated`, 95); in-sample shock cancellation is false for equal volumes (94).

**Plug-in fits beyond Gaussian** (D, E, G). Covariance of the Henderson III / MINQUE estimators for
any data with four moments (`Cumulants.covariance_henderson`, 108); the plug-in BLUP's first-order
cross term for any `K` linear in its parameters, only `κ₄` entering (`Cumulants.crossTerm_henderson`,
`YearShock`, 109); it depends on the fit, not only the model (`Core.Target.crossTerm_fit_eq`, 110);
MINQUE at the true `K` is the best fit when the fourth cumulants vanish, with no ranking under heavy
tails (`Core.minque_hendersonEst_g3_min`, 111).

**Ultimates and two cohorts.** A year's ultimate is best predicted by Bornhuetter–Ferguson with the
credibility estimate as prior, Mack's credible reserve exactly, for any level covariance
(`UltimatesPricing.blup_trueRatio_eq_bf`, 113); two cohorts under a shock with loadings: `z > 1`
iff the shared noise exceeds the cohort's own (`TwoCohorts.one_lt_bestZ_iff`, 114).

**Selection** (F). A fit's held-out gain is at most its level-MSE gain times the level share (65);
the floor of a data-chosen cut `(2/π)(n − 1)` noise units, the choice between step and spread (`CutCurse`, 99–101).

**Beyond second moments** (G). Variance blend `(μⱼ, σⱼ²)` jointly (`VarianceBlend`, 68–70, 82);
frequency × severity under conjugate counts, split never loses to totals (`FreqSev*`, 71–73);
LINEX premiums: a cohort's own bias, finite risk iff the levels have an exponential moment,
gamma–Poisson Bayes premium (`LinexNormal`, `LinexMgf`, `LinexGammaPoisson`, 106–107).

**Field-neutral lemmas** `ForMathlib/` (spectrum, Hadamard, covariance, variance of sums,
linear forms, Lyapunov, Chebyshev sums), stated as if in Mathlib; no upstream contribution
(`CLAUDE.md`).

**Documents.** Journal article 1, *Bühlmann–Straub credibility with correlated cohorts: factor,
efficiency and balance* (`paper/journal/article.tex`, working paper for SSRN; Finding 112 lists where
it states more than its Lean declarations). Paper (`paper/CHANGELOG.md`), handbook (every formula linked to a proved declaration),
blueprint (24 chapters, dependency graph), the app (`/app/`: Development, Monthly, Layers, Crossed
and Trend-lines worlds, estimated and smoothed ultimates, public data sets), thesis proposal,
weekly literature scan (`studies/weekly/`).

## Tagging (done 2026-12-19: GitHub release and Zenodo by the owner)

1. `main` builds (CI green: blueprint, docs, app, `CheckAxioms`).
2. Tag `v4.0.0` on the release commit; GitHub release with this file as text. Zenodo
   archives the release (concept DOI 10.5281/zenodo.24054631) and gives it a version DOI.
3. After the tag exists: `notes/reuse.md` ("Releases v1.0.0–v4.0.0 exist"), `paper/outline.md`
   item 1, and the article's version line (date and source commit).
