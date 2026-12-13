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

## 3. Steps: status

Full per-step paragraphs (file lists, measurements, dead ends) are in git history of this file
(last full version: `bf3ec4f`). Order: U0, U1–U4, then U5–U6. §5's rules apply to all of it.

- **U0. The map**: done, `5d19893` (parts tagged in `notes/layout.md`, `FINDINGS.md`, blueprint intro).
- **U1. Fitting `K`, generic**: done, `8859f86` (U1, U1c twins removed, U1d, U1e one definition per
  estimator), closed 2026-12-13: `Hierarchical.unbiasedG_of` is now `Core.UnbiasedMean.add_outer`
  (shared levels are rank-one covariance terms; `EG_eq`, `sum_quad_grpData` deleted). The scalar
  `Estimation` / `BuhlmannStraub` estimators already state one `Core.UnbiasedMean` theorem each
  (via `Unequal.*_unbiasedMean`); re-proving them through `unbiasedMean_weighted_spread` would be a
  second proof of the same claim, so not done.
- **U2. Restricted classes, generic**: done, `559768a` (`Blup.lean` §"Restricted classes",
  `Core.predMse_affine_eq_add`).
- **U3. One MSE primitive**: done, `f8432ee` (`Core.predMse`; `Core.linMse` deleted).
- **U4. The cross term beyond Bühlmann–Straub**: U4a done 2026-12-13 (Finding 109,
  `HendersonMoments.lean`): `covariance_henderson_mul` (`cov(θ̂ₗ, (uᵀy)(vᵀy))`) and
  `crossTerm_henderson` (`2E[AB]` for any `K` linear in its parameters, Henderson III / MINQUE fit);
  `crossTerm_henderson_of_orth`: under `Qₖ(Ca) = 0` only `κ₄` enters. U4b done 2026-12-13
  (`Fitting/BlupCrossTerm.lean`): `Core.Target.crossTerm_blup` proves the three conditions for
  `Core.blup` on the joint data–target vector, any `K = Σθₗ Vₗ`; `Core.hasDerivAt_blup` gives
  `gₗ = ∂d*/∂θₗ = blup K X (wₗ − Vₗd*) 0`. U4c part 1 done 2026-12-13: a known part `K = D + Σθₗ Vₗ`
  (`Core.hendersonKnown`; the four cross-term theorems state it with `D`, which does not enter) and the
  Fay–Herriot instance (`Fitting/FayHerriotCrossTerm.lean`, `crossTerm_prasadRao`): with a known mean it is
  exactly Chen, Lahiri & Rao's `2g₄`, with `β` estimated `2g₄ + O(m⁻²)` (Finding 109). U4c part 2 done
  2026-12-13: year shocks (`Fitting/YearShockCrossTerm.lean`, `YearShock.crossTerm_yearShock`): three components
  `(c, τ², s²)`, sources levels / shocks / cells, `2E[AB] = 2Σₗₖ(H⁻¹)ₗₖ S(Qₖ, d*, gₗ)` with `S` a sum over cohorts,
  periods and cells. Open: an explicit balanced form.
- **U5. Folders by part**: done, `aa89030` (`Models/ Core/ Moments/ Fitting/ Price/ Selection/
  Distribution/ Reserving/ ForMathlib/`; module paths changed, declaration names did not; the next
  release is a major version; optional story-name renames, e.g. `CutCurse`, left to the owner).
- **U5b. `Distribution/` holds only the distribution layer**: done 2026-12-13. Distribution-free
  part-G files `Cumulants`, `VarianceBlend`, `VcKappa` moved to `HigherMoments/`; `RatioUnits`
  (power variance function) moved from `Models/` to `Distribution/`. Remaining mixed files, left in
  `Distribution/`: `FreqSevConjugate` / `FreqSevLoss` (their span and loss bounds are
  distribution-free, only `hpost` is conjugate). `scripts/check_distribution_layer.py` (CI) fails if
  a file outside `Distribution/` imports it. Module paths changed again: major release due.
- **U6. Blueprint and documents by part**: done 2026-12-13 (Default): `content.tex` groups the chapters
  under `\part` A–G (E has no chapter yet); the paper's §8 mismatches are in `paper/outline.md` Pending.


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
