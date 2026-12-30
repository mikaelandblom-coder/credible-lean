# Release v4.1.0 (2026-12-30)

Minor version: no file moved, and Lean and Mathlib are the same as in v4.0.0 (2026-12-19). About
700 commits since; `git log v4.0.0..v4.1.0`.

**Why now.** Work moves to the book (`book/`, *Credibility from error terms*). This release keeps the
paper, handbook, blueprint, app and thesis proposal as they stand before routine updates of them stop and
before anything is removed from the repository.

| | v4.0.0 | v4.1.0 |
|---|---|---|
| Lean files in `Credibility/` | 131 | 243 |
| Lean lines | 48,275 | 86,460 |
| Theorems (`PROGRESS.md`), all proved, no `sorry` | 2,403 | 3,962 |
| Findings (`FINDINGS.md`) | 1–114 | 1–211 |
| Studies (`studies/LOG.md`) | S1–S170 | S1–S271 |
| Mathlib / Lean | `7a77fffb` (master) / v4.37.0-rc2 | unchanged |
| Blueprint chapters | 24 | 26 |

"Proved" means that Lean checked it, not that it is new. Several results below turned out to be known or a short
step from a known one; the credit is recorded per result on the
[prior-work page](https://mikaelandblom-coder.github.io/credible-lean/prior-work/), which is incomplete.
Not every Finding is in Lean: each says whether it is proved, by hand, computed or simulated.

## For users of the Lean library

`import Credibility` is unchanged. Removed or renamed since v4.0.0:

- The module `Distribution/CrossedPoolNormal` is gone. Its variance of the crossed pool needs only moments up to
  order four, not normal noise (Finding 115), and is now `Model.variance_sq_muHat_sub` in `Fitting/CrossedPoolWeights`,
  with `sqIVWeight_div`, `sqIVWeight_anti` and `tendsto_sqIVWeight_atTop`. Without replacement:
  `iteratedDeriv_four_exp_sq`, `integral_pow_four_gaussianReal`, `variance_sq_of_hasGaussianLaw`.
- In `Core/CohortMeans`, four helper lemmas on `aggMat` are now stated for any cohort weights, as `Core.cohortAgg_…`.
- Some helper definitions moved to another file or became more general (e.g. `jointCov`, `padVec`, `minqueR`,
  `Shock.tauHat`, `Shock.KHat`), so code that uses them may need changes.

## New since v4.0.0

**The price of fitting, and which rates are safe** (`Price/`, `Selection/`; Findings 127–137, 141–145, 150–200, 202).
- With known tariff or average, credibility is never worse than the tariff and never worse than own experience when `k`
  is within a factor two of the right one, and that range is exact (133). What a wrong `k` costs otherwise: 141.
- Bühlmann–Straub's own fitted `k` has no guarantee against own experience; Fay–Herriot's has one (164, 186). Scaling the
  adjustments back to a budget gives one for the total, for any fit (170, with its conditions).
- Bühlmann–Straub with its own `τ̂²` against the best rule: bounded for equal volumes, not for very unequal ones (194, 195).
- Choosing `k` from the data: what it costs at most and at least (167, 168, 178, 199), and one rule with one bound for a realistic
  portfolio (184). The bounds are loose: they say how the price grows, not what it is for an ordinary portfolio.
- What the data can and cannot show about credibility's gain (173, 174, 179, 180, 185).
- When pulling noise variances to a pool pays (150, 155, 163, 191–193, 202).

**Credibility on a tariff** (138, 139, 146, 151, 160, 206). A tariff fitted on the same data makes `τ̂²` too low by an exact
amount; the loop between a GLM and credibility, when it converges, and when it underprices.

**Models and data** (116–126, 140, 143, 201, 203–205). When cohort means lose nothing against all cells; year effects; weights for young
accident years; what a correlation estimated from a few years is worth (mostly by hand).

**The book, Part I** (four chapters, one worked data set; [PDF](https://mikaelandblom-coder.github.io/credible-lean/latest/?book)). An early draft that no human has reviewed.
Its main theorems are now in Lean, among them the price of any premium against the best one in a class (`Core/PremiumClass`),
singular `K` (`Core/BlupSingular`, 210) and a wrong covariance table (`Price/Staircase`).

**Documents.** Paper brought up to date, with corrections (`paper/CHANGELOG.md`); handbook up to Finding 211. Article 1: version 1
is posted and unchanged, version 2 is a draft (`paper/journal/v2/`). Articles 2 and 3 are drafts, 8 and 10 retired.

## Corrected, and known faults

- The bound `2J + 1` of Finding 165 is false for some skewed claims laws (172).
- A covariance table with variances wrong by 20 % can cost far more than 4 % when errors are correlated (211).
- **Open fault in the simulation package and app:** the default fit `corrBS/3` is not steady when volumes are equal or nearly equal; rates can
  then depend on the unit of the data. Two replacements failed their protocols, so the default stands
  (`studies/ENGINE.md`, S267, S268, S270).

## Tagging

1. `main` is green in CI on the release commit.
2. Tag `v4.1.0` on that commit; GitHub release with this file, down to this section, as text. Zenodo archives it
   under the concept DOI 10.5281/zenodo.24054631 and gives it a version DOI.
3. When article 1, version 2, is posted: its reference to the paper says "Version 4.0.0"; decide whether it should be 4.1.0.
