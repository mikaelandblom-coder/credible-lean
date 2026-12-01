# Making the Lean code reusable

Owner discussion, 2026-12-01. Goal: someone outside the project can
`require` the package and find the general results without reading the
actuarial files.

Done
- Name clashes `dev_eq`, `err_eq`, `sum_weight` fixed (2026-12-01);
  `progress.py --dupes` is empty.
- README section "Using it as a library": `require` snippet pinned to a
  release, one-Mathlib caveat, entry points.
- CI (`scripts/handbook_check.py`) checks the README's `#check` names are
  proved declarations.
- Releases v1.0.0–v3.0.0 exist (GitHub + Zenodo) and serve as pinnable tags.

Open (Lean chats, one step each, `lake build` after each)
1. `Credibility/ForMathlib/` (started 2026-12-01): `Matrix/Spectrum`
   (Rayleigh bound, `PosSemidef = BᵀB`, `PosDef ⪰ c·1`), `Probability/Covariance`
   (`covariance_add_add`), `BigOperators/Pairs` (`sum_offDiag_eq`, weighted
   pair-difference identities), `BigOperators/Chebyshev`. Scripts walk
   subfolders. Still candidates: `OffDiagonal` (Oppenheim / Schur tapers:
   `posDef_hadamard_of_diag_pos` and friends, linked from the handbook), the
   random-sum lemmas of `LayerMoments` (`integral_csum`, `covariance_csum…`),
   `FitCrossTerm.integral_lin_mul_lin` / `integral_lin_lin_sumSq` (fourth
   moments of linear forms), `CrossedPoolWeights.IsLinForm`/`IsQuadForm`.
3. Narrower imports than `import Mathlib` where cheap (build time downstream).
4. API docs with doc-gen4 in CI, published next to the blueprint. Needs a
   `lakefile` change, so test in **lean**.
5. Next release (owner, 2026-12-01): first bump to the latest Lean and
   Mathlib (a lean chat), then state both versions in the release notes and
   update the README's `rev`. Same for every release after. Module system (`allowNonModules`):
   revisit when Mathlib requires it.
