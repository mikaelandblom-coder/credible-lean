# Making the Lean code reusable

Owner discussion, 2026-12-01. Goal: someone outside the project can
`require` the package and find the general results without reading the
actuarial files.

Done
- Step 1, `Credibility/ForMathlib/` (2026-12-01): `Matrix/Spectrum` (Rayleigh
  bound, `PosSemidef = BᵀB`, `PosDef ⪰ c·1`), `Matrix/Hadamard` (Oppenheim-type
  Schur), `Probability/Covariance` (`covariance_add_add`), `Probability/Integrable`
  (`Lᵖ` product integrability, `integral_sum_mul_sum`), `Probability/LinearForms`
  (moments of linear forms up to order four), `BigOperators/Pairs`,
  `BigOperators/Chebyshev`. Scripts walk subfolders.
  Kept on purpose: `LayerMoments`' random-sum lemmas (bounded count, ad-hoc
  `src : Option ℕ → …` index; Mathlib would state Wald's identity otherwise, and
  the handbook reads them as claim-band formulas); `CrossedPoolWeights`'
  `IsLinForm`/`IsQuadForm` (tied to `quad` and `J × T`; the Mathlib route is
  `LinearMap`/`QuadraticMap`, a rewrite rather than a move); `OffDiagonal`'s
  tapers (`shrinkOffDiag`, `distTaper`) as the credibility-facing reading.
- Step 3, narrower imports (2026-12-01): the seven `ForMathlib/` files import
  only the Mathlib modules they need (from `#min_imports`, minus tactic
  artefacts such as `WittVector.IsPoly`; each list checked by compiling).
  Measured: building just `ForMathlib` from scratch is 6,091 Lake jobs against
  18,440 for the library; `lean` on a file importing all of `ForMathlib` takes
  about 2.5 s against 4.4 s for `import Mathlib` or `import Credibility`. It only
  helps someone who imports `ForMathlib` alone; `import Credibility` is
  unchanged, since the credibility files still `import Mathlib`. Not extended to
  them: about 80 files, and narrow lists break when Mathlib moves files, which
  would add work to every Mathlib bump (step 5). At a bump, if a `ForMathlib`
  import is gone, rerun `#min_imports` on that file or go back to `import Mathlib`.
- Name clashes `dev_eq`, `err_eq`, `sum_weight` fixed (2026-12-01);
  `progress.py --dupes` is empty.
- README section "Using it as a library": `require` snippet pinned to a
  release, one-Mathlib caveat, entry points.
- CI (`scripts/handbook_check.py`) checks the README's `#check` names are
  proved declarations.
- Releases v1.0.0–v4.1.0 exist (GitHub + Zenodo) and serve as pinnable tags.

Open (Lean chats, one step each, `lake build` after each)
4. API docs with doc-gen4 in CI, published next to the blueprint. Needs a
   `lakefile` change, so test in **lean**.
5. Next release (owner, 2026-12-01): first bump to the latest Lean and
   Mathlib (a lean chat), then state both versions in the release notes and
   update the README's `rev`. Same for every release after.
   *Exception (owner, 2026-12-30):* v4.1.0 keeps the Lean and Mathlib of v4.0.0.
   Waits until the next release is due (owner, 2026-12-01: v3.0.0 just out). Module system (`allowNonModules`):
   revisit when Mathlib requires it.
