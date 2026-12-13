import Credibility.Core.CoreVector
/-!
# Credibility by claim-size layers: split, unsplit and the matrix blend (Finding 52)

Claims are cut into given layers (e.g. `0–25k`, `25k–250k`, `250k+`), so a cohort's level is a
vector `μⱼ`, one pure premium per layer, and the premium is the total `1ᵀμⱼ`. Three blends:

* *unsplit*: one `z` on the total, `Z = z·I` (`diagonal fun _ => z`);
* *split* (as in a primary/excess experience-rating plan; Robbin 2013): one `z_ℓ` per layer,
  `Z = diag z`, usually each layer's own best `z`;
* the *matrix blend* `Z*` (`VecBlendMoments.bestZ`; Bühlmann & Gisler 2005, ch. 7): each layer's
  blend also reads the other layers' data.

* `matrix_le_split`, `matrix_le_unsplit`: the matrix blend's MSE for the total (indeed any
  premium `aᵀμⱼ`) is at most either one's, in every world (`bestZ_optimal_dotProduct`).
* `bestZ_diagonal`: uncorrelated components in levels and noise make the split blend best.
* `split_lt_unsplit_example`, `unsplit_lt_split_example`: split and unsplit have no fixed order.
  With the cohort's deviation common to both layers and comparable noise, the per-layer `z`s
  (`1/2` each) lose to one `z = 4/7` on the total (MSE `7/4` against `12/7`); with independent
  layer levels and a noisy top layer, the split wins against every unsplit `z` (`29/20` against
  at least `22/13`). Both via `mse_diagonal`, the premium's MSE for a diagonal `Z`.

`layerMoments` is the case of a known collective (`μ̂` fixed): `Var μⱼ = Λ` (between cohorts),
noise `S` (within a cohort, `cov` of the layers' cell noise, `≥ 0` entrywise for claim layers).
-/

open Matrix

namespace Credibility.Layers

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Second moments of the layer vector with a known collective: `Var μⱼ = Λ`, the estimate
`μ̂ⱼ = μⱼ + ε` with `Var ε = S`, `ε` uncorrelated with `μⱼ`. -/
def layerMoments (Λ S : Matrix P P ℝ) : VecBlendMoments P where
  varCohort := Λ + S
  varPortfolio := 0
  varTarget := Λ
  covEst := 0
  covCohortTarget := Λ
  covPortfolioTarget := 0

/-- **The matrix blend beats one `z_ℓ` per layer** (any `z_ℓ`, in particular each layer's own
best) for every premium `aᵀμⱼ`, in every world. -/
theorem matrix_le_split (m : VecBlendMoments P) (hc : m.varCohortᵀ = m.varCohort)
    (hp : m.varPortfolioᵀ = m.varPortfolio) (hg : m.gap.PosSemidef) (hdet : IsUnit m.gap.det)
    (z : P → ℝ) (a : P → ℝ) :
    a ⬝ᵥ (m.errVar m.bestZ *ᵥ a) ≤ a ⬝ᵥ (m.errVar (diagonal z) *ᵥ a) :=
  m.bestZ_optimal_dotProduct hc hp hg hdet _ a

/-- **The matrix blend beats one `z` on the total** (`Z = z·I`, the split with equal `z_ℓ`) for
every premium `aᵀμⱼ`, in every world. -/
theorem matrix_le_unsplit (m : VecBlendMoments P) (hc : m.varCohortᵀ = m.varCohort)
    (hp : m.varPortfolioᵀ = m.varPortfolio) (hg : m.gap.PosSemidef) (hdet : IsUnit m.gap.det)
    (z : ℝ) (a : P → ℝ) :
    a ⬝ᵥ (m.errVar m.bestZ *ᵥ a) ≤ a ⬝ᵥ (m.errVar (diagonal fun _ => z) *ᵥ a) :=
  matrix_le_split m hc hp hg hdet _ a

/-- The MSE of a premium `aᵀμⱼ` under `layerMoments` and a diagonal credibility matrix:
`Σᵢⱼ aᵢaⱼ(zᵢzⱼ(Λ + S)ᵢⱼ − zᵢΛᵢⱼ − Λⱼᵢzⱼ + Λᵢⱼ)`. -/
lemma mse_diagonal (Λ S : Matrix P P ℝ) (z a : P → ℝ) :
    a ⬝ᵥ ((layerMoments Λ S).errVar (diagonal z) *ᵥ a)
      = ∑ i, ∑ j, a i * a j * (z i * z j * (Λ i j + S i j) - z i * Λ i j - Λ j i * z j + Λ i j) := by
  simp only [layerMoments, VecBlendMoments.errVar, VecBlendMoments.gap, VecBlendMoments.cross,
    VecBlendMoments.varRest, diagonal_transpose, sub_zero, add_zero, zero_add, transpose_zero]
  simp only [dotProduct, mulVec, Matrix.add_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- With uncorrelated components in both the levels and the noise (`Λ = diag λ`, `S = diag s`),
the best credibility matrix is the split one: `Z* = diag(λ_ℓ/(λ_ℓ + s_ℓ))`. -/
theorem bestZ_diagonal (lam s : P → ℝ) (hpos : ∀ a, lam a + s a ≠ 0) :
    (layerMoments (diagonal lam) (diagonal s)).bestZ = diagonal fun a => lam a / (lam a + s a) := by
  have hinv : (diagonal fun a => lam a + s a)⁻¹ = diagonal fun a => (lam a + s a)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext a; exact inv_mul_cancel₀ (hpos a)
  simp only [VecBlendMoments.bestZ, VecBlendMoments.cross, VecBlendMoments.gap, layerMoments,
    sub_zero, zero_add, add_zero, transpose_zero, diagonal_transpose, diagonal_add]
  rw [hinv, diagonal_mul_diagonal]
  rfl

/-- **Split can lose to unsplit** (Finding 52). Two layers whose levels share one cohort
deviation (`Λ = 11ᵀ`) and whose cell noise has `S = [[1, ½], [½, 1]]`: each layer's own best
`z` is `Λℓℓ/(Λℓℓ + Sℓℓ) = 1/2`, and the split's MSE for the total is `7/4`; one `z = 4/7` on the
total (its best) has `12/7`. -/
theorem split_lt_unsplit_example :
    let m := layerMoments !![(1 : ℝ), 1; 1, 1] !![1, 1 / 2; 1 / 2, 1]
    (fun _ => (1 : ℝ)) ⬝ᵥ (m.errVar (diagonal fun _ => 4 / 7) *ᵥ fun _ => 1) = 12 / 7 ∧
      (fun _ => (1 : ℝ)) ⬝ᵥ (m.errVar (diagonal ![1 / 2, 1 / 2]) *ᵥ fun _ => 1) = 7 / 4 ∧
      (12 / 7 : ℝ) < 7 / 4 := by
  refine ⟨?_, ?_, by norm_num⟩ <;>
  · simp only [mse_diagonal, Fin.sum_univ_two]
    norm_num

/-- **…and split can win** (Finding 52). Independent layer levels (`Λ = I`) and a noisy top
layer (`S = [[1, ½], [½, 9]]`): the layers' own best `z`s `(1/2, 1/10)` give MSE `29/20` for the
total, every unsplit `z` at least `22/13`. -/
theorem unsplit_lt_split_example (z : ℝ) :
    let m := layerMoments !![(1 : ℝ), 0; 0, 1] !![1, 1 / 2; 1 / 2, 9]
    (fun _ => (1 : ℝ)) ⬝ᵥ (m.errVar (diagonal ![1 / 2, 1 / 10]) *ᵥ fun _ => 1) = 29 / 20 ∧
      (29 / 20 : ℝ) < 22 / 13 ∧
      22 / 13 ≤ (fun _ => (1 : ℝ)) ⬝ᵥ (m.errVar (diagonal fun _ => z) *ᵥ fun _ => 1) := by
  refine ⟨?_, by norm_num, ?_⟩
  · simp only [mse_diagonal, Fin.sum_univ_two]
    norm_num
  · simp only [mse_diagonal, Fin.sum_univ_two]
    norm_num
    nlinarith [sq_nonneg (z - 2 / 13)]

end Credibility.Layers
