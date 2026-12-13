import Credibility.Fitting.LayerEstimation
import Credibility.Models.Layers
/-!
# Layers under sums insured: units, and pooling cards whose limits differ (Finding 96)

A cover with sum insured `L` pays `min(X, L)`, so in a grid of layers cut in amounts a claim stops
inside the layer that holds `L`, the layers above it are structurally empty, and the claims at the
limit form a mass point. `notes/sums-insured.md` sorts what follows from existing results
(dropping empty layers is `Layers` on fewer layers; a mass point changes the size of `S`, not its
scaling with volume, `LayerMoments.covariance_csum`; a ragged grid of reachable layers is
`Blup` with a layer-indicator design). Two things are new here.

* `VecBlendMoments.bestZ_conj`, `errVar_conj` (units): measuring the layers in other units,
  `μ ↦ Dμ` for an invertible `D` (amounts against shares of a fixed sum insured: `D` diagonal),
  turns every moment `M` into `DMDᵀ`, the best matrix into `DZ*D⁻¹` and the error covariance
  into `D·errVar·Dᵀ`. So with known moments the premium of a card does not depend on whether its
  layers are cut in amounts or in shares; the choice matters only through which moments are common
  across cards.
* `Hetero.withinS_integral`, `Hetero.lambdaHat_integral` (pooling cards whose moments differ):
  `LayerEstimation`'s `Ŝ` and `Λ̂` (`withinSI`, `lambdaHatI` of the cells) applied to cards with their own mean `mⱼ`, level covariance
  `Λⱼ` and noise `Sⱼ` (a layer straddling the limits of some cards, or amounts pooled where shares
  are common) estimate, in every world with these moments,
  `E Ŝ = S̄ = Σⱼ (Tⱼ − 1)Sⱼ / Σⱼ (Tⱼ − 1)` and, with `wⱼ = vⱼ/v`, `D = Σⱼ wⱼ(1 − wⱼ)`,
  `m̄ = Σⱼ wⱼmⱼ`,
  `E Λ̂ = D⁻¹(Σⱼ wⱼ(1 − wⱼ)Λⱼ + Σⱼ wⱼ(mⱼ − m̄)(mⱼ − m̄)ᵀ + v⁻¹ Σⱼ (1 − wⱼ)(Sⱼ − S̄))`.
  The spread of the cards' means enters `Λ̂` as level variance: a limit effect that is not in the
  tariff raises every card's `ẑ` on the layers it touches. With common moments this is
  `LayerEstimation.Cells.lambdaHat_unbiased`. Both are the Core statements `withinSI_unbiased`,
  `lambdaHatI_unbiased` (a `Λⱼ`, `Sⱼ` per card in the table) read on the cells, plus `Λ̂` at the
  cards' means, which the design with one level per layer does not contain.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility

namespace VecBlendMoments

variable {P : Type*} [Fintype P]

/-- The moments of the layers in other units, `μ ↦ Dμ`: every moment `M` becomes `DMDᵀ`. -/
def conj (m : VecBlendMoments P) (D : Matrix P P ℝ) : VecBlendMoments P where
  varCohort := D * m.varCohort * Dᵀ
  varPortfolio := D * m.varPortfolio * Dᵀ
  varTarget := D * m.varTarget * Dᵀ
  covEst := D * m.covEst * Dᵀ
  covCohortTarget := D * m.covCohortTarget * Dᵀ
  covPortfolioTarget := D * m.covPortfolioTarget * Dᵀ

variable (m : VecBlendMoments P) (D : Matrix P P ℝ)

lemma conj_gap : (m.conj D).gap = D * m.gap * Dᵀ := by
  simp only [gap, conj, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]

lemma conj_cross : (m.conj D).cross = D * m.cross * Dᵀ := by
  simp only [cross, conj, Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
    Matrix.sub_mul]

lemma conj_varRest : (m.conj D).varRest = D * m.varRest * Dᵀ := by
  simp only [varRest, conj, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_add,
    Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]

variable [DecidableEq P]

/-- **The matrix blend does not depend on the units of the layers**: in units `Dμ` the best
matrix is `DZ*D⁻¹`. Amounts against shares of a fixed sum insured is `D` diagonal. -/
theorem bestZ_conj (hD : IsUnit D.det) : (m.conj D).bestZ = D * m.bestZ * D⁻¹ := by
  have hDt : IsUnit Dᵀ.det := by rwa [det_transpose]
  simp only [bestZ, conj_gap, conj_cross, transpose_mul, transpose_transpose, Matrix.mul_inv_rev,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Dᵀ, Matrix.mul_nonsing_inv _ hDt, Matrix.one_mul]

/-- The error covariance in units `Dμ` of the blend with `DZD⁻¹` is `D·errVar(Z)·Dᵀ`, so every
premium `aᵀμ` has the same error in either units. -/
theorem errVar_conj (hD : IsUnit D.det) (Z : Matrix P P ℝ) :
    (m.conj D).errVar (D * Z * D⁻¹) = D * m.errVar Z * Dᵀ := by
  have hinv : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul _ hD
  have hinvt : Dᵀ * (D⁻¹)ᵀ = 1 := by rw [← transpose_mul, hinv, transpose_one]
  simp only [errVar, conj_gap, conj_cross, conj_varRest, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
  simp only [← Matrix.mul_assoc (D⁻¹) D, hinv, Matrix.one_mul, ← Matrix.mul_assoc Dᵀ (D⁻¹)ᵀ, hinvt,
    transpose_transpose]

end VecBlendMoments

namespace LayerEstimation

variable {Ω J T P : Type*} [MeasurableSpace Ω]

variable {obs : J → Finset T} {v : J → T → ℝ} [DecidableEq J] [DecidableEq T] [Fintype J]
  [Fintype P] [DecidableEq P] {m : J → P → ℝ} {Λ S : J → Matrix P P ℝ} {Pr : Measure Ω}
  [IsProbabilityMeasure Pr] (C : Hetero obs v m Λ S Pr)

namespace Hetero

/-- **What `Ŝ` estimates when the cards' noise differs**: the average `S̄` of the `Sⱼ` weighted by
the degrees of freedom `Tⱼ − 1` (`sbar`). The means and levels cancel within a card:
`withinSI_unbiased` under the design with one level per card, read on the cells. -/
theorem withinS_integral (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty) :
    Matrix.of (fun p r => Pr[fun ω => withinSI obs v (cellData C.X ω) p r]) = sbar obs S := by
  ext p r
  have h := withinSI_unbiased hv hobs Λ S p r
  rw [Matrix.of_apply, C.integral_cellData h, cellMean_eq_cohortDesign, h.apply_mulVec_eq_zero,
    add_zero]

/-- **What `Λ̂` estimates when the cards' moments differ** (Finding 96). With `wⱼ = vⱼ/v`,
`D = Σⱼ wⱼ(1 − wⱼ)`, `m̄ = Σⱼ wⱼmⱼ` and `S̄` the average of `withinS_integral`,
`E Λ̂ = D⁻¹(Σⱼ wⱼ(1 − wⱼ)Λⱼ + Σⱼ wⱼ(mⱼ − m̄)(mⱼ − m̄)ᵀ + v⁻¹ Σⱼ (1 − wⱼ)(Sⱼ − S̄))`:
the spread of the cards' means is read as level variance. `lambdaHatI_unbiased` gives the first
and last terms; the cards' means are not in its design (one level per layer), so `Λ̂` at the means,
the spread of the `mⱼ`, is added (`Hetero.integral_cellData`). -/
theorem lambdaHat_integral (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (hJ : 2 ≤ Fintype.card J) :
    let w : J → ℝ := fun j => vtot obs v j / vall obs v
    let mbar : P → ℝ := ∑ j, w j • m j
    Matrix.of (fun p r => Pr[fun ω => lambdaHatI obs v (cellData C.X ω) p r])
      = (∑ j, w j * (1 - w j))⁻¹ •
          (∑ j, (w j * (1 - w j)) • Λ j
            + ∑ j, w j • vecMulVec (m j - mbar) (m j - mbar)
            + (vall obs v)⁻¹ • ∑ j, (1 - w j) • (S j - sbar obs S)) := by
  intro w mbar
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => vtot_pos hv hobs j) univ_nonempty
  have hw : ∑ j, w j = 1 := by simp only [w]; rw [← sum_div]; exact div_self hall.ne'
  have h3 : ∑ j, w j * (1 - w j) = 1 - ∑ j, w j ^ 2 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw, sq]
  ext p r
  have h := lambdaHatI_unbiased hv hobs hJ Λ S p r
  rw [Matrix.of_apply, C.integral_cellData h]
  have hW : ∀ p r, withinSI obs v (cellMean m) p r = 0 := fun p r => by
    rw [cellMean_eq_cohortDesign]; exact (withinSI_unbiased hv hobs Λ S p r).apply_mulVec_eq_zero _
  have hc : ∀ j q, cmI obs v (cellMean m) j q = m j q := fun j q => by
    simp only [cmI, cellMean]; rw [← sum_mul, sum_cmv_one hv hobs j, one_mul]
  have hmb : ∀ q, mbar q = ∑ k, w k * m k q := fun q => by simp [mbar]
  simp only [lambdaHatI, spreadI, hc, hW, mul_zero, sub_zero]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, smul_eq_mul,
    vecMulVec_apply, Pi.sub_apply]
  rw [h3]
  simp only [hmb, w]
  ring

end Hetero

end LayerEstimation

end Credibility
