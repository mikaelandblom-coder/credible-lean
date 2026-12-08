import Credibility.LayerEstimation
import Credibility.Layers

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
  `LayerEstimation`'s `Ŝ` and `Λ̂` applied to cards with their own mean `mⱼ`, level covariance
  `Λⱼ` and noise `Sⱼ` (a layer straddling the limits of some cards, or amounts pooled where shares
  are common) estimate, in every world with these moments,
  `E Ŝ = S̄ = Σⱼ (Tⱼ − 1)Sⱼ / Σⱼ (Tⱼ − 1)` and, with `wⱼ = vⱼ/v`, `D = Σⱼ wⱼ(1 − wⱼ)`,
  `m̄ = Σⱼ wⱼmⱼ`,
  `E Λ̂ = D⁻¹(Σⱼ wⱼ(1 − wⱼ)Λⱼ + Σⱼ wⱼ(mⱼ − m̄)(mⱼ − m̄)ᵀ + v⁻¹ Σⱼ (1 − wⱼ)(Sⱼ − S̄))`.
  The spread of the cards' means enters `Λ̂` as level variance: a limit effect that is not in the
  tariff raises every card's `ẑ` on the layers it touches. With common moments this is
  `LayerEstimation.lambdaHat_unbiased`.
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
  {m : J → P → ℝ} {Λ S : J → Matrix P P ℝ} {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  (C : Hetero obs v m Λ S Pr)

namespace Hetero

/-- **What `Ŝ` estimates when the cards' noise differs**: the average `S̄` of the `Sⱼ` weighted by
the degrees of freedom `Tⱼ − 1`. The means and levels cancel within a card. -/
theorem withinS_integral (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) :
    Matrix.of (fun p r => Pr[fun ω => withinS obs v C.X ω p r])
      = (∑ j, ((#(obs j) : ℝ) - 1))⁻¹ • ∑ j, ((#(obs j) : ℝ) - 1) • S j := by
  ext p r
  simp only [Matrix.of_apply, withinS, withinSum, Matrix.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => C.integrable_within_cohort j p r]
  simp only [C.integral_within_cohort hv hobs, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- **What `Λ̂` estimates when the cards' moments differ** (Finding 96). With `wⱼ = vⱼ/v`,
`D = Σⱼ wⱼ(1 − wⱼ)`, `m̄ = Σⱼ wⱼmⱼ` and `S̄` the average of `withinS_integral`,
`E Λ̂ = D⁻¹(Σⱼ wⱼ(1 − wⱼ)Λⱼ + Σⱼ wⱼ(mⱼ − m̄)(mⱼ − m̄)ᵀ + v⁻¹ Σⱼ (1 − wⱼ)(Sⱼ − S̄))`:
the spread of the cards' means is read as level variance. -/
theorem lambdaHat_integral [Fintype P] [DecidableEq P]
    (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (hJ : 2 ≤ Fintype.card J) (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) :
    let w : J → ℝ := fun j => vtot obs v j / vall obs v
    let mbar : P → ℝ := ∑ j, w j • m j
    let Sbar : Matrix P P ℝ := (∑ j, ((#(obs j) : ℝ) - 1))⁻¹ • ∑ j, ((#(obs j) : ℝ) - 1) • S j
    Matrix.of (fun p r => Pr[fun ω => lambdaHat obs v C.X ω p r])
      = (∑ j, w j * (1 - w j))⁻¹ •
          (∑ j, (w j * (1 - w j)) • Λ j
            + ∑ j, w j • vecMulVec (m j - mbar) (m j - mbar)
            + (vall obs v)⁻¹ • ∑ j, (1 - w j) • (S j - Sbar)) := by
  intro w mbar Sbar
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => vtot_pos hv hobs j) univ_nonempty
  have hw : ∑ j, w j = 1 := by simp only [w]; rw [← sum_div]; exact div_self hall.ne'
  have hwv : ∀ j, w j * (vtot obs v j)⁻¹ = (vall obs v)⁻¹ := fun j => by
    simp only [w]; field_simp [(vtot_pos hv hobs j).ne']
  have hS := withinS_integral C hv hobs hdf
  have hSi : ∀ p r, Integrable (fun ω => withinS obs v C.X ω p r) Pr := fun p r => by
    simp only [withinS, withinSum, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (integrable_finsetSum _ fun j _ => C.integrable_within_cohort j p r).const_mul _
  have hSe : ∀ p r, Pr[fun ω => withinS obs v C.X ω p r] = Sbar p r := fun p r => by
    have e := congrFun (congrFun hS p) r
    simp only [Matrix.of_apply] at e
    exact e
  have hL := CoreVector.integral_correctedLambda_eq (fun x => C.memLp_cohortMean x.1 x.2) w
    (fun ω i k => if i = k then (vtot obs v i)⁻¹ • withinS obs v C.X ω else 0)
    (fun i k => if i = k then (vtot obs v i)⁻¹ • Sbar else 0)
    (fun i k p r => by
      by_cases h : i = k
      · simpa [h] using (hSi p r).const_mul (vtot obs v k)⁻¹
      · simp [h])
    (fun i k p r => by
      by_cases h : i = k <;> simp [h, integral_const_mul, hSe])
  have hsp := CoreVector.integral_spread_eq (fun x => cohortMean obs v C.X x.1 x.2) m
    (fun j i => if j = i then Λ j + (vtot obs v j)⁻¹ • S j else 0)
    (fun x => C.memLp_cohortMean x.1 x.2) (fun j p => C.integral_cohortMean hv hobs j p)
    (fun j i p r => by
      rw [C.cov_cohortMean hv hobs]
      by_cases h : j = i <;> simp [h, div_eq_inv_mul]) w hw
  change Matrix.of (fun p r => Pr[fun ω => CoreVector.correctedLambda w
    (fun x => cohortMean obs v C.X x.1 x.2)
    (fun ω i k => if i = k then (vtot obs v i)⁻¹ • withinS obs v C.X ω else 0) ω p r]) = _
  rw [hL, hsp]
  ext p r
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    vecMulVec_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_ite, smul_zero,
    sum_ite_eq, mem_univ, ite_true]
  have hmb : ∀ q, mbar q = ∑ k, w k * m k q := fun q => by simp [mbar]
  have h3 : 1 - ∑ j, w j ^ 2 = ∑ j, w j * (1 - w j) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw, sq]
  have key : ∑ c, w c * (Λ c p r + (vtot obs v c)⁻¹ * S c p r)
      - ∑ c, w c * w c * (Λ c p r + (vtot obs v c)⁻¹ * S c p r)
      - ∑ x, w x * ((vtot obs v x)⁻¹ * Sbar p r) + ∑ x, w x * w x * ((vtot obs v x)⁻¹ * Sbar p r)
      = ∑ x, w x * (1 - w x) * Λ x p r + (vall obs v)⁻¹ * ∑ c, (1 - w c) * (S c p r - Sbar p r) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    linear_combination (S c p r - Sbar p r) * (1 - w c) * hwv c
  rw [h3, hmb, hmb]
  congr 1
  linear_combination key

end Hetero

end LayerEstimation

end Credibility
