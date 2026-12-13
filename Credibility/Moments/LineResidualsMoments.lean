import Credibility.Fitting.LineResiduals
import Credibility.Moments.CoreVectorMoments
import Credibility.Fitting.FactorHenderson
/-!
# The moment layer for the cohort lines (extension, distribution-free)

`LineResiduals.lean` estimates the noise for every *fixed* line. Here the lines are random: the
cell table is `lineCov + D(I ⊗ Λ)Dᵀ` (`lineLevelCov`), each cohort's line varying around a common
`b` with covariance `Λ` (`levelM`, `design_levelM_apply`), means `Uⱼb` (the common-line design
`D·stack`, `commonLine_apply`). Every estimator is a function of the data vector, and its
expectation for actual random cells is `Core.UnbiasedMean.integral_eq`.

* A form unbiased for every fixed line stays unbiased when the lines are random
  (`Model.unbiasedMean_add_design` in `FactorHenderson`: adding `DMDᵀ` to the table, `M`
  symmetric), so the residual estimators of `LineResiduals.lean` keep their expectations.
* The fitted lines `β̂ⱼ = GⱼXⱼ` (`fitW`, `coef`) see the common line as `b` (`commonLine_transpose_fitW`)
  and have covariance `δⱼᵢΛ + Nⱼᵢ` against the table (`bil_fitW`), `N` the noise passed through
  the fit (`noiseN`).
* `N̂` (`noiseHat`) is `N` with `σ²`, `σ²ρ` replaced by residual estimates, and the corrected
  moment `Λ̂` (`lambdaHat`, `CoreVector.correctedLambda`) is unbiased for `Λ`
  (`unbiasedMean_lambdaHat`; the spread is `Core.unbiasedMean_weighted_spread`), with the pooled
  SUR estimators for any volumes (`unbiasedMean_lambdaHat_pooled`). S67's fit
  (`studies/runs/vector-lambda-shocks.js`) is this with divisor `T - 2`, exact for equal exposure
  shapes (`unbiasedMean_cross_of_shape`).
-/

open Finset Matrix

namespace Credibility.LineResiduals
open Credibility.Model

variable {J T B : Type*} [Fintype J] [DecidableEq J]
  [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

/-- The covariance of the stacked coefficients when each cohort's line varies around the
common mean with covariance `Λ`, independently across cohorts: `δᵢⱼΛ`. -/
def levelM (Λ : Matrix B B ℝ) : Matrix (J × B) (J × B) ℝ :=
  fun x y => if x.1 = y.1 then Λ x.2 y.2 else 0

omit [Fintype T] [DecidableEq T] [DecidableEq B] in
lemma design_levelM_apply (U : J → Matrix T B ℝ) (Λ : Matrix B B ℝ) (j i : J) (t s : T) :
    (blockDesign U * levelM (J := J) Λ * (blockDesign U)ᵀ) (j, t) (i, s)
      = if j = i then (U j * Λ * (U j)ᵀ) t s else 0 := by
  simp only [Matrix.mul_apply, transpose_apply, blockDesign, levelM, Fintype.sum_prod_type]
  by_cases h : j = i
  · subst h
    simp [ite_mul, mul_ite, sum_ite_eq']
  · simp [ite_mul, mul_ite, Ne.symm h, h]

variable (w : J → T → ℝ) (U : J → Matrix T B ℝ)

/-- The weighted least-squares coefficient map `Gⱼ = (VⱼᵀVⱼ)⁻¹VⱼᵀWⱼ^{1/2}`: `β̂ⱼ = GⱼXⱼ`. -/
noncomputable def fitW (j : J) : Matrix B T ℝ :=
  ((white w U j)ᵀ * white w U j)⁻¹ * (white w U j)ᵀ * diagonal (fun t => √(w j t))

/-- The noise covariance of the fitted coefficients, `Nⱼᵢ = σ²cⱼᵢ GⱼWⱼ^{-1/2}Wᵢ^{-1/2}Gᵢᵀ`. -/
noncomputable def noiseN (σ2 ρ : ℝ) (j i : J) : Matrix B B ℝ := fun p r =>
  σ2 * (if j = i then 1 else ρ) * ∑ s, fitW w U j p s * fitW w U i r s / (√(w j s) * √(w i s))

variable {w U}

omit [Fintype J] [DecidableEq J] in
lemma fitW_mul {j : J} (h : IsUnit ((white w U j)ᵀ * white w U j).det) :
    fitW w U j * U j = 1 := by
  rw [fitW, Matrix.mul_assoc, ← white, Matrix.mul_assoc, nonsing_inv_mul _ h]

variable (w U) in
/-- The cell table when each cohort's line varies around a common line `b` with covariance `Λ`,
independently across cohorts and of the noise: `lineCov + D(I ⊗ Λ)Dᵀ`, i.e.
`δₜₛσ²cᵢⱼ/√(wⱼₜwᵢₜ) + δᵢⱼ(UⱼΛUⱼᵀ)ₜₛ` (`design_levelM_apply`). The means are `Uⱼb`, the design
`D·stack` (`commonLine_apply`). -/
noncomputable def lineLevelCov (σ2 ρ : ℝ) (Λ : Matrix B B ℝ) : J × T → J × T → ℝ := fun p q =>
  lineCov w σ2 ρ p q + (blockDesign U * levelM (J := J) Λ * (blockDesign U)ᵀ) p q

omit [Fintype T] [DecidableEq T] in
/-- The common-line design: cell `(j, t)` has mean `(Uⱼb)ₜ`. -/
lemma commonLine_apply (q : J × T) (c : B) :
    (blockDesign U * CoreVector.stack J B) q c = U q.1 q.2 c := by
  simp [Matrix.mul_apply, blockDesign, CoreVector.stack, Fintype.sum_prod_type, eq_comm]

/-- Coefficient `p` of cohort `j`'s fit sees the common line as `bₚ`, whatever `j`. -/
lemma commonLine_transpose_fitW {j : J} (h : IsUnit ((white w U j)ᵀ * white w U j).det) (p : B) :
    (blockDesign U * CoreVector.stack J B)ᵀ *ᵥ Core.cohortForm j (fitW w U j p)
      = fun c => (1 : Matrix B B ℝ) p c := by
  ext c
  rw [← fitW_mul h]
  simp only [mulVec, dotProduct, transpose_apply, commonLine_apply]
  rw [Matrix.mul_apply]
  simp_rw [mul_comm (U _ _ c)]
  exact Core.sum_cohortForm_mul j (fitW w U j p) (fun q => U q.1 q.2 c)

/-- The fitted coefficients against the cell table: `δⱼᵢΛ + Nⱼᵢ`, the lines' own variation plus
the noise passed through the fit (`noiseN`). -/
lemma bil_fitW {σ2 ρ : ℝ} {Λ : Matrix B B ℝ} (h : ∀ j, IsUnit ((white w U j)ᵀ * white w U j).det)
    (j i : J) (p r : B) :
    Core.bil (lineLevelCov w U σ2 ρ Λ) (Core.cohortForm j (fitW w U j p))
      (Core.cohortForm i (fitW w U i r))
      = (if j = i then Λ p r else 0) + noiseN w U σ2 ρ j i p r := by
  rw [Core.bil, Core.sum_cohort_pair]
  simp only [lineLevelCov, design_levelM_apply, mul_add, sum_add_distrib]
  rw [add_comm]
  congr 1
  · -- the lines' own variation
    by_cases hji : j = i
    · subst hji
      simp only [ite_true]
      have e : fitW w U j * (U j * Λ * (U j)ᵀ) * (fitW w U j)ᵀ = Λ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fitW_mul (h j), Matrix.one_mul,
          Matrix.mul_assoc, ← transpose_mul, fitW_mul (h j), transpose_one, Matrix.mul_one]
      conv_rhs => rw [← e]
      simp only [Matrix.mul_apply, transpose_apply, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp [hji]
  · -- the noise
    simp only [lineCov, noiseN, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_sum]
    exact sum_congr rfl fun s _ => by ring

variable (w U) in
/-- The fitted coefficients `β̂ⱼ = GⱼXⱼ` of the data, indexed by `(j, p)`. -/
noncomputable def coef (X : J × T → ℝ) (x : J × B) : ℝ := ∑ s, fitW w U x.1 x.2 s * X (x.1, s)

variable (w U) in
/-- The noise estimate of the fitted lines: `N̂ⱼᵢ = ŝ²ⱼᵢ GⱼWⱼ^{-1/2}Wᵢ^{-1/2}Gᵢᵀ` with
`ŝ²ⱼᵢ = s2f(X)` on the diagonal (an estimate of `σ²`) and `rf(X)` off it (of `σ²ρ`). -/
noncomputable def noiseHat (s2f rf : (J × T → ℝ) → ℝ) (X : J × T → ℝ) : J → J → Matrix B B ℝ :=
  fun j i p r => (if j = i then s2f X else rf X)
    * ∑ s, fitW w U j p s * fitW w U i r s / (√(w j s) * √(w i s))

variable (w U) in
/-- The corrected moment `Λ̂` of the fitted lines (`CoreVector.correctedLambda`) with weights `v`
and the noise estimate `N̂` (`noiseHat`). -/
noncomputable def lambdaHat (v : J → ℝ) (s2f rf : (J × T → ℝ) → ℝ) (X : J × T → ℝ) :
    Matrix B B ℝ :=
  CoreVector.correctedLambda v (fun x (_ : Unit) => coef w U X x) (fun _ => noiseHat w U s2f rf X) ()

/-- **The corrected `Λ̂` of the cohort lines is unbiased**: fit each cohort's line by weighted
least squares, estimate `σ²` and `σ²ρ` by any forms in the residuals that are unbiased for
every fixed line (e.g. `unbiasedMean_s2`, `unbiasedMean_cross`), build `N̂` from them, and the
corrected moment `Λ̂` of the fitted lines is unbiased for `Λ` when the lines vary around a
common line with covariance `Λ` (`lineLevelCov`). Distribution-free: `Core.UnbiasedMean.integral_eq`
gives `E Λ̂ = Λ` for any random cells with these moments. -/
theorem unbiasedMean_lambdaHat {σ2 ρ : ℝ} {Λ : Matrix B B ℝ} (hΛ : Λᵀ = Λ)
    (h : ∀ j, IsUnit ((white w U j)ᵀ * white w U j).det) {s2f rf : (J × T → ℝ) → ℝ}
    (hs2 : Core.UnbiasedMean (lineCov w σ2 ρ) (blockDesign U) s2f σ2)
    (hr : Core.UnbiasedMean (lineCov w σ2 ρ) (blockDesign U) rf (σ2 * ρ))
    (v : J → ℝ) (hv : ∑ j, v j = 1) (hv2 : ∑ j, v j ^ 2 ≠ 1) (p r : B) :
    Core.UnbiasedMean (lineLevelCov w U σ2 ρ Λ) (blockDesign U * CoreVector.stack J B)
      (fun X => lambdaHat w U v s2f rf X p r) (Λ p r) := by
  have hM : (levelM (J := J) Λ)ᵀ = levelM Λ := by
    ext x y
    by_cases hxy : x.1 = y.1
    · simp only [transpose_apply, levelM, hxy, ite_true]
      rw [← transpose_apply Λ, hΛ]
    · simp [transpose_apply, levelM, hxy, Ne.symm hxy]
  have lift : ∀ {f θ}, Core.UnbiasedMean (lineCov w σ2 ρ) (blockDesign U) f θ →
      Core.UnbiasedMean (lineLevelCov w U σ2 ρ Λ) (blockDesign U * CoreVector.stack J B) f θ :=
    fun hf => (unbiasedMean_add_design hf hM).of_mul _
  -- the noise estimates
  have hN : ∀ j i, Core.UnbiasedMean (lineLevelCov w U σ2 ρ Λ)
      (blockDesign U * CoreVector.stack J B) (fun X => noiseHat w U s2f rf X j i p r)
      (noiseN w U σ2 ρ j i p r) := fun j i => by
    by_cases hji : j = i
    · refine ((lift hs2).const_mul
        (∑ s, fitW w U j p s * fitW w U i r s / (√(w j s) * √(w i s)))).congr
        (fun X => by simp only [noiseHat, hji, ite_true]; ring) ?_
      simp only [noiseN, hji, ite_true, mul_one]; ring
    · refine ((lift hr).const_mul
        (∑ s, fitW w U j p s * fitW w U i r s / (√(w j s) * √(w i s)))).congr
        (fun X => by simp only [noiseHat, hji, ite_false]; ring) ?_
      simp only [noiseN, hji, ite_false]; ring
  -- the spread of the fitted lines
  have hS := Core.unbiasedMean_weighted_spread (lineLevelCov w U σ2 ρ Λ)
    (blockDesign U * CoreVector.stack J B) v 1 hv one_ne_zero
    (fun t => Core.cohortForm t (fitW w U t p)) (fun t => Core.cohortForm t (fitW w U t r))
    (fun t s => by
      rw [mulVec_sub, commonLine_transpose_fitW (h t), commonLine_transpose_fitW (h s), sub_self])
  obtain ⟨A, hA⟩ : ∃ A : J → J → ℝ, ∀ t s, A t s = (if t = s then Λ p r else 0)
      + noiseN w U σ2 ρ t s p r := ⟨_, fun _ _ => rfl⟩
  have hb : ∀ t s, Core.bil (lineLevelCov w U σ2 ρ Λ) (Core.cohortForm t (fitW w U t p))
      (Core.cohortForm s (fitW w U s r)) = A t s := fun t s => by rw [bil_fitW h, hA]
  have hD : 1 - ∑ j, v j ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hv2)
  refine (((hS.add ((Core.UnbiasedMean.sum univ fun j _ => (hN j j).const_mul (v j)).const_mul
    (-1))).add (Core.UnbiasedMean.sum univ fun i _ => Core.UnbiasedMean.sum univ fun k _ =>
      (hN i k).const_mul (v i * v k))).const_mul (1 - ∑ j, v j ^ 2)⁻¹).congr (fun X => ?_) ?_
  · simp only [lambdaHat, CoreVector.correctedLambda, CoreVector.spread, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul, Matrix.of_apply,
      Core.sum_cohortForm_mul, coef, div_one]
    ring
  · simp only [Core.bil_sub_sub, hb]
    have e1 : ∑ t, ∑ s, v t * v s * (A t t - A t s - A s t + A s s)
        = 2 * (∑ t, v t * A t t - ∑ t, ∑ s, v t * v s * A t s) := by
      have a1 : ∑ t, ∑ s, v t * v s * A t t = ∑ t, v t * A t t := by
        refine sum_congr rfl fun t _ => ?_
        simp only [mul_comm (v t), mul_assoc, ← sum_mul, hv, one_mul]
      have a2 : ∑ t, ∑ s, v t * v s * A s s = ∑ t, v t * A t t := by
        rw [sum_comm]; simpa only [mul_comm (v _) (v _)] using a1
      have a3 : ∑ t, ∑ s, v t * v s * A s t = ∑ t, ∑ s, v t * v s * A t s := by
        rw [sum_comm]; simp only [mul_comm (v _) (v _)]
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, a1, a2, a3]
      ring
    have e2 : ∑ t, v t * A t t = Λ p r + ∑ j, v j * noiseN w U σ2 ρ j j p r := by
      simp only [hA, ite_true, mul_add, sum_add_distrib, ← sum_mul, hv, one_mul]
    have e3 : ∑ t, ∑ s, v t * v s * A t s = (∑ j, v j ^ 2) * Λ p r
        + ∑ i, ∑ k, v i * v k * noiseN w U σ2 ρ i k p r := by
      simp only [hA, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true,
        sum_mul, sq]
    rw [e1, e2, e3]
    field_simp
    ring

/-- **The pooled fit, end to end**: with the pooled `ŝ²` (`s2Pool`) and the pooled `ρ̂ŝ²` with
SUR divisors (`rhoS2Pool`) in `N̂`, the corrected `Λ̂` of the cohort lines is unbiased for any
volumes and designs (`p < T`, `J ≥ 2`, nonzero traces). -/
theorem unbiasedMean_lambdaHat_pooled {σ2 ρ : ℝ} {Λ : Matrix B B ℝ} (hΛ : Λᵀ = Λ)
    (hw : ∀ j t, 0 < w j t) (h : ∀ j, IsUnit ((white w U j)ᵀ * white w U j).det)
    (hT : Fintype.card B < Fintype.card T) (hJ : 1 < Fintype.card J)
    (htr : ∀ i j : J, i ≠ j →
      trace (((1 : Matrix T T ℝ) - hat w U i) * ((1 : Matrix T T ℝ) - hat w U j)) ≠ 0)
    (v : J → ℝ) (hv : ∑ j, v j = 1) (hv2 : ∑ j, v j ^ 2 ≠ 1) (p r : B) :
    Core.UnbiasedMean (lineLevelCov w U σ2 ρ Λ) (blockDesign U * CoreVector.stack J B)
      (fun X => lambdaHat w U v (s2Pool w U) (rhoS2Pool w U) X p r) (Λ p r) := by
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  exact unbiasedMean_lambdaHat hΛ h (unbiasedMean_s2Pool σ2 ρ hw h hT)
    (unbiasedMean_rhoS2Pool σ2 ρ hw h hJ htr) v hv hv2 p r

end Credibility.LineResiduals
