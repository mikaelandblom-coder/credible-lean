import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Best unbiased linear weights (thesis §2.5)

* Cohort level: inverse-variance weights, eq. (23).
* Portfolio level: `b = K⁻¹u / uᵀK⁻¹u`, eqs. (24)–(25).
-/

open Finset Matrix

namespace Credibility

section InverseVariance

variable {T : Type*} [Fintype T]

/-- Inverse-variance weights, eq. (23). -/
noncomputable def invVarWeight (σsq : T → ℝ) (t : T) : ℝ :=
  (σsq t)⁻¹ / ∑ s, (σsq s)⁻¹

lemma sum_inv_pos [Nonempty T] (σsq : T → ℝ) (hσ : ∀ t, 0 < σsq t) :
    0 < ∑ s, (σsq s)⁻¹ :=
  Finset.sum_pos (fun t _ => inv_pos.mpr (hσ t)) Finset.univ_nonempty

theorem sum_invVarWeight [Nonempty T] (σsq : T → ℝ) (hσ : ∀ t, 0 < σsq t) :
    ∑ t, invVarWeight σsq t = 1 := by
  simp only [invVarWeight, ← Finset.sum_div]
  exact div_self (sum_inv_pos σsq hσ).ne'

/-- The minimal error variance. -/
theorem invVarWeight_value [Nonempty T] (σsq : T → ℝ) (hσ : ∀ t, 0 < σsq t) :
    ∑ t, invVarWeight σsq t ^ 2 * σsq t = (∑ s, (σsq s)⁻¹)⁻¹ := by
  have hS := (sum_inv_pos σsq hσ).ne'
  have : ∀ t, invVarWeight σsq t ^ 2 * σsq t = (σsq t)⁻¹ / (∑ s, (σsq s)⁻¹) ^ 2 := by
    intro t
    have := (hσ t).ne'
    simp only [invVarWeight]
    field_simp
  simp only [this, ← Finset.sum_div]
  field_simp

/-- Excess variance of any weights summing to one (journal article, Lemma 3.1 proof):
`Σ cₜ²σₜ² = Σ aₜ²σₜ² + Σ (cₜ − aₜ)²σₜ²` with `a` the inverse-variance weights. -/
theorem invVarWeight_excess (σsq : T → ℝ) (hσ : ∀ t, 0 < σsq t)
    (c : T → ℝ) (hc : ∑ t, c t = 1) :
    ∑ t, c t ^ 2 * σsq t = ∑ t, invVarWeight σsq t ^ 2 * σsq t
      + ∑ t, (c t - invVarWeight σsq t) ^ 2 * σsq t := by
  have : Nonempty T := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hc
  set S := ∑ s, (σsq s)⁻¹
  have hcross : ∑ t, c t * invVarWeight σsq t * σsq t = S⁻¹ := by
    have hS := (sum_inv_pos σsq hσ).ne'
    have : ∀ t, c t * invVarWeight σsq t * σsq t = c t / S := by
      intro t
      have := (hσ t).ne'
      simp only [invVarWeight, S]
      field_simp
    simp only [this, ← Finset.sum_div, hc, one_div]
  have hexp : ∑ t, (c t - invVarWeight σsq t) ^ 2 * σsq t
      = ∑ t, c t ^ 2 * σsq t - 2 * ∑ t, c t * invVarWeight σsq t * σsq t
        + ∑ t, invVarWeight σsq t ^ 2 * σsq t := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hexp, hcross, invVarWeight_value σsq hσ]
  ring

/-- Eq. (23) minimises `Σ aₜ² σₜ²` among weights summing to one. -/
theorem invVarWeight_optimal (σsq : T → ℝ) (hσ : ∀ t, 0 < σsq t)
    (a : T → ℝ) (ha : ∑ t, a t = 1) :
    ∑ t, invVarWeight σsq t ^ 2 * σsq t ≤ ∑ t, a t ^ 2 * σsq t := by
  rw [invVarWeight_excess σsq hσ a ha]
  have : 0 ≤ ∑ t, (a t - invVarWeight σsq t) ^ 2 * σsq t :=
    Finset.sum_nonneg fun t _ => mul_nonneg (sq_nonneg _) (hσ t).le
  linarith

/-- Eq. (23) is the only minimiser (journal article, Lemma 3.1: equality only for `c = a`):
weights summing to one with `Σ cₜ²σₜ² ≤ Σ aₜ²σₜ²` are the inverse-variance weights. -/
theorem invVarWeight_unique (σsq : T → ℝ) (hσ : ∀ t, 0 < σsq t)
    (c : T → ℝ) (hc : ∑ t, c t = 1)
    (hle : ∑ t, c t ^ 2 * σsq t ≤ ∑ t, invVarWeight σsq t ^ 2 * σsq t) :
    c = invVarWeight σsq := by
  rw [invVarWeight_excess σsq hσ c hc] at hle
  have h0 : ∑ t, (c t - invVarWeight σsq t) ^ 2 * σsq t = 0 :=
    le_antisymm (by linarith)
      (Finset.sum_nonneg fun t _ => mul_nonneg (sq_nonneg _) (hσ t).le)
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun t _ => mul_nonneg (sq_nonneg _) (hσ t).le)] at h0
  ext t
  have := h0 t (Finset.mem_univ t)
  rcases mul_eq_zero.mp this with h | h
  · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  · exact absurd h (hσ t).ne'

end InverseVariance

section GLS

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- `uᵀK⁻¹u`, written `K⁻¹ₓₓ` in the thesis. -/
noncomputable def invTotal (K : Matrix J J ℝ) : ℝ := 1 ⬝ᵥ (K⁻¹ *ᵥ 1)

/-- Portfolio weights, eq. (25) (vector form just before (24)). -/
noncomputable def glsWeight (K : Matrix J J ℝ) (j : J) : ℝ :=
  (K⁻¹ *ᵥ 1) j / invTotal K

theorem invTotal_pos [Nonempty J] {K : Matrix J J ℝ} (hK : K.PosDef) : 0 < invTotal K := by
  simpa [invTotal] using hK.inv.dotProduct_mulVec_pos (x := (1 : J → ℝ)) one_ne_zero

theorem sum_glsWeight [Nonempty J] {K : Matrix J J ℝ} (hK : K.PosDef) :
    ∑ j, glsWeight K j = 1 := by
  simp only [glsWeight, ← Finset.sum_div]
  have h := (invTotal_pos hK).ne'
  rw [invTotal, one_dotProduct] at h ⊢
  exact div_self h

lemma glsWeight_eq_smul (K : Matrix J J ℝ) :
    glsWeight K = (invTotal K)⁻¹ • (K⁻¹ *ᵥ 1) := by
  ext j; simp [glsWeight, div_eq_inv_mul]

/-- `v = K b = s² u`: every cohort estimate has the same covariance with the
portfolio estimate, namely `Var(μ̂)`. -/
theorem mulVec_glsWeight {K : Matrix J J ℝ} (hK : K.PosDef) :
    K *ᵥ glsWeight K = fun _ => (invTotal K)⁻¹ := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  rw [glsWeight_eq_smul, mulVec_smul, mulVec_mulVec, mul_nonsing_inv K hdet, one_mulVec]
  ext j; simp

/-- Eq. (24): the minimal portfolio error variance `s² = 1 / K⁻¹ₓₓ`. -/
theorem glsWeight_value [Nonempty J] {K : Matrix J J ℝ} (hK : K.PosDef) :
    glsWeight K ⬝ᵥ (K *ᵥ glsWeight K) = (invTotal K)⁻¹ := by
  rw [mulVec_glsWeight hK]
  simp only [dotProduct, ← Finset.sum_mul, sum_glsWeight hK, one_mul]

/-- Excess variance of any unbiased weights (journal article, Thm 3.2): for `uᵀc = 1`,
`cᵀKc = s² + (c − b)ᵀK(c − b)` with `b` the GLS weights and `s² = bᵀKb`. -/
theorem glsWeight_excess {K : Matrix J J ℝ} (hK : K.PosDef) (c : J → ℝ)
    (hc : ∑ j, c j = 1) :
    c ⬝ᵥ (K *ᵥ c) = glsWeight K ⬝ᵥ (K *ᵥ glsWeight K)
      + (c - glsWeight K) ⬝ᵥ (K *ᵥ (c - glsWeight K)) := by
  have : Nonempty J := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hc
  set w := glsWeight K
  -- `K` is symmetric, so `wᵀ K c = (K w)ᵀ c`.
  have hsymm : Kᵀ = K := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hK.isHermitian
  have hcw : c ⬝ᵥ (K *ᵥ w) = (invTotal K)⁻¹ := by
    rw [mulVec_glsWeight hK]
    simp only [dotProduct, ← Finset.sum_mul, hc, one_mul]
  have hwc : w ⬝ᵥ (K *ᵥ c) = (invTotal K)⁻¹ := by
    rw [dotProduct_mulVec, ← hsymm, vecMul_transpose, hsymm, dotProduct_comm, hcw]
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [hcw, hwc, glsWeight_value hK]
  ring

/-- `b = K⁻¹u / uᵀK⁻¹u` (just before (24)) minimises `bᵀKb` subject to `uᵀb = 1`. -/
theorem glsWeight_optimal {K : Matrix J J ℝ} (hK : K.PosDef) (b : J → ℝ)
    (hb : ∑ j, b j = 1) :
    glsWeight K ⬝ᵥ (K *ᵥ glsWeight K) ≤ b ⬝ᵥ (K *ᵥ b) := by
  rw [glsWeight_excess hK b hb]
  have := hK.posSemidef.dotProduct_mulVec_nonneg (b - glsWeight K)
  simp only [star_trivial] at this
  linarith

/-- The GLS weights are the only minimiser (journal article, Thm 3.2: equality only for
`c = b`): unbiased weights with `cᵀKc ≤ bᵀKb` are `b`. -/
theorem glsWeight_unique {K : Matrix J J ℝ} (hK : K.PosDef) (c : J → ℝ)
    (hc : ∑ j, c j = 1) (hle : c ⬝ᵥ (K *ᵥ c) ≤ glsWeight K ⬝ᵥ (K *ᵥ glsWeight K)) :
    c = glsWeight K := by
  rw [glsWeight_excess hK c hc] at hle
  by_contra hne
  have := hK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  simp only [star_trivial] at this
  linarith

/-- `(cK)⁻¹ = c⁻¹K⁻¹` for `c ≠ 0`, also when `K` is singular (both sides are `0`). -/
theorem inv_smul_of_ne_zero (K : Matrix J J ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • K)⁻¹ = c⁻¹ • K⁻¹ := by
  by_cases h : IsUnit K.det
  · exact Matrix.inv_smul' (A := K) (k := Units.mk0 c hc) (h := h)
  · have h' : ¬ IsUnit (c • K).det := by
      rw [det_smul, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at h
      simp [h]
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', smul_zero]

/-- Scaling `K` by `c ≠ 0` scales `uᵀK⁻¹u` by `c⁻¹`. -/
theorem invTotal_smul (K : Matrix J J ℝ) {c : ℝ} (hc : c ≠ 0) :
    invTotal (c • K) = c⁻¹ * invTotal K := by
  rw [invTotal, invTotal, inv_smul_of_ne_zero K hc, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The GLS weights do not change when `K` is scaled by `c ≠ 0`. -/
theorem glsWeight_smul (K : Matrix J J ℝ) {c : ℝ} (hc : c ≠ 0) :
    glsWeight (c • K) = glsWeight K := by
  ext j
  rw [glsWeight, glsWeight, invTotal_smul K hc, inv_smul_of_ne_zero K hc, smul_mulVec,
    Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hc)]

end GLS
end Credibility
