import Credibility.Core.NonnegWeights
/-!
# When the own-data weight leaves `[0, 1]`, any number of cohorts (Finding 130)

The blend `zⱼμ̂ⱼ + (1 - zⱼ)μ̂` with a portfolio estimate `μ̂ = Σᵢ bᵢμ̂ᵢ` that contains the cohort
puts the weight `cⱼ = bⱼ + zⱼ(1 - bⱼ)` on the cohort's own data (`ownWeight`) and `1 - cⱼ` on the
rest of the portfolio, `R = Σ_{i≠j} bᵢμ̂ᵢ/(1 - bⱼ)` (`restWeight`; `Core.blend_eq_ownWeight`).
The weights `b` are arbitrary with `bⱼ ≠ 1`: GLS, exposure shares, nonnegative GLS. (`R` is
unbiased when `Σ b = 1`; the identities do not need it.) Levels are uncorrelated with variance
`τ²`, and `Kⱼⱼ = τ² + vⱼ`. Since `R` leaves out cohort `j`, `(K r)ⱼ = cov(μ̂ⱼ, R) = cov(εⱼ, R)` is
the noise the cohort shares with the rest, `r = restWeight b j`.

* `ownWeight_eq_bestZ`: `cⱼ` is the best factor of `μ̂ⱼ` against `R`
  (`BlendMoments.bestZ_reanchor` with `s = bⱼ`).
* `one_sub_ownWeight`: `1 - cⱼ = (vⱼ - cov(εⱼ, R))/Var(μ̂ⱼ - R)`.
* **`one_lt_ownWeight_iff`**: `cⱼ > 1` iff `vⱼ < cov(εⱼ, R)`: the shared noise exceeds the own noise.
* **`ownWeight_neg_iff`**: `cⱼ < 0` iff `E(R - μⱼ)² < cov(εⱼ, R)`.
* `one_lt_portMoments_bestZ_iff`: the factor `zⱼ` itself also flips with the sign of `1 - bⱼ`.
* `ownWeight_glsWeight`: for the GLS weights `zⱼ` is eq. (26).

The six-moment forms (any two estimates of one target) are `BlendMoments.one_lt_bestZ_iff` and
`BlendMoments.bestZ_neg_iff`.
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Matrix J J ℝ} {τ2 : ℝ} {b v : J → ℝ} {j : J}

/-- The weights of the rest of the portfolio, `R = Σ_{i≠j} bᵢμ̂ᵢ/(1 - bⱼ)`. -/
noncomputable def restWeight (b : J → ℝ) (j : J) : J → ℝ :=
  (1 - b j)⁻¹ • (b - b j • Pi.single j 1)

/-- The own-data weight `cⱼ = bⱼ + zⱼ(1 - bⱼ)` of the best blend with the portfolio `Σᵢ bᵢμ̂ᵢ`. -/
noncomputable def ownWeight (K : Matrix J J ℝ) (τ2 : ℝ) (b : J → ℝ) (j : J) : ℝ :=
  b j + (portMoments K τ2 b j).bestZ * (1 - b j)

omit [Fintype J] in
@[simp] lemma restWeight_self (b : J → ℝ) (j : J) : restWeight b j j = 0 := by
  simp [restWeight]

/-- `cov(μ̂ⱼ, R) = Σ_{i≠j} Kⱼᵢbᵢ/(1 - bⱼ)`. -/
lemma mulVec_restWeight (K : Matrix J J ℝ) (b : J → ℝ) (j : J) :
    (K *ᵥ restWeight b j) j = (∑ i ∈ univ.erase j, K j i * b i) / (1 - b j) := by
  have : (K *ᵥ b) j = K j j * b j + ∑ i ∈ univ.erase j, K j i * b i :=
    (add_sum_erase _ (fun i => K j i * b i) (mem_univ j)).symm
  simp only [restWeight, mulVec_smul, mulVec_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, this]
  simp [Matrix.col]
  ring

/-- The moments against `R` are those against the portfolio, re-anchored at the share `bⱼ`. -/
theorem portMoments_reanchor (hK : K.IsHermitian) (hb : b j ≠ 1) :
    (portMoments K τ2 b j).reanchor (b j) = portMoments K τ2 (restWeight b j) j := by
  have h1 : 1 - b j ≠ 0 := sub_ne_zero.mpr hb.symm
  have hs : b ⬝ᵥ (K *ᵥ Pi.single j 1) = (K *ᵥ b) j := by
    rw [dotProduct_mulVec_comm_of_isHermitian hK]; simp
  have hj : (K *ᵥ Pi.single j 1) j = K j j := by simp [Matrix.col]
  simp only [BlendMoments.reanchor, portMoments, restWeight_self, BlendMoments.mk.injEq, true_and]
  simp only [restWeight, mulVec_smul, mulVec_sub, dotProduct_smul, smul_dotProduct,
    dotProduct_sub, sub_dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hs, hj,
    single_dotProduct, one_mul]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `Var(μ̂ⱼ - R) > 0`: `R` does not contain cohort `j`. -/
theorem portMoments_restWeight_gap_pos (hK : K.PosDef) :
    0 < (portMoments K τ2 (restWeight b j) j).gap := by
  rw [portMoments_gap hK.isHermitian]
  have hne : Pi.single j 1 - restWeight b j ≠ 0 := fun h => by simpa using congrFun h j
  simpa using hK.dotProduct_mulVec_pos hne

/-- **The own-data weight is the best factor of the cohort against the rest of the portfolio.** -/
theorem ownWeight_eq_bestZ (hK : K.PosDef) (hb : b j ≠ 1) :
    ownWeight K τ2 b j = (portMoments K τ2 (restWeight b j) j).bestZ := by
  have hg := portMoments_restWeight_gap_pos (τ2 := τ2) (b := b) (j := j) hK
  rw [← portMoments_reanchor hK.isHermitian hb] at hg ⊢
  rw [BlendMoments.bestZ_reanchor _ hb, ownWeight, mul_comm]
  intro h0
  rw [BlendMoments.gap_reanchor _ hb, h0, zero_div] at hg
  exact hg.false

/-- `1 - cⱼ = (vⱼ - cov(εⱼ, R))/Var(μ̂ⱼ - R)`. -/
theorem one_sub_ownWeight (hK : K.PosDef) (hb : b j ≠ 1) (hKjj : K j j = τ2 + v j) :
    1 - ownWeight K τ2 b j = (v j - (K *ᵥ restWeight b j) j)
      / ((Pi.single j 1 - restWeight b j) ⬝ᵥ (K *ᵥ (Pi.single j 1 - restWeight b j))) := by
  rw [ownWeight_eq_bestZ hK hb, BlendMoments.one_sub_bestZ _ (portMoments_restWeight_gap_pos hK).ne',
    portMoments_gap hK.isHermitian]
  simp [portMoments, hKjj]

/-- **Finding 130: the own-data weight exceeds one iff the noise the cohort shares with the rest of
the portfolio exceeds its own noise**, `vⱼ < cov(εⱼ, R)`; any number of cohorts, any `K ≻ 0`, any
portfolio weights with `bⱼ ≠ 1`. -/
theorem one_lt_ownWeight_iff (hK : K.PosDef) (hb : b j ≠ 1) (hKjj : K j j = τ2 + v j) :
    1 < ownWeight K τ2 b j ↔ v j < (K *ᵥ restWeight b j) j := by
  rw [ownWeight_eq_bestZ hK hb, BlendMoments.one_lt_bestZ_iff _ (portMoments_restWeight_gap_pos hK)]
  simp [portMoments, hKjj]

/-- **…and it is negative iff that shared noise exceeds the error of the rest as an estimate of
`μⱼ`**: `E(R - μⱼ)² = τ² + Var R < cov(εⱼ, R)`. -/
theorem ownWeight_neg_iff (hK : K.PosDef) (hb : b j ≠ 1) :
    ownWeight K τ2 b j < 0 ↔
      τ2 + restWeight b j ⬝ᵥ (K *ᵥ restWeight b j) < (K *ᵥ restWeight b j) j := by
  rw [ownWeight_eq_bestZ hK hb, BlendMoments.bestZ_neg_iff _ (portMoments_restWeight_gap_pos hK)]
  simp [portMoments, BlendMoments.errVar, add_comm]

/-- **The factor `zⱼ` has a second switch, the sign of `1 - bⱼ`**, since
`1 - cⱼ = (1 - bⱼ)(1 - zⱼ)`: `zⱼ > 1` iff the shared noise exceeds the own noise and `bⱼ < 1`, or it
is below and `bⱼ > 1` (past the singularity). -/
theorem one_lt_portMoments_bestZ_iff (hK : K.PosDef) (hb : b j ≠ 1) (hKjj : K j j = τ2 + v j) :
    1 < (portMoments K τ2 b j).bestZ ↔
      (v j < (K *ᵥ restWeight b j) j ∧ b j < 1) ∨ ((K *ᵥ restWeight b j) j < v j ∧ 1 < b j) := by
  have hg := portMoments_restWeight_gap_pos (τ2 := τ2) (b := b) (j := j) hK
  have hlt : ownWeight K τ2 b j < 1 ↔ (K *ᵥ restWeight b j) j < v j := by
    rw [ownWeight_eq_bestZ hK hb, BlendMoments.bestZ_lt_one_iff _ hg]
    simp [portMoments, hKjj]
  rw [← one_lt_ownWeight_iff hK hb hKjj, ← hlt, ownWeight]
  set z := (portMoments K τ2 b j).bestZ
  have key : b j + z * (1 - b j) - 1 = (z - 1) * (1 - b j) := by ring
  have h1 : 1 < b j + z * (1 - b j) ↔ 0 < (z - 1) * (1 - b j) := by rw [← key, sub_pos]
  have h2 : b j + z * (1 - b j) < 1 ↔ (z - 1) * (1 - b j) < 0 := by rw [← key, sub_neg]
  rw [h1, h2]
  rcases lt_or_gt_of_ne hb with h | h
  · simp [h, h.not_gt, mul_pos_iff_of_pos_right (sub_pos.2 h)]
  · simp [h, h.not_gt, mul_neg_iff, sub_neg.2 h, (sub_neg.2 h).not_gt]

/-- The moments with the GLS weights are those of eq. (26). -/
theorem portMoments_glsWeight (hK : K.PosDef) (hKjj : K j j = τ2 + v j) :
    portMoments K τ2 (glsWeight K) j = moments K τ2 v j := by
  have : Nonempty J := ⟨j⟩
  have hs : glsWeight K ⬝ᵥ (K *ᵥ glsWeight K) = (invTotal K)⁻¹ := by
    rw [mulVec_glsWeight hK]
    simp [dotProduct, ← sum_mul, sum_glsWeight hK]
  simp only [portMoments, moments, hs, hKjj]

/-- With the GLS weights, `cⱼ = bⱼ + zⱼ(1 - bⱼ)` with the thesis's `zⱼ`, eq. (26). -/
theorem ownWeight_glsWeight (hK : K.PosDef) (hKjj : K j j = τ2 + v j) :
    ownWeight K τ2 (glsWeight K) j
      = glsWeight K j + (moments K τ2 v j).bestZ * (1 - glsWeight K j) := by
  rw [ownWeight, portMoments_glsWeight hK hKjj]

end Core
end Credibility
