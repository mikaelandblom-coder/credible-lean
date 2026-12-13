import Mathlib
import Credibility.Core.Core
import Credibility.Moments.CoreMoments
/-!
# The common balance shift costs at most the blend's price (external review, lead 2)

Balance a blend `μ̂ⱼᵇ` by a multiple of its imbalance `D = Σᵢ uᵢ(μ̂ᵢ - μ̂ᵢᵇ)`:
`θ̂ⱼ = μ̂ⱼᵇ + cⱼD`, balanced when `Σⱼ uⱼcⱼ = 1` (`Core.bestCorrection_optimal`, Wang–Fuller–Qu
2008). The common shift `cⱼ = 1/Σᵢuᵢ` is the best such correction for the loss `Σⱼ uⱼ MSEⱼ` only
when `κⱼ = cov(μ̂ⱼᵇ - μⱼ, D)` is the same for every cohort (Finding 16). Here: how much it can
lose otherwise.

* `commonShift_le_add` (numbers): against any balanced `c`, the shift loses at most
  `Σⱼ uⱼ(κⱼ - k)²/V` for every constant `k`, `V = Var D`.
* `imbalanceCov_eq_blendPrice_cov`: since `D`'s weights sum to zero, the BLUP's error is
  uncorrelated with `D`, so `κⱼ = cov((w - d*)ᵀμ̂, D)`, the covariance of the blend's distance
  from the BLUP with the imbalance.
* `commonShift_le_add_blendPrice` (Cauchy–Schwarz in `K`): the shift's excess over every
  balanced correction is at most `Σⱼ uⱼ (wⱼ - d*ⱼ)ᵀK(wⱼ - d*ⱼ)`, the exposure-weighted price of the
  blend form against the BLUP; `Estimates.commonShift_mse_le_add` says it in true MSE.

So whenever the blend is close to the BLUP, the common shift is close to the best balanced
correction; Finding 16's simulated "at most 2.2% worse" becomes a bound for every world.
Distribution-free: only first and second moments.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Matrix J J ℝ}

omit [DecidableEq J] in
/-- **The shift against any balanced correction** (numbers). For exposures `u ≥ 0`, `V > 0` and
balanced `c` (`Σⱼ uⱼcⱼ = 1`), the common shift `cⱼ = 1/Σᵢuᵢ` loses at most
`Σⱼ uⱼ(κⱼ - k)²/V` for any constant `k`: what counts is how far the `κⱼ` are from equal. -/
theorem commonShift_le_add (u mse κ : J → ℝ) (V k : ℝ) (hu : ∀ j, 0 ≤ u j) (hV : 0 < V)
    (c : J → ℝ) (hc : ∑ j, u j * c j = 1) :
    correctionLoss u mse κ V (fun _ => (∑ i, u i)⁻¹)
      ≤ correctionLoss u mse κ V c + (∑ j, u j * (κ j - k) ^ 2) / V := by
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hc.trans_ne one_ne_zero)
  have hU : 0 < ∑ i, u i :=
    sum_pos' (fun i _ => hu i) ⟨j, mem_univ j, lt_of_le_of_ne (hu j) (left_ne_zero_of_mul hj).symm⟩
  set s := (∑ i, u i)⁻¹
  -- `δ = c - s` has `Σ uδ = 0`.
  have hδ : ∑ i, u i * (c i - s) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hc, ← sum_mul, s, mul_inv_cancel₀ hU.ne', sub_self]
  have hdiff : correctionLoss u mse κ V c - correctionLoss u mse κ V (fun _ => s)
      = ∑ i, u i * (2 * (c i - s) * (κ i - k) + (c i - s) ^ 2 * V)
        + 2 * (k + s * V) * ∑ i, u i * (c i - s) := by
    simp only [correctionLoss, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hδ, mul_zero, add_zero] at hdiff
  -- Each term: `V(2δe + δ²V) + e² = (Vδ + e)² ≥ 0`.
  have hterm : ∀ i, -(u i * (κ i - k) ^ 2) / V
      ≤ u i * (2 * (c i - s) * (κ i - k) + (c i - s) ^ 2 * V) := fun i => by
    rw [div_le_iff₀ hV]
    have := mul_nonneg (hu i) (sq_nonneg (V * (c i - s) + (κ i - k)))
    nlinarith
  have hsum := sum_le_sum fun i (_ : i ∈ univ) => hterm i
  rw [← sum_div, sum_neg_distrib] at hsum
  rw [neg_div] at hsum
  linarith

omit [DecidableEq J] in
/-- Cauchy–Schwarz for a positive definite `K`: `(xᵀKy)² ≤ (xᵀKx)(yᵀKy)`. -/
lemma sq_dotProduct_mulVec_le (hK : K.PosDef) (x y : J → ℝ) :
    (x ⬝ᵥ (K *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (K *ᵥ x)) * (y ⬝ᵥ (K *ᵥ y)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hc : 0 < y ⬝ᵥ (K *ᵥ y) := by simpa using hK.dotProduct_mulVec_pos hy
  have hsym := dotProduct_mulVec_comm_of_isHermitian hK.isHermitian x y
  set b := x ⬝ᵥ (K *ᵥ y)
  set t := -b / (y ⬝ᵥ (K *ᵥ y))
  have h0 := hK.posSemidef.dotProduct_mulVec_nonneg (x + t • y)
  simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at h0
  rw [← hsym] at h0
  -- `0 ≤ a + 2tb + t²c` at `t = -b/c` is `0 ≤ a - b²/c`.
  have ht : t * (y ⬝ᵥ (K *ᵥ y)) = -b := by simp only [t]; field_simp
  nlinarith [ht]

/-- **The imbalance sees only the blend's distance from the BLUP.** For any `w` with
`Σᵢ wᵢ = 0` (an imbalance), `κⱼ = zⱼ(Kw)ⱼ - (Lw)ⱼ = (wⱼᵇ - d*ⱼ)ᵀKw`, `wⱼᵇ = zⱼeⱼ + (1 - zⱼ)b`:
both the GLS mean and the BLUP's error are uncorrelated with `D`. -/
theorem imbalanceCov_eq_blendPrice_cov (hK : K.PosDef) (L : Matrix J J ℝ) (z w : J → ℝ)
    (hw : ∑ i, w i = 0) (j : J) :
    imbalanceCov K L z w j = (blendWeight K j (z j) - blupWeight K L j) ⬝ᵥ (K *ᵥ w) := by
  have hsym := dotProduct_mulVec_comm_of_isHermitian hK.isHermitian
  rw [sub_dotProduct, hsym (blendWeight K j (z j)), hsym (blupWeight K L j)]
  have h1 : w ⬝ᵥ (K *ᵥ blendWeight K j (z j)) = z j * (K *ᵥ w) j := by
    have : ∀ i, (K *ᵥ blendWeight K j (z j)) i = z j * K i j + (1 - z j) * (invTotal K)⁻¹ :=
      mulVec_blendWeight hK j (z j)
    simp only [dotProduct, this, mul_add, sum_add_distrib, ← sum_mul, hw, zero_mul, add_zero]
    simp only [mulVec, dotProduct, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := hK.isHermitian.apply i j
    simp only [star_trivial] at h
    rw [h]; ring
  have h2 : w ⬝ᵥ (K *ᵥ blupWeight K L j) = (L *ᵥ w) j := by
    have : ∀ i, (K *ᵥ blupWeight K L j) i
        = L j i + (1 - 1 ⬝ᵥ (K⁻¹ *ᵥ L j)) * (invTotal K)⁻¹ := fun i => by
      linarith [mulVec_blupWeight hK L j i]
    rw [dotProduct]
    simp only [this, mul_add, sum_add_distrib, ← sum_mul, hw, zero_mul, add_zero]
    simp only [mulVec, dotProduct]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2, imbalanceCov]

/-- **The common shift costs at most the blend's price.** For exposures `u ≥ 0`, any factors `z`,
the imbalance `D = wᵀμ̂` of the blends (`w = imbalanceWeight`, `V = wᵀKw > 0`) and any balanced
correction `c` (`Σⱼ uⱼcⱼ = 1`), shifting every blend by `D/Σᵢuᵢ` loses at most
`Σⱼ uⱼ (wⱼᵇ - d*ⱼ)ᵀK(wⱼᵇ - d*ⱼ)` against `μ̂ⱼᵇ + cⱼD`: the exposure-weighted price of the blend form
against the best linear unbiased predictor. -/
theorem commonShift_le_add_blendPrice (hK : K.PosDef) (L : Matrix J J ℝ) (u z mse : J → ℝ)
    (hu : ∀ j, 0 ≤ u j)
    (hV : 0 < imbalanceWeight u z (glsWeight K) ⬝ᵥ (K *ᵥ imbalanceWeight u z (glsWeight K)))
    (c : J → ℝ) (hc : ∑ j, u j * c j = 1) :
    correctionLoss u mse (imbalanceCov K L z (imbalanceWeight u z (glsWeight K)))
        (imbalanceWeight u z (glsWeight K) ⬝ᵥ (K *ᵥ imbalanceWeight u z (glsWeight K)))
        (fun _ => (∑ i, u i)⁻¹)
      ≤ correctionLoss u mse (imbalanceCov K L z (imbalanceWeight u z (glsWeight K)))
          (imbalanceWeight u z (glsWeight K) ⬝ᵥ (K *ᵥ imbalanceWeight u z (glsWeight K))) c
        + ∑ j, u j * ((blendWeight K j (z j) - blupWeight K L j) ⬝ᵥ
            (K *ᵥ (blendWeight K j (z j) - blupWeight K L j))) := by
  obtain ⟨j₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hc.trans_ne one_ne_zero)
  have : Nonempty J := ⟨j₀⟩
  set w := imbalanceWeight u z (glsWeight K)
  set V := w ⬝ᵥ (K *ᵥ w)
  have hw : ∑ i, w i = 0 := sum_imbalanceWeight u z _ (sum_glsWeight hK)
  have h := commonShift_le_add u mse (imbalanceCov K L z w) V 0 hu hV c hc
  refine h.trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ hV, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [sub_zero, imbalanceCov_eq_blendPrice_cov hK L z w hw j, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sq_dotProduct_mulVec_le hK _ _) (hu j)

namespace Estimates

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : Matrix J J ℝ} {μ : ℝ} (E : Estimates K L μ P)

/-- **The common shift costs at most the blend's price, in true MSE.** For every distribution
with these moments: shifting every blend by `D/Σᵢuᵢ` has exposure-weighted mean squared error at
most that of any balanced correction `μ̂ⱼᵇ + cⱼD`, plus `Σⱼ uⱼ(MSE(μ̂ⱼᵇ) - MSE(d*ⱼᵀμ̂))`, what the
blends lose against the best linear unbiased predictors. -/
theorem commonShift_mse_le_add (hK : K.PosDef) (u z : J → ℝ) (hu : ∀ j, 0 ≤ u j)
    (hV : 0 < imbalanceWeight u z (glsWeight K) ⬝ᵥ (K *ᵥ imbalanceWeight u z (glsWeight K)))
    (c : J → ℝ) (hc : ∑ j, u j * c j = 1) :
    ∑ j, u j * P[fun ω => (E.correct u z j (∑ i, u i)⁻¹ ω - E.level j ω) ^ 2]
      ≤ ∑ j, u j * P[fun ω => (E.correct u z j (c j) ω - E.level j ω) ^ 2]
        + ∑ j, u j * (P[fun ω => (E.blend j (z j) ω - E.level j ω) ^ 2]
            - P[fun ω => (E.portLin (blupWeight K L j) ω - E.level j ω) ^ 2]) := by
  simp only [E.mse_correct hK, E.mse_blend_eq_blup_add hK, add_sub_cancel_left]
  exact commonShift_le_add_blendPrice hK L u z _ hu hV c hc

end Estimates

end Core
end Credibility
