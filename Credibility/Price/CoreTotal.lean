import Credibility.Price.BlupPrice
/-!
# The plug-in BLUP of a total `Σⱼ vⱼμⱼ` under a working `K̂` (extension, distribution-free)

A pricing target is often not one cohort's level but a share-weighted total `t = Σⱼ vⱼμⱼ`
with `Σⱼ vⱼ = 1` (a portfolio premium, a segment, a region). Row `j` of the level
covariance `L` is `cov(μⱼ, μ̂ᵢ)`, so `cov(μ̂ᵢ, t) = Σⱼ vⱼ Lⱼᵢ` (`totalCov`). The working
model `(K̂, L̂)` (e.g. a fitted structured `K̂ = L + C + S` and `τ̂²`, study S158) gives the
plug-in weights `ℓ̂_v`; the true model `(K, L)` the best ones `ℓ*_v`.

* **Linearity in `v`.** The best weights for the total are the share-weighted sum of the
  cohort BLUPs, `ℓ*_v = Σⱼ vⱼ ℓ*ⱼ` (`totalWeight_eq_blup`): the general `Core.blup` with
  `X = 1` and target covariances `totalCov L v`. The cohort is the case `v = eⱼ`
  (`totalWeight_single`).
* **Exact excess.** Any unbiased weights, the plug-in ones included, lose exactly
  `(ℓ̂_v - ℓ*_v)ᵀK(ℓ̂_v - ℓ*_v)` (`predMse_eq_totalWeight_add`).
* **Exact weight error, in two geometries.** With `ΔK = K̂ - K` and `Δℓ_v = Σⱼ vⱼ(L̂ⱼ - Lⱼ)`:
  `ℓ̂_v - ℓ*_v = Q̂(Δℓ_v - ΔK ℓ*_v)` (`totalWeight_sub_eq`, working geometry) and
  `ℓ̂_v - ℓ*_v = -Q(ΔK ℓ̂_v - Δℓ_v)` (`totalWeight_sub_eq'`, true geometry), with
  `Qr = K⁻¹r - (1ᵀK⁻¹r) b` the projection off the unbiasedness constraint
  (`zeroSumSolve`). So `K̂` enters only through its action on the target's own weight vector.
* **The gate.** The excess is `ĝᵀQĝ = ĝᵀK⁻¹ĝ - (1ᵀK⁻¹ĝ)²/1ᵀK⁻¹1 ≤ ĝᵀK⁻¹ĝ` with
  `ĝ = ΔK ℓ̂_v - Δℓ_v`, the error in the moments applied to the weights used
  (`predMse_totalWeight_sub_eq`, `predMse_totalWeight_sub_le`); for `L = τ²I`, `L̂ = τ̂²I`,
  `Δℓ_v = (τ̂² - τ²)v` (`predMse_totalWeight_sub_le_smul_one`).
* **First order.** Along `K + tΔK`, `L + tΔL`: `(ℓ̂_v(t) - ℓ*_v)/t → Q(ΔL_v - ΔK ℓ*_v)`
  (`tendsto_totalWeight_sub_div`), and the excess over `t²` tends to `totalPrice = rᵀQr ≤ rᵀK⁻¹r`
  with `r = ΔL_v - ΔK ℓ*_v` (`tendsto_totalPrice`, `totalPrice_le`).

The bound with the *true* weights in place of the plug-in ones, `excess ≤ ‖ΔK ℓ*_v‖²` in the
`K⁻¹`-norm, holds only at first order: it fails for a working `K̂` far from `K` (Finding 102).
* **Exact gate from the true weights.** If `K̂ ⪰ (1 - ε)K` (`ε < 1`, no upper bound on `K̂`),
  the excess is at most `rᵀK⁻¹r/(1 - ε)²` with `r = Δℓ_v - ΔK ℓ*_v`, for any size of error
  (`predMse_totalWeight_sub_le_of_ge`, known `τ²`: `predMse_totalWeight_sub_le_of_ge_same_L`).
  The factor is sharp; the step `K̂⁻¹ ⪯ K⁻¹/(1 - ε)` is `mul_dotProduct_inv_mulVec_le`.
* **Norm form.** If also `K̂ ⪯ (1 + ε)K` (`|xᵀΔKx| ≤ ε·xᵀKx`), known `τ²`: excess
  `≤ ε²/(1 - ε)²·ℓ*_vᵀKℓ*_v` (`predMse_totalWeight_sub_le_of_abs_same_L`; the step
  `(ΔKx)ᵀK⁻¹(ΔKx) ≤ ε²xᵀKx` is `dotProduct_inv_mulVec_le_sq`).
* **Norm form with `ΔL`.** Same hypothesis, `τ²` estimated: excess
  `≤ (‖Δℓ_v‖_{K⁻¹} + ε‖ℓ*_v‖_K)²/(1 - ε)²` (`predMse_totalWeight_sub_le_of_abs`; the triangle
  inequality in the `K⁻¹`-norm is `dotProduct_inv_mulVec_sub_le`; `L = τ²I`:
  `…_of_abs_smul_one`).
-/

open Finset Matrix Filter Topology

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {K K' : Matrix J J ℝ}

/-- `cov(μ̂ᵢ, Σⱼ vⱼμⱼ) = Σⱼ vⱼ Lⱼᵢ`: the covariances of the cohort estimates with the total
`Σⱼ vⱼμⱼ`, when row `j` of `L` is `cov(μⱼ, μ̂·)`. -/
def totalCov (L : Matrix J J ℝ) (v : J → ℝ) : J → ℝ := ∑ j, v j • L j

/-- The weights `ℓ*_v = Σⱼ vⱼ ℓ*ⱼ` of the share-weighted sum of the cohort BLUPs. -/
noncomputable def totalWeight (K L : Matrix J J ℝ) (v : J → ℝ) : J → ℝ :=
  ∑ j, v j • blupWeight K L j

omit [DecidableEq J] in
/-- One cohort is the total with `v = eⱼ`. -/
theorem totalCov_single (L : Matrix J J ℝ) (j : J) [DecidableEq J] :
    totalCov L (Pi.single j 1) = L j := by
  rw [totalCov, Finset.sum_eq_single j (fun i _ hi => by simp [hi])
    (by simp)]
  simp

/-- One cohort is the total with `v = eⱼ`. -/
theorem totalWeight_single (K L : Matrix J J ℝ) (j : J) :
    totalWeight K L (Pi.single j 1) = blupWeight K L j := by
  rw [totalWeight, Finset.sum_eq_single j (fun i _ hi => by simp [hi])
    (by simp)]
  simp

omit [DecidableEq J] in
/-- With level covariance `τ²I`, the total's covariances are `τ²v`. -/
theorem totalCov_smul_one [DecidableEq J] (τ2 : ℝ) (v : J → ℝ) :
    totalCov (τ2 • (1 : Matrix J J ℝ)) v = τ2 • v := by
  funext i
  simp only [totalCov, Finset.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne hj]) (by simp)]
  simp [mul_comm]

omit [DecidableEq J] in
/-- `totalCov` is linear in `L`. -/
theorem totalCov_add_smul (L ΔL : Matrix J J ℝ) (t : ℝ) (v : J → ℝ) :
    totalCov (L + t • ΔL) v = totalCov L v + t • totalCov ΔL v := by
  funext i
  simp only [totalCov, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The weights of the total are unbiased: `Σᵢ (ℓ*_v)ᵢ = 1`. -/
theorem sum_totalWeight [Nonempty J] (hK : K.PosDef) (L : Matrix J J ℝ) {v : J → ℝ}
    (hv : ∑ j, v j = 1) : ∑ i, totalWeight K L v i = 1 := by
  simp only [totalWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_blupWeight hK, mul_one, hv]

/-- The first-order condition for the total: `K ℓ*_v - Σⱼ vⱼLⱼ` is a constant vector. -/
theorem mulVec_totalWeight (hK : K.PosDef) (L : Matrix J J ℝ) (v : J → ℝ) (i : J) :
    (K *ᵥ totalWeight K L v) i - totalCov L v i
      = ∑ j, v j * ((1 - 1 ⬝ᵥ (K⁻¹ *ᵥ L j)) * (invTotal K)⁻¹) := by
  simp only [totalWeight, totalCov, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub, mulVec_blupWeight hK]

/-- **Linearity in `v`**: the share-weighted sum of the cohort BLUPs is the BLUP of the total,
the general `Core.blup` with `X = 1`, `x₀ = 1` and target covariances `Σⱼ vⱼLⱼ`. -/
theorem totalWeight_eq_blup [Nonempty J] (hK : K.PosDef) (L : Matrix J J ℝ) {v : J → ℝ}
    (hv : ∑ j, v j = 1) :
    totalWeight K L v = blup K (replicateCol Unit (1 : J → ℝ)) (totalCov L v) 1 := by
  refine eq_blup_of_normal hK replicateCol_one_mulVec_injective (totalCov L v) 1
    (c := fun _ => ∑ j, v j * ((1 - 1 ⬝ᵥ (K⁻¹ *ᵥ L j)) * (invTotal K)⁻¹)) ?_ ?_
  · funext i
    simpa [mulVec, dotProduct, replicateCol] using mulVec_totalWeight hK L v i
  · rw [replicateCol_one_transpose_mulVec, sum_totalWeight hK L hv]
    rfl

/-- **The exact excess for a total**: any unbiased weights `d` (`Σᵢ dᵢ = 1`) predict
`Σⱼ vⱼμⱼ` (variance `c`) with mean squared error `MSE(ℓ*_v) + (d - ℓ*_v)ᵀK(d - ℓ*_v)`.
The cohort case `v = eⱼ` is `predMse_eq_blupWeight_add`. -/
theorem predMse_eq_totalWeight_add [Nonempty J] (hK : K.PosDef) (L : Matrix J J ℝ)
    {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) {d : J → ℝ} (hd : ∑ i, d i = 1) :
    predMse K (totalCov L v) c d = predMse K (totalCov L v) c (totalWeight K L v)
      + (d - totalWeight K L v) ⬝ᵥ (K *ᵥ (d - totalWeight K L v)) := by
  rw [totalWeight_eq_blup hK L hv]
  exact predMse_eq_blup_add hK replicateCol_one_mulVec_injective _ c 1
    (by rw [replicateCol_one_transpose_mulVec, hd]; rfl)

/-- **The plug-in BLUP of a total**: the weights `ℓ̂_v` of a working `(K̂, L̂)` lose exactly
`(ℓ̂_v - ℓ*_v)ᵀK(ℓ̂_v - ℓ*_v)` against the best ones. -/
theorem predMse_totalWeight_working [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef)
    (L L' : Matrix J J ℝ) {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) :
    predMse K (totalCov L v) c (totalWeight K' L' v)
      = predMse K (totalCov L v) c (totalWeight K L v)
        + (totalWeight K' L' v - totalWeight K L v)
          ⬝ᵥ (K *ᵥ (totalWeight K' L' v - totalWeight K L v)) :=
  predMse_eq_totalWeight_add hK L hv c (sum_totalWeight hK' L' hv)

/-- **The weight error of a total, working geometry**: with `K'`, `L'` in place of `K`, `L`,
`ℓ̂_v - ℓ*_v = Q'(Δℓ_v - (K' - K)ℓ*_v)`, `Δℓ_v = Σⱼ vⱼ(L'ⱼ - Lⱼ)`, `Q' = zeroSumSolve K'`.
Exact; the cohort case is `blupWeight_sub_eq`. -/
theorem totalWeight_sub_eq [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef) (L L' : Matrix J J ℝ)
    {v : J → ℝ} (hv : ∑ j, v j = 1) :
    totalWeight K' L' v - totalWeight K L v
      = zeroSumSolve K' (totalCov L' v - totalCov L v - (K' - K) *ᵥ totalWeight K L v) := by
  refine eq_zeroSumSolve hK'
    (c := ∑ j, v j * ((1 - 1 ⬝ᵥ (K'⁻¹ *ᵥ L' j)) * (invTotal K')⁻¹)
      - ∑ j, v j * ((1 - 1 ⬝ᵥ (K⁻¹ *ᵥ L j)) * (invTotal K)⁻¹)) ?_ fun i => ?_
  · simp only [Pi.sub_apply, sum_sub_distrib, sum_totalWeight hK L hv,
      sum_totalWeight hK' L' hv, sub_self]
  · have h' := mulVec_totalWeight hK' L' v i
    have h := mulVec_totalWeight hK L v i
    simp only [mulVec_sub, sub_mulVec, Pi.sub_apply] at h h' ⊢
    linarith

/-- **The weight error of a total, true geometry**: `ℓ̂_v - ℓ*_v = -Q(ĝ)` with
`ĝ = (K' - K)ℓ̂_v - Δℓ_v`, the error in the moments applied to the weights used. Exact. -/
theorem totalWeight_sub_eq' [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef) (L L' : Matrix J J ℝ)
    {v : J → ℝ} (hv : ∑ j, v j = 1) :
    totalWeight K' L' v - totalWeight K L v
      = -zeroSumSolve K ((K' - K) *ᵥ totalWeight K' L' v - (totalCov L' v - totalCov L v)) := by
  have h := totalWeight_sub_eq hK' hK L' L hv
  have harg : totalCov L v - totalCov L' v - (K - K') *ᵥ totalWeight K' L' v
      = (K' - K) *ᵥ totalWeight K' L' v - (totalCov L' v - totalCov L v) := by
    rw [← neg_sub K' K, neg_mulVec]; abel
  rw [harg] at h
  rw [← h, neg_sub]

/-- `rᵀQr = rᵀK⁻¹r - (1ᵀK⁻¹r)²/1ᵀK⁻¹1`: the `K⁻¹`-norm of `r` less its part along the
unbiasedness constraint. -/
theorem dotProduct_zeroSumSolve (hK : K.PosDef) (r : J → ℝ) :
    r ⬝ᵥ zeroSumSolve K r = r ⬝ᵥ (K⁻¹ *ᵥ r) - (1 ⬝ᵥ (K⁻¹ *ᵥ r)) ^ 2 / invTotal K := by
  have hs : r ⬝ᵥ (K⁻¹ *ᵥ 1) = 1 ⬝ᵥ (K⁻¹ *ᵥ r) :=
    dotProduct_mulVec_comm_of_isHermitian hK.inv.isHermitian r 1
  rw [zeroSumSolve, glsWeight_eq_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, hs,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `rᵀQr ≤ rᵀK⁻¹r`. -/
theorem dotProduct_zeroSumSolve_le [Nonempty J] (hK : K.PosDef) (r : J → ℝ) :
    r ⬝ᵥ zeroSumSolve K r ≤ r ⬝ᵥ (K⁻¹ *ᵥ r) := by
  rw [dotProduct_zeroSumSolve hK]
  have := div_nonneg (sq_nonneg (1 ⬝ᵥ (K⁻¹ *ᵥ r))) (invTotal_pos hK).le
  linarith

/-- **The excess of the plug-in total, exactly**: `ĝᵀQĝ` with `ĝ = (K' - K)ℓ̂_v - Δℓ_v`. -/
theorem predMse_totalWeight_sub_eq [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef)
    (L L' : Matrix J J ℝ) {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) :
    predMse K (totalCov L v) c (totalWeight K' L' v)
        - predMse K (totalCov L v) c (totalWeight K L v)
      = ((K' - K) *ᵥ totalWeight K' L' v - (totalCov L' v - totalCov L v))
          ⬝ᵥ zeroSumSolve K ((K' - K) *ᵥ totalWeight K' L' v - (totalCov L' v - totalCov L v)) := by
  rw [predMse_totalWeight_working hK hK' L L' hv c, add_sub_cancel_left,
    totalWeight_sub_eq' hK hK' L L' hv, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    zeroSumSolve_quad hK]

/-- **The gate for a total**: the plug-in total loses at most `ĝᵀK⁻¹ĝ`, the `K⁻¹`-norm of
`ĝ = (K' - K)ℓ̂_v - Δℓ_v`: the error in the moments, applied to the weights used. -/
theorem predMse_totalWeight_sub_le [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef)
    (L L' : Matrix J J ℝ) {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) :
    predMse K (totalCov L v) c (totalWeight K' L' v)
        - predMse K (totalCov L v) c (totalWeight K L v)
      ≤ ((K' - K) *ᵥ totalWeight K' L' v - (totalCov L' v - totalCov L v))
          ⬝ᵥ (K⁻¹ *ᵥ ((K' - K) *ᵥ totalWeight K' L' v - (totalCov L' v - totalCov L v))) := by
  rw [predMse_totalWeight_sub_eq hK hK' L L' hv c]
  exact dotProduct_zeroSumSolve_le hK _

/-- **The gate with level covariance `τ²I`** (study S158): with `L = τ²I`, `L' = τ̂²I`, the
plug-in total loses at most `ĝᵀK⁻¹ĝ`, `ĝ = (K' - K)ℓ̂_v - (τ̂² - τ²)v`. -/
theorem predMse_totalWeight_sub_le_smul_one [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef)
    (τ2 τ2' : ℝ) {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) :
    predMse K (τ2 • v) c (totalWeight K' (τ2' • (1 : Matrix J J ℝ)) v)
        - predMse K (τ2 • v) c (totalWeight K (τ2 • (1 : Matrix J J ℝ)) v)
      ≤ ((K' - K) *ᵥ totalWeight K' (τ2' • (1 : Matrix J J ℝ)) v - (τ2' - τ2) • v)
          ⬝ᵥ (K⁻¹ *ᵥ ((K' - K) *ᵥ totalWeight K' (τ2' • (1 : Matrix J J ℝ)) v
            - (τ2' - τ2) • v)) := by
  have h := predMse_totalWeight_sub_le hK hK' (τ2 • (1 : Matrix J J ℝ))
    (τ2' • (1 : Matrix J J ℝ)) hv c
  rwa [totalCov_smul_one, totalCov_smul_one, ← sub_smul] at h

/-! ### The gate from the true weights, exact under a relative error bound -/

/-- **The inverse reverses the Loewner order**, as quadratic forms: if `c·K ⪯ K'` (`c > 0`), then
`c·rᵀK'⁻¹r ≤ rᵀK⁻¹r`. (With `y = K'⁻¹r`, `x = K⁻¹r`: `0 ≤ (cy - x)ᵀK(cy - x)` and
`c·yᵀKy ≤ yᵀK'y = rᵀy`.) -/
lemma mul_dotProduct_inv_mulVec_le (hK : K.PosDef) (hK' : K'.PosDef) {c : ℝ} (hc : 0 < c)
    (hle : ∀ x, c * (x ⬝ᵥ (K *ᵥ x)) ≤ x ⬝ᵥ (K' *ᵥ x)) (r : J → ℝ) :
    c * (r ⬝ᵥ (K'⁻¹ *ᵥ r)) ≤ r ⬝ᵥ (K⁻¹ *ᵥ r) := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hdet' : IsUnit K'.det := (Matrix.isUnit_iff_isUnit_det K').mp hK'.isUnit
  set y := K'⁻¹ *ᵥ r
  set x := K⁻¹ *ᵥ r
  have hy : K' *ᵥ y = r := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet', one_mulVec]
  have hx : K *ᵥ x = r := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hpsd : 0 ≤ (c • y - x) ⬝ᵥ (K *ᵥ (c • y - x)) := by
    simpa using hK.posSemidef.dotProduct_mulVec_nonneg (c • y - x)
  have hsym := dotProduct_mulVec_comm_of_isHermitian hK.isHermitian x y
  have hexp : (c • y - x) ⬝ᵥ (K *ᵥ (c • y - x))
      = c ^ 2 * (y ⬝ᵥ (K *ᵥ y)) - 2 * c * (y ⬝ᵥ r) + x ⬝ᵥ r := by
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym, hx]
    ring
  have h1 := hle y
  rw [hy] at h1
  have hry : r ⬝ᵥ y = y ⬝ᵥ r := dotProduct_comm _ _
  have hrx : r ⬝ᵥ x = x ⬝ᵥ r := dotProduct_comm _ _
  rw [hry, hrx]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]

/-- **The exact gate from the true weights** (Finding 102): if the working `K'` understates `K`
by at most the fraction `ε < 1` (`K' ⪰ (1 - ε)K`), the plug-in total loses at most
`rᵀK⁻¹r/(1 - ε)²` with `r = Δℓ_v - (K' - K)ℓ*_v`: the first-order gate (`totalPrice_le`) times
`(1 - ε)⁻²`, for any size of error, `ΔL` included. No upper bound on `K'` is needed. Sharp: the
supremum of the ratio over `K' = (1 - ε)K` is `1`. -/
theorem predMse_totalWeight_sub_le_of_ge [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef)
    (L L' : Matrix J J ℝ) {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) {ε : ℝ} (hε : ε < 1)
    (hle : ∀ x, (1 - ε) * (x ⬝ᵥ (K *ᵥ x)) ≤ x ⬝ᵥ (K' *ᵥ x)) :
    predMse K (totalCov L v) c (totalWeight K' L' v)
        - predMse K (totalCov L v) c (totalWeight K L v)
      ≤ (totalCov L' v - totalCov L v - (K' - K) *ᵥ totalWeight K L v)
          ⬝ᵥ (K⁻¹ *ᵥ (totalCov L' v - totalCov L v - (K' - K) *ᵥ totalWeight K L v))
          / (1 - ε) ^ 2 := by
  have hc : 0 < 1 - ε := by linarith
  set r := totalCov L' v - totalCov L v - (K' - K) *ᵥ totalWeight K L v
  set h := totalWeight K' L' v - totalWeight K L v
  rw [predMse_totalWeight_working hK hK' L L' hv c, add_sub_cancel_left, le_div_iff₀ (by positivity)]
  have hh : h = zeroSumSolve K' r := totalWeight_sub_eq hK hK' L L' hv
  have h1 : (1 - ε) * (h ⬝ᵥ (K *ᵥ h)) ≤ r ⬝ᵥ zeroSumSolve K' r := by
    have := hle h
    rw [hh, zeroSumSolve_quad hK'] at this
    rwa [hh]
  have h2 := dotProduct_zeroSumSolve_le hK' r
  have h3 := mul_dotProduct_inv_mulVec_le hK hK' hc hle r
  have hE : 0 ≤ h ⬝ᵥ (K *ᵥ h) := by simpa using hK.posSemidef.dotProduct_mulVec_nonneg h
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_le_mul_of_nonneg_left h2 hc.le]

/-- **The exact gate from the true weights, known `τ²`**: with `L' = L`, `K' ⪰ (1 - ε)K`, the
plug-in total loses at most `(ΔK ℓ*_v)ᵀK⁻¹(ΔK ℓ*_v)/(1 - ε)²`. -/
theorem predMse_totalWeight_sub_le_of_ge_same_L [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef)
    (L : Matrix J J ℝ) {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) {ε : ℝ} (hε : ε < 1)
    (hle : ∀ x, (1 - ε) * (x ⬝ᵥ (K *ᵥ x)) ≤ x ⬝ᵥ (K' *ᵥ x)) :
    predMse K (totalCov L v) c (totalWeight K' L v)
        - predMse K (totalCov L v) c (totalWeight K L v)
      ≤ ((K' - K) *ᵥ totalWeight K L v) ⬝ᵥ (K⁻¹ *ᵥ ((K' - K) *ᵥ totalWeight K L v))
          / (1 - ε) ^ 2 := by
  have h := predMse_totalWeight_sub_le_of_ge hK hK' L L hv c hε hle
  rw [sub_self, zero_sub, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg] at h
  exact h

/-- **A two-sided relative bound squares on `K⁻¹`**: if `|xᵀDx| ≤ ε·xᵀKx` for all `x`
(`-εK ⪯ D ⪯ εK`, `D` symmetric, `ε ≥ 0`), then `(Dx)ᵀK⁻¹(Dx) ≤ ε²·xᵀKx`, i.e. `M² ⪯ ε²I` for
`M = K^{-1/2}DK^{-1/2}`. (Elementary: with `y = K⁻¹Dx`, polarization on `εx ± y` gives
`4ε·yᵀKy ≤ ε(2ε²·xᵀKx + 2·yᵀKy)`.) -/
lemma dotProduct_inv_mulVec_le_sq (hK : K.PosDef) {D : Matrix J J ℝ} (hD : D.IsHermitian)
    {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ x, |x ⬝ᵥ (D *ᵥ x)| ≤ ε * (x ⬝ᵥ (K *ᵥ x))) (x : J → ℝ) :
    (D *ᵥ x) ⬝ᵥ (K⁻¹ *ᵥ (D *ᵥ x)) ≤ ε ^ 2 * (x ⬝ᵥ (K *ᵥ x)) := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  set y := K⁻¹ *ᵥ (D *ᵥ x)
  have hy : K *ᵥ y = D *ᵥ x := by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hB : (D *ᵥ x) ⬝ᵥ y = y ⬝ᵥ (K *ᵥ y) := by rw [hy, dotProduct_comm]
  have hDs := dotProduct_mulVec_comm_of_isHermitian hD x y
  have hKs := dotProduct_mulVec_comm_of_isHermitian hK.isHermitian x y
  have hyD : y ⬝ᵥ (D *ᵥ x) = y ⬝ᵥ (K *ᵥ y) := by rw [← hy]
  have hB0 : 0 ≤ y ⬝ᵥ (K *ᵥ y) := by simpa using hK.posSemidef.dotProduct_mulVec_nonneg y
  have key : ∀ s : ℝ, 4 * s * (y ⬝ᵥ (K *ᵥ y))
      ≤ ε * (2 * s ^ 2 * (x ⬝ᵥ (K *ᵥ x)) + 2 * (y ⬝ᵥ (K *ᵥ y))) := by
    intro s
    have h1 := (abs_le.mp (hb (s • x + y))).2
    have h2 := (abs_le.mp (hb (s • x - y))).1
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub, add_dotProduct,
      sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hDs, hKs, hyD] at h1 h2
    nlinarith
  rw [hB]
  rcases hε.eq_or_lt with h0 | hpos
  · subst h0
    have := key 1
    nlinarith
  · have := key ε
    have hA0 : 0 ≤ x ⬝ᵥ (K *ᵥ x) := by simpa using hK.posSemidef.dotProduct_mulVec_nonneg x
    nlinarith

/-- **The exact gate in norm form, known `τ²`** (Finding 102): if the working `K'` is within the
fraction `ε < 1` of `K` on both sides (`-εK ⪯ K' - K ⪯ εK`), the plug-in total loses at most
`ε²/(1 - ε)²·ℓ*_vᵀKℓ*_v`, a fraction of the true weights' own noise variance. -/
theorem predMse_totalWeight_sub_le_of_abs_same_L [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef)
    (L : Matrix J J ℝ) {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1) (hb : ∀ x, |x ⬝ᵥ ((K' - K) *ᵥ x)| ≤ ε * (x ⬝ᵥ (K *ᵥ x))) :
    predMse K (totalCov L v) c (totalWeight K' L v)
        - predMse K (totalCov L v) c (totalWeight K L v)
      ≤ ε ^ 2 / (1 - ε) ^ 2 * (totalWeight K L v ⬝ᵥ (K *ᵥ totalWeight K L v)) := by
  have hle : ∀ x, (1 - ε) * (x ⬝ᵥ (K *ᵥ x)) ≤ x ⬝ᵥ (K' *ᵥ x) := by
    intro x
    have := (abs_le.mp (hb x)).1
    simp only [sub_mulVec, dotProduct_sub] at this
    linarith
  have h := predMse_totalWeight_sub_le_of_ge_same_L hK hK' L hv c hε hle
  have hD : (K' - K).IsHermitian := hK'.isHermitian.sub hK.isHermitian
  have h2 := dotProduct_inv_mulVec_le_sq hK hD hε0 hb (totalWeight K L v)
  have hc : 0 < (1 - ε) ^ 2 := by have : 0 < 1 - ε := by linarith
                                  positivity
  calc _ ≤ _ := h
    _ ≤ ε ^ 2 * (totalWeight K L v ⬝ᵥ (K *ᵥ totalWeight K L v)) / (1 - ε) ^ 2 :=
        div_le_div_of_nonneg_right h2 hc.le
    _ = _ := by ring

/-- **Triangle inequality in the `K⁻¹`-norm**: with `‖r‖² = rᵀK⁻¹r`, `‖u - w‖ ≤ ‖u‖ + ‖w‖`
(Cauchy–Schwarz for the positive definite form `K⁻¹`, from the discriminant of
`0 ≤ (u - tw)ᵀK⁻¹(u - tw)`). -/
lemma dotProduct_inv_mulVec_sub_le (hK : K.PosDef) (u w : J → ℝ) :
    (u - w) ⬝ᵥ (K⁻¹ *ᵥ (u - w))
      ≤ (Real.sqrt (u ⬝ᵥ (K⁻¹ *ᵥ u)) + Real.sqrt (w ⬝ᵥ (K⁻¹ *ᵥ w))) ^ 2 := by
  have hM : (K⁻¹).PosDef := hK.inv
  have hA : 0 ≤ u ⬝ᵥ (K⁻¹ *ᵥ u) := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg u
  have hB : 0 ≤ w ⬝ᵥ (K⁻¹ *ᵥ w) := by simpa using hM.posSemidef.dotProduct_mulVec_nonneg w
  have hsym := dotProduct_mulVec_comm_of_isHermitian hM.isHermitian w u
  set A := u ⬝ᵥ (K⁻¹ *ᵥ u)
  set B := w ⬝ᵥ (K⁻¹ *ᵥ w)
  set C := u ⬝ᵥ (K⁻¹ *ᵥ w)
  have hexp : ∀ t : ℝ, (u - t • w) ⬝ᵥ (K⁻¹ *ᵥ (u - t • w)) = B * t * t + (-2 * C) * t + A := by
    intro t
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym]
    ring
  have hdisc : discrim B (-2 * C) A ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    have h0 : 0 ≤ (u - t • w) ⬝ᵥ (K⁻¹ *ᵥ (u - t • w)) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg (u - t • w)
    linarith [hexp t]
  have hC2 : C ^ 2 ≤ A * B := by
    unfold discrim at hdisc; nlinarith
  have hC : -(Real.sqrt A * Real.sqrt B) ≤ C := by
    rw [← Real.sqrt_mul hA]
    exact (neg_abs_le C).trans' (neg_le_neg (Real.abs_le_sqrt hC2)) |>.trans' le_rfl
  have hsA := Real.sq_sqrt hA
  have hsB := Real.sq_sqrt hB
  have hexp1 := hexp 1
  rw [one_smul] at hexp1
  rw [hexp1]
  nlinarith

/-- **The exact gate in norm form, with `ΔL`** (Finding 102): if `|xᵀ(K' - K)x| ≤ ε·xᵀKx`
(`0 ≤ ε < 1`), the plug-in total loses at most `(‖Δℓ_v‖_{K⁻¹} + ε‖ℓ*_v‖_K)²/(1 - ε)²`, with
`Δℓ_v = totalCov L' v - totalCov L v`, `‖r‖²_{K⁻¹} = rᵀK⁻¹r`, `‖x‖²_K = xᵀKx`. Known `τ²`
(`L' = L`) it is `predMse_totalWeight_sub_le_of_abs_same_L`. -/
theorem predMse_totalWeight_sub_le_of_abs [Nonempty J] (hK : K.PosDef) (hK' : K'.PosDef)
    (L L' : Matrix J J ℝ) {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1) (hb : ∀ x, |x ⬝ᵥ ((K' - K) *ᵥ x)| ≤ ε * (x ⬝ᵥ (K *ᵥ x))) :
    predMse K (totalCov L v) c (totalWeight K' L' v)
        - predMse K (totalCov L v) c (totalWeight K L v)
      ≤ (Real.sqrt ((totalCov L' v - totalCov L v)
            ⬝ᵥ (K⁻¹ *ᵥ (totalCov L' v - totalCov L v)))
          + ε * Real.sqrt (totalWeight K L v ⬝ᵥ (K *ᵥ totalWeight K L v))) ^ 2 / (1 - ε) ^ 2 := by
  have hle : ∀ x, (1 - ε) * (x ⬝ᵥ (K *ᵥ x)) ≤ x ⬝ᵥ (K' *ᵥ x) := by
    intro x
    have := (abs_le.mp (hb x)).1
    simp only [sub_mulVec, dotProduct_sub] at this
    linarith
  have h := predMse_totalWeight_sub_le_of_ge hK hK' L L' hv c hε hle
  have hD : (K' - K).IsHermitian := hK'.isHermitian.sub hK.isHermitian
  have h2 := dotProduct_inv_mulVec_le_sq hK hD hε0 hb (totalWeight K L v)
  have hc : 0 < (1 - ε) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  have h3 := dotProduct_inv_mulVec_sub_le hK (totalCov L' v - totalCov L v)
    ((K' - K) *ᵥ totalWeight K L v)
  have hs : Real.sqrt ((K' - K) *ᵥ totalWeight K L v
        ⬝ᵥ (K⁻¹ *ᵥ ((K' - K) *ᵥ totalWeight K L v)))
      ≤ ε * Real.sqrt (totalWeight K L v ⬝ᵥ (K *ᵥ totalWeight K L v)) := by
    calc _ ≤ Real.sqrt (ε ^ 2 * (totalWeight K L v ⬝ᵥ (K *ᵥ totalWeight K L v))) :=
          Real.sqrt_le_sqrt h2
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0]
  have h4 : (Real.sqrt ((totalCov L' v - totalCov L v)
            ⬝ᵥ (K⁻¹ *ᵥ (totalCov L' v - totalCov L v)))
        + Real.sqrt ((K' - K) *ᵥ totalWeight K L v
        ⬝ᵥ (K⁻¹ *ᵥ ((K' - K) *ᵥ totalWeight K L v)))) ^ 2
      ≤ (Real.sqrt ((totalCov L' v - totalCov L v)
            ⬝ᵥ (K⁻¹ *ᵥ (totalCov L' v - totalCov L v)))
          + ε * Real.sqrt (totalWeight K L v ⬝ᵥ (K *ᵥ totalWeight K L v))) ^ 2 := by
    gcongr
  calc _ ≤ _ := h
    _ ≤ _ := div_le_div_of_nonneg_right (h3.trans h4) hc.le

/-- **The norm-form gate with level covariance `τ²I`**: for `L = τ²I`, `L' = τ̂²I`,
`Δℓ_v = (τ̂² - τ²)v`, so the excess is at most
`(‖(τ̂² - τ²)v‖_{K⁻¹} + ε‖ℓ*_v‖_K)²/(1 - ε)²`. -/
theorem predMse_totalWeight_sub_le_of_abs_smul_one [Nonempty J] (hK : K.PosDef)
    (hK' : K'.PosDef) (τ2 τ2' : ℝ) {v : J → ℝ} (hv : ∑ j, v j = 1) (c : ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hb : ∀ x, |x ⬝ᵥ ((K' - K) *ᵥ x)| ≤ ε * (x ⬝ᵥ (K *ᵥ x))) :
    predMse K (τ2 • v) c (totalWeight K' (τ2' • (1 : Matrix J J ℝ)) v)
        - predMse K (τ2 • v) c (totalWeight K (τ2 • (1 : Matrix J J ℝ)) v)
      ≤ (Real.sqrt (((τ2' - τ2) • v) ⬝ᵥ (K⁻¹ *ᵥ ((τ2' - τ2) • v)))
          + ε * Real.sqrt (totalWeight K (τ2 • (1 : Matrix J J ℝ)) v
            ⬝ᵥ (K *ᵥ totalWeight K (τ2 • (1 : Matrix J J ℝ)) v))) ^ 2 / (1 - ε) ^ 2 := by
  have h := predMse_totalWeight_sub_le_of_abs hK hK' (τ2 • (1 : Matrix J J ℝ))
    (τ2' • (1 : Matrix J J ℝ)) hv c hε0 hε hb
  rwa [totalCov_smul_one, totalCov_smul_one, ← sub_smul] at h

/-! ### First order -/

/-- **The first-order price of the plug-in total** in the direction `(ΔK, ΔL)`: `rᵀQr` with
`r = ΔL_v - ΔK ℓ*_v`. The cohort case is `blupPrice`. -/
noncomputable def totalPrice (K L : Matrix J J ℝ) (v : J → ℝ) (ΔK ΔL : Matrix J J ℝ) : ℝ :=
  (totalCov ΔL v - ΔK *ᵥ totalWeight K L v)
    ⬝ᵥ zeroSumSolve K (totalCov ΔL v - ΔK *ᵥ totalWeight K L v)

/-- **The first-order weight error of the plug-in total**: along `K + tΔK`, `L + tΔL`
(eventually positive definite), `(ℓ̂_v(t) - ℓ*_v)/t → Q(ΔL_v - ΔK ℓ*_v)`, i.e.
`-K⁻¹P(ΔK ℓ*_v - ΔL_v)` with `P` the projection off the unbiasedness constraint. -/
theorem tendsto_totalWeight_sub_div [Nonempty J] (hK : K.PosDef) (L ΔK ΔL : Matrix J J ℝ)
    {v : J → ℝ} (hv : ∑ j, v j = 1) (hKt : ∀ᶠ t in 𝓝 (0 : ℝ), (K + t • ΔK).PosDef) :
    Tendsto (fun t : ℝ => t⁻¹ • (totalWeight (K + t • ΔK) (L + t • ΔL) v - totalWeight K L v))
      (𝓝[≠] 0) (𝓝 (zeroSumSolve K (totalCov ΔL v - ΔK *ᵥ totalWeight K L v))) := by
  set r := totalCov ΔL v - ΔK *ᵥ totalWeight K L v
  have hc := (continuousAt_gls_zeroSumSolve_line hK ΔK r).2
  have hlim : Tendsto (fun t : ℝ => zeroSumSolve (K + t • ΔK) r) (𝓝[≠] 0)
      (𝓝 (zeroSumSolve K r)) := by
    have := hc.tendsto; simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hKt, self_mem_nhdsWithin] with t hKt' ht
  have harg : totalCov (L + t • ΔL) v - totalCov L v - (K + t • ΔK - K) *ᵥ totalWeight K L v
      = t • r := by
    rw [totalCov_add_smul, add_sub_cancel_left, add_sub_cancel_left, smul_mulVec, smul_sub]
  rw [totalWeight_sub_eq hK hKt' L _ hv, harg, zeroSumSolve_smul, smul_smul,
    inv_mul_cancel₀ (show t ≠ 0 from ht), one_smul]

/-- **The plug-in total's price at first order**: the excess `(ℓ̂_v(t) - ℓ*_v)ᵀK(ℓ̂_v(t) - ℓ*_v)`
(`predMse_totalWeight_working`) divided by `t²` tends to `totalPrice`. -/
theorem tendsto_totalPrice [Nonempty J] (hK : K.PosDef) (L ΔK ΔL : Matrix J J ℝ)
    {v : J → ℝ} (hv : ∑ j, v j = 1) (hKt : ∀ᶠ t in 𝓝 (0 : ℝ), (K + t • ΔK).PosDef) :
    Tendsto (fun t : ℝ => (totalWeight (K + t • ΔK) (L + t • ΔL) v - totalWeight K L v)
        ⬝ᵥ (K *ᵥ (totalWeight (K + t • ΔK) (L + t • ΔL) v - totalWeight K L v)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (totalPrice K L v ΔK ΔL)) := by
  have hq := tendsto_quad (K := K) (tendsto_totalWeight_sub_div hK L ΔK ΔL hv hKt)
  rw [zeroSumSolve_quad hK] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  set h := totalWeight (K + t • ΔK) (L + t • ΔL) v - totalWeight K L v
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp

/-- **The first-order gate for a total**: `totalPrice ≤ rᵀK⁻¹r` with `r = ΔL_v - ΔK ℓ*_v`; for
known `τ²` (`ΔL = 0`) this is `‖ΔK ℓ*_v‖²` in the `K⁻¹`-norm. -/
theorem totalPrice_le [Nonempty J] (hK : K.PosDef) (L ΔK ΔL : Matrix J J ℝ) (v : J → ℝ) :
    totalPrice K L v ΔK ΔL
      ≤ (totalCov ΔL v - ΔK *ᵥ totalWeight K L v)
          ⬝ᵥ (K⁻¹ *ᵥ (totalCov ΔL v - ΔK *ᵥ totalWeight K L v)) :=
  dotProduct_zeroSumSolve_le hK _

/-! ### The total against its cohorts (Jensen) -/

/-- `Q` is additive. -/
lemma zeroSumSolve_add (K : Matrix J J ℝ) (r s : J → ℝ) :
    zeroSumSolve K (r + s) = zeroSumSolve K r + zeroSumSolve K s := by
  simp only [zeroSumSolve, mulVec_add, dotProduct_add, add_smul]
  abel

/-- `Q` is linear: `Q(Σⱼ vⱼrⱼ) = Σⱼ vⱼ Q rⱼ`. -/
lemma zeroSumSolve_sum_smul (K : Matrix J J ℝ) (v : J → ℝ) (r : J → J → ℝ) :
    zeroSumSolve K (∑ j, v j • r j) = ∑ j, v j • zeroSumSolve K (r j) := by
  classical
  have h0 : zeroSumSolve K (0 : J → ℝ) = 0 := by simp [zeroSumSolve]
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zeroSumSolve_add, ih,
      show zeroSumSolve K (v a • r a) = v a • zeroSumSolve K (r a) from by
        simpa using zeroSumSolve_smul K (v a) (r a)]

/-- Jensen for the `K`-norm with nonnegative weights `w` of any total: `‖Σⱼ wⱼaⱼ‖²_K ≤
(Σⱼ wⱼ)·Σⱼ wⱼ‖aⱼ‖²_K`. (Centre at `c = m/Σw`: `Σⱼ wⱼ‖aⱼ - c‖²_K = Σⱼ wⱼ‖aⱼ‖²_K - ‖m‖²_K/Σw`.) -/
lemma quad_sum_smul_le (hK : K.PosDef) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (a : J → J → ℝ) :
    (∑ j, w j • a j) ⬝ᵥ (K *ᵥ ∑ j, w j • a j)
      ≤ (∑ j, w j) * ∑ j, w j * (a j ⬝ᵥ (K *ᵥ a j)) := by
  have hpsd : ∀ x : J → ℝ, 0 ≤ x ⬝ᵥ (K *ᵥ x) := fun x => by
    have := hK.posSemidef.dotProduct_mulVec_nonneg x
    simpa using this
  have hsym : ∀ x y : J → ℝ, x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := fun x y => by
    rw [dotProduct_mulVec_comm_of_isHermitian hK.isHermitian x y, dotProduct_comm]
  set s := ∑ j, w j with hs
  set m : J → ℝ := ∑ j, w j • a j with hm
  rcases (Finset.sum_nonneg fun j _ => hw j : 0 ≤ s).eq_or_lt with h0 | hpos
  · have hw0 : ∀ j, w j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).1 h0.symm j (Finset.mem_univ j)
    have hm0 : m = 0 := by simp [hm, hw0]
    rw [hm0, show s = 0 from h0.symm]; simp
  · set c : J → ℝ := s⁻¹ • m with hc
    have hKm : K *ᵥ m = ∑ j, w j • (K *ᵥ a j) := by
      rw [hm, mulVec_sum]; simp only [mulVec_smul]
    have e2 : ∑ j, w j * (c ⬝ᵥ (K *ᵥ a j)) = c ⬝ᵥ (K *ᵥ m) := by
      rw [hKm, dotProduct_sum]
      simp only [dotProduct_smul, smul_eq_mul]
    have e1 : ∀ j, (a j - c) ⬝ᵥ (K *ᵥ (a j - c))
        = a j ⬝ᵥ (K *ᵥ a j) - 2 * (c ⬝ᵥ (K *ᵥ a j)) + c ⬝ᵥ (K *ᵥ c) := fun j => by
      simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym (a j) c]; ring
    have key : ∑ j, w j * ((a j - c) ⬝ᵥ (K *ᵥ (a j - c)))
        = ∑ j, w j * (a j ⬝ᵥ (K *ᵥ a j)) - 2 * (c ⬝ᵥ (K *ᵥ m)) + s * (c ⬝ᵥ (K *ᵥ c)) := by
      simp only [e1, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]
      have : ∑ j, w j * (2 * (c ⬝ᵥ (K *ᵥ a j))) = 2 * (c ⬝ᵥ (K *ᵥ m)) := by
        rw [← e2, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
    have hcm : c ⬝ᵥ (K *ᵥ m) = s⁻¹ * (m ⬝ᵥ (K *ᵥ m)) := by
      rw [hc, smul_dotProduct, smul_eq_mul]
    have hcc : c ⬝ᵥ (K *ᵥ c) = s⁻¹ ^ 2 * (m ⬝ᵥ (K *ᵥ m)) := by
      rw [hc, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hnn : 0 ≤ ∑ j, w j * ((a j - c) ⬝ᵥ (K *ᵥ (a j - c))) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hpsd _)
    rw [key, hcm, hcc] at hnn
    have hss : s * (s⁻¹ ^ 2 * (m ⬝ᵥ (K *ᵥ m))) = s⁻¹ * (m ⬝ᵥ (K *ᵥ m)) := by
      field_simp
    have h1 : s⁻¹ * (m ⬝ᵥ (K *ᵥ m)) ≤ ∑ j, w j * (a j ⬝ᵥ (K *ᵥ a j)) := by
      rw [hss] at hnn; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2

/-- The total's first-order price is the `K`-norm of `Σⱼ vⱼ uⱼ`, `uⱼ = Q(ΔLⱼ - ΔK d*ⱼ)`. -/
lemma totalPrice_eq_quad [Nonempty J] (hK : K.PosDef) (L ΔK ΔL : Matrix J J ℝ) (v : J → ℝ) :
    totalPrice K L v ΔK ΔL
      = (∑ j, v j • zeroSumSolve K (ΔL j - ΔK *ᵥ blupWeight K L j))
          ⬝ᵥ (K *ᵥ ∑ j, v j • zeroSumSolve K (ΔL j - ΔK *ᵥ blupWeight K L j)) := by
  have hrv : totalCov ΔL v - ΔK *ᵥ totalWeight K L v
      = ∑ j, v j • (ΔL j - ΔK *ᵥ blupWeight K L j) := by
    simp only [totalCov, totalWeight, mulVec_sum, mulVec_smul, smul_sub, Finset.sum_sub_distrib]
  rw [totalPrice, hrv, ← zeroSumSolve_quad hK, zeroSumSolve_sum_smul]

/-- The cohort's first-order price is the `K`-norm of `uⱼ = Q(ΔLⱼ - ΔK d*ⱼ)`. -/
lemma blupPrice_eq_quad [Nonempty J] (hK : K.PosDef) (L : Matrix J J ℝ) (j : J)
    (ΔK ΔL : Matrix J J ℝ) :
    blupPrice K L j ΔK ΔL
      = zeroSumSolve K (ΔL j - ΔK *ᵥ blupWeight K L j)
          ⬝ᵥ (K *ᵥ zeroSumSolve K (ΔL j - ΔK *ᵥ blupWeight K L j)) := by
  rw [blupPrice, zeroSumSolve_quad hK]

/-- **The total's first-order price is at most the share-weighted average of the cohorts'**
(Jensen: `r ↦ rᵀQr = (Qr)ᵀK(Qr)` is convex and the total's `r` is `Σⱼ vⱼ rⱼ`). Constant `1`, no
same-sign condition; it is sharp (`v = eⱼ`, or all `rⱼ` equal). -/
theorem totalPrice_le_sum_blupPrice [Nonempty J] (hK : K.PosDef) (L ΔK ΔL : Matrix J J ℝ)
    {v : J → ℝ} (hv0 : ∀ j, 0 ≤ v j) (hv : ∑ j, v j = 1) :
    totalPrice K L v ΔK ΔL ≤ ∑ j, v j * blupPrice K L j ΔK ΔL := by
  have h := quad_sum_smul_le hK v hv0
    (fun j => zeroSumSolve K (ΔL j - ΔK *ᵥ blupWeight K L j))
  rw [hv, one_mul] at h
  rw [totalPrice_eq_quad hK]; simp only [blupPrice_eq_quad hK]; exact h

/-- **Signed shares**: for `v` of any sign (e.g. a short position, a negative adjustment),
`totalPrice ≤ (Σⱼ|vⱼ|)·Σⱼ|vⱼ|·blupPrice_j`: Jensen with weights `|vⱼ|` and signs absorbed into the
`uⱼ` (the `K`-norm is even). The constant `Σ|vⱼ| ≥ 1` is the price of the signs; for `v ≥ 0` it is
`1` (`totalPrice_le_sum_blupPrice`). -/
theorem totalPrice_le_abs_mul_sum_blupPrice [Nonempty J] (hK : K.PosDef)
    (L ΔK ΔL : Matrix J J ℝ) (v : J → ℝ) :
    totalPrice K L v ΔK ΔL
      ≤ (∑ j, |v j|) * ∑ j, |v j| * blupPrice K L j ΔK ΔL := by
  set u : J → J → ℝ := fun j => zeroSumSolve K (ΔL j - ΔK *ᵥ blupWeight K L j) with hu
  set σ : J → ℝ := fun j => if 0 ≤ v j then 1 else -1 with hσdef
  have hσ : ∀ j, |v j| * σ j = v j := fun j => by
    by_cases h : 0 ≤ v j
    · simp [hσdef, h, abs_of_nonneg h]
    · simp [hσdef, h, abs_of_neg (not_le.1 h)]
  have hσ2 : ∀ j, σ j * σ j = 1 := fun j => by
    by_cases h : 0 ≤ v j <;> simp [hσdef, h]
  have h := quad_sum_smul_le hK (fun j => |v j|) (fun j => abs_nonneg _) (fun j => σ j • u j)
  have hm : ∑ j, |v j| • (σ j • u j) = ∑ j, v j • u j := by
    simp only [smul_smul, hσ]
  have hq : ∀ j, (σ j • u j) ⬝ᵥ (K *ᵥ (σ j • u j)) = u j ⬝ᵥ (K *ᵥ u j) := fun j => by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hσ2, one_mul]
  simp only [hm, hq] at h
  rw [totalPrice_eq_quad hK]; simp only [blupPrice_eq_quad hK]; exact h

end Core
end Credibility
