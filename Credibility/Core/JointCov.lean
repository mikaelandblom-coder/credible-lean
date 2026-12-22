import Credibility.Core.Blup
/-!
# Data and target as one vector

The joint vector `(x, Y)` of data and target, indexed by `Option n` (`none` is the target), with
covariance `jointCov K ℓ v`. The error `dᵀx - Y` of a linear predictor is the combination
`padVec d (-1)`, so its variance is `predMse` (`padVec_dotProduct_jointCov`). Used by the cross term
(`BlupCrossTerm`) and by the bound on the stated error (`SafeFit`).
-/

open Matrix

namespace Credibility
namespace Core

variable {n : Type*} [Fintype n]

/-- A data vector `u` with the target entry `c` appended (index `none`). -/
def padVec (u : n → ℝ) (c : ℝ) : Option n → ℝ := fun o => o.elim c u

/-- The joint covariance of data and target: `K` on the data, `ℓ` across, `v` on the target. -/
def jointCov (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ) : Matrix (Option n) (Option n) ℝ :=
  fun o o' => o.elim (o'.elim v ℓ) fun i => o'.elim (ℓ i) (K i)

lemma padVec_dotProduct (u : n → ℝ) (c : ℝ) (w : Option n → ℝ) :
    padVec u c ⬝ᵥ w = c * w none + u ⬝ᵥ fun i => w (some i) := by
  simp [dotProduct, Fintype.sum_option, padVec]

lemma jointCov_mulVec_some (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ) (u : n → ℝ) (c : ℝ) (i : n) :
    (jointCov K ℓ v *ᵥ padVec u c) (some i) = ℓ i * c + (K *ᵥ u) i := by
  simp [mulVec, dotProduct, Fintype.sum_option, jointCov, padVec]

/-- The variance of the prediction error `dᵀx - Y` is the mean squared error. -/
theorem padVec_dotProduct_jointCov (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ) (d : n → ℝ) :
    padVec d (-1) ⬝ᵥ (jointCov K ℓ v *ᵥ padVec d (-1)) = predMse K ℓ v d := by
  have h : (jointCov K ℓ v *ᵥ padVec d (-1)) none = d ⬝ᵥ ℓ - v := by
    simp [mulVec, dotProduct, Fintype.sum_option, jointCov, padVec, mul_comm]
    ring
  have h1 : d ⬝ᵥ (fun i => ℓ i * -1 + (K *ᵥ d) i) = d ⬝ᵥ (K *ᵥ d) - d ⬝ᵥ ℓ := by
    simp only [dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [padVec_dotProduct, h]
  simp only [jointCov_mulVec_some, h1, predMse]
  ring

end Core
end Credibility
