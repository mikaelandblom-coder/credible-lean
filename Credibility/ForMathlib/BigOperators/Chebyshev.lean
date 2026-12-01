import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Bound

/-!
# A weighted Chebyshev sum inequality

Field-neutral, stated as it would be in Mathlib: nothing here mentions credibility.

* `Finset.sum_mul_sum_sq_le_of_monovary`: if `a` and `z ≥ 0` are similarly ordered,
  then `(Σ a z)(Σ z²) ≤ (Σ z)(Σ a z²)`.
-/

namespace Finset

/-- **Chebyshev's sum inequality, weighted**: if `a` and `z` are similarly ordered on `s` and
`z ≥ 0`, then `(Σ z)(Σ a z²) ≥ (Σ a z)(Σ z²)`. -/
theorem sum_mul_sum_sq_le_of_monovary {ι : Type*} (s : Finset ι) (a z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (ha : ∀ i ∈ s, ∀ l ∈ s, 0 ≤ (a i - a l) * (z i - z l)) :
    (∑ i ∈ s, a i * z i) * (∑ i ∈ s, z i ^ 2)
      ≤ (∑ i ∈ s, z i) * (∑ i ∈ s, a i * z i ^ 2) := by
  have key : ∑ i ∈ s, ∑ l ∈ s, z i * z l * ((a i - a l) * (z i - z l))
      = 2 * ((∑ i ∈ s, z i) * (∑ i ∈ s, a i * z i ^ 2)
        - (∑ i ∈ s, a i * z i) * (∑ i ∈ s, z i ^ 2)) := by
    have e : ∑ i ∈ s, ∑ l ∈ s, z i * z l * ((a i - a l) * (z i - z l))
        = ∑ i ∈ s, ∑ l ∈ s, (z l * (a i * z i ^ 2) - a i * z i * z l ^ 2)
          + ∑ i ∈ s, ∑ l ∈ s, (z i * (a l * z l ^ 2) - a l * z l * z i ^ 2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    rw [e, sum_comm (s := s) (t := s) (f := fun i l => z i * (a l * z l ^ 2) - a l * z l * z i ^ 2)]
    simp only [sum_sub_distrib, ← sum_mul, ← mul_sum]
    ring
  have : 0 ≤ ∑ i ∈ s, ∑ l ∈ s, z i * z l * ((a i - a l) * (z i - z l)) :=
    sum_nonneg fun i hi => sum_nonneg fun l hl =>
      mul_nonneg (mul_nonneg (hz i hi) (hz l hl)) (ha i hi l hl)
  linarith

end Finset
