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
* `Finset.sum_sum_mul_mul_sub_mul_sub`: with weights `a`, the pair sum
  `Σᵢ Σₗ aᵢaₗ(gᵢ - gₗ)(xᵢ - xₗ) = 2((Σ a)(Σ a g x) - (Σ a g)(Σ a x))`;
* `Finset.sum_mul_sum_le_of_antivary`: if `g` and `x` are oppositely ordered and `a ≥ 0`, then
  `(Σ a)(Σ a g x) ≤ (Σ a g)(Σ a x)`.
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

/-- **The weighted pair identity behind Chebyshev's sum inequality**:
`Σᵢ Σₗ aᵢaₗ(gᵢ - gₗ)(xᵢ - xₗ) = 2((Σ a)(Σ a g x) - (Σ a g)(Σ a x))`. -/
theorem sum_sum_mul_mul_sub_mul_sub {ι : Type*} (s : Finset ι) (a g x : ι → ℝ) :
    ∑ i ∈ s, ∑ l ∈ s, a i * a l * ((g i - g l) * (x i - x l))
      = 2 * ((∑ i ∈ s, a i) * (∑ i ∈ s, a i * g i * x i)
        - (∑ i ∈ s, a i * g i) * (∑ i ∈ s, a i * x i)) := by
  have e : ∀ i l, a i * a l * ((g i - g l) * (x i - x l))
      = (a l * (a i * g i * x i) - a i * g i * (a l * x l))
        + (a i * (a l * g l * x l) - a l * g l * (a i * x i)) := fun i l => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
  ring

/-- **Chebyshev's sum inequality, weighted, oppositely ordered**: if `(gᵢ - gₗ)(xᵢ - xₗ) ≤ 0`
for all `i, l ∈ s` and `a ≥ 0` on `s`, then `(Σ a)(Σ a g x) ≤ (Σ a g)(Σ a x)`. -/
theorem sum_mul_sum_le_of_antivary {ι : Type*} (s : Finset ι) (a g x : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hgx : ∀ i ∈ s, ∀ l ∈ s, (g i - g l) * (x i - x l) ≤ 0) :
    (∑ i ∈ s, a i) * (∑ i ∈ s, a i * g i * x i) ≤ (∑ i ∈ s, a i * g i) * (∑ i ∈ s, a i * x i) := by
  have h := sum_sum_mul_mul_sub_mul_sub s a g x
  have : ∑ i ∈ s, ∑ l ∈ s, a i * a l * ((g i - g l) * (x i - x l)) ≤ 0 :=
    sum_nonpos fun i hi => sum_nonpos fun l hl =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha i hi) (ha l hl)) (hgx i hi l hl)
  linarith

end Finset
