import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Sums over pairs

Field-neutral identities for sums over pairs of indices, stated as they would be
in Mathlib: nothing here mentions credibility.

* `Finset.sum_offDiag_eq`: a sum over the ordered pairs of distinct elements is
  the sum over all pairs minus the diagonal.
* `Finset.sum_mul_sq_sub_eq_pairs`: a weighted sum of squares about the weighted
  mean is a weighted average of squared pair differences.
* `Finset.sum_mul_sq_sub_noise_eq_pairs`: the same with a noise correction.
-/

namespace Finset

/-- A sum over the ordered pairs of distinct elements: all pairs minus the diagonal. -/
theorem sum_offDiag_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ι → ℝ) :
    ∑ p ∈ s.offDiag, f p.1 p.2 = ∑ a ∈ s, ∑ b ∈ s, f a b - ∑ a ∈ s, f a a := by
  have h : ∀ a b, (if a ≠ b then f a b else 0) = f a b - if a = b then f a b else 0 := by
    intro a b; split_ifs <;> simp_all
  have hs : s.offDiag = (s ×ˢ s).filter fun p => p.1 ≠ p.2 := by
    ext p; simp [Finset.mem_offDiag, and_assoc]
  rw [hs, Finset.sum_filter, Finset.sum_product]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  congr 1
  exact Finset.sum_congr rfl fun a ha => by simp [ha]

/-- **A weighted sum of squares is a weighted average of squared pair differences.** With
`W = Σₖ wₖ` and `x̄ = Σₖ wₖxₖ/W`: `Σₖ wₖ(xₖ - x̄)² = Σₖ Σₗ wₖwₗ(xₖ - xₗ)²/(2W)`. So the
analysis-of-variance statistics of crossed-classification credibility (Goulet 1998,
eqs. (67)–(69)) are pools of squared pair differences with weights `∝ wₖwₗ`. -/
theorem sum_mul_sq_sub_eq_pairs {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hW : ∑ k, w k ≠ 0) :
    ∑ k, w k * (x k - (∑ l, w l * x l) / ∑ l, w l) ^ 2
      = (∑ k, ∑ l, w k * w l * (x k - x l) ^ 2) / (2 * ∑ l, w l) := by
  set W := ∑ l, w l
  set S := ∑ l, w l * x l
  have h1 : ∑ k, w k * (x k - S / W) ^ 2 = ∑ k, w k * x k ^ 2 - S ^ 2 / W := by
    have : ∀ k, w k * (x k - S / W) ^ 2
        = w k * x k ^ 2 - 2 * (S / W) * (w k * x k) + (S / W) ^ 2 * w k := fun k => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
    ring
  have h2 : ∑ k, ∑ l, w k * w l * (x k - x l) ^ 2 = 2 * W * ∑ k, w k * x k ^ 2 - 2 * S ^ 2 := by
    have : ∀ k l, w k * w l * (x k - x l) ^ 2
        = w l * (w k * x k ^ 2) + w k * (w l * x l ^ 2) - 2 * (w k * x k) * (w l * x l) :=
      fun k l => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  rw [h1, h2]
  field_simp

/-- **A noise-corrected weighted sum of squares is a pool of noise-corrected pair differences.**
With weights `uₖ`, `U = Σₖ uₖ`, `x̄ = Σₖ uₖxₖ/U` and noise variances `vₖ`:

  `Σₖ (uₖ/U)(xₖ - x̄)² - Σₖ (uₖ/U)(1 - uₖ/U)vₖ = Σ_{k ≠ l} uₖuₗ/(2U²) · ((xₖ - xₗ)² - vₖ - vₗ)`.

With `vₖ = s²/uₖ` the correction is `(n - 1)s²/U`, that of the analysis-of-variance estimators of
crossed-classification credibility (Goulet 1998, eqs. (67)–(69)). -/
theorem sum_mul_sq_sub_noise_eq_pairs {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u x v : ι → ℝ) (hU : ∑ k ∈ s, u k ≠ 0) :
    ∑ k ∈ s, u k / (∑ l ∈ s, u l) * (x k - ∑ l ∈ s, u l / (∑ l ∈ s, u l) * x l) ^ 2
        - ∑ k ∈ s, u k / (∑ l ∈ s, u l) * (1 - u k / ∑ l ∈ s, u l) * v k
      = ∑ p ∈ s.offDiag, u p.1 * u p.2 / (2 * (∑ l ∈ s, u l) ^ 2)
          * ((x p.1 - x p.2) ^ 2 - v p.1 - v p.2) := by
  rw [sum_offDiag_eq s fun a b => u a * u b / (2 * (∑ l ∈ s, u l) ^ 2)
    * ((x a - x b) ^ 2 - v a - v b)]
  set U := ∑ l ∈ s, u l
  have e1 : ∀ k, u k / U * (x k - ∑ l ∈ s, u l / U * x l) ^ 2
      = u k * x k ^ 2 / U - 2 * (∑ l ∈ s, u l * x l) / U ^ 2 * (u k * x k)
        + (∑ l ∈ s, u l * x l) ^ 2 / U ^ 3 * u k := fun k => by
    rw [show ∑ l ∈ s, u l / U * x l = (∑ l ∈ s, u l * x l) / U by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring]
    field_simp; ring
  have e2 : ∀ a b, u a * u b / (2 * U ^ 2) * ((x a - x b) ^ 2 - v a - v b)
      = (u b * (u a * x a ^ 2) + u a * (u b * x b ^ 2) - 2 * (u a * x a) * (u b * x b)
        - u b * (u a * v a) - u a * (u b * v b)) / (2 * U ^ 2) := fun a b => by ring
  have hUd : ∑ i ∈ s, u i = U := rfl
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, ← Finset.mul_sum, hUd]
  rw [show ∑ k ∈ s, u k / U * (1 - u k / U) * v k
      = (∑ k ∈ s, u k * v k) / U - (∑ k ∈ s, u k ^ 2 * v k) / U ^ 2 by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by field_simp]
  field_simp
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

end Finset
