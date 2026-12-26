import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
/-!
# Chebyshev's integral inequality, Jensen for powers, and a shifted factor

Stated as they would be in Mathlib, for functions with values in `[0, ∞]`: nothing here mentions credibility.

* `lintegral_mul_le_of_antivary`, `lintegral_mul_le_of_monotone_antitone`, `le_lintegral_mul_of_monovary`: `∫ f g` against `∫ f · ∫ g` under
  a probability measure, for oppositely and similarly ordered `f`, `g`.
* `lintegral_pow_le`: `(∫ f)ⁿ ≤ ∫ fⁿ` under a probability measure.
* `lintegral_shift_mul_pow_le`: `∫ g(m - y) g(m)ⁿ dm ≤ ∫ g(m)ⁿ⁺¹ dm` on the line.
-/

open scoped ENNReal

namespace MeasureTheory

/-- The rearrangement inequality for two pairs. -/
lemma rearrange {a b c d : ℝ≥0∞} (h : a ≤ b) (h' : c ≤ d) : a * d + b * c ≤ a * c + b * d := by
  obtain ⟨x, rfl⟩ := exists_add_of_le h
  obtain ⟨y, rfl⟩ := exists_add_of_le h'
  have : a * c + (a + x) * (c + y) = a * (c + y) + (a + x) * c + x * y := by ring
  rw [this]; exact le_self_add

section Chebyshev
variable {α : Type*} [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]

lemma two_mul_lintegral_mul {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, (f x * g x + f y * g y) ∂Q ∂Q = 2 * ∫⁻ x, f x * g x ∂Q ∧
      ∫⁻ x, ∫⁻ y, (f x * g y + f y * g x) ∂Q ∂Q = 2 * ((∫⁻ x, f x ∂Q) * ∫⁻ x, g x ∂Q) := by
  constructor
  · simp_rw [lintegral_add_left measurable_const]
    rw [lintegral_add_left (by fun_prop)]
    simp [two_mul]
  · have : ∀ x, ∫⁻ y, (f x * g y + f y * g x) ∂Q = f x * ∫⁻ y, g y ∂Q + (∫⁻ y, f y ∂Q) * g x := fun x => by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hg, lintegral_mul_const _ hf]
    simp_rw [this]
    rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ hf, lintegral_const_mul _ hg, two_mul]

/-- **Chebyshev's integral inequality, oppositely ordered.** -/
theorem lintegral_mul_le_of_antivary {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x y, f x * g x + f y * g y ≤ f x * g y + f y * g x) :
    ∫⁻ x, f x * g x ∂Q ≤ (∫⁻ x, f x ∂Q) * ∫⁻ x, g x ∂Q := by
  obtain ⟨h1, h2⟩ := two_mul_lintegral_mul (Q := Q) hf hg
  have := lintegral_mono (μ := Q) fun x => lintegral_mono (μ := Q) fun y => h x y
  rw [h1, h2] at this
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 this

/-- **Chebyshev's integral inequality**, an increasing and a decreasing function. -/
theorem lintegral_mul_le_of_monotone_antitone [LinearOrder α] {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf' : Monotone f) (hg' : Antitone g) : ∫⁻ x, f x * g x ∂Q ≤ (∫⁻ x, f x ∂Q) * ∫⁻ x, g x ∂Q := by
  refine lintegral_mul_le_of_antivary hf hg fun x y => ?_
  rcases le_total x y with h | h
  · exact rearrange (hf' h) (hg' h)
  · rw [add_comm, add_comm (f x * g y)]
    exact rearrange (hf' h) (hg' h)

/-- **Chebyshev's integral inequality, similarly ordered.** -/
theorem le_lintegral_mul_of_monovary {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x y, f x * g y + f y * g x ≤ f x * g x + f y * g y) :
    (∫⁻ x, f x ∂Q) * ∫⁻ x, g x ∂Q ≤ ∫⁻ x, f x * g x ∂Q := by
  obtain ⟨h1, h2⟩ := two_mul_lintegral_mul (Q := Q) hf hg
  have := lintegral_mono (μ := Q) fun x => lintegral_mono (μ := Q) fun y => h x y
  rw [h1, h2] at this
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 this

/-- Jensen's inequality for a power. -/
theorem lintegral_pow_le {f : α → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    (∫⁻ x, f x ∂Q) ^ n ≤ ∫⁻ x, f x ^ n ∂Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (∫⁻ x, f x ∂Q) ^ (n + 1) = (∫⁻ x, f x ∂Q) * (∫⁻ x, f x ∂Q) ^ n := pow_succ' _ _
      _ ≤ (∫⁻ x, f x ∂Q) * ∫⁻ x, f x ^ n ∂Q := by gcongr
      _ ≤ ∫⁻ x, f x * f x ^ n ∂Q := le_lintegral_mul_of_monovary hf (hf.pow_const n) fun x y => by
          rcases le_total (f x) (f y) with h | h
          · exact rearrange h (pow_le_pow_left h n)
          · have := rearrange h (pow_le_pow_left h n)
            rwa [add_comm, add_comm (f x * f x ^ n)]
      _ = _ := by simp_rw [pow_succ']

end Chebyshev

lemma young {a b : ℝ≥0∞} (n : ℕ) : (n + 1) * (a * b ^ n) ≤ a ^ (n + 1) + n * b ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : a * b ^ (n + 1) + b * a ^ (n + 1) ≤ a * a ^ (n + 1) + b * b ^ (n + 1) := by
      rcases le_total a b with h | h
      · exact rearrange h (pow_le_pow_left h _)
      · have := rearrange h (pow_le_pow_left h (n + 1))
        rwa [add_comm, add_comm (a * a ^ (n + 1))]
    calc ((n + 1 : ℕ) + 1 : ℝ≥0∞) * (a * b ^ (n + 1)) = b * ((n + 1) * (a * b ^ n)) + a * b ^ (n + 1) := by
          push_cast; ring
      _ ≤ b * (a ^ (n + 1) + n * b ^ (n + 1)) + a * b ^ (n + 1) := by gcongr
      _ = (a * b ^ (n + 1) + b * a ^ (n + 1)) + n * (b * b ^ (n + 1)) := by ring
      _ ≤ (a * a ^ (n + 1) + b * b ^ (n + 1)) + n * (b * b ^ (n + 1)) := by gcongr
      _ = _ := by push_cast; ring

/-- Shifting one factor of a power lowers its integral. -/
theorem lintegral_shift_mul_pow_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) (n : ℕ) (y : ℝ) :
    ∫⁻ m, g (m - y) * g m ^ n ≤ ∫⁻ m, g m ^ (n + 1) := by
  have h := lintegral_mono (μ := (volume : Measure ℝ)) fun m => young (a := g (m - y)) (b := g m) n
  rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
    lintegral_sub_right_eq_self (fun m => g m ^ (n + 1))] at h
  have h' : ((n : ℝ≥0∞) + 1) * ∫⁻ m, g (m - y) * g m ^ n ≤ (n + 1) * ∫⁻ m, g m ^ (n + 1) := by
    refine h.trans_eq ?_
    ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by finiteness)).1 h'

end MeasureTheory
