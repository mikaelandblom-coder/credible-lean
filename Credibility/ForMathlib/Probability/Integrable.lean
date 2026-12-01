import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Monotonicity.Lemmas

/-!
# Integrability of products of `Lᵖ` functions

Field-neutral helpers for moments up to order four, stated as they would be in
Mathlib: nothing here mentions credibility.

* `abs_mul4_le`, `abs_mul3_le`: AM–GM bounds `4|abcd| ≤ a⁴ + b⁴ + c⁴ + d⁴`,
  `3|abc| ≤ |a|³ + |b|³ + |c|³`;
* `ENNReal.holderTriple_four_four_two`: `1/4 + 1/4 = 1/2`;
* `MeasureTheory.integrable_mul4` (and `mul3`, `mul2`): a product of `L⁴`
  functions is integrable; `integrable_mul3_of_L3`, `integrable_mul2_of_L3` for `L³`;
* `MeasureTheory.integral_sum_mul_sum`: the integral of a product of two finite
  linear combinations (`Finset.sum_mul_sum_eq` is the pointwise expansion).
-/

open MeasureTheory Finset

/-- `4|abcd| ≤ a⁴ + b⁴ + c⁴ + d⁴` (AM–GM). -/
theorem abs_mul4_le (a b c d : ℝ) : |a * b * c * d| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  rw [abs_mul, abs_mul, abs_mul]
  have h1 : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have h2 : |c| * |d| ≤ (c ^ 2 + d ^ 2) / 2 := by
    nlinarith [sq_nonneg (|c| - |d|), sq_abs c, sq_abs d]
  have h3 : (a ^ 2 + b ^ 2) / 2 * ((c ^ 2 + d ^ 2) / 2) ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
    nlinarith [sq_nonneg (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2), sq_nonneg (a ^ 2 - b ^ 2),
      sq_nonneg (c ^ 2 - d ^ 2)]
  calc |a| * |b| * |c| * |d| = (|a| * |b|) * (|c| * |d|) := by ring
    _ ≤ (a ^ 2 + b ^ 2) / 2 * ((c ^ 2 + d ^ 2) / 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ _ := h3

/-- `3|abc| ≤ |a|³ + |b|³ + |c|³` (AM–GM). -/
theorem abs_mul3_le (a b c : ℝ) : |a * b * c| ≤ (|a| ^ 3 + |b| ^ 3 + |c| ^ 3) / 3 := by
  rw [abs_mul, abs_mul]
  have ha := abs_nonneg a; have hb := abs_nonneg b; have hc := abs_nonneg c
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (|a| - |b|)) (sq_nonneg (|b| - |c|)))
      (sq_nonneg (|c| - |a|)))]

/-- Hölder for two `L⁴` factors: `1/4 + 1/4 = 1/2`. -/
theorem ENNReal.holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

namespace Finset

theorem sum_mul_sum_eq {Ω α β : Type*} (s : Finset α) (t : Finset β) (a : α → ℝ) (b : β → ℝ)
    (g : α → Ω → ℝ) (h : β → Ω → ℝ) (ω : Ω) :
    (∑ p ∈ s, a p * g p ω) * (∑ q ∈ t, b q * h q ω)
      = ∑ p ∈ s, ∑ q ∈ t, a p * b q * (g p ω * h q ω) := by
  rw [sum_mul_sum]; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

end Finset

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem integrable_pow4 {u : Ω → ℝ} (hu : MemLp u 4 P) : Integrable (fun ω => u ω ^ 4) P := by
  have hu' : MemLp u ((4 : ℕ) : ENNReal) P := by exact_mod_cast hu
  simpa [Real.norm_eq_abs, Even.pow_abs ⟨2, rfl⟩] using hu'.integrable_norm_pow (by norm_num)

/-- A product of four `L⁴` functions is integrable. -/
theorem integrable_mul4 {f g h k : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) (hh : MemLp h 4 P)
    (hk : MemLp k 4 P) : Integrable (fun ω => f ω * g ω * h ω * k ω) P := by
  refine Integrable.mono' ((((integrable_pow4 hf).add (integrable_pow4 hg)).add
    ((integrable_pow4 hh).add (integrable_pow4 hk))).div_const 4) ?_ ?_
  · exact ((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul
      hh.aestronglyMeasurable).mul hk.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith [abs_mul4_le (f ω) (g ω) (h ω) (k ω)]

theorem integrable_mul3 [IsFiniteMeasure P] {f g h : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P)
    (hh : MemLp h 4 P) : Integrable (fun ω => f ω * g ω * h ω) P := by
  simpa using integrable_mul4 hf hg hh (memLp_const 1)

theorem integrable_mul2 [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    Integrable (fun ω => f ω * g ω) P := by
  simpa using integrable_mul3 hf hg (memLp_const 1)

/-- A product of two finite linear combinations is integrable. -/
theorem integrable_sum_mul_sum {α β : Type*} (s : Finset α) (t : Finset β) (a : α → ℝ)
    (b : β → ℝ) (g : α → Ω → ℝ) (h : β → Ω → ℝ)
    (hgh : ∀ p q, Integrable (fun ω => g p ω * h q ω) P) :
    Integrable (fun ω => (∑ p ∈ s, a p * g p ω) * (∑ q ∈ t, b q * h q ω)) P := by
  simp_rw [sum_mul_sum_eq]
  exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hgh p q).const_mul _

/-- The integral of a product of two finite linear combinations. -/
theorem integral_sum_mul_sum {α β : Type*} (s : Finset α) (t : Finset β) (a : α → ℝ) (b : β → ℝ)
    (g : α → Ω → ℝ) (h : β → Ω → ℝ) (hgh : ∀ p q, Integrable (fun ω => g p ω * h q ω) P) :
    ∫ ω, (∑ p ∈ s, a p * g p ω) * (∑ q ∈ t, b q * h q ω) ∂P
      = ∑ p ∈ s, ∑ q ∈ t, a p * b q * ∫ ω, g p ω * h q ω ∂P := by
  simp_rw [sum_mul_sum_eq]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hgh p q).const_mul _]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => (hgh p q).const_mul _]
  exact sum_congr rfl fun q _ => integral_const_mul _ _

theorem integrable_abs_pow3 {u : Ω → ℝ} (hu : MemLp u 3 P) :
    Integrable (fun ω => |u ω| ^ 3) P := by
  have hu' : MemLp u ((3 : ℕ) : ENNReal) P := by exact_mod_cast hu
  simpa [Real.norm_eq_abs] using hu'.integrable_norm_pow (by norm_num)

/-- A product of three `L³` functions is integrable. -/
theorem integrable_mul3_of_L3 {f g h : Ω → ℝ} (hf : MemLp f 3 P) (hg : MemLp g 3 P)
    (hh : MemLp h 3 P) : Integrable (fun ω => f ω * g ω * h ω) P := by
  refine Integrable.mono' ((((integrable_abs_pow3 hf).add (integrable_abs_pow3 hg)).add
    (integrable_abs_pow3 hh)).div_const 3) ?_ ?_
  · exact (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul hh.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith [abs_mul3_le (f ω) (g ω) (h ω)]

theorem integrable_mul2_of_L3 [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : MemLp f 3 P)
    (hg : MemLp g 3 P) : Integrable (fun ω => f ω * g ω) P := by
  simpa using integrable_mul3_of_L3 hf hg (memLp_const 1)

end MeasureTheory
