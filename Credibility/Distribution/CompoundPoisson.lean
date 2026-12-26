import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Group.Convolution
/-!
# The frequency–severity law of a year's claims

**Distribution layer:** compound Poisson claims; nothing in the core depends on this file.

* `yearLaw F r`: a Poisson number of claims, mean `r`, with sizes from any law `F` on `[0, ∞)`.
* `yearLaw_add`: two independent streams are one.
* `lintegral_yearLaw_mul`: weighting a year by its claims adds one claim, `E[S h(S)] = r E[Y h(S + Y)]`.
-/

open MeasureTheory ProbabilityTheory Finset Measure
open scoped NNReal ENNReal Nat

namespace Credibility.FreqSev

/-- The total of `n` independent claims with size law `F`. -/
noncomputable def sumLaw (F : Measure ℝ≥0) : ℕ → Measure ℝ≥0
  | 0 => dirac 0
  | n + 1 => sumLaw F n ∗ F

/-- A year's claims under the frequency–severity model: a Poisson number of claims with mean `r`, sizes independent with
any law `F` on `[0, ∞)`. -/
noncomputable def yearLaw (F : Measure ℝ≥0) (r : ℝ≥0) : Measure ℝ≥0 := (poissonMeasure r).bind (sumLaw F)

/-! ### The claims law -/

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

instance (n : ℕ) : IsProbabilityMeasure (sumLaw F n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (dirac 0))
  | succ n ih => exact inferInstanceAs (IsProbabilityMeasure (sumLaw F n ∗ F))

lemma sumLaw_add (n k : ℕ) : sumLaw F (n + k) = sumLaw F n ∗ sumLaw F k := by
  induction k with
  | zero => simp [sumLaw]
  | succ k ih => rw [← add_assoc, sumLaw, ih, sumLaw, conv_assoc]

omit [IsProbabilityMeasure F] in
lemma lintegral_yearLaw (r : ℝ≥0) {h : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂yearLaw F r = ∫⁻ n, ∫⁻ x, h x ∂sumLaw F n ∂poissonMeasure r :=
  lintegral_bind (Measurable.of_discrete).aemeasurable hh.aemeasurable

instance (r : ℝ≥0) : IsProbabilityMeasure (yearLaw F r) :=
  ⟨by have := lintegral_yearLaw F r (h := 1) measurable_one; simpa using this⟩

/-- Two independent streams of claims are one stream. -/
lemma yearLaw_add (r r' : ℝ≥0) : yearLaw F (r + r') = yearLaw F r ∗ yearLaw F r' := by
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  rw [lintegral_yearLaw F _ hh, ← poissonMeasure_conv_poissonMeasure, lintegral_conv .of_discrete, lintegral_conv hh,
    lintegral_yearLaw F r (by fun_prop)]
  refine lintegral_congr fun n => ?_
  have : ∀ x, ∫⁻ y, h (x + y) ∂yearLaw F r' = ∫⁻ k, ∫⁻ y, h (x + y) ∂sumLaw F k ∂poissonMeasure r' := fun x =>
    lintegral_yearLaw F r' (by fun_prop)
  simp_rw [this, sumLaw_add, lintegral_conv hh]
  rw [lintegral_lintegral_swap]
  refine (Measurable.aemeasurable ?_)
  exact measurable_from_prod_countable_right fun k => by
    simpa using (by fun_prop : Measurable fun x => ∫⁻ y, h (x + y) ∂sumLaw F k)

lemma lintegral_sumLaw_mul {h : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) (n : ℕ) :
    ∫⁻ x, x * h x ∂sumLaw F (n + 1) = (n + 1) * ∫⁻ x, ∫⁻ y, y * h (x + y) ∂F ∂sumLaw F n := by
  induction n generalizing h with
  | zero =>
    have e : sumLaw F (0 + 1) = F := by simp [sumLaw]
    rw [e, sumLaw, lintegral_dirac' _ (by fun_prop)]
    simp
  | succ n ih =>
    rw [sumLaw, lintegral_conv (by fun_prop)]
    have e : ∀ x : ℝ≥0, ∫⁻ y, ((x + y : ℝ≥0) : ℝ≥0∞) * h (x + y) ∂F
        = ∫⁻ y, x * h (x + y) ∂F + ∫⁻ y, y * h (x + y) ∂F := fun x => by
      rw [← lintegral_add_left (by fun_prop)]
      exact lintegral_congr fun y => by push_cast; ring
    simp_rw [e]
    rw [lintegral_add_left (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
    have e2 : ∀ y : ℝ≥0, ∫⁻ x, x * h (x + y) ∂sumLaw F (n + 1)
        = (n + 1) * ∫⁻ x, ∫⁻ y', y' * h (x + y' + y) ∂F ∂sumLaw F n := fun y => ih (h := fun x => h (x + y)) (by fun_prop)
    simp_rw [e2]
    rw [lintegral_const_mul _ (by fun_prop)]
    have e3 : ∫⁻ y, ∫⁻ x, ∫⁻ y', y' * h (x + y' + y) ∂F ∂sumLaw F n ∂F
        = ∫⁻ x, ∫⁻ y, y * h (x + y) ∂F ∂sumLaw F (n + 1) := by
      rw [sumLaw, lintegral_conv (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [lintegral_lintegral_swap (by fun_prop)]
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun y' => ?_
      refine lintegral_congr fun y => ?_
      rw [add_right_comm]
    rw [e3]
    push_cast; ring

lemma lintegral_poisson_mul (r : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, n * f n ∂poissonMeasure r = r * ∫⁻ n, f (n + 1) ∂poissonMeasure r := by
  simp only [poissonMeasure, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ]; push_cast; field_simp; ring

/-- **Weighting a year by its claims adds one claim**, drawn in proportion to its size: `E[S h(S)] = r E[Y h(S + Y)]`. -/
theorem lintegral_yearLaw_mul (r : ℝ≥0) {h : ℝ≥0 → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, x * h x ∂yearLaw F r = r * ∫⁻ y, y * ∫⁻ x, h (x + y) ∂yearLaw F r ∂F := by
  rw [lintegral_yearLaw F r (by fun_prop)]
  have e : ∀ n, ∫⁻ x, x * h x ∂sumLaw F n
      = n * (fun k => ∫⁻ x, ∫⁻ y, y * h (x + y) ∂F ∂sumLaw F (k - 1)) n := fun n => by
    cases n with
    | zero => rw [sumLaw, lintegral_dirac' _ (by fun_prop)]; simp
    | succ n => rw [lintegral_sumLaw_mul F hh]; simp
  simp_rw [e]
  rw [lintegral_poisson_mul]
  simp only [Nat.add_sub_cancel]
  rw [← lintegral_yearLaw F r (h := fun x => ∫⁻ y, y * h (x + y) ∂F) (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
  congr 1
  exact lintegral_congr fun y => lintegral_const_mul _ (by fun_prop)

lemma measurable_poissonMeasure : Measurable poissonMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [poissonMeasure, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  fun_prop

omit [IsProbabilityMeasure F] in
@[fun_prop]
lemma measurable_yearLaw : Measurable (yearLaw F) := (measurable_bind' .of_discrete).comp measurable_poissonMeasure

end Credibility.FreqSev
