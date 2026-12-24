import Credibility.Distribution.LinexGammaPoisson
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
/-!
# A noise estimate times a smaller-noise average (Finding 172) [F]

Under normal noise a pooled estimate `s` of `σ²` with `f` degrees of freedom is gamma distributed with shape `a = f/2` and rate `a/σ²`. `integral_mul_average`: for any bounded
measurable `h`, `s·∫₀¹ h(s u^{1/a}) du` has the same mean as `σ²·h(s)`. So the stated error of `SpreadPriceNormal.lean`, which needs `σ²` times the total pull, has a version made of data
only when `σ²` is estimated: average the pull over smaller noise estimates. That last step is by hand (the Finding).
-/

open MeasureTheory ProbabilityTheory Set

namespace Credibility.SpreadPrice

variable {a r C : ℝ} {h : ℝ → ℝ}

/-- One noise estimate: the average over smaller ones as an integral up to `s`. -/
lemma mul_average_eq (ha : 0 < a) {s : ℝ} (hs : 0 < s) (h : ℝ → ℝ) :
    s * ∫ u in Ioo (0 : ℝ) 1, h (s * u ^ (1 / a)) = s ^ (1 - a) * ∫ t in Ioi (0 : ℝ), (Iio s).indicator (fun t => a * t ^ (a - 1) * h t) t := by
  have e1 := integral_comp_rpow_Ioi_of_pos (g := (Iio (1 : ℝ)).indicator fun y => h (s * y ^ (1 / a))) ha
  have e2 := integral_comp_mul_left_Ioi (fun t => (Iio s).indicator (fun t => a * t ^ (a - 1) * h t) t) 0 hs
  rw [mul_zero] at e2
  have e3 : ∫ u in Ioo (0 : ℝ) 1, h (s * u ^ (1 / a)) = ∫ y in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator (fun y => h (s * y ^ (1 / a))) y := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  have e4 : ∫ x in Ioi (0 : ℝ), (a * x ^ (a - 1)) • (Iio (1 : ℝ)).indicator (fun y => h (s * y ^ (1 / a))) (x ^ a)
      = s ^ (1 - a) * ∫ x in Ioi (0 : ℝ), (Iio s).indicator (fun t => a * t ^ (a - 1) * h t) (s * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    have k1 : (x ^ a) ^ (1 / a) = x := by rw [← Real.rpow_mul hx.le, mul_one_div_cancel ha.ne', Real.rpow_one]
    have k2 : s ^ (1 - a) * s ^ (a - 1) = 1 := by rw [← Real.rpow_add hs]; simp
    by_cases h1 : x < 1
    · have m1 : x ^ a ∈ Iio (1 : ℝ) := Real.rpow_lt_one hx.le h1 ha
      have m2 : s * x ∈ Iio s := mul_lt_of_lt_one_right hs h1
      simp only [indicator_of_mem m1, indicator_of_mem m2, k1, smul_eq_mul, Real.mul_rpow hs.le hx.le]
      linear_combination (-(a * x ^ (a - 1) * h (s * x))) * k2
    · have m1 : x ^ a ∉ Iio (1 : ℝ) := not_lt.2 (Real.one_le_rpow (not_lt.1 h1) ha.le)
      have m2 : s * x ∉ Iio s := not_lt.2 (le_mul_of_one_le_right hs.le (not_lt.1 h1))
      simp only [indicator_of_notMem m1, indicator_of_notMem m2, smul_zero, mul_zero]
  rw [e3, ← e1, e4, e2, smul_eq_mul]
  field_simp

/-- **Averaged over smaller noise estimates, the estimate can stand for the true variance.** `s` gamma distributed with shape `a` and rate `r`, mean `a/r`; `h` bounded and
measurable. -/
theorem integral_mul_average (ha : 0 < a) (hr : 0 < r) (hm : Measurable h) (hC : ∀ s, |h s| ≤ C) :
    ∫ s, (s * ∫ u in Ioo (0 : ℝ) 1, h (s * u ^ (1 / a))) ∂gammaMeasure a r = a / r * ∫ s, h s ∂gammaMeasure a r := by
  set c := r ^ a / Real.Gamma a with hc
  have dens : ∀ g : ℝ → ℝ, ∫ s, g s ∂gammaMeasure a r = ∫ s in Ioi (0 : ℝ), c * s ^ (a - 1) * Real.exp (-(r * s)) * g s := fun g => by
    rw [LinexGammaPoisson.integral_gammaMeasure ha hr, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases h0 : 0 ≤ s
    · simp only [indicator_of_mem (mem_Ici.2 h0), gammaPDFReal, ite_eq_left h0, hc]
    · simp only [indicator_of_notMem (show s ∉ Ici (0 : ℝ) from h0), gammaPDFReal, ite_eq_right h0, zero_mul]
  have ex : IntegrableOn (fun s => Real.exp (-(r * s))) (Ioi 0) := by simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 hr) 0
  have tail : ∀ t, 0 < t → ∫ s in Ioi (0 : ℝ), (Ioi t).indicator (fun s => Real.exp (-(r * s))) s = Real.exp (-(r * t)) / r := fun t ht => by
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi ht.le)]
    have := integral_exp_mul_Ioi (neg_lt_zero.2 hr) t
    simp only [neg_mul] at this
    rw [this, neg_div_neg_eq]
  let F : ℝ × ℝ → ℝ := fun z => (Ioi z.2).indicator (fun s => Real.exp (-(r * s))) z.1 * (c * a * z.2 ^ (a - 1) * h z.2)
  have Fm : Measurable F := by
    have q : Measurable fun z : ℝ × ℝ => c * a * z.2 ^ (a - 1) * h z.2 := by clear_value c; fun_prop
    have : (fun z : ℝ × ℝ => (Ioi z.2).indicator (fun s => Real.exp (-(r * s))) z.1) = {z : ℝ × ℝ | z.2 < z.1}.indicator fun z => Real.exp (-(r * z.1)) := by
      ext z; simp [indicator]
    have m := Measurable.indicator (f := fun z : ℝ × ℝ => Real.exp (-(r * z.1))) (by fun_prop) (measurableSet_lt measurable_snd measurable_fst)
    rw [← this] at m
    exact m.mul q
  have Gi : IntegrableOn (fun t => t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (p := 1) (by linarith) one_pos hr
  have Fi : Integrable F ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' Fm.aestronglyMeasurable]
    refine ⟨.of_forall fun t => ?_, ?_⟩
    · exact (ex.integrable.indicator (measurableSet_Ioi (a := t))).mul_const (c * a * t ^ (a - 1) * h t)
    have B : Integrable (fun t => |c * a| / r * C * (t ^ (a - 1) * Real.exp (-(r * t)))) (volume.restrict (Ioi 0)) := Gi.integrable.const_mul _
    refine B.mono' (Fm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have nn : ∀ s, ‖F (s, t)‖ = (Ioi t).indicator (fun s => Real.exp (-(r * s))) s * |c * a * t ^ (a - 1) * h t| := fun s => by
      simp only [F, norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) s)]
      simp only [abs_mul]
    simp only [nn]
    rw [integral_mul_const, tail t ht, Real.norm_of_nonneg (by positivity), abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt ht) _)]
    have : 0 ≤ |c * a| / r * (t ^ (a - 1) * Real.exp (-(r * t))) := mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)
    calc _ = |c * a| / r * (t ^ (a - 1) * Real.exp (-(r * t))) * |h t| := by ring
      _ ≤ |c * a| / r * (t ^ (a - 1) * Real.exp (-(r * t))) * C := mul_le_mul_of_nonneg_left (hC t) this
      _ = _ := by ring
  have sw := integral_integral_swap (f := fun s t => F (s, t)) Fi
  rw [dens, dens]
  calc _ = ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F (s, t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
        rw [mul_average_eq ha hs h]
        have k : s ^ (a - 1) * s ^ (1 - a) = 1 := by rw [← Real.rpow_add hs]; simp
        rw [show c * s ^ (a - 1) * Real.exp (-(r * s)) * (s ^ (1 - a) * ∫ t in Ioi (0 : ℝ), (Iio s).indicator (fun t => a * t ^ (a - 1) * h t) t)
          = c * Real.exp (-(r * s)) * ∫ t in Ioi (0 : ℝ), (Iio s).indicator (fun t => a * t ^ (a - 1) * h t) t by
            linear_combination (c * Real.exp (-(r * s)) * ∫ t in Ioi (0 : ℝ), (Iio s).indicator (fun t => a * t ^ (a - 1) * h t) t) * k, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t => ?_)
        by_cases ts : t < s
        · simp only [F, indicator_of_mem (mem_Iio.2 ts), indicator_of_mem (mem_Ioi.2 ts)]; ring
        · simp only [F, indicator_of_notMem (show t ∉ Iio s from ts), indicator_of_notMem (show s ∉ Ioi t from ts)]; ring
    _ = ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F (s, t) := sw
    _ = _ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
        simp only [F]
        rw [integral_mul_const, tail t ht]
        field_simp

end Credibility.SpreadPrice
