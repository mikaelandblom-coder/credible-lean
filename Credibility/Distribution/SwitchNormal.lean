import Credibility.Distribution.ObservedBestNormal
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Always fit, or test first: the limit problem of one normal number (Finding 129 (d))

**Optional distribution layer** (owner, 2026-11-15): this file is about *one normal variable*, so
nothing in the core depends on it.

With many cohorts and normal data, the choice between the fitted rate and the portfolio average
becomes a problem about one number (article 2, Theorems 4.1 and 5.1(a), proved by hand and **not**
in this file): `ĥ ~ N(h, 1)` estimates `h = τ²/sd(τ̂²) ≥ 0`, and a rule that puts `a(ĥ)` in place
of `h` has the price `E(a(ĥ) − h)²`. The average puts `0` and has the price `h²`; always fitting
puts `max(ĥ, 0)` and has the price `ρ(h)` (`rho`); switching at `c` puts `ĥ·1{ĥ > c}` and has the
price `ρ_c(h)` (`risk`), with `ρ₀ = ρ` (`risk_zero`). Here, about these functions:

* `rho_eq`: `ρ(h) = h²Φ(−h) + Φ(h) − hφ(h)`.
* `rho_le_one`, `rho_le_sq_add_half` (Theorem 5.1(b)): `ρ(h) ≤ 1` and `ρ(h) ≤ h² + ½` for `h ≥ 0`.
* `existsUnique_rho_eq_sq`, `hStar_mem`, `rho_lt_sq_iff` (the threshold in Theorem 4.1):
  `ρ(h) = h²` has exactly one positive solution `h*`, `0.8399 < h* < 0.84`, and for `h > 0` always
  fitting is better than the average iff `h > h*`. The number is Hjort's (1994).
* `existsUnique_switch` (Theorem 5.1(c)): for every cut-off `c > 0` there is exactly one `h_c`,
  `0 < h_c < c/2`, such that switching is better than always fitting for `0 ≤ h < h_c` and worse
  for `h > h_c`.

**Proof of (c).** The rules differ only when `0 < ĥ ≤ c`, so `ρ_c(h) − ρ(h)` is a positive factor
times `F(h) = ∫₀ᶜ x(2h − x) e^{hx − x²/2} dx` (`risk_sub_risk_zero`). Its integrand has the
`h`-derivative `(2x + 2hx² − x³)e^{hx − x²/2} = d/dx (x² e^{hx − x²/2}) + h x² e^{hx − x²/2}`, so
`F'(h) = c² e^{hc − c²/2} + h ∫₀ᶜ x² e^{hx − x²/2} dx > 0` for `h ≥ 0` (`hasDerivAt_crossing`), while
`F(0) < 0 < F(c/2)`. No variance bound for log-concave densities is needed.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped NNReal Topology

namespace Credibility
namespace SwitchNormal

open ObservedBestNormal (Φ cdf_gaussianReal_neg measureReal_Icc)

/-- The standard normal density `φ`. -/
noncomputable abbrev φ : ℝ → ℝ := gaussianPDFReal 0 1

/-- The price `ρ(h) = E(max(h + Z, 0) − h)²` of always fitting, `Z` standard normal. -/
noncomputable def rho (h : ℝ) : ℝ := ∫ z, (max (h + z) 0 - h) ^ 2 ∂gaussianReal 0 1

/-- The price `ρ_c(h) = E(ĥ·1{ĥ > c} − h)²` of switching at the cut-off `c`, `ĥ ~ N(h, 1)`. -/
noncomputable def risk (c h : ℝ) : ℝ := ∫ y, ((if c < y then y else 0) - h) ^ 2 ∂gaussianReal h 1

/-- Always fitting is switching at `0`: `ρ₀ = ρ`. -/
theorem risk_zero (h : ℝ) : risk 0 h = rho h := by
  have hm : gaussianReal h 1 = (gaussianReal 0 1).map (fun z => h + z) := by
    rw [gaussianReal_map_const_add, zero_add]
  have hmeas : Measurable fun y : ℝ => ((if 0 < y then y else 0) - h) ^ 2 :=
    ((Measurable.ite measurableSet_Ioi measurable_id measurable_const).sub_const h).pow_const 2
  rw [risk, rho, hm, integral_map (by fun_prop) hmeas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  split_ifs with hz
  · rw [max_eq_left hz.le]
  · rw [max_eq_right (not_lt.1 hz)]

/-! ### The normal distribution function and density -/

/-- `φ(x) = e^{−x²/2}/√(2π)`. -/
lemma phi_eq (x : ℝ) : φ x = (√(2 * π))⁻¹ * exp (-(x ^ 2 / 2)) := by
  simp [φ, gaussianPDFReal, neg_div]

lemma phi_pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos 0 1 x one_ne_zero

lemma continuous_phi : Continuous φ := by
  rw [show φ = fun x => (√(2 * π))⁻¹ * exp (-(x ^ 2 / 2)) from funext phi_eq]
  fun_prop

lemma hasDerivAt_phi (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  rw [show φ = fun x => (√(2 * π))⁻¹ * exp (-(x ^ 2 / 2)) from funext phi_eq]
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1
    simp
  convert (h1.exp.const_mul (√(2 * π))⁻¹) using 1
  ring

lemma cdf_zero : Φ 0 = 1 / 2 := by
  have := cdf_gaussianReal_neg 0
  rw [neg_zero] at this
  linarith

/-- `Φ(b) − Φ(a) = ∫ₐᵇ φ`. -/
lemma cdf_sub_cdf {a b : ℝ} (hab : a ≤ b) : Φ b - Φ a = ∫ x in a..b, φ x := by
  rw [← measureReal_Icc hab, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x => (phi_pos x).le)]

lemma hasDerivAt_cdf (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have h1 : Φ = fun y => Φ (x - 1) + ∫ t in (x - 1)..y, φ t := by
    funext y
    rcases le_total (x - 1) y with h | h
    · rw [← cdf_sub_cdf h]; ring
    · rw [intervalIntegral.integral_symm, ← cdf_sub_cdf h]; ring
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_phi.intervalIntegrable _ _)
    (continuous_phi.stronglyMeasurableAtFilter _ _) continuous_phi.continuousAt).const_add _

lemma integrable_sq_mul_phi : Integrable fun x : ℝ => x ^ 2 * φ x := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF, mul_comm] using h

lemma integral_sq_mul_phi : ∫ x, x ^ 2 * φ x = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    integral_gaussianReal_eq_integral_smul one_ne_zero] at h
  simpa [mul_comm] using h

lemma tendsto_mul_phi : Tendsto (fun x : ℝ => x * φ x) atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (√(2 * π))⁻¹ * (|x| * exp (-|x|)) * exp (1 / 2)) atBot (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_abs_atBot_atTop
    simpa [Function.comp_def] using (this.const_mul (√(2 * π))⁻¹).mul_const (exp (1 / 2))
  refine squeeze_zero_norm (fun x => ?_) h
  rw [phi_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _),
    abs_of_nonneg (inv_nonneg.2 (sqrt_nonneg (2 * π)))]
  have he : exp (-(x ^ 2 / 2)) ≤ exp (-|x|) * exp (1 / 2) := by
    rw [← exp_add, exp_le_exp, ← sq_abs]
    nlinarith [sq_nonneg (|x| - 1)]
  calc |x| * ((√(2 * π))⁻¹ * exp (-(x ^ 2 / 2)))
      ≤ |x| * ((√(2 * π))⁻¹ * (exp (-|x|) * exp (1 / 2))) := by gcongr
    _ = _ := by ring

lemma integral_Iic_sq_mul_phi (a : ℝ) : ∫ x in Iic a, x ^ 2 * φ x = Φ a - a * φ a := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := a) (m := 0)
    (f := fun x => Φ x - x * φ x) (f' := fun x => x ^ 2 * φ x)
    (fun x _ => by
      convert (hasDerivAt_cdf x).sub ((hasDerivAt_id' x).mul (hasDerivAt_phi x)) using 1
      ring) integrable_sq_mul_phi.integrableOn
    (by simpa using (tendsto_cdf_atBot (gaussianReal 0 1)).sub tendsto_mul_phi)
  rw [h, sub_zero]

/-! ### Always fitting against the average -/

/-- **The price of always fitting in closed form**: `ρ(h) = h²Φ(−h) + Φ(h) − hφ(h)`. -/
theorem rho_eq (h : ℝ) : rho h = h ^ 2 * Φ (-h) + Φ h - h * φ h := by
  have hI := integrable_sq_mul_phi
  have hφ : Integrable φ := integrable_gaussianPDFReal 0 1
  have hpt : ∀ z, φ z * (max (h + z) 0 - h) ^ 2
      = z ^ 2 * φ z + (Iic (-h)).indicator (fun z => h ^ 2 * φ z - z ^ 2 * φ z) z := by
    intro z
    by_cases hz : z ≤ -h
    · rw [indicator_of_mem (by exact hz), max_eq_right (by linarith)]; ring
    · rw [indicator_of_notMem (by exact hz), max_eq_left (by linarith)]; ring
  have hc : ∫ z in Iic (-h), φ z = Φ (-h) := by
    rw [Φ, cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => (phi_pos x).le)]
  have hφh : φ (-h) = φ h := by simp [phi_eq]
  rw [rho, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hJ : Integrable ((Iic (-h)).indicator fun z => h ^ 2 * φ z - z ^ 2 * φ z) :=
    ((hφ.const_mul (h ^ 2)).sub hI).indicator measurableSet_Iic
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add hI hJ, integral_indicator measurableSet_Iic,
    integral_sub (hφ.const_mul _).integrableOn hI.integrableOn, integral_const_mul, hc,
    integral_sq_mul_phi, integral_Iic_sq_mul_phi, hφh, cdf_gaussianReal_neg]
  ring

/-- **Theorem 5.1(b), first bound** (Katz 1961): always fitting never costs more than one unit,
the price of the untruncated estimate `ĥ`. -/
theorem rho_le_one {h : ℝ} (hh : 0 ≤ h) : rho h ≤ 1 := by
  have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_sq_mul_phi]
    simp only [smul_eq_mul, mul_comm]
  rw [rho, ← h2]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
    (memLp_id_gaussianReal 2).integrable_sq (ae_of_all _ fun z => ?_)
  simp only
  rcases le_total (h + z) 0 with hz | hz
  · rw [max_eq_right hz]; nlinarith
  · rw [max_eq_left hz]; exact le_of_eq (by ring)

/-- The excess of always fitting over the average: `ρ(h) − h² = (1 − h²)Φ(h) − hφ(h)`. -/
lemma rho_sub_sq (h : ℝ) : rho h - h ^ 2 = (1 - h ^ 2) * Φ h - h * φ h := by
  rw [rho_eq, cdf_gaussianReal_neg]; ring

/-- `(ρ(h) − h²)′ = −2hΦ(h)`. -/
lemma hasDerivAt_rho_sub_sq (h : ℝ) :
    HasDerivAt (fun h => rho h - h ^ 2) (-(2 * h * Φ h)) h := by
  rw [show (fun h => rho h - h ^ 2) = fun h => (1 - h ^ 2) * Φ h - h * φ h from funext rho_sub_sq]
  convert (((hasDerivAt_pow 2 h).const_sub 1).mul (hasDerivAt_cdf h)).sub
    ((hasDerivAt_id' h).mul (hasDerivAt_phi h)) using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

lemma cdf_pos {h : ℝ} (hh : 0 ≤ h) : 0 < Φ h := by
  have := (cdf (gaussianReal 0 1)).mono hh
  have h0 := cdf_zero
  linarith

/-- `ρ(h) − h²` is strictly decreasing for `h ≥ 0`. -/
lemma strictAntiOn_rho_sub_sq : StrictAntiOn (fun h => rho h - h ^ 2) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun x _ => (hasDerivAt_rho_sub_sq x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hx
  have := cdf_pos hx0.le
  rw [(hasDerivAt_rho_sub_sq x).deriv]
  exact neg_neg_of_pos (by positivity)

lemma rho_zero : rho 0 = 1 / 2 := by
  have h := rho_eq 0
  simpa [cdf_zero] using h

/-- **Theorem 5.1(b), second bound**: always fitting costs at most half a unit more than the
average, with equality at `h = 0` (`rho_zero`). -/
theorem rho_le_sq_add_half {h : ℝ} (hh : 0 ≤ h) : rho h ≤ h ^ 2 + 1 / 2 := by
  have := strictAntiOn_rho_sub_sq.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hh) hh
  simp only [rho_zero] at this
  linarith

/-! ### The threshold -/

/-- Taylor bound for the integral behind `Φ` and for `φ`: with `E` the first six terms of
`e^{−x²/2}`, `|e^{−x²/2} − E(x)| ≤ 4·10⁻⁶` for `0 ≤ x ≤ 0.84`. -/
lemma abs_exp_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.84) :
    |exp (-(x ^ 2 / 2)) - (1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48 + x ^ 8 / 384 - x ^ 10 / 3840)|
      ≤ 4e-6 := by
  have hu : x ^ 2 / 2 ≤ 0.3528 := by nlinarith
  have hu0 : 0 ≤ x ^ 2 / 2 := by positivity
  have habs : |-(x ^ 2 / 2)| = x ^ 2 / 2 := by rw [abs_neg, abs_of_nonneg hu0]
  have h := Real.exp_bound (x := -(x ^ 2 / 2)) (by rw [habs]; linarith) (n := 6) (by norm_num)
  rw [habs] at h
  have hp : (x ^ 2 / 2) ^ 6 ≤ 0.3528 ^ 6 := pow_le_pow_left₀ hu0 hu 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h hp ⊢
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · congr 1; ring
  · linarith

lemma abs_integral_exp_sub_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 0.84) :
    |(∫ x in (0 : ℝ)..h, exp (-(x ^ 2 / 2)))
        - (h - h ^ 3 / 6 + h ^ 5 / 40 - h ^ 7 / 336 + h ^ 9 / 3456 - h ^ 11 / 42240)| ≤ 4e-6 := by
  have hP : ∫ x in (0 : ℝ)..h,
        (1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48 + x ^ 8 / 384 - x ^ 10 / 3840)
      = h - h ^ 3 / 6 + h ^ 5 / 40 - h ^ 7 / 336 + h ^ 9 / 3456 - h ^ 11 / 42240 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun h => h - h ^ 3 / 6 + h ^ 5 / 40 - h ^ 7 / 336 + h ^ 9 / 3456 - h ^ 11 / 42240)
      (fun x _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp
    · convert (((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 336)).add
        ((hasDerivAt_pow 9 x).div_const 3456)).sub ((hasDerivAt_pow 11 x).div_const 42240) using 1
      norm_num
      ring
  rw [← hP, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := 4e-6)
    (f := fun x => exp (-(x ^ 2 / 2))
      - (1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 48 + x ^ 8 / 384 - x ^ 10 / 3840))
    (fun x hx => by
      rw [uIoc_of_le h0] at hx
      exact abs_exp_sub_le hx.1.le (hx.2.trans h1))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg h0] at this
  linarith

/-- `√(2π)(ρ(h) − h²) = (1 − h²)(√(2π)/2 + ∫₀ʰ e^{−x²/2}) − h e^{−h²/2}`. -/
lemma sqrt_mul_rho_sub_sq {h : ℝ} (h0 : 0 ≤ h) :
    √(2 * π) * (rho h - h ^ 2)
      = (1 - h ^ 2) * (√(2 * π) / 2 + ∫ x in (0 : ℝ)..h, exp (-(x ^ 2 / 2)))
        - h * exp (-(h ^ 2 / 2)) := by
  have hs : √(2 * π) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have hΦ : Φ h = 1 / 2 + (√(2 * π))⁻¹ * ∫ x in (0 : ℝ)..h, exp (-(x ^ 2 / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [← phi_eq]
    rw [← cdf_sub_cdf h0, cdf_zero]; ring
  rw [rho_sub_sq, hΦ, phi_eq]
  field_simp

lemma sqrt_two_pi_bounds : 2.506628 < √(2 * π) ∧ √(2 * π) < 2.506629 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num at h1 ⊢; linarith
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num at h2 ⊢; linarith

lemma sq_lt_rho : (0.8399 : ℝ) ^ 2 < rho 0.8399 := by
  have h := sqrt_mul_rho_sub_sq (h := 0.8399) (by norm_num)
  have e1 := abs_le.1 (abs_exp_sub_le (x := 0.8399) (by norm_num) (by norm_num))
  have e2 := abs_le.1 (abs_integral_exp_sub_le (h := 0.8399) (by norm_num) (by norm_num))
  obtain ⟨s1, s2⟩ := sqrt_two_pi_bounds
  have hs : 0 < √(2 * π) := by linarith
  have : 0 < √(2 * π) * (rho 0.8399 - 0.8399 ^ 2) := by
    rw [h]
    norm_num at e1 e2 s1 ⊢
    linarith [e1.1, e1.2, e2.1, e2.2]
  linarith [pos_of_mul_pos_right this hs.le]

lemma rho_lt_sq : rho 0.84 < (0.84 : ℝ) ^ 2 := by
  have h := sqrt_mul_rho_sub_sq (h := 0.84) (by norm_num)
  have e1 := abs_le.1 (abs_exp_sub_le (x := 0.84) (by norm_num) (by norm_num))
  have e2 := abs_le.1 (abs_integral_exp_sub_le (h := 0.84) (by norm_num) (by norm_num))
  obtain ⟨s1, s2⟩ := sqrt_two_pi_bounds
  have hs : 0 < √(2 * π) := by linarith
  have : √(2 * π) * (rho 0.84 - 0.84 ^ 2) < 0 := by
    rw [h]
    norm_num at e1 e2 s2 ⊢
    linarith [e1.1, e1.2, e2.1, e2.2]
  linarith [neg_of_mul_neg_right this hs.le]

/-- **The threshold of Theorem 4.1**: `ρ(h) = h²` has exactly one positive solution. -/
theorem existsUnique_rho_eq_sq : ∃! h : ℝ, 0 < h ∧ rho h = h ^ 2 := by
  have hcont : ContinuousOn (fun h => rho h - h ^ 2) (Icc 0.8399 0.84) :=
    fun x _ => (hasDerivAt_rho_sub_sq x).continuousAt.continuousWithinAt
  obtain ⟨h, hh, h0⟩ := intermediate_value_Icc' (by norm_num) hcont
    (show (0 : ℝ) ∈ _ from ⟨by linarith [rho_lt_sq], by linarith [sq_lt_rho]⟩)
  have hpos : 0 < h := lt_of_lt_of_le (by norm_num) hh.1
  refine ⟨h, ⟨hpos, by simp only at h0; linarith⟩, fun k hk => ?_⟩
  refine strictAntiOn_rho_sub_sq.injOn (mem_Ici.2 hk.1.le) (mem_Ici.2 hpos.le) ?_
  simp only at h0 ⊢
  linarith [hk.2]

/-- The threshold `h* = 0.8399…`: the positive solution of `ρ(h) = h²`. -/
noncomputable def hStar : ℝ := existsUnique_rho_eq_sq.choose

lemma hStar_pos : 0 < hStar := existsUnique_rho_eq_sq.choose_spec.1.1

lemma rho_hStar : rho hStar = hStar ^ 2 := existsUnique_rho_eq_sq.choose_spec.1.2

/-- **The limit ratio is below one iff `h > h*`** (Theorem 4.1, last sentence): for `h > 0` always
fitting is better than the average exactly above the threshold. -/
theorem rho_lt_sq_iff {h : ℝ} (hh : 0 ≤ h) : rho h < h ^ 2 ↔ hStar < h := by
  have := strictAntiOn_rho_sub_sq.lt_iff_gt (mem_Ici.2 hh) (mem_Ici.2 hStar_pos.le)
  simp only [rho_hStar, sub_self, sub_neg] at this
  exact this

/-- `0.8399 < h* < 0.84`. -/
theorem hStar_mem : hStar ∈ Ioo (0.8399 : ℝ) 0.84 := by
  refine ⟨?_, (rho_lt_sq_iff (by norm_num)).1 rho_lt_sq⟩
  by_contra hle
  rcases (not_lt.1 hle).lt_or_eq with hlt | heq
  · exact absurd ((rho_lt_sq_iff (by norm_num)).2 hlt) (not_lt.2 sq_lt_rho.le)
  · have := rho_hStar
    rw [heq] at this
    linarith [sq_lt_rho]

/-! ### Switching against always fitting -/

/-- `F(h) = ∫₀ᶜ x(2h − x) e^{hx − x²/2} dx`, which has the sign of `ρ_c(h) − ρ(h)`. -/
noncomputable def crossing (c h : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..c, x * (2 * h - x) * exp (h * x - x ^ 2 / 2)

/-- The error of switching at `c` is a measurable function of `ĥ`. -/
lemma measurable_rule (c h : ℝ) : Measurable fun y : ℝ => (if c < y then y else 0) - h :=
  (Measurable.ite measurableSet_Ioi measurable_id measurable_const).sub_const h

lemma integrable_rule_sq (c h : ℝ) :
    Integrable (fun y : ℝ => ((if c < y then y else 0) - h) ^ 2) (gaussianReal h 1) := by
  have hid : MemLp (fun x : ℝ => x) 2 (gaussianReal h 1) := memLp_id_gaussianReal 2
  refine MemLp.integrable_sq ((hid.abs.add (memLp_const |h|)).of_le
    (measurable_rule c h).aestronglyMeasurable (ae_of_all _ fun x => ?_))
  change |(if c < x then x else 0) - h| ≤ |(|x| + |h|)|
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |x| + |h|)]
  split_ifs
  · exact abs_sub x h
  · rw [zero_sub, abs_neg]; linarith [abs_nonneg x]

/-- The two rules differ only when `0 < ĥ ≤ c`:
`ρ_c(h) − ρ₀(h) = E[ĥ(2h − ĥ) 1{0 < ĥ ≤ c}]`, a positive factor times `F(h)`. -/
theorem risk_sub_risk_zero {c : ℝ} (hc : 0 ≤ c) (h : ℝ) :
    risk c h - risk 0 h = φ h * crossing c h := by
  rw [risk, risk, ← integral_sub (integrable_rule_sq c h) (integrable_rule_sq 0 h),
    integral_gaussianReal_eq_integral_smul one_ne_zero, crossing,
    intervalIntegral.integral_of_le hc, ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hd : gaussianPDFReal h 1 x = φ h * exp (h * x - x ^ 2 / 2) := by
    rw [phi_eq, mul_assoc, ← exp_add]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    congr 2
    ring
  simp only [smul_eq_mul, indicator_apply, mem_Ioc, hd]
  by_cases h0 : 0 < x
  · by_cases h1 : x ≤ c
    · simp only [h0, h1, not_lt.2 h1, and_self, ite_true, ite_false]; ring
    · simp only [h0, h1, not_le.1 h1, and_false, ite_true, ite_false]; ring
  · have h1 : ¬ c < x := fun h' => h0 (lt_of_le_of_lt hc h')
    simp only [h0, h1, false_and, ite_false]; ring

/-- `F'(h) = c² e^{hc − c²/2} + h ∫₀ᶜ x² e^{hx − x²/2} dx`. -/
lemma hasDerivAt_crossing (c h : ℝ) :
    HasDerivAt (crossing c) (c ^ 2 * exp (h * c - c ^ 2 / 2)
      + h * ∫ x in (0 : ℝ)..c, x ^ 2 * exp (h * x - x ^ 2 / 2)) h := by
  set F' : ℝ → ℝ → ℝ := fun h x =>
    (2 * x + 2 * h * x ^ 2 - x ^ 3) * exp (h * x - x ^ 2 / 2) with hF'
  have hcontF : Continuous fun p : ℝ × ℝ => F' p.1 p.2 := by simp only [hF']; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall h 1).prod (isCompact_uIcc (a := 0) (b := c))
    ).exists_bound_of_continuousOn hcontF.continuousOn
  have hD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := c) (x₀ := h) (s := Metric.closedBall h 1) (bound := fun _ => C)
    (F := fun h x => x * (2 * h - x) * exp (h * x - x ^ 2 / 2)) (F' := F')
    (Metric.closedBall_mem_nhds h one_pos)
    (Eventually.of_forall fun k => Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.aestronglyMeasurable (by simp only [hF']; fun_prop))
    (ae_of_all _ fun x hx k hk => hC (k, x) ⟨hk, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (ae_of_all _ fun x _ k _ => by
      have h1 : HasDerivAt (fun k : ℝ => x * (2 * k - x)) (x * 2) k := by
        simpa using (((hasDerivAt_id' k).const_mul 2).sub_const x).const_mul x
      have h2 : HasDerivAt (fun k : ℝ => k * x - x ^ 2 / 2) x k := by
        simpa using ((hasDerivAt_id' k).mul_const x).sub_const (x ^ 2 / 2)
      convert h1.mul h2.exp using 1
      simp only [hF']; ring)).2
  have hFTC : ∫ x in (0 : ℝ)..c, (2 * x + h * x ^ 2 - x ^ 3) * exp (h * x - x ^ 2 / 2)
      = c ^ 2 * exp (h * c - c ^ 2 / 2) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => x ^ 2 * exp (h * x - x ^ 2 / 2)) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp
    · have h2 : HasDerivAt (fun x : ℝ => h * x - x ^ 2 / 2) (h - x) x := by
        convert ((hasDerivAt_id' x).const_mul h).sub ((hasDerivAt_pow 2 x).div_const 2) using 1
        simp
      convert (hasDerivAt_pow 2 x).mul h2.exp using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
  have hval : ∫ x in (0 : ℝ)..c, F' h x = c ^ 2 * exp (h * c - c ^ 2 / 2)
      + h * ∫ x in (0 : ℝ)..c, x ^ 2 * exp (h * x - x ^ 2 / 2) := by
    rw [← hFTC, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hF']; ring
  rw [← hval]
  exact hD

/-- `F` is strictly increasing for `h ≥ 0`. -/
lemma strictMonoOn_crossing {c : ℝ} (hc : 0 < c) : StrictMonoOn (crossing c) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ => (hasDerivAt_crossing c x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hx
  have : 0 ≤ ∫ y in (0 : ℝ)..c, y ^ 2 * exp (x * y - y ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hc.le fun y _ => by positivity
  rw [(hasDerivAt_crossing c x).deriv]
  positivity

lemma crossing_zero_neg {c : ℝ} (hc : 0 < c) : crossing c 0 < 0 := by
  have h : 0 < ∫ x in (0 : ℝ)..c, x ^ 2 * exp (0 * x - x ^ 2 / 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun x hx => mul_pos (pow_pos hx.1 2) (exp_pos _)) hc
  have he : crossing c 0 = -∫ x in (0 : ℝ)..c, x ^ 2 * exp (0 * x - x ^ 2 / 2) := by
    rw [crossing, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  linarith

lemma crossing_half_pos {c : ℝ} (hc : 0 < c) : 0 < crossing c (c / 2) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun x hx => mul_pos (mul_pos hx.1 (by linarith [hx.2])) (exp_pos _)) hc

/-- **Theorem 5.1(c)** (Finding 129 (d)): for every cut-off `c > 0` there is exactly one `h_c`,
and `0 < h_c < c/2`, such that switching at `c` is better than always fitting for `0 ≤ h < h_c`
and worse for every `h > h_c`. So no cut-off dominates always fitting, and always fitting
dominates no cut-off. -/
theorem existsUnique_switch {c : ℝ} (hc : 0 < c) :
    ∃! hc' : ℝ, (0 < hc' ∧ hc' < c / 2) ∧ (∀ h, 0 ≤ h → h < hc' → risk c h < rho h) ∧
      ∀ h, hc' < h → rho h < risk c h := by
  have hcont : ContinuousOn (crossing c) (Icc 0 (c / 2)) :=
    fun x _ => (hasDerivAt_crossing c x).continuousAt.continuousWithinAt
  obtain ⟨k, hk, hk0⟩ := intermediate_value_Ioo (by positivity) hcont
    (show (0 : ℝ) ∈ _ from ⟨crossing_zero_neg hc, crossing_half_pos hc⟩)
  have hmono := strictMonoOn_crossing hc
  have hlow : ∀ h, 0 ≤ h → h < k → risk c h < rho h := fun h h0 hlt => by
    have h1 := hmono (mem_Ici.2 h0) (mem_Ici.2 hk.1.le) hlt
    have h2 := risk_sub_risk_zero hc.le h
    rw [risk_zero] at h2
    have := mul_neg_of_pos_of_neg (phi_pos h) (h1.trans_eq hk0)
    linarith
  have hhigh : ∀ h, k < h → rho h < risk c h := fun h hlt => by
    have h1 := hmono (mem_Ici.2 hk.1.le) (mem_Ici.2 (hk.1.trans hlt).le) hlt
    have h2 := risk_sub_risk_zero hc.le h
    rw [risk_zero] at h2
    have := mul_pos (phi_pos h) (hk0.symm.trans_lt h1)
    linarith
  refine ⟨k, ⟨⟨hk.1, hk.2⟩, hlow, hhigh⟩, ?_⟩
  rintro j ⟨⟨hj0, -⟩, hjl, hjh⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := hjh ((j + k) / 2) (by linarith)
    have h2 := hlow ((j + k) / 2) (by linarith [hk.1]) (by linarith)
    linarith
  · have h1 := hjl ((j + k) / 2) (by linarith [hk.1]) (by linarith)
    have h2 := hhigh ((j + k) / 2) (by linarith)
    linarith

end SwitchNormal
end Credibility
