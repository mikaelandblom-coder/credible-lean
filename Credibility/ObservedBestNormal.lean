import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.CDF

/-!
# The coverage of the blend's interval given the level, under normal noise (Finding 105)

**Optional distribution layer** (owner, 2026-11-15): this file assumes *normal noise*, so nothing
in the core depends on it.

A cohort's estimate is `x̄ ~ N(θ, D)` with a fixed level `θ`, the blend is `z x̄ + (1 − z)m` with
`z = τ²/(τ² + D)` and a fixed collective mean `m`, and `ξ = (θ − m)/τ`. Its error given the level
is `N(−(1 − z)(θ − m), z²D)`, while the usual interval `blend ± c√(zD)` is built from the error
averaged over the levels, `zD = (1 − z)τ²` (`Core.integral_sq_blend_given_level_ratio`). So the
interval covers the level with probability (`prob_abs_blend_sub_le`)

`Φ(c/√z − b) − Φ(−c/√z − b)`,  `b = √((1 − z)/z)·|ξ|`,

with `Φ` the standard normal distribution function. It falls as `|ξ|` grows: with `c = 1.96` it
is `95%` only on average over the levels, below it for an extreme cohort and above it for a
central one (study S159).
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace Credibility
namespace ObservedBestNormal

/-- The standard normal distribution function `Φ`. -/
noncomputable abbrev Φ : ℝ → ℝ := cdf (gaussianReal 0 1)

lemma gaussianReal_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)

/-- Symmetry of the standard normal: `Φ(−x) = 1 − Φ(x)`. -/
lemma cdf_gaussianReal_neg (x : ℝ) : Φ (-x) = 1 - Φ x := by
  have hmap : (gaussianReal 0 1).map (fun y : ℝ => -y) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have h1 : Φ (-x) = (gaussianReal 0 1).real (Ici x) := by
    rw [Φ, cdf_eq_real]
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext y; simp
  have h2 : (gaussianReal 0 1).real (Ici x) = (gaussianReal 0 1).real (Ioi x) :=
    measureReal_congr (Ioi_ae_eq_Ici' (gaussianReal_singleton x)).symm
  rw [h1, h2, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, Φ, cdf_eq_real]

/-- `P(a ≤ Y ≤ b) = Φ(b) − Φ(a)` for a standard normal `Y` and `a ≤ b`. -/
lemma measureReal_Icc {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Icc a b) = Φ b - Φ a := by
  have h : (gaussianReal 0 1).real (Icc a b) = (gaussianReal 0 1).real (Ioc a b) :=
    measureReal_congr (Ioc_ae_eq_Icc' (gaussianReal_singleton a)).symm
  rw [h, Measure.real, ← measure_cdf (gaussianReal 0 1), StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 ((cdf _).mono hab))]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Finding 105, coverage under normal noise.** For `x̄ ~ N(θ, D)` with `D > 0`, `τ > 0`,
`z = τ²/(τ² + D)`, a fixed `m`, `ξ = (θ − m)/τ`, `b = √((1 − z)/z)·|ξ|` and a critical value
`c ≥ 0`, the interval `z x̄ + (1 − z)m ± c√(zD)` covers `θ` with probability
`Φ(c/√z − b) − Φ(−c/√z − b)`. With `c = 1.96` this is `95%` only at `b` near its average. -/
theorem prob_abs_blend_sub_le {xbar : Ω → ℝ} {θ τ c : ℝ} {D : ℝ≥0}
    (hX : HasLaw xbar (gaussianReal θ D) P) (hD : D ≠ 0) (hτ : 0 < τ) (hc : 0 ≤ c) (m : ℝ) :
    P.real {ω | |τ ^ 2 / (τ ^ 2 + D) * xbar ω + (1 - τ ^ 2 / (τ ^ 2 + D)) * m - θ|
        ≤ c * √(τ ^ 2 / (τ ^ 2 + D) * D)}
      = Φ (c / √(τ ^ 2 / (τ ^ 2 + D))
            - √((1 - τ ^ 2 / (τ ^ 2 + D)) / (τ ^ 2 / (τ ^ 2 + D))) * |(θ - m) / τ|)
        - Φ (-c / √(τ ^ 2 / (τ ^ 2 + D))
            - √((1 - τ ^ 2 / (τ ^ 2 + D)) / (τ ^ 2 / (τ ^ 2 + D))) * |(θ - m) / τ|) := by
  set q : ℝ := √(D : ℝ) with hq_def
  have hDpos : (0 : ℝ) < D := by positivity
  have hq : 0 < q := Real.sqrt_pos.2 hDpos
  have hqq : q ^ 2 = D := Real.sq_sqrt hDpos.le
  set z : ℝ := τ ^ 2 / (τ ^ 2 + D) with hz_def
  have hS : 0 < τ ^ 2 + (D : ℝ) := by positivity
  have hz : 0 < z := by positivity
  -- the standardised estimate `Y = (x̄ − θ)/√D` is standard normal
  have hY : HasLaw (fun ω => (xbar ω - θ) / q) (gaussianReal 0 1) P := by
    have h := gaussianReal_div_const (gaussianReal_sub_const hX θ) q
    convert h using 2
    · simp
    · ext
      simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_mk]
      rw [hqq, div_self hDpos.ne']
  -- the bounds of `Y`, with `k = q(θ − m)/τ²` and `a = c/√z`
  set k : ℝ := q * (θ - m) / τ ^ 2 with hk_def
  set a : ℝ := c / √z with ha_def
  have hsz : 0 < √z := Real.sqrt_pos.2 hz
  have hsz2 : √z ^ 2 = z := Real.sq_sqrt hz.le
  have hs : 0 < z * q := mul_pos hz hq
  have hr : c * √(z * D) = z * q * a := by
    rw [Real.sqrt_mul hz.le, ha_def, ← hq_def]
    field_simp
    rw [hsz2]
  have hd : (1 - z) * (θ - m) = z * q * k := by
    rw [hz_def, hk_def]
    field_simp
    rw [hqq]
    ring
  have hset : {ω | |z * xbar ω + (1 - z) * m - θ| ≤ c * √(z * D)}
      = {ω | (fun ω => (xbar ω - θ) / q) ω ∈ Icc (k - a) (k + a)} := by
    ext ω
    have he : z * xbar ω + (1 - z) * m - θ = z * q * ((xbar ω - θ) / q - k) := by
      rw [mul_sub, ← hd]
      field_simp
      ring
    simp only [mem_ofPred_eq, mem_Icc, he, hr, abs_mul, abs_of_pos hs]
    rw [mul_le_mul_iff_right₀ hs, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have ha : 0 ≤ a := div_nonneg hc hsz.le
  rw [hset, hY.measureReal_eq (p := fun x => x ∈ Icc (k - a) (k + a)) measurableSet_Icc,
    show {x : ℝ | x ∈ Icc (k - a) (k + a)} = Icc (k - a) (k + a) from rfl,
    measureReal_Icc (by linarith)]
  -- `b = q|θ − m|/τ² = |k|`
  have hb : √((1 - z) / z) * |(θ - m) / τ| = |k| := by
    have h1 : (1 - z) / z = (q / τ) ^ 2 := by
      rw [hz_def]; field_simp; rw [hqq]; ring
    rw [h1, Real.sqrt_sq (div_pos hq hτ).le, abs_div, abs_of_pos hτ, hk_def, abs_div,
      abs_mul, abs_of_pos hq, abs_of_pos (by positivity : (0 : ℝ) < τ ^ 2)]
    field_simp
  rw [hb, neg_div, ← ha_def]
  rcases le_or_gt 0 k with hk0 | hk0
  · rw [abs_of_nonneg hk0]
    have e1 := cdf_gaussianReal_neg (a + k)
    have e2 := cdf_gaussianReal_neg (k - a)
    rw [show -(a + k) = -a - k by ring] at e1
    rw [show -(k - a) = a - k by ring] at e2
    rw [e1, e2]; ring_nf
  · rw [abs_of_neg hk0, sub_neg_eq_add, sub_neg_eq_add]
    ring_nf

end ObservedBestNormal
end Credibility
