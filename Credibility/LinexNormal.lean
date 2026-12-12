import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.HasLaw

/-!
# The LINEX premium of the blend, given the level and on average, under normal noise (Finding 106)

**Optional distribution layer** (owner, 2026-11-15): this file assumes *normal noise* (and, for the
average over levels, *normal levels*), so nothing in the core depends on it.

A cohort's estimate is `x̄ ~ N(θ, D)` with a fixed level `θ`. A linear premium is
`w x̄ + (1 − w)m + ℓ`: any weight `w` (the credibility weight is `z = τ²/(τ² + D)`), a fixed
collective mean `m` and a loading `ℓ`. The shortfall `θ − premium` is priced by the LINEX loss
`linex a e = exp(a e) − a e − 1` (`a > 0`: underpricing costs exponentially, overpricing linearly).

* **Given the level** (`integral_linex_given_level`): the shortfall is
  `N((1 − w)(θ − m) − ℓ, w²D)`, so the expected loss is
  `a²w²D/2 + linex 1 (a(ℓ* − ℓ))`, `ℓ* = (1 − w)(θ − m) + a w²D/2`: the loading that is best
  for this cohort is its own bias plus `a/2` times the error variance given the level
  (`linex_given_level_le`). It needs `θ`, so no premium can use it.
* **Averaged over levels `θ ~ N(m, τ²)`** (`integral_linex_average`): the shortfall has variance
  `V(w) = (1 − w)²τ² + w²D`, which is smallest, `zD`, at `w = z`; the best linear premium is the
  blend with the loading `a zD/2`, `a/2` times the average MSE (`linex_average_le`).
* **The cost of the average-case loading at a given level** (`linex_excess_average_loading`):
  using `a zD/2` instead of `ℓ*` costs `linex 1 (a(1 − z)(θ − m − a zD/2))`, zero at
  `θ = m + a zD/2` and growing exponentially in `θ − m` for an upper cohort.

So the average-case premium is optimal among linear premiums *on average over levels*, and a
loading that grows with `x̄ − m` only moves the expected loss from the upper cohorts to the rest
(study S160).
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Credibility
namespace LinexNormal

/-- The LINEX loss `exp(a e) − a e − 1` of a shortfall `e` (Varian 1975, Zellner 1986). -/
noncomputable def linex (a e : ℝ) : ℝ := exp (a * e) - a * e - 1

lemma linex_nonneg (a e : ℝ) : 0 ≤ linex a e := by
  have := add_one_le_exp (a * e)
  unfold linex; linarith

lemma linex_pos {a e : ℝ} (h : a * e ≠ 0) : 0 < linex a e := by
  have := add_one_lt_exp h
  unfold linex; linarith

/-- `∫ exp(b x + c) − d x − e` against `N(μ, v)`: the mgf and the mean. -/
lemma integral_exp_affine_gaussianReal (μ : ℝ) (v : ℝ≥0) (b c d e : ℝ) :
    ∫ x, (exp (b * x + c) - d * x - e) ∂gaussianReal μ v
      = exp (b * μ + c + v * b ^ 2 / 2) - d * μ - e := by
  have h1 : Integrable (fun x => exp (b * x + c)) (gaussianReal μ v) := by
    have := (integrable_exp_mul_gaussianReal (μ := μ) (v := v) b).mul_const (exp c)
    simpa [← exp_add] using this
  have h2 : Integrable (fun x => d * x) (gaussianReal μ v) :=
    (IsGaussian.integrable_id (μ := gaussianReal μ v)).const_mul d
  have hm : ∫ x, exp (b * x) ∂gaussianReal μ v = exp (μ * b + v * b ^ 2 / 2) := by
    have := congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := v)) b
    simpa [mgf, mul_comm] using this
  rw [integral_sub (f := fun x => exp (b * x + c) - d * x) (h1.sub h2) (integrable_const e), integral_sub h1 h2, integral_const_mul,
    integral_id_gaussianReal]
  simp only [exp_add, integral_mul_const, hm, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring_nf

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Finding 106, given the level.** For `x̄ ~ N(θ, D)`, any weight `w`, collective mean `m`,
loading `ℓ` and `a`, the expected LINEX loss of the premium `w x̄ + (1 − w)m + ℓ` is
`a²w²D/2 + linex 1 (a(ℓ* − ℓ))` with `ℓ* = (1 − w)(θ − m) + a w²D/2`. -/
theorem integral_linex_given_level {xbar : Ω → ℝ} {θ : ℝ} {D : ℝ≥0}
    (hX : HasLaw xbar (gaussianReal θ D) P) (a w m ℓ : ℝ) :
    ∫ ω, linex a (θ - (w * xbar ω + (1 - w) * m + ℓ)) ∂P
      = a ^ 2 * (w ^ 2 * D) / 2
        + linex 1 (a * ((1 - w) * (θ - m) + a * (w ^ 2 * D) / 2 - ℓ)) := by
  have hf : (fun x => linex a (θ - (w * x + (1 - w) * m + ℓ)))
      = fun x => exp ((-(a * w)) * x + a * (θ - (1 - w) * m - ℓ)) - (-(a * w)) * x
          - (a * (θ - (1 - w) * m - ℓ) + 1) := by
    ext x; unfold linex; ring_nf
  have h := hX.integral_comp (f := fun x => linex a (θ - (w * x + (1 - w) * m + ℓ)))
    (by unfold linex; fun_prop)
  simp only [Function.comp_def] at h
  rw [h, hf, integral_exp_affine_gaussianReal]
  unfold linex
  ring_nf

/-- **Finding 106, the optimal loading given the level.** `ℓ* = (1 − w)(θ − m) + a w²D/2`
minimizes the expected LINEX loss given the level, with minimum `a²w²D/2`; for `a ≠ 0` every
other loading is strictly worse. -/
theorem linex_given_level_le {xbar : Ω → ℝ} {θ : ℝ} {D : ℝ≥0}
    (hX : HasLaw xbar (gaussianReal θ D) P) (a w m ℓ : ℝ) :
    ∫ ω, linex a (θ - (w * xbar ω + (1 - w) * m
        + ((1 - w) * (θ - m) + a * (w ^ 2 * D) / 2))) ∂P = a ^ 2 * (w ^ 2 * D) / 2
    ∧ (a ^ 2 * (w ^ 2 * D) / 2 ≤ ∫ ω, linex a (θ - (w * xbar ω + (1 - w) * m + ℓ)) ∂P)
    ∧ (a ≠ 0 → ℓ ≠ (1 - w) * (θ - m) + a * (w ^ 2 * D) / 2 →
        a ^ 2 * (w ^ 2 * D) / 2 < ∫ ω, linex a (θ - (w * xbar ω + (1 - w) * m + ℓ)) ∂P) := by
  refine ⟨?_, ?_, fun ha hℓ => ?_⟩
  · rw [integral_linex_given_level hX]
    simp [linex]
  · rw [integral_linex_given_level hX]
    linarith [linex_nonneg 1 (a * ((1 - w) * (θ - m) + a * (w ^ 2 * D) / 2 - ℓ))]
  · rw [integral_linex_given_level hX]
    have : 1 * (a * ((1 - w) * (θ - m) + a * (w ^ 2 * D) / 2 - ℓ)) ≠ 0 := by
      rw [one_mul]; exact mul_ne_zero ha (sub_ne_zero.2 (Ne.symm hℓ))
    linarith [linex_pos this]

/-- **Finding 106, averaged over levels.** The expected LINEX loss given the level
(`integral_linex_given_level`), averaged over levels `θ ~ N(m, τ²)`, is
`a²V/2 + linex 1 (a(aV/2 − ℓ))` with `V = (1 − w)²τ² + w²D`. -/
theorem integral_linex_average (D τ2 : ℝ≥0) (a w m ℓ : ℝ) :
    ∫ θ, (a ^ 2 * (w ^ 2 * D) / 2
        + linex 1 (a * ((1 - w) * (θ - m) + a * (w ^ 2 * D) / 2 - ℓ))) ∂gaussianReal m τ2
      = a ^ 2 * ((1 - w) ^ 2 * τ2 + w ^ 2 * D) / 2
        + linex 1 (a * (a * ((1 - w) ^ 2 * τ2 + w ^ 2 * D) / 2 - ℓ)) := by
  have hf : (fun θ => a ^ 2 * (w ^ 2 * D) / 2
        + linex 1 (a * ((1 - w) * (θ - m) + a * (w ^ 2 * D) / 2 - ℓ)))
      = fun θ => exp ((a * (1 - w)) * θ + a * (-(1 - w) * m + a * (w ^ 2 * D) / 2 - ℓ))
          - (a * (1 - w)) * θ
          - (a * (-(1 - w) * m + a * (w ^ 2 * D) / 2 - ℓ) + 1 - a ^ 2 * (w ^ 2 * D) / 2) := by
    ext θ; unfold linex; ring_nf
  rw [hf, integral_exp_affine_gaussianReal]
  unfold linex
  ring_nf

/-- **Finding 106, the best linear premium on average.** With `τ² + D > 0` and
`z = τ²/(τ² + D)`, the blend with the loading `a zD/2` attains the average LINEX loss `a² zD/2`,
and no weight `w` and loading `ℓ` do better: the credibility weight and `a/2` times the average
MSE are the Bayes choice among linear premiums. -/
theorem linex_average_le (D τ2 : ℝ≥0) (hS : (0 : ℝ) < τ2 + D) (a w m ℓ : ℝ) :
    let z : ℝ := τ2 / (τ2 + D)
    ∫ θ, (a ^ 2 * (z ^ 2 * D) / 2
        + linex 1 (a * ((1 - z) * (θ - m) + a * (z ^ 2 * D) / 2 - a * (z * D) / 2)))
        ∂gaussianReal m τ2 = a ^ 2 * (z * D) / 2
    ∧ a ^ 2 * (z * D) / 2 ≤ ∫ θ, (a ^ 2 * (w ^ 2 * D) / 2
        + linex 1 (a * ((1 - w) * (θ - m) + a * (w ^ 2 * D) / 2 - ℓ))) ∂gaussianReal m τ2 := by
  intro z
  -- `V(w) − zD = (τ² + D)(w − z)²`
  have hV : ∀ w : ℝ, (1 - w) ^ 2 * τ2 + w ^ 2 * D = z * D + (τ2 + D) * (w - z) ^ 2 := by
    intro w
    simp only [z]
    field_simp
    ring
  have hVz : (1 - z) ^ 2 * τ2 + z ^ 2 * D = z * D := by
    rw [hV z]; ring
  refine ⟨?_, ?_⟩
  · rw [integral_linex_average, hVz]
    simp [linex]
  · rw [integral_linex_average, hV w]
    have h1 := linex_nonneg 1 (a * (a * (z * D + (τ2 + D) * (w - z) ^ 2) / 2 - ℓ))
    have h2 : 0 ≤ a ^ 2 * ((τ2 + D) * (w - z) ^ 2) := by positivity
    nlinarith

/-- **Finding 106, the cost of the average-case loading at a given level.** For the blend
(`w = z`), using the average-case loading `a zD/2` instead of the best loading for the level
`ℓ*` raises the expected LINEX loss given the level by `linex 1 (a(1 − z)(θ − m − a zD/2))`. -/
theorem linex_excess_average_loading {xbar : Ω → ℝ} {θ : ℝ} {D : ℝ≥0}
    (hX : HasLaw xbar (gaussianReal θ D) P) (a z m : ℝ) :
    ∫ ω, linex a (θ - (z * xbar ω + (1 - z) * m + a * (z * D) / 2)) ∂P
      - ∫ ω, linex a (θ - (z * xbar ω + (1 - z) * m
          + ((1 - z) * (θ - m) + a * (z ^ 2 * D) / 2))) ∂P
      = linex 1 (a * (1 - z) * (θ - m - a * (z * D) / 2)) := by
  rw [integral_linex_given_level hX, integral_linex_given_level hX]
  have h : a * ((1 - z) * (θ - m) + a * (z ^ 2 * D) / 2 - a * (z * D) / 2)
      = a * (1 - z) * (θ - m - a * (z * D) / 2) := by ring
  rw [h]
  simp [linex]

end LinexNormal
end Credibility
