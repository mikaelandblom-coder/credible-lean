import Credibility.Distribution.VarianceFunction
/-!
# A multiplicative tariff as a change of units, under a power variance function (distribution layer; external review, lead 1)

A tariff (a GLM, usually log link) gives each cell an expected value `m > 0`; the entity's own
level enters as a multiplicative random effect `U` with `E[X | U] = m U`, and the variance
function `V(μ) = μᵖ` with dispersion `φ/w` gives `Var(X | U) = φ (mU)ᵖ / w` (Tweedie: Poisson
`p = 1`, compound Poisson `1 < p < 2`, gamma `p = 2`). Then the **ratio** `R = X/m` (actual to
expected) is an additive cell for the level `U`:

* `integral_ratio`: `E R = E U`;
* `covariance_ratio_level`: `cov(R, U) = Var U`;
* `variance_ratio`: `Var R = Var U + σ²/w̃` with `σ² = φ E[Uᵖ]` and effective volume
  `w̃ = w m^(2 − p)`.

So `R = U + noise`, the noise uncorrelated with the level and with variance `σ²/w̃`: a
Bühlmann–Straub cell with volume `w̃`, and everything in the core (with correlated noise across
cohorts too) applies to the ratios. This is Ohlsson & Johansson (2006, ASTIN Bull. 36, eqs.
3.5–3.8; `studies/literature.md` §10al): their credibility factor `Σw̃/(Σw̃ + σ²/τ²)`, `τ² = Var U`.
Only conditional means and variances are assumed, not a distribution; the levels' law is any
`μ` and, given them, the cell has any law `κ a` with those two moments.
-/

open MeasureTheory ProbabilityTheory

namespace Credibility.RatioUnits

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
  [IsProbabilityMeasure μ] {κ : Kernel α β} [IsMarkovKernel κ]

/-- **The ratio's mean is the level's**: `E[X/m] = E U` when `E[X | U] = mU`. -/
theorem integral_ratio (u : α → ℝ) (f : α × β → ℝ) {m : ℝ} (hm : m ≠ 0)
    (hf : Integrable f (μ ⊗ₘ κ)) (hmean : ∀ a, ∫ b, f (a, b) ∂κ a = m * u a) :
    ∫ x, f x / m ∂(μ ⊗ₘ κ) = ∫ a, u a ∂μ := by
  rw [integral_div, Measure.integral_compProd hf]
  simp only [hmean, integral_const_mul]
  field_simp

/-- **The ratio covaries with the level as the level itself**: `cov(X/m, U) = Var U`. -/
theorem covariance_ratio_level (u : α → ℝ) (f : α × β → ℝ) {m : ℝ} (hm : m ≠ 0)
    (hu : MemLp u 2 μ) (hf : MemLp f 2 (μ ⊗ₘ κ))
    (hmean : ∀ a, ∫ b, f (a, b) ∂κ a = m * u a) :
    cov[fun x => f x / m, fun x => u x.1; μ ⊗ₘ κ] = variance u μ := by
  have hu' : MemLp (fun x : α × β => u x.1) 2 (μ ⊗ₘ κ) :=
    hu.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd μ κ⟩
  have hfm : MemLp (fun x => f x / m) 2 (μ ⊗ₘ κ) := by
    have : (fun x => f x / m) = fun x => m⁻¹ * f x := by funext x; ring
    rw [this]; exact hf.const_mul _
  rw [covariance_eq_sub hfm hu', variance_eq_sub hu]
  simp only [Pi.mul_apply, Pi.pow_apply]
  have hprod : Integrable (fun x : α × β => f x * u x.1) (μ ⊗ₘ κ) := hf.integrable_mul hu'
  have e1 : ∫ x, f x / m * u x.1 ∂(μ ⊗ₘ κ) = ∫ a, u a ^ 2 ∂μ := by
    simp only [div_mul_eq_mul_div]
    rw [integral_div, Measure.integral_compProd hprod]
    simp only [integral_mul_const, hmean]
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => by
      field_simp)
  have e2 : ∫ x, f x / m ∂(μ ⊗ₘ κ) = ∫ a, u a ∂μ :=
    integral_ratio u f hm (hf.integrable one_le_two) hmean
  have e3 : ∫ x, u x.1 ∂(μ ⊗ₘ κ) = ∫ a, u a ∂μ := by
    rw [Measure.integral_compProd (hu'.integrable one_le_two)]
    simp
  rw [e1, e2, e3]
  ring

/-- **The ratio's variance: a cell with effective volume `w m^(2 − p)`.** If
`E[X | U] = mU` and `Var(X | U) = φ(mU)ᵖ/w` (`m > 0`, `U ≥ 0`), then
`Var(X/m) = Var U + φ m^(p − 2) E[Uᵖ] / w = Var U + σ²/w̃`, `σ² = φE[Uᵖ]`, `w̃ = w m^(2 − p)`. -/
theorem variance_ratio (u : α → ℝ) (f : α × β → ℝ) {m w φ p : ℝ} (hm : 0 < m)
    (hu0 : ∀ a, 0 ≤ u a) (hf : MemLp f 2 (μ ⊗ₘ κ))
    (hsec : ∀ a, MemLp (fun b => f (a, b)) 2 (κ a))
    (hmean : ∀ a, ∫ b, f (a, b) ∂κ a = m * u a)
    (hvar : ∀ a, variance (fun b => f (a, b)) (κ a) = φ * (m * u a) ^ p / w) :
    variance (fun x => f x / m) (μ ⊗ₘ κ)
      = variance u μ + φ * m ^ (p - 2) / w * ∫ a, u a ^ p ∂μ := by
  have h := VarianceFunction.variance_compProd hf hsec
  simp only [hvar, hmean, variance_const_mul] at h
  have hdiv : (fun x => f x / m) = fun x => m⁻¹ * f x := by funext x; ring
  have hint : ∫ a, φ * (m * u a) ^ p / w ∂μ = φ * m ^ p / w * ∫ a, u a ^ p ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => by
      simp only [Real.mul_rpow hm.le (hu0 a)]; ring)
  have hp : m ^ (p - 2) = m ^ p / m ^ 2 := by
    rw [Real.rpow_sub hm, Real.rpow_two]
  rw [hdiv, variance_const_mul, h, hint, hp]
  field_simp
  ring

end Credibility.RatioUnits
