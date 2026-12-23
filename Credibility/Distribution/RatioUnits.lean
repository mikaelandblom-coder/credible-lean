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
  `w̃ = w m^(2 − p)`;
* `covariance_ratio`, `covariance_ratio_powerVariance`: two cells correlated `ρ` given their
  levels have `cov(R, R') = cov(U, U') + ρφE[(UU')^(p/2)]/√(w̃w̃')` (Finding 140): the table of the
  core, with `ρ` multiplied by `E[(UU')^(p/2)]/E[Uᵖ]`, at most one for levels of one law
  (`sq_integral_rpow_mul_le`).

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

/-- **Two cells' ratios** (Finding 140): with levels `u`, `v` (any joint law) and conditional
covariance `c a` of the two cells given the levels,
`cov(X/m, X'/m') = cov(U, U') + E[c]/(m m')`. -/
theorem covariance_ratio (u v : α → ℝ) (f g : α × β → ℝ) {m m' : ℝ} (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hf : MemLp f 2 (μ ⊗ₘ κ)) (hg : MemLp g 2 (μ ⊗ₘ κ))
    (hsf : ∀ a, MemLp (fun b => f (a, b)) 2 (κ a)) (hsg : ∀ a, MemLp (fun b => g (a, b)) 2 (κ a))
    (hmf : ∀ a, ∫ b, f (a, b) ∂κ a = m * u a) (hmg : ∀ a, ∫ b, g (a, b) ∂κ a = m' * v a) :
    cov[fun x => f x / m, fun x => g x / m'; μ ⊗ₘ κ]
      = cov[u, v; μ]
        + (∫ a, cov[fun b => f (a, b), fun b => g (a, b); κ a] ∂μ) / (m * m') := by
  have h := VarianceFunction.covariance_compProd hf hg hsf hsg
  simp only [hmf, hmg, covariance_const_mul_left, covariance_const_mul_right] at h
  simp only [div_eq_inv_mul, covariance_const_mul_left, covariance_const_mul_right, h]
  field_simp
  ring

/-- **Correlated noise carries over to the ratios, with one constant** (Finding 140): if given the
levels the two cells have power variances `φ(mU)ᵖ/w`, `φ(m'U')ᵖ/w'` and correlation `ρ`, then
`cov(X/m, X'/m') = cov(U, U') + ρ φ E[(UU')^(p/2)] / √(w̃ w̃')`, `w̃ = w m^(2 − p)`. -/
theorem covariance_ratio_powerVariance (u v : α → ℝ) (f g : α × β → ℝ) {m m' w w' φ p ρ : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (hw : 0 < w) (hw' : 0 < w') (hφ : 0 ≤ φ)
    (hu0 : ∀ a, 0 ≤ u a) (hv0 : ∀ a, 0 ≤ v a)
    (hf : MemLp f 2 (μ ⊗ₘ κ)) (hg : MemLp g 2 (μ ⊗ₘ κ))
    (hsf : ∀ a, MemLp (fun b => f (a, b)) 2 (κ a)) (hsg : ∀ a, MemLp (fun b => g (a, b)) 2 (κ a))
    (hmf : ∀ a, ∫ b, f (a, b) ∂κ a = m * u a) (hmg : ∀ a, ∫ b, g (a, b) ∂κ a = m' * v a)
    (hc : ∀ a, cov[fun b => f (a, b), fun b => g (a, b); κ a]
      = ρ * √(φ * (m * u a) ^ p / w) * √(φ * (m' * v a) ^ p / w')) :
    cov[fun x => f x / m, fun x => g x / m'; μ ⊗ₘ κ]
      = cov[u, v; μ] + ρ * φ * (∫ a, (u a * v a) ^ (p / 2) ∂μ)
          / √((w * m ^ (2 - p)) * (w' * m' ^ (2 - p))) := by
  have hroot : ∀ {m w x : ℝ}, 0 < m → 0 < w → 0 ≤ x →
      √(φ * (m * x) ^ p / w) = √φ * x ^ (p / 2) * (m / √(w * m ^ (2 - p))) := by
    intro m w x hm hw hx
    have h1 : 0 < m ^ (2 - p) := Real.rpow_pos_of_pos hm _
    have h2 : m ^ p = m ^ 2 / m ^ (2 - p) := by
      rw [eq_div_iff h1.ne', ← Real.rpow_add hm]; norm_num
    have h3 : x ^ p = (x ^ (p / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    have e : φ * (m * x) ^ p / w = φ * (x ^ (p / 2)) ^ 2 * (m ^ 2 / (w * m ^ (2 - p))) := by
      rw [Real.mul_rpow hm.le hx, h2, h3]; field_simp
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul hφ,
      Real.sqrt_sq (Real.rpow_nonneg hx _), Real.sqrt_div (by positivity), Real.sqrt_sq hm.le]
  rw [covariance_ratio u v f g hm.ne' hm'.ne' hf hg hsf hsg hmf hmg]
  congr 1
  have h : ∀ a, cov[fun b => f (a, b), fun b => g (a, b); κ a]
      = ρ * φ * (m * m' / (√(w * m ^ (2 - p)) * √(w' * m' ^ (2 - p))))
        * (u a * v a) ^ (p / 2) := fun a => by
    rw [hc, hroot hm hw (hu0 a), hroot hm' hw' (hv0 a), Real.mul_rpow (hu0 a) (hv0 a)]
    linear_combination ρ * (u a ^ (p / 2) * v a ^ (p / 2)
      * (m / √(w * m ^ (2 - p))) * (m' / √(w' * m' ^ (2 - p)))) * Real.mul_self_sqrt hφ
  have h1 : 0 < w * m ^ (2 - p) := mul_pos hw (Real.rpow_pos_of_pos hm _)
  have h2 : 0 < w' * m' ^ (2 - p) := mul_pos hw' (Real.rpow_pos_of_pos hm' _)
  simp only [h]
  rw [integral_const_mul, Real.sqrt_mul h1.le]
  have := Real.sqrt_pos.2 h1
  have := Real.sqrt_pos.2 h2
  field_simp

omit [IsProbabilityMeasure μ] in
/-- **The noise correlation of the ratios is at most `|ρ|`** (Finding 140):
`E[(UU')^(p/2)]² ≤ E[Uᵖ] E[U'ᵖ]`. Equal when both cells have the same level; for two independent
levels of one law the ratios' correlation is `ρ E[U^(p/2)]²/E[Uᵖ]`, smaller. -/
theorem sq_integral_rpow_mul_le (u v : α → ℝ) {p : ℝ} (hu0 : ∀ a, 0 ≤ u a) (hv0 : ∀ a, 0 ≤ v a)
    (hu : MemLp (fun a => u a ^ (p / 2)) 2 μ) (hv : MemLp (fun a => v a ^ (p / 2)) 2 μ) :
    (∫ a, (u a * v a) ^ (p / 2) ∂μ) ^ 2 ≤ (∫ a, u a ^ p ∂μ) * ∫ a, v a ^ p ∂μ := by
  have hsq : ∀ {x : ℝ}, 0 ≤ x → (x ^ (p / 2)) ^ (2 : ℝ) = x ^ p := fun hx => by
    rw [← Real.rpow_mul hx]; norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun a => Real.rpow_nonneg (hu0 a) (p / 2))
    (Filter.Eventually.of_forall fun a => Real.rpow_nonneg (hv0 a) (p / 2))
    (by simpa using hu) (by simpa using hv)
  simp only [hsq (hu0 _), hsq (hv0 _), ← Real.mul_rpow (hu0 _) (hv0 _)] at h
  have hU : 0 ≤ ∫ a, u a ^ p ∂μ := integral_nonneg fun a => Real.rpow_nonneg (hu0 a) _
  have hV : 0 ≤ ∫ a, v a ^ p ∂μ := integral_nonneg fun a => Real.rpow_nonneg (hv0 a) _
  have h0 : 0 ≤ ∫ a, (u a * v a) ^ (p / 2) ∂μ :=
    integral_nonneg fun a => Real.rpow_nonneg (mul_nonneg (hu0 a) (hv0 a)) _
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  calc _ ≤ (√(∫ a, u a ^ p ∂μ) * √(∫ a, v a ^ p ∂μ)) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV]

end Credibility.RatioUnits
