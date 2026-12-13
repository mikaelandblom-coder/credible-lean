import Credibility.Distribution.LinexMgf
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The Bayes LINEX premium with gamma levels and Poisson-type noise (Finding 107 (b))

**Optional distribution layer** (owner, 2026-11-15): this file assumes a *gamma* level law and
*(over-dispersed) Poisson* noise, so nothing in the core depends on it.

A cohort's level `θ` is gamma with mean `μ` and variance `τ²` (shape `μ²/τ²`, rate `μ/τ²`), and
its count `n = W x̄/φ` is Poisson with mean `Wθ/φ` given `θ` (volume `W`, dispersion `φ`), so
`D = E Var(x̄ | θ) = φμ/W` and `z = τ²/(τ² + D)`.

* **Gamma moment generating function** (`integral_exp_mul_gammaMeasure`):
  `∫ e^{aθ} dGamma(α, B) = (1 − a/B)^{−α}` for `a < B`; the mean is `α/B`
  (`integral_id_gammaMeasure`).
* **LINEX premium of a gamma law** (`linex_premium_gammaMeasure`):
  `(1/a) log E e^{aθ} = (α/B) · g(a/B)` with `g(c) = −log(1 − c)/c` (`linexFactor`).
* **Conjugacy** (`withDensity_poissonLik_gammaMeasure`, `bayesPosterior_gammaMeasure`): prior
  density times the Poisson likelihood of `n` is a constant times the `Gamma(α + n, β + λ)`
  density, so the posterior (Bayes' rule for a discrete observation, `bayesPosterior`) is
  `Gamma(α + n, β + λ)`.
* **Actuarial form** (`bayesPosterior_eq_blend`, `linex_premium_blend`): the posterior is the
  gamma law with mean the credibility blend `z x̄ + (1 − z)μ` and rate `B = μ/(zD)`, and the Bayes
  LINEX premium `(1/a) log E[e^{aθ} | x̄]` is `blend · g(a zD/μ)` when `a zD/μ < 1`.
* **Posterior loss and Bayes risk** (`integral_linex_gammaMeasure`, `posterior_linex_blend`,
  `hasSum_marginal`, `bayesRisk_blend`): the premium `blend · g(c)` has posterior LINEX loss
  `a · blend · (g(c) − 1)` (the mgf term is exactly 1); the count's marginal law (negative
  binomial) sums to 1 by Tonelli, the posterior means average to `μ`, so the Bayes risk is
  `aμ(g(c) − 1)`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

namespace Credibility
namespace LinexGammaPoisson

/-! ### Gamma laws: moment generating function and mean -/

/-- Integrals against `gammaMeasure α B` are integrals of the real density times the integrand. -/
lemma integral_gammaMeasure {α B : ℝ} (hα : 0 < α) (hB : 0 < B) (f : ℝ → ℝ) :
    ∫ x, f x ∂gammaMeasure α B = ∫ x, gammaPDFReal α B x * f x := by
  have hm : Measurable (gammaPDF α B) := (measurable_gammaPDFReal α B).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hα hB x), smul_eq_mul]

/-- On `[0, ∞)` the gamma density times `x^k e^{ax}` is a power times a decaying exponential;
its integral is that of `x^{α+k−1} e^{−(B−a)x}` over `(0, ∞)`. -/
lemma integral_gammaPDFReal_mul {α B : ℝ} (k a : ℝ) :
    ∫ x, gammaPDFReal α B x * (x ^ k * exp (a * x))
      = B ^ α / Gamma α * ∫ x in Set.Ioi 0, x ^ (α - 1) * x ^ k * exp (-((B - a) * x)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ici 0) (fun x hx => by
      simp [gammaPDFReal, show ¬ 0 ≤ x from hx]),
    integral_Ici_eq_integral_Ioi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  simp only [gammaPDFReal, ite_eq_left hx.le]
  have : exp (-(B * x)) * exp (a * x) = exp (-((B - a) * x)) := by rw [← exp_add]; ring_nf
  calc B ^ α / Gamma α * x ^ (α - 1) * exp (-(B * x)) * (x ^ k * exp (a * x))
      = B ^ α / Gamma α * (x ^ (α - 1) * x ^ k * (exp (-(B * x)) * exp (a * x))) := by ring
    _ = _ := by rw [this]

/-- **Gamma moment generating function.** For `a < B`,
`∫ e^{aθ} dGamma(α, B) = (1 − a/B)^{−α}`. -/
theorem integral_exp_mul_gammaMeasure {α B a : ℝ} (hα : 0 < α) (hB : 0 < B) (haB : a < B) :
    ∫ x, exp (a * x) ∂gammaMeasure α B = (1 - a / B) ^ (-α) := by
  have hBa : 0 < B - a := sub_pos.2 haB
  rw [integral_gammaMeasure hα hB]
  have h := integral_gammaPDFReal_mul (α := α) (B := B) 0 a
  simp only [rpow_zero, one_mul, mul_one] at h
  rw [h, integral_rpow_mul_exp_neg_mul_Ioi hα hBa]
  have hG := (Gamma_pos_of_pos hα).ne'
  rw [show 1 - a / B = (B - a) / B by field_simp, rpow_neg (by positivity),
    div_rpow hBa.le hB.le, inv_div, div_rpow zero_le_one hBa.le, one_rpow]
  have : 0 < (B - a) ^ α := rpow_pos_of_pos hBa α
  field_simp

/-- **Gamma mean.** `∫ θ dGamma(α, B) = α/B`. -/
theorem integral_id_gammaMeasure {α B : ℝ} (hα : 0 < α) (hB : 0 < B) :
    ∫ x, x ∂gammaMeasure α B = α / B := by
  rw [integral_gammaMeasure hα hB]
  have h := integral_gammaPDFReal_mul (α := α) (B := B) 1 0
  simp only [rpow_one, zero_mul, exp_zero, mul_one, sub_zero] at h
  have hα1 : 0 < α + 1 := by linarith
  have hcongr : ∫ x in Set.Ioi 0, x ^ (α - 1) * x * exp (-(B * x))
      = ∫ x in Set.Ioi 0, x ^ (α + 1 - 1) * exp (-(B * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [show α + 1 - 1 = (α - 1) + 1 by ring, rpow_add hx, rpow_one]
  rw [h, hcongr, integral_rpow_mul_exp_neg_mul_Ioi hα1 hB, Gamma_add_one hα.ne']
  have hG := (Gamma_pos_of_pos hα).ne'
  rw [div_rpow zero_le_one hB.le, one_rpow, rpow_add hB, rpow_one]
  have : 0 < B ^ α := rpow_pos_of_pos hB α
  field_simp

/-! ### The LINEX premium of a gamma law -/

/-- The LINEX factor `g(c) = −log(1 − c)/c = 1 + c/2 + c²/3 + …` (for `c < 1`, `c ≠ 0`). -/
noncomputable def linexFactor (c : ℝ) : ℝ := -log (1 - c) / c

/-- **LINEX premium of a gamma law.** For `a ≠ 0` and `a < B`, the LINEX premium of a
`Gamma(α, B)` level is its mean times `g(a/B)`:
`(1/a) log ∫ e^{aθ} dGamma(α, B) = (α/B) · g(a/B)`. -/
theorem linex_premium_gammaMeasure {α B a : ℝ} (hα : 0 < α) (hB : 0 < B) (ha : a ≠ 0)
    (haB : a < B) :
    (1 / a) * log (∫ x, exp (a * x) ∂gammaMeasure α B) = (α / B) * linexFactor (a / B) := by
  have h1 : 0 < 1 - a / B := by rw [sub_pos, div_lt_one hB]; exact haB
  rw [integral_exp_mul_gammaMeasure hα hB haB, log_rpow h1, linexFactor]
  field_simp

/-! ### Conjugacy: Poisson likelihood times gamma prior -/

/-- The Poisson likelihood of the count `n` when its mean is `λθ`: `e^{−λθ}(λθ)ⁿ/n!`. -/
noncomputable def poissonLik (lam : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  exp (-(lam * θ)) * (lam * θ) ^ n / n !

/-- `poissonLik` is Mathlib's Poisson probability of `{n}` at rate `λθ ≥ 0`. -/
lemma poissonLik_eq_poissonMeasure (lam θ : ℝ) (h : 0 ≤ lam * θ) (n : ℕ) :
    poissonLik lam n θ = (poissonMeasure (lam * θ).toNNReal).real {n} := by
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ h]; rfl

lemma measurable_poissonLik (lam : ℝ) (n : ℕ) : Measurable (poissonLik lam n) := by
  unfold poissonLik; fun_prop

/-- The posterior of a prior `π` after observing a discrete outcome of likelihood `L(θ)`
(Bayes' rule): `P(θ ∈ A | n) = ∫_A L dπ / ∫ L dπ`. -/
noncomputable def bayesPosterior (prior : Measure ℝ) (L : ℝ → ℝ) : Measure ℝ :=
  (∫⁻ θ, ENNReal.ofReal (L θ) ∂prior)⁻¹ • prior.withDensity (fun θ => ENNReal.ofReal (L θ))

/-- The marginal probability of the count `n`: `β^α λⁿ Γ(α + n) / (Γ(α) n! (β + λ)^{α+n})`. -/
noncomputable def marginal (α β lam : ℝ) (n : ℕ) : ℝ :=
  β ^ α * lam ^ n * Gamma (α + n) / (Gamma α * n ! * (β + lam) ^ (α + n))

lemma marginal_pos {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (n : ℕ) :
    0 < marginal α β lam n := by
  have : 0 < α + n := by positivity
  unfold marginal
  have := Gamma_pos_of_pos hα; have := Gamma_pos_of_pos this
  positivity

/-- **Conjugacy, densities.** A `Gamma(α, β)` prior weighted by the Poisson likelihood of `n`
at mean `λθ` is the marginal probability of `n` times `Gamma(α + n, β + λ)`. -/
theorem withDensity_poissonLik_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlam : 0 < lam) (n : ℕ) :
    (gammaMeasure α β).withDensity (fun θ => ENNReal.ofReal (poissonLik lam n θ))
      = ENNReal.ofReal (marginal α β lam n) • gammaMeasure (α + n) (β + lam) := by
  have hαn : 0 < α + n := by positivity
  have hβl : 0 < β + lam := by positivity
  have hm1 : Measurable (gammaPDF α β) := (measurable_gammaPDFReal α β).ennreal_ofReal
  have hm2 : Measurable (gammaPDF (α + n) (β + lam)) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [gammaMeasure, gammaMeasure, ← withDensity_mul _ hm1
      (measurable_poissonLik lam n).ennreal_ofReal, ← withDensity_smul _ hm2]
  refine withDensity_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with θ hθ
  have hθ : θ ≠ 0 := hθ
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gammaPDF]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg hα hβ θ),
    ← ENNReal.ofReal_mul (marginal_pos hα hβ hlam n).le]
  congr 1
  rcases hθ.lt_or_gt with hneg | hpos
  · simp [gammaPDFReal, not_le.2 hneg]
  simp only [gammaPDFReal, ite_eq_left hpos.le, poissonLik, marginal]
  have hG := (Gamma_pos_of_pos hα).ne'
  have hG' := (Gamma_pos_of_pos hαn).ne'
  have hp : θ ^ ((α + n) - 1) = θ ^ (α - 1) * θ ^ n := by
    rw [show (α + n) - 1 = (α - 1) + n by ring, rpow_add hpos, rpow_natCast]
  have he : exp (-((β + lam) * θ)) = exp (-(β * θ)) * exp (-(lam * θ)) := by
    rw [← exp_add]; ring_nf
  have hB : 0 < (β + lam) ^ (α + n) := rpow_pos_of_pos hβl _
  rw [hp, he, mul_pow]
  field_simp

/-- **Conjugacy (Jewell 1974).** The posterior of a `Gamma(α, β)` level after a Poisson count
`n` at mean `λθ` is `Gamma(α + n, β + λ)`. -/
theorem bayesPosterior_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam)
    (n : ℕ) :
    bayesPosterior (gammaMeasure α β) (poissonLik lam n) = gammaMeasure (α + n) (β + lam) := by
  have hαn : 0 < α + n := by positivity
  have hβl : 0 < β + lam := by positivity
  have hP := isProbabilityMeasure_gammaMeasure hαn hβl
  have hm := withDensity_poissonLik_gammaMeasure hα hβ hlam n
  have hmass : ∫⁻ θ, ENNReal.ofReal (poissonLik lam n θ) ∂gammaMeasure α β
      = ENNReal.ofReal (marginal α β lam n) := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hm]
    simp
  have h0 : ENNReal.ofReal (marginal α β lam n) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (marginal_pos hα hβ hlam n)).ne'
  rw [bayesPosterior, hmass, hm, smul_smul, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top,
    one_smul]

/-! ### Actuarial form: the blend and `B = μ/(zD)` -/

/-- **Finding 107 (b), the posterior.** Let the level be gamma with mean `μ` and variance `τ²`
(shape `μ²/τ²`, rate `μ/τ²`) and the count `n = W x̄/φ` Poisson with mean `Wθ/φ`, so
`D = φμ/W` and `z = τ²/(τ² + D)`. Then the posterior of the level is the gamma law with mean the
credibility blend `z x̄ + (1 − z)μ` and rate `B = μ/(zD)` (shape `blend · B`). -/
theorem bayesPosterior_eq_blend {μ τ2 W phi D z xbar : ℝ} (hμ : 0 < μ) (hτ : 0 < τ2) (hW : 0 < W)
    (hphi : 0 < phi) (n : ℕ) (hD : D = phi * μ / W) (hz : z = τ2 / (τ2 + D)) (hx : xbar = phi * n / W) :
    bayesPosterior (gammaMeasure (μ ^ 2 / τ2) (μ / τ2)) (poissonLik (W / phi) n)
      = gammaMeasure ((z * xbar + (1 - z) * μ) * (μ / (z * D))) (μ / (z * D)) := by
  rw [bayesPosterior_gammaMeasure (by positivity) (by positivity) (by positivity)]
  subst hD hz hx
  have h1 : 0 < τ2 + phi * μ / W := by positivity
  congr 1
  · field_simp; ring
  · field_simp; ring

/-- **Finding 107 (b), the Bayes LINEX premium.** In the gamma–Poisson world of
`bayesPosterior_eq_blend`, for `a ≠ 0` with `c = a zD/μ < 1`, the Bayes LINEX premium
`(1/a) log E[e^{aθ} | x̄]` is `blend · g(c)`, `g(c) = −log(1 − c)/c`. -/
theorem linex_premium_blend {μ τ2 W phi D z xbar a : ℝ} (hμ : 0 < μ) (hτ : 0 < τ2) (hW : 0 < W)
    (hphi : 0 < phi) (n : ℕ) (hD : D = phi * μ / W) (hz : z = τ2 / (τ2 + D)) (hx : xbar = phi * n / W)
    (ha : a ≠ 0) (hc : a * z * D / μ < 1) :
    (1 / a) * log (∫ θ, exp (a * θ)
        ∂bayesPosterior (gammaMeasure (μ ^ 2 / τ2) (μ / τ2)) (poissonLik (W / phi) n))
      = (z * xbar + (1 - z) * μ) * linexFactor (a * z * D / μ) := by
  rw [bayesPosterior_eq_blend hμ hτ hW hphi n hD hz hx]
  have hDp : 0 < D := hD ▸ by positivity
  have hzp : 0 < z := hz ▸ by positivity
  have hz1 : z < 1 := hz ▸ (div_lt_one (by positivity)).2 (by linarith)
  have hxp : 0 ≤ xbar := hx ▸ by positivity
  have hBp : 0 < μ / (z * D) := by positivity
  have hbl : 0 < z * xbar + (1 - z) * μ := by nlinarith [mul_nonneg hzp.le hxp]
  have haB : a < μ / (z * D) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [div_lt_one hμ] at hc; linarith
  rw [linex_premium_gammaMeasure (by positivity) hBp ha haB]
  congr 1
  · field_simp
  · congr 1; field_simp

/-! ### Posterior LINEX loss and Bayes risk -/

/-- **LINEX loss under a gamma law.** For `a < B`, the expected LINEX loss of the premium `p`
when the level is `Gamma(α, B)` is `e^{−ap}(1 − a/B)^{−α} − a(α/B − p) − 1`. -/
theorem integral_linex_gammaMeasure {α B a : ℝ} (hα : 0 < α) (hB : 0 < B) (haB : a < B) (p : ℝ) :
    ∫ θ, LinexNormal.linex a (θ - p) ∂gammaMeasure α B
      = exp (-(a * p)) * (1 - a / B) ^ (-α) - a * (α / B - p) - 1 := by
  have hP := isProbabilityMeasure_gammaMeasure hα hB
  have h1 : 0 < 1 - a / B := by rw [sub_pos, div_lt_one hB]; exact haB
  have hexp : Integrable (fun θ => exp (a * θ)) (gammaMeasure α B) :=
    .of_integral_ne_zero (by rw [integral_exp_mul_gammaMeasure hα hB haB]; positivity)
  have hid : Integrable (fun θ : ℝ => θ) (gammaMeasure α B) :=
    .of_integral_ne_zero (by rw [integral_id_gammaMeasure hα hB]; positivity)
  have hfun : (fun θ => LinexNormal.linex a (θ - p))
      = fun θ => (exp (-(a * p)) * exp (a * θ) - a * θ) + (a * p - 1) := by
    funext θ; unfold LinexNormal.linex
    rw [← exp_add]; ring_nf
  have hI1 : Integrable (fun θ => exp (-(a * p)) * exp (a * θ)) (gammaMeasure α B) :=
    hexp.const_mul _
  have hI2 : Integrable (fun θ : ℝ => a * θ) (gammaMeasure α B) := hid.const_mul _
  have hI : Integrable (fun θ => exp (-(a * p)) * exp (a * θ) - a * θ) (gammaMeasure α B) :=
    hI1.sub hI2
  rw [hfun, integral_add hI (integrable_const _), integral_sub hI1 hI2, integral_const_mul,
    integral_const_mul,
    integral_exp_mul_gammaMeasure hα hB haB, integral_id_gammaMeasure hα hB, integral_const]
  simp; ring

/-- **The Bayes LINEX premium's loss under a gamma law.** For `a ≠ 0`, `a < B`, the premium
`(α/B)·g(a/B)` has expected LINEX loss `a·(α/B)·(g(a/B) − 1)`: the mgf term is exactly `1`. -/
theorem integral_linex_premium_gammaMeasure {α B a : ℝ} (hα : 0 < α) (hB : 0 < B) (ha : a ≠ 0)
    (haB : a < B) :
    ∫ θ, LinexNormal.linex a (θ - (α / B) * linexFactor (a / B)) ∂gammaMeasure α B
      = a * (α / B) * (linexFactor (a / B) - 1) := by
  have h1 : 0 < 1 - a / B := by rw [sub_pos, div_lt_one hB]; exact haB
  have hM : (1 - a / B) ^ (-α) = exp (a * ((α / B) * linexFactor (a / B))) := by
    have h := linex_premium_gammaMeasure hα hB ha haB
    rw [integral_exp_mul_gammaMeasure hα hB haB] at h
    rw [← h, ← mul_assoc, mul_one_div_cancel ha, one_mul, exp_log (rpow_pos_of_pos h1 _)]
  rw [integral_linex_gammaMeasure hα hB haB, hM, ← exp_add, neg_add_cancel, exp_zero]
  ring

/-- **Finding 107 (b), the posterior loss.** In the gamma–Poisson world of
`bayesPosterior_eq_blend`, for `a ≠ 0` with `c = a zD/μ < 1`, the posterior expected LINEX loss
of the Bayes premium `blend · g(c)` is `a · blend · (g(c) − 1)`. -/
theorem posterior_linex_blend {μ τ2 W phi D z xbar a : ℝ} (hμ : 0 < μ) (hτ : 0 < τ2) (hW : 0 < W)
    (hphi : 0 < phi) (n : ℕ) (hD : D = phi * μ / W) (hz : z = τ2 / (τ2 + D)) (hx : xbar = phi * n / W)
    (ha : a ≠ 0) (hc : a * z * D / μ < 1) :
    ∫ θ, LinexNormal.linex a (θ - (z * xbar + (1 - z) * μ) * linexFactor (a * z * D / μ))
        ∂bayesPosterior (gammaMeasure (μ ^ 2 / τ2) (μ / τ2)) (poissonLik (W / phi) n)
      = a * (z * xbar + (1 - z) * μ) * (linexFactor (a * z * D / μ) - 1) := by
  rw [bayesPosterior_eq_blend hμ hτ hW hphi n hD hz hx]
  have hDp : 0 < D := hD ▸ by positivity
  have hzp : 0 < z := hz ▸ by positivity
  have hz1 : z < 1 := hz ▸ (div_lt_one (by positivity)).2 (by linarith)
  have hxp : 0 ≤ xbar := hx ▸ by positivity
  have hBp : 0 < μ / (z * D) := by positivity
  have hbl : 0 < z * xbar + (1 - z) * μ := by nlinarith [mul_nonneg hzp.le hxp]
  have haB : a < μ / (z * D) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [div_lt_one hμ] at hc; linarith
  have hαB : (z * xbar + (1 - z) * μ) * (μ / (z * D)) / (μ / (z * D)) = z * xbar + (1 - z) * μ := by
    field_simp
  have hc' : a / (μ / (z * D)) = a * z * D / μ := by field_simp
  have h := integral_linex_premium_gammaMeasure
    (α := (z * xbar + (1 - z) * μ) * (μ / (z * D))) (by positivity) hBp ha haB
  rw [hαB, hc'] at h
  exact h

/-- A gamma level is almost surely nonnegative. -/
lemma ae_nonneg_gammaMeasure (α B : ℝ) : ∀ᵐ θ ∂gammaMeasure α B, 0 ≤ θ := by
  rw [gammaMeasure, ae_withDensity_iff
    (show Measurable (gammaPDF α B) from (measurable_gammaPDFReal α B).ennreal_ofReal)]
  refine ae_of_all _ fun θ hθ => ?_
  by_contra h
  exact hθ (by simp [gammaPDF, gammaPDFReal, h])

/-- The marginal probability of `n` is the prior mass of its Poisson likelihood. -/
lemma lintegral_poissonLik_gammaMeasure {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam)
    (n : ℕ) :
    ∫⁻ θ, ENNReal.ofReal (poissonLik lam n θ) ∂gammaMeasure α β
      = ENNReal.ofReal (marginal α β lam n) := by
  have hP := isProbabilityMeasure_gammaMeasure (a := α + n) (r := β + lam)
    (by positivity) (by positivity)
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    withDensity_poissonLik_gammaMeasure hα hβ hlam n]
  simp

/-- **The marginal law of the count is a probability law** (negative binomial):
`∑ₙ P(n) = 1`, by Tonelli from `∑ₙ e^{−λθ}(λθ)ⁿ/n! = 1`. -/
theorem hasSum_marginal {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) :
    HasSum (marginal α β lam) 1 := by
  have hP := isProbabilityMeasure_gammaMeasure hα hβ
  have hsum : ∑' n, ENNReal.ofReal (marginal α β lam n) = 1 := by
    simp_rw [← lintegral_poissonLik_gammaMeasure hα hβ hlam]
    rw [← lintegral_tsum fun n => (measurable_poissonLik lam n).ennreal_ofReal.aemeasurable]
    have : ∀ᵐ θ ∂gammaMeasure α β, ∑' n, ENNReal.ofReal (poissonLik lam n θ) = 1 := by
      filter_upwards [ae_nonneg_gammaMeasure α β] with θ hθ
      have h0 : 0 ≤ lam * θ := by positivity
      have hs := hasSum_one_poissonMeasure (lam * θ).toNNReal
      rw [Real.coe_toNNReal _ h0] at hs
      have hpl : (fun n => poissonLik lam n θ) = fun n => exp (-(lam * θ)) * (lam * θ) ^ n / n ! :=
        rfl
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold poissonLik; positivity)
        (hpl ▸ hs.summable), hpl, hs.tsum_eq, ENNReal.ofReal_one]
    rw [lintegral_congr_ae this]; simp
  have hfin : ∀ n, ENNReal.ofReal (marginal α β lam n) ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hm : marginal α β lam = fun n => (ENNReal.ofReal (marginal α β lam n)).toReal := by
    funext n; rw [ENNReal.toReal_ofReal (marginal_pos hα hβ hlam n).le]
  rw [hm]
  convert (ENNReal.summable_toReal (hsum ▸ ENNReal.one_ne_top)).hasSum using 1
  rw [← ENNReal.tsum_toReal_eq hfin, hsum, ENNReal.toReal_one]

/-- The marginal probability times the posterior mean `(α + n)/(β + λ)` is `α/β` times the
marginal probability at shape `α + 1`. -/
lemma marginal_mul_mean {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) (n : ℕ) :
    marginal α β lam n * ((α + n) / (β + lam)) = α / β * marginal (α + 1) β lam n := by
  have hαn : 0 < α + n := by positivity
  have hβl : 0 < β + lam := by positivity
  unfold marginal
  rw [show α + 1 + (n : ℝ) = (α + n) + 1 by ring, Gamma_add_one hαn.ne', Gamma_add_one hα.ne',
    rpow_add_one hβ.ne', rpow_add_one hβl.ne']
  have hG := (Gamma_pos_of_pos hα).ne'
  have hG' := (Gamma_pos_of_pos hαn).ne'
  have h1 : 0 < (β + lam) ^ (α + n) := rpow_pos_of_pos hβl _
  field_simp

/-- **The posterior means average to the prior mean**: `∑ₙ P(n)(α + n)/(β + λ) = α/β`. -/
theorem hasSum_marginal_mul_mean {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam : 0 < lam) :
    HasSum (fun n : ℕ => marginal α β lam n * ((α + n) / (β + lam))) (α / β) := by
  simp_rw [marginal_mul_mean hα hβ hlam]
  simpa using (hasSum_marginal (by linarith : 0 < α + 1) hβ hlam).mul_left (α / β)

/-- **Finding 107 (b), the Bayes risk.** In the gamma–Poisson world of `bayesPosterior_eq_blend`,
for `a ≠ 0` with `c = a zD/μ < 1`, averaging the posterior LINEX loss of the Bayes premium
`blend · g(c)` over the count `n` (marginal probability `P(n)`, negative binomial) gives the
Bayes risk `aμ(g(c) − 1)`. -/
theorem bayesRisk_blend {μ τ2 W phi D z a : ℝ} (hμ : 0 < μ) (hτ : 0 < τ2) (hW : 0 < W)
    (hphi : 0 < phi) (hD : D = phi * μ / W) (hz : z = τ2 / (τ2 + D)) (ha : a ≠ 0)
    (hc : a * z * D / μ < 1) :
    HasSum (fun n : ℕ => marginal (μ ^ 2 / τ2) (μ / τ2) (W / phi) n *
        ∫ θ, LinexNormal.linex a
            (θ - (z * (phi * n / W) + (1 - z) * μ) * linexFactor (a * z * D / μ))
          ∂bayesPosterior (gammaMeasure (μ ^ 2 / τ2) (μ / τ2)) (poissonLik (W / phi) n))
      (a * μ * (linexFactor (a * z * D / μ) - 1)) := by
  have hmean : ∀ n : ℕ, z * (phi * n / W) + (1 - z) * μ
      = (μ ^ 2 / τ2 + n) / (μ / τ2 + W / phi) := by
    intro n; subst hD hz
    have h1 : 0 < τ2 + phi * μ / W := by positivity
    field_simp; ring
  have hterm : ∀ n : ℕ, marginal (μ ^ 2 / τ2) (μ / τ2) (W / phi) n *
      ∫ θ, LinexNormal.linex a
          (θ - (z * (phi * n / W) + (1 - z) * μ) * linexFactor (a * z * D / μ))
        ∂bayesPosterior (gammaMeasure (μ ^ 2 / τ2) (μ / τ2)) (poissonLik (W / phi) n)
      = a * (linexFactor (a * z * D / μ) - 1) * (marginal (μ ^ 2 / τ2) (μ / τ2) (W / phi) n *
          ((μ ^ 2 / τ2 + n) / (μ / τ2 + W / phi))) := by
    intro n
    rw [posterior_linex_blend hμ hτ hW hphi n hD hz rfl ha hc, hmean]; ring
  simp_rw [hterm]
  have h := (hasSum_marginal_mul_mean (α := μ ^ 2 / τ2) (β := μ / τ2) (lam := W / phi)
    (by positivity) (by positivity) (by positivity)).mul_left (a * (linexFactor (a * z * D / μ) - 1))
  convert h using 1
  field_simp

end LinexGammaPoisson
end Credibility
