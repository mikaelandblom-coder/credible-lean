import Credibility.Price.FitStatistics
/-!
# The price of fitting a correlation that is zero (S6, S50, Finding 57)

`bsPrice_of_balanced` (law (a), S56) prices the fitted Bühlmann–Straub factor `ẑ = 1 − v̂/S²`
to first order in the balanced world. corrBS with one pooled variance and one pooled correlation
fits the common covariance `ĉ = ρ̂ v̂` as well; with equal volumes all covariances are equal, so
its factor is `ẑ = 1 − (v̂ − ĉ)/S²` (`Core.bestZ_of_equalCov`, with `E S² = τ² + v − c`).

At a true `ρ = 0` (normal cells): `ĉ` is the average over the `J(J − 1)/2` pairs of the pair
sample covariances, each of variance `v²/(T − 1)` (`Cumulants.variance_sampleCov` with
`Vᵢⱼ = 0`, `κ₄ = 0`), uncorrelated across pairs, with `v̂` and with `S²`; to first order
`ρ̂ v̂ − 0 = ρ̂ v`, so `Var ĉ = 2v²/(J(J − 1)(T − 1))`. The gradient of `ẑ` in `ĉ` is `1/s`.

* `zHatVarCorr`: the first-order variance of `1 − (v̂ − ĉ)/S²` at `(v, 0, s)` with zero covariances;
* `corrPrice_of_balanced`: the first-order price of corrBS is law (a) times `JT/(JT − 1)`;
* `corrPrice_sub_bsPrice`: the extra price over Bühlmann–Straub is `2/(J²(T − 1))·(1 − z)/z`,
  positive and `1/(JT − 1)` of BS's own price.

So fitting a correlation that is not there costs, to first order, one part in `JT − 1` of what
fitting Bühlmann–Straub already costs. (Numerically, with `ρ̂` clipped at `0` as the app does,
corrBS is even slightly better than BS here, a second-order effect; S6 and S50's 2–10 points come
from elsewhere: per-region variances and unequal volumes.)
-/

namespace Credibility.Cumulants

/-- The first-order variance of `ẑ = 1 − (v̂ − ĉ)/S²` at `(v, 0, s)` when `v̂`, `ĉ`, `S²` are
uncorrelated: Bühlmann–Straub's `zHatVar` plus `(1/s)² Var ĉ`. -/
noncomputable def zHatVarCorr (v s Vv Vc VS : ℝ) : ℝ :=
  zHatVar v s Vv VS 0 + (1 / s) ^ 2 * Vc

/-- **Law (a) for corrBS at `ρ = 0`.** In the balanced world (`n = J` regions, `T` years, normal
cells, `s = τ² + v`, `z = τ²/s`) with `CV²(v̂) = 2/(J(T − 1))`, `Var ĉ = 2v²/(J(J − 1)(T − 1))`,
`CV²(S²) = 2/(J − 1)` and no covariances, the first-order price of corrBS relative to
`(1 − z)τ²` is Bühlmann–Straub's law (a) times `JT/(JT − 1)`. -/
theorem corrPrice_of_balanced (n T τ2 v : ℝ) (hn : 2 ≤ n) (hT : 2 ≤ T) (hτ : 0 < τ2)
    (hv : 0 < v) :
    (1 - 1 / n) * (τ2 + v)
        * zHatVarCorr v (τ2 + v) (2 / (n * (T - 1)) * v ^ 2)
            (2 / (n * (n - 1) * (T - 1)) * v ^ 2) (2 / (n - 1) * (τ2 + v) ^ 2)
        / ((1 - τ2 / (τ2 + v)) * τ2)
      = n * T / (n * T - 1)
        * (2 / n * (1 + (n - 1) / (n * (T - 1))) * (1 - τ2 / (τ2 + v)) / (τ2 / (τ2 + v))) := by
  have hs : τ2 + v ≠ 0 := by positivity
  have hn1 : n - 1 ≠ 0 := by linarith
  have hT1 : T - 1 ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have hnT : n * T - 1 ≠ 0 := by nlinarith
  have hv0 : v ≠ 0 := hv.ne'
  unfold zHatVarCorr
  rw [zHatVar_eq v _ _ _ hv.ne' hs]
  field_simp
  linear_combination (n ^ 2 * T ^ 2 - n * T) * v * mul_inv_cancel₀ hv0

/-- **The extra price of fitting a zero correlation**: corrBS's first-order price minus
Bühlmann–Straub's is `2/(J²(T − 1))·(1 − z)/z`, which is BS's own price divided by `JT − 1`. -/
theorem corrPrice_sub_bsPrice (n T τ2 v : ℝ) (hn : 2 ≤ n) (hT : 2 ≤ T) (hτ : 0 < τ2)
    (hv : 0 < v) :
    (1 - 1 / n) * (τ2 + v)
        * zHatVarCorr v (τ2 + v) (2 / (n * (T - 1)) * v ^ 2)
            (2 / (n * (n - 1) * (T - 1)) * v ^ 2) (2 / (n - 1) * (τ2 + v) ^ 2)
        / ((1 - τ2 / (τ2 + v)) * τ2)
      - (1 - 1 / n) * (τ2 + v)
        * zHatVar v (τ2 + v) (2 / (n * (T - 1)) * v ^ 2) (2 / (n - 1) * (τ2 + v) ^ 2) 0
        / ((1 - τ2 / (τ2 + v)) * τ2)
      = 2 / (n ^ 2 * (T - 1)) * (1 - τ2 / (τ2 + v)) / (τ2 / (τ2 + v)) ∧
    2 / (n ^ 2 * (T - 1)) * (1 - τ2 / (τ2 + v)) / (τ2 / (τ2 + v))
      = (2 / n * (1 + (n - 1) / (n * (T - 1))) * (1 - τ2 / (τ2 + v)) / (τ2 / (τ2 + v)))
        / (n * T - 1) := by
  have hs : τ2 + v ≠ 0 := by positivity
  have hn1 : n - 1 ≠ 0 := by linarith
  have hT1 : T - 1 ≠ 0 := by linarith
  have hn0 : n ≠ 0 := by linarith
  have hnT : n * T - 1 ≠ 0 := by nlinarith
  have hτ0 : τ2 ≠ 0 := hτ.ne'
  refine ⟨?_, ?_⟩
  · rw [corrPrice_of_balanced n T τ2 v hn hT hτ hv, bsPrice_of_balanced n T τ2 v hn hT hτ hv]
    field_simp
    ring
  · field_simp
    ring

/-- The extra price is positive: fitting a zero correlation never pays to first order. -/
theorem corrPrice_sub_bsPrice_pos (n T τ2 v : ℝ) (hn : 2 ≤ n) (hT : 2 ≤ T) (hτ : 0 < τ2)
    (hv : 0 < v) :
    0 < 2 / (n ^ 2 * (T - 1)) * (1 - τ2 / (τ2 + v)) / (τ2 / (τ2 + v)) := by
  have hT1 : 0 < T - 1 := by linarith
  have h1 : 0 < 1 - τ2 / (τ2 + v) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hn0 : 0 < n := by linarith
  positivity

end Credibility.Cumulants
