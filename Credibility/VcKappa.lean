import Credibility.VcW
import Credibility.Core

/-!
# The variance blend's noise under a compound-Poisson cell (S89, distribution-free)

The corrBS fit blends a cohort's variance estimate `σ̂ⱼ²` with the portfolio's,
`σ̃ⱼ² = ζⱼσ̂ⱼ² + (1 − ζⱼ)σ̂²`. Its weight `ζⱼ` needs the noise `Var σ̂ⱼ²`. Here that noise is
computed for the *compound-Poisson profile*: a cell of volume `wₜ` is an average over `wₜ`
independent units, so its variance is `σ²/wₜ` and its fourth cumulant `κ/wₜ³` (`σ²` and `κ`
per unit of volume; for a compound Poisson sum `κ = λE[Y⁴]`). Only first, second and fourth
moments enter; no distribution is assumed.

* `variance_sigHat_kappa`: `Var σ̂² = Aσ⁴ + Cκ`, with `A = 2 Σₛᵣ Gₛᵣ²/(wₛwᵣ)` and
  `C = Σₜ Gₜₜ²/wₜ³` (`G = VcW.sigForm w`) from the volumes alone, a corollary of
  `VcW.variance_sigHat`;
* `coefA_const`, `coefC_const`: equal volumes `w`, `n` years: `A = 2/(n − 1)`, `C = 1/(nw)`;
  so `C` falls with the volume, the volume term a credibility for `σⱼ²` should carry;
* `zeta_eq`: one level up, cohorts whose `σ̂ⱼ²` are uncorrelated with `Var σⱼ² = β²` and
  noise `Wⱼ = Aⱼ(σ̄⁴ + β²) + Cⱼκ̄` (the noise averaged over the cohorts' `σⱼ⁴` and `κⱼ`) have
  `K = diag(β² + Wⱼ)`, and Bühlmann's best `z` for the statistic `σ̂ⱼ²` is
  `ζⱼ = β²/(β² + Wⱼ)` (`Core.bestZ_of_diag`).

Open (S89): `κ̄` is not estimable from aggregate data in the studied worlds; an estimate from
claim counts and sizes is untested.
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Credibility.VcKappa

open Credibility.VcW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The `σ⁴` coefficient of `Var σ̂²`: `A = 2 Σₛᵣ Gₛᵣ²/(wₛwᵣ)`, `G = sigForm w`. -/
noncomputable def coefA (w : ι → ℝ) : ℝ :=
  2 * ∑ s, ∑ r, sigForm w s r ^ 2 / (w s * w r)

/-- The `κ` coefficient of `Var σ̂²`: `C = Σₜ Gₜₜ²/wₜ³`, `G = sigForm w`. -/
noncomputable def coefC (w : ι → ℝ) : ℝ :=
  ∑ t, sigForm w t t ^ 2 / w t ^ 3

/-- **`Var σ̂² = Aσ⁴ + Cκ` under the compound-Poisson profile.** Independent centred yearly
noise with `Var ξₜ = σ²/wₜ` and fourth cumulant `κ/wₜ³`, any level `L`, any volumes with
`Σw ≠ 0`. -/
theorem variance_sigHat_kappa (ξ : ι → Ω → ℝ) (hind : iIndepFun ξ P)
    (hmeas : ∀ s, Measurable (ξ s)) (hL : ∀ s, MemLp (ξ s) 4 P) (h0 : ∀ s, ∫ ω, ξ s ω ∂P = 0)
    (w : ι → ℝ) (hw : ∑ r, w r ≠ 0) (σ2 κ : ℝ)
    (hv : ∀ s, ∫ ω, ξ s ω * ξ s ω ∂P = σ2 / w s)
    (h4 : ∀ s, ∫ ω, ξ s ω * ξ s ω * ξ s ω * ξ s ω ∂P = κ / w s ^ 3 + 3 * (σ2 / w s) ^ 2)
    (L : Ω → ℝ) :
    variance (fun ω => sigHat w (fun s => L ω + ξ s ω)) P
      = coefA w * σ2 ^ 2 + coefC w * κ := by
  rw [variance_sigHat ξ hind hmeas hL h0 (fun s => σ2 / w s) (fun s => κ / w s ^ 3) hv h4 L w hw,
    coefA, coefC, sum_mul, mul_assoc, sum_mul]
  congr 1
  · congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun r _ => by ring
  · exact sum_congr rfl fun t _ => by ring

/-- Equal volumes `c`, `n ≥ 2` years: `A = 2/(n − 1)`. -/
theorem coefA_const (c : ℝ) (hc : c ≠ 0) (hn : 2 ≤ Fintype.card ι) :
    coefA (fun _ : ι => c) = 2 / ((Fintype.card ι : ℝ) - 1) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn0 : n ≠ 0 := card_ne hn
  have hn1 : n - 1 ≠ 0 := card_sub_one_ne hn
  have hrow : ∀ s : ι, ∑ r, ((if s = r then (1 : ℝ) else 0) - 1 / n) ^ 2 = 1 - 1 / n := fun s =>
    cent_sq_diag n hn_def hn0 s
  simp only [coefA, sigForm_const c hc hn, ← hn_def]
  have e : ∀ s : ι, ∑ r : ι, (c / (n - 1) * ((if s = r then 1 else 0) - 1 / n)) ^ 2 / (c * c)
      = (1 - 1 / n) / (n - 1) ^ 2 := fun s => by
    rw [← hrow s, sum_div]
    refine sum_congr rfl fun r _ => ?_
    field_simp
  simp only [e, sum_const, card_univ, nsmul_eq_mul, ← hn_def]
  field_simp

/-- Equal volumes `c`, `n ≥ 2` years: `C = 1/(nc)`. -/
theorem coefC_const (c : ℝ) (hc : c ≠ 0) (hn : 2 ≤ Fintype.card ι) :
    coefC (fun _ : ι => c) = 1 / ((Fintype.card ι : ℝ) * c) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn0 : n ≠ 0 := card_ne hn
  have hn1 : n - 1 ≠ 0 := card_sub_one_ne hn
  simp only [coefC, sigForm_const c hc hn, ← hn_def, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp

/-- **Equal volumes**: `Var σ̂² = 2σ⁴/(n − 1) + κ/(nw)` under the compound-Poisson profile. -/
theorem variance_sigHat_kappa_const (ξ : ι → Ω → ℝ) (hind : iIndepFun ξ P)
    (hmeas : ∀ s, Measurable (ξ s)) (hL : ∀ s, MemLp (ξ s) 4 P) (h0 : ∀ s, ∫ ω, ξ s ω ∂P = 0)
    (c : ℝ) (hc : c ≠ 0) (hn : 2 ≤ Fintype.card ι) (σ2 κ : ℝ)
    (hv : ∀ s, ∫ ω, ξ s ω * ξ s ω ∂P = σ2 / c)
    (h4 : ∀ s, ∫ ω, ξ s ω * ξ s ω * ξ s ω * ξ s ω ∂P = κ / c ^ 3 + 3 * (σ2 / c) ^ 2)
    (L : Ω → ℝ) :
    variance (fun ω => sigHat (fun _ => c) (fun s => L ω + ξ s ω)) P
      = 2 * σ2 ^ 2 / ((Fintype.card ι : ℝ) - 1) + κ / ((Fintype.card ι : ℝ) * c) := by
  have hsum : ∑ _r : ι, c ≠ 0 := by
    rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_ne_zero (card_ne hn) hc
  rw [variance_sigHat_kappa ξ hind hmeas hL h0 _ hsum σ2 κ hv h4 L, coefA_const c hc hn,
    coefC_const c hc hn]
  ring

/-! ### One level up: Bühlmann's `z` for the statistic `σ̂ⱼ²` -/

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The noise of `σ̂ⱼ²` averaged over the cohorts: `Wⱼ = Aⱼ(σ̄⁴ + β²) + Cⱼκ̄`, since
`E σⱼ⁴ = σ̄⁴ + β²` and `E κⱼ = κ̄`. -/
noncomputable def noise (A C : J → ℝ) (σbar2 β2 κbar : ℝ) (j : J) : ℝ :=
  A j * (σbar2 ^ 2 + β2) + C j * κbar

omit [Fintype J] [DecidableEq J] in
/-- Averaging the conditional noise `Aσ⁴ + Cκ` over the cohort's `(σ⁴, κ)`: linear, so the
mean `E σ⁴ = σ̄⁴ + β²`, `E κ = κ̄` gives `Wⱼ`. -/
theorem noise_eq_mean {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} [IsProbabilityMeasure Q]
    (A C : J → ℝ) (σ2 κ : Θ → ℝ) (σbar2 β2 κbar : ℝ)
    (hσ : Integrable (fun θ => σ2 θ ^ 2) Q) (hκ : Integrable κ Q)
    (hσm : ∫ θ, σ2 θ ^ 2 ∂Q = σbar2 ^ 2 + β2) (hκm : ∫ θ, κ θ ∂Q = κbar) (j : J) :
    ∫ θ, (A j * σ2 θ ^ 2 + C j * κ θ) ∂Q = noise A C σbar2 β2 κbar j := by
  rw [integral_add (hσ.const_mul _) (hκ.const_mul _), integral_const_mul, integral_const_mul,
    hσm, hκm, noise]

/-- **`ζⱼ = β²/(β² + Wⱼ)`.** The statistics `σ̂ⱼ²` of `J ≥ 2` cohorts, uncorrelated, with
`Var σⱼ² = β² > 0` and noise `Wⱼ ≥ 0`, have `K = diag(β² + Wⱼ)`: Bühlmann's best `z` for
`σ̂ⱼ²` against the GLS collective is `β²/(β² + Wⱼ)` (`Core.bestZ_of_diag`). With S89's `Wⱼ`
the cohort's volume enters through `Cⱼκ̄`. -/
theorem zeta_eq (A C : J → ℝ) (σbar2 β2 κbar : ℝ) (hβ : 0 < β2)
    (hW : ∀ j, 0 ≤ noise A C σbar2 β2 κbar j) (hJ : 1 < Fintype.card J) (j : J) :
    (Core.moments (diagonal fun i => β2 + noise A C σbar2 β2 κbar i) β2
        (noise A C σbar2 β2 κbar) j).bestZ
      = β2 / (β2 + noise A C σbar2 β2 κbar j) :=
  Core.bestZ_of_diag rfl (fun i => add_pos_of_pos_of_nonneg hβ (hW i)) hJ j

end Credibility.VcKappa
