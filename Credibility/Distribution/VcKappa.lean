import Credibility.Fitting.VcW
import Credibility.Core.Core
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
* `coefA_eq`: `A = 2/(n − 1)` for any volumes (Finding 51), so volumes enter only through `C`;
* `coefA_const`, `coefC_const`: equal volumes `w`, `n` years: `A = 2/(n − 1)`, `C = 1/(nw)`;
  so `C` falls with the volume, the volume term a credibility for `σⱼ²` should carry;
* `coefC_smul`: `C(cw) = C(w)/c` (Finding 51); `coefC_nonneg`;
* `zeta_eq`: one level up, cohorts whose `σ̂ⱼ²` are uncorrelated with `Var σⱼ² = β²` and
  noise `Wⱼ = Aⱼ(σ̄⁴ + β²) + Cⱼκ̄` (the noise averaged over the cohorts' `σⱼ⁴` and `κⱼ`) have
  `K = diag(β² + Wⱼ)`, and Bühlmann's best `z` for the statistic `σ̂ⱼ²` is
  `ζⱼ = β²/(β² + Wⱼ)` (`Core.bestZ_of_diag`);
* `zeta_le`, `zeta_lt`: `ζⱼ ≤ 1/(1 + Aⱼ) = (Tⱼ − 1)/(Tⱼ + 1)` for any data, strictly if
  `σ̄² ≠ 0` (Finding 51).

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

/-- `(n − 1)Gᵢⱼ = wᵢδᵢⱼ − wᵢwⱼ/Σw` for any volumes with `Σw ≠ 0`. -/
lemma sigForm_mul (w : ι → ℝ) (hW : ∑ r, w r ≠ 0) (hn : 2 ≤ Fintype.card ι) (i j : ι) :
    ((Fintype.card ι : ℝ) - 1) * sigForm w i j
      = (if i = j then w i else 0) - w i * w j / ∑ r, w r := by
  rw [sigForm, mul_div_cancel₀ _ (card_sub_one_ne hn)]
  have e : ∀ t, w t * resCoef w t i * resCoef w t j
      = (if t = i then (if i = j then w i else 0) else 0)
        - (if t = i then w i * w j / ∑ r, w r else 0)
        - (if t = j then w j * w i / ∑ r, w r else 0)
        + w t * (w i * w j / (∑ r, w r) ^ 2) := fun t => by
    simp only [resCoef]
    split_ifs <;> subst_vars <;> first | (exfalso; tauto) | (field_simp; ring)
  rw [sum_congr rfl fun t _ => e t]
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_mul]
  field_simp
  ring

/-- **`A = 2/(n − 1)` for any volumes** (Finding 51), not only equal ones: with
`D = diag w`, `D^{-1/2}GD^{-1/2}` is `1/(n − 1)` times the orthogonal projection off `D^{1/2}1`,
of trace `n − 1`. Positive volumes are a case of `wᵢ ≠ 0`, `Σw ≠ 0`. -/
theorem coefA_eq (w : ι → ℝ) (hw : ∀ i, w i ≠ 0) (hW : ∑ r, w r ≠ 0)
    (hn : 2 ≤ Fintype.card ι) :
    coefA w = 2 / ((Fintype.card ι : ℝ) - 1) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set W := ∑ r, w r with hW_def
  have hn1 : n - 1 ≠ 0 := card_sub_one_ne hn
  have hG : ∀ i j, sigForm w i j = ((if i = j then w i else 0) - w i * w j / W) / (n - 1) :=
    fun i j => by rw [eq_div_iff hn1, ← sigForm_mul w hW hn i j, hn_def]; ring
  have e : ∀ s r, sigForm w s r ^ 2 / (w s * w r)
      = ((if s = r then 1 else 0) - 2 * (if s = r then w s / W else 0) + w s * w r / W ^ 2)
        / (n - 1) ^ 2 := fun s r => by
    rw [hG]
    have := hw s; have := hw r
    split_ifs with h
    · subst h; field_simp; ring
    · field_simp; ring
  simp only [coefA, e, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq,
    mem_univ, ite_true]
  rw [← hW_def, sum_const, card_univ, nsmul_eq_mul, ← hn_def, mul_one]
  field_simp
  rw [← mul_sum, ← hW_def]
  ring

/-- Equal volumes `c`, `n ≥ 2` years: `A = 2/(n − 1)`. -/
theorem coefA_const (c : ℝ) (hc : c ≠ 0) (hn : 2 ≤ Fintype.card ι) :
    coefA (fun _ : ι => c) = 2 / ((Fintype.card ι : ℝ) - 1) :=
  coefA_eq _ (fun _ => hc)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_ne_zero (card_ne hn) hc) hn

/-- Equal volumes `c`, `n ≥ 2` years: `C = 1/(nc)`. -/
theorem coefC_const (c : ℝ) (hc : c ≠ 0) (hn : 2 ≤ Fintype.card ι) :
    coefC (fun _ : ι => c) = 1 / ((Fintype.card ι : ℝ) * c) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn0 : n ≠ 0 := card_ne hn
  have hn1 : n - 1 ≠ 0 := card_sub_one_ne hn
  simp only [coefC, sigForm_const c hc hn, ← hn_def, ↓reduceIte, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp

/-- Scaling the volumes leaves the residual coefficients. -/
lemma resCoef_smul (w : ι → ℝ) (c : ℝ) (hc : c ≠ 0) (t s : ι) :
    resCoef (fun r => c * w r) t s = resCoef w t s := by
  simp only [resCoef, ← mul_sum, mul_div_mul_left _ _ hc]

/-- Scaling the volumes by `c` scales `G` by `c`. -/
lemma sigForm_smul (w : ι → ℝ) (c : ℝ) (hc : c ≠ 0) (i j : ι) :
    sigForm (fun r => c * w r) i j = c * sigForm w i j := by
  simp only [sigForm, resCoef_smul w c hc, mul_div_assoc', mul_sum, mul_assoc]

/-- **`C(cw) = C(w)/c`** (Finding 51): scaling a cohort's volumes by `c ≠ 0` (same year shares)
scales its `κ` coefficient by `1/c`, while `A` stays `2/(n − 1)`; so `ζⱼ` rises with volume. -/
theorem coefC_smul (w : ι → ℝ) (c : ℝ) (hc : c ≠ 0) :
    coefC (fun t => c * w t) = coefC w / c := by
  simp only [coefC, sigForm_smul w c hc, sum_div]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : w t = 0
  · simp [ht]
  · field_simp

/-- `C ≥ 0` for positive volumes. -/
theorem coefC_nonneg (w : ι → ℝ) (hw : ∀ t, 0 < w t) : 0 ≤ coefC w :=
  sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (pow_pos (hw t) 3).le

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

omit [Fintype J] [DecidableEq J] in
/-- **`ζⱼ ≤ 1/(1 + Aⱼ)`** (Finding 51): with `β² > 0`, `Aⱼ > 0`, `Cⱼ ≥ 0`, `κ̄ ≥ 0`, since
`Wⱼ ≥ Aⱼβ²`. With `Aⱼ = 2/(Tⱼ − 1)` (`coefA_eq`) the cap is `(Tⱼ − 1)/(Tⱼ + 1)`, for any data. -/
theorem zeta_le (A C : J → ℝ) (σbar2 β2 κbar : ℝ) (j : J) (hβ : 0 < β2) (hA : 0 < A j)
    (hC : 0 ≤ C j) (hκ : 0 ≤ κbar) :
    β2 / (β2 + noise A C σbar2 β2 κbar j) ≤ 1 / (1 + A j) := by
  have hCk := mul_nonneg hC hκ
  have hs := mul_nonneg hA.le (sq_nonneg σbar2)
  rw [div_le_div_iff₀ (by unfold noise; nlinarith) (by linarith), noise]
  nlinarith

omit [Fintype J] [DecidableEq J] in
/-- **`ζⱼ < 1/(1 + Aⱼ)`** (Finding 51) when also `σ̄² ≠ 0`. Without it the cap can be attained:
`σ̄² = 0`, `κ̄ = 0` give `ζⱼ = 1/(1 + Aⱼ)` exactly. -/
theorem zeta_lt (A C : J → ℝ) (σbar2 β2 κbar : ℝ) (j : J) (hβ : 0 < β2) (hA : 0 < A j)
    (hC : 0 ≤ C j) (hκ : 0 ≤ κbar) (hσ : σbar2 ≠ 0) :
    β2 / (β2 + noise A C σbar2 β2 κbar j) < 1 / (1 + A j) := by
  have hCk := mul_nonneg hC hκ
  have hs := mul_pos hA (pow_pos (abs_pos.mpr hσ) 2)
  rw [sq_abs] at hs
  rw [div_lt_div_iff₀ (by unfold noise; nlinarith) (by linarith), noise]
  nlinarith

end Credibility.VcKappa
