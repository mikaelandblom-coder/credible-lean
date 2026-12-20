import Credibility.HigherMoments.VcKappa
import Credibility.Models.Layers
import Credibility.ForMathlib.Probability.Lyapunov
import Credibility.Core.BuhlmannStraub
import Credibility.Moments.CoreMoments
import Credibility.ForMathlib.Probability.CondExp
import Credibility.ForMathlib.Probability.Covariance

/-!
# Blending the variance with the mean (Finding 68, distribution-free)

A cohort's variance estimate `σ̂ⱼ²` has relative noise at least `2/(Tⱼ − 1)` at any volume
(Finding 51), so volume reaches `σⱼ²` only through the mean `X̄ⱼ`. Plan and numbers:
`notes/variance-blend.md`. This file proves its Lean targets (§7).

Moments, given the cohort (compound-Poisson profile: a cell of volume `wₜ` has variance
`σ²/wₜ`, third cumulant `κ₃/wₜ²`, fourth `κ₄/wₜ³`):

* `covariance_sigHat_mean`: `Cov(σ̂², X̄) = κ₃/W` for **any** volumes, `W = Σwₜ`
  (a corollary of `Cumulants.covariance_resVar_mean`);
* `coefC_ge`: the `κ₄` coefficient of `Var σ̂²` is `C ≥ 1/W` (Cauchy–Schwarz), so unequal
  volumes make `σ̂²` noisier than its total volume suggests (equality for equal volumes,
  `VcKappa.coefC_const`).

Frequency-only heterogeneity (cohorts differ only in claim rate `λⱼ`, common severity `Y ≥ 0`
with moments `m₁, m₂, m₄`):

* `zeta_lt_bestZ`: **Claim A**, `ζⱼ < Zⱼ`: the variance's credibility (`VcKappa.zeta_eq`) is
  below the mean's, given `m₂³ ≤ m₁²m₄`, `Aⱼ > 0`, `Cⱼ ≥ 1/Wⱼ`;
* `zeta_lt_bestZ_of_severity`: the same with `m₂³ ≤ m₁²m₄` from Lyapunov's inequality
  (`MeasureTheory.integral_sq_pow_three_le_of_nonneg`).

The joint blend of `(μⱼ, σⱼ²)` from `(X̄ⱼ, σ̂ⱼ²)` (Bühlmann & Gisler ch. 7, `CoreVector`):

* `bestZ_mulVec_rankOne`: **B2**, with a rank-one structure matrix `Λ = v·ℓℓᵀ` (in the
  frequency-only world `ℓ = (m₁, m₂)`), the blend's moves are proportional to `ℓ`:
  `σ̃ⱼ² − σ̂² = (m₂/m₁)(μ̃ⱼ − μ̂)`. The variance moves with the mean's credibility;
* `errVar_bestZ_fin_two`, `tendsto_mse_var`: **B3**, with a known collective, the MSE of the
  blend's `σⱼ²` coordinate tends to `δV/(δ + V)`, `δ = β² − γ²/τ² = β²(1 − ρ²)`, when the noise
  of `X̄ⱼ` and the covariance vanish and the noise of `σ̂ⱼ²` tends to `V`;
  `tendsto_mse_var_volume`: this happens as a cohort's volumes grow with fixed year shares,
  with `V = A(σ̄⁴ + β²)`. Volume resolves the share `ρ²` of the variances' spread fully, the
  rest only as the years allow.

The joint blend's gain for the mean (Finding 70):

* `errVar_bestZ_fin_two_zero_eq_bs_sub`: its MSE for `μⱼ` is Bühlmann–Straub's minus
  `(γs − τ²k)²/((τ² + s)D)`; `errVar_bestZ_fin_two_zero_eq_bs_iff`, `_lt_bs_iff`: no gain iff
  `γ/τ² = κ̄₃/σ̄²` (e.g. Tweedie `p = 1`, any prior);
* `errVar_bestZ_lt_bs_frequency`: a strict gain in the frequency-only world when `m₂² ≠ m₁m₃`;
  `errVar_bestZ_lt_bs_frequency_of_severity`: the same from a severity law (`m₂² ≠ m₁m₃` by
  Cauchy–Schwarz, unless `Y ∈ {0, c}` a.s.).

A variance that depends on the level (`σⱼ² = f(μⱼ)`, S115), noise given by conditional moments:

* `mse_affine_of_levelNoise`: the MSE of every affine predictor of `μⱼ` from the class's own cells
  depends on the noise only through `E σⱼ²`;
* `bsZ_mse_optimal_of_levelNoise`: so Bühlmann–Straub's `Z` with `σ̄² = E σⱼ²` is the best linear
  predictor, whatever the dependence. A weight built on the class's own `σⱼ²` is not linear.

The portfolio version (classes with levels `μⱼ`, uncorrelated; noise conditionally uncorrelated
across classes; `LevelNoisePortfolio`):

* `LevelNoisePortfolio.toEstimates`: the weighted means and levels are a `Core.Estimates` with
  `K = diag(τ² + E σⱼ²/Wⱼ)`, `L = τ²I`, so Core's results apply;
* `portEst_optimal_of_levelNoise`: the GLS collective is the best unbiased linear portfolio estimate;
* `bs_blend_optimal_of_levelNoise`: Bühlmann–Straub's blend (`zⱼ = τ²/(τ² + σ̄ⱼ²/Wⱼ)`,
  `credFactor_eq`) is the best linear unbiased predictor of `μⱼ` from all classes' estimates;
* `mse_cellLin`, `bs_blend_optimal_cells_of_levelNoise`: and from all classes' individual cells: a
  cell predictor is the cohort predictor plus uncorrelated within-class noise contrasts;
* `mse_vRule`: size belongs in the factor, not in the within-class weights (Finding 121);
  `mse_vRule_drift`, `mse_vRule_drift_lt_iff`: against a drifting level the factor's vertex moves to
  `ρz*` (Finding 122).
-/

open MeasureTheory ProbabilityTheory Finset Matrix Filter Topology

namespace Credibility.VarianceBlend

open Credibility.VcW Credibility.VcKappa

/-! ### Moments given the cohort -/

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `Σₜ wₜ(δₜₛ − wₛ/W)² = wₛ(1 − wₛ/W)`. -/
lemma sum_mul_sq_resCoef (w : ι → ℝ) (hW : ∑ r, w r ≠ 0) (s : ι) :
    ∑ t, w t * ((if t = s then 1 else 0) - w s / ∑ r, w r) ^ 2
      = w s * (1 - w s / ∑ r, w r) := by
  set W := ∑ r, w r
  have e : ∀ t, w t * ((if t = s then 1 else 0) - w s / W) ^ 2
      = (if t = s then w s * (1 - 2 * (w s / W)) else 0) + w t * (w s / W) ^ 2 := fun t => by
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl fun t _ => e t, sum_add_distrib, sum_ite_eq', ite_eq_left_of_eq_true _ _ (eq_true (mem_univ _)), ← sum_mul]
  field_simp
  ring

/-- **`Cov(σ̂², X̄) = κ₃/W` for any volumes** (Finding 68). Cells `Xₜ = L + eₜ` with any level `L`
in `L³` and centred noise in `L³` whose third moments vanish off the diagonal (e.g. independent
over years), with the compound-Poisson third cumulant `E eₜ³ = κ₃/wₜ²`, and squares uncorrelated
with the level. With positive volumes, `n ≥ 2` years, `X̄ = Σ (wₜ/W) Xₜ` and
`σ̂² = Σ wₜrₜ²/(n − 1)` (`VcW.sigHat`): the covariance is `κ₃/W`, whatever the year shares. A
corollary of `Cumulants.covariance_resVar_mean` with `cₜ = wₜ/(n − 1)`. -/
theorem covariance_sigHat_mean (e : ι → Ω → ℝ) (L : Ω → ℝ) (hL : ∀ t, MemLp (e t) 3 P)
    (hLv : MemLp L 3 P) (h0 : ∀ t, ∫ ω, e t ω ∂P = 0) (w : ι → ℝ) (hw : ∀ t, 0 < w t)
    (hn : 2 ≤ Fintype.card ι) (κ3 : ℝ)
    (h3 : ∀ t u v, ∫ ω, e t ω * e u ω * e v ω ∂P = if t = u ∧ u = v then κ3 / w t ^ 2 else 0)
    (hlev : ∀ t u, ∫ ω, e t ω * e u ω * (L ω - ∫ ω', L ω' ∂P) ∂P = 0) :
    covariance (fun ω => sigHat w fun t => L ω + e t ω)
      (fun ω => ∑ s, w s / (∑ r, w r) * (L ω + e s ω)) P = κ3 / ∑ r, w r := by
  set W := ∑ r, w r with hW_def
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hWp : 0 < W := sum_pos (fun r _ => hw r) univ_nonempty
  have hn1 : n - 1 ≠ 0 := card_sub_one_ne hn
  have ha : ∑ t, w t / W = 1 := by rw [← sum_div, div_self hWp.ne']
  have hfun : (fun ω => sigHat w fun t => L ω + e t ω)
      = fun ω => ∑ t, w t / (n - 1)
          * (L ω + e t ω - ∑ s, w s / W * (L ω + e s ω)) ^ 2 := by
    funext ω
    rw [sigHat, sum_div]
    exact sum_congr rfl fun t _ => by rw [resid]; ring
  rw [hfun, Cumulants.covariance_resVar_mean e L hL hLv h0 (fun t => κ3 / w t ^ 2) h3 hlev
    (fun s => w s / W) (fun t => w t / (n - 1)) ha]
  have inner : ∀ s, ∑ t, w t / (n - 1) * ((if t = s then 1 else 0) - w s / W) ^ 2
      = w s * (1 - w s / W) / (n - 1) := fun s => by
    rw [← sum_mul_sq_resCoef w hWp.ne' s, sum_div]
    exact sum_congr rfl fun t _ => by ring
  simp only [inner]
  have term : ∀ s, w s / W * (κ3 / w s ^ 2) * (w s * (1 - w s / W) / (n - 1))
      = κ3 / (W * (n - 1)) * (1 - w s / W) := fun s => by
    have := (hw s).ne'
    field_simp
  simp only [term, ← mul_sum, sum_sub_distrib, ha, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← hn_def]
  field_simp

/-- **`C ≥ 1/W`** (Finding 68): the `κ₄` coefficient of `Var σ̂²` (`VcKappa.coefC`) is at least
one over the total volume, for any positive volumes and `n ≥ 2` years. Cauchy–Schwarz:
`C = Σₜ (1 − aₜ)²/wₜ /(n − 1)²` and `Σ(1 − aₜ)²/wₜ ≥ (Σ(1 − aₜ))²/Σwₜ = (n − 1)²/W`.
Equality holds for equal volumes (`VcKappa.coefC_const`). -/
theorem coefC_ge (w : ι → ℝ) (hw : ∀ t, 0 < w t) (hn : 2 ≤ Fintype.card ι) :
    1 / ∑ r, w r ≤ coefC w := by
  set W := ∑ r, w r with hW_def
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hWp : 0 < W := sum_pos (fun r _ => hw r) univ_nonempty
  have hn1 : n - 1 ≠ 0 := card_sub_one_ne hn
  have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hC : coefC w = (∑ t, (1 - w t / W) ^ 2 / w t) / (n - 1) ^ 2 := by
    rw [coefC, sum_div]
    refine sum_congr rfl fun t _ => ?_
    have hG : sigForm w t t = (w t - w t * w t / W) / (n - 1) := by
      rw [eq_div_iff hn1, mul_comm, sigForm_mul w hWp.ne' hn t t, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    have := (hw t).ne'
    rw [hG]
    field_simp
  have hcs := sq_sum_div_le_sum_sq_div univ (fun t => 1 - w t / W) (fun t _ => hw t)
  have hsum : ∑ t, (1 - w t / W) = n - 1 := by
    rw [sum_sub_distrib, ← sum_div, div_self hWp.ne', sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [hsum, ← hW_def] at hcs
  rw [hC, le_div_iff₀ (by positivity)]
  calc 1 / W * (n - 1) ^ 2 = (n - 1) ^ 2 / W := by ring
    _ ≤ _ := hcs

end Moments

/-! ### Claim A: under a common severity the variance is less credible than the mean -/

section ClaimA

variable {J : Type*}

/-- **Claim A** (Finding 68): `ζⱼ < Zⱼ`. Cohorts differ only in claim rate `λⱼ`
(`E λ = Elam > 0`, `Var λ = Vlam > 0`) with a common severity of moments `m₁, m₂ > 0, m₄`. Then
`μⱼ = m₁λⱼ`, `σⱼ² = m₂λⱼ`, `κ₄ⱼ = m₄λⱼ`, so `τ² = m₁²Vlam`, `σ̄² = m₂Elam`, `β² = m₂²Vlam`,
`κ̄₄ = m₄Elam`. The mean's credibility is `Zⱼ = τ²/(τ² + σ̄²/Wⱼ)` (`Core.bestZ_of_diag`), the
variance's `ζⱼ = β²/(β² + Aⱼ(σ̄⁴ + β²) + Cⱼκ̄₄)` (`VcKappa.zeta_eq`). With `Aⱼ > 0`,
`Cⱼ ≥ 1/Wⱼ` (`coefC_ge`) and `m₂³ ≤ m₁²m₄` (Lyapunov), `ζⱼ < Zⱼ`, for any volumes and years. -/
theorem zeta_lt_bestZ (A C W : J → ℝ) (m₁ m₂ m₄ Elam Vlam : ℝ) (j : J) (hm₂ : 0 < m₂)
    (hE : 0 < Elam) (hV : 0 < Vlam) (hW : 0 < W j) (hA : 0 < A j) (hC : 1 / W j ≤ C j)
    (hly : m₂ ^ 3 ≤ m₁ ^ 2 * m₄) :
    m₂ ^ 2 * Vlam / (m₂ ^ 2 * Vlam + noise A C (m₂ * Elam) (m₂ ^ 2 * Vlam) (m₄ * Elam) j)
      < m₁ ^ 2 * Vlam / (m₁ ^ 2 * Vlam + m₂ * Elam / W j) := by
  have h3 : 0 < m₂ ^ 3 := pow_pos hm₂ 3
  have h14 : 0 < m₁ ^ 2 * m₄ := lt_of_lt_of_le h3 hly
  have hm1 : 0 < m₁ ^ 2 := by
    rcases (sq_nonneg m₁).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h14; exact absurd h14 (lt_irrefl 0)
  have hm4 : 0 < m₄ := pos_of_mul_pos_right h14 hm1.le
  have hC0 : 0 < C j := lt_of_lt_of_le (by positivity) hC
  -- `Cⱼ m₄ Elam ≥ m₄ Elam / Wⱼ`
  have hCk : m₄ * Elam / W j ≤ C j * (m₄ * Elam) := by
    rw [div_le_iff₀ hW]
    have := (div_le_iff₀ hW).1 (by simpa using hC : 1 / W j ≤ C j)
    nlinarith [mul_pos hm4 hE]
  have hAterm : 0 < A j * ((m₂ * Elam) ^ 2 + m₂ ^ 2 * Vlam) := by positivity
  have hN : 0 < noise A C (m₂ * Elam) (m₂ ^ 2 * Vlam) (m₄ * Elam) j := by
    unfold noise; positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  -- `β²σ̄²/W < τ²(A(σ̄⁴ + β²) + Cκ̄₄)`
  have key : m₂ ^ 2 * Vlam * (m₂ * Elam / W j)
      < m₁ ^ 2 * Vlam * noise A C (m₂ * Elam) (m₂ ^ 2 * Vlam) (m₄ * Elam) j := by
    unfold noise
    have e1 : m₂ ^ 2 * Vlam * (m₂ * Elam / W j) = Vlam * (m₂ ^ 3 * Elam / W j) := by ring
    have e2 : m₂ ^ 3 * Elam / W j ≤ m₁ ^ 2 * (m₄ * Elam / W j) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hW]
      nlinarith
    have e3 : m₁ ^ 2 * (m₄ * Elam / W j) ≤ m₁ ^ 2 * (C j * (m₄ * Elam)) :=
      mul_le_mul_of_nonneg_left hCk hm1.le
    rw [e1]
    nlinarith [mul_pos (mul_pos hm1 hV) hAterm]
  nlinarith

/-- **Claim A from the severity law** (Finding 68): with a severity `Y ≥ 0` in `L⁴` with
`E Y² > 0`, the moments `mₖ = E Yᵏ` satisfy Lyapunov's `m₂³ ≤ m₁²m₄`
(`MeasureTheory.integral_sq_pow_three_le_of_nonneg`), so `ζⱼ < Zⱼ` (`zeta_lt_bestZ`). -/
theorem zeta_lt_bestZ_of_severity {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (Y : Ω → ℝ) (hY0 : 0 ≤ Y) (hY : MemLp Y 4 Q)
    (hm₂ : 0 < ∫ ω, Y ω ^ 2 ∂Q) (A C W : J → ℝ) (Elam Vlam : ℝ) (j : J) (hE : 0 < Elam)
    (hV : 0 < Vlam) (hW : 0 < W j) (hA : 0 < A j) (hC : 1 / W j ≤ C j) :
    (∫ ω, Y ω ^ 2 ∂Q) ^ 2 * Vlam / ((∫ ω, Y ω ^ 2 ∂Q) ^ 2 * Vlam
        + noise A C ((∫ ω, Y ω ^ 2 ∂Q) * Elam) ((∫ ω, Y ω ^ 2 ∂Q) ^ 2 * Vlam)
          ((∫ ω, Y ω ^ 4 ∂Q) * Elam) j)
      < (∫ ω, Y ω ∂Q) ^ 2 * Vlam / ((∫ ω, Y ω ∂Q) ^ 2 * Vlam + (∫ ω, Y ω ^ 2 ∂Q) * Elam / W j) :=
  zeta_lt_bestZ A C W _ _ _ Elam Vlam j hm₂ hE hV hW hA hC
    (integral_sq_pow_three_le_of_nonneg hY0 hY)

end ClaimA

/-! ### B2: a rank-one structure matrix moves the variance with the mean -/

section RankOne

open Credibility.CoreVector

variable {J P : Type*} [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

/-- **B2, rank one** (Finding 68). Multidimensional Bühlmann–Straub
(`CoreVector.moments_bestZ_buhlmannGisler`: independent cohorts, `Var(μ̂ⱼ) = Λ + Sⱼ`, level
covariance `Λ`) with a rank-one structure matrix `Λ = v·ℓℓᵀ`. Then for every deviation `x`
(e.g. `μ̂ⱼ − μ̂`) the blend's move `Zⱼx` is a multiple of `ℓ`: `ℓ_q (Zⱼx)_p = ℓ_p (Zⱼx)_q`. In the
frequency-only world `ℓ = (m₁, m₂)` (`μⱼ = m₁λⱼ`, `σⱼ² = m₂λⱼ`), so
`σ̃ⱼ² − σ̂² = (m₂/m₁)(μ̃ⱼ − μ̂)`: the variance moves exactly with the mean's credibility, with no
rule imposed. -/
theorem bestZ_mulVec_rankOne [Nonempty J] {K L : Matrix (J × P) (J × P) ℝ}
    (hK : K.PosDef) (hb : IsCohortBlockDiag K) (hL : Lᵀ = L) (hLb : IsCohortBlockDiag L)
    {Λ : Matrix P P ℝ} {S : J → Matrix P P ℝ} (hKj : ∀ j, blk K j = Λ + S j)
    (hLj : ∀ j, blk L j = Λ) {i j : J} (hij : i ≠ j) (v : ℝ) (ℓ : P → ℝ)
    (hΛ : Λ = v • vecMulVec ℓ ℓ) (x : P → ℝ) (p q : P) :
    ℓ q * ((moments K L j).bestZ *ᵥ x) p = ℓ p * ((moments K L j).bestZ *ᵥ x) q := by
  rw [moments_bestZ_buhlmannGisler hK hb hL hLb hKj hLj hij]
  set M := (Λ + S j)⁻¹
  have h : ∀ r, ((Λ * M) *ᵥ x) r = ℓ r * (v * (ℓ ᵥ* M) ⬝ᵥ x) := fun r => by
    rw [← mulVec_mulVec, hΛ, smul_mulVec, vecMulVec_mulVec, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    simp only [op_smul_eq_mul, dotProduct_mulVec]
    ring
  rw [h p, h q]
  ring

end RankOne

/-! ### B3: large volume, with a known collective -/

section LargeVolume

open Credibility.Layers

/-- The MSE of the joint blend's second coordinate (`σⱼ²`) with a known collective
(`Layers.layerMoments`): levels `Λ = [[τ², γ], [γ, β²]]`, noise `N = [[s, k], [k, v]]`, and the
best matrix `Zⱼ = Λ(Λ + N)⁻¹`. It is `β² − ℓᵀ(Λ + N)⁻¹ℓ` with `ℓ = (γ, β²)`, written out. -/
theorem errVar_bestZ_fin_two (τ2 γ β2 s k v : ℝ)
    (hD : (τ2 + s) * (β2 + v) - (γ + k) ^ 2 ≠ 0) :
    (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).errVar
        (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).bestZ 1 1
      = β2 - ((β2 + v) * γ ^ 2 - 2 * (γ + k) * γ * β2 + (τ2 + s) * β2 ^ 2)
          / ((τ2 + s) * (β2 + v) - (γ + k) ^ 2) := by
  set D := (τ2 + s) * (β2 + v) - (γ + k) ^ 2
  have hG : !![τ2, γ; γ, β2] + !![s, k; k, v] = !![τ2 + s, γ + k; γ + k, β2 + v] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hinv : (!![τ2 + s, γ + k; γ + k, β2 + v])⁻¹
      = !![(β2 + v) / D, -(γ + k) / D; -(γ + k) / D, (τ2 + s) / D] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
  simp only [layerMoments, VecBlendMoments.errVar, VecBlendMoments.bestZ, VecBlendMoments.gap,
    VecBlendMoments.cross, VecBlendMoments.varRest, sub_zero, add_zero, transpose_zero]
  rw [hG, hinv]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- **B3, large volume** (Finding 68). With a known collective, levels
`Λ = [[τ², γ], [γ, β²]]` positive definite (`τ² > 0`, `δ = β² − γ²/τ² > 0`), and noise
`N = [[s, k], [k, v]]` along a filter with `s, k → 0` (the noise of `X̄ⱼ` and `Cov(X̄ⱼ, σ̂ⱼ²)`,
`σ̄²/Wⱼ` and `κ̄₃/Wⱼ`) and `v → V > 0` (the noise of `σ̂ⱼ²`), the MSE of the joint blend's `σⱼ²`
tends to `δV/(δ + V)`. Here `δ = β²(1 − ρ²)`, `ρ = γ/(τβ)`: the mean pins down the share `ρ²` of
the variances' spread; the rest is blended with `σ̂ⱼ²` at the noise `V` the years leave. -/
theorem tendsto_mse_var {α : Type*} {l : Filter α} (τ2 γ β2 V : ℝ) (s k v : α → ℝ)
    (hτ : 0 < τ2) (hδ : 0 < β2 - γ ^ 2 / τ2) (hV : 0 < V) (hs : Tendsto s l (𝓝 0))
    (hk : Tendsto k l (𝓝 0)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun x => (layerMoments !![τ2, γ; γ, β2] !![s x, k x; k x, v x]).errVar
        (layerMoments !![τ2, γ; γ, β2] !![s x, k x; k x, v x]).bestZ 1 1) l
      (𝓝 ((β2 - γ ^ 2 / τ2) * V / ((β2 - γ ^ 2 / τ2) + V))) := by
  set D : α → ℝ := fun x => (τ2 + s x) * (β2 + v x) - (γ + k x) ^ 2
  have hD0 : 0 < (τ2 + 0) * (β2 + V) - (γ + 0) ^ 2 := by
    have : γ ^ 2 < τ2 * β2 := by
      have := mul_lt_mul_of_pos_left hδ hτ
      rwa [mul_sub, mul_div_cancel₀ _ hτ.ne', mul_zero, sub_pos] at this
    nlinarith
  have hDt : Tendsto D l (𝓝 ((τ2 + 0) * (β2 + V) - (γ + 0) ^ 2)) :=
    ((tendsto_const_nhds.add hs).mul (tendsto_const_nhds.add hv)).sub
      ((tendsto_const_nhds.add hk).pow 2)
  have hev : ∀ᶠ x in l, D x ≠ 0 := (hDt.eventually (lt_mem_nhds hD0)).mono fun _ h => h.ne'
  have hlim : Tendsto (fun x => β2 - ((β2 + v x) * γ ^ 2 - 2 * (γ + k x) * γ * β2
      + (τ2 + s x) * β2 ^ 2) / D x) l (𝓝 (β2 - ((β2 + V) * γ ^ 2 - 2 * (γ + 0) * γ * β2
      + (τ2 + 0) * β2 ^ 2) / ((τ2 + 0) * (β2 + V) - (γ + 0) ^ 2))) := by
    refine tendsto_const_nhds.sub (Tendsto.div ?_ hDt hD0.ne')
    exact (((tendsto_const_nhds.add hv).mul tendsto_const_nhds).sub
      (((tendsto_const_nhds.mul (tendsto_const_nhds.add hk)).mul tendsto_const_nhds).mul
        tendsto_const_nhds)).add ((tendsto_const_nhds.add hs).mul tendsto_const_nhds)
  have hval : β2 - ((β2 + V) * γ ^ 2 - 2 * (γ + 0) * γ * β2 + (τ2 + 0) * β2 ^ 2)
      / ((τ2 + 0) * (β2 + V) - (γ + 0) ^ 2)
      = (β2 - γ ^ 2 / τ2) * V / ((β2 - γ ^ 2 / τ2) + V) := by
    have h1 : (β2 - γ ^ 2 / τ2) + V ≠ 0 := by linarith
    have h2 : τ2 * (β2 + V) - γ ^ 2 ≠ 0 := by simpa using hD0.ne'
    have h3 : β2 * τ2 - γ ^ 2 + V * τ2 ≠ 0 := by
      intro h; apply h2; linarith
    have hτ' := hτ.ne'
    simp only [add_zero]
    rw [show β2 - γ ^ 2 / τ2 + V = (τ2 * (β2 + V) - γ ^ 2) / τ2 by field_simp; ring,
      show β2 - γ ^ 2 / τ2 = (τ2 * β2 - γ ^ 2) / τ2 by field_simp, div_mul_eq_mul_div,
      div_div_div_cancel_right₀ hτ', eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
    ring
  rw [← hval]
  refine hlim.congr' (hev.mono fun x hx => ?_)
  exact (errVar_bestZ_fin_two τ2 γ β2 (s x) (k x) (v x) hx).symm

/-- **B3 along growing volume** (Finding 68): scale a cohort's volumes by `c → ∞` with fixed year
shares. Then `Var X̄ⱼ = σ̄²/(cW)`, `Cov(X̄ⱼ, σ̂ⱼ²) = κ̄₃/(cW)` (`covariance_sigHat_mean`), and
`Var σ̂ⱼ² = A(σ̄⁴ + β²) + (C/c)κ̄₄` (`A = 2/(T − 1)` at any volume, `VcKappa.coefA_eq`;
`C(cw) = C(w)/c`, `VcKappa.coefC_smul`). The MSE of the joint blend's `σⱼ²` tends to
`δV/(δ + V)` with `V = A(σ̄⁴ + β²)`, `δ = β²(1 − ρ²)`: not to 0, as the years cap it. -/
theorem tendsto_mse_var_volume (τ2 γ β2 σbar2 κ3 κ4 A C W : ℝ) (hτ : 0 < τ2)
    (hδ : 0 < β2 - γ ^ 2 / τ2) (hV : 0 < A * (σbar2 ^ 2 + β2)) (hW : 0 < W) :
    Tendsto (fun c : ℝ =>
        (layerMoments !![τ2, γ; γ, β2] !![σbar2 / (c * W), κ3 / (c * W);
          κ3 / (c * W), A * (σbar2 ^ 2 + β2) + C / c * κ4]).errVar
        (layerMoments !![τ2, γ; γ, β2] !![σbar2 / (c * W), κ3 / (c * W);
          κ3 / (c * W), A * (σbar2 ^ 2 + β2) + C / c * κ4]).bestZ 1 1) atTop
      (𝓝 ((β2 - γ ^ 2 / τ2) * (A * (σbar2 ^ 2 + β2))
        / ((β2 - γ ^ 2 / τ2) + A * (σbar2 ^ 2 + β2)))) := by
  have hcW : Tendsto (fun c : ℝ => c * W) atTop atTop := tendsto_id.atTop_mul_const hW
  have hv : Tendsto (fun c : ℝ => A * (σbar2 ^ 2 + β2) + C / c * κ4) atTop
      (𝓝 (A * (σbar2 ^ 2 + β2))) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_id |>.mul_const κ4)
  exact tendsto_mse_var τ2 γ β2 _ _ _ _ hτ hδ hV (tendsto_const_nhds.div_atTop hcW)
    (tendsto_const_nhds.div_atTop hcW) hv

end LargeVolume

section MeanGain

open Credibility.Layers

/-- The MSE of the joint blend's first coordinate (`μⱼ`) with a known collective
(`Layers.layerMoments`): levels `Λ = [[τ², γ], [γ, β²]]`, noise `N = [[s, k], [k, v]]`. It is
`τ² − ℓᵀ(Λ + N)⁻¹ℓ` with `ℓ = (τ², γ)`, written out. -/
theorem errVar_bestZ_fin_two_zero (τ2 γ β2 s k v : ℝ)
    (hD : (τ2 + s) * (β2 + v) - (γ + k) ^ 2 ≠ 0) :
    (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).errVar
        (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).bestZ 0 0
      = τ2 - ((β2 + v) * τ2 ^ 2 - 2 * (γ + k) * τ2 * γ + (τ2 + s) * γ ^ 2)
          / ((τ2 + s) * (β2 + v) - (γ + k) ^ 2) := by
  set D := (τ2 + s) * (β2 + v) - (γ + k) ^ 2
  have hG : !![τ2, γ; γ, β2] + !![s, k; k, v] = !![τ2 + s, γ + k; γ + k, β2 + v] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hinv : (!![τ2 + s, γ + k; γ + k, β2 + v])⁻¹
      = !![(β2 + v) / D, -(γ + k) / D; -(γ + k) / D, (τ2 + s) / D] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
  simp only [layerMoments, VecBlendMoments.errVar, VecBlendMoments.bestZ, VecBlendMoments.gap,
    VecBlendMoments.cross, VecBlendMoments.varRest, sub_zero, add_zero, transpose_zero]
  rw [hG, hinv]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- **The gain of the joint blend for the mean** (Finding 70). With a known collective, the MSE
of the joint blend's `μⱼ` is Bühlmann–Straub's `τ²s/(τ² + s)` (`s = σ̄²/Wⱼ`, the noise of `X̄ⱼ`)
minus `(γs − τ²k)²/((τ² + s)D)`, where `k = κ̄₃/Wⱼ` is `Cov(X̄ⱼ, σ̂ⱼ²)` and `D` the determinant of
`Var(X̄ⱼ, σ̂ⱼ²)`. The gain is the squared partial covariance of `μⱼ` and `σ̂ⱼ²` given `X̄ⱼ`. -/
theorem errVar_bestZ_fin_two_zero_eq_bs_sub (τ2 γ β2 s k v : ℝ) (hs : τ2 + s ≠ 0)
    (hD : (τ2 + s) * (β2 + v) - (γ + k) ^ 2 ≠ 0) :
    (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).errVar
        (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).bestZ 0 0
      = τ2 * s / (τ2 + s)
          - (γ * s - τ2 * k) ^ 2 / ((τ2 + s) * ((τ2 + s) * (β2 + v) - (γ + k) ^ 2)) := by
  rw [errVar_bestZ_fin_two_zero τ2 γ β2 s k v hD]
  generalize hDv : (τ2 + s) * (β2 + v) - (γ + k) ^ 2 = D at hD ⊢
  field_simp
  rw [← hDv]
  ring

/-- **When the variance helps the mean** (Finding 70). With `τ² + s > 0` and `Var(X̄ⱼ, σ̂ⱼ²)`
positive definite (`D > 0`), the joint blend's MSE for `μⱼ` equals Bühlmann–Straub's iff
`γs = τ²k`, i.e. `γ/τ² = κ̄₃/σ̄²`: the slope of the variance on the level across classes equals
the slope of the noise covariance within a class. Otherwise it is strictly smaller
(`errVar_bestZ_fin_two_zero_lt_bs_iff`). In a Tweedie world with `p = 1` (over-dispersed Poisson:
`σ² = φμ`, `κ₃ = φ²μ`) the slopes agree for **every** distribution of the levels. -/
theorem errVar_bestZ_fin_two_zero_eq_bs_iff (τ2 γ β2 s k v : ℝ) (hs : 0 < τ2 + s)
    (hD : 0 < (τ2 + s) * (β2 + v) - (γ + k) ^ 2) :
    (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).errVar
        (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).bestZ 0 0 = τ2 * s / (τ2 + s)
      ↔ γ * s = τ2 * k := by
  rw [errVar_bestZ_fin_two_zero_eq_bs_sub τ2 γ β2 s k v hs.ne' hD.ne', sub_eq_self,
    div_eq_zero_iff, or_iff_left (mul_pos hs hD).ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- The strict form of `errVar_bestZ_fin_two_zero_eq_bs_iff` (Finding 70). -/
theorem errVar_bestZ_fin_two_zero_lt_bs_iff (τ2 γ β2 s k v : ℝ) (hs : 0 < τ2 + s)
    (hD : 0 < (τ2 + s) * (β2 + v) - (γ + k) ^ 2) :
    (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).errVar
        (layerMoments !![τ2, γ; γ, β2] !![s, k; k, v]).bestZ 0 0 < τ2 * s / (τ2 + s)
      ↔ γ * s ≠ τ2 * k := by
  rw [errVar_bestZ_fin_two_zero_eq_bs_sub τ2 γ β2 s k v hs.ne' hD.ne', sub_lt_self_iff,
    ← sub_ne_zero]
  constructor
  · intro h h0; rw [h0] at h; simp at h
  · intro h; exact div_pos (sq_pos_iff.mpr h) (mul_pos hs hD)

/-- **Frequency-only heterogeneity** (Finding 70, the world of Claim A): cohorts differ only in
claim rate (`τ² = m₁²Vλ`, `γ = m₁m₂Vλ`, `s = m₂Eλ/W`, `k = m₃Eλ/W`). Then the joint blend beats
Bühlmann–Straub for the mean strictly iff `m₂² ≠ m₁m₃`, which holds for every severity not a.s. in `{0, c}`
(`m₂² ≤ m₁m₃` by Cauchy–Schwarz; `errVar_bestZ_lt_bs_frequency_of_severity`). The gain is small (0.3–5% of the MSE in
`notes/variance-blend.md` §8): the signal is the claim count, which `σ̂ⱼ²` only proxies. -/
theorem errVar_bestZ_lt_bs_frequency (m₁ m₂ m₃ Elam Vlam W β2 v : ℝ) (hm₁ : 0 < m₁)
    (hE : 0 < Elam) (hV : 0 < Vlam) (hW : 0 < W) (hm : m₂ ^ 2 ≠ m₁ * m₃)
    (hs : 0 < m₁ ^ 2 * Vlam + m₂ * Elam / W)
    (hD : 0 < (m₁ ^ 2 * Vlam + m₂ * Elam / W) * (β2 + v)
      - (m₁ * m₂ * Vlam + m₃ * Elam / W) ^ 2) :
    (layerMoments !![m₁ ^ 2 * Vlam, m₁ * m₂ * Vlam; m₁ * m₂ * Vlam, β2]
        !![m₂ * Elam / W, m₃ * Elam / W; m₃ * Elam / W, v]).errVar
      (layerMoments !![m₁ ^ 2 * Vlam, m₁ * m₂ * Vlam; m₁ * m₂ * Vlam, β2]
        !![m₂ * Elam / W, m₃ * Elam / W; m₃ * Elam / W, v]).bestZ 0 0
      < m₁ ^ 2 * Vlam * (m₂ * Elam / W) / (m₁ ^ 2 * Vlam + m₂ * Elam / W) := by
  rw [errVar_bestZ_fin_two_zero_lt_bs_iff _ _ _ _ _ _ hs hD]
  intro h
  apply hm
  have h' : m₁ * Vlam * Elam / W * (m₂ ^ 2 - m₁ * m₃) = 0 := by
    rw [← sub_eq_zero] at h; rw [← h]; ring
  have hc : m₁ * Vlam * Elam / W ≠ 0 := by positivity
  linarith [(mul_eq_zero.mp h').resolve_left hc]

/-- **Frequency-only heterogeneity from the severity law** (Finding 70): the hypothesis
`m₂² ≠ m₁m₃` of `errVar_bestZ_lt_bs_frequency` is Cauchy–Schwarz for the moments `mₖ = E Yᵏ` of a
severity `Y ≥ 0` in `L³` with `E Y > 0` (`MeasureTheory.sq_integral_sq_lt_of_nonneg`). It needs one
plain non-degeneracy assumption: `Y` is not almost surely `0` or `c = E Y²/E Y` (a severity that
is a.s. positive and not a.s. constant qualifies); for such two-point laws `m₂² = m₁m₃` and the
gain is zero (`errVar_bestZ_fin_two_zero_eq_bs_iff`). -/
theorem errVar_bestZ_lt_bs_frequency_of_severity {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (Y : Ω → ℝ) (hY0 : 0 ≤ Y) (hY : MemLp Y 3 Q)
    (hm₁ : 0 < ∫ ω, Y ω ∂Q)
    (hnd : ¬ ∀ᵐ ω ∂Q, Y ω = 0 ∨ Y ω * ∫ ω, Y ω ∂Q = ∫ ω, Y ω ^ 2 ∂Q)
    (Elam Vlam W β2 v : ℝ) (hE : 0 < Elam) (hV : 0 < Vlam) (hW : 0 < W)
    (hs : 0 < (∫ ω, Y ω ∂Q) ^ 2 * Vlam + (∫ ω, Y ω ^ 2 ∂Q) * Elam / W)
    (hD : 0 < ((∫ ω, Y ω ∂Q) ^ 2 * Vlam + (∫ ω, Y ω ^ 2 ∂Q) * Elam / W) * (β2 + v)
      - ((∫ ω, Y ω ∂Q) * (∫ ω, Y ω ^ 2 ∂Q) * Vlam + (∫ ω, Y ω ^ 3 ∂Q) * Elam / W) ^ 2) :
    (layerMoments !![(∫ ω, Y ω ∂Q) ^ 2 * Vlam, (∫ ω, Y ω ∂Q) * (∫ ω, Y ω ^ 2 ∂Q) * Vlam;
          (∫ ω, Y ω ∂Q) * (∫ ω, Y ω ^ 2 ∂Q) * Vlam, β2]
        !![(∫ ω, Y ω ^ 2 ∂Q) * Elam / W, (∫ ω, Y ω ^ 3 ∂Q) * Elam / W;
          (∫ ω, Y ω ^ 3 ∂Q) * Elam / W, v]).errVar
      (layerMoments !![(∫ ω, Y ω ∂Q) ^ 2 * Vlam, (∫ ω, Y ω ∂Q) * (∫ ω, Y ω ^ 2 ∂Q) * Vlam;
          (∫ ω, Y ω ∂Q) * (∫ ω, Y ω ^ 2 ∂Q) * Vlam, β2]
        !![(∫ ω, Y ω ^ 2 ∂Q) * Elam / W, (∫ ω, Y ω ^ 3 ∂Q) * Elam / W;
          (∫ ω, Y ω ^ 3 ∂Q) * Elam / W, v]).bestZ 0 0
      < (∫ ω, Y ω ∂Q) ^ 2 * Vlam * ((∫ ω, Y ω ^ 2 ∂Q) * Elam / W)
        / ((∫ ω, Y ω ∂Q) ^ 2 * Vlam + (∫ ω, Y ω ^ 2 ∂Q) * Elam / W) :=
  errVar_bestZ_lt_bs_frequency _ _ _ Elam Vlam W β2 v hm₁ hE hV hW
    (sq_integral_sq_lt_of_nonneg hY0 hY hm₁ hnd).ne hs hD

end MeanGain

/-! ### Counts against totals (Finding 70's practical conclusion) -/

section CountsVsTotals

/-- **Less noise, same level variance: a smaller shrinkage MSE, by at most the noise ratio.** With
`τ² > 0`, noise `v > 0` and a noise ratio `r > 1`, the known-collective Bühlmann–Straub MSE
`τ²v/(τ² + v)` with noise `v/r` is strictly below the one with noise `v`, and the latter is at most
`r` times the former. Both are `Core`'s `z = τ²/(τ² + v)` at the two noises. -/
theorem shrinkMse_div_lt_le (τ2 v r : ℝ) (hτ : 0 < τ2) (hv : 0 < v) (hr : 1 < r) :
    τ2 * (v / r) / (τ2 + v / r) < τ2 * v / (τ2 + v) ∧
      τ2 * v / (τ2 + v) ≤ r * (τ2 * (v / r) / (τ2 + v / r)) := by
  have hr0 : 0 < r := by linarith
  have h1 : 0 < τ2 + v := by positivity
  have h2 : 0 < τ2 + v / r := by positivity
  have e : τ2 * (v / r) / (τ2 + v / r) = τ2 * v / (r * τ2 + v) := by
    field_simp
  rw [e]
  have h3 : 0 < r * τ2 + v := by positivity
  constructor
  · rw [div_lt_div_iff₀ h3 h1]
    nlinarith [mul_pos hτ hv, mul_pos (mul_pos hτ hτ) hv, sub_pos.2 hr]
  · rw [div_le_iff₀ h1, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ h3]
    nlinarith [mul_pos (mul_pos (mul_pos hτ hv) hv) (sub_pos.2 hr)]

/-- **Frequency-only world: Bühlmann–Straub on the counts times `m₁` beats Bühlmann–Straub on the
totals by the factor `r₂ = m₂/m₁²` in the noise** (Finding 70, practical conclusion;
`notes/variance-blend.md` §2, §8). Cohorts differ only in claim rate (`Var λ = Vλ > 0`), with a
common severity (`E Y = m₁`, `E Y² = m₂`, `m₁² < m₂`: not constant). Per unit of volume the totals
`X̄ⱼ` have noise `m₂ Eλ/Wⱼ` and the counts times `m₁` have noise `m₁² Eλ/Wⱼ` (Poisson), the same level
variance `τ² = m₁²Vλ`. Any volumes `Wⱼ`, any portfolio (`J ≥ 2`): every cohort's credibility factor
is strictly higher on the counts (`Core.bestZ_of_diag`), the counts' noise is the totals' noise
divided by `r₂`, and the known-collective MSE is strictly smaller on the counts and at most `r₂`
times smaller. The weights are `Core`'s, so the statement holds for the GLS collective's `z`. -/
theorem bs_counts_lt_totals {J : Type*} [Fintype J] [DecidableEq J] (hJ : 1 < Fintype.card J)
    (m₁ m₂ Elam Vlam : ℝ) (W : J → ℝ) (hm₁ : 0 < m₁) (hm : m₁ ^ 2 < m₂) (hE : 0 < Elam)
    (hV : 0 < Vlam) (hW : ∀ j, 0 < W j) (j : J) :
    m₁ ^ 2 * Elam / W j = (m₂ * Elam / W j) / (m₂ / m₁ ^ 2) ∧
    (Core.moments (diagonal fun j => m₁ ^ 2 * Vlam + m₂ * Elam / W j) (m₁ ^ 2 * Vlam)
        (fun j => m₂ * Elam / W j) j).bestZ
      < (Core.moments (diagonal fun j => m₁ ^ 2 * Vlam + m₁ ^ 2 * Elam / W j) (m₁ ^ 2 * Vlam)
        (fun j => m₁ ^ 2 * Elam / W j) j).bestZ ∧
    (m₁ ^ 2 * Vlam * (m₁ ^ 2 * Elam / W j) / (m₁ ^ 2 * Vlam + m₁ ^ 2 * Elam / W j)
        < m₁ ^ 2 * Vlam * (m₂ * Elam / W j) / (m₁ ^ 2 * Vlam + m₂ * Elam / W j) ∧
      m₁ ^ 2 * Vlam * (m₂ * Elam / W j) / (m₁ ^ 2 * Vlam + m₂ * Elam / W j)
        ≤ m₂ / m₁ ^ 2 * (m₁ ^ 2 * Vlam * (m₁ ^ 2 * Elam / W j)
          / (m₁ ^ 2 * Vlam + m₁ ^ 2 * Elam / W j))) := by
  have hm1 : 0 < m₁ ^ 2 := by positivity
  have hm2 : 0 < m₂ := by linarith
  have hW' := hW j
  have hr : 1 < m₂ / m₁ ^ 2 := by rw [lt_div_iff₀ hm1]; linarith
  have hτ : 0 < m₁ ^ 2 * Vlam := by positivity
  have hvN : ∀ i, 0 < m₁ ^ 2 * Elam / W i := fun i => by have := hW i; positivity
  have hvT : ∀ i, 0 < m₂ * Elam / W i := fun i => by have := hW i; positivity
  have hnoise : m₁ ^ 2 * Elam / W j = (m₂ * Elam / W j) / (m₂ / m₁ ^ 2) := by
    field_simp
  refine ⟨hnoise, ?_, ?_⟩
  · rw [Core.bestZ_of_diag rfl (fun i => by have := hvT i; positivity) hJ,
      Core.bestZ_of_diag rfl (fun i => by have := hvN i; positivity) hJ]
    have hT := hvT j
    have hN := hvN j
    have hlt : m₁ ^ 2 * Elam / W j < m₂ * Elam / W j := by
      rw [div_lt_div_iff_of_pos_right hW']; nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have := shrinkMse_div_lt_le (m₁ ^ 2 * Vlam) (m₂ * Elam / W j) (m₂ / m₁ ^ 2) hτ (hvT j) hr
    rw [← hnoise] at this
    exact this

end CountsVsTotals

/-! ### A level-dependent variance (Finding 69, S115) -/

section LevelNoise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]

omit [Fintype ι] in
/-- Conditional second moments `E[eₜeₛ | m] = δₜₛ S/wₜ` integrate to `δₜₛ E[S]/wₜ`. -/
lemma integral_mul_noise (hm : m ≤ mΩ) {e : ι → Ω → ℝ} {S : Ω → ℝ} (w : ι → ℝ)
    (h2 : ∀ t s, P[fun ω => e t ω * e s ω | m] =ᵐ[P] fun ω => if t = s then S ω / w t else 0)
    (t s : ι) : ∫ ω, e t ω * e s ω ∂P = if t = s then (∫ ω, S ω ∂P) / w t else 0 := by
  rw [← integral_condExp hm, integral_congr_ae (h2 t s)]
  split_ifs <;> simp [integral_div]

/-- **A level-dependent noise enters every linear predictor only through its mean** (Finding 69).
One class, years `t` with volumes `wₜ`, cells `Xₜ = L + eₜ`: level `L`, noise `eₜ` with
conditional moments given a σ-algebra `m` that knows the level: `E[eₜ | m] = 0`,
`E[eₜeₛ | m] = δₜₛ S/wₜ`. The class's variance `S` (`σⱼ²`) is **any** random variable: it may be a
function of the level (`σⱼ² = φμⱼᵖ`) or depend on it in any other way. Then every affine predictor
`a + Σₜ cₜXₜ` of `L` has MSE

  `(a + (Σc − 1)E L)² + (Σc − 1)² Var L + Σₜ cₜ² E[S]/wₜ`,

the formula of the Bühlmann–Straub world with the constant variance `σ̄² = E S`. The dependence of
`S` on `L` does not enter: the noise is conditionally centred, so it is uncorrelated with the level
(`integral_mul_eq_zero_of_condExp`), and conditionally uncorrelated across years. -/
theorem mse_affine_of_levelNoise (hm : m ≤ mΩ) {L S : Ω → ℝ} {e : ι → Ω → ℝ} (w : ι → ℝ)
    (hL : StronglyMeasurable[m] L) (hL2 : MemLp L 2 P) (he2 : ∀ t, MemLp (e t) 2 P)
    (h1 : ∀ t, P[e t | m] =ᵐ[P] 0)
    (h2 : ∀ t s, P[fun ω => e t ω * e s ω | m] =ᵐ[P] fun ω => if t = s then S ω / w t else 0)
    (a : ℝ) (c : ι → ℝ) :
    ∫ ω, (a + ∑ t, c t * (L ω + e t ω) - L ω) ^ 2 ∂P
      = (a + (∑ t, c t - 1) * ∫ ω, L ω ∂P) ^ 2 + (∑ t, c t - 1) ^ 2 * Var[L; P]
        + ∑ t, c t ^ 2 * ((∫ ω, S ω ∂P) / w t) := by
  set s := ∑ t, c t
  have hLi : Integrable L P := hL2.integrable one_le_two
  have hei : ∀ t, Integrable (e t) P := fun t => (he2 t).integrable one_le_two
  have he0 : ∀ t, ∫ ω, e t ω ∂P = 0 := fun t => by
    rw [← integral_condExp hm, integral_congr_ae (h1 t)]; simp
  have hLe : ∀ t, ∫ ω, L ω * e t ω ∂P = 0 := fun t =>
    integral_mul_eq_zero_of_condExp hm hL (hL2.integrable_mul (he2 t)) ((he2 t).integrable one_le_two) (h1 t)
  have hee := integral_mul_noise hm w h2
  have hLL : Integrable (fun ω => L ω ^ 2) P := hL2.integrable_sq
  have key : ∀ ω, (a + ∑ t, c t * (L ω + e t ω) - L ω) ^ 2
      = (a ^ 2 + 2 * a * (s - 1) * L ω + (s - 1) ^ 2 * L ω ^ 2)
        + ∑ t, (2 * a * c t * e t ω + 2 * (s - 1) * c t * (L ω * e t ω))
        + ∑ t, ∑ u, c t * c u * (e t ω * e u ω) := fun ω => by
    have hsum : ∑ t, c t * (L ω + e t ω) = s * L ω + ∑ t, c t * e t ω := by
      simp only [mul_add, sum_add_distrib, s, sum_mul]
    rw [hsum]
    have hB : (∑ t, c t * e t ω) ^ 2 = ∑ t, ∑ u, c t * c u * (e t ω * e u ω) := by
      rw [sq, sum_mul_sum]; refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring
    have hAB : ∑ t, (2 * a * c t * e t ω + 2 * (s - 1) * c t * (L ω * e t ω))
        = 2 * (a + (s - 1) * L ω) * ∑ t, c t * e t ω := by
      rw [mul_sum]; refine sum_congr rfl fun t _ => by ring
    rw [hAB, ← hB]; ring
  simp_rw [key]
  have iA : Integrable (fun ω => a ^ 2 + 2 * a * (s - 1) * L ω + (s - 1) ^ 2 * L ω ^ 2) P :=
    ((integrable_const _).add (hLi.const_mul _)).add (hLL.const_mul _)
  have iB : ∀ t, Integrable (fun ω => 2 * a * c t * e t ω + 2 * (s - 1) * c t * (L ω * e t ω)) P :=
    fun t => ((hei t).const_mul _).add ((hL2.integrable_mul (he2 t)).const_mul _)
  have iC : ∀ t u, Integrable (fun ω => c t * c u * (e t ω * e u ω)) P :=
    fun t u => ((he2 t).integrable_mul (he2 u)).const_mul _
  have iBs : Integrable (fun ω => ∑ t, (2 * a * c t * e t ω + 2 * (s - 1) * c t * (L ω * e t ω))) P :=
    integrable_finsetSum _ fun t _ => iB t
  have iCs : Integrable (fun ω => ∑ t, ∑ u, c t * c u * (e t ω * e u ω)) P :=
    integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ => iC t u
  have iAB : Integrable (fun ω => (a ^ 2 + 2 * a * (s - 1) * L ω + (s - 1) ^ 2 * L ω ^ 2)
      + ∑ t, (2 * a * c t * e t ω + 2 * (s - 1) * c t * (L ω * e t ω))) P := iA.add iBs
  rw [integral_add iAB iCs, integral_add iA iBs, integral_finsetSum _ fun t _ => iB t,
    integral_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ => iC t u]
  simp_rw [integral_finsetSum _ fun u _ => iC _ u]
  have eA : ∫ ω, (a ^ 2 + 2 * a * (s - 1) * L ω + (s - 1) ^ 2 * L ω ^ 2) ∂P
      = a ^ 2 + 2 * a * (s - 1) * (∫ ω, L ω ∂P)
        + (s - 1) ^ 2 * (Var[L; P] + (∫ ω, L ω ∂P) ^ 2) := by
    have i1 : Integrable (fun ω => a ^ 2 + 2 * a * (s - 1) * L ω) P :=
      (integrable_const _).add (hLi.const_mul _)
    have i2 : Integrable (fun ω => (s - 1) ^ 2 * L ω ^ 2) P := hLL.const_mul _
    have i3 : Integrable (fun ω => 2 * a * (s - 1) * L ω) P := hLi.const_mul _
    rw [integral_add i1 i2, integral_add (integrable_const _) i3, integral_const, integral_const_mul,
      integral_const_mul, variance_eq_sub hL2]
    simp
  have eB : ∀ t, ∫ ω, (2 * a * c t * e t ω + 2 * (s - 1) * c t * (L ω * e t ω)) ∂P = 0 :=
    fun t => by
      have i1 : Integrable (fun ω => 2 * a * c t * e t ω) P := (hei t).const_mul _
      have i2 : Integrable (fun ω => 2 * (s - 1) * c t * (L ω * e t ω)) P :=
        (hL2.integrable_mul (he2 t)).const_mul _
      rw [integral_add i1 i2,
        integral_const_mul, integral_const_mul, he0, hLe]; ring
  have eC : ∀ t u, ∫ ω, c t * c u * (e t ω * e u ω) ∂P
      = if t = u then c t ^ 2 * ((∫ ω, S ω ∂P) / w t) else 0 := fun t u => by
    rw [integral_const_mul, hee]; split_ifs with h <;> [subst h; skip] <;> ring
  rw [eA]; simp_rw [eB, eC]
  simp only [sum_const_zero, add_zero, sum_ite_eq, mem_univ, ite_true]
  ring

omit [DecidableEq ι] in
/-- The algebra of `bsZ_mse_optimal_of_levelNoise`: with `W = Σwₜ`, every affine MSE
`b² + (Σc − 1)²τ² + Σₜ cₜ² v/wₜ` is at least `τ²v/(τ²W + v)` (Cauchy–Schwarz in the form
`(Σc)²/W ≤ Σ cₜ²/wₜ`, then a square). -/
lemma bs_le_affineMse [Nonempty ι] {τ2 v0 : ℝ} (hτ : 0 ≤ τ2) (hv : 0 < v0) {w : ι → ℝ}
    (hw : ∀ t, 0 < w t) (b : ℝ) (c : ι → ℝ) :
    τ2 * v0 / (τ2 * ∑ t, w t + v0)
      ≤ b ^ 2 + (∑ t, c t - 1) ^ 2 * τ2 + ∑ t, c t ^ 2 * (v0 / w t) := by
  set W := ∑ t, w t
  set s := ∑ t, c t
  have hW : 0 < W := sum_pos (fun t _ => hw t) univ_nonempty
  have hCS : s ^ 2 / W ≤ ∑ t, c t ^ 2 / w t := sq_sum_div_le_sum_sq_div _ _ fun t _ => hw t
  have hsum : ∑ t, c t ^ 2 * (v0 / w t) = v0 * ∑ t, c t ^ 2 / w t := by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  have h1 : s ^ 2 * v0 / W ≤ ∑ t, c t ^ 2 * (v0 / w t) := by
    rw [hsum, mul_comm (s ^ 2), mul_div_assoc]; exact mul_le_mul_of_nonneg_left hCS hv.le
  have hD : 0 < τ2 * W + v0 := by positivity
  suffices τ2 * v0 / (τ2 * W + v0) ≤ (s - 1) ^ 2 * τ2 + s ^ 2 * v0 / W by
    nlinarith [sq_nonneg b]
  have key : (s - 1) ^ 2 * τ2 + s ^ 2 * v0 / W - τ2 * v0 / (τ2 * W + v0)
      = (s * (τ2 * W + v0) - τ2 * W) ^ 2 / (W * (τ2 * W + v0)) := by
    field_simp; ring
  have : 0 ≤ (s * (τ2 * W + v0) - τ2 * W) ^ 2 / (W * (τ2 * W + v0)) := by positivity
  linarith

/-- **Bühlmann–Straub's weights are the best linear ones even when `σⱼ² = f(μⱼ)`** (Finding 69).
In the setting of `mse_affine_of_levelNoise`, with `τ² = Var L > 0`, `σ̄² = E S > 0`, `W = Σwₜ` and
the classical `Z = W/(W + σ̄²/τ²)` (`bsZ`), the BS predictor `(1 − Z)E L + Z Σₜ (wₜ/W)Xₜ` has MSE `τ²σ̄²/(τ²W + σ̄²)`, and
no affine predictor `a + Σₜ cₜXₜ` of the class's own cells does better, however the variance
depends on the level. A linear weight built on the class's own `σⱼ²` (a better estimate of it, or
its true value) is not in this class; where `S` depends on `L` it loses to BS (S115). -/
theorem bsZ_mse_optimal_of_levelNoise [Nonempty ι] (hm : m ≤ mΩ) {L S : Ω → ℝ} {e : ι → Ω → ℝ}
    (w : ι → ℝ) (hw : ∀ t, 0 < w t) (hτ : 0 < Var[L; P]) (hS : 0 < ∫ ω, S ω ∂P)
    (hL : StronglyMeasurable[m] L) (hL2 : MemLp L 2 P) (he2 : ∀ t, MemLp (e t) 2 P)
    (h1 : ∀ t, P[e t | m] =ᵐ[P] 0)
    (h2 : ∀ t s, P[fun ω => e t ω * e s ω | m] =ᵐ[P] fun ω => if t = s then S ω / w t else 0)
    (a : ℝ) (c : ι → ℝ) :
    let Z := bsZ (Var[L; P]) (∫ ω, S ω ∂P) (fun (_ : Unit) => w) ()
    ∫ ω, ((1 - Z) * (∫ ω, L ω ∂P) + ∑ t, Z * w t / (∑ r, w r) * (L ω + e t ω) - L ω) ^ 2 ∂P
        = Var[L; P] * (∫ ω, S ω ∂P) / (Var[L; P] * (∑ t, w t) + ∫ ω, S ω ∂P) ∧
      ∫ ω, ((1 - Z) * (∫ ω, L ω ∂P) + ∑ t, Z * w t / (∑ r, w r) * (L ω + e t ω) - L ω) ^ 2 ∂P
        ≤ ∫ ω, (a + ∑ t, c t * (L ω + e t ω) - L ω) ^ 2 ∂P := by
  intro Z
  set τ2 := Var[L; P]
  set v0 := ∫ ω, S ω ∂P
  set W := ∑ t, w t
  have hW : 0 < W := sum_pos (fun t _ => hw t) univ_nonempty
  have hD : 0 < τ2 * W + v0 := by positivity
  have hs : ∑ t, Z * w t / W = Z := by
    rw [← sum_div, ← mul_sum, mul_div_assoc, div_self hW.ne', mul_one]
  have hq : ∑ t, (Z * w t / W) ^ 2 * (v0 / w t) = Z ^ 2 * v0 / W := by
    have : ∀ t, (Z * w t / W) ^ 2 * (v0 / w t) = Z ^ 2 * v0 / W ^ 2 * w t := fun t => by
      field_simp [(hw t).ne']
    rw [sum_congr rfl fun t _ => this t, ← mul_sum, show ∑ i, w i = W from rfl]; field_simp
  have hval : ∫ ω, ((1 - Z) * (∫ ω, L ω ∂P) + ∑ t, Z * w t / W * (L ω + e t ω) - L ω) ^ 2 ∂P
      = τ2 * v0 / (τ2 * W + v0) := by
    have hZ : Z = τ2 * W / (τ2 * W + v0) := by
      show W / (W + v0 / τ2) = _
      have := hτ.ne'
      field_simp
    rw [mse_affine_of_levelNoise hm w hL hL2 he2 h1 h2, hs, hq, hZ]
    field_simp
    ring
  refine ⟨hval, ?_⟩
  rw [hval, mse_affine_of_levelNoise hm w hL hL2 he2 h1 h2]
  have := bs_le_affineMse hτ.le hS hw (a + (∑ t, c t - 1) * ∫ ω, L ω ∂P) c
  linarith

end LevelNoise

/-! ### The portfolio version (Finding 69, S115)

Classes `j ∈ J`, each with its own years `ι j` and volumes `wⱼₜ`. The level `μⱼ` of class `j`, its
variance `σⱼ²` (any random variable, e.g. `f(μⱼ)`) and its noise are as in `mse_affine_of_levelNoise`;
across classes only second moments are used: levels uncorrelated, noise conditionally uncorrelated
(independent classes give both). The cohort estimates are the weighted means `μ̂ⱼ = Σₜ (wⱼₜ/Wⱼ)Xⱼₜ`. -/

section Portfolio

variable {J : Type*} [Fintype J] [DecidableEq J] {ι : J → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]

/-- A portfolio of classes with level-dependent noise: levels `L j` (`m`-measurable, common mean `μ`,
variance `τ²`, uncorrelated), variances `S j` (any), cells `L j + e j t`, with conditional moments
given `m`: `E[eⱼₜ | m] = 0`, `E[eⱼₜeⱼₛ | m] = δₜₛ Sⱼ/wⱼₜ`, `E[eᵢₜeⱼₛ | m] = 0` for `i ≠ j`. -/
structure LevelNoisePortfolio (m : MeasurableSpace Ω) (P : @Measure Ω mΩ) (μ τ2 : ℝ)
    (w : ∀ j, ι j → ℝ) where
  /-- The class level `μⱼ`. -/
  L : J → Ω → ℝ
  /-- The class variance `σⱼ²`. -/
  S : J → Ω → ℝ
  /-- The cell noise. -/
  e : ∀ j, ι j → Ω → ℝ
  hm : m ≤ mΩ
  nonempty : ∀ j, Nonempty (ι j)
  w_pos : ∀ j t, 0 < w j t
  L_meas : ∀ j, StronglyMeasurable[m] (L j)
  L_memLp : ∀ j, MemLp (L j) 2 P
  e_memLp : ∀ j t, MemLp (e j t) 2 P
  L_mean : ∀ j, ∫ ω, L j ω ∂P = μ
  cov_L : ∀ i j, cov[L i, L j; P] = if i = j then τ2 else 0
  cond1 : ∀ j t, P[e j t | m] =ᵐ[P] 0
  cond2 : ∀ j t s, P[fun ω => e j t ω * e j s ω | m] =ᵐ[P]
    fun ω => if t = s then S j ω / w j t else 0
  cond_cross : ∀ i j, i ≠ j → ∀ t s, P[fun ω => e i t ω * e j s ω | m] =ᵐ[P] 0

namespace LevelNoisePortfolio

variable {μ τ2 : ℝ} {w : ∀ j, ι j → ℝ} (N : LevelNoisePortfolio m P μ τ2 w)

/-- The class volume `Wⱼ = Σₜ wⱼₜ`. -/
noncomputable def vol (w : ∀ j, ι j → ℝ) (j : J) : ℝ := ∑ t, w j t

/-- The class noise `Nⱼ = Σₜ (wⱼₜ/Wⱼ) eⱼₜ`. -/
noncomputable def noise (j : J) : Ω → ℝ := fun ω => ∑ t, w j t / vol w j * N.e j t ω

/-- The cohort estimate `μ̂ⱼ = Σₜ (wⱼₜ/Wⱼ) Xⱼₜ`. -/
noncomputable def est (j : J) : Ω → ℝ :=
  fun ω => ∑ t, w j t / vol w j * (N.L j ω + N.e j t ω)

include N in
lemma vol_pos (j : J) : 0 < vol w j := by
  have := N.nonempty j
  exact sum_pos (fun t _ => N.w_pos j t) univ_nonempty

include N in
lemma sum_coef (j : J) : ∑ t, w j t / vol w j = 1 := by
  rw [← sum_div]; exact div_self (N.vol_pos j).ne'

lemma est_eq (j : J) : N.est j = fun ω => N.L j ω + N.noise j ω := by
  funext ω
  simp only [est, noise, mul_add, sum_add_distrib, ← sum_mul, N.sum_coef j, one_mul]

lemma memLp_noise (j : J) : MemLp (N.noise j) 2 P :=
  memLp_finsetSum _ fun t _ => (N.e_memLp j t).const_mul _

lemma integral_e (j : J) (t : ι j) : ∫ ω, N.e j t ω ∂P = 0 := by
  rw [← integral_condExp N.hm, integral_congr_ae (N.cond1 j t)]; simp

lemma integral_noise (j : J) : ∫ ω, N.noise j ω ∂P = 0 := by
  unfold noise
  rw [integral_finsetSum _ fun t _ => ((N.e_memLp j t).const_mul _).integrable (by norm_num)]
  simp [integral_const_mul, N.integral_e]

lemma integral_L_noise (i j : J) : ∫ ω, N.L i ω * N.noise j ω ∂P = 0 := by
  have hf : (fun ω => N.L i ω * N.noise j ω)
      = fun ω => ∑ t, w j t / vol w j * (N.L i ω * N.e j t ω) := by
    funext ω; simp only [noise, mul_sum]; exact sum_congr rfl fun t _ => by ring
  rw [hf, integral_finsetSum univ fun t _ =>
    (show Integrable (fun ω => w j t / vol w j * (N.L i ω * N.e j t ω)) P from
      ((N.L_memLp i).integrable_mul (N.e_memLp j t)).const_mul _)]
  refine sum_eq_zero fun t _ => ?_
  rw [integral_const_mul, integral_mul_eq_zero_of_condExp N.hm (N.L_meas i) 
    ((N.L_memLp i).integrable_mul (N.e_memLp j t)) ((N.e_memLp j t).integrable one_le_two)
    (N.cond1 j t), mul_zero]

lemma integral_noise_noise (i j : J) :
    ∫ ω, N.noise i ω * N.noise j ω ∂P = if i = j then (∫ ω, N.S j ω ∂P) / vol w j else 0 := by
  have hint : ∀ t s, Integrable (fun ω => w i t / vol w i * N.e i t ω * (w j s / vol w j * N.e j s ω)) P :=
    fun t s => (((N.e_memLp i t).const_mul _).integrable_mul ((N.e_memLp j s).const_mul _))
  unfold noise
  simp_rw [sum_mul_sum]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ => hint t s]
  simp_rw [integral_finsetSum _ fun s _ => hint _ s]
  by_cases hij : i = j
  · subst hij
    have : ∀ t s, ∫ ω, w i t / vol w i * N.e i t ω * (w i s / vol w i * N.e i s ω) ∂P
        = if t = s then (w i t / vol w i) ^ 2 * ((∫ ω, N.S i ω ∂P) / w i t) else 0 := fun t s => by
      rw [show (fun ω => w i t / vol w i * N.e i t ω * (w i s / vol w i * N.e i s ω))
        = fun ω => w i t / vol w i * (w i s / vol w i) * (N.e i t ω * N.e i s ω) from
          funext fun ω => by ring, integral_const_mul,
        integral_mul_noise N.hm (w i) (N.cond2 i) t s]
      split_ifs with h
      · subst h; ring
      · simp
    simp_rw [this]
    simp only [sum_ite_eq, mem_univ, ite_true]
    have hv := (N.vol_pos i).ne'
    have : ∀ t, (w i t / vol w i) ^ 2 * ((∫ ω, N.S i ω ∂P) / w i t)
        = (∫ ω, N.S i ω ∂P) / vol w i ^ 2 * w i t := fun t => by
      have := (N.w_pos i t).ne'
      field_simp
    simp_rw [this]
    rw [← mul_sum]
    have : ∑ t, w i t = vol w i := rfl
    rw [this]; field_simp
  · simp only [hij, ite_false]
    refine sum_eq_zero fun t _ => sum_eq_zero fun s _ => ?_
    rw [show (fun ω => w i t / vol w i * N.e i t ω * (w j s / vol w j * N.e j s ω))
        = fun ω => w i t / vol w i * (w j s / vol w j) * (N.e i t ω * N.e j s ω) from
          funext fun ω => by ring, integral_const_mul, ← integral_condExp N.hm,
      integral_congr_ae (N.cond_cross i j hij t s)]
    simp

lemma cov_est (i j : J) :
    cov[N.est i, N.est j; P]
      = (if i = j then τ2 else 0) + if i = j then (∫ ω, N.S j ω ∂P) / vol w j else 0 := by
  rw [N.est_eq i, N.est_eq j, covariance_add_add (N.L_memLp i) (N.memLp_noise i) (N.L_memLp j)
    (N.memLp_noise j), N.cov_L, covariance_eq_sub (N.L_memLp i) (N.memLp_noise j),
    covariance_eq_sub (N.memLp_noise i) (N.L_memLp j), covariance_eq_sub (N.memLp_noise i)
    (N.memLp_noise j)]
  have h1 : (N.L i * N.noise j) = fun ω => N.L i ω * N.noise j ω := rfl
  have h2 : (N.noise i * N.L j) = fun ω => N.noise i ω * N.L j ω := rfl
  have h3 : (N.noise i * N.noise j) = fun ω => N.noise i ω * N.noise j ω := rfl
  rw [h1, h2, h3, N.integral_L_noise, N.integral_noise_noise, N.integral_noise]
  have h4 : ∫ ω, N.noise i ω * N.L j ω ∂P = 0 := by
    simp_rw [mul_comm (N.noise i _)]; exact N.integral_L_noise j i
  rw [h4]; simp [N.integral_noise]

include N in
lemma mean_S_nonneg (j : J) : 0 ≤ ∫ ω, N.S j ω ∂P := by
  have := N.nonempty j
  obtain ⟨t⟩ := this
  have h := integral_mul_noise N.hm (w j) (N.cond2 j) t t
  simp only [ite_true] at h
  have h0 : 0 ≤ ∫ ω, N.e j t ω * N.e j t ω ∂P := integral_nonneg fun ω => mul_self_nonneg _
  rw [h] at h0
  have := N.w_pos j t
  exact (div_nonneg_iff.mp h0).elim (fun h => h.1) fun h => by linarith [h.2]

/-- The class variance `σ̄ⱼ²/Wⱼ` of the cohort estimate: `Var μ̂ⱼ = τ² + σ̄ⱼ²/Wⱼ`. -/
noncomputable def estVar (j : J) : ℝ := (∫ ω, N.S j ω ∂P) / vol w j

/-- **The moment layer for the portfolio** (Finding 69): the cohort estimates `μ̂ⱼ` and levels `μⱼ`
are an instance of `Core.Estimates` with `K = diag(τ² + σ̄ⱼ²/Wⱼ)` and `L = τ²I`, `σ̄ⱼ² = E σⱼ²`:
the same `K` as in the world with constant variances `σ̄ⱼ²`, however `σⱼ²` depends on the levels. -/
noncomputable def toEstimates :
    Core.Estimates (diagonal fun j => τ2 + N.estVar j) (τ2 • (1 : Matrix J J ℝ)) μ P where
  est := N.est
  level := N.L
  est_memLp j := by rw [N.est_eq j]; exact (N.L_memLp j).add (N.memLp_noise j)
  level_memLp := N.L_memLp
  est_mean j := by
    rw [N.est_eq j]
    show ∫ ω, (N.L j + N.noise j) ω ∂P = μ
    rw [integral_add' ((N.L_memLp j).integrable (by norm_num))
      ((N.memLp_noise j).integrable (by norm_num))]
    rw [N.L_mean j, N.integral_noise j]; ring
  level_mean := N.L_mean
  cov_est i j := by
    rw [N.cov_est, diagonal_apply]
    by_cases h : i = j
    · subst h; simp [estVar]
    · simp [h]
  cov_level_est i j := by
    rw [N.est_eq j, show (fun ω => N.L j ω + N.noise j ω) = N.L j + N.noise j from rfl,
      covariance_add_right (N.L_memLp i) (N.L_memLp j) (N.memLp_noise j), N.cov_L,
      covariance_eq_sub (N.L_memLp i) (N.memLp_noise j), N.integral_noise]
    rw [show (N.L i * N.noise j) = fun ω => N.L i ω * N.noise j ω from rfl, N.integral_L_noise]
    by_cases h : i = j <;> simp [h]
  cov_level i j := by
    rw [N.cov_L]
    by_cases h : i = j <;> simp [h]

include N in
lemma posDef_K (hτ : 0 < τ2) :
    (diagonal fun j => τ2 + N.estVar j : Matrix J J ℝ).PosDef := by
  rw [posDef_diagonal_iff]
  intro j
  have := N.mean_S_nonneg j
  have := N.vol_pos j
  have : 0 ≤ N.estVar j := div_nonneg (N.mean_S_nonneg j) (N.vol_pos j).le
  linarith

/-- The credibility factor `τ²/(τ² + σ̄ⱼ²/Wⱼ)` is Bühlmann–Straub's `Wⱼ/(Wⱼ + σ̄ⱼ²/τ²)`. -/
lemma credFactor_eq (hτ : 0 < τ2) (j : J) :
    τ2 / (τ2 + N.estVar j) = vol w j / (vol w j + (∫ ω, N.S j ω ∂P) / τ2) := by
  have hW := N.vol_pos j
  have := N.mean_S_nonneg j
  unfold estVar
  have h1 : 0 < vol w j + (∫ ω, N.S j ω ∂P) / τ2 := by positivity
  have h2 : 0 < τ2 + (∫ ω, N.S j ω ∂P) / vol w j := by positivity
  rw [div_eq_div_iff h2.ne' h1.ne']
  field_simp

/-- **The GLS collective stays optimal when `σⱼ² = f(μⱼ)` across classes** (Finding 69, portfolio).
Among the unbiased linear portfolio estimates `Σⱼ dⱼ μ̂ⱼ` (`Σ dⱼ = 1`), the GLS collective of
`K = diag(τ² + σ̄ⱼ²/Wⱼ)` has the smallest variance, `(Σⱼ 1/(τ² + σ̄ⱼ²/Wⱼ))⁻¹`: the Bühlmann–Straub
collective with the class variances `σ̄ⱼ² = E σⱼ²`. -/
theorem portEst_optimal_of_levelNoise (hτ : 0 < τ2) (d : J → ℝ) (hd : ∑ j, d j = 1) :
    Var[N.toEstimates.portEst; P] = (invTotal (diagonal fun j => τ2 + N.estVar j))⁻¹ ∧
      (invTotal (diagonal fun j => τ2 + N.estVar j))⁻¹ ≤ Var[N.toEstimates.portLin d; P] :=
  N.toEstimates.portEst_optimal (N.posDef_K hτ) d hd

/-- **Bühlmann–Straub's blend is the best linear predictor across classes when `σⱼ² = f(μⱼ)`**
(Finding 69, portfolio). With `K = diag(τ² + σ̄ⱼ²/Wⱼ)`, `σ̄ⱼ² = E σⱼ²`, the blend of class `j`'s
weighted mean with the GLS collective, with the classical factor `zⱼ = τ²/(τ² + σ̄ⱼ²/Wⱼ)`
(`credFactor_eq`), has the smallest true mean squared error among all unbiased linear predictors
`Σᵢ dᵢ μ̂ᵢ` (`Σ dᵢ = 1`) of the level `μⱼ`, however `σᵢ²` depends on the levels. A corollary of
`Core.Estimates.blup_mse_optimal` for the `toEstimates` instance. -/
theorem bs_blend_optimal_of_levelNoise (hτ : 0 < τ2) (j : J) (d : J → ℝ) (hd : ∑ i, d i = 1) :
    P[fun ω => (N.toEstimates.blend j (τ2 / (τ2 + N.estVar j)) ω - N.L j ω) ^ 2]
      ≤ P[fun ω => (N.toEstimates.portLin d ω - N.L j ω) ^ 2] := by
  have hK := N.posDef_K hτ
  have hv : 0 ≤ N.estVar j := div_nonneg (N.mean_S_nonneg j) (N.vol_pos j).le
  have hjj : (diagonal fun j => τ2 + N.estVar j : Matrix J J ℝ) j j = τ2 + N.estVar j := by simp
  have hw := Core.blendWeight_eq_blupWeight_of_equalCol (τ2 := τ2) hK j (c := 0)
    (fun i hij => by simp [diagonal_apply_ne _ hij]) (by rw [hjj]; positivity)
  rw [hjj, sub_zero] at hw
  rw [N.toEstimates.blend_eq_portLin, hw]
  exact N.toEstimates.blup_mse_optimal hK j d hd

/-! #### From all cells of all classes -/

/-- A linear predictor from every cell of every class: `Σᵢ Σₜ cᵢₜ Xᵢₜ`. -/
noncomputable def cellLin (c : ∀ j, ι j → ℝ) : Ω → ℝ :=
  fun ω => ∑ i, ∑ t, c i t * (N.L i ω + N.e i t ω)

/-- The class sums `dᵢ = Σₜ cᵢₜ` of a cell predictor. -/
noncomputable def classSum (c : ∀ j, ι j → ℝ) (i : J) : ℝ := ∑ t, c i t

/-- The within-class contrast coefficients `aᵢₜ = cᵢₜ − dᵢ wᵢₜ/Wᵢ` (they sum to 0 in each class). -/
noncomputable def contrast (w : ∀ j, ι j → ℝ) (c : ∀ j, ι j → ℝ) (i : J) (t : ι i) : ℝ :=
  c i t - classSum c i * (w i t / vol w i)

/-- What a cell predictor adds to the cohort predictor `Σᵢ dᵢ μ̂ᵢ`: `R = Σᵢ Σₜ aᵢₜ eᵢₜ`. -/
noncomputable def cellResid (c : ∀ j, ι j → ℝ) : Ω → ℝ :=
  fun ω => ∑ i, ∑ t, contrast w c i t * N.e i t ω

include N in
lemma sum_contrast (c : ∀ j, ι j → ℝ) (i : J) : ∑ t, contrast w c i t = 0 := by
  simp only [contrast, sum_sub_distrib, ← mul_sum, N.sum_coef i, mul_one, classSum, sub_self]

lemma cellLin_eq (c : ∀ j, ι j → ℝ) :
    N.cellLin c = fun ω => N.toEstimates.portLin (classSum c) ω + N.cellResid c ω := by
  funext ω
  show _ = ∑ i, classSum c i * N.est i ω + _
  simp only [cellLin, cellResid, N.est_eq, noise, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [contrast, classSum, mul_add, sum_add_distrib, sub_mul, sum_sub_distrib, sum_mul, mul_sum]
  have : ∀ t, ∑ x, c i x * (w i t / vol w i) * N.e i t ω = ∑ x, c i x * (w i t / vol w i * N.e i t ω) :=
    fun t => sum_congr rfl fun x _ => by ring
  simp only [this]; ring

lemma memLp_cellResid (c : ∀ j, ι j → ℝ) : MemLp (N.cellResid c) 2 P :=
  memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun t _ => (N.e_memLp i t).const_mul _

/-- `E[Nₖ eᵢₜ] = δₖᵢ σ̄ᵢ²/Wᵢ`. -/
lemma integral_noise_e (k i : J) (t : ι i) :
    ∫ ω, N.noise k ω * N.e i t ω ∂P = if k = i then N.estVar i else 0 := by
  have hint : ∀ s, Integrable (fun ω => w k s / vol w k * (N.e k s ω * N.e i t ω)) P :=
    fun s => ((N.e_memLp k s).integrable_mul (N.e_memLp i t)).const_mul _
  have hf : (fun ω => N.noise k ω * N.e i t ω)
      = fun ω => ∑ s, w k s / vol w k * (N.e k s ω * N.e i t ω) := by
    funext ω; simp only [noise, sum_mul]; exact sum_congr rfl fun s _ => by ring
  rw [hf, integral_finsetSum _ fun s _ => hint s]
  simp_rw [integral_const_mul]
  by_cases hki : k = i
  · subst hki
    simp_rw [integral_mul_noise N.hm (w k) (N.cond2 k)]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, estVar]
    have := (N.w_pos k t).ne'
    field_simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hki)]
    refine sum_eq_zero fun s _ => ?_
    rw [← integral_condExp N.hm, integral_congr_ae (N.cond_cross k i hki s t)]; simp

/-- `E[(Σₖ dₖμ̂ₖ − μⱼ) eᵢₜ] = dᵢ σ̄ᵢ²/Wᵢ`: the cohort error sees a cell only through its class. -/
lemma integral_portErr_e (d : J → ℝ) (j i : J) (t : ι i) :
    ∫ ω, (N.toEstimates.portLin d ω - N.L j ω) * N.e i t ω ∂P = d i * N.estVar i := by
  have hLe : ∀ k, ∫ ω, N.L k ω * N.e i t ω ∂P = 0 := fun k =>
    integral_mul_eq_zero_of_condExp N.hm (N.L_meas k)
      ((N.L_memLp k).integrable_mul (N.e_memLp i t)) ((N.e_memLp i t).integrable one_le_two)
      (N.cond1 i t)
  have iL : ∀ k, Integrable (fun ω => N.L k ω * N.e i t ω) P :=
    fun k => (N.L_memLp k).integrable_mul (N.e_memLp i t)
  have iN : ∀ k, Integrable (fun ω => N.noise k ω * N.e i t ω) P :=
    fun k => (N.memLp_noise k).integrable_mul (N.e_memLp i t)
  have hf : (fun ω => (N.toEstimates.portLin d ω - N.L j ω) * N.e i t ω)
      = fun ω => ∑ k, d k * (N.L k ω * N.e i t ω + N.noise k ω * N.e i t ω)
          - N.L j ω * N.e i t ω := by
    funext ω
    show (∑ k, d k * N.est k ω - N.L j ω) * N.e i t ω = _
    simp only [N.est_eq, sub_mul, sum_mul]
    congr 1; exact sum_congr rfl fun k _ => by ring
  have iK : ∀ k, Integrable (fun ω => d k * (N.L k ω * N.e i t ω + N.noise k ω * N.e i t ω)) P :=
    fun k => ((iL k).add (iN k)).const_mul _
  have iS : Integrable (fun ω => ∑ k, d k * (N.L k ω * N.e i t ω + N.noise k ω * N.e i t ω)) P :=
    integrable_finsetSum _ fun k _ => iK k
  have hK : ∀ k, ∫ ω, d k * (N.L k ω * N.e i t ω + N.noise k ω * N.e i t ω) ∂P
      = if k = i then d i * N.estVar i else 0 := fun k => by
    rw [integral_const_mul, integral_add (iL k) (iN k), hLe, N.integral_noise_e, zero_add]
    split_ifs with h <;> simp [h]
  rw [hf, integral_sub iS (iL j), integral_finsetSum _ fun k _ => iK k, hLe j]
  simp_rw [hK]
  simp

/-- The cohort error is uncorrelated with the within-class contrasts. -/
lemma integral_portErr_cellResid (c : ∀ j, ι j → ℝ) (j : J) :
    ∫ ω, (N.toEstimates.portLin (classSum c) ω - N.L j ω) * N.cellResid c ω ∂P = 0 := by
  have hi : ∀ i t, Integrable (fun ω => contrast w c i t *
      ((N.toEstimates.portLin (classSum c) ω - N.L j ω) * N.e i t ω)) P := fun i t =>
    ((((N.toEstimates.memLp_portLin _).sub (N.L_memLp j))).integrable_mul (N.e_memLp i t)).const_mul _
  have hf : (fun ω => (N.toEstimates.portLin (classSum c) ω - N.L j ω) * N.cellResid c ω)
      = fun ω => ∑ i, ∑ t, contrast w c i t *
          ((N.toEstimates.portLin (classSum c) ω - N.L j ω) * N.e i t ω) := by
    funext ω; simp only [cellResid, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by ring
  rw [hf, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => hi i t]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun t _ => hi i t]
  simp_rw [integral_const_mul, N.integral_portErr_e]
  rw [← sum_mul, N.sum_contrast c i, zero_mul]

/-- **A cell predictor is the cohort predictor plus uncorrelated noise** (Finding 69, all cells). For every
linear predictor `Σᵢ Σₜ cᵢₜ Xᵢₜ` of `μⱼ` from all cells of all classes, with class sums
`dᵢ = Σₜ cᵢₜ`, its mean squared error is that of the cohort predictor `Σᵢ dᵢ μ̂ᵢ` plus
`E R²`, `R = Σᵢ Σₜ (cᵢₜ − dᵢwᵢₜ/Wᵢ) eᵢₜ`: within-class contrasts of the noise are uncorrelated
with every level and with every weighted mean, however `σᵢ²` depends on the levels. -/
theorem mse_cellLin (c : ∀ j, ι j → ℝ) (j : J) :
    P[fun ω => (N.cellLin c ω - N.L j ω) ^ 2]
      = P[fun ω => (N.toEstimates.portLin (classSum c) ω - N.L j ω) ^ 2]
        + P[fun ω => N.cellResid c ω ^ 2] := by
  have hA : MemLp (fun ω => N.toEstimates.portLin (classSum c) ω - N.L j ω) 2 P :=
    (N.toEstimates.memLp_portLin _).sub (N.L_memLp j)
  have hR := N.memLp_cellResid c
  have h0 := N.integral_portErr_cellResid c j
  rw [N.cellLin_eq]
  have hf : (fun ω => (N.toEstimates.portLin (classSum c) ω + N.cellResid c ω - N.L j ω) ^ 2)
      = fun ω => ((N.toEstimates.portLin (classSum c) ω - N.L j ω) ^ 2
          + 2 * ((N.toEstimates.portLin (classSum c) ω - N.L j ω) * N.cellResid c ω))
          + N.cellResid c ω ^ 2 := by
    funext ω; ring
  have i1 : Integrable (fun ω => (N.toEstimates.portLin (classSum c) ω - N.L j ω) ^ 2) P :=
    hA.integrable_sq
  have i2 : Integrable (fun ω => 2 * ((N.toEstimates.portLin (classSum c) ω - N.L j ω)
      * N.cellResid c ω)) P := (hA.integrable_mul hR).const_mul _
  have i3 : Integrable (fun ω => N.cellResid c ω ^ 2) P := hR.integrable_sq
  rw [hf, integral_add (f := fun ω => (N.toEstimates.portLin (classSum c) ω - N.L j ω) ^ 2
      + 2 * ((N.toEstimates.portLin (classSum c) ω - N.L j ω) * N.cellResid c ω)) (i1.add i2) i3,
    integral_add i1 i2, integral_const_mul, h0]
  ring

/-- **Other classes' cells do not beat Bühlmann–Straub's blend when `σⱼ² = f(μⱼ)`** (Finding 69, all cells).
The blend of `bs_blend_optimal_of_levelNoise` has the smallest true mean squared error among all
unbiased linear predictors `Σᵢ Σₜ cᵢₜ Xᵢₜ` (`Σᵢ Σₜ cᵢₜ = 1`) of the level `μⱼ` from every cell of
every class, not only among those built from the weighted means `μ̂ᵢ`: by `mse_cellLin`, a
predictor that departs from the weighted means within a class only adds noise. -/
theorem bs_blend_optimal_cells_of_levelNoise (hτ : 0 < τ2) (j : J) (c : ∀ j, ι j → ℝ)
    (hc : ∑ i, ∑ t, c i t = 1) :
    P[fun ω => (N.toEstimates.blend j (τ2 / (τ2 + N.estVar j)) ω - N.L j ω) ^ 2]
      ≤ P[fun ω => (N.cellLin c ω - N.L j ω) ^ 2] := by
  rw [N.mse_cellLin]
  have h := N.bs_blend_optimal_of_levelNoise hτ j (classSum c) hc
  have : 0 ≤ P[fun ω => N.cellResid c ω ^ 2] := integral_nonneg fun ω => sq_nonneg _
  linarith


/-! #### Size in the noise: three-term split (Finding 121) -/

/-- The cohort-`j` rule with within-class weights `v` and factor `z`, centred on the known collective
mean: `μ + z (x̄ᵛⱼ − μ)`, `x̄ᵛⱼ = Σₜ (vₜ/V) Xⱼₜ`. -/
noncomputable def vRule (j : J) (v : ι j → ℝ) (z : ℝ) : Ω → ℝ :=
  fun ω => (1 - z) * μ + z * ∑ t, v t / (∑ r, v r) * (N.L j ω + N.e j t ω)

/-- The noise of the within-class weights `v`: `Nᵛⱼ = σ̄ⱼ² Σₜ vₜ²/wⱼₜ / (Σₜ vₜ)²`. -/
noncomputable def noiseV (j : J) (v : ι j → ℝ) : ℝ :=
  (∫ ω, N.S j ω ∂P) * (∑ t, v t ^ 2 / w j t) / (∑ t, v t) ^ 2

include N in
/-- `Σₜ vₜ²/wₜ − V²/W = Σₜ (vₜ − (V/W) wₜ)²/wₜ`: Cauchy–Schwarz with its remainder. -/
lemma sum_sq_div_sub (j : J) (v : ι j → ℝ) :
    ∑ t, v t ^ 2 / w j t - (∑ t, v t) ^ 2 / vol w j
      = ∑ t, (v t - (∑ r, v r) / vol w j * w j t) ^ 2 / w j t := by
  have hW := (N.vol_pos j).ne'
  have hw := fun t => (N.w_pos j t).ne'
  set V := ∑ r, v r
  have e : ∀ t, (v t - V / vol w j * w j t) ^ 2 / w j t
      = v t ^ 2 / w j t - 2 * V / vol w j * v t + V ^ 2 / vol w j ^ 2 * w j t := fun t => by
    field_simp [hw t]
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have : ∑ t, w j t = vol w j := rfl
  rw [this]
  field_simp
  ring

/-- **Noise of the within weights** (Finding 121): `Nᵛⱼ ≥ N*ⱼ = σ̄ⱼ²/Wⱼ`, with equality iff `v ∝ w`. -/
theorem estVar_le_noiseV (j : J) (v : ι j → ℝ) (hV : ∑ t, v t ≠ 0) :
    N.estVar j ≤ N.noiseV j v := by
  have h0 : 0 ≤ ∫ ω, N.S j ω ∂P := by
    have := N.mean_S_nonneg j; exact this
  have hs := N.sum_sq_div_sub j v
  have hnn : 0 ≤ ∑ t, v t ^ 2 / w j t - (∑ t, v t) ^ 2 / vol w j := by
    rw [hs]; exact sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (N.w_pos j t).le
  have hV2 : 0 < (∑ t, v t) ^ 2 := by positivity
  unfold noiseV estVar
  rw [div_le_div_iff₀ (N.vol_pos j) hV2]
  have : (∑ t, v t) ^ 2 ≤ (∑ t, v t ^ 2 / w j t) * vol w j := by
    exact (div_le_iff₀ (N.vol_pos j)).mp
      (by linarith : (∑ t, v t) ^ 2 / vol w j ≤ ∑ t, v t ^ 2 / w j t)
  nlinarith [mul_le_mul_of_nonneg_left this h0]

/-- Equality case: `Nᵛⱼ = N*ⱼ` iff `v ∝ w` (when the class noise `σ̄ⱼ²` is positive). -/
theorem noiseV_eq_estVar_iff (j : J) (v : ι j → ℝ) (hV : ∑ t, v t ≠ 0)
    (hS : 0 < ∫ ω, N.S j ω ∂P) :
    N.noiseV j v = N.estVar j ↔ ∀ t, v t = (∑ r, v r) / vol w j * w j t := by
  have hs := N.sum_sq_div_sub j v
  have hV2 : 0 < (∑ t, v t) ^ 2 := by positivity
  have hiff : N.noiseV j v = N.estVar j
      ↔ ∑ t, v t ^ 2 / w j t - (∑ t, v t) ^ 2 / vol w j = 0 := by
    unfold noiseV estVar
    rw [div_eq_div_iff hV2.ne' (N.vol_pos j).ne']
    constructor
    · intro h
      have hk : (∑ t, v t ^ 2 / w j t - (∑ t, v t) ^ 2 / vol w j) * vol w j
          = (∑ t, v t ^ 2 / w j t) * vol w j - (∑ t, v t) ^ 2 := by
        rw [sub_mul, div_mul_cancel₀ _ (N.vol_pos j).ne']
      have : (∫ ω, N.S j ω ∂P) * ((∑ t, v t ^ 2 / w j t) * vol w j - (∑ t, v t) ^ 2) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hS.ne'
      · have : (∑ t, v t ^ 2 / w j t - (∑ t, v t) ^ 2 / vol w j) * vol w j = 0 := by
          rw [hk]; exact h
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h (N.vol_pos j).ne'
    · intro h
      have : ∑ t, v t ^ 2 / w j t = (∑ t, v t) ^ 2 / vol w j := by linarith
      rw [this, mul_assoc, div_mul_cancel₀ _ (N.vol_pos j).ne']
  rw [hiff, hs]
  constructor
  · intro h t
    have := (sum_eq_zero_iff_of_nonneg fun t _ =>
      div_nonneg (sq_nonneg _) (N.w_pos j t).le).mp h t (mem_univ t)
    have h2 : (v t - (∑ r, v r) / vol w j * w j t) ^ 2 = 0 := by
      rcases div_eq_zero_iff.mp this with h | h
      · exact h
      · exact absurd h (N.w_pos j t).ne'
    have := pow_eq_zero_iff two_ne_zero |>.mp h2
    linarith
  · intro h
    exact sum_eq_zero fun t _ => by rw [h t]; simp

/-- **Size belongs in `z`, not in the within-class weights** (Finding 121). With known collective mean
`μ`, the rule `μ + z(x̄ᵛⱼ − μ)` has mean squared error

  `τ²N*/(τ² + N*) + (τ² + N*)(z − z*)² + z²(Nᵛ − N*)`,

`N* = σ̄ⱼ²/Wⱼ`, `z* = τ²/(τ² + N*)`: the best (BLUP) error, the price of a wrong factor, and the price
of wrong within-class weights (`Nᵛ ≥ N*`, equality iff `v ∝ w`, `estVar_le_noiseV`). It is
`mse_affine_of_levelNoise` for the one class, completed in `z`. -/
theorem mse_vRule (hτ : 0 < τ2) (j : J) (v : ι j → ℝ) (hV : ∑ t, v t ≠ 0) (z : ℝ) :
    P[fun ω => (N.vRule j v z ω - N.L j ω) ^ 2]
      = τ2 * N.estVar j / (τ2 + N.estVar j)
        + (τ2 + N.estVar j) * (z - τ2 / (τ2 + N.estVar j)) ^ 2
        + z ^ 2 * (N.noiseV j v - N.estVar j) := by
  have hN : 0 ≤ N.estVar j := div_nonneg (N.mean_S_nonneg j) (N.vol_pos j).le
  have hd : τ2 + N.estVar j ≠ 0 := by positivity
  have hm := mse_affine_of_levelNoise N.hm (w j) (N.L_meas j) (N.L_memLp j) (N.e_memLp j)
    (N.cond1 j) (N.cond2 j) ((1 - z) * μ) (fun t => z * (v t / ∑ r, v r))
  have hrule : (fun ω => (N.vRule j v z ω - N.L j ω) ^ 2) = fun ω =>
      ((1 - z) * μ + ∑ t, z * (v t / ∑ r, v r) * (N.L j ω + N.e j t ω) - N.L j ω) ^ 2 := by
    funext ω
    simp only [vRule, mul_sum, mul_assoc]
  have hsum : ∑ t, z * (v t / ∑ r, v r) = z := by
    rw [← mul_sum, ← sum_div, div_self hV, mul_one]
  have hvar : Var[N.L j; P] = τ2 := by
    rw [← covariance_self (N.L_memLp j).aemeasurable]
    simpa using N.cov_L j j
  have hq : ∑ t, (z * (v t / ∑ r, v r)) ^ 2 * ((∫ ω, N.S j ω ∂P) / w j t)
      = z ^ 2 * N.noiseV j v := by
    have hw := fun t => (N.w_pos j t).ne'
    have e : ∀ t, (z * (v t / ∑ r, v r)) ^ 2 * ((∫ ω, N.S j ω ∂P) / w j t)
        = (z ^ 2 * (∫ ω, N.S j ω ∂P) / (∑ r, v r) ^ 2) * (v t ^ 2 / w j t) := fun t => by
      field_simp [hw t]
    simp_rw [e]
    rw [← mul_sum]
    unfold noiseV
    field_simp
  rw [hrule, hm, hsum, N.L_mean j, hvar, hq]
  have h1 : (1 - z) * μ + (z - 1) * μ = 0 := by ring
  rw [h1]
  field_simp
  ring

end LevelNoisePortfolio

/-- **The factor price of a misjudged noise level** (article 3, after Prop 5.5): the rule
`z = τ²/(τ² + a N*)` (noise level taken as `a` times the true one) pays the factor-price term of
`mse_vRule`, `(τ² + N*)(z − z*)²`, which equals `τ⁴ N*² (1 − a)² / ((τ² + a N*)² (τ² + N*))`. -/
theorem factorPrice_misjudged {τ2 N a : ℝ} (h1 : τ2 + a * N ≠ 0) (h2 : τ2 + N ≠ 0) :
    (τ2 + N) * (τ2 / (τ2 + a * N) - τ2 / (τ2 + N)) ^ 2
      = τ2 ^ 2 * N ^ 2 * (1 - a) ^ 2 / ((τ2 + a * N) ^ 2 * (τ2 + N)) := by
  have h1' : τ2 + N * a ≠ 0 := by rwa [mul_comm N a]
  field_simp
  ring

/-- **Where the right factor loses under drift** (Finding 122): with the vertex at `ρz`, a smaller
factor `z₁ < z` is closer to it than `z` iff `z₁ > (2ρ − 1)z`. -/
theorem abs_sub_vertex_lt_iff {z₁ z ρ : ℝ} (h : z₁ < z) :
    |z₁ - ρ * z| < |z - ρ * z| ↔ (2 * ρ - 1) * z < z₁ := by
  rw [← sq_lt_sq, ← sub_pos, ← sub_pos (b := (2 * ρ - 1) * z)]
  have e : (z - ρ * z) ^ 2 - (z₁ - ρ * z) ^ 2 = (z - z₁) * (z₁ - (2 * ρ - 1) * z) := by ring
  rw [e]
  exact mul_pos_iff_of_pos_left (sub_pos.mpr h)

namespace LevelNoisePortfolio

variable {μ τ2 : ℝ} {w : ∀ j, ι j → ℝ} (N : LevelNoisePortfolio m P μ τ2 w)

/-- The error of the `v`-rule with the factor `z = τ²/(τ² + a N*)` of a misjudged noise level:
`mse_vRule` with its factor-price term written by `factorPrice_misjudged`. -/
theorem mse_vRule_misjudged (hτ : 0 < τ2) (j : J) (v : ι j → ℝ) (hV : ∑ t, v t ≠ 0) {a : ℝ}
    (h1 : τ2 + a * N.estVar j ≠ 0) :
    P[fun ω => (N.vRule j v (τ2 / (τ2 + a * N.estVar j)) ω - N.L j ω) ^ 2]
      = τ2 * N.estVar j / (τ2 + N.estVar j)
        + τ2 ^ 2 * N.estVar j ^ 2 * (1 - a) ^ 2 / ((τ2 + a * N.estVar j) ^ 2 * (τ2 + N.estVar j))
        + (τ2 / (τ2 + a * N.estVar j)) ^ 2 * (N.noiseV j v - N.estVar j) := by
  have hN : 0 ≤ N.estVar j := div_nonneg (N.mean_S_nonneg j) (N.vol_pos j).le
  have hd : τ2 + N.estVar j ≠ 0 := by positivity
  rw [N.mse_vRule hτ j v hV, factorPrice_misjudged h1 hd]

/-! #### A drifting level (Finding 122) -/

/-- **A drifting level moves the vertex to `ρz*`** (Finding 122). Score the rule `μ + z(x̄ᵛⱼ − μ)`
against a target `Y` (a level of other years) with `Cov(Y, μⱼ) = ρτ²` and `Cov(Y, eⱼₜ) = 0`, any
real `ρ`, any mean: its mean squared error is

  `E(Y − μ)² − ρ²τ⁴/(τ² + N*) + (τ² + N*)(z − ρz*)² + z²(Nᵛ − N*)`:

the price of the within-class weights is that of `mse_vRule` (the case `Y = μⱼ`, `ρ = 1`), and only
the factor's vertex moves, from `z*` to `ρz*`. Only second moments of `Y` are used. -/
theorem mse_vRule_drift (hτ : 0 < τ2) (j : J) (v : ι j → ℝ) (hV : ∑ t, v t ≠ 0) (z ρ : ℝ)
    {Y : Ω → ℝ} (hY : MemLp Y 2 P) (hYL : cov[Y, N.L j; P] = ρ * τ2)
    (hYe : ∀ t, cov[Y, N.e j t; P] = 0) :
    P[fun ω => (Y ω - N.vRule j v z ω) ^ 2]
      = P[fun ω => (Y ω - μ) ^ 2] - ρ ^ 2 * τ2 ^ 2 / (τ2 + N.estVar j)
        + (τ2 + N.estVar j) * (z - ρ * (τ2 / (τ2 + N.estVar j))) ^ 2
        + z ^ 2 * (N.noiseV j v - N.estVar j) := by
  have hN : 0 ≤ N.estVar j := div_nonneg (N.mean_S_nonneg j) (N.vol_pos j).le
  have hd : τ2 + N.estVar j ≠ 0 := by positivity
  set V := ∑ r, v r with hVdef
  set X : Ω → ℝ := fun ω => ∑ t, v t / V * (N.L j ω + N.e j t ω) with hXdef
  have hXt : ∀ t, MemLp (fun ω => v t / V * (N.L j ω + N.e j t ω)) 2 P := fun t =>
    ((N.L_memLp j).add (N.e_memLp j t)).const_mul _
  have hXm : MemLp X 2 P := memLp_finsetSum _ fun t _ => hXt t
  have hc : ∑ t, v t / V = 1 := by rw [← sum_div, div_self hV]
  have hrule : ∀ z, ∀ ω, N.vRule j v z ω = μ + z * (X ω - μ) := fun z ω => by
    simp only [vRule, X]; ring
  have hEX : ∫ ω, X ω ∂P = μ := by
    rw [integral_finsetSum _ fun t _ => (hXt t).integrable one_le_two]
    have : ∀ t, ∫ ω, v t / V * (N.L j ω + N.e j t ω) ∂P = v t / V * μ := fun t => by
      rw [integral_const_mul, integral_add ((N.L_memLp j).integrable one_le_two)
        ((N.e_memLp j t).integrable one_le_two), N.L_mean, N.integral_e, add_zero]
    simp_rw [this]; rw [← sum_mul, hc, one_mul]
  have hXc : MemLp (fun ω => X ω - μ) 2 P := hXm.sub (memLp_const μ)
  have hLc : MemLp (fun ω => N.L j ω - μ) 2 P := (N.L_memLp j).sub (memLp_const μ)
  have hYc : MemLp (fun ω => Y ω - μ) 2 P := hY.sub (memLp_const μ)
  -- `E(x̄ᵛ − μ)² = τ² + Nᵛ`, from `mse_vRule` at `z = ±1`
  have hA : ∫ ω, (N.L j ω - μ) ^ 2 ∂P = τ2 := by
    have h := N.cov_L j j
    simp only [↓reduceIte] at h
    rw [covariance, N.L_mean] at h
    simp_rw [sq]; exact h
  have hD : ∫ ω, (X ω - μ) ^ 2 ∂P = τ2 + N.noiseV j v := by
    have h1 := N.mse_vRule hτ j v hV 1
    have h2 := N.mse_vRule hτ j v hV (-1)
    have hR : ∀ z : ℝ, (fun ω => (N.vRule j v z ω - N.L j ω) ^ 2)
        = fun ω => z ^ 2 * (X ω - μ) ^ 2 - 2 * z * ((X ω - μ) * (N.L j ω - μ))
          + (N.L j ω - μ) ^ 2 := fun z => funext fun ω => by rw [hrule]; ring
    have hI : ∀ z : ℝ, ∫ ω, (N.vRule j v z ω - N.L j ω) ^ 2 ∂P
        = z ^ 2 * ∫ ω, (X ω - μ) ^ 2 ∂P - 2 * z * ∫ ω, (X ω - μ) * (N.L j ω - μ) ∂P
          + ∫ ω, (N.L j ω - μ) ^ 2 ∂P := fun z => by
      have i1 : Integrable (fun ω => z ^ 2 * (X ω - μ) ^ 2) P := hXc.integrable_sq.const_mul _
      have i2 : Integrable (fun ω => 2 * z * ((X ω - μ) * (N.L j ω - μ))) P :=
        (hXc.integrable_mul hLc).const_mul _
      rw [hR, integral_add (f := fun ω => z ^ 2 * (X ω - μ) ^ 2
          - 2 * z * ((X ω - μ) * (N.L j ω - μ))) (i1.sub i2) hLc.integrable_sq, integral_sub i1 i2,
        integral_const_mul, integral_const_mul]
    rw [hI, hA] at h1 h2
    set s := τ2 + N.estVar j with hs
    have e : ∫ ω, (X ω - μ) ^ 2 ∂P
        = ((τ2 * N.estVar j / s + s * (1 - τ2 / s) ^ 2 + 1 ^ 2 * (N.noiseV j v - N.estVar j))
          + (τ2 * N.estVar j / s + s * (-1 - τ2 / s) ^ 2 + (-1) ^ 2 * (N.noiseV j v - N.estVar j)))
            / 2 - τ2 := by
      linarith
    rw [e]; field_simp; ring
  -- `E(Y − μ)(x̄ᵛ − μ) = ρτ²`
  have hCov : cov[Y, X; P] = ρ * τ2 := by
    rw [hXdef, covariance_fun_sum_right hXt hY]
    have : ∀ t, cov[Y, fun ω => v t / V * (N.L j ω + N.e j t ω); P] = v t / V * (ρ * τ2) :=
      fun t => by
        rw [covariance_const_mul_right]
        show v t / V * cov[Y, N.L j + N.e j t; P] = _
        rw [covariance_add_right hY (N.L_memLp j) (N.e_memLp j t), hYL, hYe, add_zero]
    simp_rw [this]; rw [← sum_mul, hc, one_mul]
  have hC : ∫ ω, (Y ω - μ) * (X ω - μ) ∂P = ρ * τ2 := by
    rw [← hCov, covariance, hEX]
    have hf : (fun ω => (Y ω - μ) * (X ω - μ))
        = fun ω => (Y ω - P[Y]) * (X ω - μ) + (P[Y] - μ) * (X ω - μ) := funext fun ω => by ring
    have i1 : Integrable (fun ω => (Y ω - P[Y]) * (X ω - μ)) P :=
      (hY.sub (memLp_const _)).integrable_mul hXc
    have i2 : Integrable (fun ω => (P[Y] - μ) * (X ω - μ)) P :=
      (hXc.integrable one_le_two).const_mul _
    rw [hf, integral_add i1 i2, integral_const_mul,
      integral_sub (hXm.integrable one_le_two) (integrable_const μ), hEX]
    simp
  have hf : (fun ω => (Y ω - N.vRule j v z ω) ^ 2) = fun ω =>
      (Y ω - μ) ^ 2 - 2 * z * ((Y ω - μ) * (X ω - μ)) + z ^ 2 * (X ω - μ) ^ 2 :=
    funext fun ω => by rw [hrule]; ring
  have i1 : Integrable (fun ω => (Y ω - μ) ^ 2) P := hYc.integrable_sq
  have i2 : Integrable (fun ω => 2 * z * ((Y ω - μ) * (X ω - μ))) P :=
    (hYc.integrable_mul hXc).const_mul _
  have i3 : Integrable (fun ω => z ^ 2 * (X ω - μ) ^ 2) P := hXc.integrable_sq.const_mul _
  rw [hf, integral_add (f := fun ω => (Y ω - μ) ^ 2 - 2 * z * ((Y ω - μ) * (X ω - μ)))
      (i1.sub i2) i3, integral_sub i1 i2,
    integral_const_mul, integral_const_mul, hC, hD]
  field_simp
  ring

/-- **Two factors under drift** (Finding 122): with within-class weights of the right noise
(`Nᵛ = N*`, i.e. `v ∝ w`, `noiseV_eq_estVar_iff`), a factor `z₁` beats the right `z*` held out
iff it is closer to the drifted vertex `ρz*` (`abs_sub_vertex_lt_iff`: for `z₁ < z*`, iff
`z₁ > (2ρ − 1)z*`). With other weights the term `(z*² − z₁²)(Nᵛ − N*)` enters as well. -/
theorem mse_vRule_drift_lt_iff (hτ : 0 < τ2) (j : J) (v : ι j → ℝ) (hV : ∑ t, v t ≠ 0)
    (hv : N.noiseV j v = N.estVar j) (z₁ ρ : ℝ) {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    (hYL : cov[Y, N.L j; P] = ρ * τ2) (hYe : ∀ t, cov[Y, N.e j t; P] = 0) :
    P[fun ω => (Y ω - N.vRule j v z₁ ω) ^ 2]
        < P[fun ω => (Y ω - N.vRule j v (τ2 / (τ2 + N.estVar j)) ω) ^ 2]
      ↔ |z₁ - ρ * (τ2 / (τ2 + N.estVar j))|
        < |τ2 / (τ2 + N.estVar j) - ρ * (τ2 / (τ2 + N.estVar j))| := by
  have hN : 0 ≤ N.estVar j := div_nonneg (N.mean_S_nonneg j) (N.vol_pos j).le
  have hd : 0 < τ2 + N.estVar j := by positivity
  rw [N.mse_vRule_drift hτ j v hV z₁ ρ hY hYL hYe,
    N.mse_vRule_drift hτ j v hV _ ρ hY hYL hYe, hv, sub_self, mul_zero, mul_zero, add_zero,
    add_zero, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hd, sq_lt_sq]

end LevelNoisePortfolio

end Portfolio

end Credibility.VarianceBlend
