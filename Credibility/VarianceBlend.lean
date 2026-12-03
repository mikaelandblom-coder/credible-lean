import Credibility.VcKappa
import Credibility.Layers
import Credibility.ForMathlib.Probability.Lyapunov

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

end Credibility.VarianceBlend
