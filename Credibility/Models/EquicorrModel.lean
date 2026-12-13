import Credibility.Models.Equicorr
import Credibility.Models.Model
/-!
# The thesis model with one correlation: its BLUP is three means

In the thesis model (`Model`) with one common correlation `r` between cohorts, `K` is diagonal
plus rank one whenever each cohort's noise has the same shape over the periods,
`σⱼₜ = cⱼ eₜ` (for `σⱼₜ² = σⱼ²/wⱼₜ`: stable volume shares, `wⱼₜ = vⱼuₜ`). Then the noise of
the cohort estimate `μ̂ⱼ` has standard deviation `sⱼ = cⱼ/√(Σₜ eₜ⁻²)` and
`Kᵢₖ = τ²δᵢₖ + (δᵢₖ + (1 - δᵢₖ) r) sᵢsₖ`, so the best linear unbiased predictor is the three-term
blend of `Core.blupWeight_equicorr`: own estimate with `zⱼ = τ²/(τ² + (1 - r)sⱼ²)`, a share of the
`s`-weighted mean, the rest on the GLS mean. With equal `sⱼ` (equal volumes) it is the blend.

Note `s` is the noise of the cohort *estimate*: unequal volumes alone make the `sⱼ` unequal.
-/

open Finset Matrix

namespace Credibility.Model

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- With a stable noise shape `σⱼₜ = cⱼeₜ`, the inverse-variance weights are the same for every
cohort and `σ²ᵢⱼ = cᵢcⱼ / Σₜ eₜ⁻²`. -/
theorem σ2_of_stable (M : Model J T) {c : J → ℝ} {e : T → ℝ} (hc : ∀ j, c j ≠ 0)
    (he : ∀ t, e t ≠ 0) (hσ : ∀ j t, M.σ j t = c j * e t) (i j : J) :
    M.σ2 i j = c i * c j / ∑ t, (e t ^ 2)⁻¹ := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp [Model.σ2]
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ s, (e s ^ 2)⁻¹ := ⟨_, rfl⟩
  have hS : 0 < S := hSdef ▸
    sum_pos (fun s _ => inv_pos.mpr (by have := he s; positivity)) univ_nonempty
  have ha : ∀ k t, M.a k t = (e t ^ 2)⁻¹ / S := fun k t => by
    have hck : c k ^ 2 ≠ 0 := pow_ne_zero 2 (hc k)
    have : ∑ s, (M.σ k s ^ 2)⁻¹ = (c k ^ 2)⁻¹ * S := by
      rw [hSdef, mul_sum]; exact sum_congr rfl fun s _ => by rw [hσ, mul_pow, mul_inv]
    rw [Model.a, invVarWeight, this, hσ, mul_pow, mul_inv]
    have := hc k
    field_simp
  have hterm : ∀ t, M.a i t * M.a j t * M.σ i t * M.σ j t = c i * c j / S ^ 2 * (e t ^ 2)⁻¹ :=
    fun t => by
      rw [ha, ha, hσ, hσ]
      have := he t
      field_simp
  rw [← hSdef, Model.σ2, sum_congr rfl fun t _ => hterm t, ← mul_sum, ← hSdef]
  field_simp

/-- **The thesis model with one correlation and a stable noise shape: the BLUP is three means.**
If `σⱼₜ = cⱼeₜ` (`cⱼ > 0`, `eₜ ≠ 0`), `ρᵢⱼ = r ≤ 1` for `i ≠ j` and `K` is positive definite,
then with `sⱼ = cⱼ/√(Σₜ eₜ⁻²)`, the noise standard deviation of `μ̂ⱼ`, the best linear unbiased
predictor of `μⱼ` is `zⱼ μ̂ⱼ + yⱼ μ̂^s + (1 - zⱼ - yⱼ) μ̂`, `zⱼ = τ²/(τ² + (1 - r)sⱼ²)`. -/
theorem blupWeight_of_stable (M : Model J T) (hK : M.K.PosDef) {c : J → ℝ} {e : T → ℝ}
    (hc : ∀ j, 0 < c j) (he : ∀ t, e t ≠ 0) (hσ : ∀ j t, M.σ j t = c j * e t) {r : ℝ}
    (hρ : ∀ i j, i ≠ j → M.ρ i j = r) (hr : r ≤ 1) (j : J) :
    Core.blupWeight M.K (M.τ2 • (1 : Matrix J J ℝ)) j
      = (M.τ2 / (M.τ2 + (1 - r) * (c j / √(∑ t, (e t ^ 2)⁻¹)) ^ 2)) • Pi.single j 1
        + Core.loadShare (fun i => M.τ2 + (1 - r) * (c i / √(∑ t, (e t ^ 2)⁻¹)) ^ 2)
            (fun i => c i / √(∑ t, (e t ^ 2)⁻¹)) r M.τ2 j
          • Core.loadWeight (fun i => M.τ2 + (1 - r) * (c i / √(∑ t, (e t ^ 2)⁻¹)) ^ 2)
            (fun i => c i / √(∑ t, (e t ^ 2)⁻¹))
        + (1 - M.τ2 / (M.τ2 + (1 - r) * (c j / √(∑ t, (e t ^ 2)⁻¹)) ^ 2)
            - Core.loadShare (fun i => M.τ2 + (1 - r) * (c i / √(∑ t, (e t ^ 2)⁻¹)) ^ 2)
              (fun i => c i / √(∑ t, (e t ^ 2)⁻¹)) r M.τ2 j) • glsWeight M.K := by
  have : Nonempty T := M.nonempty_of_posDef hK j
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ t, (e t ^ 2)⁻¹ := ⟨_, rfl⟩
  have hS : 0 < S := hSdef ▸
    sum_pos (fun s _ => inv_pos.mpr (by have := he s; positivity)) univ_nonempty
  rw [← hSdef]
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS.le
  have hsqne : √S ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  refine Core.blupWeight_equicorr hK (fun i k => ?_) M.τ2_pos hr
    (fun i => div_nonneg (hc i).le (Real.sqrt_nonneg _))
    ⟨j, div_pos (hc j) (Real.sqrt_pos.mpr hS)⟩ j
  rw [M.K_apply, M.σ2_of_stable (fun j => (hc j).ne') he hσ, ← hSdef]
  split_ifs with hik
  · subst hik; rw [M.ρ_self]; field_simp; rw [hsq]; ring
  · rw [hρ i k hik]; field_simp; rw [hsq]; ring

end Credibility.Model
