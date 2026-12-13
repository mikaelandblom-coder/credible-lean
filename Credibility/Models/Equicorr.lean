import Mathlib
import Credibility.Core.Core
import Credibility.Models.Crossed
/-!
# One common correlation: the BLUP as a three-term blend

With one noise correlation `ρ` between all cohorts, `Kᵢᵢ = τ² + σᵢ²` and `Kᵢₖ = ρσᵢσₖ`, so
`K = diag(τ² + (1 - ρ)σⱼ²) + ρσσᵀ`: diagonal plus rank one. Then (Sherman–Morrison) `K⁻¹eⱼ` lies
in the span of `eⱼ` and `D⁻¹σ`, and the best linear unbiased predictor of `μⱼ` (uncorrelated
levels, `L = τ²I`) is a blend of three estimates:
`zⱼ μ̂ⱼ + yⱼ μ̂^σ + (1 - zⱼ - yⱼ) μ̂`, with `zⱼ = τ²/dⱼ`, the GLS mean `μ̂`, and the mean
`μ̂^σ` with weights `∝ σᵢ/dᵢ`. When all `σᵢ` are equal, `μ̂^σ = μ̂` and the three terms collapse
to the blend with `z = τ²/(Kⱼⱼ - Kᵢⱼ)` (`blendWeight_eq_blupWeight_of_equalCol`).

Stated at the `K` level for any `K = diag(d) + c·uuᵀ` (`d > 0`); the common correlation is the
case `d = τ² + (1 - ρ)σ²`, `u = σ`, `c = ρ`. Same structure as the constant-correlation
covariance of Elton & Gruber (1973) used by Ledoit & Wolf (2004) and as single-index
minimum-variance portfolios (`studies/literature.md` §10aj).
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The weights `(uᵢ/dᵢ) / Σₖ uₖ/dₖ` of the `u`-weighted mean (for the common correlation: the
`σ`-weighted mean, `uᵢ = σᵢ`). -/
noncomputable def loadWeight (d u : J → ℝ) (i : J) : ℝ := (u i / d i) / ∑ k, u k / d k

/-- The weight `yⱼ = -zⱼ c uⱼ (Σₖ uₖ/dₖ) / (1 + c Σₖ uₖ²/dₖ)` of the `u`-weighted mean in
the best predictor, `zⱼ = τ²/dⱼ`. -/
noncomputable def loadShare (d u : J → ℝ) (c τ2 : ℝ) (j : J) : ℝ :=
  -(τ2 / d j) * (c * u j * ∑ k, u k / d k) / (1 + c * ∑ k, u k ^ 2 / d k)

/-- `(diag(d) + c·uuᵀ) x = d ⊙ x + c (uᵀx) u`. -/
lemma mulVec_diag_add_rankOne (d u : J → ℝ) (c : ℝ) (x : J → ℝ) (i : J) :
    ((diagonal d + c • vecMulVec u u) *ᵥ x) i = d i * x i + c * u i * ∑ k, u k * x k := by
  classical
  rw [add_mulVec, smul_mulVec, vecMulVec_mulVec]
  simp [mulVec_diagonal, dotProduct, mul_assoc]

/-- `1 + c Σₖ uₖ²/dₖ > 0` when `diag(d) + c·uuᵀ` is positive definite and `Σₖ uₖ/dₖ ≠ 0`:
the quadratic form at `aᵢ = uᵢ/dᵢ` is `Q(1 + cQ)` with `Q = Σₖ uₖ²/dₖ`. -/
lemma one_add_mul_pos_of_posDef {d u : J → ℝ} {c : ℝ} (hd : ∀ i, 0 < d i)
    (hK : (diagonal d + c • vecMulVec u u).PosDef) (hs : ∑ k, u k / d k ≠ 0) :
    0 < 1 + c * ∑ k, u k ^ 2 / d k := by
  set a : J → ℝ := fun i => u i / d i
  have ha : a ≠ 0 := by
    intro h; apply hs
    have : ∀ k, u k / d k = 0 := fun k => congrFun h k
    exact Finset.sum_eq_zero fun k _ => this k
  have hQ : ∑ k, u k * a k = ∑ k, u k ^ 2 / d k :=
    sum_congr rfl fun k _ => by simp [a]; ring
  have hpos := hK.dotProduct_mulVec_pos ha
  simp only [star_trivial] at hpos
  have hform : a ⬝ᵥ ((diagonal d + c • vecMulVec u u) *ᵥ a)
      = (∑ k, u k ^ 2 / d k) * (1 + c * ∑ k, u k ^ 2 / d k) := by
    have : (diagonal d + c • vecMulVec u u) *ᵥ a
        = fun i => u i * (1 + c * ∑ k, u k ^ 2 / d k) := by
      funext i; rw [mulVec_diag_add_rankOne, hQ]
      simp only [a]; field_simp [(hd i).ne']
    rw [this]
    simp only [dotProduct, a]
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by field_simp [(hd k).ne']
  rw [hform] at hpos
  have hQ0 : 0 ≤ ∑ k, u k ^ 2 / d k :=
    sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hd k).le
  by_contra h
  push Not at h
  nlinarith

/-- **Diagonal plus rank one: the BLUP is a three-term blend** (Sherman–Morrison). For
`K = diag(d) + c·uuᵀ` positive definite and uncorrelated levels `L = τ²I`, the best linear
unbiased predictor of `μⱼ` puts `zⱼ = τ²/dⱼ` on the cohort's own estimate, `yⱼ` (`loadShare`)
on the `u`-weighted mean (`loadWeight`) and the rest on the GLS mean. -/
theorem blupWeight_diag_add_rankOne {d u : J → ℝ} {c τ2 : ℝ} (hd : ∀ i, 0 < d i)
    (hK : (diagonal d + c • vecMulVec u u).PosDef) (hs : ∑ k, u k / d k ≠ 0) (j : J) :
    blupWeight (diagonal d + c • vecMulVec u u) (τ2 • (1 : Matrix J J ℝ)) j
      = (τ2 / d j) • Pi.single j 1 + loadShare d u c τ2 j • loadWeight d u
        + (1 - τ2 / d j - loadShare d u c τ2 j) • glsWeight (diagonal d + c • vecMulVec u u) := by
  have : Nonempty J := ⟨j⟩
  set K := diagonal d + c • vecMulVec u u with hKdef
  set S := ∑ k, u k / d k
  set Q := ∑ k, u k ^ 2 / d k
  have hq := one_add_mul_pos_of_posDef hd hK hs
  have hQ : ∑ k, u k * loadWeight d u k = Q / S := by
    simp only [loadWeight, Q]
    rw [sum_div]
    exact sum_congr rfl fun k _ => by ring
  -- `K eⱼ = dⱼ eⱼ + c uⱼ u` and `K g = (1 + cQ)/S · u`.
  have he : ∀ i, (K *ᵥ Pi.single j 1) i = d i * (Pi.single j (1 : ℝ) : J → ℝ) i + c * u i * u j := by
    intro i; rw [hKdef, mulVec_diag_add_rankOne]
    simp [Pi.single_apply]
  have hg : ∀ i, (K *ᵥ loadWeight d u) i = u i * (1 + c * Q) / S := by
    intro i; rw [hKdef, mulVec_diag_add_rankOne, hQ]
    change d i * (u i / d i / S) + c * u i * (Q / S) = _
    field_simp [(hd i).ne']
  refine (eq_blupWeight_of_mulVec hK _ j
    (c := (1 - τ2 / d j - loadShare d u c τ2 j) * (invTotal K)⁻¹) (fun i => ?_) ?_).symm
  · rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_glsWeight hK]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, hg,
      Matrix.smul_apply, loadShare]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, Matrix.one_apply_eq]
      field_simp [(hd i).ne', hq.ne']
      ring
    · simp only [Pi.single_eq_of_ne hij, Matrix.one_apply_ne' hij]
      field_simp [(hd j).ne', hq.ne']
      ring
  · have hg1 : ∑ i, loadWeight d u i = 1 := by
      simp only [loadWeight, ← sum_div]; exact div_self hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      sum_glsWeight hK, hg1, Finset.sum_pi_single', mem_univ, ite_true]
    ring

/-- With equal loadings `uᵢ = s ≠ 0` the `u`-weighted mean is the GLS mean: `K = diag(d) + cs²·11ᵀ`
has the GLS weights of `diag(d)` (`glsWeight_add_rankOne`), `∝ 1/dᵢ`. -/
theorem loadWeight_eq_glsWeight_of_const {d u : J → ℝ} {c s : ℝ} (hd : ∀ i, 0 < d i)
    (hK : (diagonal d + c • vecMulVec u u).PosDef) (hs : s ≠ 0) (hu : ∀ i, u i = s) :
    loadWeight d u = glsWeight (diagonal d + c • vecMulVec u u) := by
  have hD : (diagonal d).PosDef := posDef_diagonal_iff.mpr hd
  have hrank : diagonal d + c • vecMulVec u u = diagonal d + (c * s ^ 2) • vecMulVec 1 1 := by
    congr 1; ext i k; simp [vecMulVec_apply, hu]; left; ring
  rw [hrank] at hK ⊢
  rw [glsWeight_add_rankOne hD _ hK]
  funext i
  have hx : diagonal d *ᵥ (fun k => (d k)⁻¹) = 1 := by
    funext k; simp [mulVec_diagonal, (hd k).ne']
  rw [glsWeight_of_mulVec hD hx, loadWeight]
  simp only [hu, div_eq_mul_inv, ← mul_sum]
  field_simp

/-- **…and the three terms collapse to the blend.** With equal loadings the best predictor is
the blend with `z = τ²/dⱼ`. -/
theorem blupWeight_diag_add_rankOne_const {d u : J → ℝ} {c s τ2 : ℝ} (hd : ∀ i, 0 < d i)
    (hK : (diagonal d + c • vecMulVec u u).PosDef) (hs : s ≠ 0) (hu : ∀ i, u i = s) (j : J) :
    blupWeight (diagonal d + c • vecMulVec u u) (τ2 • (1 : Matrix J J ℝ)) j
      = blendWeight (diagonal d + c • vecMulVec u u) j (τ2 / d j) := by
  have : Nonempty J := ⟨j⟩
  have hS : ∑ k, u k / d k ≠ 0 := by
    simp only [hu]
    have : 0 < ∑ k : J, 1 / d k := sum_pos (fun k _ => by have := hd k; positivity) univ_nonempty
    rw [show ∑ k, s / d k = s * ∑ k : J, 1 / d k by rw [mul_sum]; simp [div_eq_mul_inv]]
    exact mul_ne_zero hs this.ne'
  rw [blupWeight_diag_add_rankOne hd hK hS, loadWeight_eq_glsWeight_of_const hd hK hs hu,
    blendWeight]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **One common correlation.** With `Kᵢᵢ = τ² + σᵢ²` and `Kᵢₖ = ρσᵢσₖ` (`τ² > 0`, `ρ ≤ 1`,
`σ ≥ 0`, some `σᵢ > 0`), `K = diag(τ² + (1 - ρ)σ²) + ρσσᵀ` and the best linear unbiased predictor
of `μⱼ` is `zⱼ μ̂ⱼ + yⱼ μ̂^σ + (1 - zⱼ - yⱼ) μ̂`, `zⱼ = τ²/(τ² + (1 - ρ)σⱼ²)`. -/
theorem blupWeight_equicorr {K : Matrix J J ℝ} {σ : J → ℝ} {τ2 ρ : ℝ} (hK : K.PosDef)
    (hKe : ∀ i k, K i k = if i = k then τ2 + σ i ^ 2 else ρ * σ i * σ k)
    (hτ : 0 < τ2) (hρ : ρ ≤ 1) (hσ : ∀ i, 0 ≤ σ i) (hσ0 : ∃ i, 0 < σ i) (j : J) :
    blupWeight K (τ2 • (1 : Matrix J J ℝ)) j
      = (τ2 / (τ2 + (1 - ρ) * σ j ^ 2)) • Pi.single j 1
        + loadShare (fun i => τ2 + (1 - ρ) * σ i ^ 2) σ ρ τ2 j
            • loadWeight (fun i => τ2 + (1 - ρ) * σ i ^ 2) σ
        + (1 - τ2 / (τ2 + (1 - ρ) * σ j ^ 2)
            - loadShare (fun i => τ2 + (1 - ρ) * σ i ^ 2) σ ρ τ2 j) • glsWeight K := by
  have hd : ∀ i, 0 < τ2 + (1 - ρ) * σ i ^ 2 := fun i => by
    have := mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg (σ i)); linarith
  have hKeq : K = diagonal (fun i => τ2 + (1 - ρ) * σ i ^ 2) + ρ • vecMulVec σ σ := by
    ext i k
    rw [hKe]
    by_cases hik : i = k
    · subst hik; simp [vecMulVec_apply]; ring
    · simp [hik, vecMulVec_apply, mul_assoc]
  have hS : ∑ k, σ k / (τ2 + (1 - ρ) * σ k ^ 2) ≠ 0 := by
    obtain ⟨i, hi⟩ := hσ0
    refine (sum_pos' (fun k _ => div_nonneg (hσ k) (hd k).le)
      ⟨i, mem_univ _, div_pos hi (hd i)⟩).ne'
  subst hKeq
  exact blupWeight_diag_add_rankOne hd hK hS j

/-- **…and with equal `σᵢ = s > 0` it is the blend** with `z = τ²/(τ² + (1 - ρ)s²)`. -/
theorem blupWeight_equicorr_const {K : Matrix J J ℝ} {τ2 ρ s : ℝ} (hK : K.PosDef)
    (hKe : ∀ i k, K i k = if i = k then τ2 + s ^ 2 else ρ * s * s)
    (hτ : 0 < τ2) (hρ : ρ ≤ 1) (hs : 0 < s) (j : J) :
    blupWeight K (τ2 • (1 : Matrix J J ℝ)) j = blendWeight K j (τ2 / (τ2 + (1 - ρ) * s ^ 2)) := by
  have hd : ∀ _ : J, 0 < τ2 + (1 - ρ) * s ^ 2 := fun _ => by
    have := mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg s); linarith
  have hKeq : K = diagonal (fun _ : J => τ2 + (1 - ρ) * s ^ 2) + ρ • vecMulVec (fun _ => s)
      (fun _ => s) := by
    ext i k
    rw [hKe]
    by_cases hik : i = k
    · subst hik; simp [vecMulVec_apply]; ring
    · simp [hik, vecMulVec_apply, mul_assoc]
  subst hKeq
  exact blupWeight_diag_add_rankOne_const hd hK hs.ne' (fun _ => rfl) j

end Core
end Credibility
