import Mathlib

/-!
# One common covariance against unequal volumes (finding S4, Finding 56)

The equal-covariance formula `zⱼ = τ²/(τ² + vⱼ − c)` (`Core.bestZ_of_equalCov`, handbook
`res:equalcov`) is fitted with one common `c`, the average of the pairwise covariances. Take the
noise of cohort `j` as `vⱼ = σ²/wⱼ` (volume `wⱼ`) and one correlation `ρ`, so the true covariances
are `cᵢₖ = ρ√(vᵢvₖ) = ρσ²/√(wᵢwₖ)` and their average over the ordered pairs `i ≠ k` is `c̄`.
Only numbers: these are the given second moments.

* `avgCov_gt_iff`: `c̄ > vⱼ` iff `ρ · avg_{i≠k} wⱼ/√(wᵢwₖ) > 1`. Every term is at least `1` when `j`
  is the largest cohort, which has the smallest `vⱼ` and fails first.
* `avgCov_le_of_ratio_le`: if `w_max/w_min ≤ 1/ρ` then `c̄ ≤ vⱼ` for every cohort: no failure.
* `avgCov_gt_of_dominant`: if every other cohort has volume below `ρ²·wⱼ`, then `c̄ > vⱼ`.
* `avgCov_gt_iff_two`: for two cohorts the threshold is exact, `c̄ > v₁` iff `ρ²w₁ > w₂`.
* `exists_bigZ`: once `c̄ > vⱼ`, some `τ² > 0` makes the fitted `zⱼ` as large as one likes (the
  denominator `τ² + vⱼ − c̄` vanishes at `τ² = c̄ − vⱼ`).

So the spread `1/ρ < w_max/w_min` is needed and, for two cohorts, `1/ρ²` is enough; with `ρ = 0.6`
these are `1.67` and `2.78`, ratios that portfolios of unequal size routinely exceed.
-/

open Finset Real

namespace Credibility.CommonCov

variable {J : Type*} [Fintype J]

/-- The average of the true covariances `ρσ²/√(wᵢwₖ)` over the ordered pairs `i ≠ k`: the
common `c` an unbiased pairwise fit targets. -/
noncomputable def avgCov (σ2 ρ : ℝ) (w : J → ℝ) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag, ρ * σ2 / √(w p.1 * w p.2)) /
    (Fintype.card J * (Fintype.card J - 1))

/-- The spread of the volumes as seen from cohort `j`: `avg_{i≠k} wⱼ/√(wᵢwₖ)`. -/
noncomputable def spread (w : J → ℝ) (j : J) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag, w j / √(w p.1 * w p.2)) /
    (Fintype.card J * (Fintype.card J - 1))

/-- `c̄ = ρ · (σ²/wⱼ) · Sⱼ`: the average covariance is the cohort's noise variance times `ρ` times
the spread seen from it. -/
lemma avgCov_eq (σ2 ρ : ℝ) (w : J → ℝ) (j : J) (hw : 0 < w j) :
    avgCov σ2 ρ w = ρ * (σ2 / w j) * spread w j := by
  unfold avgCov spread
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  field_simp

/-- **One common covariance exceeds a cohort's noise variance iff `ρ` times the volume spread
exceeds one**: `σ²/wⱼ < c̄ ↔ 1 < ρ · avg_{i≠k} wⱼ/√(wᵢwₖ)`. -/
theorem avgCov_gt_iff (σ2 ρ : ℝ) (w : J → ℝ) (j : J) (hσ : 0 < σ2) (hw : 0 < w j) :
    σ2 / w j < avgCov σ2 ρ w ↔ 1 < ρ * spread w j := by
  rw [avgCov_eq σ2 ρ w j hw]
  have hv : 0 < σ2 / w j := div_pos hσ hw
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Small spread, no failure**: if `ρ · w_max ≤ w_min` (the ratio `w_max/w_min` is at most
`1/ρ`), then `c̄ ≤ σ²/wⱼ` for every cohort `j`. -/
theorem avgCov_le_of_ratio_le (σ2 ρ : ℝ) (w : J → ℝ) (hσ : 0 < σ2) (hρ : 0 ≤ ρ)
    (hw : ∀ j, 0 < w j) (hJ : 2 ≤ Fintype.card J) {m M : ℝ} (hm : ∀ j, m ≤ w j)
    (hM : ∀ j, w j ≤ M) (hm0 : 0 < m) (hratio : ρ * M ≤ m) (j : J) :
    avgCov σ2 ρ w ≤ σ2 / w j := by
  have hN : (0 : ℝ) < Fintype.card J * (Fintype.card J - 1) := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    nlinarith
  have hcard : ((univ : Finset J).offDiag.card : ℝ) =
      Fintype.card J * (Fintype.card J - 1) := by
    rw [offDiag_card, card_univ]
    have : 1 ≤ Fintype.card J := by omega
    push_cast [Nat.cast_sub (Nat.le_mul_self _)]; ring
  have hterm : ∀ p ∈ (univ : Finset J).offDiag, ρ * σ2 / √(w p.1 * w p.2) ≤ σ2 / w j := by
    intro p _
    have hs : m ≤ √(w p.1 * w p.2) := by
      rw [show m = √(m * m) by rw [Real.sqrt_mul_self hm0.le]]
      exact Real.sqrt_le_sqrt (mul_le_mul (hm _) (hm _) hm0.le (hw _).le)
    have hsp : 0 < √(w p.1 * w p.2) := lt_of_lt_of_le hm0 hs
    rw [div_le_div_iff₀ hsp (hw j)]
    have : ρ * w j ≤ m := le_trans (mul_le_mul_of_nonneg_left (hM j) hρ) hratio
    nlinarith
  unfold avgCov
  rw [div_le_iff₀ hN]
  calc ∑ p ∈ (univ : Finset J).offDiag, ρ * σ2 / √(w p.1 * w p.2)
      ≤ ∑ _p ∈ (univ : Finset J).offDiag, σ2 / w j := sum_le_sum hterm
    _ = σ2 / w j * (Fintype.card J * (Fintype.card J - 1)) := by
      rw [sum_const, nsmul_eq_mul, hcard]; ring

/-- **A dominant cohort fails**: if `0 < ρ` and every other cohort has volume below `ρ²·wⱼ`,
then `c̄ > σ²/wⱼ`. (Pairs through `j` give `√(wⱼ/wₖ) > 1/ρ`, the others `wⱼ/√(wᵢwₖ) > 1/ρ²`.) -/
theorem avgCov_gt_of_dominant (σ2 ρ : ℝ) (w : J → ℝ) (hσ : 0 < σ2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hw : ∀ j, 0 < w j) (hJ : 2 ≤ Fintype.card J) (j : J)
    (hdom : ∀ k, k ≠ j → w k < ρ ^ 2 * w j) :
    σ2 / w j < avgCov σ2 ρ w := by
  rw [avgCov_gt_iff σ2 ρ w j hσ (hw j)]
  have hN : (0 : ℝ) < Fintype.card J * (Fintype.card J - 1) := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    nlinarith
  have hcard : ((univ : Finset J).offDiag.card : ℝ) =
      Fintype.card J * (Fintype.card J - 1) := by
    rw [offDiag_card, card_univ]
    have : 1 ≤ Fintype.card J := by omega
    push_cast [Nat.cast_sub (Nat.le_mul_self _)]; ring
  -- each term exceeds `1/ρ`, i.e. `ρ wⱼ > √(wᵢwₖ)`
  have hle : ∀ k, w k ≤ w j := fun k => by
    by_cases hk : k = j
    · rw [hk]
    · have := hdom k hk
      have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
      nlinarith [hw j]
  have hterm : ∀ p ∈ (univ : Finset J).offDiag, ρ⁻¹ < w j / √(w p.1 * w p.2) := by
    intro p hp
    obtain ⟨-, -, hne⟩ := mem_offDiag.mp hp
    have hpos : 0 < w p.1 * w p.2 := mul_pos (hw _) (hw _)
    have hsp : 0 < √(w p.1 * w p.2) := Real.sqrt_pos.mpr hpos
    rw [lt_div_iff₀ hsp, inv_mul_lt_iff₀ hρ]
    -- `w p.1 * w p.2 < (ρ wⱼ)²`
    have hprod : w p.1 * w p.2 < (ρ * w j) ^ 2 := by
      by_cases h1 : p.1 = j
      · have h2 : p.2 ≠ j := fun h => hne (h1.trans h.symm)
        have := hdom p.2 h2
        rw [h1]; nlinarith [hw j, hw p.2]
      · have := hdom p.1 h1
        have hb := hle p.2
        have h' : w p.1 * w p.2 < ρ ^ 2 * w j * w j :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right this (hw p.2))
            (mul_le_mul_of_nonneg_left hb (mul_nonneg (sq_nonneg _) (hw j).le))
        nlinarith
    have hρw : 0 ≤ ρ * w j := by have := hw j; positivity
    calc √(w p.1 * w p.2) < √((ρ * w j) ^ 2) := Real.sqrt_lt_sqrt hpos.le hprod
      _ = ρ * w j := Real.sqrt_sq hρw
  have hne : (univ : Finset J).offDiag.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < ((univ : Finset J).offDiag.card : ℝ) := hcard ▸ hN
    exact_mod_cast this
  have hsum : ∑ _p ∈ (univ : Finset J).offDiag, ρ⁻¹ <
      ∑ p ∈ (univ : Finset J).offDiag, w j / √(w p.1 * w p.2) := sum_lt_sum_of_nonempty hne hterm
  rw [sum_const, nsmul_eq_mul, hcard] at hsum
  unfold spread
  rw [mul_div_assoc', lt_div_iff₀ hN, one_mul]
  have := mul_lt_mul_of_pos_left hsum hρ
  rw [← mul_assoc, mul_comm ρ _, mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one] at this
  linarith

/-- **Two cohorts: the exact threshold.** With `c = ρσ²/√(w₁w₂)` and `0 < ρ`,
`σ²/w₁ < c ↔ w₂ < ρ²w₁`: the larger cohort's denominator can vanish once the volume ratio
exceeds `1/ρ²`. -/
theorem avgCov_gt_iff_two (σ2 ρ w₁ w₂ : ℝ) (hσ : 0 < σ2) (hρ : 0 < ρ) (h₁ : 0 < w₁)
    (h₂ : 0 < w₂) : σ2 / w₁ < ρ * σ2 / √(w₁ * w₂) ↔ w₂ < ρ ^ 2 * w₁ := by
  have hp : 0 < w₁ * w₂ := mul_pos h₁ h₂
  have hs : 0 < √(w₁ * w₂) := Real.sqrt_pos.mpr hp
  have hss : √(w₁ * w₂) ^ 2 = w₁ * w₂ := Real.sq_sqrt hp.le
  rw [div_lt_div_iff₀ h₁ hs]
  constructor
  · intro h
    have h1 : √(w₁ * w₂) < ρ * w₁ := by nlinarith
    have h2 : √(w₁ * w₂) ^ 2 < (ρ * w₁) ^ 2 := by nlinarith
    nlinarith
  · intro h
    have h2 : √(w₁ * w₂) ^ 2 < (ρ * w₁) ^ 2 := by nlinarith
    have h1 : √(w₁ * w₂) < ρ * w₁ := by
      have hρw : 0 ≤ ρ * w₁ := by positivity
      nlinarith
    nlinarith

/-- `avgCov` is the two-cohort covariance when `J` has two elements. -/
theorem avgCov_two (σ2 ρ : ℝ) (w : Fin 2 → ℝ) :
    avgCov σ2 ρ w = ρ * σ2 / √(w 0 * w 1) := by
  have hoff : (univ : Finset (Fin 2)).offDiag = {(0, 1), (1, 0)} := by decide
  simp only [avgCov, hoff, Fintype.card_fin]
  rw [sum_pair (by decide)]
  simp only [mul_comm (w 1) (w 0)]
  norm_num

/-- **Then the fitted factor is unbounded**: if `v < c`, the factor `τ²/(τ² + v − c)` exceeds any
bound `B` for some `τ² > 0` (just above `c − v`, where the denominator vanishes). -/
theorem exists_bigZ (v c : ℝ) (hvc : v < c) (B : ℝ) :
    ∃ τ2 : ℝ, 0 < τ2 ∧ B < τ2 / (τ2 + v - c) := by
  set d := c - v
  have hd : 0 < d := sub_pos.mpr hvc
  set ε := d / (|B| + 1)
  have hB : 0 < |B| + 1 := by positivity
  have hε : 0 < ε := div_pos hd hB
  refine ⟨d + ε, by linarith, ?_⟩
  have hden : d + ε + v - c = ε := by simp only [d]; ring
  rw [hden, lt_div_iff₀ hε]
  have : B * ε ≤ |B| * ε := mul_le_mul_of_nonneg_right (le_abs_self B) hε.le
  have hdε : d = (|B| + 1) * ε := by simp only [ε]; field_simp
  nlinarith

end Credibility.CommonCov
