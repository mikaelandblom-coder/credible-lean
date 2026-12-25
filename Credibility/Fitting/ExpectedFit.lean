import Credibility.Core.ExpectedFit
import Credibility.Models.Hierarchical

/-! # The thesis model: Bühlmann–Straub at the expected `τ̂²` (Finding 194)

`Core.predMse_expectedFit_le` for the thesis model with a common base variance, where the
working variance is the expectation of the classical `τ̂²` (`Model.tauHatBS_unbiased_corr`),
cut at zero. It is a constant: nothing here bounds the fit with the random estimate. -/

open Finset Matrix

namespace Credibility.Model

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Model J T)

/-- **The volume-weighted average noise covariance** `c̄ = Σᵢ≠ₖ wᵢ*wₖ*σ²ᵢₖρᵢₖ / Σᵢ≠ₖ wᵢ*wₖ*` between
cohort means: `τ̂²` is unbiased for `τ² - c̄` (`tauHatBS_unbiased_corr`). -/
noncomputable def avgNoiseCov (w : J → T → ℝ) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag,
      wtot w p.1 * wtot w p.2 * (M.σ2 p.1 p.2 * M.ρ p.1 p.2))
    / ∑ p ∈ (univ : Finset J).offDiag, wtot w p.1 * wtot w p.2

/-- **Bühlmann–Straub at the expected `τ̂²`, any number of correlated cohorts** (Finding 194).
Common base variance `σⱼ = s > 0`, at least two years and two cohorts, average noise covariance
`c̄ ≥ 0`, and the eigenvalues of the noise correlation matrix of the cohort means in `[a, A]`,
`a > 0`. Then the classical `τ̂²` is unbiased for `τ² - c̄`, and Bühlmann–Straub's rule with the
constant `max(τ² - c̄, 0)` for `τ²` has mean squared error at most `A/a` times the smallest, for
every cohort `j`. The fit with the random `τ̂²` can cost more or less; it is not bounded here. -/
theorem expectedFit_le {w : J → T → ℝ} (sig : J → ℝ) (hw : ∀ j t, 0 < w j t)
    (hσ : ∀ j t, M.σ j t = sig j / √(w j t)) (hT : 2 ≤ Fintype.card T)
    (hJ : 2 ≤ Fintype.card J) {s a A : ℝ} (hs0 : 0 < s) (hs : ∀ j, sig j = s)
    (hc : 0 ≤ M.avgNoiseCov w) (ha : 0 < a)
    (hlo : ∀ y : J → ℝ, a * ∑ i, M.errCov i i * y i ^ 2 ≤ y ⬝ᵥ (M.errCov *ᵥ y))
    (hhi : ∀ y : J → ℝ, y ⬝ᵥ (M.errCov *ᵥ y) ≤ A * ∑ i, M.errCov i i * y i ^ 2) (j : J) :
    Core.UnbiasedMean M.cov (oneMean J T) (tauHatBS w) (M.τ2 - M.avgNoiseCov w) ∧
    a * Core.predMse M.K ((M.τ2 • 1 : Matrix J J ℝ) j) M.τ2
        (Core.blupWeight (diagonal fun i => max (M.τ2 - M.avgNoiseCov w) 0 + M.errCov i i)
          (max (M.τ2 - M.avgNoiseCov w) 0 • 1) j)
      ≤ A * Core.predMse M.K ((M.τ2 • 1 : Matrix J J ℝ) j) M.τ2
          (Core.blupWeight M.K (M.τ2 • 1) j) := by
  refine ⟨M.tauHatBS_unbiased_corr sig hw hσ hT hJ hs, ?_⟩
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hW : ∀ k, 0 < wtot w k := wtot_pos hw
  have hK : M.K = M.τ2 • 1 + M.errCov := by rw [M.errCov_eq]; abel
  have hsym : M.errCov.IsHermitian := by
    ext i k
    simp only [conjTranspose_apply, errCov, of_apply, star_trivial, σ2]
    rw [M.ρ_symm k i]
    congr 1
    exact sum_congr rfl fun t _ => by ring
  obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card (α := J) (by omega)
  have hD : 0 < ∑ p ∈ (univ : Finset J).offDiag, wtot w p.1 * wtot w p.2 :=
    sum_pos (fun r _ => mul_pos (hW _) (hW _)) ⟨(p, q), by simp [hpq]⟩
  have hmax : max (M.τ2 - M.avgNoiseCov w) 0 = M.τ2 - min M.τ2 (M.avgNoiseCov w) := by
    rcases le_total M.τ2 (M.avgNoiseCov w) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), sub_self]
    · rw [min_eq_right h, max_eq_left (by linarith)]
  have key := Core.predMse_expectedFit_le (κ := min M.τ2 (M.avgNoiseCov w)) (s2 := s ^ 2)
    M.τ2_pos hsym hW (by positivity) (fun i => M.σ2ρ_self_common sig hw hσ hs i) ha hlo hhi
    (le_min M.τ2_pos.le hc) (min_le_left _ _)
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le).trans_eq
      (div_mul_cancel₀ _ hD.ne')) j
  rw [hmax, hK]
  simpa using key

end Credibility.Model
