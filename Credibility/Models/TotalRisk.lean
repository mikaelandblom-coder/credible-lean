import Credibility.Moments.Moments
import Credibility.ForMathlib.Probability.VarianceSum

/-!
# The noise of a total over correlated cohorts (Finding 67, S113)

A noise correlation between cohorts can be too weak to move any rate (Finding 65), yet it adds up
in a total over the cohorts (a treaty, a fund, a region's book). In the thesis model with one
common correlation `r` between cohorts, the period-`t` noise of the total,
`Σⱼ σⱼₜεⱼₜ`, has variance `(1 - r)Σⱼ σⱼₜ² + r(Σⱼ σⱼₜ)² = Σⱼ σⱼₜ²·(1 + r(n_eff - 1))`,
`n_eff = (Σ σ)²/Σ σ²`: independence would give only `Σⱼ σⱼₜ²`. The general fact, for any
variables with pairwise correlation at least `r`, is
`ProbabilityTheory.variance_sum_ge_of_correlation_ge`. Distribution-free.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.Model.Noise

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable {Ω : Type*} [MeasurableSpace Ω] {M : Model J T} {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype T] in
/-- **The noise of a period total under one common correlation.** If `ρᵢⱼ = r` for all
`i ≠ j`, then `Var(Σⱼ σⱼₜεⱼₜ) = (1 - r)Σⱼ σⱼₜ² + r(Σⱼ σⱼₜ)²`. -/
theorem variance_noiseTotal (N : M.Noise P) (t : T) {r : ℝ} (hρ : ∀ i j, i ≠ j → M.ρ i j = r) :
    variance (∑ j, fun ω => M.σ j t * N.ε j t ω) P
      = (1 - r) * ∑ j, M.σ j t ^ 2 + r * (∑ j, M.σ j t) ^ 2 := by
  have hX : ∀ j, MemLp (fun ω => M.σ j t * N.ε j t ω) 2 P := fun j => (N.ε_memLp j t).const_mul _
  have hvar : ∀ j, variance (fun ω => M.σ j t * N.ε j t ω) P = M.σ j t ^ 2 := fun j => by
    rw [variance_const_mul, ← covariance_self (N.ε_memLp j t).aemeasurable, N.cov_ε_ε, M.ρ_self]
    simp
  have hsd : ∀ j, √(variance (fun ω => M.σ j t * N.ε j t ω) P) = M.σ j t := fun j => by
    rw [hvar, Real.sqrt_sq (M.σ_pos j t).le]
  have h := variance_sum_eq_of_correlation_eq hX (r := r) fun i j hij => by
    rw [hsd, hsd, covariance_const_mul_left, covariance_const_mul_right, N.cov_ε_ε, hρ i j hij]
    simp; ring
  rw [h, sum_congr rfl fun j _ => hsd j, sum_congr rfl fun j _ => hvar j]

end Credibility.Model.Noise
