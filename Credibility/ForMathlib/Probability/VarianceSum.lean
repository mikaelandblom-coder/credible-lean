import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# The variance of a sum of correlated variables

Field-neutral facts, stated as they would be in Mathlib: nothing here mentions credibility.

* `ProbabilityTheory.variance_sum_ge_of_correlation_ge`: if every pair has correlation at least
  `r` (`cov(Xᵢ, Xⱼ) ≥ r·sd Xᵢ·sd Xⱼ`), then
  `Var(Σᵢ Xᵢ) ≥ (1 - r)·Σᵢ Var Xᵢ + r·(Σᵢ sd Xᵢ)²`;
* `ProbabilityTheory.variance_sum_eq_of_correlation_eq`: with every correlation equal to `r`,
  equality. With `n_eff = (Σ sd)²/Σ Var` this reads `Var(Σ) = Σ Var·(1 + r(n_eff - 1))`.
-/

open MeasureTheory Finset

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [Fintype ι]
  [DecidableEq ι]

/-- The double sum `Σᵢ Σⱼ cᵢⱼ` with `cᵢᵢ = sᵢ²` and `cᵢⱼ = r sᵢ sⱼ` off the diagonal. -/
lemma sum_sum_ite_sq (s : ι → ℝ) (r : ℝ) :
    ∑ i, ∑ j, (if i = j then s i ^ 2 else r * s i * s j)
      = (1 - r) * ∑ i, s i ^ 2 + r * (∑ i, s i) ^ 2 := by
  have h : ∀ i j, (if i = j then s i ^ 2 else r * s i * s j)
      = r * (s i * s j) + if i = j then (1 - r) * s i ^ 2 else 0 := fun i j => by
    split_ifs with hij
    · subst hij; ring
    · ring
  have h2 : ∑ i, ∑ j, r * (s i * s j) = r * (∑ i, s i) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j]
  rw [sum_congr rfl fun i _ => sum_add_distrib, sum_add_distrib, h2]
  simp only [sum_ite_eq, mem_univ, ite_true, ← mul_sum]
  ring

/-- **Pairwise correlations at least `r` add up in a sum**:
`Var(Σᵢ Xᵢ) ≥ (1 - r)·Σᵢ Var Xᵢ + r·(Σᵢ sd Xᵢ)²`. -/
theorem variance_sum_ge_of_correlation_ge {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) {r : ℝ}
    (hr : ∀ i j, i ≠ j → r * √(variance (X i) P) * √(variance (X j) P) ≤ covariance (X i) (X j) P) :
    (1 - r) * ∑ i, variance (X i) P + r * (∑ i, √(variance (X i) P)) ^ 2 ≤ variance (∑ i, X i) P := by
  have hs : ∀ i, √(variance (X i) P) ^ 2 = variance (X i) P := fun i => Real.sq_sqrt (variance_nonneg _ _)
  have key := sum_sum_ite_sq (fun i => √(variance (X i) P)) r
  simp only [hs] at key
  rw [variance_sum hX, ← key]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with hij
  · subst hij; rw [covariance_self (hX i).aemeasurable]
  · exact hr i j hij

/-- **…with equality when every correlation is `r`.** -/
theorem variance_sum_eq_of_correlation_eq {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) {r : ℝ}
    (hr : ∀ i j, i ≠ j → covariance (X i) (X j) P = r * √(variance (X i) P) * √(variance (X j) P)) :
    variance (∑ i, X i) P = (1 - r) * ∑ i, variance (X i) P + r * (∑ i, √(variance (X i) P)) ^ 2 := by
  have hs : ∀ i, √(variance (X i) P) ^ 2 = variance (X i) P := fun i => Real.sq_sqrt (variance_nonneg _ _)
  have key := sum_sum_ite_sq (fun i => √(variance (X i) P)) r
  simp only [hs] at key
  rw [variance_sum hX, ← key]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · subst hij; rw [covariance_self (hX i).aemeasurable]
  · exact hr i j hij

end ProbabilityTheory
