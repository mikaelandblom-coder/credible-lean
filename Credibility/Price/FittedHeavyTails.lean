import Credibility.Price.FittedAgainstBest
/-!
# No skewness condition saves `max(own, 2·best)`: symmetric heavy tails break it (Finding 197) [E]

`two_fitted_le` bounds the random `τ̂²` by own experience or twice the best rule for normal-like claims. Finding 195 asked how *skewed* claims may be.
`skewness_free_failure`: two levels with one symmetric law, two symmetric noises, all four independent (a product measure), every third moment zero; the fit's error is
still more than 1.3 times that bound. The own noise is `0` with probability 0.99 and `±10` otherwise: rare large deviations, not skewness.
-/

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Credibility.FittedBest.HeavyTails

/-- A fair coin. -/
noncomputable def coin : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- `0` with probability 0.99, `±1` with 0.005 each. -/
noncomputable def rare : Measure (Fin 3) :=
  (99 / 100 : ℝ≥0∞) • Measure.dirac 0 + (1 / 200 : ℝ≥0∞) • Measure.dirac 1 + (1 / 200 : ℝ≥0∞) • Measure.dirac 2

lemma coin_real (b : Bool) : coin.real {b} = 1 / 2 := by
  cases b <;> simp [coin, Measure.real]

lemma rare_real (a : Fin 3) : rare.real {a} = ![99 / 100, 1 / 200, 1 / 200] a := by
  fin_cases a <;> simp [rare, Measure.real]

instance : IsProbabilityMeasure coin := ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

instance : IsProbabilityMeasure rare := ⟨by
  have : (99 / 100 : ℝ≥0∞) + 1 / 200 + 1 / 200 = 1 := by
    rw [← ENNReal.toReal_eq_one_iff, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  simpa [rare] using this⟩

/-- Levels of the two cohorts, then their noises. -/
abbrev Ω := (Bool × Bool) × (Fin 3 × Bool)

/-- Everything independent. -/
noncomputable abbrev P : Measure Ω := (coin.prod coin).prod (rare.prod coin)

/-- `±1/2`. -/
noncomputable def half (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

/-- Levels `±1/2`, variance `1/4`. -/
noncomputable def L (j : Fin 2) (x : Ω) : ℝ := ![half x.1.1, half x.1.2] j

/-- Noises: `0` or `±10`, variance `1`; and `±1/10`, variance `1/100`. -/
noncomputable def e (j : Fin 2) (x : Ω) : ℝ := ![![0, 10, -10] x.2.1, half x.2.2 / 5] j

lemma integral_P (f : Ω → ℝ) :
    ∫ x, f x ∂P = ∑ a, ∑ b, ∑ c, ∑ d, 1 / 2 * (1 / 2) * (![99 / 100, 1 / 200, 1 / 200] c * (1 / 2)) * f ((a, b), (c, d)) := by
  rw [integral_fintype .of_finite]
  have h : ∀ x : Ω, P.real {x} = 1 / 2 * (1 / 2) * (![99 / 100, 1 / 200, 1 / 200] x.2.1 * (1 / 2)) := by
    rintro ⟨⟨a, b⟩, c, d⟩
    simp only [P, ← Set.singleton_prod_singleton, measureReal_prod_prod, coin_real, rare_real]
  simp only [h, smul_eq_mul, Fintype.sum_prod_type]

lemma world : World P 0 (1 / 4) (diagonal ![1, 1 / 100]) L e where
  measL _ := measurable_of_finite _
  mease _ := measurable_of_finite _
  memL _ := .of_discrete
  meme _ := .of_discrete
  meanL j := by
    rw [integral_P]; fin_cases j <;> simp [L, half, Fin.sum_univ_three]
  meane j := by
    rw [integral_P]; fin_cases j <;> simp [e, half, Fin.sum_univ_three]; norm_num
  covL i j := by
    rw [integral_P]; fin_cases i <;> fin_cases j <;> simp [L, half, Fin.sum_univ_three] <;> norm_num
  cove i j := by
    rw [integral_P]; fin_cases i <;> fin_cases j <;> simp [e, half, Fin.sum_univ_three] <;> norm_num
  cross i j := by
    rw [integral_P]; fin_cases i <;> fin_cases j <;> simp [L, e, half, Fin.sum_univ_three] <;> norm_num

/-- **No condition on skewness is enough.** Volumes 1 and 100, `σ² = 1` known, `τ² = 1/4`; levels and noises independent (`P` is a product) and symmetric, so
every third moment is zero. The fit's error for cohort 1 is more than `1.3·max(v₁, 2·best)`. -/
theorem skewness_free_failure :
    World P 0 (1 / 4) (diagonal ![1, 1 / 100]) L e ∧ (∀ j, ∫ x, L j x ^ 3 ∂P = 0) ∧ (∀ j, ∫ x, e j x ^ 3 ∂P = 0) ∧
      ∃ d : Fin 2 → ℝ, ∑ j, d j = 1 ∧
        13 / 10 * max (1 : ℝ) (2 * ∫ x, (∑ j, d j * (L j x + e j x) - L 0 x) ^ 2 ∂P)
          < ∫ x, (fitted ![1, 100] 1 (fun j => L j x + e j x) 0 - L 0 x) ^ 2 ∂P := by
  refine ⟨world, fun j => ?_, fun j => ?_, ![1 / 3, 2 / 3], by simp [Fin.sum_univ_two]; norm_num, ?_⟩
  · rw [integral_P]; fin_cases j <;> simp [L, half, Fin.sum_univ_three] <;> norm_num
  · rw [integral_P]; fin_cases j <;> simp [e, half, Fin.sum_univ_three] <;> norm_num
  · have hw : ∀ j, (0 : ℝ) < (![1, 100] : Fin 2 → ℝ) j := by intro j; fin_cases j <;> simp
    have hf := fun y : Fin 2 → ℝ => fitted_two (i := 0) (k := 1) (by decide) (by decide) hw zero_le_one y
    have h1 : 2 * ∫ x, (∑ j, (![1 / 3, 2 / 3] : Fin 2 → ℝ) j * (L j x + e j x) - L 0 x) ^ 2 ∂P ≤ 1 := by
      rw [integral_P]; simp [L, e, half, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num
    rw [max_eq_left h1, integral_P]
    simp only [hf]
    simp [L, e, half, Fin.sum_univ_three]
    norm_num [max_def]

end Credibility.FittedBest.HeavyTails
