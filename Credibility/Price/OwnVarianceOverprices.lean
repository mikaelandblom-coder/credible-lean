import Credibility.Price.OwnVarianceSign
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
/-!
# Right skew is not enough: fits with own noise variances that over-price (counterexamples)

* `RightSkewed.overprices`: three claim sizes, skewness of a year's noise above 79, `τ²` known: the rates are more than 8 % too high on average. The sign in Finding 35 (c)
  is that of the third moment to first order only; what decides is `NoisyRunsHigh`, about the quiet records.
* `UnevenYears.exists_quiet_runs_high`: Poisson counts, yearly volumes 5 and 1: a quiet record can be the expensive one, so the condition
  fails without equal yearly volumes. This is about one weight `1/(a + s)`, not a whole fit; that fits then over-price is only computed (S243).
-/

open scoped NNReal
open Finset MeasureTheory ProbabilityTheory

namespace Credibility.WeightSign

namespace RightSkewed

/-- A year's claims before the level is added: 0, 1 or 100. -/
def size : Fin 3 → ℚ := ![0, 1, 100]
/-- Their probabilities: 20 %, 79.99 %, 0.01 %. -/
def prob : Fin 3 → ℚ := ![1 / 5, 7999 / 10000, 1 / 10000]
/-- The mean of `size`. -/
def mean : ℚ := ∑ i, prob i * size i
/-- The level: 0 or 1/5, each with probability 1/2, so its variance is `τ² = 1/100`. -/
def lev : Fin 2 → ℚ := ![0, 1 / 5]

/-- A cohort in two years: level and the two years' outcomes. -/
abbrev Rec := Fin 2 × Fin 3 × Fin 3
def recProb (r : Rec) : ℚ := 1 / 2 * (prob r.2.1 * prob r.2.2)
/-- The observed mean. -/
def obs (r : Rec) : ℚ := lev r.1 + (size r.2.1 + size r.2.2) / 2
/-- The cohort's own unbiased noise variance estimate. -/
def own (r : Rec) : ℚ := (size r.2.1 - size r.2.2) ^ 2 / 2
/-- The average rate of a two-cohort portfolio: two years each of volume 1, `τ²` known, own noise variances (`a = 2τ²`). -/
def avgRate (r r' : Rec) : ℚ :=
  (rate (fun i => cred (1 / 50) (![own r, own r'] i)) ![obs r, obs r'] 0
    + rate (fun i => cred (1 / 50) (![own r, own r'] i)) ![obs r, obs r'] 1) / 2

/-- **Right-skewed claims for which the fit over-prices.** The noise has third central moment more than 79 times its
standard deviation cubed, `τ²` is known and right, the expected claims are `mean + 1/10`, and the fit with own noise variances
charges more than 8 % above them on average. Quiet records are the expensive ones here: most years cost 1, a quiet pair of years is
nearly always `(1, 1)`. -/
theorem overprices : (∑ r, recProb r = 1) ∧ (∑ r, recProb r * obs r = mean + 1 / 10)
    ∧ (∑ i, prob i * (size i - mean) ^ 3) ^ 2 > 79 ^ 2 * (∑ i, prob i * (size i - mean) ^ 2) ^ 3
    ∧ 108 / 100 * (mean + 1 / 10) < ∑ r, ∑ r', recProb r * recProb r' * avgRate r r' := by
  decide +kernel

end RightSkewed

namespace UnevenYears

/-- Claims of the two years, volumes 5 and 1. -/
def total (p : ℕ × ℕ) : ℝ := p.1 + p.2
/-- The spread of the two years' claim frequencies; every noise estimate for two years is a multiple. -/
noncomputable def gap (p : ℕ × ℕ) : ℝ := ((p.1 : ℝ) / 5 - p.2) ^ 2

/-- **Plain Poisson counts, uneven yearly volumes: the sign can turn.** Volumes 5 and 1, `4` and `0.8` expected claims (the same
frequency), independent. For some `a > 0` the weight `1/(a + gap)` goes with a *high* total:
`E[(N - 4.8)/(a + gap)] > 0`. The two years agree exactly at `(0, 0)` and `(5, 1)`, and `(5, 1)`, above the mean, is the likelier.
So equal yearly volumes cannot be dropped from `FreqSev.noisyRunsHigh`. -/
theorem exists_quiet_runs_high : ∃ a : ℝ, 0 < a ∧
    0 < ∫ p, (total p - 24 / 5) * (1 / (a + gap p)) ∂(poissonMeasure 4).prod (poissonMeasure (4 / 5)) := by
  set P := (poissonMeasure 4).prod (poissonMeasure (4 / 5)) with hP
  refine ⟨1 / 25000, by norm_num, ?_⟩
  set δ : ℝ := 25 with hδ
  have hg0 : ∀ p, 0 ≤ gap p := fun p => sq_nonneg _
  -- a lower bound that sees only two outcomes
  let h : ℕ × ℕ → ℝ := fun p => Set.indicator {((0 : ℕ), (0 : ℕ))} (fun _ => -(24 / 5) * 25000) p
    + Set.indicator {((5 : ℕ), (1 : ℕ))} (fun _ => (6 / 5) * 25000) p + -(24 / 5) * δ
  have hle : ∀ p, h p ≤ (total p - 24 / 5) * (1 / (1 / 25000 + gap p)) := fun p => by
    obtain ⟨x, y⟩ := p
    have hpos : 0 < 1 / 25000 + gap (x, y) := by have := hg0 (x, y); positivity
    simp only [h, Set.indicator_apply, Set.mem_singleton_iff, Prod.mk.injEq]
    by_cases h1 : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h1
      norm_num [total, gap, δ]
    by_cases h2 : x = 5 ∧ y = 1
    · obtain ⟨rfl, rfl⟩ := h2
      norm_num [total, gap, δ]
    simp only [h1, h2, ite_false, add_zero, zero_add]
    rcases le_or_gt (24 / 5 : ℝ) (total (x, y)) with h3 | h3
    · have : 0 ≤ (total (x, y) - 24 / 5) * (1 / (1 / 25000 + gap (x, y))) :=
        mul_nonneg (by linarith) (one_div_pos.2 hpos).le
      norm_num [δ] at this ⊢; linarith
    · have hN : x + y ≤ 4 := by
        have : ((x + y : ℕ) : ℝ) < 5 := by push_cast; simp only [total] at h3; linarith
        have : x + y < 5 := by exact_mod_cast this
        omega
      have hne : (x : ℤ) - 5 * y ≠ 0 := by omega
      have hsq : (1 : ℝ) ≤ ((x : ℝ) - 5 * y) ^ 2 := by
        have : (1 : ℤ) ≤ ((x : ℤ) - 5 * y) ^ 2 := by have := pow_pos (abs_pos.2 hne) 2; rw [sq_abs] at this; omega
        exact_mod_cast this
      have hgap : 1 / 25 ≤ gap (x, y) := by simp only [gap]; nlinarith
      have h4 : 1 / (1 / 25000 + gap (x, y)) ≤ 25 := by rw [div_le_iff₀ hpos]; linarith
      have h5 : 0 < 1 / (1 / 25000 + gap (x, y)) := one_div_pos.2 hpos
      have h6 : 0 ≤ total (x, y) := by unfold total; positivity
      simp only [δ]; nlinarith
  have hi1 : ∀ r : ℝ≥0, Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := fun r => by
    rw [integrable_poissonMeasure_iff, ← summable_nat_add_iff 1]
    refine ((hasSum_one_poissonMeasure r).summable.mul_left (r : ℝ)).congr fun n => ?_
    rw [Real.norm_of_nonneg (by positivity), Nat.factorial_succ]
    push_cast; field_simp; ring
  have hit : Integrable (fun p => total p - 24 / 5) P :=
    (((hi1 4).comp_fst _).add ((hi1 (4 / 5)).comp_snd _)).sub (integrable_const _)
  have hif : Integrable (fun p => (total p - 24 / 5) * (1 / (1 / 25000 + gap p))) P := by
    refine hit.mul_bdd (c := 25000) (Measurable.of_discrete).aestronglyMeasurable (.of_forall fun p => ?_)
    have := hg0 p
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hia : ∀ (q : ℕ × ℕ) (c : ℝ), Integrable (Set.indicator {q} fun _ => c) P := fun q c =>
    (integrable_const c).indicator (.of_discrete)
  have hih : Integrable h P := ((hia _ _).add (hia _ _)).add (integrable_const _)
  refine lt_of_lt_of_le ?_ (integral_mono hih hif hle)
  have hsing : ∀ x y : ℕ, P.real {(x, y)} = (poissonMeasure 4).real {x} * (poissonMeasure (4 / 5)).real {y} := fun x y => by
    rw [hP, ← Set.singleton_prod_singleton, measureReal_prod_prod]
  have he : (1 : ℝ) / 210 < Real.exp (-4) * Real.exp (-(4 / 5)) := by
    rw [← Real.exp_add, show (-4 : ℝ) + -(4 / 5) = -(24 / 5) by norm_num, Real.exp_neg, one_div]
    refine inv_strictAnti₀ (Real.exp_pos _) ?_
    have h1 : Real.exp (24 / 5) = Real.exp 1 ^ 5 * Real.exp (-(1 / 5)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_three
    have h3 : Real.exp (-(1 / 5)) ≤ 5 / 6 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 / 5 : ℝ); norm_num at this ⊢; linarith
    have h4 : Real.exp 1 ^ 5 < 3 ^ 5 := by gcongr
    rw [h1]
    have := Real.exp_pos (-(1 / 5 : ℝ))
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hval : ∫ p, h p ∂P = -(24 / 5) * 25000 * (Real.exp (-4) * Real.exp (-(4 / 5)))
      + 6 / 5 * 25000 * (Real.exp (-4) * Real.exp (-(4 / 5)) * (4 ^ 5 / 120 * (4 / 5))) - 120 := by
    have h12 : Integrable (fun p => Set.indicator {((0 : ℕ), (0 : ℕ))} (fun _ => (-(24 / 5) * 25000 : ℝ)) p
        + Set.indicator {((5 : ℕ), (1 : ℕ))} (fun _ => (6 / 5 * 25000 : ℝ)) p) P := (hia _ _).add (hia _ _)
    simp only [h]
    rw [integral_add h12 (integrable_const _), integral_add (hia _ _) (hia _ _),
      integral_indicator_const _ (.of_discrete), integral_indicator_const _ (.of_discrete), hsing, hsing]
    simp only [poissonMeasure_real_singleton, integral_const, probReal_univ, smul_eq_mul, δ]
    norm_num [Nat.factorial]
    ring
  rw [hval]
  nlinarith

end UnevenYears

end Credibility.WeightSign
