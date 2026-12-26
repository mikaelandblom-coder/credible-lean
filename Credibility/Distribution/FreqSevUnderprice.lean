import Credibility.Distribution.FreqSevCohort
import Credibility.Price.OwnVarianceSign
/-!
# Frequency–severity claims: a fit with own noise variances never over-prices (Finding 35's sign)

**Distribution layer:** compound Poisson claims; nothing in the core depends on this file.

* `noisyRunsHigh`: a cohort with equal yearly volumes meets `WeightSign.NoisyRunsHigh`.
* `integral_rate_own_le`: own noise variances, `τ²` known: every cohort's rate at or below the mean on average.
* `integral_avg_rate_shrunk_le`: variances pulled towards their average, cohorts of equal volume: the average rate at or below it.

`μ` is the mean over the levels, common to all cohorts; nothing is said about a cohort given its level. With uneven yearly volumes the condition can
fail (`Price/OwnVarianceOverprices`), and if claim sizes move with the level the rates can be too high (S244, computed).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace Credibility.FreqSev

open WeightSign

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Frequency–severity claims meet the condition**: `c·x̄` (claims per unit of volume) and `k·Σₜ(xₜ - x̄)²` (the noise estimate). -/
theorem noisyRunsHigh {ι : Type*} [Fintype ι] [Nonempty ι] {F Q : Measure ℝ≥0} [IsProbabilityMeasure F]
    [IsProbabilityMeasure Q] {X : Ω → ι → ℝ≥0} (hX : Measurable X) (hlaw : P.map X = cohortLaw F Q ι) {c k : ℝ}
    (hc : 0 ≤ c) (hk : 0 ≤ k) (hi : Integrable (fun ω => c * avg (X ω)) P) :
    NoisyRunsHigh (fun ω => c * avg (X ω)) (fun ω => k * spread (X ω)) (∫ ω, c * avg (X ω) ∂P) P := fun u => by
  have ha : ∀ x : ι → ℝ≥0, 0 ≤ avg x := fun x => by unfold avg; positivity
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => mul_nonneg hc (ha _))]
  have hm : Measurable fun x : ι → ℝ≥0 => ENNReal.ofReal (c * avg x) := by unfold avg; fun_prop
  have he : Measurable fun x : ι → ℝ≥0 => ENNReal.ofReal (Real.exp (-(u * (k * spread x)))) := by fun_prop
  have e : ∀ x : ι → ℝ≥0, ENNReal.ofReal (c * avg x) = ENNReal.ofReal (c / Fintype.card ι) * ∑ t, (x t : ℝ≥0∞) := fun x => by
    rw [avg, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; ring
  rw [← lintegral_map (f := fun x => ENNReal.ofReal (c * avg x) * ENNReal.ofReal (Real.exp (-(u * (k * spread x)))))
      (hm.mul he) hX, ← lintegral_map (f := fun x => ENNReal.ofReal (c * avg x)) hm hX,
    ← lintegral_map (f := fun x => ENNReal.ofReal (Real.exp (-(u * (k * spread x))))) he hX, hlaw]
  simp_rw [e, mul_assoc]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), mul_assoc]
  gcongr
  simp_rw [sum_mul]
  rw [lintegral_finsetSum _ fun t _ => by fun_prop, lintegral_finsetSum _ fun t _ => by fun_prop, sum_mul]
  refine sum_le_sum fun t _ => ?_
  have := lintegral_cohortLaw_mul_le F Q (ι := ι) (u := u * k) (by positivity) t
  simpa only [mul_assoc] using this

variable [IsProbabilityMeasure P] {J : Type*} [Fintype J] [DecidableEq J] {ι : J → Type*} [∀ i, Fintype (ι i)]
  [∀ i, Nonempty (ι i)] {F Q : J → Measure ℝ≥0} [∀ i, IsProbabilityMeasure (F i)] [∀ i, IsProbabilityMeasure (Q i)]
  {X : (i : J) → Ω → ι i → ℝ≥0}

/-- **Frequency–severity claims, equal yearly volumes: a fit with own noise variances never over-prices.** Independent
cohorts; cohort `i` has yearly volume `vᵢ` (the same every year; cohorts may differ), any number of years, any claim-size law
`Fᵢ`, any law `Qᵢ` of its expected number of claims (the sizes do not depend on that number), and the same expected claims `μ` per unit of volume. Its noise estimate is
any multiple `kᵢ ≥ 0` of `Σₜ(xₜ - x̄)²`; `aᵢ > 0` (level variance times volume) is known. Then every cohort's rate is at or below
`μ` on average. No condition on skewness, tails or variances. -/
theorem integral_rate_own_le (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, P.map (X i) = cohortLaw (F i) (Q i) (ι i))
    (hind : iIndepFun X P) (v k a : J → ℝ) (hv : ∀ i, 0 < v i) (hk : ∀ i, 0 ≤ k i) (ha : ∀ i, 0 < a i) {μ : ℝ}
    (hi : ∀ i, Integrable (fun ω => (v i)⁻¹ * avg (X i ω)) P) (hμ : ∀ i, ∫ ω, (v i)⁻¹ * avg (X i ω) ∂P = μ) (j : J) :
    ∫ ω, rate (fun i => cred (a i) (k i * spread (X i ω))) (fun i => (v i)⁻¹ * avg (X i ω)) j ∂P ≤ μ := by
  have havg : ∀ i ω, 0 ≤ avg (X i ω) := fun i ω => by unfold avg; positivity
  have hsp : ∀ i ω, 0 ≤ spread (X i ω) := fun i ω => sum_nonneg fun _ _ => sq_nonneg _
  have hm : ∀ i, Measurable fun x : ι i → ℝ≥0 => (v i)⁻¹ * avg x := fun i => by unfold avg; fun_prop
  have hm0 : ∀ i ω, 0 ≤ (v i)⁻¹ * avg (X i ω) := fun i ω => mul_nonneg (inv_nonneg.2 (hv i).le) (havg i ω)
  refine WeightSign.integral_rate_own_le (m := fun i ω => (v i)⁻¹ * avg (X i ω)) (s := fun i ω => k i * spread (X i ω))
    ((integral_nonneg (hm0 j)).trans_eq (hμ j)) (fun i => (hm i).comp (hX i))
    (fun i => (measurable_spread.comp (hX i)).const_mul _) hm0 (fun i ω => mul_nonneg (hk i) (hsp i ω))
    (hind.comp (fun i x => ((v i)⁻¹ * avg x, k i * spread x)) fun i => (hm i).prodMk (by fun_prop))
    (fun i => ?_) a ha j
  have := noisyRunsHigh (hX i) (hlaw i) (inv_nonneg.2 (hv i).le) (hk i) (hi i)
  rwa [hμ i] at this

/-- **The same with noise variances pulled towards their average** by one factor `1 - ζ`, all cohorts of equal volume `v`: the
average rate is at or below `μ` on average. -/
theorem integral_avg_rate_shrunk_le [Nonempty J] (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, P.map (X i) = cohortLaw (F i) (Q i) (ι i)) (hind : iIndepFun X P) {v a ζ : ℝ} (k : J → ℝ) (hv : 0 < v)
    (hk : ∀ i, 0 ≤ k i) (ha : 0 < a) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) {μ : ℝ}
    (hi : ∀ i, Integrable (fun ω => v⁻¹ * avg (X i ω)) P) (hμ : ∀ i, ∫ ω, v⁻¹ * avg (X i ω) ∂P = μ) :
    ∫ ω, (∑ j, rate (fun i => cred a (ζ * (k i * spread (X i ω))
        + (1 - ζ) * ((∑ l, k l * spread (X l ω)) / Fintype.card J))) (fun i => v⁻¹ * avg (X i ω)) j) / Fintype.card J ∂P
      ≤ μ := by
  have havg : ∀ i ω, 0 ≤ avg (X i ω) := fun i ω => by unfold avg; positivity
  have hsp : ∀ i ω, 0 ≤ spread (X i ω) := fun i ω => sum_nonneg fun _ _ => sq_nonneg _
  have hm : ∀ i, Measurable fun x : ι i → ℝ≥0 => v⁻¹ * avg x := fun i => by unfold avg; fun_prop
  have hm0 : ∀ i ω, 0 ≤ v⁻¹ * avg (X i ω) := fun i ω => mul_nonneg (inv_nonneg.2 hv.le) (havg i ω)
  obtain ⟨j⟩ := ‹Nonempty J›
  have : Nonempty J := ⟨j⟩
  refine WeightSign.integral_avg_rate_shrunk_le (m := fun i ω => v⁻¹ * avg (X i ω)) (s := fun i ω => k i * spread (X i ω))
    ((integral_nonneg (hm0 j)).trans_eq (hμ j)) (fun i => (hm i).comp (hX i))
    (fun i => (measurable_spread.comp (hX i)).const_mul _) hm0 (fun i ω => mul_nonneg (hk i) (hsp i ω))
    (hind.comp (fun i x => (v⁻¹ * avg x, k i * spread x)) fun i => (hm i).prodMk (by fun_prop))
    (fun i => ?_) ha hζ hζ1
  have := noisyRunsHigh (hX i) (hlaw i) (inv_nonneg.2 hv.le) (hk i) (hi i)
  rwa [hμ i] at this

end Credibility.FreqSev
