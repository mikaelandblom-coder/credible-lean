import Credibility.Price.NoiseShrink
import Credibility.Selection.PortfolioRegret
/-!
# When shrinking the noise variances pays, pool and weight from the same data (Finding 163) [E]

Finding 155 (c) has the border for a pool and a weight given as numbers. Own variance estimates `sⱼ`, true variances `vⱼ`, second moments only:

* `shrink_pool_lt_iff_data`: the pool `p̂ = Σₖ aₖsₖ` fitted from the same estimates, a weight `ω < 1` given: shrinking pays in the squared error of
  the variances iff `(1 − ω)·E Σqⱼ(sⱼ − p̂)² < 2·E Σqⱼ(1 − aⱼ)κⱼ/(1 + κⱼ)·sⱼ²`. Both sides are means of numbers the data show if `κⱼ` is known (`2/(T − 1)` for normal data).
* `integral_fitted_variances_le`: the weight fitted too (`(1 − N̂/S)⁺`), `κ` known. On average the fitted weight
  is worse than *no* shrinking, *full* pooling and every weight between by at most a stated amount (Finding 162 applied to the variances).
* `shrink_sign_changes`: **no border can look at the noise variances alone.** One law of the variance estimates, one rule, and the price
  of the rates: shrinking pays for small level variances `τ²`, costs for middle ones and pays again for large ones.

For normal noise an unbiased estimate of the rates' error, the whole fit included, is in `ErrorEstimateNormal`.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.NoiseMisstated

variable {J : Type*} [Fintype J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The border with a pool from the same data.** `sⱼ` unbiased, uncorrelated between cohorts, `Var sⱼ = κⱼvⱼ²`. -/
theorem shrink_pool_lt_iff_data [DecidableEq J] {s : J → Ω → ℝ} (hs : ∀ j, MemLp (s j) 2 P) (q v a κ : J → ℝ)
    (hκ : ∀ j, 0 ≤ κ j) (hu : ∀ j, P[s j] = v j)
    (hV : ∀ i j, P[fun x => (s i x - v i) * (s j x - v j)] = if i = j then κ j * v j ^ 2 else 0) {ω : ℝ} (hω : ω < 1) :
    ∑ j, q j * P[fun x => (ω * s j x + (1 - ω) * ∑ k, a k * s k x - v j) ^ 2] < ∑ j, q j * P[fun x => (s j x - v j) ^ 2]
      ↔ (1 - ω) * ∑ j, q j * P[fun x => (s j x - ∑ k, a k * s k x) ^ 2]
        < 2 * ∑ j, q j * (1 - a j) * (κ j / (1 + κ j)) * P[fun x => s j x ^ 2] := by
  have hc : ∀ j, MemLp (fun x => s j x - v j) 2 P := fun j => (hs j).sub (memLp_const _)
  have hp : MemLp (fun x => ∑ k, a k * s k x) 2 P := memLp_finsetSum _ fun k _ => (hs k).const_mul _
  have hd : ∀ j, MemLp (fun x => s j x - ∑ k, a k * s k x) 2 P := fun j => (hs j).sub hp
  have c0 : ∀ j, ∫ x, (s j x - v j) ∂P = 0 := fun j => by
    rw [integral_sub ((hs j).integrable one_le_two) (integrable_const _), hu]; simp
  -- `E(sⱼ − p̂)(sⱼ − vⱼ) = (1 − aⱼ)κⱼvⱼ²`
  have cross : ∀ j, ∫ x, (s j x - ∑ k, a k * s k x) * (s j x - v j) ∂P = (1 - a j) * (κ j * v j ^ 2) := fun j => by
    have e : ∀ x, (s j x - ∑ k, a k * s k x) * (s j x - v j) = ((s j x - v j) * (s j x - v j)
        - ∑ k, a k * ((s k x - v k) * (s j x - v j))) + (v j - ∑ k, a k * v k) * (s j x - v j) := fun x => by
      have : ∑ k, a k * ((s k x - v k) * (s j x - v j)) = (∑ k, a k * s k x - ∑ k, a k * v k) * (s j x - v j) := by
        rw [← sum_sub_distrib, sum_mul]; exact sum_congr rfl fun k _ => by ring
      rw [this]; ring
    have i1 : ∀ k, Integrable (fun x => a k * ((s k x - v k) * (s j x - v j))) P := fun k =>
      ((hc k).integrable_mul (hc j)).const_mul _
    have i0 : Integrable (fun x => (s j x - v j) * (s j x - v j)) P := (hc j).integrable_mul (hc j)
    simp only [e]
    rw [integral_add (by exact i0.sub (integrable_finsetSum _ fun k _ => i1 k)) (((hc j).integrable one_le_two).const_mul _),
      integral_sub i0 (integrable_finsetSum _ fun k _ => i1 k), integral_finsetSum _ fun k _ => i1 k, integral_const_mul, c0, hV]
    simp only [integral_const_mul, hV]
    simp; ring
  have sq : ∀ j, ∫ x, s j x ^ 2 ∂P = (1 + κ j) * v j ^ 2 := fun j => by
    have e : ∀ x, s j x ^ 2 = (s j x - v j) * (s j x - v j) + 2 * v j * (s j x - v j) + v j ^ 2 := fun x => by ring
    have i0 : Integrable (fun x => (s j x - v j) * (s j x - v j)) P := (hc j).integrable_mul (hc j)
    have i1 := ((hc j).integrable one_le_two).const_mul (2 * v j)
    simp only [e]
    rw [integral_add (by exact i0.add i1) (integrable_const _), integral_add i0 i1, hV, integral_const_mul, c0]
    simp; ring
  have main : ∀ j, ∫ x, (ω * s j x + (1 - ω) * ∑ k, a k * s k x - v j) ^ 2 ∂P = ∫ x, (s j x - v j) ^ 2 ∂P
      + (1 - ω) * ((1 - ω) * ∫ x, (s j x - ∑ k, a k * s k x) ^ 2 ∂P - 2 * ((1 - a j) * (κ j * v j ^ 2))) := fun j => by
    have e : ∀ x, (ω * s j x + (1 - ω) * ∑ k, a k * s k x - v j) ^ 2 = ((s j x - v j) ^ 2
        + (1 - ω) ^ 2 * (s j x - ∑ k, a k * s k x) ^ 2) - 2 * (1 - ω) * ((s j x - ∑ k, a k * s k x) * (s j x - v j)) :=
      fun x => by ring
    have i1 := (hd j).integrable_sq.const_mul ((1 - ω) ^ 2)
    have i2 := ((hd j).integrable_mul (hc j)).const_mul (2 * (1 - ω))
    simp only [e]
    rw [integral_sub (by exact (hc j).integrable_sq.add i1) (by exact i2), integral_add (hc j).integrable_sq i1,
      integral_const_mul, integral_const_mul, cross]
    ring
  simp only [main, sq]
  have e1 : ∀ D : J → ℝ, ∑ j, q j * (∫ x, (s j x - v j) ^ 2 ∂P + (1 - ω) * ((1 - ω) * D j - 2 * ((1 - a j) * (κ j * v j ^ 2))))
      = ∑ j, q j * ∫ x, (s j x - v j) ^ 2 ∂P
        + (1 - ω) * ((1 - ω) * ∑ j, q j * D j - 2 * ∑ j, q j * (1 - a j) * (κ j * v j ^ 2)) := fun D => by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, q j * (1 - a j) * (κ j / (1 + κ j)) * ((1 + κ j) * v j ^ 2) = ∑ j, q j * (1 - a j) * (κ j * v j ^ 2) :=
    sum_congr rfl fun j _ => by have : 1 + κ j ≠ 0 := by linarith [hκ j]
                                field_simp
  rw [e1, e2]
  have h1 : 0 < 1 - ω := by linarith
  constructor
  · intro h
    have : (1 - ω) * ((1 - ω) * ∑ j, q j * ∫ x, (s j x - ∑ k, a k * s k x) ^ 2 ∂P - 2 * ∑ j, q j * (1 - a j) * (κ j * v j ^ 2)) < 0 := by
      linarith
    by_contra hh
    exact absurd this (not_lt.2 (mul_nonneg h1.le (sub_nonneg.2 (not_lt.1 hh))))
  · intro h
    have := mul_neg_of_pos_of_neg h1 (sub_neg.2 h)
    linarith

open SafetyMultiplier in
/-- **Pool and weight fitted from the same data: what the fitted weight can lose to no shrinking or full pooling.** Independent unbiased estimates `sⱼ` with
`Var sⱼ = κvⱼ²`, fourth moments; the pool their mean in the weights `q` (or a fitted table of variances), the weight `(1 − N̂/S)⁺` with
`N̂ = κ/(1 + κ)·Σqⱼ(1 − hⱼ)sⱼ²`. Its squared error exceeds that of every weight `ω ∈ [0, 1]` by at most `(6 + 4K + 4K')·maxⱼ qⱼκvⱼ²`. -/
theorem integral_fitted_variances_le [DecidableEq J] {q v : J → ℝ} {R : Matrix J J ℝ} (hq : ∀ j, 0 < q j) (hR : IsResidual q R)
    {s : J → Ω → ℝ} (hind : iIndepFun s P) (hm : ∀ j, Measurable (s j)) (h4 : ∀ j, MemLp (s j) 4 P) (hu : ∀ j, P[s j] = v j)
    {κ K K' c : ℝ} (hκ : 0 ≤ κ) (hV : ∀ j, ∫ x, (s j x - v j) * (s j x - v j) ∂P = κ * v j ^ 2) (hK : 2 ≤ K) (hK' : 0 ≤ K')
    (hk4 : ∀ j, ∫ x, (s j x - v j) * (s j x - v j) * (s j x - v j) * (s j x - v j) ∂P ≤ (K + 1) * (κ * v j ^ 2) ^ 2)
    (hs2 : ∀ j, variance (fun x => s j x ^ 2) P ≤ K' * ((1 + κ) * v j ^ 2) ^ 2) (hc : ∀ j, q j * (κ * v j ^ 2) ≤ c)
    (hN : 0 < ∑ j, q j * R j j * (κ * v j ^ 2)) {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) :
    ∫ x, ∑ j, q j * ((s j x - R.mulVec (fun i => s i x) j)
        + factor q (R.mulVec fun i => s i x) (∑ j, q j * R j j * (κ / (1 + κ) * s j x ^ 2)) * R.mulVec (fun i => s i x) j - v j) ^ 2 ∂P
      ≤ ∫ x, ∑ j, q j * ((s j x - R.mulVec (fun i => s i x) j) + ω * R.mulVec (fun i => s i x) j - v j) ^ 2 ∂P
        + (6 + 4 * K + 4 * K') * c := by
  have hκ1 : (0 : ℝ) < 1 + κ := by linarith
  have h42 : ∀ j, MemLp (fun x => s j x ^ 2) 2 P := fun j => by
    have := ENNReal.holderTriple_four_four_two
    have := (h4 j).mul (h4 j) (p := 4) (q := 4) (r := 2)
    refine (memLp_congr_ae (.of_forall fun x => ?_)).1 this
    simp [pow_two]
  have h2 : ∀ j, MemLp (s j) 2 P := fun j => (h4 j).mono_exponent (by norm_num)
  have c0 : ∀ j, ∫ x, (s j x - v j) ∂P = 0 := fun j => by
    rw [integral_sub ((h2 j).integrable one_le_two) (integrable_const _), hu]; simp
  have msq : ∀ j, ∫ x, s j x ^ 2 ∂P = (1 + κ) * v j ^ 2 := fun j => by
    have hc' : MemLp (fun x => s j x - v j) 2 P := (h2 j).sub (memLp_const _)
    have e : ∀ x, s j x ^ 2 = (s j x - v j) * (s j x - v j) + 2 * v j * (s j x - v j) + v j ^ 2 := fun x => by ring
    have i0 : Integrable (fun x => (s j x - v j) * (s j x - v j)) P := hc'.integrable_mul hc'
    have i1 := (hc'.integrable one_le_two).const_mul (2 * v j)
    simp only [e]
    rw [integral_add (by exact i0.add i1) (integrable_const _), integral_add i0 i1, hV, integral_const_mul, c0]
    simp; ring
  have key := integral_loss_factor_le_of_indep (P := P) (μ := v) (ε := fun j x => s j x - v j) (v := fun j => κ * v j ^ 2)
    (s := fun j x => κ / (1 + κ) * s j x ^ 2) hq hR
    (hind.comp (fun j y => y - v j) fun j => by fun_prop) (fun j => (hm j).sub_const _) (fun j => (h4 j).sub (memLp_const _)) c0 hV hK hk4 hc
    (fun j x => by positivity) (fun j => (h42 j).const_mul _)
    (fun j => by rw [integral_const_mul, msq]; field_simp) hK'
    (fun i j hij => by
      have : IndepFun (fun x => κ / (1 + κ) * s i x ^ 2) (fun x => κ / (1 + κ) * s j x ^ 2) P :=
        (hind.indepFun hij).comp (φ := fun y => κ / (1 + κ) * y ^ 2) (ψ := fun y => κ / (1 + κ) * y ^ 2) (by fun_prop) (by fun_prop)
      exact this.covariance_eq_zero ((h42 i).const_mul _) ((h42 j).const_mul _))
    (fun j => by
      rw [variance_const_mul]
      calc (κ / (1 + κ)) ^ 2 * variance (fun x => s j x ^ 2) P ≤ (κ / (1 + κ)) ^ 2 * (K' * ((1 + κ) * v j ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left (hs2 j) (sq_nonneg _)
        _ = _ := by field_simp) hN h0 h1
  have e : ∀ x, (v + fun i => s i x - v i) = fun i => s i x := fun x => by funext i; simp
  simpa only [e, add_sub_cancel] using key

/-- **No border can look at the noise variances alone.** Two cohorts with noise variances 1 and 4, own estimates half too high or half too low, independently
and equally often; the rule moves each half way to their mean. The total price of the rates (`price`: known mean and `τ²`) falls for `τ² = 1/10`,
rises for `τ² = 1` and falls for `τ² = 100`, with the same law of the estimates. -/
theorem shrink_sign_changes :
    let s : Bool × Bool → ℝ × ℝ := fun e => (if e.1 then 3 / 2 else 1 / 2, if e.2 then 6 else 2)
    let own : ℝ → ℝ := fun τ2 => ∑ e, (price τ2 1 (s e).1 + price τ2 4 (s e).2)
    let shrunk : ℝ → ℝ := fun τ2 => ∑ e, (price τ2 1 (1 / 2 * (s e).1 + (1 - 1 / 2) * (((s e).1 + (s e).2) / 2))
      + price τ2 4 (1 / 2 * (s e).2 + (1 - 1 / 2) * (((s e).1 + (s e).2) / 2)))
    shrunk (1 / 10) < own (1 / 10) ∧ own 1 < shrunk 1 ∧ shrunk 100 < own 100 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, price, zOf]
  norm_num

end Credibility.NoiseMisstated
