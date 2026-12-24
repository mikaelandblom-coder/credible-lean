import Credibility.Price.NoiseMisstated
/-!
# Shrinking a cohort's noise variance towards the pool: no fixed strength is safe (Finding 150) [E]

A cohort's own noise variance `v̂` rests on few years, so fits shrink it: `Wv̂ + (1 − W)v̄`, `v̄` the pooled
variance. What the wrong variance `s` costs the rate is `price τ² v s = (τ² + v)(z(s) − z(v))²`,
`z(s) = τ²/(τ² + s)` (one cohort, known collective mean: the excess over the best rule).

* `price_mul`: with `s = r·v` the price is `(τ² + v)z²(1 − z)²(r − 1)²/(z + (1 − z)r)²`: only the relative
  error `r` and the cohort's `z` matter.
* `price_mul_lt_price_mul_iff` : overstated against understated: `s = av` costs less than `s = bv` for
  `b ≤ 1 ≤ a` iff `(a − 1)(z + (1 − z)b) < (1 − b)(z + (1 − z)a)`.
* `price_shrink_le_of_equal`: if the pooled variance is exactly the cohort's own (`v̄ = v`), shrinking
  never hurts, in no data set, at any strength; an *estimated* pool can hurt even then.
* `exists_integral_price_lt_shrink`: but for **every weight `W < 1` on the own estimate and every factor
  `C`** there is a quiet cohort in a noisy portfolio for which shrinking costs on average more than `C`
  times what its own variance costs, whatever the law of that own estimate (with relative mean squared
  error at most `κ`). `price` averaged over `v̂` is the excess error of the rate when `v̂` is independent
  of the cohort's own mean (normal data, or other years); with skewed claims it is not.

So neither "shrink" nor "do not shrink" is right for every world, and a fixed weight below one, set by
the number of years alone (compare Finding 51: the volume-based weight is at most `(T − 1)/(T + 1)`), has unbounded
relative regret. This is an existence result: the portfolio is extreme (the pool much noisier than the
cohort, whose `z` is near one). It says that a safe weight must depend on the spread of the variances, not
how much spread is needed. The absolute loss stays bounded: `price_le`. `price_mul` and the comparison
after it are the forms with the relative error of Finding 95's (`NoiseMisstated.sq_zOf_div_lt_iff`).
-/

namespace Credibility.NoiseMisstated

/-- What the plugged-in noise variance `s` costs a cohort with true noise variance `v`. -/
noncomputable def price (τ2 v s : ℝ) : ℝ := (τ2 + v) * (zOf τ2 s - zOf τ2 v) ^ 2

/-- **Only the relative error counts.** -/
theorem price_mul {τ2 v r : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hr : 0 < r) :
    price τ2 v (r * v) = (τ2 + v) * zOf τ2 v ^ 2 * (1 - zOf τ2 v) ^ 2
      * ((r - 1) / (zOf τ2 v + (1 - zOf τ2 v) * r)) ^ 2 := by
  have h1 : τ2 + r * v ≠ 0 := by positivity
  have h2 : τ2 + v ≠ 0 := by positivity
  have h3 : τ2 / (τ2 + v) + (1 - τ2 / (τ2 + v)) * r = (τ2 + r * v) / (τ2 + v) := by
    field_simp; ring
  unfold price zOf
  rw [h3]
  field_simp
  ring

/-- No plugged-in variance costs more than `τ² + v`. -/
theorem price_le {τ2 v s : ℝ} (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 ≤ s) : price τ2 v s ≤ τ2 + v := by
  have a0 : 0 < τ2 + v := by positivity
  have b0 : 0 < τ2 + s := by positivity
  have a1 : 0 ≤ zOf τ2 v := div_nonneg hτ.le a0.le
  have a2 : zOf τ2 v ≤ 1 := div_le_one_of_le₀ (by linarith) a0.le
  have b1 : 0 ≤ zOf τ2 s := div_nonneg hτ.le b0.le
  have b2 : zOf τ2 s ≤ 1 := div_le_one_of_le₀ (by linarith) b0.le
  have : (zOf τ2 s - zOf τ2 v) ^ 2 ≤ 1 := by nlinarith
  unfold price
  nlinarith

/-- **Overstating by the factor `a` against understating by `b`** (`b ≤ 1 ≤ a`). -/
theorem price_mul_lt_price_mul_iff {τ2 v a b : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hb : 0 < b)
    (hb1 : b ≤ 1) (ha1 : 1 ≤ a) :
    price τ2 v (a * v) < price τ2 v (b * v)
      ↔ (a - 1) * (zOf τ2 v + (1 - zOf τ2 v) * b) < (1 - b) * (zOf τ2 v + (1 - zOf τ2 v) * a) := by
  have ha : 0 < a := by linarith
  have h2 : 0 < τ2 + v := by positivity
  have hz0 : 0 < zOf τ2 v := div_pos hτ h2
  have hz1 : 0 < 1 - zOf τ2 v := by
    have : zOf τ2 v < 1 := (div_lt_one h2).2 (by linarith)
    linarith
  have hA : 0 < zOf τ2 v + (1 - zOf τ2 v) * a := by positivity
  have hB : 0 < zOf τ2 v + (1 - zOf τ2 v) * b := by positivity
  have hc : 0 < (τ2 + v) * zOf τ2 v ^ 2 * (1 - zOf τ2 v) ^ 2 := by positivity
  rw [price_mul hτ hv ha, price_mul hτ hv hb, mul_lt_mul_iff_right₀ hc, ← neg_sub 1 b, neg_div,
    neg_sq, pow_lt_pow_iff_left₀ (div_nonneg (by linarith) hA.le) (div_nonneg (by linarith) hB.le)
      two_ne_zero, div_lt_div_iff₀ hA hB]

/-- **If the pool is right, every move towards it helps**, in every data set. -/
theorem price_le_of_between {τ2 v s s' : ℝ} (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 ≤ s) (h : s' ∈ Set.uIcc s v) :
    price τ2 v s' ≤ price τ2 v s := by
  have anti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → zOf τ2 y ≤ zOf τ2 x := fun hx hxy =>
    div_le_div_of_nonneg_left hτ.le (by linarith) (by linarith)
  refine mul_le_mul_of_nonneg_left (sq_le_sq.2 ?_) (by linarith)
  rcases le_total s v with hsv | hsv
  · rw [Set.uIcc_of_le hsv] at h
    have h1 := anti hs h.1
    have h2 := anti (hs.trans h.1) h.2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [Set.uIcc_of_ge hsv] at h
    have h1 := anti hv h.1
    have h2 := anti (hv.trans h.1) h.2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- **Shrinking to a pool that is exactly right never hurts**, in any data set, at any strength
`W ∈ [0, 1]`. -/
theorem price_shrink_le_of_equal {τ2 v s W : ℝ} (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (h0 : 0 ≤ W) (h1 : W ≤ 1) : price τ2 v (W * s + (1 - W) * v) ≤ price τ2 v s := by
  refine price_le_of_between hτ hv hs ?_
  rw [← segment_eq_uIcc]
  exact ⟨W, 1 - W, h0, by linarith, by ring, rfl⟩

/-- **The cost of a noise variance `s` is at most quadratic in its error**: `(s − v)²/(τ² + v)`. -/
theorem price_le_sq {τ2 v s : ℝ} (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    price τ2 v s ≤ (s - v) ^ 2 / (τ2 + v) := by
  have a0 : 0 < τ2 + v := by positivity
  have b0 : 0 < τ2 + s := by positivity
  unfold price
  rw [zOf_sub_zOf b0.ne' a0.ne', div_pow, le_div_iff₀ a0]
  have h : (τ2 * (v - s)) ^ 2 ≤ (τ2 + s) ^ 2 * (s - v) ^ 2 := by
    have : τ2 ^ 2 ≤ (τ2 + s) ^ 2 := pow_le_pow_left₀ hτ.le (by linarith) 2
    calc _ = τ2 ^ 2 * (s - v) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)
  calc (τ2 + v) * ((τ2 * (v - s)) ^ 2 / ((τ2 + s) * (τ2 + v)) ^ 2) * (τ2 + v)
      = (τ2 * (v - s)) ^ 2 / (τ2 + s) ^ 2 := by field_simp
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith

open MeasureTheory ProbabilityTheory

/-- **No strength fixed in advance is safe, on average over the estimate**: for every weight `W < 1` on
the cohort's own estimate, every `C` and every relative variance `κ`, there is a cohort (`τ²`, `v`) and a
pooled variance `v̄` such that, for *every* law of a nonnegative own estimate `v̂` with
`E(v̂ − v)² ≤ κv²`, shrinking costs on average more than `C` times what `v̂` itself costs. -/
theorem exists_integral_price_lt_shrink {W : ℝ} (h0 : 0 ≤ W) (h1 : W < 1) {C κ : ℝ} (hC : 0 < C)
    (hκ : 0 ≤ κ) :
    ∃ τ2 v vbar : ℝ, 0 < τ2 ∧ 0 < v ∧ 0 < vbar ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (s : Ω → ℝ),
        MemLp s 2 P → (∀ ω, 0 ≤ s ω) → P[fun ω => (s ω - v) ^ 2] ≤ κ * v ^ 2 →
          C * P[fun ω => price τ2 v (s ω)] < P[fun ω => price τ2 v (W * s ω + (1 - W) * vbar)] := by
  -- `τ² = 1`, a quiet cohort `v = ε`, a pool so noisy that the shrunken variance exceeds `3`
  have hW : 0 < 1 - W := by linarith
  set ε : ℝ := min (1 / 3) (1 / (4 * (C * κ + 1))) with hε
  have he : 0 < ε := by positivity
  have he1 : ε ≤ 1 / 3 := min_le_left _ _
  have he2 : ε * (4 * (C * κ + 1)) ≤ 1 := by
    have := min_le_right (1 / 3 : ℝ) (1 / (4 * (C * κ + 1)))
    rwa [← hε, le_div_iff₀ (by positivity)] at this
  refine ⟨1, ε, 3 / (1 - W), one_pos, he, by positivity, fun {Ω} _ P _ s hs hs0 hκs => ?_⟩
  have e : (1 - W) * (3 / (1 - W)) = 3 := by field_simp
  rw [e]
  have a0 : 0 < 1 + ε := by linarith
  have hsm : AEStronglyMeasurable s P := hs.aestronglyMeasurable
  have hsq : Integrable (fun ω => (s ω - ε) ^ 2) P := (hs.sub (memLp_const ε)).integrable_sq
  -- both prices are bounded and measurable
  have hint : ∀ t : Ω → ℝ, AEStronglyMeasurable t P → (∀ ω, 0 ≤ t ω) →
      Integrable (fun ω => price 1 ε (t ω)) P := fun t ht ht0 => by
    refine Integrable.of_bound (C := 1 + ε) ?_ (.of_forall fun ω => ?_)
    · have hz : AEStronglyMeasurable (fun ω => zOf 1 (t ω)) P :=
        (aestronglyMeasurable_const.add ht).aemeasurable.const_div 1 |>.aestronglyMeasurable
      exact ((hz.sub aestronglyMeasurable_const).pow 2).const_mul _
    · have hp : 0 ≤ price 1 ε (t ω) := mul_nonneg a0.le (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hp]
      exact price_le one_pos he.le (ht0 ω)
  have hown : P[fun ω => price 1 ε (s ω)] ≤ κ * ε ^ 2 := by
    refine (integral_mono (hint s hsm hs0) hsq fun ω => ?_).trans hκs
    refine (price_le_sq one_pos he.le (hs0 ω)).trans ?_
    exact div_le_self (sq_nonneg _) (by linarith)
  have hshr : 1 / 4 ≤ P[fun ω => price 1 ε (W * s ω + 3)] := by
    have hb : ∀ ω, 1 / 4 ≤ price 1 ε (W * s ω + 3) := fun ω => by
      have b0 : 0 ≤ W * s ω := mul_nonneg h0 (hs0 ω)
      have b1 : zOf 1 (W * s ω + 3) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have b2 : 3 / 4 ≤ zOf 1 ε := by
        rw [zOf, le_div_iff₀ a0]; linarith
      have b3 : 1 / 4 ≤ (zOf 1 (W * s ω + 3) - zOf 1 ε) ^ 2 := by nlinarith
      unfold price
      nlinarith
    have := integral_mono (integrable_const (1 / 4 : ℝ)) (hint (fun ω => W * s ω + 3)
      ((hsm.const_mul W).add aestronglyMeasurable_const)
      fun ω => by have := mul_nonneg h0 (hs0 ω); positivity) hb
    simpa using this
  have h3 : C * (κ * ε ^ 2) < 1 / 4 := by
    have h4 : ε * (4 * (C * κ + 1)) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right he2 he.le
    nlinarith [mul_pos he he]
  calc _ ≤ C * (κ * ε ^ 2) := mul_le_mul_of_nonneg_left hown hC.le
    _ < 1 / 4 := h3
    _ ≤ _ := hshr

end Credibility.NoiseMisstated
