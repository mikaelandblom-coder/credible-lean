import Credibility.Price.SafeShrink
/-!
# When does pulling a noise variance towards the pool lower the error of the rate? (Finding 191) [E]

One cohort: own mean `x = θ + ε` measured from a known collective mean, level variance `τ²`, true noise variance `v`, own estimate `s`,
pooled variance `p`, plugged in `Ws + (1 − W)p`. Findings 150, 155, 163: no fixed weight is safe, and no border in the variances alone.

*What full pooling can cost, for any claims law.*
* `integral_pooled_rate_sq`: a factor from a given `p` has error `τ²v/(τ² + v) + price τ² v p`; second moments only.
* `price_le_ratio`, `price_le_of_within`: that price is at most `(p − v)²/(4pv)` times the best linear rule's error, whatever `τ²`; so if `p` is within a
  factor `H` of the truth, at most `(H − 1)²/(4H)`: 12.5 % at `H = 2`, 56 % at `H = 4`. `price_eq_ratio`: attained at `τ² = p`.

*When pulling helps, if the own estimate is independent of the cohort's own mean* (normal claims, or a variance from other data; `price` is then the excess error).
* `integral_price_pull_le`: `p ≤ v`: the pull costs at most `(1 − W)(price p − E price(min(s, v)))` more than the own estimate.
* `integral_price_pull_le_of_band`: if `p` is within a factor `1 + σ` of `v`, `σ²v²` the lower semivariance of `s`, and `E s ≤ v`, **every** weight `W`
  is at least as good as the own estimate, for every `τ²` and volume.
* `integral_price_own_lt_pool`: if `z(p)·|p − v| > √κ·v`, `κ` the relative variance of `s`, full pooling is worse.

*What the data need not tell.*
* `same_data_opposite_sign`: two worlds of cohorts with two yes/no years each give the same law of all data, however many cohorts there are; full and half pooling cost
  more than the own estimate in one and less in the other. An example with extreme cohorts, not a rule.
* `integral_rate_sq_of_indep`, `integral_rate_sq_pull_le`: `price` is the excess error of the rate under independence, and the band for the rate itself.

With heavy-tailed claims the own estimate is not independent of the own mean, and all of the second part fails: `ShrinkHeavyTails`.
-/

open MeasureTheory ProbabilityTheory

namespace Credibility.NoiseMisstated

variable {τ2 v p s W : ℝ}

/-! ### Full pooling: a ceiling for any claims law -/

section Ceiling

/-- `price` as one fraction. -/
lemma price_eq (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    price τ2 v s = τ2 ^ 2 * (s - v) ^ 2 / ((τ2 + v) * (τ2 + s) ^ 2) := by
  have a : τ2 + v ≠ 0 := by positivity
  have b : τ2 + s ≠ 0 := by positivity
  unfold price zOf
  field_simp
  ring

/-- **What a factor from a given variance costs, second moments only.** -/
theorem integral_pooled_rate_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {θ ε : Ω → ℝ} (hθ : MemLp θ 2 P) (hε : MemLp ε 2 P)
    (h1 : ∫ ω, θ ω ^ 2 ∂P = τ2) (h2 : ∫ ω, ε ω ^ 2 ∂P = v) (h3 : ∫ ω, θ ω * ε ω ∂P = 0) (hτ : 0 < τ2) (hv : 0 ≤ v) (hp : 0 ≤ p) :
    ∫ ω, (zOf τ2 p * (θ ω + ε ω) - θ ω) ^ 2 ∂P = τ2 * v / (τ2 + v) + price τ2 v p := by
  have e : ∀ ω, (zOf τ2 p * (θ ω + ε ω) - θ ω) ^ 2
      = (1 - zOf τ2 p) ^ 2 * θ ω ^ 2 + zOf τ2 p ^ 2 * ε ω ^ 2 - 2 * zOf τ2 p * (1 - zOf τ2 p) * (θ ω * ε ω) := fun ω => by ring
  have i1 := hθ.integrable_sq.const_mul ((1 - zOf τ2 p) ^ 2)
  have i2 := hε.integrable_sq.const_mul (zOf τ2 p ^ 2)
  have i3 := (hθ.integrable_mul hε).const_mul (2 * zOf τ2 p * (1 - zOf τ2 p))
  simp only [e]
  rw [integral_sub (by exact i1.add i2) (by exact i3), integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, h1, h2, h3]
  have a : τ2 + v ≠ 0 := by positivity
  have b : τ2 + p ≠ 0 := by positivity
  unfold price zOf
  field_simp
  ring

/-- **The price of a wrong variance, relative to the best rule's error, whatever `τ²`.** -/
theorem price_le_ratio (hτ : 0 < τ2) (hv : 0 < v) (hp : 0 < p) :
    price τ2 v p ≤ (p - v) ^ 2 / (4 * p * v) * (τ2 * v / (τ2 + v)) := by
  rw [price_eq hτ hv.le hp.le, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 4 * p * τ2 ≤ (τ2 + p) ^ 2 := by nlinarith [sq_nonneg (τ2 - p)]
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p - v) ^ 2 * τ2 * v * (τ2 + v))
  nlinarith

/-- The ceiling is attained when the level variance equals the plugged-in noise variance. -/
theorem price_eq_ratio (hv : 0 < v) (hp : 0 < p) :
    price p v p = (p - v) ^ 2 / (4 * p * v) * (p * v / (p + v)) := by
  rw [price_eq hp hv.le hp.le]; field_simp; ring

/-- **A pool within a factor `H` of the truth costs at most `(H − 1)²/(4H)` of the best rule's error**, for every `τ²`. -/
theorem price_le_of_within {H : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hp : 0 < p) (hH : 1 ≤ H) (h1 : p ≤ H * v) (h2 : v ≤ H * p) :
    price τ2 v p ≤ (H - 1) ^ 2 / (4 * H) * (τ2 * v / (τ2 + v)) := by
  refine (price_le_ratio hτ hv hp).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end Ceiling

/-! ### The own estimate independent of the own mean -/

section Pull

/-- In one data set, for a pool below the truth. -/
lemma price_pull_le (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 ≤ s) (hp : 0 ≤ p) (hpv : p ≤ v) (h0 : 0 ≤ W) (h1 : W ≤ 1) :
    price τ2 v (W * s + (1 - W) * p) ≤ price τ2 v s + (1 - W) * (price τ2 v p - price τ2 v (min s v)) := by
  have hW : 0 ≤ 1 - W := by linarith
  have a0 : 0 < τ2 + v := by linarith
  have hpp : 0 ≤ price τ2 v p := mul_nonneg a0.le (sq_nonneg _)
  have hps : 0 ≤ price τ2 v s := mul_nonneg a0.le (sq_nonneg _)
  have hvv : price τ2 v v = 0 := by simp [price]
  -- the factor is a convex function of the variance
  have conv : ∀ t : ℝ, 0 ≤ t → zOf τ2 (W * t + (1 - W) * p) ≤ W * zOf τ2 t + (1 - W) * zOf τ2 p := fun t ht => by
    have b1 : 0 < τ2 + t := by linarith
    have b2 : 0 < τ2 + p := by linarith
    have b3 : 0 < τ2 + (W * t + (1 - W) * p) := by nlinarith [mul_nonneg h0 ht, mul_nonneg hW hp]
    have : W * zOf τ2 t + (1 - W) * zOf τ2 p - zOf τ2 (W * t + (1 - W) * p)
        = τ2 * (W * (1 - W) * (t - p) ^ 2) / ((τ2 + t) * (τ2 + p) * (τ2 + (W * t + (1 - W) * p))) := by
      unfold zOf; field_simp; ring
    have h2 : 0 ≤ τ2 * (W * (1 - W) * (t - p) ^ 2) / ((τ2 + t) * (τ2 + p) * (τ2 + (W * t + (1 - W) * p))) := by positivity
    linarith
  have anti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → zOf τ2 b ≤ zOf τ2 a := fun ha hab =>
    div_le_div_of_nonneg_left hτ.le (by linarith) (by linarith)
  -- below the truth, by convexity
  have low : ∀ t : ℝ, 0 ≤ t → t ≤ v → price τ2 v (W * t + (1 - W) * p) ≤ W * price τ2 v t + (1 - W) * price τ2 v p := fun t ht htv => by
    have m0 : 0 ≤ W * t + (1 - W) * p := by positivity
    have mv : W * t + (1 - W) * p ≤ v := by nlinarith
    have g1 := sub_nonneg.2 (anti m0 mv)
    have g2 : zOf τ2 (W * t + (1 - W) * p) - zOf τ2 v ≤ W * (zOf τ2 t - zOf τ2 v) + (1 - W) * (zOf τ2 p - zOf τ2 v) := by
      linarith [conv t ht]
    have g3 := pow_le_pow_left₀ g1 g2 2
    have g4 : (W * (zOf τ2 t - zOf τ2 v) + (1 - W) * (zOf τ2 p - zOf τ2 v)) ^ 2
        ≤ W * (zOf τ2 t - zOf τ2 v) ^ 2 + (1 - W) * (zOf τ2 p - zOf τ2 v) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg h0 hW) (sq_nonneg ((zOf τ2 t - zOf τ2 v) - (zOf τ2 p - zOf τ2 v)))]
    unfold price
    nlinarith [mul_le_mul_of_nonneg_left (g3.trans g4) a0.le]
  rcases le_total s v with h | h
  · rw [min_eq_left h]; linarith [low s hs h]
  · rw [min_eq_right h, hvv, sub_zero]
    have m0 : 0 ≤ W * s + (1 - W) * p := by positivity
    rcases le_total v (W * s + (1 - W) * p) with hm | hm
    · have : price τ2 v (W * s + (1 - W) * p) ≤ price τ2 v s :=
        price_le_of_between hτ hv hs (by rw [Set.uIcc_of_ge h]; exact ⟨hm, by nlinarith⟩)
      nlinarith [mul_nonneg hW hpp]
    · -- the mix lies between the one with `v` in place of `s` and `v`
      have m1 : W * v + (1 - W) * p ≤ W * s + (1 - W) * p := by nlinarith
      have h3 : price τ2 v (W * s + (1 - W) * p) ≤ price τ2 v (W * v + (1 - W) * p) :=
        price_le_of_between hτ hv (by positivity) (by rw [Set.uIcc_of_le (m1.trans hm)]; exact ⟨m1, hm⟩)
      have := low v hv le_rfl
      rw [hvv] at this
      linarith

/-- In one data set, for a pool `v + Δ` above the truth. -/
lemma price_pull_le_up {Δ : ℝ} (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 ≤ s) (hΔ : 0 ≤ Δ) (hΔv : Δ ≤ v) (h0 : 0 ≤ W) (h1 : W ≤ 1) :
    price τ2 v (W * s + (1 - W) * (v + Δ)) ≤ price τ2 v s + (1 - W) * (τ2 ^ 2 / (τ2 + v)
      * (2 * W * Δ / (τ2 + v) ^ 2 * (s - v) + (Δ ^ 2 - max (v - s) 0 ^ 2) / (τ2 + v - Δ) ^ 2)) := by
  have hW : 0 ≤ 1 - W := by linarith
  have a0 : 0 < τ2 + v := by linarith
  have b0 : 0 < τ2 + s := by linarith
  have d0 : 0 < τ2 + v - Δ := by linarith
  set m := W * s + (1 - W) * (v + Δ) with hm
  have m0 : 0 ≤ m := by positivity
  have c0 : 0 ≤ τ2 ^ 2 / (τ2 + v) := by positivity
  rcases le_total s (v + Δ) with h | h
  · have hsm : s ≤ m := by rw [hm]; nlinarith
    -- the denominator at `s` instead of at the mix
    have k1 : price τ2 v m ≤ τ2 ^ 2 / (τ2 + v) * ((m - v) ^ 2 / (τ2 + s) ^ 2) := by
      rw [price_eq hτ hv m0, div_mul_div_comm]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0.le (by linarith) 2) a0.le)
    have k2 : price τ2 v s = τ2 ^ 2 / (τ2 + v) * ((s - v) ^ 2 / (τ2 + s) ^ 2) := by
      rw [price_eq hτ hv hs, div_mul_div_comm]
    have k3 : (m - v) ^ 2 / (τ2 + s) ^ 2 ≤ (s - v) ^ 2 / (τ2 + s) ^ 2
        + (1 - W) * (2 * W * Δ / (τ2 + v) ^ 2 * (s - v) + (Δ ^ 2 - max (v - s) 0 ^ 2) / (τ2 + v - Δ) ^ 2) := by
      have e : (m - v) ^ 2 / (τ2 + s) ^ 2 = (s - v) ^ 2 / (τ2 + s) ^ 2
          + (1 - W) * (2 * W * Δ * (s - v) / (τ2 + s) ^ 2 + ((1 - W) * Δ ^ 2 - (1 + W) * (s - v) ^ 2) / (τ2 + s) ^ 2) := by
        rw [hm]; field_simp; ring
      rw [e]
      have q1 : 2 * W * Δ * (s - v) / (τ2 + s) ^ 2 ≤ 2 * W * Δ / (τ2 + v) ^ 2 * (s - v) := by
        have w0 : 0 ≤ 2 * W * Δ := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        rcases le_total s v with g | g
        · have := pow_le_pow_left₀ b0.le (by linarith : τ2 + s ≤ τ2 + v) 2
          nlinarith [mul_nonneg w0 (mul_nonneg (sub_nonneg.2 g) (sub_nonneg.2 this))]
        · have := pow_le_pow_left₀ a0.le (by linarith : τ2 + v ≤ τ2 + s) 2
          nlinarith [mul_nonneg w0 (mul_nonneg (sub_nonneg.2 g) (sub_nonneg.2 this))]
      have q2 : ((1 - W) * Δ ^ 2 - (1 + W) * (s - v) ^ 2) / (τ2 + s) ^ 2 ≤ (Δ ^ 2 - max (v - s) 0 ^ 2) / (τ2 + v - Δ) ^ 2 := by
        have r1 : (1 - W) * Δ ^ 2 - (1 + W) * (s - v) ^ 2 ≤ Δ ^ 2 - max (v - s) 0 ^ 2 := by
          rcases le_total s v with g | g
          · rw [max_eq_left (by linarith)]; nlinarith [mul_nonneg h0 (sq_nonneg Δ), mul_nonneg h0 (sq_nonneg (s - v))]
          · rw [max_eq_right (by linarith)]; nlinarith [mul_nonneg h0 (sq_nonneg Δ), mul_nonneg h0 (sq_nonneg (s - v)), sq_nonneg (s - v)]
        refine (div_le_div_of_nonneg_right r1 (by positivity)).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rcases le_total s (v - Δ) with g | g
        · have r2 : Δ ^ 2 - max (v - s) 0 ^ 2 ≤ 0 := by rw [max_eq_left (by linarith)]; nlinarith
          have := pow_le_pow_left₀ b0.le (by linarith : τ2 + s ≤ τ2 + v - Δ) 2
          nlinarith
        · have r2 : 0 ≤ Δ ^ 2 - max (v - s) 0 ^ 2 := by
            have : max (v - s) 0 ≤ Δ := max_le (by linarith) hΔ
            nlinarith [pow_le_pow_left₀ (le_max_right (v - s) 0) this 2]
          have := pow_le_pow_left₀ d0.le (by linarith : τ2 + v - Δ ≤ τ2 + s) 2
          nlinarith
      have := mul_le_mul_of_nonneg_left (add_le_add q1 q2) hW
      linarith
    have k4 := mul_le_mul_of_nonneg_left k3 c0
    rw [k2]
    calc price τ2 v m ≤ _ := k1
      _ ≤ _ := k4
      _ = _ := by ring
  · have hsv : v ≤ s := by linarith
    have h2 : price τ2 v m ≤ price τ2 v s :=
      price_le_of_between hτ hv hs (by rw [Set.uIcc_of_ge hsv, hm]; exact ⟨by nlinarith, by nlinarith⟩)
    have h3 : 0 ≤ (1 - W) * (τ2 ^ 2 / (τ2 + v)
        * (2 * W * Δ / (τ2 + v) ^ 2 * (s - v) + (Δ ^ 2 - max (v - s) 0 ^ 2) / (τ2 + v - Δ) ^ 2)) := by
      rw [max_eq_right (by linarith)]
      refine mul_nonneg hW (mul_nonneg c0 (add_nonneg (mul_nonneg (by positivity) (by linarith)) (div_nonneg ?_ (sq_nonneg _))))
      rw [zero_pow two_ne_zero, sub_zero]; positivity
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {t : Ω → ℝ}

/-- **What pulling towards a pool below the truth can cost**, for any law of the own estimate. -/
theorem integral_price_pull_le (hτ : 0 < τ2) (hv : 0 ≤ v) (ht : AEStronglyMeasurable t P) (ht0 : ∀ ω, 0 ≤ t ω)
    (hp : 0 ≤ p) (hpv : p ≤ v) (h0 : 0 ≤ W) (h1 : W ≤ 1) :
    P[fun ω => price τ2 v (W * t ω + (1 - W) * p)]
      ≤ P[fun ω => price τ2 v (t ω)] + (1 - W) * (price τ2 v p - P[fun ω => price τ2 v (min (t ω) v)]) := by
  have hW : 0 ≤ 1 - W := by linarith
  have i1 := integrable_price (P := P) hτ hv ht ht0
  have i2 := integrable_price (P := P) hτ hv (ht.inf (aestronglyMeasurable_const (b := v))) fun ω => le_min (ht0 ω) hv
  have i3 := integrable_price (P := P) hτ hv ((ht.const_mul W).add (aestronglyMeasurable_const (b := (1 - W) * p)))
    fun ω => add_nonneg (mul_nonneg h0 (ht0 ω)) (mul_nonneg hW hp)
  have i4 := ((integrable_const (μ := P) (price τ2 v p)).sub i2).const_mul (1 - W)
  have := integral_mono i3 (i1.add i4) fun ω => price_pull_le hτ hv (ht0 ω) hp hpv h0 h1
  refine this.trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add i1 i4, integral_const_mul]
  congr 2
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) i2]; simp

/-- **Pulling helps whenever the pool is close enough, at every weight, every `τ²` and every volume.** `s` with mean at most `v` and lower semivariance at
least `σ²v²`, independent of the cohort's own mean; the pool within a factor `1 + σ` of `v`. -/
theorem integral_price_pull_le_of_band {σ : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (ht : Integrable t P) (ht0 : ∀ ω, 0 ≤ t ω)
    (hu : P[t] ≤ v) (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 * v ^ 2 ≤ P[fun ω => max (v - t ω) 0 ^ 2])
    (hup : p ≤ (1 + σ) * v) (hlo : v ≤ (1 + σ) * p) (h0 : 0 ≤ W) (h1 : W ≤ 1) :
    P[fun ω => price τ2 v (W * t ω + (1 - W) * p)] ≤ P[fun ω => price τ2 v (t ω)] := by
  have hW : 0 ≤ 1 - W := by linarith
  have a0 : 0 < τ2 + v := by linarith
  have hp : 0 < p := by
    by_contra h
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + σ) (neg_nonneg.2 (not_lt.1 h))]
  have hb : ∀ ω, 0 ≤ max (v - t ω) 0 ∧ max (v - t ω) 0 ≤ v := fun ω => ⟨le_max_right _ _, max_le (by linarith [ht0 ω]) hv.le⟩
  have hi : Integrable (fun ω => max (v - t ω) 0 ^ 2) P := by
    refine Integrable.of_bound (C := v ^ 2) ?_ (.of_forall fun ω => ?_)
    · exact (((aestronglyMeasurable_const.sub ht.1).aemeasurable.max aemeasurable_const).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hb ω).1 (hb ω).2 2
  rcases le_total p v with hpv | hpv
  · have key := integral_price_pull_le (P := P) hτ hv.le ht.1 ht0 hp.le hpv h0 h1
    have hmin : ∀ ω, max (v - min (t ω) v) 0 = max (v - t ω) 0 := fun ω => by
      rcases le_total (t ω) v with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, max_eq_right (by linarith), max_eq_right (by linarith)]
    have k1 := le_integral_price_own (P := P) hτ hv (ht.1.inf (aestronglyMeasurable_const (b := v))) (fun ω => le_min (ht0 ω) hv.le) (σ := σ)
      (by simpa only [Pi.inf_apply, hmin] using hσ)
    have k2 : price τ2 v p ≤ σ ^ 2 * (τ2 ^ 2 * v ^ 2 / (τ2 + v) ^ 3) := by
      have b0 : 0 < τ2 + p := by linarith
      rw [price_eq hτ hv.le hp.le, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have q : (v - p) * (τ2 + v) ≤ σ * v * (τ2 + p) := by
        nlinarith [mul_nonneg (mul_nonneg hσ0 hτ.le) (sub_nonneg.2 hpv), mul_nonneg a0.le (by linarith : 0 ≤ (1 + σ) * p - v)]
      have q2 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hpv) a0.le) q 2
      have := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ τ2 ^ 2 * (τ2 + v))
      nlinarith
    have := mul_le_mul_of_nonneg_left (k2.trans k1) hW
    simp only [Pi.inf_apply] at this
    linarith
  · obtain ⟨Δ, rfl⟩ : ∃ Δ, p = v + Δ := ⟨p - v, by ring⟩
    have hΔ : 0 ≤ Δ := by linarith
    have hΔσ : Δ ≤ σ * v := by linarith
    have hS : P[fun ω => max (v - t ω) 0 ^ 2] ≤ v ^ 2 := by
      have := integral_mono hi (integrable_const (v ^ 2)) fun ω => pow_le_pow_left₀ (hb ω).1 (hb ω).2 2
      simpa using this
    have hΔ2 : Δ ^ 2 ≤ P[fun ω => max (v - t ω) 0 ^ 2] := by
      refine le_trans ?_ hσ
      rw [← mul_pow]; exact pow_le_pow_left₀ hΔ hΔσ 2
    have hΔv : Δ ≤ v := by nlinarith [hΔ2.trans hS]
    have i1 := integrable_price (P := P) hτ hv.le ht.1 ht0
    have i3 := integrable_price (P := P) hτ hv.le ((ht.1.const_mul W).add (aestronglyMeasurable_const (b := (1 - W) * (v + Δ))))
      fun ω => add_nonneg (mul_nonneg h0 (ht0 ω)) (mul_nonneg hW hp.le)
    have j1 : Integrable (fun ω => 2 * W * Δ / (τ2 + v) ^ 2 * (t ω - v)) P := (ht.sub (integrable_const v)).const_mul _
    have j2 : Integrable (fun ω => (Δ ^ 2 - max (v - t ω) 0 ^ 2) / (τ2 + v - Δ) ^ 2) P := ((integrable_const _).sub hi).div_const _
    have i4 := ((j1.add j2).const_mul (τ2 ^ 2 / (τ2 + v))).const_mul (1 - W)
    have key := integral_mono i3 (i1.add i4) fun ω => price_pull_le_up hτ hv.le (ht0 ω) hΔ hΔv h0 h1
    refine key.trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i1 (by simpa only [Pi.add_apply] using i4), integral_const_mul, integral_const_mul, integral_add j1 j2, integral_const_mul,
      integral_div, integral_sub ht (integrable_const _), integral_sub (integrable_const _) hi]
    simp only [integral_const, probReal_univ, one_smul]
    have u1 : 2 * W * Δ / (τ2 + v) ^ 2 * (P[t] - v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have u2 : (Δ ^ 2 - P[fun ω => max (v - t ω) 0 ^ 2]) / (τ2 + v - Δ) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have u3 := mul_nonneg hW (mul_nonneg (by positivity : 0 ≤ τ2 ^ 2 / (τ2 + v)) (neg_nonneg.2 (add_nonpos u1 u2)))
    nlinarith

/-- **When full pooling is worse than the own estimate**: the pool's error, times the credibility it gives, exceeds the own estimate's standard error. -/
theorem integral_price_own_lt_pool {κ : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (ht : MemLp t 2 P) (ht0 : ∀ ω, 0 ≤ t ω)
    (hκ : P[fun ω => (t ω - v) ^ 2] ≤ κ * v ^ 2) (hp : 0 ≤ p) (h : κ * v ^ 2 < (zOf τ2 p * (p - v)) ^ 2) :
    P[fun ω => price τ2 v (t ω)] < price τ2 v p := by
  have a0 : 0 < τ2 + v := by linarith
  have b0 : 0 < τ2 + p := by linarith
  have e : price τ2 v p = (zOf τ2 p * (p - v)) ^ 2 / (τ2 + v) := by
    rw [price_eq hτ hv.le hp]; unfold zOf; field_simp
  have i := (ht.sub (memLp_const v)).integrable_sq
  have hpt : ∀ ω, price τ2 v (t ω) ≤ (t ω - v) ^ 2 / (τ2 + v) := fun ω => by
    have c0 : 0 < τ2 + t ω := by linarith [ht0 ω]
    rw [price_eq hτ hv.le (ht0 ω), div_le_div_iff₀ (by positivity) a0]
    have : τ2 ^ 2 ≤ (τ2 + t ω) ^ 2 := pow_le_pow_left₀ hτ.le (by linarith [ht0 ω]) 2
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (t ω - v) ^ 2 * (τ2 + v))]
  have h1 := integral_mono (integrable_price (P := P) hτ hv.le ht.aestronglyMeasurable ht0) (i.div_const (τ2 + v)) hpt
  simp only [Pi.sub_apply] at h1
  rw [integral_div] at h1
  rw [e]
  exact h1.trans_lt (div_lt_div_of_pos_right (hκ.trans_lt h) a0)

/-- **`price` is the excess error of the rate** if the plugged-in variance `t` is independent of level and noise: the rate's error is that of the best linear rule plus the mean price of `t`. -/
theorem integral_rate_sq_of_indep {θ ε : Ω → ℝ} (hθ : MemLp θ 2 P) (hε : MemLp ε 2 P) (h1 : ∫ ω, θ ω ^ 2 ∂P = τ2) (h2 : ∫ ω, ε ω ^ 2 ∂P = v)
    (h3 : ∫ ω, θ ω * ε ω ∂P = 0) (hτ : 0 < τ2) (hv : 0 ≤ v) (htm : Measurable t) (ht0 : ∀ ω, 0 ≤ t ω) (hind : IndepFun (fun ω => (θ ω, ε ω)) t P) :
    ∫ ω, (zOf τ2 (t ω) * (θ ω + ε ω) - θ ω) ^ 2 ∂P = τ2 * v / (τ2 + v) + P[fun ω => price τ2 v (t ω)] := by
  have mz : Measurable (zOf τ2) := by unfold zOf; fun_prop
  have hz : ∀ ω, 0 ≤ zOf τ2 (t ω) ∧ zOf τ2 (t ω) ≤ 1 := fun ω => zOf_mem hτ (ht0 ω)
  have key : ∀ (f : ℝ × ℝ → ℝ) (g : ℝ → ℝ), Measurable f → Measurable g → Integrable (fun ω => f (θ ω, ε ω)) P → (∀ ω, |g (zOf τ2 (t ω))| ≤ 1) →
      Integrable (fun ω => f (θ ω, ε ω) * g (zOf τ2 (t ω))) P ∧
        ∫ ω, f (θ ω, ε ω) * g (zOf τ2 (t ω)) ∂P = (∫ ω, f (θ ω, ε ω) ∂P) * ∫ ω, g (zOf τ2 (t ω)) ∂P := fun f g hf hg hi hb => by
    have i : Integrable (fun ω => g (zOf τ2 (t ω))) P :=
      Integrable.of_bound (C := 1) (hg.comp (mz.comp htm)).aestronglyMeasurable (.of_forall hb)
    have d : IndepFun (fun ω => f (θ ω, ε ω)) (fun ω => g (zOf τ2 (t ω))) P := hind.comp hf (hg.comp mz)
    exact ⟨d.integrable_mul hi i, d.integral_fun_mul_eq_mul_integral hi.1 i.1⟩
  obtain ⟨i1, e1⟩ := key (fun x => x.1 ^ 2) (fun z => (1 - z) ^ 2) (by fun_prop) (by fun_prop) hθ.integrable_sq fun ω => by
    rw [abs_le]; constructor <;> nlinarith [hz ω]
  obtain ⟨i2, e2⟩ := key (fun x => x.2 ^ 2) (fun z => z ^ 2) (by fun_prop) (by fun_prop) hε.integrable_sq fun ω => by
    rw [abs_le]; constructor <;> nlinarith [hz ω]
  obtain ⟨i3, e3⟩ := key (fun x => x.1 * x.2) (fun z => z * (1 - z)) (by fun_prop) (by fun_prop) (hθ.integrable_mul hε) fun ω => by
    rw [abs_le]; constructor <;> nlinarith [hz ω]
  simp only at i1 i2 i3 e1 e2 e3
  have ex : ∀ ω, (zOf τ2 (t ω) * (θ ω + ε ω) - θ ω) ^ 2 = θ ω ^ 2 * (1 - zOf τ2 (t ω)) ^ 2 + ε ω ^ 2 * zOf τ2 (t ω) ^ 2
      - 2 * (θ ω * ε ω * (zOf τ2 (t ω) * (1 - zOf τ2 (t ω)))) := fun ω => by ring
  have j : ∀ g : ℝ → ℝ, Measurable g → (∀ ω, |g (zOf τ2 (t ω))| ≤ 1) → Integrable (fun ω => g (zOf τ2 (t ω))) P := fun g hg hb =>
    Integrable.of_bound (C := 1) (hg.comp (mz.comp htm)).aestronglyMeasurable (.of_forall hb)
  have j1 := j (fun z => (1 - z) ^ 2) (by fun_prop) fun ω => by rw [abs_le]; constructor <;> nlinarith [hz ω]
  have j2 := j (fun z => z ^ 2) (by fun_prop) fun ω => by rw [abs_le]; constructor <;> nlinarith [hz ω]
  have pt : ∀ ω, τ2 * (1 - zOf τ2 (t ω)) ^ 2 + v * zOf τ2 (t ω) ^ 2 = τ2 * v / (τ2 + v) + price τ2 v (t ω) := fun ω => by
    have : τ2 + v ≠ 0 := by positivity
    have e : zOf τ2 v = τ2 / (τ2 + v) := rfl
    unfold price; rw [e]; field_simp; ring
  simp only [ex]
  rw [integral_sub (by exact i1.add i2) (i3.const_mul 2), integral_add i1 i2, integral_const_mul, e1, e2, e3, h1, h2, h3, zero_mul, mul_zero, sub_zero,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (j1.const_mul _) (j2.const_mul _)]
  simp only [pt]
  rw [integral_add (integrable_const _) (integrable_price hτ hv htm.aestronglyMeasurable ht0)]
  simp

/-- **The band, for the error of the rate itself**: own estimate `t` independent of level and noise, pool within a factor `1 + σ`: every pull is at least as good. -/
theorem integral_rate_sq_pull_le {σ : ℝ} {θ ε : Ω → ℝ} (hθ : MemLp θ 2 P) (hε : MemLp ε 2 P) (h1 : ∫ ω, θ ω ^ 2 ∂P = τ2) (h2 : ∫ ω, ε ω ^ 2 ∂P = v)
    (h3 : ∫ ω, θ ω * ε ω ∂P = 0) (hτ : 0 < τ2) (hv : 0 < v) (htm : Measurable t) (hti : Integrable t P) (ht0 : ∀ ω, 0 ≤ t ω)
    (hind : IndepFun (fun ω => (θ ω, ε ω)) t P) (hu : P[t] ≤ v) (hσ0 : 0 ≤ σ) (hσ : σ ^ 2 * v ^ 2 ≤ P[fun ω => max (v - t ω) 0 ^ 2])
    (hup : p ≤ (1 + σ) * v) (hlo : v ≤ (1 + σ) * p) (h0 : 0 ≤ W) (hW1 : W ≤ 1) :
    ∫ ω, (zOf τ2 (W * t ω + (1 - W) * p) * (θ ω + ε ω) - θ ω) ^ 2 ∂P ≤ ∫ ω, (zOf τ2 (t ω) * (θ ω + ε ω) - θ ω) ^ 2 ∂P := by
  have hp : 0 ≤ p := by
    by_contra h
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + σ) (neg_nonneg.2 (not_le.1 h).le)]
  rw [integral_rate_sq_of_indep hθ hε h1 h2 h3 hτ hv.le htm ht0 hind,
    integral_rate_sq_of_indep (t := fun ω => W * t ω + (1 - W) * p) hθ hε h1 h2 h3 hτ hv.le (by fun_prop)
      (fun ω => add_nonneg (mul_nonneg h0 (ht0 ω)) (mul_nonneg (by linarith) hp))
      (hind.comp (φ := id) (ψ := fun x => W * x + (1 - W) * p) measurable_id (by fun_prop))]
  have := integral_price_pull_le_of_band (P := P) hτ hv hti ht0 hu hσ0 hσ hup hlo h0 hW1
  linarith

end Pull

/-! ### Two worlds with the same data -/

section Twins

/-- A world of cohorts with two yes/no years: a share `1 − π` of the cohorts has claim probability `a`, a share `π` has `b`. -/
structure YesNo where
  /-- the two claim probabilities -/
  a : ℝ
  b : ℝ
  /-- the share of cohorts with probability `b` -/
  π : ℝ

namespace YesNo

/-- Mean over the cohorts. -/
def mean (w : YesNo) (f : ℝ → ℝ) : ℝ := (1 - w.π) * f w.a + w.π * f w.b

/-- The probability of a cohort's two years (`1` a claim, `0` none), given its claim probability `p`. -/
def years (p : ℝ) (y : Bool × Bool) : ℝ := (if y.1 then p else 1 - p) * (if y.2 then p else 1 - p)

/-- The law of one cohort's data. Cohorts are independent, so it fixes the law of any number of them. -/
def data (w : YesNo) (y : Bool × Bool) : ℝ := w.mean fun p => years p y

/-- Mean, level variance and mean noise variance of a two-year average. -/
def m (w : YesNo) : ℝ := w.mean id
/-- The level variance. -/
def tau (w : YesNo) : ℝ := w.mean fun p => (p - w.m) ^ 2
/-- The pooled noise variance of a two-year average. -/
noncomputable def pool (w : YesNo) : ℝ := w.mean fun p => p * (1 - p) / 2

/-- Own mean of two years. -/
noncomputable def own (y : Bool × Bool) : ℝ := ((if y.1 then 1 else 0) + (if y.2 then 1 else 0)) / 2
/-- Own noise variance of that mean, from the same two years: `(y₁ − y₂)²/4`. -/
noncomputable def ownVar (y : Bool × Bool) : ℝ := ((if y.1 then 1 else 0) - (if y.2 then 1 else 0)) ^ 2 / 4

/-- Mean squared error of the rate with the variance `Ws + (1 − W)·pool`; the true mean, `τ²` and pool are used. -/
noncomputable def err (w : YesNo) (W : ℝ) : ℝ :=
  w.mean fun p => ∑ y : Bool × Bool, years p y * (w.m + zOf w.tau (W * ownVar y + (1 - W) * w.pool) * (own y - w.m) - p) ^ 2

/-- Claim probability 1/25 for five cohorts in six, 1 for the sixth. -/
noncomputable def first : YesNo := ⟨1 / 25, 1, 1 / 6⟩
/-- Claim probability 0 for 16 cohorts in 21, 21/25 for the others. -/
noncomputable def second : YesNo := ⟨0, 21 / 25, 5 / 21⟩

end YesNo

open YesNo in
/-- **Two years per cohort need not settle whether pulling pays, however many cohorts.** A pair of examples; in the first a sixth of the cohorts has a claim every year. The two worlds give every cohort's data the same law, the same mean, `τ²` and pool. Full and half
pooling cost more than the own estimate in the first (more than twice as much, and 18 %) and less in the second (by 47 % and 19 %). -/
theorem same_data_opposite_sign :
    first.data = second.data ∧ first.m = second.m ∧ first.tau = second.tau ∧ first.pool = second.pool
      ∧ 2 * first.err 1 < first.err 0 ∧ 118 / 100 * first.err 1 < first.err (1 / 2)
      ∧ second.err 0 < 53 / 100 * second.err 1 ∧ second.err (1 / 2) < 81 / 100 * second.err 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext ⟨y, y'⟩
    cases y <;> cases y' <;> norm_num [data, mean, years, first, second]
  all_goals
    norm_num [err, m, tau, pool, mean, years, own, ownVar, zOf, first, second, Fintype.sum_prod_type]

end Twins

end Credibility.NoiseMisstated
