import Credibility.Price.NoiseShrink
/-!
# Which shrinking of a noise variance is safe: a bounded pull (Finding 155) [E]

One cohort, true noise variance `v` of its mean; the collective mean and the level variance `τ²` are known. A plugged-in
variance `s` costs `price τ² v s`. The own estimate `s` is moved to `Φ(s)`, somewhere towards a pool.
Finding 150: no fixed weight on the own estimate is safe. What is?

* `abs_zOf_sub_le_of_pull`: if a rule changes the variance by at most a factor `H` up or down, it
  changes `z` by at most `(H − 1)z(1 − z)`.
* `sqrt_price_le_of_pull`: so in every data set `√price(s') ≤ H√price(s) + (H − 1)√(τ⁴v²/(τ² + v)³)`.
* `integral_price_le_of_pull`: on average, for every law of the own estimate whose lower semivariance is
  at least `σ²v²`: `E price(s') ≤ (H + (H − 1)/σ)² E price(s)`, whatever the pool, the volume and `τ²`. A guarantee, not the
  expected loss: the constant is not sharp (two to three times the worst found numerically for chi-square estimates).
* `bounded_pull_iff`: **a rule has bounded regret relative to the own estimate, uniformly over all cohorts, all
  pools and all laws of a strictly positive own estimate with that lower semivariance (`σ ≤ 1/4`), if and only
  if its pull is bounded** by some factor in both directions. The pool and the other data are held fixed, not averaged over;
  that the bound is necessary is shown with a four-point law, not with normal data. A mix
  `Wv̂ + (1 − W)v̄` with any fixed `W < 1` has no such bound (`not_bounded_pull_mix`), nor has a weight that
  depends on the pool but stays below a cap.
* `price_le_of_between` (in `NoiseShrink`): if the pool is right, any move towards it helps, in every data set.

The other side of a bounded pull: an own estimate near zero (years without claims) then gives `z` near one. A pull towards the pool
protects against that (Finding 51), so the two aims conflict exactly where claims are few.

**When does shrinking pay?** For a loss quadratic in the plugged-in quantity (`z` itself: exact; the
variance: to first order in the error), weight `ω` on the own
estimate `Zⱼ`, pool `p`, cohort weights `qⱼ`:

The pool and `ω` are given numbers here; in a fit both come from the same data.

* `integral_sq_shrink_lt_iff`: shrinking beats the own estimates iff
  `(1 − ω)D + 2ωB < (1 + ω)N`: `D` the squared distances to the pool, `N` the noise, `B = 0` when unbiased.
* `shrink_lt_iff_data`: with relative noise variance `κ` (`2/(T − 1)` for normal data) this is
  `(1 − ω)·E Σqⱼ(sⱼ − p)² < 2κ/(1 + κ)·E Σqⱼsⱼ²`, `κ` the same for all cohorts: for a given pool the data estimate both sides.
* `volumeWeight_lt_own_iff`: for the weight `β²/(β² + A(c² + β²))` of the package's default without its
  fourth-cumulant term: it beats the own estimates iff the `q`-weighted relative squared distance to the pool is below
  `A + 2β²/(β² + c²)`, always less than `A + 2`. If `c` and `β²` are themselves the `q`-weighted mean and variance that distance is
  `β²/(β² + c²)` and the weight always wins: it can lose only when the spread is measured in other weights
  than those a variance error costs in.

`price` averaged over `s` is the excess error of the rate when `s` is independent of the cohort's own mean
(normal data, or other years).
-/

open MeasureTheory ProbabilityTheory Finset

namespace Credibility.NoiseMisstated

variable {τ2 v s s' H : ℝ}

lemma zOf_mem (hτ : 0 < τ2) (hs : 0 ≤ s) : 0 ≤ zOf τ2 s ∧ zOf τ2 s ≤ 1 :=
  ⟨div_nonneg hτ.le (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- **A bounded pull moves `z` by at most `(H − 1)z(1 − z)`.** -/
theorem abs_zOf_sub_le_of_pull (hτ : 0 < τ2) (hs : 0 ≤ s) (hH : 1 ≤ H) (hlo : s ≤ H * s')
    (hhi : s' ≤ H * s) : |zOf τ2 s' - zOf τ2 s| ≤ (H - 1) * (zOf τ2 s * (1 - zOf τ2 s)) := by
  have hH0 : 0 < H := by linarith
  have hs' : 0 ≤ s' := by
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hH0 h]
  have a0 : 0 < τ2 + s := by linarith
  have b0 : 0 < τ2 + s' := by linarith
  have e : zOf τ2 s * (1 - zOf τ2 s) = τ2 * s / (τ2 + s) ^ 2 := by unfold zOf; field_simp; ring
  rw [e, zOf_sub_zOf b0.ne' a0.ne', abs_div, abs_of_pos (mul_pos b0 a0), mul_div_assoc',
    div_le_div_iff₀ (mul_pos b0 a0) (by positivity), abs_mul, abs_of_pos hτ]
  have key : |s - s'| * (τ2 + s) ≤ (H - 1) * s * (τ2 + s') := by
    rcases le_total s s' with h | h
    · rw [abs_of_nonpos (by linarith)]
      calc -(s - s') * (τ2 + s) ≤ ((H - 1) * s) * (τ2 + s) :=
            mul_le_mul_of_nonneg_right (by linarith) a0.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hs)
    · rw [abs_of_nonneg (by linarith)]
      -- `H(s − s') ≤ (H − 1)s` and `τ² + s ≤ H(τ² + s')`
      have h1 : H * (s - s') ≤ (H - 1) * s := by linarith
      have h2 : τ2 + s ≤ H * (τ2 + s') := by nlinarith
      calc (s - s') * (τ2 + s) ≤ (s - s') * (H * (τ2 + s')) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = H * (s - s') * (τ2 + s') := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 b0.le
  calc τ2 * |s - s'| * (τ2 + s) ^ 2 = τ2 * (τ2 + s) * (|s - s'| * (τ2 + s)) := by ring
    _ ≤ τ2 * (τ2 + s) * ((H - 1) * s * (τ2 + s')) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- The distance to the right `z`, in every data set. -/
lemma abs_zOf_sub_true_le_of_pull (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 ≤ s) (hH : 1 ≤ H)
    (hlo : s ≤ H * s') (hhi : s' ≤ H * s) :
    |zOf τ2 s' - zOf τ2 v|
      ≤ H * |zOf τ2 s - zOf τ2 v| + (H - 1) * (zOf τ2 v * (1 - zOf τ2 v)) := by
  have h1 := abs_zOf_sub_le_of_pull hτ hs hH hlo hhi
  obtain ⟨a0, a1⟩ := zOf_mem hτ hs
  obtain ⟨b0, b1⟩ := zOf_mem hτ hv
  -- `z(1 − z)` has slope at most one
  have h2 : zOf τ2 s * (1 - zOf τ2 s)
      ≤ |zOf τ2 s - zOf τ2 v| + zOf τ2 v * (1 - zOf τ2 v) := by
    have e : zOf τ2 s * (1 - zOf τ2 s) - zOf τ2 v * (1 - zOf τ2 v)
        = (zOf τ2 s - zOf τ2 v) * (1 - zOf τ2 s - zOf τ2 v) := by ring
    have h3 : |1 - zOf τ2 s - zOf τ2 v| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h4 := le_abs_self ((zOf τ2 s - zOf τ2 v) * (1 - zOf τ2 s - zOf τ2 v))
    rw [abs_mul] at h4
    have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (zOf τ2 s - zOf τ2 v))
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hH)
  have h6 := abs_sub_le (zOf τ2 s') (zOf τ2 s) (zOf τ2 v)
  linarith

/-- **In every data set**: a rule that changes the own variance by at most the factor `H` has
`√price ≤ H√(own price) + (H − 1)√(τ⁴v²/(τ² + v)³)`. -/
theorem sqrt_price_le_of_pull (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 ≤ s) (hH : 1 ≤ H)
    (hlo : s ≤ H * s') (hhi : s' ≤ H * s) :
    √(price τ2 v s') ≤ H * √(price τ2 v s) + (H - 1) * √(τ2 ^ 2 * v ^ 2 / (τ2 + v) ^ 3) := by
  have a0 : 0 < τ2 + v := by linarith
  have e : τ2 ^ 2 * v ^ 2 / (τ2 + v) ^ 3 = (τ2 + v) * (zOf τ2 v * (1 - zOf τ2 v)) ^ 2 := by
    unfold zOf; field_simp; ring
  obtain ⟨b0, b1⟩ := zOf_mem hτ hv
  rw [e]
  unfold price
  rw [Real.sqrt_mul a0.le, Real.sqrt_mul a0.le, Real.sqrt_mul a0.le, Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg b0 (by linarith))]
  have := mul_le_mul_of_nonneg_left (abs_zOf_sub_true_le_of_pull hτ hv hs hH hlo hhi)
    (Real.sqrt_nonneg (τ2 + v))
  linarith

/-! ### On average -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_price (hτ : 0 < τ2) (hv : 0 ≤ v) {t : Ω → ℝ} (ht : AEStronglyMeasurable t P)
    (ht0 : ∀ ω, 0 ≤ t ω) : Integrable (fun ω => price τ2 v (t ω)) P := by
  refine Integrable.of_bound (C := τ2 + v) ?_ (.of_forall fun ω => ?_)
  · have hz : AEStronglyMeasurable (fun ω => zOf τ2 (t ω)) P :=
      (aestronglyMeasurable_const.add ht).aemeasurable.const_div τ2 |>.aestronglyMeasurable
    exact ((hz.sub aestronglyMeasurable_const).pow 2).const_mul _
  · have hp : 0 ≤ price τ2 v (t ω) := mul_nonneg (by linarith) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact price_le hτ hv (ht0 ω)

/-- The own estimate costs at least its lower semivariance: `τ⁴σ²v²/(τ² + v)³`. -/
lemma le_integral_price_own (hτ : 0 < τ2) (hv : 0 < v) {t : Ω → ℝ}
    (ht : AEStronglyMeasurable t P) (ht0 : ∀ ω, 0 ≤ t ω) {σ : ℝ}
    (hσ : σ ^ 2 * v ^ 2 ≤ P[fun ω => (max (v - t ω) 0) ^ 2]) :
    σ ^ 2 * (τ2 ^ 2 * v ^ 2 / (τ2 + v) ^ 3) ≤ P[fun ω => price τ2 v (t ω)] := by
  have a0 : 0 < τ2 + v := by linarith
  have hb : ∀ ω, 0 ≤ max (v - t ω) 0 ∧ max (v - t ω) 0 ≤ v := fun ω =>
    ⟨le_max_right _ _, max_le (by linarith [ht0 ω]) hv.le⟩
  have hi : Integrable (fun ω => (max (v - t ω) 0) ^ 2) P := by
    refine Integrable.of_bound (C := v ^ 2) ?_ (.of_forall fun ω => ?_)
    · exact (((aestronglyMeasurable_const.sub ht).aemeasurable.max aemeasurable_const).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hb ω).1 (hb ω).2 2
  have hpt : ∀ ω, τ2 ^ 2 / (τ2 + v) ^ 3 * (max (v - t ω) 0) ^ 2 ≤ price τ2 v (t ω) := fun ω => by
    have b0 : 0 < τ2 + t ω := by linarith [ht0 ω]
    rcases le_total v (t ω) with h | h
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ price τ2 v (t ω) := mul_nonneg a0.le (sq_nonneg _)
      simpa using this
    · rw [max_eq_left (by linarith), price, zOf_sub_zOf b0.ne' a0.ne', div_pow, div_mul_eq_mul_div,
        mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (τ2 + t ω) ^ 2 ≤ (τ2 + v) ^ 2 := pow_le_pow_left₀ b0.le (by linarith) 2
      calc τ2 ^ 2 * (v - t ω) ^ 2 * ((τ2 + t ω) * (τ2 + v)) ^ 2
          = τ2 ^ 2 * (v - t ω) ^ 2 * (τ2 + v) ^ 2 * (τ2 + t ω) ^ 2 := by ring
        _ ≤ τ2 ^ 2 * (v - t ω) ^ 2 * (τ2 + v) ^ 2 * (τ2 + v) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  have h2 := integral_mono (hi.const_mul (τ2 ^ 2 / (τ2 + v) ^ 3)) (integrable_price hτ hv.le ht ht0)
    hpt
  rw [integral_const_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ τ2 ^ 2 / (τ2 + v) ^ 3)
  calc _ = τ2 ^ 2 / (τ2 + v) ^ 3 * (σ ^ 2 * v ^ 2) := by ring
    _ ≤ _ := h3.trans h2

/-- **A bounded pull is safe, on average, for every cohort and every pool**: if the rule `s'` changes the
own estimate `s` by at most the factor `H`, and `s` has lower semivariance at least `σ²v²`, then the rule
costs at most `(H + (H − 1)/σ)²` times what the own estimate costs. -/
theorem integral_price_le_of_pull (hτ : 0 < τ2) (hv : 0 < v) (hH : 1 ≤ H) {σ : ℝ} (hσ0 : 0 < σ)
    {t t' : Ω → ℝ} (ht : AEStronglyMeasurable t P) (ht' : AEStronglyMeasurable t' P)
    (ht0 : ∀ ω, 0 ≤ t ω) (hσ : σ ^ 2 * v ^ 2 ≤ P[fun ω => (max (v - t ω) 0) ^ 2])
    (hlo : ∀ ω, t ω ≤ H * t' ω) (hhi : ∀ ω, t' ω ≤ H * t ω) :
    P[fun ω => price τ2 v (t' ω)]
      ≤ (H + (H - 1) / σ) ^ 2 * P[fun ω => price τ2 v (t ω)] := by
  have hH0 : 0 < H := by linarith
  have hb : 0 ≤ H - 1 := by linarith
  have a0 : 0 < τ2 + v := by linarith
  have ht0' : ∀ ω, 0 ≤ t' ω := fun ω => by
    by_contra h
    push Not at h
    linarith [mul_neg_of_pos_of_neg hH0 h, ht0 ω, hlo ω]
  set m := τ2 ^ 2 * v ^ 2 / (τ2 + v) ^ 3 with hm
  have hm0 : 0 ≤ m := by positivity
  set c := H + (H - 1) / σ with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ ω, price τ2 v (t' ω) ≤ c * (H * price τ2 v (t ω) + (H - 1) * σ * m) := fun ω => by
    have h1 := sqrt_price_le_of_pull hτ hv.le (ht0 ω) hH (hlo ω) (hhi ω)
    have p0 : 0 ≤ price τ2 v (t ω) := mul_nonneg a0.le (sq_nonneg _)
    have p1 : 0 ≤ price τ2 v (t' ω) := mul_nonneg a0.le (sq_nonneg _)
    rw [← hm] at h1
    set x := √(price τ2 v (t ω)) with hx
    set y := √m with hy
    have ex : x ^ 2 = price τ2 v (t ω) := Real.sq_sqrt p0
    have ey : y ^ 2 = m := Real.sq_sqrt hm0
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt p1] at h2
    refine h2.trans ?_
    rw [← ex, ← ey, hc]
    have e : (H + (H - 1) / σ) * (H * x ^ 2 + (H - 1) * σ * y ^ 2) - (H * x + (H - 1) * y) ^ 2
        = H * (H - 1) / σ * (x - σ * y) ^ 2 := by field_simp; ring
    have : 0 ≤ H * (H - 1) / σ * (x - σ * y) ^ 2 := by positivity
    linarith
  have i0 := integrable_price (P := P) hτ hv.le ht ht0
  have h3 := integral_mono (integrable_price hτ hv.le ht' ht0')
    (((i0.const_mul H).add (integrable_const ((H - 1) * σ * m))).const_mul c) hpt
  have e3 : P[fun ω => c * (H * price τ2 v (t ω) + (H - 1) * σ * m)]
      = c * (H * P[fun ω => price τ2 v (t ω)] + (H - 1) * σ * m) := by
    rw [integral_const_mul, integral_add (i0.const_mul H) (integrable_const _), integral_const_mul]
    simp
  have h4 := le_integral_price_own (P := P) hτ hv ht ht0 hσ
  rw [← hm] at h4
  refine h3.trans (e3.le.trans ?_)
  rw [sq c, mul_assoc c c]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  have h5 : (H - 1) * σ * m = (H - 1) / σ * (σ ^ 2 * m) := by field_simp
  rw [h5, hc, add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h4 (by positivity)) _

end Mean

/-! ### A bounded pull is also necessary -/

/-- The own estimate that is `v/2`, `v`, `v` or `3v/2` with equal chances. -/
noncomputable def fourPoint (v : ℝ) : Fin 4 → ℝ := ![v / 2, v, v, 3 * v / 2]

/-- The uniform law on four points. -/
noncomputable def unif4 : Measure (Fin 4) := (4 : ENNReal)⁻¹ • Measure.count

instance : IsProbabilityMeasure unif4 := ⟨by
  simp [unif4, Measure.count_apply, ENNReal.inv_mul_cancel]⟩

lemma integral_unif4 (f : Fin 4 → ℝ) : ∫ i, f i ∂unif4 = (f 0 + f 1 + f 2 + f 3) / 4 := by
  rw [unif4, integral_smul_measure, integral_count, Fin.sum_univ_four]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- **Safe for this one law already means a bounded pull**: `H = 1 + 2√C`. -/
theorem pull_le_of_price_le {ι : Type*} {Φ : ℝ → ι → ℝ} (hΦ : ∀ s i, 0 < s → 0 < Φ s i) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ τ2 v : ℝ, 0 < τ2 → 0 < v → ∀ i,
      ∫ k, price τ2 v (Φ (fourPoint v k) i) ∂unif4 ≤ C * ∫ k, price τ2 v (fourPoint v k) ∂unif4)
    {s : ℝ} (hs : 0 < s) (i : ι) :
    s ≤ (1 + 2 * √C) * Φ s i ∧ Φ s i ≤ (1 + 2 * √C) * s := by
  -- test with the true variance `v = s` and the level variance `τ² = Φ(s)`
  set p := Φ s i with hp
  have hp0 : 0 < p := hΦ s i hs
  have h1 := h p s hp0 hs i
  rw [integral_unif4, integral_unif4] at h1
  simp only [fourPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  have n0 : ∀ x, 0 ≤ price p s x := fun x => mul_nonneg (by linarith) (sq_nonneg _)
  have e0 : price p s s = 0 := by simp [price]
  have e1 : price p s (Φ s i) = (p - s) ^ 2 / (4 * (p + s)) := by
    rw [← hp]; unfold price zOf; field_simp; ring
  have h2 : (p - s) ^ 2 / (4 * (p + s)) * 2 ≤ C * (price p s (s / 2) + price p s (3 * s / 2)) := by
    rw [e1, e0] at h1
    have := n0 (Φ (s / 2) i); have := n0 (Φ (3 * s / 2) i)
    linarith
  have hq : 0 < p + s := by linarith
  have b1 : price p s (s / 2) ≤ s ^ 2 / (p + s) ∧ price p s (s / 2) ≤ p ^ 2 / (p + s) := by
    have e : price p s (s / 2) = p ^ 2 * s ^ 2 / ((2 * p + s) ^ 2 * (p + s)) := by
      unfold price zOf; field_simp; ring
    rw [e]
    constructor <;> rw [div_le_div_iff₀ (by positivity) hq]
    · have : p ^ 2 ≤ (2 * p + s) ^ 2 := pow_le_pow_left₀ hp0.le (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ s ^ 2 * (p + s))]
    · have : s ^ 2 ≤ (2 * p + s) ^ 2 := pow_le_pow_left₀ hs.le (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ p ^ 2 * (p + s))]
  have b2 : price p s (3 * s / 2) ≤ s ^ 2 / (p + s) ∧ price p s (3 * s / 2) ≤ p ^ 2 / (p + s) := by
    have e : price p s (3 * s / 2) = p ^ 2 * s ^ 2 / ((2 * p + 3 * s) ^ 2 * (p + s)) := by
      unfold price zOf; field_simp; ring
    rw [e]
    constructor <;> rw [div_le_div_iff₀ (by positivity) hq]
    · have : p ^ 2 ≤ (2 * p + 3 * s) ^ 2 := pow_le_pow_left₀ hp0.le (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ s ^ 2 * (p + s))]
    · have : s ^ 2 ≤ (2 * p + 3 * s) ^ 2 := pow_le_pow_left₀ hs.le (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ p ^ 2 * (p + s))]
  have key : ∀ x : ℝ, 0 < x → price p s (s / 2) ≤ x ^ 2 / (p + s) →
      price p s (3 * s / 2) ≤ x ^ 2 / (p + s) → |p - s| ≤ 2 * √C * x := by
    intro x hx c1 c2
    have h3 : (p - s) ^ 2 / (4 * (p + s)) * 2 ≤ C * (2 * (x ^ 2 / (p + s))) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    have h4 : (p - s) ^ 2 ≤ (2 * √C * x) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC]
      have e2 : (p - s) ^ 2 / (4 * (p + s)) * 2 = ((p - s) ^ 2 / 2) / (p + s) := by
        field_simp; ring
      have e3 : C * (2 * (x ^ 2 / (p + s))) = (2 * C * x ^ 2) / (p + s) := by ring
      rw [e2, e3, div_le_div_iff_of_pos_right hq] at h3
      linarith
    exact abs_le_of_sq_le_sq h4 (by positivity)
  have k1 := abs_le.1 (key p hp0 b1.2 b2.2)
  have k2 := abs_le.1 (key s hs b1.1 b2.1)
  constructor <;> nlinarith

/-- **A shrinkage rule for a noise variance has bounded relative regret iff its pull is bounded.**
`Φ s i` is the variance the rule plugs in when the cohort's own estimate is `s` and everything else (the
pool, the other cohorts, the volumes) is `i`. Safe: one constant `C` for all level variances, all true
variances, all `i` and all laws of the own estimate with lower semivariance at least `σ²v²`. -/
theorem bounded_pull_iff {ι : Type*} {Φ : ℝ → ι → ℝ} (hΦ : ∀ s i, 0 < s → 0 < Φ s i)
    (hm : ∀ i, Measurable fun s => Φ s i) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 4) :
    (∃ H, ∀ s i, 0 < s → s ≤ H * Φ s i ∧ Φ s i ≤ H * s) ↔
      ∃ C, 0 ≤ C ∧ ∀ τ2 v : ℝ, 0 < τ2 → 0 < v → ∀ i, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (t : Ω → ℝ), AEStronglyMeasurable t P → (∀ ω, 0 < t ω) →
        σ ^ 2 * v ^ 2 ≤ P[fun ω => (max (v - t ω) 0) ^ 2] →
          P[fun ω => price τ2 v (Φ (t ω) i)] ≤ C * P[fun ω => price τ2 v (t ω)] := by
  constructor
  · rintro ⟨H, h⟩
    refine ⟨(max H 1 + (max H 1 - 1) / σ) ^ 2, sq_nonneg _,
      fun τ2 v hτ hv i Ω _ P _ t ht ht0 hs => ?_⟩
    refine integral_price_le_of_pull hτ hv (le_max_right _ _) hσ0 ht
      ((hm i).comp_aemeasurable ht.aemeasurable).aestronglyMeasurable (fun ω => (ht0 ω).le) hs
      (fun ω => ?_) fun ω => ?_
    · exact (h _ i (ht0 ω)).1.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hΦ _ i (ht0 ω)).le)
    · exact (h _ i (ht0 ω)).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ht0 ω).le)
  · rintro ⟨C, hC, h⟩
    refine ⟨1 + 2 * √C, fun s i hs => pull_le_of_price_le hΦ hC (fun τ2 v hτ hv i => ?_) hs i⟩
    refine h τ2 v hτ hv i unif4 (fourPoint v) (by fun_prop) (fun k => ?_) ?_
    · fin_cases k <;> simp [fourPoint] <;> positivity
    · rw [integral_unif4]
      simp only [fourPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
      have : σ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hσ0.le hσ1 2
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg v)]

/-- **A weight on the own estimate that stays below a cap `W < 1` has no bounded pull**, whatever else it
depends on: with the pool far above, the plugged-in variance is any multiple of the own one. So the variance step
of the package's default (own weight at most `W + (1 − W)/J` with the cohort's share of the pool, `W = (T − 1)/(T + 1)`,
Finding 51) has unbounded relative regret in this one-cohort problem; the whole fit, with its own `τ̂²`, average and correlation,
is not covered. -/
theorem not_bounded_pull_mix {W : ℝ} (hW : W < 1) {ω : ℝ → ℝ → ℝ} (h1 : ∀ s c, ω s c ≤ W) :
    ¬ ∃ H, ∀ s c : ℝ, 0 < s → 0 < c → ω s c * s + (1 - ω s c) * c ≤ H * s := by
  rintro ⟨H, h⟩
  have hW' : 0 < 1 - W := by linarith
  set c := 1 + |H| / (1 - W) with hc
  have hc1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have h2 := h 1 c one_pos (by linarith)
  have h3 : (1 - W) * (c - 1) = |H| := by rw [hc]; field_simp; ring
  have h4 : (1 - W) * (c - 1) ≤ (1 - ω 1 c) * (c - 1) :=
    mul_le_mul_of_nonneg_right (by linarith [h1 1 c]) (by linarith)
  linarith [le_abs_self H]

/-! ### When shrinking pays -/

section Border

variable {Ω J : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype J]

/-- `E(ωZ + (1 − ω)Y − θ)²` for a random pool `Y`, e.g. one fitted from the same data. -/
lemma integral_sq_mix {Z Y : Ω → ℝ} (hZ : MemLp Z 2 P) (hY : MemLp Y 2 P) (θ ω : ℝ) :
    P[fun x => (ω * Z x + (1 - ω) * Y x - θ) ^ 2]
      = P[fun x => (Z x - θ) ^ 2] + (1 - ω) ^ 2 * P[fun x => (Z x - Y x) ^ 2]
        - 2 * (1 - ω) * P[fun x => (Z x - Y x) * (Z x - θ)] := by
  have hc : MemLp (fun x => Z x - θ) 2 P := hZ.sub (memLp_const θ)
  have hd : MemLp (fun x => Z x - Y x) 2 P := hZ.sub hY
  have e : ∀ x, (ω * Z x + (1 - ω) * Y x - θ) ^ 2 = ((Z x - θ) ^ 2
      + (1 - ω) ^ 2 * (Z x - Y x) ^ 2) - 2 * (1 - ω) * ((Z x - Y x) * (Z x - θ)) := fun x => by ring
  have i1 := hd.integrable_sq.const_mul ((1 - ω) ^ 2)
  have i2 := (hd.integrable_mul hc).const_mul (2 * (1 - ω))
  simp only [e]
  rw [integral_sub (by exact hc.integrable_sq.add i1) (by exact i2),
    integral_add hc.integrable_sq i1, integral_const_mul, integral_const_mul]

/-- `E(ωZ + (1 − ω)p − θ)²` in noise, bias and distance: `integral_sq_mix` for a pool `p` that is a
number. -/
lemma integral_sq_shrink {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (θ p ω : ℝ) :
    P[fun x => (ω * Z x + (1 - ω) * p - θ) ^ 2]
      = ω ^ 2 * P[fun x => (Z x - θ) ^ 2] + 2 * ω * (1 - ω) * (p - θ) * (P[Z] - θ)
        + (1 - ω) ^ 2 * (p - θ) ^ 2 := by
  have h1 : MemLp (fun x => Z x - θ) 2 P := hZ.sub (memLp_const θ)
  have i0 := h1.integrable one_le_two
  have m0 : P[fun x => Z x - θ] = P[Z] - θ := by
    rw [integral_sub (hZ.integrable one_le_two) (integrable_const _)]; simp
  have e1 : P[fun x => (Z x - p) * (Z x - θ)]
      = P[fun x => (Z x - θ) ^ 2] + (θ - p) * (P[Z] - θ) := by
    have : ∀ x, (Z x - p) * (Z x - θ) = (Z x - θ) ^ 2 + (θ - p) * (Z x - θ) := fun x => by ring
    simp only [this]
    rw [integral_add h1.integrable_sq (i0.const_mul _), integral_const_mul, m0]
  have e2 : P[fun x => (Z x - p) ^ 2]
      = P[fun x => (Z x - θ) ^ 2] + 2 * (θ - p) * (P[Z] - θ) + (θ - p) ^ 2 := by
    have : ∀ x, (Z x - p) ^ 2 = (Z x - θ) ^ 2 + 2 * (θ - p) * (Z x - θ) + (θ - p) ^ 2 :=
      fun x => by ring
    simp only [this]
    rw [integral_add (by exact h1.integrable_sq.add (i0.const_mul _)) (integrable_const _),
      integral_add h1.integrable_sq (i0.const_mul _), integral_const_mul, m0]
    simp
  rw [integral_sq_mix hZ (memLp_const p), e1, e2]
  ring

/-- **When shrinking pays**: for estimates `Zⱼ` of `θⱼ`, any laws, cohort weights `qⱼ`, a pool `p` and weight
`ω < 1` on the own estimate. -/
theorem integral_sq_shrink_lt_iff {Z : J → Ω → ℝ} (hZ : ∀ j, MemLp (Z j) 2 P) (q θ : J → ℝ) (p : ℝ)
    {ω : ℝ} (hω : ω < 1) :
    ∑ j, q j * P[fun x => (ω * Z j x + (1 - ω) * p - θ j) ^ 2]
        < ∑ j, q j * P[fun x => (Z j x - θ j) ^ 2]
      ↔ (1 - ω) * ∑ j, q j * (p - θ j) ^ 2 + 2 * ω * ∑ j, q j * ((p - θ j) * (P[Z j] - θ j))
        < (1 + ω) * ∑ j, q j * P[fun x => (Z j x - θ j) ^ 2] := by
  simp only [integral_sq_shrink (hZ _)]
  have e : ∑ j, q j * (ω ^ 2 * P[fun x => (Z j x - θ j) ^ 2]
        + 2 * ω * (1 - ω) * (p - θ j) * (P[Z j] - θ j) + (1 - ω) ^ 2 * (p - θ j) ^ 2)
      = ω ^ 2 * ∑ j, q j * P[fun x => (Z j x - θ j) ^ 2]
        + 2 * ω * (1 - ω) * ∑ j, q j * ((p - θ j) * (P[Z j] - θ j))
        + (1 - ω) ^ 2 * ∑ j, q j * (p - θ j) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e]
  have h : 0 < 1 - ω := by linarith
  constructor
  · intro h1
    refine lt_of_mul_lt_mul_left ?_ h.le
    linarith
  · intro h1
    have := mul_lt_mul_of_pos_left h1 h
    linarith

/-- **The border in quantities the data show.** Unbiased own estimates with the same relative variance
`κ` (`Var sⱼ = κvⱼ²`; `2/(T − 1)` for normal data and `T` years). -/
theorem shrink_lt_iff_data {s : J → Ω → ℝ} (hs : ∀ j, MemLp (s j) 2 P) (q v : J → ℝ) (p : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hu : ∀ j, P[s j] = v j) (hV : ∀ j, P[fun x => (s j x - v j) ^ 2] = κ * v j ^ 2)
    {ω : ℝ} (hω : ω < 1) :
    ∑ j, q j * P[fun x => (ω * s j x + (1 - ω) * p - v j) ^ 2]
        < ∑ j, q j * P[fun x => (s j x - v j) ^ 2]
      ↔ (1 - ω) * ∑ j, q j * P[fun x => (s j x - p) ^ 2]
        < 2 * κ / (1 + κ) * ∑ j, q j * P[fun x => s j x ^ 2] := by
  rw [integral_sq_shrink_lt_iff hs q v p hω]
  have hκ1 : 0 < 1 + κ := by linarith
  have g : ∀ (j : J) (c : ℝ), P[fun x => (s j x - c) ^ 2] = κ * v j ^ 2 + (c - v j) ^ 2 := by
    intro j c
    have i1 : MemLp (fun x => s j x - v j) 2 P := (hs j).sub (memLp_const _)
    have e : (fun x => (s j x - c) ^ 2)
        = fun x => (s j x - v j) ^ 2 + 2 * (v j - c) * (s j x - v j) + (c - v j) ^ 2 := by
      funext x; ring
    have i2 := (i1.integrable one_le_two).const_mul (2 * (v j - c))
    have i3 : Integrable (fun x => (s j x - v j) ^ 2 + 2 * (v j - c) * (s j x - v j)) P :=
      i1.integrable_sq.add i2
    rw [e, integral_add i3 (integrable_const _), integral_add i1.integrable_sq i2,
      integral_const_mul, integral_sub ((hs j).integrable one_le_two) (integrable_const _), hV, hu]
    simp
  have g0 : ∀ j, P[fun x => s j x ^ 2] = (1 + κ) * v j ^ 2 := fun j => by
    have := g j 0
    simp only [sub_zero, zero_sub, neg_sq] at this
    rw [this]; ring
  simp only [hV]
  simp only [g, g0, hu, sub_self, mul_zero, sum_const_zero, add_zero]
  have e1 : ∑ j, q j * (κ * v j ^ 2 + (p - v j) ^ 2)
      = κ * ∑ j, q j * v j ^ 2 + ∑ j, q j * (p - v j) ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, q j * ((1 + κ) * v j ^ 2) = (1 + κ) * ∑ j, q j * v j ^ 2 := by
    simp only [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have e3 : ∑ j, q j * (κ * v j ^ 2) = κ * ∑ j, q j * v j ^ 2 := by
    simp only [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have e4 : 2 * κ / (1 + κ) * ((1 + κ) * ∑ j, q j * v j ^ 2) = 2 * κ * ∑ j, q j * v j ^ 2 := by
    field_simp
  rw [e1, e2, e3, e4]
  constructor <;> intro h <;> linarith

end Border

/-- **The border for the volume-based weight** `ζ = β²/(β² + A(c² + β²))` (Finding 51 without the
fourth-cumulant term; `c` the pooled variance, `β²` the spread, `A = 2/(T − 1)`): with noise `A·S` and squared
distance `D` (both weighted by what a variance error costs), it beats the own estimates iff
`D < (A + 2β²/(β² + c²))·S`. -/
theorem volumeWeight_lt_own_iff {A b c D S : ℝ} (hA : 0 < A) (hb : 0 ≤ b) (hc : c ≠ 0) :
    (b / (b + A * (c ^ 2 + b))) ^ 2 * (A * S) + (1 - b / (b + A * (c ^ 2 + b))) ^ 2 * D < A * S
      ↔ D < (A + 2 * b / (b + c ^ 2)) * S := by
  have hc2 : 0 < c ^ 2 := by positivity
  have h1 : 0 < b + c ^ 2 := by positivity
  have h2 : 0 < b + A * (c ^ 2 + b) := by positivity
  have e : A * S - ((b / (b + A * (c ^ 2 + b))) ^ 2 * (A * S)
        + (1 - b / (b + A * (c ^ 2 + b))) ^ 2 * D)
      = (A * (b + c ^ 2) / (b + A * (c ^ 2 + b))) ^ 2 * ((A + 2 * b / (b + c ^ 2)) * S - D) := by
    field_simp; ring
  have h3 : 0 < (A * (b + c ^ 2) / (b + A * (c ^ 2 + b))) ^ 2 := by positivity
  rw [← sub_pos, e, mul_pos_iff_of_pos_left h3, sub_pos]

end Credibility.NoiseMisstated
