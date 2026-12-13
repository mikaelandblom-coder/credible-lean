import Credibility.Core.Blend
/-!
# Misstating the noise variance: the loss is asymmetric (Finding 47's hypothesis)

Bühlmann's factor `z = τ²/(τ² + σ²)` is computed from the noise variance `σ²`; a fit plugs
in an estimate `s` instead. The rate's error variance is a parabola in `z`
(`BlendMoments.errVar_eq`), so the extra error from `s` is `gap · (z(s) − z(σ²))²`: symmetric
in `z`, but not in `s`, because `s ↦ τ²/(τ² + s)` is convex. Two exact facts, for every world
and any distribution (numbers only):

* `sq_zOf_sub_lt_add`: an *additive* misstatement costs more downwards than upwards:
  understating `σ²` by `δ` is worse than overstating it by `δ`, by the factor
  `((τ² + σ² + δ)/(τ² + σ² − δ))²`;
* `sq_zOf_div_lt_iff`: a *multiplicative* misstatement (the natural scale of a variance
  estimate) costs more downwards iff `τ² < σ²`, i.e. iff `z < 1/2`; when the cohort's own data
  carry more than half the weight, overstating `σ²` by the factor `c` is the worse error, and at
  `z = 1/2` the two are equal (`sq_zOf_div_eq_iff`).

The blend versions (`errVar_zOf_sub_gt_add`, `errVar_zOf_div_lt_iff`) say the same for the error
variance of `z μ̂ⱼ + (1 − z) μ̂` whenever its best factor is `τ²/(τ² + σ²)` (Bühlmann–Straub, or
any diagonal `K`: `Core.bestZ_of_diag`).

So the target for a plugged-in `σ̃ⱼ²` is not the one minimising `E(σ̃ⱼ² − σⱼ²)²`: the rates
weigh the two directions differently, and which one is worse depends on the cohort's `z`.
-/

namespace Credibility.NoiseMisstated

/-- Bühlmann's factor for signal variance `τ²` and noise variance `s`. -/
noncomputable def zOf (τ2 s : ℝ) : ℝ := τ2 / (τ2 + s)

theorem zOf_sub_zOf {τ2 s v : ℝ} (hs : τ2 + s ≠ 0) (hv : τ2 + v ≠ 0) :
    zOf τ2 s - zOf τ2 v = τ2 * (v - s) / ((τ2 + s) * (τ2 + v)) := by
  unfold zOf; field_simp; ring

/-- **Additive misstatement**: understating the noise variance by `δ` moves `z` further than
overstating it by `δ` (`0 < δ < τ² + σ²`, `τ² ≠ 0`). -/
theorem sq_zOf_sub_lt_add {τ2 v δ : ℝ} (hτ : τ2 ≠ 0) (hδ : 0 < δ) (ha : δ < τ2 + v) :
    (zOf τ2 (v + δ) - zOf τ2 v) ^ 2 < (zOf τ2 (v - δ) - zOf τ2 v) ^ 2 := by
  have ha0 : 0 < τ2 + v := hδ.trans ha
  have h1 : 0 < τ2 + (v - δ) := by linarith
  have h2 : 0 < τ2 + (v + δ) := by linarith
  rw [zOf_sub_zOf h2.ne' ha0.ne', zOf_sub_zOf h1.ne' ha0.ne', div_pow, div_pow,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hn : 0 < (τ2 * δ) ^ 2 := by positivity
  have e1 : (τ2 * (v - (v + δ))) ^ 2 = (τ2 * δ) ^ 2 := by ring
  have e2 : (τ2 * (v - (v - δ))) ^ 2 = (τ2 * δ) ^ 2 := by ring
  rw [e1, e2, mul_pow, mul_pow]
  have hlt : (τ2 + (v - δ)) ^ 2 < (τ2 + (v + δ)) ^ 2 := by nlinarith
  have := mul_lt_mul_of_pos_left hlt (mul_pos hn (pow_pos ha0 2))
  nlinarith

/-- The multiplicative gaps: `z(σ²/c) − z(σ²)` and `z(cσ²) − z(σ²)` in closed form. -/
theorem sq_zOf_div_sub {τ2 v c : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hc : 0 < c) :
    (zOf τ2 (v / c) - zOf τ2 v) ^ 2
      = (τ2 * v * (c - 1)) ^ 2 / ((c * τ2 + v) ^ 2 * (τ2 + v) ^ 2) := by
  unfold zOf; field_simp; ring

theorem sq_zOf_mul_sub {τ2 v c : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hc : 0 < c) :
    (zOf τ2 (c * v) - zOf τ2 v) ^ 2
      = (τ2 * v * (c - 1)) ^ 2 / ((τ2 + c * v) ^ 2 * (τ2 + v) ^ 2) := by
  have h1 : τ2 + c * v ≠ 0 := by positivity
  have h2 : τ2 + v ≠ 0 := by positivity
  unfold zOf; field_simp; ring

/-- **Multiplicative misstatement**: for a factor `c > 1`, understating the noise variance
(`σ²/c`) moves `z` further than overstating it (`cσ²`) iff `τ² < σ²`, i.e. iff `z < 1/2`. -/
theorem sq_zOf_div_lt_iff {τ2 v c : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hc : 1 < c) :
    (zOf τ2 (c * v) - zOf τ2 v) ^ 2 < (zOf τ2 (v / c) - zOf τ2 v) ^ 2 ↔ τ2 < v := by
  have hc0 : 0 < c := by linarith
  rw [sq_zOf_div_sub hτ hv hc0, sq_zOf_mul_sub hτ hv hc0,
    div_lt_div_iff_of_pos_left (pow_pos (mul_pos (mul_pos hτ hv) (by linarith)) 2)
      (by positivity) (by positivity)]
  have hA : 0 < c * τ2 + v := by positivity
  have hB : 0 < τ2 + c * v := by positivity
  have hP : 0 < (τ2 + v) ^ 2 := by positivity
  rw [mul_lt_mul_iff_of_pos_right hP, pow_lt_pow_iff_left₀ hA.le hB.le two_ne_zero]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- …and the two are equal iff `τ² = σ²` (`z = 1/2`). -/
theorem sq_zOf_div_eq_iff {τ2 v c : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hc : 1 < c) :
    (zOf τ2 (c * v) - zOf τ2 v) ^ 2 = (zOf τ2 (v / c) - zOf τ2 v) ^ 2 ↔ τ2 = v := by
  have hc0 : 0 < c := by linarith
  rw [sq_zOf_div_sub hτ hv hc0, sq_zOf_mul_sub hτ hv hc0]
  have hn : (τ2 * v * (c - 1)) ^ 2 ≠ 0 := by
    have : c - 1 ≠ 0 := by linarith
    positivity
  have hA : 0 < c * τ2 + v := by positivity
  have hB : 0 < τ2 + c * v := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hP : (τ2 + v) ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    have h1 := mul_right_cancel₀ hP (mul_left_cancel₀ hn h)
    have h2 := (pow_left_inj₀ hA.le hB.le two_ne_zero).mp h1
    have : (c - 1) * (τ2 - v) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h5 | h5
    · exact absurd h5 (by linarith)
    · linarith
  · rintro rfl; ring

/-! ### The blend's error variance -/

/-- **Understating the noise variance costs the blend more than overstating it by the same
amount**, whenever the blend's best factor is `τ²/(τ² + σ²)`. -/
theorem errVar_zOf_sub_gt_add (m : BlendMoments) (hg : 0 < m.gap) {τ2 v δ : ℝ}
    (hz : m.bestZ = zOf τ2 v) (hτ : τ2 ≠ 0) (hδ : 0 < δ) (ha : δ < τ2 + v) :
    m.errVar (zOf τ2 (v + δ)) < m.errVar (zOf τ2 (v - δ)) := by
  rw [m.errVar_eq hg.ne', m.errVar_eq hg.ne' (zOf τ2 (v - δ)), hz]
  have := sq_zOf_sub_lt_add hτ hδ ha
  have := mul_lt_mul_of_pos_left this hg
  linarith

/-- **By a factor `c > 1`**, understating the noise variance costs the blend more than
overstating it iff `τ² < σ²` (`z < 1/2`). -/
theorem errVar_zOf_div_lt_iff (m : BlendMoments) (hg : 0 < m.gap) {τ2 v c : ℝ}
    (hz : m.bestZ = zOf τ2 v) (hτ : 0 < τ2) (hv : 0 < v) (hc : 1 < c) :
    m.errVar (zOf τ2 (c * v)) < m.errVar (zOf τ2 (v / c)) ↔ τ2 < v := by
  rw [m.errVar_eq hg.ne', m.errVar_eq hg.ne' (zOf τ2 (v / c)), hz, add_lt_add_iff_left,
    mul_lt_mul_iff_of_pos_left hg]
  exact sq_zOf_div_lt_iff hτ hv hc

end Credibility.NoiseMisstated
