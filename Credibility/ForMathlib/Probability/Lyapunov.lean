import Mathlib
import Credibility.ForMathlib.Probability.Integrable

/-!
# Lyapunov's inequality for the moments of order one, two and four

Field-neutral, stated as it would be in Mathlib: nothing here mentions credibility.

* `MeasureTheory.sq_integral_sq_le_of_nonneg`: `(∫ Y²)² ≤ ∫ Y · ∫ Y³`, and
  `MeasureTheory.sq_integral_cube_le_of_nonneg`: `(∫ Y³)² ≤ ∫ Y² · ∫ Y⁴`, for `Y ≥ 0`
  (Cauchy–Schwarz, via the discriminant of `t ↦ ∫ Yᵏ(Y − t)² ≥ 0`);
* `MeasureTheory.sq_integral_sq_lt_of_nonneg`: the strict form in `L³`, unless `Y ∈ {0, c}` a.s.;
* `MeasureTheory.integral_sq_pow_three_le_of_nonneg`: `(∫ Y²)³ ≤ (∫ Y)² ∫ Y⁴` for `Y ≥ 0` in `L⁴`,
  Lyapunov's inequality (log-convexity of `p ↦ ∫ Yᵖ`) at `p = 1, 2, 4`. It is Hölder with
  exponents `3/2, 3` applied to `Y² = Y^{2/3} · Y^{4/3}`; the two Cauchy–Schwarz steps avoid
  real powers.
-/

open MeasureTheory

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- `b² ≤ ac` when `at² − 2bt + c ≥ 0` for every `t` (the discriminant). -/
lemma sq_le_mul_of_forall_quadratic_nonneg {a b c : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * (t * t) + (-2 * b) * t + c) : b ^ 2 ≤ a * c := by
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

omit [IsFiniteMeasure P] in
/-- Cauchy–Schwarz with a weight `f ≥ 0`: `(∫ fY)² ≤ ∫ f · ∫ fY²`. -/
lemma sq_integral_mul_le {f Y : Ω → ℝ} (hf : 0 ≤ f) (h0 : Integrable f P)
    (h1 : Integrable (fun ω => f ω * Y ω) P) (h2 : Integrable (fun ω => f ω * (Y ω * Y ω)) P) :
    (∫ ω, f ω * Y ω ∂P) ^ 2 ≤ (∫ ω, f ω ∂P) * ∫ ω, f ω * (Y ω * Y ω) ∂P := by
  refine sq_le_mul_of_forall_quadratic_nonneg fun t => ?_
  have e : ∫ ω, f ω * (Y ω - t) ^ 2 ∂P
      = (∫ ω, f ω ∂P) * (t * t) + (-2 * ∫ ω, f ω * Y ω ∂P) * t + ∫ ω, f ω * (Y ω * Y ω) ∂P := by
    have : (fun ω => f ω * (Y ω - t) ^ 2)
        = fun ω => (t * t) * f ω + (-2 * t) * (f ω * Y ω) + f ω * (Y ω * Y ω) := by
      funext ω; ring
    have i01 : Integrable (fun ω => t * t * f ω + -2 * t * (f ω * Y ω)) P :=
      (h0.const_mul _).add (h1.const_mul _)
    rw [this, integral_add i01 h2, integral_add (h0.const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  rw [← e]
  exact integral_nonneg fun ω => mul_nonneg (hf ω) (sq_nonneg _)

/-- `(∫ Y²)² ≤ ∫ Y · ∫ Y³` for `Y ≥ 0` in `L⁴`. -/
theorem sq_integral_sq_le_of_nonneg {Y : Ω → ℝ} (hY0 : 0 ≤ Y) (hY : MemLp Y 4 P) :
    (∫ ω, Y ω ^ 2 ∂P) ^ 2 ≤ (∫ ω, Y ω ∂P) * ∫ ω, Y ω ^ 3 ∂P := by
  have h := sq_integral_mul_le (P := P) (f := Y) (Y := Y) hY0 (hY.integrable (by norm_num))
    (integrable_mul2 hY hY) (by simpa [mul_assoc] using integrable_mul3 hY hY hY)
  convert h using 3 <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- **Cauchy–Schwarz, strict form**: `(∫ Y²)² < ∫ Y · ∫ Y³` for `Y ≥ 0` in `L³` with `∫ Y > 0`,
unless `Y` is almost surely `0` or `c = ∫ Y² / ∫ Y` (equality there). The identity
`∫ Y · ∫ Y³ − (∫ Y²)² = ∫ Y · ∫ Y (Y − c)²` reduces it to a positive integral. -/
theorem sq_integral_sq_lt_of_nonneg {Y : Ω → ℝ} (hY0 : 0 ≤ Y) (hY : MemLp Y 3 P)
    (h1 : 0 < ∫ ω, Y ω ∂P)
    (hnd : ¬ ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω * ∫ ω, Y ω ∂P = ∫ ω, Y ω ^ 2 ∂P) :
    (∫ ω, Y ω ^ 2 ∂P) ^ 2 < (∫ ω, Y ω ∂P) * ∫ ω, Y ω ^ 3 ∂P := by
  set a1 := ∫ ω, Y ω ∂P with ha1
  set a2 := ∫ ω, Y ω ^ 2 ∂P with ha2
  set a3 := ∫ ω, Y ω ^ 3 ∂P with ha3
  set c := a2 / a1 with hc
  have i1 : Integrable Y P := hY.integrable (by norm_num)
  have i2 : Integrable (fun ω => Y ω ^ 2) P := by
    have := integrable_mul2_of_L3 hY hY
    convert this using 2 with ω; ring
  have i3 : Integrable (fun ω => Y ω ^ 3) P := by
    have := integrable_mul3_of_L3 hY hY hY
    convert this using 2 with ω; ring
  have e : (fun ω => Y ω * (Y ω - c) ^ 2)
      = fun ω => (Y ω ^ 3 + (-2 * c) * Y ω ^ 2) + c ^ 2 * Y ω := by funext ω; ring
  have j1 : Integrable (fun ω => Y ω ^ 3 + (-2 * c) * Y ω ^ 2) P := i3.add (i2.const_mul _)
  have j2 : Integrable (fun ω => c ^ 2 * Y ω) P := i1.const_mul _
  have j3 : Integrable (fun ω => (-2 * c) * Y ω ^ 2) P := i2.const_mul _
  have hf : Integrable (fun ω => Y ω * (Y ω - c) ^ 2) P := by rw [e]; exact j1.add j2
  have hint : ∫ ω, Y ω * (Y ω - c) ^ 2 ∂P = a3 - 2 * c * a2 + c ^ 2 * a1 := by
    rw [e, integral_add j1 j2, integral_add i3 j3, integral_const_mul, integral_const_mul]
    ring
  have hf0 : 0 ≤ fun ω => Y ω * (Y ω - c) ^ 2 := fun ω => mul_nonneg (hY0 ω) (sq_nonneg _)
  have hpos : 0 < ∫ ω, Y ω * (Y ω - c) ^ 2 ∂P := by
    refine lt_of_le_of_ne (integral_nonneg hf0) fun h0 => hnd ?_
    have := (integral_eq_zero_iff_of_nonneg hf0 hf).mp h0.symm
    filter_upwards [this] with ω hω
    simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero] at hω
    rcases hω with h | h
    · exact Or.inl h
    · right; rw [h, hc]; field_simp
  have e2 : a1 * a3 - a2 ^ 2 = a1 * ∫ ω, Y ω * (Y ω - c) ^ 2 ∂P := by
    rw [hint, hc]; field_simp; ring
  nlinarith [mul_pos h1 hpos]

/-- `(∫ Y³)² ≤ ∫ Y² · ∫ Y⁴` for `Y ≥ 0` in `L⁴`. -/
theorem sq_integral_cube_le_of_nonneg {Y : Ω → ℝ} (hY0 : 0 ≤ Y) (hY : MemLp Y 4 P) :
    (∫ ω, Y ω ^ 3 ∂P) ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂P) * ∫ ω, Y ω ^ 4 ∂P := by
  have h := sq_integral_mul_le (P := P) (f := fun ω => Y ω * Y ω) (Y := Y)
    (fun ω => mul_nonneg (hY0 ω) (hY0 ω)) (integrable_mul2 hY hY) (integrable_mul3 hY hY hY)
    (by simpa [mul_assoc] using integrable_mul4 hY hY hY hY)
  convert h using 3 <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- **Lyapunov's inequality** `(∫ Y²)³ ≤ (∫ Y)² ∫ Y⁴` for `Y ≥ 0` in `L⁴` (any finite measure):
`log ∫ Yᵖ` is convex in `p`, at `p = 1, 2, 4`. -/
theorem integral_sq_pow_three_le_of_nonneg {Y : Ω → ℝ} (hY0 : 0 ≤ Y) (hY : MemLp Y 4 P) :
    (∫ ω, Y ω ^ 2 ∂P) ^ 3 ≤ (∫ ω, Y ω ∂P) ^ 2 * ∫ ω, Y ω ^ 4 ∂P := by
  set a1 := ∫ ω, Y ω ∂P
  set a2 := ∫ ω, Y ω ^ 2 ∂P
  set a3 := ∫ ω, Y ω ^ 3 ∂P
  set a4 := ∫ ω, Y ω ^ 4 ∂P
  have h12 : a2 ^ 2 ≤ a1 * a3 := sq_integral_sq_le_of_nonneg hY0 hY
  have h23 : a3 ^ 2 ≤ a2 * a4 := sq_integral_cube_le_of_nonneg hY0 hY
  have p1 : 0 ≤ a1 := integral_nonneg hY0
  have p2 : 0 ≤ a2 := integral_nonneg fun ω => sq_nonneg (Y ω)
  have p3 : 0 ≤ a3 := integral_nonneg fun ω => pow_nonneg (hY0 ω) 3
  have p4 : 0 ≤ a4 := integral_nonneg fun ω => pow_nonneg (hY0 ω) 4
  -- `a₂⁴ ≤ a₁²a₃² ≤ a₁²a₂a₄`
  have h4 : a2 ^ 4 ≤ a1 ^ 2 * (a2 * a4) := by
    have : (a2 ^ 2) ^ 2 ≤ (a1 * a3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h12 2
    nlinarith [mul_le_mul_of_nonneg_left h23 (sq_nonneg a1)]
  rcases p2.lt_or_eq with hp | hp
  · nlinarith [pow_pos hp 3]
  · rw [← hp]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (sq_nonneg _) p4

end MeasureTheory
