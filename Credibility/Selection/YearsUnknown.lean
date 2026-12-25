import Credibility.Selection.YearsGuard
import Credibility.Selection.ScoreOwn
import Credibility.Selection.AnyLaw
/-!
# A guard that does not know the noise variance (Findings 183, 188, 189, 190)

Finding 176's rule needs the variance `v` of the cohort's own mean. Without it:
* `two_years_never`: with two years no rule has a smaller guaranteed price than own experience, whatever it does with the two numbers.
* `threeGap_nonneg`, `three_step_ge`, `block_facts`: with three independent years, or three blocks of years, the step `m·S/(S + m²)`, `S` the variance estimate from the three means and `m` their mean, follows the noise: the mean of noise times step is at least `(v − 2μ²)/6` for every claims law and level `μ`.
* `cuts_unknown`: so own experience less a weighted list of such steps, each from its own cut of some or all years into three blocks, has a guaranteed price below own experience's: any volumes, any claims laws with a variance, own variances for each year.
* `cuts_price`: the guarantee as a number computed from the volumes alone.
* `weighted_unknown`: one cut, blocks of nearly equal volume. `years_unknown`: the plain mean of any number of years from three on, price at most `(1 − η/3 + η²N/(12⌊N/3⌋))v`, `15/16·v` or less at `η = 1/2`.
* `fitted_tariff`: such a bound for any rule and a given tariff holds for a random tariff independent of the cohort's own years, such as the average of the other cohorts.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.KPrice

/-! ### Two years -/

/-- **Two years are not enough.** A rule `r` for the rate sees two years, independent with one common three-point law `q` on `μ + a`, mean `μ`, and the tariff `0`. If for every level and law its mean error is at most that of
every fixed credibility `1 − c` plus `C` times own experience's error `v = Σqa²/2`, then `C ≥ 1`; own experience has `C = 1`. -/
theorem two_years_never {r : ℝ → ℝ → ℝ} {C : ℝ}
    (h : ∀ (μ c : ℝ) (q a : Fin 3 → ℝ), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → ∑ i, q i * a i = 0 →
      ∑ i, ∑ j, q i * q j * (r (μ + a i) (μ + a j) - μ) ^ 2 ≤ (1 - c) ^ 2 * ((∑ i, q i * a i ^ 2) / 2) + c ^ 2 * μ ^ 2 + C * ((∑ i, q i * a i ^ 2) / 2)) : 1 ≤ C := by
  have fix : ∀ z, r z z = z := fun z => by
    have k : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (r z z - z) ^ 2 ≤ 2 * (1 + |C|) * ε := fun ε e0 e1 => by
      have := h z 0 ![1 - ε, ε / 2, ε / 2] ![0, 1, -1] (fun i => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring) (by simp [Fin.sum_univ_three])
      have lo : (1 - ε) * (1 - ε) * (r z z - z) ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (![1 - ε, ε / 2, ε / 2] : Fin 3 → ℝ) i * (![1 - ε, ε / 2, ε / 2] : Fin 3 → ℝ) j
          * (r (z + (![0, 1, -1] : Fin 3 → ℝ) i) (z + (![0, 1, -1] : Fin 3 → ℝ) j) - z) ^ 2 := by
        have q0 : ∀ i, 0 ≤ (![1 - ε, ε / 2, ε / 2] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> simp <;> linarith
        have s1 := single_le_sum (f := fun i : Fin 3 => ∑ j : Fin 3, (![1 - ε, ε / 2, ε / 2] : Fin 3 → ℝ) i * (![1 - ε, ε / 2, ε / 2] : Fin 3 → ℝ) j
          * (r (z + (![0, 1, -1] : Fin 3 → ℝ) i) (z + (![0, 1, -1] : Fin 3 → ℝ) j) - z) ^ 2) (fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (q0 i) (q0 j)) (sq_nonneg _)) (mem_univ 0)
        have s2 := single_le_sum (f := fun j : Fin 3 => (![1 - ε, ε / 2, ε / 2] : Fin 3 → ℝ) 0 * (![1 - ε, ε / 2, ε / 2] : Fin 3 → ℝ) j
          * (r (z + (![0, 1, -1] : Fin 3 → ℝ) 0) (z + (![0, 1, -1] : Fin 3 → ℝ) j) - z) ^ 2) (fun j _ => mul_nonneg (mul_nonneg (q0 0) (q0 j)) (sq_nonneg _)) (mem_univ 0)
        refine le_trans (le_of_eq ?_) (s2.trans s1)
        simp
      have v : (∑ i : Fin 3, (![1 - ε, ε / 2, ε / 2] : Fin 3 → ℝ) i * (![0, 1, -1] : Fin 3 → ℝ) i ^ 2) / 2 = ε / 2 := by simp [Fin.sum_univ_three]
      rw [v] at this
      have cc : C * (ε / 2) ≤ |C| * (ε / 2) := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
      nlinarith [sq_nonneg (r z z - z), mul_nonneg (sq_nonneg (r z z - z)) (sub_nonneg.2 e1), mul_nonneg (mul_nonneg (sq_nonneg (r z z - z)) (sub_nonneg.2 e1)) e0.le]
    have : (r z z - z) ^ 2 ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ d0 => ?_
      have b : 0 < 2 * (1 + |C|) := by positivity
      refine (k (min (1 / 2) (δ / (2 * (1 + |C|)))) (by positivity) (min_le_left _ _)).trans ?_
      rw [zero_add]
      calc _ ≤ 2 * (1 + |C|) * (δ / (2 * (1 + |C|))) := mul_le_mul_of_nonneg_left (min_le_right _ _) b.le
        _ = δ := by field_simp
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    linarith
  have := h 0 1 ![0, 1 / 2, 1 / 2] ![0, 1, -1] (fun i => by fin_cases i <;> simp) (by simp [Fin.sum_univ_three]; norm_num) (by simp [Fin.sum_univ_three])
  simp [Fin.sum_univ_three, fix] at this
  nlinarith [sq_nonneg (r 1 (-1)), sq_nonneg (r (-1) 1)]

/-! ### Three years: the inequality -/

/-- The polynomial behind three years: `t` and `w` the symmetric functions of three numbers with sum one; the hypothesis says that the three are real. Written in `r = √(1/9 − t/3)` it is a sum of nonnegative terms. -/
lemma three_poly {t w : ℝ} (hd : 0 ≤ t ^ 2 - 4 * t ^ 3 - 4 * w + 18 * t * w - 27 * w ^ 2) :
    0 ≤ 396*t^8 - 1500*t^7 + 1943*t^6 - 1004*t^5 + 156*t^4 + w^3*(2916*t^3 - 1944*t^2 - 1296*t + 864) + w^2*(1944*t^5 - 7209*t^4 + 6480*t^3 - 1152*t^2 - 768*t + 128) + w*(-540*t^6 + 2646*t^5 - 3852*t^4 + 2176*t^3 - 320*t^2) := by
  have ht : t ≤ 1 / 3 := by
    by_contra h; push Not at h
    have h1 : t ^ 2 - 4 * t ^ 3 - 4 * w + 18 * t * w - 27 * w ^ 2 = 4 * (1 / 3 - t) ^ 3 - 27 * (w - 1 / 27 + (1 / 3 - t) / 3) ^ 2 := by ring
    have h2 : (1 / 3 - t) ^ 3 < 0 := by have : 1 / 3 - t < 0 := by linarith
                                        exact Odd.pow_neg (by decide) this
    nlinarith [sq_nonneg (w - 1 / 27 + (1 / 3 - t) / 3)]
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = 1 / 9 - t / 3 := ⟨√(1 / 9 - t / 3), Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  obtain rfl : t = 1 / 3 - 3 * r ^ 2 := by linarith
  obtain ⟨q, rfl⟩ : ∃ q, w = 1 / 27 - r ^ 2 + q := ⟨w - 1 / 27 + r ^ 2, by ring⟩
  have hq : q ^ 2 ≤ (2 * r ^ 3) ^ 2 := by nlinarith
  have hq' := abs_le_of_sq_le_sq' hq (by positivity)
  have key : ∀ b0 b1 b2 b3 k : ℝ, 0 ≤ b0 → 0 ≤ b1 → 0 ≤ b2 → 0 ≤ b3 → 0 ≤ k → k ≤ 1 → 0 ≤ b0 * (1 - k) ^ 3 + 3 * b1 * k * (1 - k) ^ 2 + 3 * b2 * k ^ 2 * (1 - k) + b3 * k ^ 3 := fun b0 b1 b2 b3 k h0 h1 h2 h3 k0 k1 => by
    have : 0 ≤ 1 - k := by linarith
    positivity
  rcases r0.eq_or_lt with rfl | rp
  · have : q = 0 := by nlinarith [hq'.1, hq'.2]
    subst this; norm_num
  have g3 : 0 ≤ 216513*r^10 + 26244*r^8 - 15066*r^6 + 2700*r^4 - 207*r^2 + 8 := by
    nlinarith [sq_nonneg (r^2 * (r^2 - 1/9)), sq_nonneg (r^2 - 1/20), sq_nonneg (r * (r^2 - 1/9)), sq_nonneg (r^2 - 1/9), sq_nonneg (r^3 * (r^2-1/9)), sq_nonneg (r^5), sq_nonneg (r^4), sq_nonneg r]
  have pw : ∀ k, 0 ≤ r ^ k := fun k => pow_nonneg r0 k
  have H : 0 < 2 * r ^ 3 := by positivity
  rcases le_total 0 q with s | s
  · obtain ⟨k, hk⟩ : ∃ k, q = 2 * r ^ 3 * (1 - k) := ⟨1 - q / (2 * r ^ 3), by field_simp; ring⟩
    have k0 : 0 ≤ k := by by_contra h; push Not at h; nlinarith [hq'.2]
    have k1 : k ≤ 1 := by by_contra h; push Not at h; nlinarith
    have g1 : 0 ≤ 164025*r^10 + 115911*r^9 + 103518*r^8 + 39609*r^7 + 7938*r^6 - 1647*r^5 - 954*r^4 - 153*r^3 + 57*r^2 + 40*r + 8 := by linarith [mul_nonneg (pw 0) (sq_nonneg (3 * r - 2)), mul_nonneg (pw 1) (sq_nonneg (3 * r - 2)), mul_nonneg (pw 2) (sq_nonneg (3 * r - 13/8)), mul_nonneg (pw 3) (sq_nonneg (3 * r - 9/8)), mul_nonneg (pw 3) (sq_nonneg (3 * r - 5/4)), mul_nonneg (pw 4) (sq_nonneg (3 * r - 7/8)), pw 0, pw 1, pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8, pw 9, pw 10, pw 11, pw 12]
    have g2 : 0 ≤ 1948617*r^12 + 275562*r^11 + 452709*r^10 - 34992*r^9 - 109350*r^8 - 26244*r^7 + 9234*r^6 + 4536*r^5 + 837*r^4 - 342*r^3 - 135*r^2 + 8*r + 8 := by linarith [mul_nonneg (pw 0) (sq_nonneg (3 * r - 1)), mul_nonneg (pw 1) (sq_nonneg (3 * r - 7/8)), mul_nonneg (pw 1) (sq_nonneg (3 * r - 1)), mul_nonneg (pw 2) (sq_nonneg (3 * r - 7/8)), mul_nonneg (pw 3) (sq_nonneg (3 * r - 5/8)), mul_nonneg (pw 5) (sq_nonneg (3 * r - 13/8)), mul_nonneg (pw 6) (sq_nonneg (3 * r - 5/4)), mul_nonneg (pw 7) (sq_nonneg (3 * r - 9/8)), mul_nonneg (pw 8) (sq_nonneg (3 * r - 7/8)), mul_nonneg (pw 8) (sq_nonneg (3 * r - 1)), mul_nonneg (pw 9) (sq_nonneg (3 * r - 3/4)), mul_nonneg (pw 10) (sq_nonneg (3 * r - 1/2)), pw 0, pw 1, pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8, pw 9, pw 10, pw 11, pw 12]
    have := key (4*r^2*(3*r - 1)^4*(3*r + 1)^2*(9*r^2 + 3*r + 1)^2*(81*r^4 + 54*r^3 + 81*r^2 + 24*r + 8)/27) (4*r^2*(3*r - 1)^2*(9*r^2 + 3*r + 1)*(164025*r^10 + 115911*r^9 + 103518*r^8 + 39609*r^7 + 7938*r^6 - 1647*r^5 - 954*r^4 - 153*r^3 + 57*r^2 + 40*r + 8)/27)
      (4*r^2*(9*r^2 + 1)*(1948617*r^12 + 275562*r^11 + 452709*r^10 - 34992*r^9 - 109350*r^8 - 26244*r^7 + 9234*r^6 + 4536*r^5 + 837*r^4 - 342*r^3 - 135*r^2 + 8*r + 8)/27)
      (4*r^2*(9*r^2 + 1)^2*(216513*r^10 + 26244*r^8 - 15066*r^6 + 2700*r^4 - 207*r^2 + 8)/27) k (by positivity) (by positivity) (by positivity) (by positivity) k0 k1
    refine this.trans_eq ?_
    subst hk; ring
  · obtain ⟨k, hk⟩ : ∃ k, q = -(2 * r ^ 3 * (1 - k)) := ⟨1 + q / (2 * r ^ 3), by field_simp; ring⟩
    have k0 : 0 ≤ k := by by_contra h; push Not at h; nlinarith [hq'.1]
    have k1 : k ≤ 1 := by by_contra h; push Not at h; nlinarith
    have g0 : 0 ≤ 81*r^4 - 54*r^3 + 81*r^2 - 24*r + 8 := by nlinarith [sq_nonneg (9*r^2 - 3*r), sq_nonneg (r - 1/6)]
    have g00 : 0 ≤ 9*r^2 - 3*r + 1 := by nlinarith [sq_nonneg (r - 1/6)]
    have g1 : 0 ≤ 164025*r^10 - 115911*r^9 + 103518*r^8 - 39609*r^7 + 7938*r^6 + 1647*r^5 - 954*r^4 + 153*r^3 + 57*r^2 - 40*r + 8 := by linarith [mul_nonneg (pw 0) (sq_nonneg (3 * r - 9/8)), mul_nonneg (pw 0) (sq_nonneg (3 * r - 5/4)), mul_nonneg (pw 2) (sq_nonneg (3 * r - 2)), mul_nonneg (pw 3) (sq_nonneg (3 * r - 1)), mul_nonneg (pw 3) (sq_nonneg (3 * r - 9/8)), mul_nonneg (pw 5) (sq_nonneg (3 * r - 2)), mul_nonneg (pw 6) (sq_nonneg (3 * r - 5/4)), mul_nonneg (pw 6) (sq_nonneg (3 * r - 11/8)), mul_nonneg (pw 8) (sq_nonneg (3 * r - 2)), pw 0, pw 1, pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8, pw 9, pw 10, pw 11, pw 12]
    have g2 : 0 ≤ 1948617*r^12 - 275562*r^11 + 452709*r^10 + 34992*r^9 - 109350*r^8 + 26244*r^7 + 9234*r^6 - 4536*r^5 + 837*r^4 + 342*r^3 - 135*r^2 - 8*r + 8 := by linarith [mul_nonneg (pw 0) (sq_nonneg (3 * r - 11/8)), mul_nonneg (pw 0) (sq_nonneg (3 * r - 3/2)), mul_nonneg (pw 1) (sq_nonneg (3 * r - 7/8)), mul_nonneg (pw 3) (sq_nonneg (3 * r - 2)), mul_nonneg (pw 4) (sq_nonneg (3 * r - 5/4)), mul_nonneg (pw 4) (sq_nonneg (3 * r - 11/8)), mul_nonneg (pw 6) (sq_nonneg (3 * r - 2)), mul_nonneg (pw 7) (sq_nonneg (3 * r - 13/8)), mul_nonneg (pw 7) (sq_nonneg (3 * r - 7/4)), mul_nonneg (pw 8) (sq_nonneg (3 * r - 7/8)), mul_nonneg (pw 10) (sq_nonneg (3 * r - 2)), pw 0, pw 1, pw 2, pw 3, pw 4, pw 5, pw 6, pw 7, pw 8, pw 9, pw 10, pw 11, pw 12]
    have := key (4*r^2*(3*r - 1)^2*(3*r + 1)^4*(9*r^2 - 3*r + 1)^2*(81*r^4 - 54*r^3 + 81*r^2 - 24*r + 8)/27) (4*r^2*(3*r + 1)^2*(9*r^2 - 3*r + 1)*(164025*r^10 - 115911*r^9 + 103518*r^8 - 39609*r^7 + 7938*r^6 + 1647*r^5 - 954*r^4 + 153*r^3 + 57*r^2 - 40*r + 8)/27)
      (4*r^2*(9*r^2 + 1)*(1948617*r^12 - 275562*r^11 + 452709*r^10 + 34992*r^9 - 109350*r^8 + 26244*r^7 + 9234*r^6 - 4536*r^5 + 837*r^4 + 342*r^3 - 135*r^2 - 8*r + 8)/27)
      (4*r^2*(9*r^2 + 1)^2*(216513*r^10 + 26244*r^8 - 15066*r^6 + 2700*r^4 - 207*r^2 + 8)/27) k (by positivity) (by positivity) (by positivity) (by positivity) k0 k1
    refine this.trans_eq ?_
    subst hk; ring

/-- What a pair of years contributes when a third one multiplies it. -/
noncomputable def pairShare (y z : ℝ) : ℝ := y * z / (y ^ 2 + y * z + z ^ 2)
/-- Twice noise times step at level `μ`, less `(e² − 2μ²)/3`, `e` the noise of the mean, plus terms with mean zero for three independent years `x, y, z` at level `μ`. -/
noncomputable def threeGap (x y z μ : ℝ) : ℝ :=
  2 * ((x + y + z) / 3 - μ) * ((x + y + z) / 3 * ((3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2) / (3 * (x ^ 2 + y ^ 2 + z ^ 2) + (x + y + z) ^ 2)))
    - ((x + y + z) / 3 - μ) ^ 2 / 3 + 2 / 3 * μ ^ 2 + 1 / 6 * ((x - μ) * (pairShare y z * (y + z - μ)) + (y - μ) * (pairShare z x * (z + x - μ)) + (z - μ) * (pairShare x y * (x + y - μ))) - ((x + y + z) / 3 - μ) * μ / 6

lemma pair_pos {y z : ℝ} (h : y ≠ 0 ∨ z ≠ 0) : 0 < y ^ 2 + y * z + z ^ 2 := by
  rcases h with h | h
  · nlinarith [sq_nonneg (y + 2 * z), sq_pos_of_ne_zero h]
  · nlinarith [sq_nonneg (z + 2 * y), sq_pos_of_ne_zero h]

lemma pairShare_smul {c : ℝ} (hc : c ≠ 0) (y z : ℝ) : pairShare (c * y) (c * z) = pairShare y z := by
  unfold pairShare
  rw [show c * y * (c * z) = c ^ 2 * (y * z) by ring, show (c * y) ^ 2 + c ^ 2 * (y * z) + (c * z) ^ 2 = c ^ 2 * (y ^ 2 + y * z + z ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

lemma threeGap_smul {c : ℝ} (hc : c ≠ 0) (x y z μ : ℝ) : threeGap (c * x) (c * y) (c * z) (c * μ) = c ^ 2 * threeGap x y z μ := by
  unfold threeGap
  rw [pairShare_smul hc, pairShare_smul hc, pairShare_smul hc, show 3 * ((c * x) ^ 2 + (c * y) ^ 2 + (c * z) ^ 2) - (c * x + c * y + c * z) ^ 2 = c ^ 2 * (3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2) by ring,
    show 3 * ((c * x) ^ 2 + (c * y) ^ 2 + (c * z) ^ 2) + (c * x + c * y + c * z) ^ 2 = c ^ 2 * (3 * (x ^ 2 + y ^ 2 + z ^ 2) + (x + y + z) ^ 2) by ring, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
  ring

lemma quad_nonneg {a b c μ : ℝ} (hc : 0 < c) (h : b ^ 2 ≤ 4 * a * c) : 0 ≤ a + b * μ + c * μ ^ 2 := by
  have : 0 ≤ 4 * c * (a + b * μ + c * μ ^ 2) := by nlinarith [sq_nonneg (2 * c * μ + b)]
  exact nonneg_of_mul_nonneg_right this (by positivity)

lemma threeGap_one {x y z : ℝ} (h : x + y + z = 1) (μ : ℝ) : 0 ≤ threeGap x y z μ := by
  have deg : ∀ μ : ℝ, 0 ≤ (2 : ℝ) / 27 + (-(1 / 6)) * μ + 1 / 2 * μ ^ 2 := fun μ => quad_nonneg (by norm_num) (by norm_num)
  by_cases h1 : y ≠ 0 ∨ z ≠ 0
  swap
  · push Not at h1; obtain ⟨rfl, rfl⟩ := h1; obtain rfl : x = 1 := by linarith
    refine (deg μ).trans_eq ?_; norm_num [threeGap, pairShare]; ring
  by_cases h2 : z ≠ 0 ∨ x ≠ 0
  swap
  · push Not at h2; obtain ⟨rfl, rfl⟩ := h2; obtain rfl : y = 1 := by linarith
    refine (deg μ).trans_eq ?_; norm_num [threeGap, pairShare]; ring
  by_cases h3 : x ≠ 0 ∨ y ≠ 0
  swap
  · push Not at h3; obtain ⟨rfl, rfl⟩ := h3; obtain rfl : z = 1 := by linarith
    refine (deg μ).trans_eq ?_; norm_num [threeGap, pairShare]; ring
  have p1 := pair_pos h1
  have p2 := pair_pos h2
  have p3 := pair_pos h3
  obtain ⟨t, ht⟩ : ∃ t, t = x * y + y * z + z * x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x * y * z := ⟨_, rfl⟩
  obtain rfl : z = 1 - x - y := by linarith
  have hQ : (y ^ 2 + y * (1 - x - y) + (1 - x - y) ^ 2) * ((1 - x - y) ^ 2 + (1 - x - y) * x + x ^ 2) * (x ^ 2 + x * y + y ^ 2) = t ^ 2 * (1 - t) - w := by subst ht hw; ring
  have Q0 : 0 < t ^ 2 * (1 - t) - w := by rw [← hQ]; positivity
  have hR : pairShare y (1 - x - y) + pairShare (1 - x - y) x + pairShare x y = (t ^ 3 - 3 * t * w + w) / (t ^ 2 * (1 - t) - w) := by
    rw [← hQ, pairShare, pairShare, pairShare, div_add_div _ _ p1.ne' p2.ne', div_add_div _ _ (mul_pos p1 p2).ne' p3.ne']
    congr 1
    subst ht hw; ring
  have hW : x * (pairShare y (1 - x - y) * (y + (1 - x - y))) + y * (pairShare (1 - x - y) x * ((1 - x - y) + x)) + (1 - x - y) * (pairShare x y * (x + y)) = w * (t - 3 * w) / (t ^ 2 * (1 - t) - w) := by
    rw [← hQ, pairShare, pairShare, pairShare, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc', mul_div_assoc', div_add_div _ _ p1.ne' p2.ne', div_add_div _ _ (mul_pos p1 p2).ne' p3.ne']
    congr 1
    subst ht hw; ring
  have hd : 0 ≤ t ^ 2 - 4 * t ^ 3 - 4 * w + 18 * t * w - 27 * w ^ 2 := by
    have : t ^ 2 - 4 * t ^ 3 - 4 * w + 18 * t * w - 27 * w ^ 2 = ((x - y) * (y - (1 - x - y)) * ((1 - x - y) - x)) ^ 2 := by subst ht hw; ring
    rw [this]; positivity
  have t3 : 0 < 2 - 3 * t := by
    have : 2 - 3 * t = 1 + 1 / 2 * ((x - y) ^ 2 + (y - (1 - x - y)) ^ 2 + ((1 - x - y) - x) ^ 2) := by subst ht; ring
    rw [this]; positivity
  have hs : (3 * (x ^ 2 + y ^ 2 + (1 - x - y) ^ 2) - (x + y + (1 - x - y)) ^ 2) / (3 * (x ^ 2 + y ^ 2 + (1 - x - y) ^ 2) + (x + y + (1 - x - y)) ^ 2) = (1 - 3 * t) / (2 - 3 * t) := by
    rw [show 3 * (x ^ 2 + y ^ 2 + (1 - x - y) ^ 2) - (x + y + (1 - x - y)) ^ 2 = 2 * (1 - 3 * t) by subst ht; ring, show 3 * (x ^ 2 + y ^ 2 + (1 - x - y) ^ 2) + (x + y + (1 - x - y)) ^ 2 = 2 * (2 - 3 * t) by subst ht; ring,
      mul_div_mul_left _ _ two_ne_zero]
  have hA : 0 < 3 + (pairShare y (1 - x - y) + pairShare (1 - x - y) x + pairShare x y) := by
    have e : ∀ {a b : ℝ}, 0 < a ^ 2 + a * b + b ^ 2 → 1 + pairShare a b = (a + b) ^ 2 / (a ^ 2 + a * b + b ^ 2) := fun h => by rw [pairShare, eq_div_iff h.ne', add_mul, div_mul_cancel₀ _ h.ne']; ring
    have e1 := e p1
    have e2 := e p2
    have e3 := e p3
    have n1 : 0 ≤ 1 + pairShare y (1 - x - y) := by rw [e1]; positivity
    have n2 : 0 ≤ 1 + pairShare (1 - x - y) x := by rw [e2]; positivity
    have n3 : 0 ≤ 1 + pairShare x y := by rw [e3]; positivity
    by_contra hc
    have z3 : (x + y) ^ 2 / (x ^ 2 + x * y + y ^ 2) = 0 := by rw [← e3]; linarith
    have z1 : (y + (1 - x - y)) ^ 2 / (y ^ 2 + y * (1 - x - y) + (1 - x - y) ^ 2) = 0 := by rw [← e1]; linarith
    have z2 : ((1 - x - y) + x) ^ 2 / ((1 - x - y) ^ 2 + (1 - x - y) * x + x ^ 2) = 0 := by rw [← e2]; linarith
    rw [div_eq_zero_iff, or_iff_left (ne_of_gt ‹_›), pow_eq_zero_iff two_ne_zero] at z1 z2 z3
    linarith
  set R := pairShare y (1 - x - y) + pairShare (1 - x - y) x + pairShare x y with hRd
  set W := x * (pairShare y (1 - x - y) * (y + (1 - x - y))) + y * (pairShare (1 - x - y) x * ((1 - x - y) + x)) + (1 - x - y) * (pairShare x y * (x + y)) with hWd
  have E : threeGap x y (1 - x - y) μ = ((2 * ((1 - 3 * t) / (2 - 3 * t)) - 1 / 3) / 9 + W / 6) + (-(2 / 3) * ((1 - 3 * t) / (2 - 3 * t)) + 1 / 6 - R / 6) * μ + (3 + R) / 6 * μ ^ 2 := by
    rw [threeGap, hs, hWd, hRd]; ring
  rw [E]
  refine quad_nonneg (by positivity) ?_
  rw [← sub_nonneg, hR, hW]
  have := three_poly hd
  have k : 4 * ((2 * ((1 - 3 * t) / (2 - 3 * t)) - 1 / 3) / 9 + w * (t - 3 * w) / (t ^ 2 * (1 - t) - w) / 6) * ((3 + (t ^ 3 - 3 * t * w + w) / (t ^ 2 * (1 - t) - w)) / 6)
      - (-(2 / 3) * ((1 - 3 * t) / (2 - 3 * t)) + 1 / 6 - (t ^ 3 - 3 * t * w + w) / (t ^ 2 * (1 - t) - w) / 6) ^ 2
      = (396*t^8 - 1500*t^7 + 1943*t^6 - 1004*t^5 + 156*t^4 + w^3*(2916*t^3 - 1944*t^2 - 1296*t + 864) + w^2*(1944*t^5 - 7209*t^4 + 6480*t^3 - 1152*t^2 - 768*t + 128) + w*(-540*t^6 + 2646*t^5 - 3852*t^4 + 2176*t^3 - 320*t^2))
        / (324 * (2 - 3 * t) ^ 2 * (t ^ 2 * (1 - t) - w) ^ 2) := by
    have n1 := t3.ne'
    have n2 := Q0.ne'
    field_simp
    ring
  rw [k]
  positivity

lemma abs_pairShare_le (y z : ℝ) : |pairShare y z| ≤ 1 := by
  rw [pairShare, abs_div, abs_of_nonneg (show 0 ≤ y ^ 2 + y * z + z ^ 2 by nlinarith [sq_nonneg (y + z), sq_nonneg y, sq_nonneg z])]
  refine div_le_one_of_le₀ ?_ (by nlinarith [sq_nonneg (y + z), sq_nonneg y, sq_nonneg z])
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y + z), sq_nonneg y, sq_nonneg z]

/-- **The inequality behind three years**, at every level. -/
lemma threeGap_nonneg (x y z μ : ℝ) : 0 ≤ threeGap x y z μ := by
  by_cases h : x + y + z = 0
  · obtain rfl : z = -x - y := by linarith
    by_cases h0 : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h0; norm_num [threeGap, pairShare]; nlinarith [sq_nonneg μ]
    have p : 0 < x ^ 2 + x * y + y ^ 2 := pair_pos (by tauto)
    have e : threeGap x y (-x - y) μ = 1 / 2 * μ ^ 2 - 1 / 6 * ((x ^ 2 + x * y + y ^ 2) / (x ^ 2 + x * y + y ^ 2)) * μ ^ 2 := by
      have e1 : pairShare y (-x - y) = y * (-x - y) / (x ^ 2 + x * y + y ^ 2) := by rw [pairShare]; congr 1; ring
      have e2 : pairShare (-x - y) x = (-x - y) * x / (x ^ 2 + x * y + y ^ 2) := by rw [pairShare]; congr 1; ring
      rw [threeGap, e1, e2, pairShare, show x + y + (-x - y) = 0 by ring]
      simp only [div_eq_mul_inv]; ring
    rw [e, div_self p.ne']; nlinarith [sq_nonneg μ]
  · have := threeGap_smul h (x / (x + y + z)) (y / (x + y + z)) (z / (x + y + z)) (μ / (x + y + z))
    simp only [mul_div_cancel₀ _ h] at this
    rw [this]
    exact mul_nonneg (sq_nonneg _) (threeGap_one (by field_simp) _)

/-! ### The rule -/

lemma step_sq_le' {b : ℝ} (hb : 0 ≤ b) (y : ℝ) : step b y ^ 2 ≤ b / 4 := by
  rcases hb.eq_or_lt with rfl | h
  · simp [step]
  · exact step_sq_le h y

/-- Three years at level `μ`: the inequality in the step's own terms. -/
lemma three_step_ge (x : Fin 3 → ℝ) (μ : ℝ) :
    ((∑ t, x t) / 3) ^ 2 / 6 - μ ^ 2 / 3 + μ / 12 * ((∑ t, x t) / 3) - 1 / 12 * (x 0 * (pairShare (μ + x 1) (μ + x 2) * (μ + x 1 + (μ + x 2) - μ)) + x 1 * (pairShare (μ + x 2) (μ + x 0) * (μ + x 2 + (μ + x 0) - μ))
        + x 2 * (pairShare (μ + x 0) (μ + x 1) * (μ + x 0 + (μ + x 1) - μ))) ≤ (∑ t, x t) / 3 * step (yearVar x) (μ + (∑ t, x t) / 3) := by
  have k := threeGap_nonneg (μ + x 0) (μ + x 1) (μ + x 2) μ
  have e : step (yearVar x) (μ + (∑ t, x t) / 3) = (μ + x 0 + (μ + x 1) + (μ + x 2)) / 3 * ((3 * ((μ + x 0) ^ 2 + (μ + x 1) ^ 2 + (μ + x 2) ^ 2) - (μ + x 0 + (μ + x 1) + (μ + x 2)) ^ 2)
      / (3 * ((μ + x 0) ^ 2 + (μ + x 1) ^ 2 + (μ + x 2) ^ 2) + (μ + x 0 + (μ + x 1) + (μ + x 2)) ^ 2)) := by
    have e1 : yearVar x = 1 / 18 * (3 * ((μ + x 0) ^ 2 + (μ + x 1) ^ 2 + (μ + x 2) ^ 2) - (μ + x 0 + (μ + x 1) + (μ + x 2)) ^ 2) := by
      simp only [yearVar, Fin.sum_univ_three, Fintype.card_fin]; push_cast; ring
    have e2 : yearVar x + (μ + (∑ t, x t) / 3) ^ 2 = 1 / 18 * (3 * ((μ + x 0) ^ 2 + (μ + x 1) ^ 2 + (μ + x 2) ^ 2) + (μ + x 0 + (μ + x 1) + (μ + x 2)) ^ 2) := by
      rw [e1, Fin.sum_univ_three]; ring
    rw [step, e2, e1, mul_left_comm, mul_div_mul_left _ _ (by norm_num), mul_div_assoc, Fin.sum_univ_three]
    ring
  rw [e]
  rw [threeGap] at k
  simp only [Fin.sum_univ_three]
  linarith

/-- `W` and `b` the sums of the cuts' weights with and without the blocks' variances, `u = μ²`, `R` the mean of noise times step: the two bounds on `R` give one constant for all levels if `2bv + 4W ≤ 3v`. -/
lemma cuts_number {v u b W R : ℝ} (v0 : 0 < v) (u0 : 0 ≤ u) (h1 : W / 6 - b * u / 3 ≤ R) (h2 : -(W / 2) ≤ R) (hb : 2 * b * v + 4 * W ≤ 3 * v) : -2 * R ≤ v * u / (v + u) - W / 3 := by
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 v0.le, mul_le_mul_of_nonneg_right h2 u0, mul_le_mul_of_nonneg_right hb u0]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- What three independent years give, whatever their laws: `v` the variance of their mean, `f` the step at level `μ`. -/
lemma three_facts {x : Fin 3 → Ω → ℝ} {τ : Fin 3 → ℝ} (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t)
    {v : ℝ} (hv : v = (∑ t, τ t) / 9) (μ : ℝ) :
    MemLp (fun ω => step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3)) 2 P ∧ ∫ ω, step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) ^ 2 ∂P ≤ v / 4 ∧
      v / 6 - μ ^ 2 / 3 ≤ ∫ ω, (∑ t, x t ω) / 3 * step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) ∂P ∧
      -(v / 2) ≤ ∫ ω, (∑ t, x t ω) / 3 * step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) ∂P := by
  have hT : 1 < Fintype.card (Fin 3) := by simp
  obtain ⟨U, e1, s1, -⟩ := years_sq hT hi h2 m0 m2
  have c3 : ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 := by simp
  rw [c3] at e1 s1
  norm_num at e1 s1
  rw [← hv] at e1 s1
  have he : MemLp (fun ω => (∑ t, x t ω) / 3) 2 P := by
    simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun t _ => h2 t).const_mul (3 : ℝ)⁻¹
  have S0 : ∀ ω, 0 ≤ yearVar fun t => x t ω := fun ω => yearVar_nonneg _ hT
  have hS : Integrable (fun ω => yearVar fun t => x t ω) P := by
    have := he.integrable_sq.sub (U.integrable one_le_two)
    rw [c3] at this
    refine this.congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  have ms : AEStronglyMeasurable (fun ω => step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3)) P := by
    have a := he.aestronglyMeasurable.aemeasurable
    have b := hS.aestronglyMeasurable.aemeasurable
    unfold step
    exact (((a.const_add μ).mul b).div (b.add ((a.const_add μ).pow_const 2))).aestronglyMeasurable
  have ib : Integrable (fun ω => (yearVar fun t => x t ω) / 4) P := hS.div_const _
  have hf : MemLp (fun ω => step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3)) 2 P := by
    refine (memLp_two_iff_integrable_sq ms).2 (ib.mono' (ms.pow 2) (.of_forall fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact step_sq_le' (S0 ω) _
  have ief := integrable_mul₂ he hf
  have i2 := he.integrable_sq
  have B : ∫ ω, step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) ^ 2 ∂P ≤ v / 4 := by
    refine (integral_mono hf.integrable_sq ib fun ω => step_sq_le' (S0 ω) _).trans_eq ?_
    rw [integral_div, s1]
  refine ⟨hf, B, ?_, ?_⟩
  · have hk : ∀ i j k : Fin 3, i ≠ j → i ≠ k → Integrable (fun ω => x i ω * (pairShare (μ + x j ω) (μ + x k ω) * (μ + x j ω + (μ + x k ω) - μ))) P ∧
        ∫ ω, x i ω * (pairShare (μ + x j ω) (μ + x k ω) * (μ + x j ω + (μ + x k ω) - μ)) ∂P = 0 := fun i j k hj hk => by
      have mk : Measurable fun p : ℝ × ℝ => pairShare (μ + p.1) (μ + p.2) * (μ + p.1 + (μ + p.2) - μ) := by unfold pairShare; fun_prop
      have am : AEStronglyMeasurable (fun ω => pairShare (μ + x j ω) (μ + x k ω) * (μ + x j ω + (μ + x k ω) - μ)) P :=
        (mk.comp_aemeasurable ((h2 j).aestronglyMeasurable.aemeasurable.prodMk (h2 k).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
      have l2 : MemLp (fun ω => pairShare (μ + x j ω) (μ + x k ω) * (μ + x j ω + (μ + x k ω) - μ)) 2 P := (((memLp_const μ).add (h2 j)).add (h2 k)).mono am (.of_forall fun ω => by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        rw [abs_mul, show μ + x j ω + (μ + x k ω) - μ = μ + x j ω + x k ω by ring]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_pairShare_le _ _))
      have ind : IndepFun (x i) (fun ω => pairShare (μ + x j ω) (μ + x k ω) * (μ + x j ω + (μ + x k ω) - μ)) P :=
        ((hi.indepFun_prodMk₀ (fun t => (h2 t).aestronglyMeasurable.aemeasurable) j k i hj.symm hk.symm).symm).comp measurable_id mk
      exact ⟨integrable_mul₂ (h2 i) l2, by rw [ind.integral_fun_mul_eq_mul_integral (h2 i).aestronglyMeasurable am, m0, zero_mul]⟩
    obtain ⟨k1, z1⟩ := hk 0 1 2 (by decide) (by decide)
    obtain ⟨k2, z2⟩ := hk 1 2 0 (by decide) (by decide)
    obtain ⟨k3, z3⟩ := hk 2 0 1 (by decide) (by decide)
    have e0 : ∫ ω, (∑ t, x t ω) / 3 ∂P = 0 := by rw [integral_div, integral_finsetSum _ fun t _ => (h2 t).integrable one_le_two]; simp [m0]
    have iK := (integrable_add₂ k1 k2).add k3
    have ia := ((i2.div_const 6).sub (integrable_const (μ ^ 2 / 3))).add ((he.integrable one_le_two).const_mul (μ / 12))
    refine le_trans (le_of_eq ?_) (integral_mono (ia.sub (iK.const_mul (1 / 12))) ief fun ω => three_step_ge (fun t => x t ω) μ)
    have a1 := integral_sub ia (iK.const_mul (1 / 12))
    have a2 := integral_add ((i2.div_const 6).sub (integrable_const (μ ^ 2 / 3))) ((he.integrable one_le_two).const_mul (μ / 12))
    have a3 := integral_sub (i2.div_const 6) (integrable_const (μ := P) (μ ^ 2 / 3))
    have a4 := integral_add (integrable_add₂ k1 k2) k3
    have a5 := integral_add k1 k2
    simp only [Pi.add_apply, Pi.sub_apply] at a1 a2 a3 a4 a5 ⊢
    rw [a1, a2, a3, integral_const_mul, integral_const_mul, a4, a5, z1, z2, z3, e0, integral_div, e1]
    simp
  · have : ∫ ω, -(1 / 4 * ((∑ t, x t ω) / 3) ^ 2 + step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) ^ 2) ∂P
        ≤ ∫ ω, (∑ t, x t ω) / 3 * step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) ∂P := by
      refine integral_mono ((i2.const_mul _).add hf.integrable_sq).neg ief fun ω => ?_
      simp only
      nlinarith [sq_nonneg (1 / 2 * ((∑ t, x t ω) / 3) + step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3))]
    refine le_trans ?_ this
    rw [integral_neg, integral_add (i2.const_mul _) hf.integrable_sq, integral_const_mul, e1]
    linarith

/-! ### Any number of years from three on -/

omit [IsProbabilityMeasure P] in
/-- Three variables are independent if the first is independent of the other two together and these of each other. -/
lemma iIndepFun_fin_three [IsProbabilityMeasure P] {Z : Fin 3 → Ω → ℝ} (hZ : ∀ i, AEMeasurable (Z i) P) (h0 : IndepFun (Z 0) (fun ω => (Z 1 ω, Z 2 ω)) P) (h1 : IndepFun (Z 1) (Z 2) P) :
    iIndepFun Z P := by
  rw [iIndepFun_iff_map_fun_eq_pi_map hZ]
  have := fun i => Measure.isProbabilityMeasure_map_iff (hZ i) |>.2 ‹_›
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hZ) (.univ_pi hs), Fin.prod_univ_three]
  simp only [fun i => Measure.map_apply_of_aemeasurable (hZ i) (hs i)]
  have e : (fun ω i => Z i ω) ⁻¹' Set.univ.pi s = Z 0 ⁻¹' s 0 ∩ (fun ω => (Z 1 ω, Z 2 ω)) ⁻¹' (s 1 ×ˢ s 2) := by
    ext ω; simp [Fin.forall_fin_succ]
  have e' : (fun ω => (Z 1 ω, Z 2 ω)) ⁻¹' (s 1 ×ˢ s 2) = Z 1 ⁻¹' s 1 ∩ Z 2 ⁻¹' s 2 := by ext ω; simp
  rw [e, h0.measure_inter_preimage_eq_mul _ _ (hs 0) ((hs 1).prod (hs 2)), e', h1.measure_inter_preimage_eq_mul _ _ (hs 1) (hs 2), mul_assoc]

section Blocks
variable {T : Type*} [Fintype T] [DecidableEq T] {x : T → Ω → ℝ} {τ : T → ℝ}

/-- The step from three blocks of years, `z` the block means. -/
noncomputable def blockStep (μ : ℝ) (z : Fin 3 → ℝ) : ℝ := step (yearVar z) (μ + (∑ i, z i) / 3)

lemma measurable_blockStep (μ : ℝ) : Measurable (blockStep μ) := by unfold blockStep step yearVar; fun_prop

/-- The mean of the years in `a`, weighted by their volume shares `h`. -/
noncomputable def blockMean (h : T → ℝ) (a : Finset T) (x : T → ℝ) : ℝ := (∑ t ∈ a, h t * x t) / ∑ t ∈ a, h t

/-- The variance of the plain mean of three block means, `τ` the years' variances. -/
noncomputable def cutVar (h τ : T → ℝ) (a : Fin 3 → Finset T) : ℝ := (∑ i, (∑ t ∈ a i, h t ^ 2 * τ t) / (∑ t ∈ a i, h t) ^ 2) / 9

/-- Three blocks of years with volumes `Hᵢ`, `s` their sum, each within `εs/3` of a third of it. Own experience's noise follows the step from the three block means; years outside the blocks do not correlate with it, and unequal blocks cost a term in `ε`. -/
lemma block_facts (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) {h : T → ℝ} {a : Fin 3 → Finset T}
    (dj : Pairwise fun i j => Disjoint (a i) (a j)) (H0 : ∀ i, 0 < ∑ t ∈ a i, h t) {s ε : ℝ} (hs : s = ∑ i, ∑ t ∈ a i, h t) (hε : ∀ i, |3 * ∑ t ∈ a i, h t - s| ≤ ε * s) (μ : ℝ) :
    MemLp (fun ω => blockStep μ fun i => blockMean h (a i) fun t => x t ω) 2 P ∧ ∫ ω, blockStep μ (fun i => blockMean h (a i) fun t => x t ω) ^ 2 ∂P ≤ cutVar h τ a / 4 ∧
      s * (cutVar h τ a / 6 - μ ^ 2 / 3 - ε * cutVar h τ a / 2) ≤ ∫ ω, (∑ t, h t * x t ω) * blockStep μ (fun i => blockMean h (a i) fun t => x t ω) ∂P ∧
      s * (-(cutVar h τ a / 2) - ε * cutVar h τ a / 2) ≤ ∫ ω, (∑ t, h t * x t ω) * blockStep μ (fun i => blockMean h (a i) fun t => x t ω) ∂P := by
  classical
  let H : Fin 3 → ℝ := fun i => ∑ t ∈ a i, h t
  let Z : Fin 3 → Ω → ℝ := fun i ω => blockMean h (a i) fun t => x t ω
  have hy2 : ∀ t, MemLp (fun ω => h t * x t ω) 2 P := fun t => (h2 t).const_mul _
  have Z2 : ∀ i, MemLp (Z i) 2 P := fun i => by
    simpa only [Z, blockMean, div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum (a i) fun t _ => hy2 t).const_mul (H i)⁻¹
  have mx := fun t => (h2 t).aestronglyMeasurable.aemeasurable
  -- a function of the years in `B` that are in `A`
  let g (A B : Finset T) (y : B → ℝ) : ℝ := (∑ t : B, if (t : T) ∈ A then h t * y t else 0) / ∑ t ∈ A, h t
  have mg : ∀ A B, Measurable (g A B) := fun A B =>
    (Finset.measurable_fun_sum _ fun t _ => by by_cases h : (t : T) ∈ A <;> simp only [h, ite_true, ite_false] <;> fun_prop).div_const _
  have eg : ∀ A B : Finset T, A ⊆ B → ∀ ω, g A B (fun t => x t ω) = blockMean h A fun t => x t ω := fun A B k ω => by
    simp only [g, blockMean]
    rw [sum_coe_sort B fun t => if t ∈ A then h t * x t ω else 0, ← sum_filter]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext t; simp only [mem_filter]; exact ⟨fun h => h.2, fun q => ⟨k q, q⟩⟩
  have Zi : iIndepFun Z P := by
    refine iIndepFun_fin_three (fun i => (Z2 i).aestronglyMeasurable.aemeasurable) ?_ ?_
    · have h := (hi.indepFun_finset₀ (a 0) (a 1 ∪ a 2) (disjoint_union_right.2 ⟨dj (by decide), dj (by decide)⟩) mx).comp (mg (a 0) (a 0)) ((mg (a 1) (a 1 ∪ a 2)).prodMk (mg (a 2) (a 1 ∪ a 2)))
      exact h.congr (.of_forall fun ω => eg _ _ subset_rfl ω) (.of_forall fun ω => Prod.ext (eg _ _ subset_union_left ω) (eg _ _ subset_union_right ω))
    · have h := (hi.indepFun_finset₀ (a 1) (a 2) (dj (by decide)) mx).comp (mg (a 1) (a 1)) (mg (a 2) (a 2))
      exact h.congr (.of_forall fun ω => eg _ _ subset_rfl ω) (.of_forall fun ω => eg _ _ subset_rfl ω)
  have y0 : ∀ t, ∫ ω, h t * x t ω ∂P = 0 := fun t => by rw [integral_const_mul, m0, mul_zero]
  have Z0 : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i => by
    simp only [Z, blockMean]
    rw [integral_div, integral_finsetSum _ fun t _ => (hy2 t).integrable one_le_two]; simp [y0]
  have hyi : iIndepFun (fun t ω => h t * x t ω) P := hi.comp (fun t y => h t * y) fun t => by fun_prop
  have Zm : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = (∑ t ∈ a i, h t ^ 2 * τ t) / H i ^ 2 := fun i => by
    simp only [Z, blockMean, div_pow]
    rw [integral_div]
    congr 1
    have := integral_sum_sq (Y := fun (t : a i) ω => h t * x t ω) (hyi.precomp Subtype.val_injective) (fun t => hy2 t) fun t => y0 t
    have k : ∀ ω, ∑ t : a i, h t * x t ω = ∑ t ∈ a i, h t * x t ω := fun ω => sum_coe_sort (a i) fun t => h t * x t ω
    simp only [k, mul_pow, integral_const_mul, m2] at this
    rw [this, sum_coe_sort (a i) fun t => h t ^ 2 * τ t]
  set V := cutVar h τ a with hV
  obtain ⟨F, B, A1, A2⟩ := three_facts Zi Z2 Z0 Zm (hV.trans rfl) μ
  change MemLp (fun ω => blockStep μ fun i => Z i ω) 2 P at F
  have s0 : 0 < s := by rw [hs]; exact sum_pos (fun i _ => H0 i) univ_nonempty
  have ε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hε 0)) s0
  have ζ0 : ∀ i, 0 ≤ (∑ t ∈ a i, h t ^ 2 * τ t) / H i ^ 2 := fun i => Zm i ▸ integral_nonneg fun _ => sq_nonneg _
  have V0 : 0 ≤ V := div_nonneg (sum_nonneg fun i _ => ζ0 i) (by norm_num)
  -- unequal blocks
  have dl : MemLp (fun ω => ∑ i, (H i - s / 3) * Z i ω) 2 P := memLp_finsetSum _ fun i _ => (Z2 i).const_mul _
  have dq : ∫ ω, (∑ i, (H i - s / 3) * Z i ω) ^ 2 ∂P ≤ (s * ε) ^ 2 * V := by
    rw [integral_sum_sq (Y := fun i ω => (H i - s / 3) * Z i ω) (Zi.comp (fun i y => (H i - s / 3) * y) fun i => by fun_prop) (fun i => (Z2 i).const_mul _) fun i => by rw [integral_const_mul, Z0, mul_zero]]
    simp only [mul_pow, integral_const_mul, Zm]
    rw [hV, cutVar, sum_div, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have : (H i - s / 3) ^ 2 ≤ (s * ε / 3) ^ 2 := by have := abs_le.1 (hε i); exact sq_le_sq' (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right this (ζ0 i)
    linarith
  have cross : -(s * ε * V / 2) ≤ ∫ ω, (∑ i, (H i - s / 3) * Z i ω) * blockStep μ (fun i => Z i ω) ∂P := by
    have q : √((s * ε) ^ 2 * V) * √(V / 4) = s * ε * V / 2 := by
      rw [← Real.sqrt_mul (by positivity), show (s * ε) ^ 2 * V * (V / 4) = (s * ε * V / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have k2 := integral_mul_le_sqrt dl.neg F (by simpa only [Pi.neg_apply, neg_sq] using dq) B
    simp only [Pi.neg_apply, neg_mul, integral_neg] at k2
    linarith
  -- the years outside
  let U : Finset T := univ.biUnion a
  have sU : ∀ g : T → ℝ, ∑ t ∈ U, g t = ∑ i, ∑ t ∈ a i, g t := fun g => sum_biUnion fun i _ j _ h => dj h
  have split : ∀ ω, (∑ t, h t * x t ω) * blockStep μ (fun i => Z i ω)
      = (s * ((∑ i, Z i ω) / 3 * blockStep μ fun i => Z i ω) + (∑ i, (H i - s / 3) * Z i ω) * blockStep μ fun i => Z i ω) + (∑ t ∈ Uᶜ, h t * x t ω) * blockStep μ (fun i => Z i ω) := fun ω => by
    rw [← sum_add_sum_compl U, sU]
    have : ∀ i, ∑ t ∈ a i, h t * x t ω = H i * Z i ω := fun i => (mul_div_cancel₀ _ (H0 i).ne').symm
    simp only [this, sub_mul, sum_sub_distrib, ← mul_sum]; ring
  have mU : MemLp (fun ω => ∑ t ∈ Uᶜ, h t * x t ω) 2 P := memLp_finsetSum _ fun t _ => hy2 t
  have ind : IndepFun (fun ω => ∑ t ∈ Uᶜ, h t * x t ω) (fun ω => blockStep μ fun i => Z i ω) P := by
    have q := (hi.indepFun_finset₀ Uᶜ U disjoint_compl_left mx).comp (φ := fun y : (Uᶜ : Finset T) → ℝ => ∑ t : (Uᶜ : Finset T), h t * y t) (ψ := fun y : U → ℝ => blockStep μ fun i => g (a i) U y) (by fun_prop)
      ((measurable_blockStep μ).comp (Measurable.of_eval fun i => mg (a i) U))
    refine q.congr (.of_forall fun ω => ?_) (.of_forall fun ω => ?_)
    · simp only [Function.comp]; exact sum_coe_sort Uᶜ fun t => h t * x t ω
    · simp only [Function.comp, Z]
      congr 1; ext i; exact eg _ _ (subset_biUnion_of_mem a (mem_univ i)) ω
  have z : ∫ ω, (∑ t ∈ Uᶜ, h t * x t ω) * blockStep μ (fun i => Z i ω) ∂P = 0 := by
    rw [ind.integral_fun_mul_eq_mul_integral mU.aestronglyMeasurable F.aestronglyMeasurable, integral_finsetSum _ fun t _ => (hy2 t).integrable one_le_two]
    simp [y0]
  have hZ : MemLp (fun ω => (∑ i, Z i ω) / 3) 2 P := by
    simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun t _ => Z2 t).const_mul (3 : ℝ)⁻¹
  have E : ∫ ω, (∑ t, h t * x t ω) * blockStep μ (fun i => Z i ω) ∂P
      = s * ∫ ω, (∑ i, Z i ω) / 3 * blockStep μ (fun i => Z i ω) ∂P + ∫ ω, (∑ i, (H i - s / 3) * Z i ω) * blockStep μ (fun i => Z i ω) ∂P := by
    have i1 : Integrable (fun ω => s * ((∑ i, Z i ω) / 3 * blockStep μ fun i => Z i ω)) P := (integrable_mul₂ hZ F).const_mul _
    have i2 := integrable_mul₂ dl F
    simp only [split]
    rw [integral_add (integrable_add₂ i1 i2) (integrable_mul₂ mU F), z, add_zero, integral_add i1 i2, integral_const_mul]
  change V / 6 - μ ^ 2 / 3 ≤ ∫ ω, (∑ i, Z i ω) / 3 * blockStep μ (fun i => Z i ω) ∂P at A1
  change -(V / 2) ≤ ∫ ω, (∑ i, Z i ω) / 3 * blockStep μ (fun i => Z i ω) ∂P at A2
  refine ⟨F, B, ?_, ?_⟩
  · change _ ≤ ∫ ω, (∑ t, h t * x t ω) * blockStep μ (fun i => Z i ω) ∂P
    rw [E]; linarith [mul_le_mul_of_nonneg_left A1 s0.le]
  · change _ ≤ ∫ ω, (∑ t, h t * x t ω) * blockStep μ (fun i => Z i ω) ∂P
    rw [E]; linarith [mul_le_mul_of_nonneg_left A2 s0.le]

variable {Q : Type*} [Fintype Q]

/-- **The guarded rate**: own experience `Σ hₜxₜ`, the years measured from the tariff and weighted by their volume shares `h`, less the steps of a list of cuts `B q` of some or all years into three blocks, with weights `a q`. -/
noncomputable def cutsGuard (h : T → ℝ) (B : Q → Fin 3 → Finset T) (a : Q → ℝ) (x : T → ℝ) : ℝ := ∑ t, h t * x t - ∑ q, a q * blockStep 0 fun i => blockMean h (B q i) x

omit [DecidableEq T] in
lemma cutsGuard_add {h : T → ℝ} (h1 : ∑ t, h t = 1) {B : Q → Fin 3 → Finset T} (H0 : ∀ q i, 0 < ∑ t ∈ B q i, h t) {a : Q → ℝ} (μ : ℝ) (z : T → ℝ) :
    cutsGuard h B a (fun t => μ + z t) - μ = ∑ t, h t * z t - ∑ q, a q * blockStep μ fun i => blockMean h (B q i) z := by
  have hT : 1 < Fintype.card (Fin 3) := by simp
  have m : ∑ t, h t * (μ + z t) = μ + ∑ t, h t * z t := by simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul]
  have k : ∀ q, (blockStep 0 fun i => blockMean h (B q i) fun t => μ + z t) = blockStep μ fun i => blockMean h (B q i) z := fun q => by
    have : ∀ i, (blockMean h (B q i) fun t => μ + z t) = μ + blockMean h (B q i) z := fun i => by
      simp only [blockMean, mul_add, sum_add_distrib, ← sum_mul]; rw [add_div, mul_div_cancel_left₀ _ (H0 q i).ne']
    have y : (0 : ℝ) + (∑ i, (μ + blockMean h (B q i) z)) / 3 = μ + (∑ i, blockMean h (B q i) z) / 3 := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    simp only [blockStep, this, yearVar_add _ hT, y]
  simp only [cutsGuard, m, k]; ring

omit [DecidableEq T] in
lemma measurable_cutsGuard (h : T → ℝ) (B : Q → Fin 3 → Finset T) (a : Q → ℝ) : Measurable (cutsGuard h B a) := by
  unfold cutsGuard
  exact (by fun_prop : Measurable fun x : T → ℝ => ∑ t, h t * x t).sub (Finset.measurable_fun_sum _ fun q _ => ((measurable_blockStep 0).comp (Measurable.of_eval fun i => by unfold blockMean; fun_prop)).const_mul _)

/-- **The guard without a known variance, for any volumes and any list of cuts.** Independent years at level `μ` from the tariff, any claims laws with a variance, `v` the variance of own experience `Σ hₜxₜ`; cut `q` has blocks within `ε q`
of equal volume, takes the share `s q` of the volume and has the weight `a q`. If `2(Σ a s)v + 4 Σ a s V ≤ 3v`, the mean error is at most that of any fixed credibility, chosen knowing `μ` and `v`, plus `v − Σ a s (1/3 − ε)V + (Σ a)(Σ a V)/4`.
Without that condition it is at most `v + Σ a s (1 + ε)V + (Σ a)(Σ a V)/4`, wherever the cohort is. -/
theorem cuts_unknown (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) {h : T → ℝ} (h1 : ∑ t, h t = 1)
    {B : Q → Fin 3 → Finset T} (dj : ∀ q, Pairwise fun i j => Disjoint (B q i) (B q j)) (H0 : ∀ q i, 0 < ∑ t ∈ B q i, h t) {s ε a : Q → ℝ} (hs : ∀ q, s q = ∑ i, ∑ t ∈ B q i, h t)
    (hε : ∀ q i, |3 * ∑ t ∈ B q i, h t - s q| ≤ ε q * s q) (a0 : ∀ q, 0 ≤ a q) {v : ℝ} (hv : v = ∑ t, h t ^ 2 * τ t) (v0 : 0 < v) (μ : ℝ) :
    (2 * (∑ q, a q * s q) * v + 4 * ∑ q, a q * s q * cutVar h τ (B q) ≤ 3 * v → ∀ c, ∫ ω, (cutsGuard h B a (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤
        (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 + (v - ∑ q, a q * s q * (1 / 3 - ε q) * cutVar h τ (B q) + (∑ q, a q) * (∑ q, a q * cutVar h τ (B q)) / 4)) ∧
      ∫ ω, (cutsGuard h B a (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ v + ∑ q, a q * s q * (1 + ε q) * cutVar h τ (B q) + (∑ q, a q) * (∑ q, a q * cutVar h τ (B q)) / 4 ∧
      Integrable (fun ω => (cutsGuard h B a (fun t => μ + x t ω) - μ) ^ 2) P := by
  let f : Q → Ω → ℝ := fun q ω => blockStep μ fun i => blockMean h (B q i) fun t => x t ω
  have K := fun q => block_facts hi h2 m0 m2 (dj q) (H0 q) (hs q) (hε q) μ
  have he : MemLp (fun ω => ∑ t, h t * x t ω) 2 P := memLp_finsetSum univ fun t _ => (h2 t).const_mul _
  have hF : MemLp (fun ω => ∑ q, a q * f q ω) 2 P := memLp_finsetSum univ fun q _ => (K q).1.const_mul _
  have ie : ∫ ω, (∑ t, h t * x t ω) ^ 2 ∂P = v := by
    rw [integral_sum_sq (Y := fun t ω => h t * x t ω) (hi.comp (fun t y => h t * y) fun t => by fun_prop) (fun t => (h2 t).const_mul _) fun t => by rw [integral_const_mul, m0, mul_zero], hv]
    simp only [mul_pow, integral_const_mul, m2]
  have iB : ∫ ω, (∑ q, a q * f q ω) ^ 2 ∂P ≤ (∑ q, a q) * (∑ q, a q * cutVar h τ (B q)) / 4 := by
    have : ∀ ω, (∑ q, a q * f q ω) ^ 2 ≤ (∑ q, a q) * ∑ q, a q * f q ω ^ 2 := fun ω =>
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun q _ => a0 q) (fun q _ => mul_nonneg (a0 q) (sq_nonneg _)) fun q _ => (by ring : _ = _).le
    have i := fun q => ((K q).1.integrable_sq).const_mul (a q)
    refine (integral_mono hF.integrable_sq ((integrable_finsetSum _ fun q _ => i q).const_mul _) this).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun q _ => i q, mul_div_assoc, sum_div]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (sum_nonneg fun q _ => a0 q)
    rw [integral_const_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (K q).2.1 (a0 q)
  set R := ∫ ω, (∑ t, h t * x t ω) * ∑ q, a q * f q ω ∂P with hR
  have iA : R = ∑ q, a q * ∫ ω, (∑ t, h t * x t ω) * f q ω ∂P := by
    have : ∀ ω, (∑ t, h t * x t ω) * ∑ q, a q * f q ω = ∑ q, a q * ((∑ t, h t * x t ω) * f q ω) := fun ω => by rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
    rw [hR]; simp only [this]
    rw [integral_finsetSum _ fun q _ => (integrable_mul₂ he (K q).1).const_mul _]
    simp only [integral_const_mul, f]
  set b := ∑ q, a q * s q with hb
  set W := ∑ q, a q * s q * cutVar h τ (B q) with hW
  set D := ∑ q, a q * s q * ε q * cutVar h τ (B q) with hD
  have R1 : W / 6 - b * μ ^ 2 / 3 ≤ R + D / 2 := by
    rw [iA, hW, hb, hD, sum_div, sum_mul, sum_div, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun q _ => by linarith [mul_le_mul_of_nonneg_left (K q).2.2.1 (a0 q)]
  have R2 : -(W / 2) ≤ R + D / 2 := by
    rw [iA, hW, hD, sum_div, sum_div, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_le_sum fun q _ => by linarith [mul_le_mul_of_nonneg_left (K q).2.2.2 (a0 q)]
  have g := fun ω => cutsGuard_add (a := a) h1 H0 μ fun t => x t ω
  have L : ∫ ω, (cutsGuard h B a (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ v - 2 * R + (∑ q, a q) * (∑ q, a q * cutVar h τ (B q)) / 4 := by
    have : ∀ ω, (cutsGuard h B a (fun t => μ + x t ω) - μ) ^ 2 = (∑ t, h t * x t ω) ^ 2 - 2 * ((∑ t, h t * x t ω) * ∑ q, a q * f q ω) + (∑ q, a q * f q ω) ^ 2 := fun ω => by rw [g]; ring
    simp only [this]
    have ief := integrable_mul₂ he hF
    rw [integral_add (integrable_sub₂ he.integrable_sq (ief.const_mul _)) hF.integrable_sq, integral_sub he.integrable_sq (ief.const_mul _), integral_const_mul, ie]
    linarith
  have e1 : ∑ q, a q * s q * (1 / 3 - ε q) * cutVar h τ (B q) = W / 3 - D := by rw [hW, hD, sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by ring
  have e2 : ∑ q, a q * s q * (1 + ε q) * cutVar h τ (B q) = W + D := by rw [hW, hD, ← sum_add_distrib]; exact sum_congr rfl fun q _ => by ring
  rw [e1, e2]
  refine ⟨fun hc c => ?_, by linarith, by simp only [g]; exact (he.sub hF).integrable_sq⟩
  have n := cuts_number v0 (sq_nonneg μ) R1 R2 hc
  have o : v * μ ^ 2 / (v + μ ^ 2) ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ((1 - c) * v - c * μ ^ 2)]
  linarith

/-- **A guarantee computed from the volumes alone.** Two sums per year `t` over the cuts that contain it, `1/(9H²)` with `H` the volume share of its block: if `2 Σ a s + 4 Σ a s/(9H²) ≤ 3` and `Σ (a s (1/3 − ε) − a Σa/4)/(9H²) ≥ p`
for every year, the mean error is at most that of any fixed credibility plus `(1 − p)v`, whatever the years' variances, the level and the claims laws. -/
theorem cuts_price (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) {h : T → ℝ} (h1 : ∑ t, h t = 1)
    {B : Q → Fin 3 → Finset T} (dj : ∀ q, Pairwise fun i j => Disjoint (B q i) (B q j)) (H0 : ∀ q i, 0 < ∑ t ∈ B q i, h t) {s ε a : Q → ℝ} (hs : ∀ q, s q = ∑ i, ∑ t ∈ B q i, h t)
    (hε : ∀ q i, |3 * ∑ t ∈ B q i, h t - s q| ≤ ε q * s q) (a0 : ∀ q, 0 ≤ a q) {v : ℝ} (hv : v = ∑ t, h t ^ 2 * τ t) (v0 : 0 < v) {p : ℝ}
    (hc : ∀ t, 2 * (∑ q, a q * s q) + 4 * ∑ q, ∑ i, (if t ∈ B q i then a q * s q / (9 * (∑ r ∈ B q i, h r) ^ 2) else 0) ≤ 3)
    (hp : ∀ t, p ≤ ∑ q, ∑ i, if t ∈ B q i then (a q * s q * (1 / 3 - ε q) - (∑ r, a r) * a q / 4) / (9 * (∑ r ∈ B q i, h r) ^ 2) else 0) (μ c : ℝ) :
    ∫ ω, (cutsGuard h B a (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 + (1 - p) * v := by
  have τ0 : ∀ t, 0 ≤ h t ^ 2 * τ t := fun t => mul_nonneg (sq_nonneg _) (m2 t ▸ integral_nonneg fun ω => sq_nonneg _)
  -- a weighted sum of the cuts' variances, year by year
  have S : ∀ w : Q → ℝ, ∑ q, w q * cutVar h τ (B q) = ∑ t, h t ^ 2 * τ t * ∑ q, ∑ i, if t ∈ B q i then w q / (9 * (∑ r ∈ B q i, h r) ^ 2) else 0 := fun w => by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm, cutVar, sum_div, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter, sum_div, sum_div, mul_sum]
    exact sum_congr rfl fun t _ => by have := (H0 q i).ne'; field_simp
  have G := (cuts_unknown hi h2 m0 m2 h1 dj H0 hs hε a0 hv v0 μ).1 ?_ c
  · have e : ∑ q, a q * s q * (1 / 3 - ε q) * cutVar h τ (B q) - (∑ q, a q) * (∑ q, a q * cutVar h τ (B q)) / 4 = ∑ q, (a q * s q * (1 / 3 - ε q) - (∑ r, a r) * a q / 4) * cutVar h τ (B q) := by
      rw [mul_sum, sum_div, ← sum_sub_distrib]; exact sum_congr rfl fun q _ => by ring
    have : p * v ≤ ∑ q, (a q * s q * (1 / 3 - ε q) - (∑ r, a r) * a q / 4) * cutVar h τ (B q) := by
      rw [S, hv, mul_sum]; exact sum_le_sum fun t _ => by linarith [mul_le_mul_of_nonneg_left (hp t) (τ0 t)]
    linarith
  · rw [S fun q => a q * s q, hv, mul_sum univ _ (2 * _), mul_sum univ _ (4 : ℝ), mul_sum univ _ (3 : ℝ), ← sum_add_distrib]
    exact sum_le_sum fun t _ => by linarith [mul_le_mul_of_nonneg_left (hc t) (τ0 t)]

/-- **One cut.** The years cut into three blocks, volume shares within `ε/3` of a third, a share `η` of the step: as `cuts_unknown` with one cut that leaves nothing out; `V` the variance of the blocks' plain mean. -/
theorem weighted_unknown (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) {h : T → ℝ} (h1 : ∑ t, h t = 1)
    {B : Fin 3 → Finset T} (dj : Pairwise fun i j => Disjoint (B i) (B j)) (cov : univ.biUnion B = univ) {ε : ℝ} (hε : ∀ i, |3 * ∑ t ∈ B i, h t - 1| ≤ ε) (e1 : ε < 1)
    {v : ℝ} (hv : v = ∑ t, h t ^ 2 * τ t) (v0 : 0 < v) {η : ℝ} (η0 : 0 ≤ η) (η1 : 2 * η ≤ (1 - ε) ^ 2) (μ c : ℝ) :
    ∫ ω, (cutsGuard h (fun _ : Unit => B) (fun _ => η) (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 + (v - η * (1 / 3 - ε - η / 4) * cutVar h τ B) := by
  have sB : ∀ g : T → ℝ, ∑ i, ∑ t ∈ B i, g t = ∑ t, g t := fun g => by rw [← sum_biUnion fun i _ j _ h => dj h, cov]
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have H : ∀ i, (1 - ε) / 3 ≤ ∑ t ∈ B i, h t := fun i => by linarith [(abs_le.1 (hε i)).1]
  have H0 : ∀ i, 0 < ∑ t ∈ B i, h t := fun i => (by linarith : 0 < (1 - ε) / 3).trans_le (H i)
  have τ0 : ∀ t, 0 ≤ h t ^ 2 * τ t := fun t => mul_nonneg (sq_nonneg _) (m2 t ▸ integral_nonneg fun ω => sq_nonneg _)
  have vV : (1 - ε) ^ 2 * cutVar h τ B ≤ v := by
    rw [hv, ← sB, cutVar, sum_div, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have a := div_nonneg (sum_nonneg fun t (_ : t ∈ B i) => τ0 t) (sq_nonneg (∑ t ∈ B i, h t))
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (H i) 2) a
    rw [mul_div_cancel₀ _ (pow_pos (H0 i) 2).ne'] at b
    linarith
  have V0 : 0 ≤ cutVar h τ B := div_nonneg (sum_nonneg fun i _ => div_nonneg (sum_nonneg fun t _ => τ0 t) (sq_nonneg _)) (by norm_num)
  have G := (cuts_unknown (Q := Unit) (s := fun _ => 1) (ε := fun _ => ε) (a := fun _ => η) hi h2 m0 m2 h1 (fun _ => dj) (fun _ => H0) (fun _ => by rw [sB, h1]) (fun _ i => by simpa using hε i) (fun _ => η0) hv v0 μ).1
  simp only [univ_unique, sum_singleton] at G
  have q : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have := G (by nlinarith [mul_le_mul_of_nonneg_right η1 V0, mul_le_mul_of_nonneg_right (η1.trans q) v0.le]) c
  linarith

end Blocks

/-- **The tariff may be fitted on other data.** A rule `G` on the years measured from a given tariff, with mean error at most `K + c²(distance)²` for every distance. With a random tariff `a` that is independent of the cohort's own years,
for instance the average of the other cohorts, its mean error is at most `K + c²` times the tariff's own mean error. -/
theorem fitted_tariff {T : Type*} [Finite T] {x : T → Ω → ℝ} (h2 : ∀ t, MemLp (x t) 2 P) {G : (T → ℝ) → ℝ} (mG : Measurable G) {K c : ℝ} (hi : ∀ b, Integrable (fun ω => (G (fun t => b + x t ω) - b) ^ 2) P)
    (hG : ∀ b, ∫ ω, (G (fun t => b + x t ω) - b) ^ 2 ∂P ≤ K + c ^ 2 * b ^ 2) (μ : ℝ) {a : Ω → ℝ} (ha : MemLp a 2 P) (hai : IndepFun a (fun ω t => x t ω) P) :
    Integrable (fun ω => (a ω + G (fun t => μ + x t ω - a ω) - μ) ^ 2) P ∧ ∫ ω, (a ω + G (fun t => μ + x t ω - a ω) - μ) ^ 2 ∂P ≤ K + c ^ 2 * ∫ ω, (μ - a ω) ^ 2 ∂P := by
  have ma := ha.aestronglyMeasurable.aemeasurable
  have mx : AEMeasurable (fun ω t => x t ω) P := AEMeasurable.of_eval fun t => (h2 t).aestronglyMeasurable.aemeasurable
  have := Measure.isProbabilityMeasure_map_iff ma |>.2 ‹_›
  have := Measure.isProbabilityMeasure_map_iff mx |>.2 ‹_›
  let F : ℝ × (T → ℝ) → ℝ := fun p => (G (fun t => (μ - p.1) + p.2 t) - (μ - p.1)) ^ 2
  have mF : Measurable F := ((mG.comp (Measurable.of_eval fun t => by fun_prop)).sub (by fun_prop)).pow_const 2
  have e : ∀ ω, (a ω + G (fun t => μ + x t ω - a ω) - μ) ^ 2 = F (a ω, fun t => x t ω) := fun ω => by
    simp only [F]; rw [show (fun t => μ + x t ω - a ω) = fun t => μ - a ω + x t ω from funext fun t => by ring]; ring
  have mp := (indepFun_iff_map_prod_eq_prod_map_map ma mx).1 hai
  have mb : ∀ b, AEStronglyMeasurable (fun y => F (b, y)) (P.map fun ω t => x t ω) := fun b => (mF.comp measurable_prodMk_left).aestronglyMeasurable
  have i3 : Integrable (fun b : ℝ => (μ - b) ^ 2) (P.map a) := (integrable_map_measure (by fun_prop) ma).2 ((memLp_const μ).sub ha).integrable_sq
  have dom : Integrable (fun b => K + c ^ 2 * (μ - b) ^ 2) (P.map a) := (integrable_const _).add (i3.const_mul _)
  have k : ∀ b, ∫ y, F (b, y) ∂(P.map fun ω t => x t ω) ≤ K + c ^ 2 * (μ - b) ^ 2 := fun b => by
    rw [integral_map (f := fun y => F (b, y)) mx (mb b)]; exact hG (μ - b)
  have F0 : ∀ p, 0 ≤ F p := fun p => sq_nonneg _
  have hF : Integrable F ((P.map a).prod (P.map fun ω t => x t ω)) := by
    refine (integrable_prod_iff mF.aestronglyMeasurable).2 ⟨.of_forall fun b => (integrable_map_measure (mb b) mx).2 (hi (μ - b)), ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (F0 _)]
    refine dom.mono' mF.aestronglyMeasurable.integral_prod_right' (.of_forall fun b => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => F0 _)]; exact k b
  simp only [e]
  refine ⟨(integrable_map_measure mF.aestronglyMeasurable (ma.prodMk mx)).1 (by rw [mp]; exact hF), ?_⟩
  have e1 : ∫ ω, F (a ω, fun t => x t ω) ∂P = ∫ b, ∫ y, F (b, y) ∂(P.map fun ω t => x t ω) ∂(P.map a) := by
    rw [← integral_prod _ hF, ← mp, integral_map (ma.prodMk mx) mF.aestronglyMeasurable]
  rw [e1]
  refine (integral_mono hF.integral_prod_left dom k).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (i3.const_mul _), integral_const_mul, integral_map (f := fun b => (μ - b) ^ 2) ma (by fun_prop)]
  simp

/-- Block `i` of `n` consecutive years, the first block starting in year `k`; the years run in a circle. -/
def cyc {N : ℕ} (n : ℕ) (k : ZMod N) (i : Fin 3) : Finset (ZMod N) := (range n).image fun r => k + ((i * n + r : ℕ) : ZMod N)

/-- **The guarded rate for the plain mean of the years**: the mean of the `N` years measured from the tariff, less a share `η` of the step averaged over the `N` ways to cut `3⌊N/3⌋` consecutive years into three equal blocks.
With three years it is `y − η·y·S/(S + y²)`. -/
noncomputable def freeGuard {N : ℕ} [NeZero N] (η : ℝ) : (ZMod N → ℝ) → ℝ := cutsGuard (fun _ => 1 / N) (cyc (N / 3)) fun _ : ZMod N => η / N

lemma card_inj {N n : ℕ} (h : 3 * n ≤ N) {i j : Fin 3} {r s : ℕ} (hr : r < n) (hs : s < n) {k : ZMod N}
    (e : k + ((i * n + r : ℕ) : ZMod N) = k + ((j * n + s : ℕ) : ZMod N)) : i = j ∧ r = s := by
  have e := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (add_left_cancel e)
  have hi : (i : ℕ) * n + r < N := by have := i.2; nlinarith
  have hj : (j : ℕ) * n + s < N := by have := j.2; nlinarith
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e
  have : (i : ℕ) = j := by
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  refine ⟨Fin.ext this, ?_⟩
  rw [this] at e; omega

lemma cyc_disjoint {N n : ℕ} (h : 3 * n ≤ N) (k : ZMod N) : Pairwise fun i j => Disjoint (cyc n k i) (cyc n k j) := fun i j hij => by
  refine disjoint_left.2 fun t hi hj => ?_
  simp only [cyc, mem_image, mem_range] at hi hj
  obtain ⟨r, hr, rfl⟩ := hi
  obtain ⟨s, hs, e⟩ := hj
  exact hij (card_inj h hs hr e).1.symm

/-- Every year is in equally many blocks. -/
lemma sum_cyc {N n : ℕ} [NeZero N] (h : 3 * n ≤ N) (i : Fin 3) (g : ZMod N → ℝ) : ∑ k, ∑ t ∈ cyc n k i, g t = n * ∑ t, g t := by
  have : ∀ k : ZMod N, ∑ t ∈ cyc n k i, g t = ∑ r ∈ range n, g (k + ((i * n + r : ℕ) : ZMod N)) := fun k => by
    rw [cyc, sum_image]
    intro r hr s hs e
    exact (card_inj h (mem_range.1 hr) (mem_range.1 hs) e).2
  simp only [this]
  rw [sum_comm]
  have e : ∀ r : ℕ, ∑ k, g (k + ((i * n + r : ℕ) : ZMod N)) = ∑ t, g t := fun r => Equiv.sum_comp (Equiv.addRight ((i * n + r : ℕ) : ZMod N)) g
  simp only [e, sum_const, card_range, nsmul_eq_mul]

lemma card_cyc {N n : ℕ} (h : 3 * n ≤ N) (k : ZMod N) (i : Fin 3) : (cyc n k i).card = n := by
  rw [cyc, card_image_of_injOn, card_range]
  intro r hr s hs e
  exact (card_inj h (mem_range.1 hr) (mem_range.1 hs) e).2

/-- **From three years on no variance need be known.** `N ≥ 3` independent years at level `μ` from a given tariff, any claims laws with a variance, `v = Στ/N²` the variance of their mean. The guarded rate with a share
`0 ≤ η ≤ 1/2` of the step, which sees only the years and the tariff, has mean error at most that of any fixed credibility, chosen knowing `μ` and `v`, plus `(1 − η/3 + η²N/(12⌊N/3⌋))v`; and at most
`1 + η + η²N/(12⌊N/3⌋)` times own experience's error `v`, wherever the cohort is. -/
theorem years_unknown {N : ℕ} [NeZero N] (hN : 3 ≤ N) {x : ZMod N → Ω → ℝ} {τ : ZMod N → ℝ} (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0)
    (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) {v : ℝ} (hv : v = (∑ t, τ t) / N ^ 2) (v0 : 0 < v) {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) (μ : ℝ) :
    (∀ c, ∫ ω, (freeGuard η (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 + (1 - η / 3 + η ^ 2 * N / (12 * (N / 3 : ℕ))) * v) ∧
      ∫ ω, (freeGuard η (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ (1 + η + η ^ 2 * N / (12 * (N / 3 : ℕ))) * v := by
  have n3 : 3 * (N / 3) ≤ N := by omega
  have n1 : (1 : ℝ) ≤ (N / 3 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N / 3)
  have r3 : 3 * ((N / 3 : ℕ) : ℝ) ≤ N := by exact_mod_cast n3
  unfold freeGuard
  set n := N / 3 with hn
  have n0 : (0 : ℝ) < n := by linarith
  have N0 : (0 : ℝ) < N := by linarith
  have cN : (Fintype.card (ZMod N) : ℝ) = N := by rw [ZMod.card]
  have sh : ∀ k i, ∑ _t ∈ cyc (N := N) n k i, 1 / (N : ℝ) = n / N := fun k i => by rw [sum_const, card_cyc n3, nsmul_eq_mul]; ring
  have sV : ∑ k, cutVar (fun _ => 1 / (N : ℝ)) τ (cyc n k) = N ^ 2 * v / (3 * n) := by
    simp only [cutVar, sh, ← mul_sum, ← sum_div]
    rw [sum_comm]
    simp only [sum_cyc n3, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hv]; field_simp; ring
  obtain ⟨G1, G2, -⟩ := cuts_unknown (h := fun _ => 1 / (N : ℝ)) (B := cyc n) (s := fun _ => 3 * n / N) (ε := fun _ => 0) (a := fun _ : ZMod N => η / N) hi h2 m0 m2 (by simp [N0.ne'])
    (cyc_disjoint n3) (fun k i => by rw [sh]; positivity) (fun k => by simp only [sh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring) (fun k i => by rw [sh]; simp [mul_div_assoc])
    (fun _ => by positivity) (v := v) (by rw [hv, ← mul_sum]; ring) v0 μ
  simp only [← mul_sum, sV, sum_const, card_univ, nsmul_eq_mul, cN] at G1 G2
  have q1 : η / N * (3 * n / N) * (N ^ 2 * v / (3 * n)) = η * v := by field_simp
  have q2 : N * (η / N) * (η / N * (N ^ 2 * v / (3 * n))) / 4 = η ^ 2 * N / (12 * n) * v := by field_simp; ring
  constructor
  · intro c
    have := G1 (by
      rw [q1]
      have : (N : ℝ) * (η / N * (3 * n / N)) ≤ η := by
        rw [show (N : ℝ) * (η / N * (3 * n / N)) = η * (3 * n / N) by field_simp]
        exact mul_le_of_le_one_right η0 ((div_le_one N0).2 r3)
      nlinarith [mul_le_mul_of_nonneg_right this v0.le, mul_le_mul_of_nonneg_right η1 v0.le]) c
    rw [q2] at this
    linarith [show η / N * (3 * n / N) * (1 / 3 - 0) * (N ^ 2 * v / (3 * n)) = η * v / 3 by rw [← q1]; ring]
  · rw [q2] at G2
    linarith [show η / N * (3 * n / N) * (1 + 0) * (N ^ 2 * v / (3 * n)) = η * v by rw [← q1]; ring]

/-- At `η = 1/2` the constant is at most `15/16`, and `43/48` when the number of years is divisible by three. -/
lemma yearsConst_le {N : ℕ} (hN : 3 ≤ N) : (1 - 1 / 2 / 3 + (1 / 2) ^ 2 * N / (12 * (N / 3 : ℕ)) : ℝ) ≤ 15 / 16 ∧ (3 ∣ N → (1 - 1 / 2 / 3 + (1 / 2) ^ 2 * N / (12 * (N / 3 : ℕ)) : ℝ) = 43 / 48) := by
  have n1 : (1 : ℝ) ≤ (N / 3 : ℕ) := by exact_mod_cast (by omega : 1 ≤ N / 3)
  refine ⟨?_, fun h => ?_⟩
  · have n5 : (N : ℝ) ≤ 5 * (N / 3 : ℕ) := by exact_mod_cast (by omega : N ≤ 5 * (N / 3))
    have : (1 / 2 : ℝ) ^ 2 * N / (12 * (N / 3 : ℕ)) ≤ 5 / 48 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · have e : (N : ℝ) = 3 * (N / 3 : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' h).symm
    have : (1 / 2 : ℝ) ^ 2 * N / (12 * (N / 3 : ℕ)) = 1 / 16 := by rw [div_eq_iff (by positivity)]; linarith
    rw [this]; norm_num

end Credibility.KPrice
