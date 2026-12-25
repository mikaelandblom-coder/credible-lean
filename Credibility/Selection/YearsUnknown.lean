import Credibility.Selection.YearsGuard
import Credibility.Selection.ScoreOwn
import Credibility.Selection.AnyLaw
/-!
# A guard that does not know the noise variance (Findings 183, 188, 189)

Finding 176's rule needs the variance `v` of the cohort's own mean. Without it:
* `two_years_never`: with two years no rule has a smaller guaranteed price than own experience, whatever it does with the two numbers.
* `threeGap_nonneg`, `three_step_ge`, `block_facts`: with three independent years, or three blocks of years, the step `m·S/(S + m²)`, `S` the variance estimate from the three means and `m` their mean, follows the noise: the mean of noise times step is at least `(v − 2μ²)/6` for every claims law and level `μ`.
* `years_unknown`: so own experience less a share `η ≤ 1/2` of that step, averaged over the ways to cut the years into three blocks, has a price of at most `(1 − η/3 + η²N/(12⌊N/3⌋))v`, at `η = 1/2` `15/16·v` or less, for every number of years from three on, every level and every claims law
  with a variance; the years' variances may differ.
* `years_unknown_fitted`: the same towards a random tariff independent of the cohort's own years, such as the average of the other cohorts.
* `weighted_unknown`: the volume-weighted mean (Finding 189), if the years can be cut into three blocks of nearly equal volume.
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

/-- `m` the level in own standard errors, `A` the mean of noise times step, `η` the share of the step that is taken: the two bounds on `A` give the same constant as long as `η ≤ 1/2`. -/
lemma three_number {m A η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) (h1 : 1 / 6 - m ^ 2 / 3 ≤ A) (h2 : -(1 / 2) ≤ A) : -(2 * η) * A ≤ 1 - η / 3 - 1 / (1 + m ^ 2) := by
  have h : 0 < 1 + m ^ 2 := by positivity
  have u0 := sq_nonneg m
  have k1 := mul_le_mul_of_nonneg_left h1 η0
  have k2 := mul_le_mul_of_nonneg_left h2 η0
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h]
  rcases le_total (m ^ 2) 2 with a | a
  · nlinarith [mul_le_mul_of_nonneg_right k1 h.le, mul_nonneg u0 (sub_nonneg.2 a), mul_nonneg (mul_nonneg u0 h.le) (sub_nonneg.2 η1)]
  · nlinarith [mul_le_mul_of_nonneg_right k2 h.le, mul_nonneg (sub_nonneg.2 η1) h.le]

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

/-- The step from three blocks of `n` years each, `z` the block means. -/
noncomputable def blockStep (μ : ℝ) (z : Fin 3 → ℝ) : ℝ := step (yearVar z) (μ + (∑ i, z i) / 3)

lemma measurable_blockStep (μ : ℝ) : Measurable (blockStep μ) := by unfold blockStep step yearVar; fun_prop

/-- Years outside the three blocks do not correlate with the step. -/
lemma block_facts (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) {a : Fin 3 → Finset T}
    (dj : Pairwise fun i j => Disjoint (a i) (a j)) {n : ℝ} (n0 : 0 < n) {V : ℝ} (hV : V = (∑ i, ∑ t ∈ a i, τ t) / (9 * n ^ 2)) (μ : ℝ) :
    MemLp (fun ω => blockStep μ fun i => (∑ t ∈ a i, x t ω) / n) 2 P ∧ ∫ ω, blockStep μ (fun i => (∑ t ∈ a i, x t ω) / n) ^ 2 ∂P ≤ V / 4 ∧
      3 * n * (V / 6 - μ ^ 2 / 3) ≤ ∫ ω, (∑ t, x t ω) * blockStep μ (fun i => (∑ t ∈ a i, x t ω) / n) ∂P ∧
      3 * n * -(V / 2) ≤ ∫ ω, (∑ t, x t ω) * blockStep μ (fun i => (∑ t ∈ a i, x t ω) / n) ∂P := by
  classical
  let Z : Fin 3 → Ω → ℝ := fun i ω => (∑ t ∈ a i, x t ω) / n
  have Z2 : ∀ i, MemLp (Z i) 2 P := fun i => by
    simpa only [Z, div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum (a i) fun t _ => h2 t).const_mul n⁻¹
  have mx := fun t => (h2 t).aestronglyMeasurable.aemeasurable
  -- a function of the years in `B` that are in `A`
  let g (A B : Finset T) (y : B → ℝ) : ℝ := (∑ t : B, if (t : T) ∈ A then y t else 0) / n
  have mg : ∀ A B, Measurable (g A B) := fun A B =>
    (Finset.measurable_fun_sum _ fun t _ => by by_cases h : (t : T) ∈ A <;> simp only [h, ite_true, ite_false] <;> fun_prop).div_const _
  have eg : ∀ A B : Finset T, A ⊆ B → ∀ ω, g A B (fun t => x t ω) = (∑ t ∈ A, x t ω) / n := fun A B h ω => by
    simp only [g]
    rw [sum_coe_sort B fun t => if t ∈ A then x t ω else 0, ← sum_filter]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext t; simp only [mem_filter]; exact ⟨fun h => h.2, fun k => ⟨h k, k⟩⟩
  have Zi : iIndepFun Z P := by
    refine iIndepFun_fin_three (fun i => (Z2 i).aestronglyMeasurable.aemeasurable) ?_ ?_
    · have h := (hi.indepFun_finset₀ (a 0) (a 1 ∪ a 2) (disjoint_union_right.2 ⟨dj (by decide), dj (by decide)⟩) mx).comp (mg (a 0) (a 0)) ((mg (a 1) (a 1 ∪ a 2)).prodMk (mg (a 2) (a 1 ∪ a 2)))
      exact h.congr (.of_forall fun ω => eg _ _ subset_rfl ω) (.of_forall fun ω => Prod.ext (eg _ _ subset_union_left ω) (eg _ _ subset_union_right ω))
    · have h := (hi.indepFun_finset₀ (a 1) (a 2) (dj (by decide)) mx).comp (mg (a 1) (a 1)) (mg (a 2) (a 2))
      exact h.congr (.of_forall fun ω => eg _ _ subset_rfl ω) (.of_forall fun ω => eg _ _ subset_rfl ω)
  have Z0 : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i => by
    simp only [Z]
    rw [integral_div, integral_finsetSum _ fun t _ => (h2 t).integrable one_le_two]; simp [m0]
  have Zm : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = (∑ t ∈ a i, τ t) / n ^ 2 := fun i => by
    simp only [Z, div_pow]
    rw [integral_div]
    congr 1
    have := integral_sum_sq (Y := fun t : a i => x t) (hi.precomp Subtype.val_injective) (fun t => h2 t) fun t => m0 t
    have k : ∀ ω, ∑ t : a i, x t ω = ∑ t ∈ a i, x t ω := fun ω => sum_coe_sort (a i) fun t => x t ω
    simp only [k, m2] at this
    rw [this, sum_coe_sort (a i) τ]
  have hV' : V = (∑ i, (∑ t ∈ a i, τ t) / n ^ 2) / 9 := by rw [hV, ← sum_div]; field_simp
  obtain ⟨F, B, A1, A2⟩ := three_facts Zi Z2 Z0 Zm hV' μ
  change MemLp (fun ω => blockStep μ fun i => Z i ω) 2 P at F
  -- the years outside
  let U : Finset T := univ.biUnion a
  have sU : ∀ g : T → ℝ, ∑ t ∈ U, g t = ∑ i, ∑ t ∈ a i, g t := fun g => sum_biUnion fun i _ j _ h => dj h
  have split : ∀ ω, (∑ t, x t ω) * blockStep μ (fun i => Z i ω)
      = 3 * n * ((∑ i, Z i ω) / 3 * blockStep μ fun i => Z i ω) + (∑ t ∈ Uᶜ, x t ω) * blockStep μ (fun i => Z i ω) := fun ω => by
    rw [← sum_add_sum_compl U, sU]
    have : ∑ i, ∑ t ∈ a i, x t ω = 3 * n * ((∑ i, Z i ω) / 3) := by simp only [Z, ← sum_div]; field_simp
    rw [this]; ring
  have mU : MemLp (fun ω => ∑ t ∈ Uᶜ, x t ω) 2 P := memLp_finsetSum _ fun t _ => h2 t
  have ind : IndepFun (fun ω => ∑ t ∈ Uᶜ, x t ω) (fun ω => blockStep μ fun i => Z i ω) P := by
    have h := (hi.indepFun_finset₀ Uᶜ U disjoint_compl_left mx).comp (φ := fun y : (Uᶜ : Finset T) → ℝ => ∑ t, y t) (ψ := fun y : U → ℝ => blockStep μ fun i => g (a i) U y) (by fun_prop)
      ((measurable_blockStep μ).comp (Measurable.of_eval fun i => mg (a i) U))
    refine h.congr (.of_forall fun ω => ?_) (.of_forall fun ω => ?_)
    · simp only [Function.comp]; exact sum_coe_sort Uᶜ fun t => x t ω
    · simp only [Function.comp, Z]
      congr 1; ext i; exact eg _ _ (subset_biUnion_of_mem a (mem_univ i)) ω
  have z : ∫ ω, (∑ t ∈ Uᶜ, x t ω) * blockStep μ (fun i => Z i ω) ∂P = 0 := by
    rw [ind.integral_fun_mul_eq_mul_integral mU.aestronglyMeasurable F.aestronglyMeasurable, integral_finsetSum _ fun t _ => (h2 t).integrable one_le_two]
    simp [m0]
  have hZ : MemLp (fun ω => (∑ i, Z i ω) / 3) 2 P := by
    simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun t _ => Z2 t).const_mul (3 : ℝ)⁻¹
  have E : ∫ ω, (∑ t, x t ω) * blockStep μ (fun i => Z i ω) ∂P = 3 * n * ∫ ω, (∑ i, Z i ω) / 3 * blockStep μ (fun i => Z i ω) ∂P := by
    simp only [split]
    rw [integral_add ((integrable_mul₂ hZ F).const_mul _) (integrable_mul₂ mU F), z, add_zero, integral_const_mul]
  refine ⟨F, B, ?_, ?_⟩
  · change _ ≤ ∫ ω, (∑ t, x t ω) * blockStep μ (fun i => Z i ω) ∂P
    rw [E]; exact mul_le_mul_of_nonneg_left A1 (by positivity)
  · change _ ≤ ∫ ω, (∑ t, x t ω) * blockStep μ (fun i => Z i ω) ∂P
    rw [E]; exact mul_le_mul_of_nonneg_left A2 (by positivity)

end Blocks

/-- Block `i` of `n` consecutive years, the first block starting in year `k`; the years run in a circle. -/
def cyc {N : ℕ} (n : ℕ) (k : ZMod N) (i : Fin 3) : Finset (ZMod N) := (range n).image fun r => k + ((i * n + r : ℕ) : ZMod N)

/-- **The guarded rate without a known variance**: `y` the mean of the `N` years measured from the tariff, less a share `η` of the step `m·S/(S + m²)` averaged over the `N` ways to cut `3⌊N/3⌋` consecutive years into three equal blocks;
`m` is the mean of the three block means and `S` its usual variance estimate. With three years it is `y − η·y·S/(S + y²)`. -/
noncomputable def freeGuard {N : ℕ} [NeZero N] (η : ℝ) (x : ZMod N → ℝ) : ℝ :=
  (∑ t, x t) / N - η * ((∑ k, blockStep 0 fun i => (∑ t ∈ cyc (N / 3) k i, x t) / (N / 3 : ℕ)) / N)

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

/-- **From three years on no variance need be known.** `N ≥ 3` independent years at level `μ` from a given tariff, any claims laws with a variance, `v = Στ/N²` the variance of their mean. The guarded rate with a share
`0 ≤ η ≤ 1/2` of the step, which sees only the years and the tariff, has mean error at most that of any fixed credibility, chosen knowing `μ` and `v`, plus `(1 − η/3 + η²N/(12⌊N/3⌋))v`; and at most
`1 + η + η²N/(12⌊N/3⌋)` times own experience's error `v`, wherever the cohort is. -/
theorem years_unknown {N : ℕ} [NeZero N] (hN : 3 ≤ N) {x : ZMod N → Ω → ℝ} {τ : ZMod N → ℝ} (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0)
    (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) {v : ℝ} (hv : v = (∑ t, τ t) / N ^ 2) (v0 : 0 < v) {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) (μ : ℝ) :
    (∀ c, ∫ ω, (freeGuard η (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 + (1 - η / 3 + η ^ 2 * N / (12 * (N / 3 : ℕ))) * v) ∧
      ∫ ω, (freeGuard η (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ (1 + η + η ^ 2 * N / (12 * (N / 3 : ℕ))) * v := by
  set n := N / 3 with hn
  have n1 : 1 ≤ n := by omega
  have n3 : 3 * n ≤ N := by omega
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have r3 : 3 * (n : ℝ) ≤ N := by exact_mod_cast n3
  have n0 : (0 : ℝ) < n := by linarith
  have N0 : (0 : ℝ) < N := by linarith
  have cN : (Fintype.card (ZMod N) : ℝ) = N := by rw [ZMod.card]
  let V : ZMod N → ℝ := fun k => (∑ i, ∑ t ∈ cyc n k i, τ t) / (9 * (n : ℝ) ^ 2)
  let f : ZMod N → Ω → ℝ := fun k ω => blockStep μ fun i => (∑ t ∈ cyc n k i, x t ω) / n
  have B := fun k => block_facts hi h2 m0 m2 (cyc_disjoint n3 k) n0 (V := V k) rfl μ
  have τ0 : ∀ t, 0 ≤ τ t := fun t => m2 t ▸ integral_nonneg fun ω => sq_nonneg _
  have V0 : ∀ k, 0 ≤ V k := fun k => div_nonneg (sum_nonneg fun i _ => sum_nonneg fun t _ => τ0 t) (by positivity)
  have sτ : ∑ t, τ t = N ^ 2 * v := by rw [hv]; field_simp
  have sV : ∑ k, V k = N ^ 2 * v / (3 * n) := by
    simp only [V]
    rw [← sum_div, sum_comm]
    simp only [sum_cyc n3, sτ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; norm_num
  have F2 : ∀ k, MemLp (f k) 2 P := fun k => (B k).1
  have he : MemLp (fun ω => ∑ t, x t ω) 2 P := memLp_finsetSum univ fun t _ => h2 t
  have hF : MemLp (fun ω => ∑ k, f k ω) 2 P := memLp_finsetSum univ fun k _ => F2 k
  have ie : ∫ ω, (∑ t, x t ω) ^ 2 ∂P = N ^ 2 * v := by rw [integral_sum_sq hi h2 m0]; simp only [m2, sτ]
  have iB : ∫ ω, (∑ k, f k ω) ^ 2 ∂P ≤ N ^ 2 * (N / (12 * n) * v) := by
    have : ∀ ω, (∑ k, f k ω) ^ 2 ≤ N * ∑ k, f k ω ^ 2 := fun ω => by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod N))) (f := fun k => f k ω)
      rwa [card_univ, cN] at this
    refine (integral_mono hF.integrable_sq ((integrable_finsetSum _ fun k _ => (F2 k).integrable_sq).const_mul _) this).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (F2 k).integrable_sq]
    have a : ∑ k, ∫ ω, f k ω ^ 2 ∂P ≤ N ^ 2 * v / (3 * n) / 4 := by
      rw [← sV, sum_div]; exact sum_le_sum fun k _ => (B k).2.1
    exact (mul_le_mul_of_nonneg_left a N0.le).trans_eq (by field_simp; norm_num)
  have iA : ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P = ∑ k, ∫ ω, (∑ t, x t ω) * f k ω ∂P := by
    simp only [mul_sum]
    rw [integral_finsetSum _ fun k _ => integrable_mul₂ he (F2 k)]
  have A2 : -(1 / 2) * (N ^ 2 * v) ≤ ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P := by
    rw [iA]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun k _ => (B k).2.2.2)
    rw [← mul_sum, sum_neg_distrib, ← sum_div, sV]; field_simp
  have A1 : N ^ 2 * (v / 6 - μ ^ 2 / 3) ≤ ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P := by
    rw [iA]
    refine le_trans ?_ (sum_le_sum fun k _ => (B k).2.2.1)
    rw [← mul_sum, sum_sub_distrib, ← sum_div, sV, sum_const, card_univ, nsmul_eq_mul, cN]
    have e : 3 * (n : ℝ) * (N ^ 2 * v / (3 * n) / 6 - N * (μ ^ 2 / 3)) = N ^ 2 * (v / 6) - 3 * n * (N * (μ ^ 2 / 3)) := by field_simp
    rw [e]
    linarith [mul_le_mul_of_nonneg_right r3 (show 0 ≤ (N : ℝ) * (μ ^ 2 / 3) by positivity)]
  -- the loss
  have hT : 1 < Fintype.card (Fin 3) := by simp
  have g : ∀ ω, freeGuard η (fun t => μ + x t ω) - μ = (∑ t, x t ω) / N - η * ((∑ k, f k ω) / N) := fun ω => by
    have m : (∑ t : ZMod N, (μ + x t ω)) / N = μ + (∑ t, x t ω) / N := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, cN]; field_simp
    have b : ∀ k, (blockStep 0 fun i => (∑ t ∈ cyc n k i, (μ + x t ω)) / (n : ℝ)) = f k ω := fun k => by
      have : ∀ i, (∑ t ∈ cyc n k i, (μ + x t ω)) / (n : ℝ) = μ + (∑ t ∈ cyc n k i, x t ω) / n := fun i => by
        have c : (cyc n k i).card = n := by
          rw [cyc, card_image_of_injOn, card_range]
          intro r hr s hs e
          exact (card_inj n3 (mem_range.1 hr) (mem_range.1 hs) e).2
        rw [sum_add_distrib, sum_const, c, nsmul_eq_mul]; field_simp
      have q : (0 : ℝ) + (∑ i, (μ + (∑ t ∈ cyc n k i, x t ω) / (n : ℝ))) / 3 = μ + (∑ i, (∑ t ∈ cyc n k i, x t ω) / (n : ℝ)) / 3 := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      rw [show (fun i => (∑ t ∈ cyc n k i, (μ + x t ω)) / (n : ℝ)) = fun i => μ + (∑ t ∈ cyc n k i, x t ω) / n from funext this]
      simp only [f, blockStep, yearVar_add _ hT, q]
    rw [freeGuard, m, ← hn]
    simp only [b]; ring
  have E : ∫ ω, (freeGuard η (fun t => μ + x t ω) - μ) ^ 2 ∂P
      = (N ^ 2 * v - 2 * η * ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P + η ^ 2 * ∫ ω, (∑ k, f k ω) ^ 2 ∂P) / N ^ 2 := by
    have : ∀ ω, (freeGuard η (fun t => μ + x t ω) - μ) ^ 2
        = ((∑ t, x t ω) ^ 2 - 2 * η * ((∑ t, x t ω) * ∑ k, f k ω) + η ^ 2 * (∑ k, f k ω) ^ 2) / N ^ 2 := fun ω => by rw [g]; field_simp; ring
    simp only [this]
    have ief := integrable_mul₂ he hF
    rw [integral_div, integral_add (integrable_sub₂ he.integrable_sq (ief.const_mul _)) (hF.integrable_sq.const_mul _), integral_sub he.integrable_sq (ief.const_mul _),
      integral_const_mul, integral_const_mul, ie]
  set A := (∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P) / N ^ 2 with hA
  have NN : (0 : ℝ) < N ^ 2 := by positivity
  have r0 := Real.sqrt_pos.2 v0
  have rr := Real.sq_sqrt v0.le
  set m := |μ| / √v with hm
  have em : |μ| = m * √v := by rw [hm]; field_simp
  have em2 : μ ^ 2 = m ^ 2 * v := by rw [← sq_abs, em, mul_pow, rr]
  have A1' : v / 6 - μ ^ 2 / 3 ≤ A := by rw [hA, le_div_iff₀ NN]; linarith
  have A2' : -(1 / 2) * v ≤ A := by rw [hA, le_div_iff₀ NN]; linarith
  have g := three_number (m := m) (A := A / v) η0 η1 (by rw [le_div_iff₀ v0]; rw [em2] at A1'; linarith) (by rw [le_div_iff₀ v0]; exact A2')
  have g' := mul_le_mul_of_nonneg_right g v0.le
  have eA : A / v * v = A := div_mul_cancel₀ _ v0.ne'
  have L : (∫ ω, (freeGuard η (fun t => μ + x t ω) - μ) ^ 2 ∂P) ≤ v - 2 * η * A + η ^ 2 * N / (12 * n) * v := by
    rw [E, hA, div_le_iff₀ NN]
    have : (v - 2 * η * ((∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P) / N ^ 2) + η ^ 2 * N / (12 * n) * v) * (N : ℝ) ^ 2
        = N ^ 2 * v - 2 * η * ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P + η ^ 2 * (N ^ 2 * (N / (12 * n) * v)) := by field_simp
    rw [this]; linarith [mul_le_mul_of_nonneg_left iB (sq_nonneg η)]
  refine ⟨fun c => ?_, by linarith [mul_le_mul_of_nonneg_left A2' η0]⟩
  have best : v - 1 / (1 + m ^ 2) * v ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 := by
    rw [em2, ← sub_nonneg]
    have : (1 - c) ^ 2 * v + c ^ 2 * (m ^ 2 * v) - (v - 1 / (1 + m ^ 2) * v) = v * (c * (1 + m ^ 2) - 1) ^ 2 / (1 + m ^ 2) := by field_simp; ring
    rw [this]; positivity
  have e3 : -(2 * η) * (A / v) * v = -(2 * η) * A := by rw [mul_assoc, eA]
  rw [e3] at g'
  linarith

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

lemma measurable_freeGuard {N : ℕ} [NeZero N] (η : ℝ) : Measurable (freeGuard (N := N) η) := by
  unfold freeGuard
  refine (by fun_prop : Measurable fun x : ZMod N → ℝ => (∑ t, x t) / N).sub (((Finset.measurable_fun_sum _ fun k _ => ?_).div_const _).const_mul _)
  exact (measurable_blockStep 0).comp (Measurable.of_eval fun i => by fun_prop)

/-- **The tariff may be fitted on other data**: `a` is any random tariff that is independent of the cohort's own years, for instance the average of the other cohorts. The guarded rate has mean error at most that of any fixed
credibility `1 − c` towards the same tariff plus the same share of own experience's error. -/
theorem years_unknown_fitted {N : ℕ} [NeZero N] (hN : 3 ≤ N) {x : ZMod N → Ω → ℝ} {τ : ZMod N → ℝ} (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0)
    (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) {v : ℝ} (hv : v = (∑ t, τ t) / N ^ 2) (v0 : 0 < v) {η : ℝ} (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) (μ c : ℝ) {a : Ω → ℝ} (ha : MemLp a 2 P) (hai : IndepFun a (fun ω t => x t ω) P) :
    ∫ ω, (a ω + freeGuard η (fun t => μ + x t ω - a ω) - μ) ^ 2 ∂P ≤ (1 - c) ^ 2 * v + c ^ 2 * ∫ ω, (μ - a ω) ^ 2 ∂P + (1 - η / 3 + η ^ 2 * N / (12 * (N / 3 : ℕ))) * v := by
  have ma := ha.aestronglyMeasurable.aemeasurable
  have mx : AEMeasurable (fun ω t => x t ω) P := AEMeasurable.of_eval fun t => (h2 t).aestronglyMeasurable.aemeasurable
  have := Measure.isProbabilityMeasure_map_iff ma |>.2 ‹_›
  have := Measure.isProbabilityMeasure_map_iff mx |>.2 ‹_›
  let G : ℝ × (ZMod N → ℝ) → ℝ := fun p => (freeGuard η (fun t => (μ - p.1) + p.2 t) - (μ - p.1)) ^ 2
  have mG : Measurable G := (((measurable_freeGuard η).comp (Measurable.of_eval fun t => by fun_prop)).sub (by fun_prop)).pow_const 2
  have e : ∀ ω, (a ω + freeGuard η (fun t => μ + x t ω - a ω) - μ) ^ 2 = G (a ω, fun t => x t ω) := fun ω => by
    simp only [G]; rw [show (fun t => μ + x t ω - a ω) = fun t => μ - a ω + x t ω from funext fun t => by ring]; ring
  have i2 : Integrable (fun ω => (μ - a ω) ^ 2) P := ((memLp_const μ).sub ha).integrable_sq
  have C0 : (0 : ℝ) ≤ 1 - η / 3 + η ^ 2 * N / (12 * (N / 3 : ℕ)) := add_nonneg (by linarith) (by positivity)
  have R0 : 0 ≤ (1 - c) ^ 2 * v + c ^ 2 * ∫ ω, (μ - a ω) ^ 2 ∂P + (1 - η / 3 + η ^ 2 * N / (12 * (N / 3 : ℕ))) * v :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _))) (mul_nonneg C0 v0.le)
  simp only [e]
  by_cases hG : Integrable (fun ω => G (a ω, fun t => x t ω)) P
  swap
  · rwa [integral_undef hG]
  have mp := (indepFun_iff_map_prod_eq_prod_map_map ma mx).1 hai
  have hG' : Integrable G ((P.map a).prod (P.map fun ω t => x t ω)) := by
    rw [← mp]; exact (integrable_map_measure mG.aestronglyMeasurable (ma.prodMk mx)).2 hG
  have i3 : Integrable (fun b : ℝ => (μ - b) ^ 2) (P.map a) := (integrable_map_measure (by fun_prop) ma).2 i2
  have e1 : ∫ ω, G (a ω, fun t => x t ω) ∂P = ∫ b, ∫ y, G (b, y) ∂(P.map fun ω t => x t ω) ∂(P.map a) := by
    rw [← integral_prod _ hG', ← mp, integral_map (ma.prodMk mx) mG.aestronglyMeasurable]
  rw [e1]
  have k : ∀ b, ∫ y, G (b, y) ∂(P.map fun ω t => x t ω) ≤ c ^ 2 * (μ - b) ^ 2 + ((1 - c) ^ 2 * v + (1 - η / 3 + η ^ 2 * N / (12 * (N / 3 : ℕ))) * v) := fun b => by
    rw [integral_map (f := fun y => G (b, y)) mx (mG.comp measurable_prodMk_left).aestronglyMeasurable]
    have := (years_unknown hN hi h2 m0 m2 hv v0 η0 η1 (μ - b)).1 c
    simp only [G]; linarith
  refine (integral_mono hG'.integral_prod_left ((i3.const_mul _).add (integrable_const _)) k).trans (le_of_eq ?_)
  rw [integral_add' (i3.const_mul _) (integrable_const _), integral_const_mul, integral_map ma (by fun_prop)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The volume-weighted guard: own experience `Σ hₖzₖ` of three blocks of years with volume shares `h`, less a share `η` of the step from the three block means. -/
noncomputable def weightedGuard (η : ℝ) (h z : Fin 3 → ℝ) : ℝ := ∑ k, h k * z k - η * step (yearVar z) ((∑ k, z k) / 3)

/-- `a` the price's own part `v`, `V` the variance of the plain mean of the blocks, `u = μ²`: the two bounds on `A` give the same constant if `η ≤ (1 − ε)²/2`. -/
lemma weighted_number {v V u A η ε : ℝ} (V0 : 0 < V) (u0 : 0 ≤ u) (e0 : 0 ≤ ε) (e1 : ε < 1) (hv : (1 - ε) ^ 2 * V ≤ v) (η0 : 0 ≤ η) (η1 : 2 * η ≤ (1 - ε) ^ 2)
    (h1 : V / 6 - u / 3 ≤ A) (h2 : -(V / 2) ≤ A) : -(2 * η) * A ≤ v * u / (v + u) - η * V / 3 := by
  have q0 : 0 < (1 - ε) ^ 2 := by have : 0 < 1 - ε := by linarith
                                  positivity
  have v0 : 0 < v := (mul_pos q0 V0).trans_le hv
  have k1 := mul_le_mul_of_nonneg_left h1 η0
  have k2 := mul_le_mul_of_nonneg_left h2 η0
  have w : 2 * η * V ≤ v := (mul_le_mul_of_nonneg_right η1 V0.le).trans hv
  have q1 : 2 * η ≤ 1 := η1.trans (by nlinarith)
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  rcases le_total u (2 * V) with a | a
  · have : -(2 * η) * A + η * V / 3 ≤ 2 * η * u / 3 := by linarith
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    nlinarith [mul_nonneg (mul_nonneg η0 u0) (sub_nonneg.2 a), mul_nonneg u0 (sub_nonneg.2 w), mul_nonneg (mul_nonneg u0 v0.le) (sub_nonneg.2 q1)]
  · have : -(2 * η) * A + η * V / 3 ≤ 4 * η * V / 3 := by linarith
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    nlinarith [mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 w), mul_nonneg u0 (sub_nonneg.2 w), mul_nonneg v0.le (sub_nonneg.2 a), mul_nonneg (mul_nonneg u0 v0.le) (sub_nonneg.2 q1), mul_nonneg (mul_nonneg V0.le v0.le) (sub_nonneg.2 q1)]

/-- **The volume-weighted mean.** Three independent blocks of years, `x k` the noise of block `k`'s volume-weighted mean, any laws with a variance, shares `h k` of the volume within `ε/3` of a third;
`v` the variance of own experience `Σ hₖ(μ + xₖ)`. With `0 ≤ η ≤ (1 − ε)²/2` the mean error is at most that of any fixed credibility, chosen knowing `μ` and `v`, plus `v − η(1/3 − ε − η/4)V`, `V` the variance of the blocks' plain mean,
which lies between `v/(1 + ε)²` and `v/(1 − ε)²`; and at most `v + η(1 + ε + η/4)V`. -/
theorem weighted_unknown {x : Fin 3 → Ω → ℝ} {τ h : Fin 3 → ℝ} (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0)
    (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) (h1 : ∑ k, h k = 1) {ε : ℝ} (hε : ∀ k, |3 * h k - 1| ≤ ε) (e1 : ε < 1) {v V : ℝ} (hv : v = ∑ k, h k ^ 2 * τ k) (hV : V = (∑ k, τ k) / 9) (V0 : 0 < V)
    {η : ℝ} (η0 : 0 ≤ η) (η1 : 2 * η ≤ (1 - ε) ^ 2) (μ : ℝ) :
    ((1 - ε) ^ 2 * V ≤ v ∧ v ≤ (1 + ε) ^ 2 * V) ∧
    (∀ c, ∫ ω, (weightedGuard η h (fun k => μ + x k ω) - μ) ^ 2 ∂P ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 + (v - η * (1 / 3 - ε - η / 4) * V)) ∧
      ∫ ω, (weightedGuard η h (fun k => μ + x k ω) - μ) ^ 2 ∂P ≤ v + η * (1 + ε + η / 4) * V := by
  have e0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0)
  have τ0 : ∀ t, 0 ≤ τ t := fun t => m2 t ▸ integral_nonneg fun _ => sq_nonneg _
  have hh : ∀ k, (1 - ε) / 3 ≤ h k ∧ h k ≤ (1 + ε) / 3 := fun k => by have := abs_le.1 (hε k); constructor <;> linarith
  have v1 : (1 - ε) ^ 2 * V ≤ v := by
    rw [hv, hV, sum_div, mul_sum]
    exact sum_le_sum fun k _ => by nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (hh k).1 2) (τ0 k)]
  have v2 : v ≤ (1 + ε) ^ 2 * V := by
    rw [hv, hV, sum_div, mul_sum]
    exact sum_le_sum fun k _ => by nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [(hh k).1]) (hh k).2 2) (τ0 k)]
  obtain ⟨F, B, A1, A2⟩ := three_facts hi h2 m0 m2 hV μ
  set g : Ω → ℝ := fun ω => step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) with hg
  -- a linear combination of the noise: its square's mean
  have lin : ∀ a : Fin 3 → ℝ, MemLp (fun ω => ∑ k, a k * x k ω) 2 P ∧ ∫ ω, (∑ k, a k * x k ω) ^ 2 ∂P = ∑ k, a k ^ 2 * τ k := fun a => by
    refine ⟨memLp_finsetSum _ fun k _ => (h2 k).const_mul _, ?_⟩
    rw [integral_sum_sq (Y := fun k ω => a k * x k ω) (hi.comp (fun k y => a k * y) fun k => by fun_prop) (fun k => (h2 k).const_mul _) fun k => by rw [integral_const_mul, m0, mul_zero]]
    exact sum_congr rfl fun k _ => by simp only [mul_pow]; rw [integral_const_mul, m2]
  obtain ⟨le, ee⟩ := lin h
  obtain ⟨ld, dd⟩ := lin fun k => h k - 1 / 3
  have dV : ∑ k, (h k - 1 / 3) ^ 2 * τ k ≤ ε ^ 2 * V := by
    rw [hV, sum_div, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have : (h k - 1 / 3) ^ 2 ≤ (ε / 3) ^ 2 := by have := abs_le.1 (hε k); exact sq_le_sq' (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this (τ0 k)]
  -- the imbalance costs at most `εV/2`
  have cross : |∫ ω, (∑ k, (h k - 1 / 3) * x k ω) * g ω ∂P| ≤ ε * V / 2 := by
    have V0' := V0.le
    have q : √(ε ^ 2 * V) * √(V / 4) = ε * V / 2 := by
      rw [← Real.sqrt_mul (by positivity), show ε ^ 2 * V * (V / 4) = (ε * V / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have k1 := integral_mul_le_sqrt ld F (dd.trans_le dV) B
    have k2 := integral_mul_le_sqrt ld.neg F (by simpa only [Pi.neg_apply, neg_sq] using dd.trans_le dV) B
    simp only [Pi.neg_apply, neg_mul, integral_neg] at k2
    rw [q] at k1 k2
    exact abs_le.2 ⟨by linarith, k1⟩
  set A := ∫ ω, (∑ t, x t ω) / 3 * g ω ∂P with hA
  have sp : ∫ ω, (∑ k, h k * x k ω) * g ω ∂P = A + ∫ ω, (∑ k, (h k - 1 / 3) * x k ω) * g ω ∂P := by
    have im : MemLp (fun ω => (∑ t, x t ω) / 3) 2 P := by
      simpa only [div_eq_inv_mul] using (memLp_finsetSum univ fun k _ => h2 k).const_mul (3 : ℝ)⁻¹
    rw [hA, ← integral_add (integrable_mul₂ im F) (integrable_mul₂ ld F)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]; ring
  have E : ∫ ω, (weightedGuard η h (fun k => μ + x k ω) - μ) ^ 2 ∂P = v - 2 * η * (∫ ω, (∑ k, h k * x k ω) * g ω ∂P) + η ^ 2 * ∫ ω, g ω ^ 2 ∂P := by
    have e : ∀ ω, (weightedGuard η h (fun k => μ + x k ω) - μ) ^ 2 = (∑ k, h k * x k ω) ^ 2 - 2 * η * ((∑ k, h k * x k ω) * g ω) + η ^ 2 * g ω ^ 2 := fun ω => by
      have y : yearVar (fun k => μ + x k ω) = yearVar fun k => x k ω := by simp only [yearVar, Fin.sum_univ_three, Fintype.card_fin]; ring
      have s : ∑ k, h k * (μ + x k ω) = μ + ∑ k, h k * x k ω := by simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul]
      have m : (∑ k, (μ + x k ω)) / 3 = μ + (∑ k, x k ω) / 3 := by simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      rw [weightedGuard, y, s, m]; simp only [hg]; ring
    simp_rw [e]
    have ig : Integrable (fun ω => 2 * η * ((∑ k, h k * x k ω) * g ω)) P := (integrable_mul₂ le F).const_mul _
    rw [integral_add (integrable_sub₂ le.integrable_sq ig) (F.integrable_sq.const_mul _), integral_sub le.integrable_sq ig, integral_const_mul, integral_const_mul, ee, ← hv]
  have L : ∫ ω, (weightedGuard η h (fun k => μ + x k ω) - μ) ^ 2 ∂P ≤ v - 2 * η * A + η * ε * V + η ^ 2 * V / 4 := by
    rw [E, sp]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 cross).1 η0, mul_le_mul_of_nonneg_left B (sq_nonneg η)]
  refine ⟨⟨v1, v2⟩, fun c => ?_, by nlinarith [mul_le_mul_of_nonneg_left A2 η0]⟩
  have q : 0 < (1 - ε) ^ 2 := pow_pos (by linarith) 2
  have v0 : 0 < v := (mul_pos q V0).trans_le v1
  have n := weighted_number V0 (sq_nonneg μ) e0 e1 v1 η0 η1 A1 A2
  have b : v * μ ^ 2 / (v + μ ^ 2) ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ((1 - c) * v - c * μ ^ 2)]
  linarith

end Credibility.KPrice
