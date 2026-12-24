import Credibility.Selection.ScoreOwn
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-!
# Choosing `k` with own noise estimates, for every claims law (Finding 178)

Finding 175 bounds what choosing `k` by the score with own noise estimates costs, with a term that grows with the kurtosis of the claims. Here that term is gone (`integral_loss_law_le`): only the second
moment `κ` of `e² − t` enters, which separate years hold at `2n/(n − 1)` for every law (`years_sq`). The price is a factor `√log R`, `R` the largest volume over the smallest.
The step that needs it is `cross_le`: the noise in `Σ cⱼaⱼeⱼ`, in units of `√Σ(cⱼaⱼ)²`, for all credibilities `k/(w + k)` at once.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

variable {J q : Type*} [Fintype J] [Fintype q]

/-! ### One data set -/

/-- `Σ (2n + 1)r²ⁿ` stays below `1/(1 − r)²`. -/
lemma sum_odd_le {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (N : ℕ) : ∑ n ∈ range N, (2 * n + 1) * r ^ (2 * n) ≤ 1 / (1 - r) ^ 2 := by
  have id' : ∀ N : ℕ, (∑ n ∈ range N, (2 * (n : ℝ) + 1) * r ^ (2 * n)) * (1 - r ^ 2) ^ 2 = 1 + r ^ 2 - r ^ (2 * N) * ((2 * N + 1) - (2 * N - 1) * r ^ 2) := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring
  have a : 0 < 1 - r := by linarith
  have r2 : r ^ 2 ≤ 1 := pow_le_one₀ r0 r1.le
  have b : 0 ≤ r ^ (2 * N) * ((2 * N + 1) - (2 * N - 1) * r ^ 2) := by
    refine mul_nonneg (pow_nonneg r0 _) ?_
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have k := id' N
  set S := ∑ n ∈ range N, (2 * (n : ℝ) + 1) * r ^ (2 * n)
  have c : S * (1 - r) ^ 2 * (1 + r) ^ 2 ≤ 1 * (1 + r) ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right c (by positivity)

/-- Term `n` of the list that all credibilities are mixtures of; `y` is one minus smallest volume over own volume. -/
noncomputable def tile (y : J → ℝ) (n : ℕ) (j : J) : ℝ := (1 - y j) * y j ^ n

/-- The noise of the first `N` terms of the list, each in units of its own size. It does not depend on `k`. -/
noncomputable def noiseAll (δ : ℝ) (y a e : J → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, ((1 + δ) / 2) ^ (2 * n) / (2 * n + 1) * ((∑ j, tile y n j * a j * e j) ^ 2 / ∑ j, (tile y n j * a j) ^ 2)

/-- **All `k` at once**: the noise in `Σ cⱼaⱼeⱼ` is at most `(1 + δ)√Σ(cⱼaⱼ)²` times one number that does not depend on `k`, up to a remainder that vanishes as `N` grows. -/
lemma cross_le {δ : ℝ} (d1 : δ < 1) {y : J → ℝ} (y0 : ∀ j, 0 ≤ y j) (yd : ∀ j, y j ≤ δ) (d0 : 0 ≤ δ) (a e : J → ℝ) {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) {c : J → ℝ}
    (hc : ∀ j, c j = γ * (1 - y j) / (1 - γ * y j)) (N : ℕ) :
    |∑ j, c j * a j * e j| ≤ (1 + δ) * √(∑ j, (c j * a j) ^ 2) * √(noiseAll δ y a e N) + δ ^ N * ∑ j, |a j * e j| := by
  have q1 : ∀ j, 0 ≤ γ * y j ∧ γ * y j ≤ δ := fun j => ⟨mul_nonneg g0 (y0 j), (mul_le_of_le_one_left (y0 j) g1).trans (yd j)⟩
  have dp : ∀ j, 0 < 1 - γ * y j := fun j => by linarith [(q1 j).2]
  have c0 : ∀ j, 0 ≤ c j ∧ c j ≤ 1 := fun j => by
    rw [hc]
    refine ⟨div_nonneg (mul_nonneg g0 (by linarith [yd j])) (dp j).le, (div_le_one (dp j)).2 (by nlinarith [y0 j])⟩
  set ρ := (1 + δ) / 2 with hρ
  have ρ0 : 0 < ρ := by rw [hρ]; linarith
  have geo : ∀ j, ∑ n ∈ range N, γ ^ (n + 1) * tile y n j = c j * (1 - (γ * y j) ^ N) := fun j => by
    have k := geom_sum_mul_neg (γ * y j) N
    rw [hc, div_mul_eq_mul_div, eq_div_iff (dp j).ne', ← k, sum_mul, mul_comm (∑ i ∈ range N, (γ * y j) ^ i) _, ← mul_assoc, mul_right_comm, mul_sum, sum_mul]
    exact sum_congr rfl fun n _ => by simp only [tile, mul_pow]; ring
  set F : ℕ → ℝ := fun n => ∑ j, tile y n j * a j * e j with hF
  set B : ℕ → ℝ := fun n => ∑ j, (tile y n j * a j) ^ 2 with hB
  have B0 : ∀ n, 0 ≤ B n := fun n => sum_nonneg fun j _ => sq_nonneg _
  have Fz : ∀ n, B n = 0 → F n = 0 := fun n h => by
    rw [hB, sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at h
    exact sum_eq_zero fun j hj => by rw [pow_eq_zero_iff two_ne_zero |>.1 (h j hj), zero_mul]
  -- the first `N` terms
  have main : ∑ n ∈ range N, γ ^ (n + 1) * F n = ∑ j, c j * (1 - (γ * y j) ^ N) * (a j * e j) := by
    simp only [hF, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← geo, sum_mul]; exact sum_congr rfl fun n _ => by ring
  have cs : (∑ n ∈ range N, γ ^ (n + 1) * F n) ^ 2
      ≤ (∑ n ∈ range N, (γ ^ (n + 1)) ^ 2 * (2 * n + 1) / ρ ^ (2 * n) * B n) * ∑ n ∈ range N, ρ ^ (2 * n) / (2 * n + 1) * (F n ^ 2 / B n) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun n _ => mul_nonneg (by positivity) (B0 n)) (fun n _ => mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (B0 n))) fun n _ => by
      rcases (B0 n).eq_or_lt with h | h
      · rw [Fz n h.symm]; simp
      · refine le_of_eq ?_; field_simp
  have size : ∑ n ∈ range N, (γ ^ (n + 1)) ^ 2 * (2 * n + 1) / ρ ^ (2 * n) * B n ≤ ((1 + δ) * √(∑ j, (c j * a j) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _), mul_sum]
    simp only [hB, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    have r0 : 0 ≤ γ * y j / ρ := div_nonneg (q1 j).1 ρ0.le
    have r1 : γ * y j / ρ < 1 := by rw [div_lt_one ρ0, hρ]; linarith [(q1 j).2]
    have k := sum_odd_le r0 r1 N
    have k2 : 1 / (1 - γ * y j / ρ) ≤ (1 + δ) / (1 - γ * y j) := by
      rw [div_le_div_iff₀ (by linarith) (dp j)]
      have : (1 + δ) * (γ * y j / ρ) = 2 * (γ * y j) := by rw [hρ]; field_simp
      nlinarith [(q1 j).2]
    have k3 : 1 / (1 - γ * y j / ρ) ^ 2 ≤ ((1 + δ) / (1 - γ * y j)) ^ 2 := by
      rw [← one_div_pow]; exact pow_le_pow_left₀ (by have := sub_pos.2 r1; positivity) k2 2
    calc _ = (γ * (1 - y j) * a j) ^ 2 * ∑ n ∈ range N, (2 * n + 1) * (γ * y j / ρ) ^ (2 * n) := by
          rw [mul_sum]
          refine sum_congr rfl fun n _ => ?_
          simp only [tile, div_pow, mul_pow]; field_simp; ring
      _ ≤ (γ * (1 - y j) * a j) ^ 2 * ((1 + δ) / (1 - γ * y j)) ^ 2 := mul_le_mul_of_nonneg_left (k.trans k3) (sq_nonneg _)
      _ = _ := by rw [hc]; have := (dp j).ne'; field_simp
  have W0 : 0 ≤ noiseAll δ y a e N := sum_nonneg fun n _ => mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (B0 n))
  have A : |∑ n ∈ range N, γ ^ (n + 1) * F n| ≤ (1 + δ) * √(∑ j, (c j * a j) ^ 2) * √(noiseAll δ y a e N) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow _ √(noiseAll δ y a e N), Real.sq_sqrt W0]
    exact cs.trans (mul_le_mul_of_nonneg_right size W0)
  have e1 : ∑ j, c j * a j * e j = ∑ n ∈ range N, γ ^ (n + 1) * F n + ∑ j, c j * (γ * y j) ^ N * (a j * e j) := by
    rw [main, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have R : |∑ j, c j * (γ * y j) ^ N * (a j * e j)| ≤ δ ^ N * ∑ j, |a j * e j| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (c0 j).1 (pow_nonneg (q1 j).1 _))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (mul_le_of_le_one_left (pow_nonneg (q1 j).1 _) (c0 j).2).trans (pow_le_pow_left₀ (q1 j).1 (q1 j).2 _)
  rw [e1]
  exact (abs_add_le _ _).trans (add_le_add A R)

omit [Fintype J] in
/-- A credibility `k/(w + k)` in terms of the smallest volume. -/
lemma shrink_eq {w : J → ℝ} (hw : ∀ j, 0 < w j) {w₁ : ℝ} (h1 : 0 < w₁) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    0 ≤ (1 - p) / (1 - p + p * w₁) ∧ (1 - p) / (1 - p + p * w₁) ≤ 1 ∧ ∀ j, shrink w p j
      = (1 - p) / (1 - p + p * w₁) * (1 - (1 - w₁ / w j)) / (1 - (1 - p) / (1 - p + p * w₁) * (1 - w₁ / w j)) := by
  have D := shrink_denom_pos (w := fun _ : Unit => w₁) (fun _ => h1) p0 p1 ()
  refine ⟨div_nonneg (by linarith) D.le, (div_le_one D).2 (by nlinarith), fun j => ?_⟩
  have Dj := shrink_denom_pos hw p0 p1 j
  have wj := hw j
  rcases p1.eq_or_lt with rfl | p1
  · simp [shrink]
  have e : 1 - (1 - p) / (1 - p + p * w₁) * (1 - w₁ / w j) = w₁ * (1 - p + p * w j) / ((1 - p + p * w₁) * w j) := by field_simp; ring
  rw [e, shrink]; field_simp; ring

/-- **In every data set**: what choosing by the score can lose to a fixed `p`. The table seen is `x = a + rest u e + d`, the error of own experience `e + g`; `d` and `g` are any numbers (an index that is
estimated, a target that has moved). `M` bounds the noise of the squares, `Mp` and `Mn` that of the fitted reference, for all credibilities at once; `F` pays for `d`, `g` and for using `s` in place of `t`. -/
lemma loss_le_cross {u : q → J → ℝ} {w : J → ℝ} (hw : ∀ j, 0 < w j) (a e d g : J → ℝ) {s t : J → ℝ} (ht : ∀ j, 0 ≤ t j)
    {M : ℝ} (hM : ∀ r : J → ℝ, (∀ i j, w i ≤ w j → r j ≤ r i) → (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → ∑ j, r j * (-(e j ^ 2 - t j)) ≤ M)
    {Mp Mn : q → ℝ} (hMp : ∀ k, ∀ r : J → ℝ, (∀ i j, w i ≤ w j → r j ≤ r i) → (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → ∑ j, r j * (u k j * e j) ≤ Mp k)
    (hMn : ∀ k, ∀ r : J → ℝ, (∀ i j, w i ≤ w j → r j ≤ r i) → (∀ j, 0 ≤ r j) → (∀ j, r j ≤ 1) → ∑ j, r j * (-(u k j * e j)) ≤ Mn k)
    {ph p : ℝ} (g0 : 0 ≤ ph) (g1 : ph ≤ 1)
    (hbest : score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u e j + d j) s ph ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u e j + d j) s p)
    {F : ℝ} (hF : 2 * ∑ j, (shrink w ph j - shrink w p j) * ((1 - ∑ k, u k j ^ 2) * (s j - t j) - e j * d j - g j * (a j + rest u e j + d j)) ≤ F) :
    loss w (fun j => e j + g j) (fun j => a j + rest u e j + d j) ph ≤ loss w (fun j => e j + g j) (fun j => a j + rest u e j + d j) p
        + 2 * ∑ j, shrink w p j * (e j * (a j + rest u e j) - t j * (1 - ∑ k, u k j ^ 2))
        + 2 * |∑ j, shrink w ph j * a j * e j| + 2 * M + ∑ k, (4 * (∑ i, u k i * e i) ^ 2 + (Mp k ^ 2 + Mn k ^ 2) / 4) + F := by
  set h : J → ℝ := fun j => ∑ k, u k j ^ 2 with hh
  set x : J → ℝ := fun j => a j + rest u e j + d j with hx
  have h0 : ∀ j, 0 ≤ h j := fun j => sum_nonneg fun _ _ => sq_nonneg _
  have c0 := shrink_nonneg hw g0 g1
  obtain ⟨r, r1, r2, r3, r4⟩ := exists_ratio hw le_rfl g0 g1
  have z : ∀ j, r j = shrink w ph j := fun j => by rw [r1]; simp [shrink]
  simp only [z] at r2 r3 r4
  have A2 : ∑ j, shrink w ph j * ((∑ k, u k j * ∑ i, u k i * e i) * e j) = ∑ k, (∑ i, u k i * e i) * ∑ j, shrink w ph j * (u k j * e j) := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have A3 : ∀ k, 2 * ((∑ i, u k i * e i) * ∑ j, shrink w ph j * (u k j * e j)) ≤ 4 * (∑ i, u k i * e i) ^ 2 + (Mp k ^ 2 + Mn k ^ 2) / 4 := fun k => by
    have b1 := hMp k _ r2 r3 r4
    have b2 := hMn k _ r2 r3 r4
    simp only [mul_neg, sum_neg_distrib] at b1 b2
    set S := ∑ j, shrink w ph j * (u k j * e j)
    have b3 : S ^ 2 ≤ Mp k ^ 2 + Mn k ^ 2 := by
      rcases le_total 0 S with hS | hS
      · nlinarith [sq_nonneg (Mn k)]
      · nlinarith [sq_nonneg (Mp k)]
    nlinarith [sq_nonneg (4 * (∑ i, u k i * e i) - S)]
  have A9 := sum_le_sum fun k (_ : k ∈ univ) => A3 k
  rw [← mul_sum, ← A2] at A9
  have A4 : 0 ≤ ∑ j, shrink w ph j * (t j * h j) := sum_nonneg fun j _ => mul_nonneg (c0 j) (mul_nonneg (ht j) (h0 j))
  have A5 := loss_eq_score w h x (fun j => e j + g j) s ph
  have A6 := loss_eq_score w h x (fun j => e j + g j) s p
  have A1 := hM _ r2 r3 r4
  simp only [mul_neg, sum_neg_distrib] at A1
  have A8 : ∑ j, shrink w ph j * ((e j + g j) * x j - s j * (1 - h j)) - ∑ j, shrink w p j * ((e j + g j) * x j - s j * (1 - h j)) = ∑ j, shrink w ph j * a j * e j
      + ∑ j, shrink w ph j * (e j ^ 2 - t j) + ∑ j, shrink w ph j * (t j * h j) - ∑ j, shrink w ph j * ((∑ k, u k j * ∑ i, u k i * e i) * e j)
      - ∑ j, shrink w p j * (e j * (a j + rest u e j) - t j * (1 - h j)) - ∑ j, (shrink w ph j - shrink w p j) * ((1 - h j) * (s j - t j) - e j * d j - g j * x j) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [hx, rest]; ring
  linarith [neg_abs_le (∑ j, shrink w ph j * a j * e j)]

/-- A credibility that scores no worse than own experience takes off at most twice the noise numbers. -/
lemma sum_shrink_sq_le {w : J → ℝ} (hw : ∀ j, 0 < w j) {h x s : J → ℝ} (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (hs : ∀ j, 0 ≤ s j) {ph : ℝ} (g0 : 0 ≤ ph) (g1 : ph ≤ 1)
    (hown : score w h x s ph ≤ score w h x s 1) : ∑ j, (shrink w ph j * x j) ^ 2 ≤ 2 * ∑ j, s j := by
  have : score w h x s 1 = 0 := by simp [score]
  rw [this, score] at hown
  have : ∑ j, shrink w ph j * (s j * (1 - h j)) ≤ ∑ j, s j := sum_le_sum fun j _ => by
    have a1 := mul_le_of_le_one_right (hs j) (by linarith [h0 j] : 1 - h j ≤ 1)
    have a2 : 0 ≤ s j * (1 - h j) := mul_nonneg (hs j) (by linarith [h1 j])
    exact (mul_le_of_le_one_left a2 (shrink_le_one hw g0 g1 j)).trans a1
  linarith

/-- The triangle inequality in the form used here. -/
lemma sqrt_sum_sub_le (f g : J → ℝ) : √(∑ j, (f j - g j) ^ 2) ≤ √(∑ j, f j ^ 2) + √(∑ j, g j ^ 2) := by
  have X0 : 0 ≤ ∑ j, f j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have Y0 : 0 ≤ ∑ j, g j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_left (by positivity) |>.2 ?_
  have cs := abs_le_of_sq_le_sq (a := ∑ j, f j * g j) (b := √(∑ j, f j ^ 2) * √(∑ j, g j ^ 2)) (by rw [mul_pow, Real.sq_sqrt X0, Real.sq_sqrt Y0]; exact sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
  have e1 : ∑ j, (f j - g j) ^ 2 = ∑ j, f j ^ 2 + ∑ j, g j ^ 2 - 2 * ∑ j, f j * g j := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [e1, add_sq, Real.sq_sqrt X0, Real.sq_sqrt Y0]
  linarith [neg_abs_le (∑ j, f j * g j)]

/-- What the chosen credibilities take off the levels, in the table `a + rest u e + d`. -/
lemma sqrt_shrink_level_le {u : q → J → ℝ} (hu1 : ∀ j, ∑ k, u k j ^ 2 ≤ 1) (hr : ∀ b : J → ℝ, ∑ j, rest u b j ^ 2 ≤ ∑ j, b j ^ 2) {w : J → ℝ} (hw : ∀ j, 0 < w j) (a e d : J → ℝ) {s : J → ℝ}
    (hs : ∀ j, 0 ≤ s j) {ph : ℝ} (g0 : 0 ≤ ph) (g1 : ph ≤ 1)
    (hown : score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u e j + d j) s ph ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u e j + d j) s 1) :
    √(∑ j, (shrink w ph j * a j) ^ 2) ≤ √(2 * ∑ j, s j) + √(∑ j, e j ^ 2) + √(∑ j, d j ^ 2) := by
  have c0 := shrink_nonneg hw g0 g1
  have c1 := shrink_le_one hw g0 g1
  have le1 : ∀ b : J → ℝ, ∑ j, (shrink w ph j * b j) ^ 2 ≤ ∑ j, b j ^ 2 := fun b =>
    sum_le_sum fun j _ => by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (c0 j) (c1 j))
  have s1 := Real.sqrt_le_sqrt (sum_shrink_sq_le hw (fun j => sum_nonneg fun _ _ => sq_nonneg _) hu1 hs g0 g1 hown)
  have s2 := Real.sqrt_le_sqrt ((le1 _).trans (hr e))
  have s3 := Real.sqrt_le_sqrt (le1 d)
  have k1 := sqrt_sum_sub_le (fun j => shrink w ph j * (a j + rest u e j + d j) - shrink w ph j * rest u e j) fun j => shrink w ph j * d j
  have k2 := sqrt_sum_sub_le (fun j => shrink w ph j * (a j + rest u e j + d j)) fun j => shrink w ph j * rest u e j
  have e1 : ∀ j, shrink w ph j * (a j + rest u e j + d j) - shrink w ph j * rest u e j - shrink w ph j * d j = shrink w ph j * a j := fun j => by ring
  simp only [e1] at k1
  linarith

/-! ### On average -/

variable [DecidableEq q] {u : q → J → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {e : J → Ω → ℝ} {κ : ℝ}

omit [IsProbabilityMeasure P] in
/-- Cauchy–Schwarz for means. -/
lemma integral_mul_le_sqrt {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {A B : ℝ} (hA : ∫ ω, f ω ^ 2 ∂P ≤ A) (hB : ∫ ω, g ω ^ 2 ∂P ≤ B) :
    ∫ ω, f ω * g ω ∂P ≤ √A * √B := by
  have F0 : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have G0 : 0 ≤ ∫ ω, g ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have i := integrable_mul₂ hf hg
  have quad : ∀ x : ℝ, 0 ≤ (∫ ω, f ω ^ 2 ∂P) * (x * x) + (2 * ∫ ω, f ω * g ω ∂P) * x + ∫ ω, g ω ^ 2 ∂P := fun x => by
    have : 0 ≤ ∫ ω, (x * f ω + g ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have e : ∀ ω, (x * f ω + g ω) ^ 2 = x ^ 2 * f ω ^ 2 + 2 * x * (f ω * g ω) + g ω ^ 2 := fun ω => by ring
    simp only [e] at this
    rw [integral_add (integrable_add₂ (hf.integrable_sq.const_mul _) (i.const_mul _)) hg.integrable_sq, integral_add (hf.integrable_sq.const_mul _) (i.const_mul _),
      integral_const_mul, integral_const_mul] at this
    linarith
  have := discrim_le_zero quad
  rw [discrim] at this
  refine (Real.le_sqrt_of_sq_le (y := (∫ ω, f ω ^ 2 ∂P) * ∫ ω, g ω ^ 2 ∂P) (by nlinarith)).trans ?_
  rw [← Real.sqrt_mul (F0.trans hA)]
  exact Real.sqrt_le_sqrt (mul_le_mul hA hB G0 (F0.trans hA))

/-- The largest volume over the smallest enters through this number, `R = 1/(1 − δ)`: `(2 − 1/R)·log(4R − 1)`; 1.1 for equal volumes, 5.3 at a factor 5, 11.9 at a factor 100. -/
noncomputable def spreadCost (δ : ℝ) : ℝ := (1 + δ) * Real.log ((3 + δ) / (1 - δ))

lemma sum_weights_le {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ < 1) (N : ℕ) : (1 + δ) ^ 2 * ∑ n ∈ range N, ((1 + δ) / 2) ^ (2 * n) / (2 * n + 1) ≤ spreadCost δ := by
  set ρ := (1 + δ) / 2 with hρ
  have ρ0 : 0 < ρ := by rw [hρ]; linarith
  have ρ1 : ρ < 1 := by rw [hρ]; linarith
  have k := Real.hasSum_log_sub_log_of_abs_lt_one (x := ρ) (by rwa [abs_of_pos ρ0])
  have l := sum_le_hasSum (range N) (fun n _ => by positivity) k
  rw [← Real.log_div (by linarith) (by linarith)] at l
  have e1 : (1 + ρ) / (1 - ρ) = (3 + δ) / (1 - δ) := by rw [hρ, div_eq_div_iff (by linarith) (by linarith)]; ring
  have e2 : ∑ n ∈ range N, 2 * (1 / (2 * (n : ℝ) + 1)) * ρ ^ (2 * n + 1) = (1 + δ) * ∑ n ∈ range N, ρ ^ (2 * n) / (2 * n + 1) := by
    rw [mul_sum]; exact sum_congr rfl fun n _ => by rw [pow_succ]; rw [show (1 : ℝ) + δ = 2 * ρ by rw [hρ]; ring]; ring
  rw [e1, e2] at l
  rw [spreadCost, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left l (by linarith)

omit [IsProbabilityMeasure P] in
/-- The noise number of `cross_le`: its mean is at most `vm·spreadCost/(1 + δ)²`, for every law with a variance. -/
lemma integral_noiseAll_le {v : J → ℝ} {vm δ : ℝ} (hi : iIndepFun e P) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v j)
    (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (d0 : 0 ≤ δ) (d1 : δ < 1) (y a : J → ℝ) (N : ℕ) :
    Integrable (fun ω => noiseAll δ y a (fun j => e j ω) N) P ∧ (1 + δ) ^ 2 * ∫ ω, noiseAll δ y a (fun j => e j ω) N ∂P ≤ vm * spreadCost δ := by
  have F2 : ∀ n, MemLp (fun ω => ∑ j, tile y n j * a j * e j ω) 2 P := fun n => memLp_finsetSum univ fun i _ => (h2 i).const_mul _
  have Fv : ∀ n, ∫ ω, (∑ j, tile y n j * a j * e j ω) ^ 2 ∂P ≤ vm * ∑ j, (tile y n j * a j) ^ 2 := fun n => by
    have k1 : ∀ ω, (∑ i, tile y n i * a i * e i ω) ^ 2 = ∑ j, tile y n j * a j * ((∑ i, tile y n i * a i * e i ω) * e j ω) := fun ω => by
      rw [sq, mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [k1]
    rw [integral_finsetSum _ fun j _ => (integrable_mul₂ (F2 n) (h2 j)).const_mul _, mul_sum]
    simp only [integral_const_mul, integral_lin_mul_own (b := fun i => tile y n i * a i) hi h2 m0 m2]
    exact sum_le_sum fun j _ => by nlinarith [mul_le_mul_of_nonneg_left (hvm j) (sq_nonneg (tile y n j * a j))]
  have it : ∀ n, Integrable (fun ω => ((1 + δ) / 2) ^ (2 * n) / (2 * n + 1) * ((∑ j, tile y n j * a j * e j ω) ^ 2 / ∑ j, (tile y n j * a j) ^ 2)) P := fun n =>
    ((F2 n).integrable_sq.div_const _).const_mul _
  refine ⟨integrable_finsetSum _ fun n _ => it n, ?_⟩
  simp only [noiseAll]
  rw [integral_finsetSum _ fun n _ => it n]
  have k : ∑ n ∈ range N, ∫ ω, ((1 + δ) / 2) ^ (2 * n) / (2 * n + 1) * ((∑ j, tile y n j * a j * e j ω) ^ 2 / ∑ j, (tile y n j * a j) ^ 2) ∂P
      ≤ vm * ∑ n ∈ range N, ((1 + δ) / 2) ^ (2 * n) / (2 * n + 1) := by
    rw [mul_sum]
    refine sum_le_sum fun n _ => ?_
    rw [integral_const_mul, integral_div, mul_comm vm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (tile y n j * a j)).eq_or_lt with h | h
    · rw [← h, div_zero]; exact hm
    · exact (div_le_iff₀ h).2 (Fv n)
  nlinarith [mul_le_mul_of_nonneg_left (sum_weights_le d0 d1 N) hm, mul_le_mul_of_nonneg_left k (sq_nonneg (1 + δ))]

/-- **One path bound for every table.** Independent cohorts; `e j` has mean zero and variance `v j ≤ vm`; `t j ≥ 0` has mean `v j` and `E(e² − t)² ≤ κv²`: with separate years `κ ≤ 4` for every law with a
variance (`years_sq`), so no kurtosis enters. Volumes between `w₁` and `w₁/(1 − δ)`; any levels `a`. The table seen is `a + rest u e + d`, own experience's error `e + g`, the noise numbers used `s`: `d`, `g`, `s`
may depend on everything. The choice need only do no worse in the score than the fixed `p`. `Y` bounds what it takes off the levels; `F` pays for `d`, `g` and `s − t`. -/
theorem integral_loss_path_le {v : J → ℝ} {vm δ w₁ : ℝ} (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {w : J → ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j)
    (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1) (a : J → ℝ) (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {t : J → Ω → ℝ}
    (hi : iIndepFun (fun j ω => (e j ω, t j ω)) P) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v j)
    (hq : ∀ j, MemLp (fun ω => e j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω) (tm : ∀ j, ∫ ω, t j ω ∂P = v j) (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2)
    {s d g : J → Ω → ℝ} (d2 : ∀ j, MemLp (d j) 2 P) (g2 : ∀ j, MemLp (g j) 2 P) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) {p : ℝ}
    (hbest : ∀ ω, score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (fun j => s j ω) (ph ω)
      ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (fun j => s j ω) p)
    {Y : Ω → ℝ} {B : ℝ} (Y2 : MemLp Y 2 P) (EY : ∫ ω, Y ω ^ 2 ∂P ≤ B) (hY : ∀ ω, √(∑ j, (shrink w (ph ω) j * a j) ^ 2) ≤ Y ω)
    {F : Ω → ℝ} (iF : Integrable F P) (hF : ∀ ω, 2 * ∑ j, (shrink w (ph ω) j - shrink w p j) * ((1 - ∑ k, u k j ^ 2) * (s j ω - t j ω) - e j ω * d j ω
      - g j ω * (a j + rest u (fun i => e i ω) j + d j ω)) ≤ F ω) :
    ∫ ω, loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (ph ω) ∂P
      ≤ ∫ ω, loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) p ∂P
        + 2 * √B * √(vm * spreadCost δ) + 4 * √κ * √(vm * ∑ j, v j) + 6 * vm * Fintype.card q + ∫ ω, F ω ∂P := by
  set V := ∑ j, v j with hV
  have V0 : 0 ≤ V := sum_nonneg fun j _ => hv j
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have hie : iIndepFun e P := hi.comp (fun _ y => y.1) fun j => by fun_prop
  have it : ∀ j, Integrable (t j) P := fun j => by
    refine ((h2 j).integrable_sq.sub ((hq j).integrable one_le_two)).congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  -- the noise of the squares
  obtain ⟨M, M2, M0, Mv, Mb⟩ := exists_uniform_bound w (X := fun j ω => -(e j ω ^ 2 - t j ω)) (hi.comp (fun j y => -(y.1 ^ 2 - y.2)) fun j => by fun_prop) (fun j => (hq j).neg)
    fun j => by rw [integral_neg, integral_sub (h2 j).integrable_sq (it j), m2, tm]; simp
  -- the terms from the fitted reference
  have U2 : ∀ k j, MemLp (fun ω => u k j * e j ω) 2 P := fun k j => (h2 j).const_mul _
  have U0 : ∀ k j, ∫ ω, u k j * e j ω ∂P = 0 := fun k j => by rw [integral_const_mul, m0, mul_zero]
  have uv : ∀ k, ∑ j, u k j ^ 2 * v j ≤ vm := fun k => by
    have := hu k k
    simp only [← sq, ite_true] at this
    calc _ ≤ ∑ j, u k j ^ 2 * vm := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvm j) (sq_nonneg _)
      _ = vm := by rw [← sum_mul, this, one_mul]
  have Uv : ∀ k, ∑ j, ∫ ω, (u k j * e j ω) ^ 2 ∂P ≤ vm := fun k => by simpa only [mul_pow, integral_const_mul, m2] using uv k
  have hp' := fun k => exists_uniform_bound w (X := fun j ω => u k j * e j ω) (hie.comp (fun j y => u k j * y) fun j => by fun_prop) (U2 k) (U0 k)
  have hn' := fun k => exists_uniform_bound w (X := fun j ω => -(u k j * e j ω)) (hie.comp (fun j y => -(u k j * y)) fun j => by fun_prop)
    (fun j => (U2 k j).neg) fun j => by rw [integral_neg, U0, neg_zero]
  choose Mp Mp2 Mp0 Mpv Mpb using hp'
  choose Mn Mn2 Mn0 Mnv Mnb using hn'
  simp only [neg_sq] at Mnv Mv
  have hE : ∀ k, MemLp (fun ω => ∑ i, u k i * e i ω) 2 P := fun k => memLp_finsetSum univ fun i _ => U2 k i
  have hEv : ∀ k, ∫ ω, (∑ i, u k i * e i ω) ^ 2 ∂P ≤ vm := fun k => by
    have k1 : ∀ ω, (∑ i, u k i * e i ω) ^ 2 = ∑ j, u k j * ((∑ i, u k i * e i ω) * e j ω) := fun ω => by
      rw [sq, mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [k1]
    rw [integral_finsetSum _ fun j _ => (integrable_mul₂ (hE k) (h2 j)).const_mul _]
    simp only [integral_const_mul, integral_lin_mul_own hie h2 m0 m2]
    exact (le_of_eq (sum_congr rfl fun j _ => by ring)).trans (uv k)
  have hR : ∀ j, MemLp (fun ω => a j + rest u (fun i => e i ω) j) 2 P := fun j =>
    (memLp_const (a j)).add ((h2 j).sub (memLp_finsetSum univ fun k _ => (hE k).const_mul _))
  -- the part with mean zero
  have fl : Integrable (fun ω => 2 * ∑ j, shrink w p j * (e j ω * (a j + rest u (fun i => e i ω) j) - t j ω * (1 - ∑ k, u k j ^ 2))) P
      ∧ ∫ ω, 2 * ∑ j, shrink w p j * (e j ω * (a j + rest u (fun i => e i ω) j) - t j ω * (1 - ∑ k, u k j ^ 2)) ∂P = 0 := by
    have k0 : ∀ j ω, e j ω * (a j + rest u (fun i => e i ω) j) = a j * e j ω + e j ω ^ 2 - ∑ k, u k j * ((∑ i, u k i * e i ω) * e j ω) := fun j ω => by
      rw [rest, mul_add, mul_sub, mul_sum]
      have : ∑ k, e j ω * (u k j * ∑ i, u k i * e i ω) = ∑ k, u k j * ((∑ i, u k i * e i ω) * e j ω) := sum_congr rfl fun k _ => by ring
      rw [this]; ring
    have i0 := fun j => ((h2 j).integrable one_le_two).const_mul (a j)
    have i1 : ∀ j, Integrable (fun ω => ∑ k, u k j * ((∑ i, u k i * e i ω) * e j ω)) P := fun j => integrable_finsetSum _ fun k _ => (integrable_mul₂ (hE k) (h2 j)).const_mul _
    have i2 : ∀ j, Integrable (fun ω => e j ω * (a j + rest u (fun i => e i ω) j)) P := fun j => integrable_mul₂ (h2 j) (hR j)
    have k1 : ∀ j, ∫ ω, e j ω * (a j + rest u (fun i => e i ω) j) ∂P = v j * (1 - ∑ k, u k j ^ 2) := fun j => by
      simp only [k0]
      rw [integral_sub (integrable_add₂ (i0 j) (h2 j).integrable_sq) (i1 j), integral_add (i0 j) (h2 j).integrable_sq, integral_const_mul, m0, m2,
        integral_finsetSum _ fun k _ => (integrable_mul₂ (hE k) (h2 j)).const_mul _]
      simp only [integral_const_mul, integral_lin_mul_own hie h2 m0 m2]
      rw [mul_sub, mul_sum, mul_zero, zero_add, mul_one]
      congr 1; exact sum_congr rfl fun k _ => by ring
    have i3 : ∀ j, Integrable (fun ω => shrink w p j * (e j ω * (a j + rest u (fun i => e i ω) j) - t j ω * (1 - ∑ k, u k j ^ 2))) P := fun j =>
      (integrable_sub₂ (i2 j) ((it j).mul_const _)).const_mul _
    refine ⟨(integrable_finsetSum _ fun j _ => i3 j).const_mul 2, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun j _ => i3 j]
    have : ∀ j, ∫ ω, shrink w p j * (e j ω * (a j + rest u (fun i => e i ω) j) - t j ω * (1 - ∑ k, u k j ^ 2)) ∂P = 0 := fun j => by
      rw [integral_const_mul, integral_sub (i2 j) ((it j).mul_const _), k1, integral_mul_const, tm]; simp
    simp [this]
  have lo : Integrable (fun ω => loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) p) P :=
    integrable_finsetSum _ fun j _ => MemLp.integrable_sq (((h2 j).add (g2 j)).sub (MemLp.const_mul ((hR j).add (d2 j)) _))
  have sqL : ∀ {f : Ω → ℝ}, (∀ ω, 0 ≤ f ω) → Integrable f P → MemLp (fun ω => √(f ω)) 2 P := fun {f} f0 hf => by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 (hf.congr (.of_forall fun ω => ?_))
    simp only [Real.sq_sqrt (f0 ω)]
  -- the volumes, one minus smallest over own
  set y : J → ℝ := fun j => 1 - w₁ / w j with hy
  have y0 : ∀ j, 0 ≤ y j := fun j => sub_nonneg.2 ((div_le_one (hw j)).2 (hlo j))
  have yd : ∀ j, y j ≤ δ := fun j => by have := (le_div_iff₀ (hw j)).2 (hhi j); simp only [hy]; linarith
  set A : Ω → ℝ := fun ω => ∑ j, |a j * e j ω| with hA
  have iA : Integrable A P := integrable_finsetSum _ fun j _ => (((h2 j).integrable one_le_two).const_mul (a j)).abs
  have ig2k : ∀ k, Integrable (fun ω => 4 * (∑ i, u k i * e i ω) ^ 2 + (Mp k ω ^ 2 + Mn k ω ^ 2) / 4) P := fun k =>
    ((hE k).integrable_sq.const_mul 4).add (((Mp2 k).integrable_sq.add (Mn2 k).integrable_sq).div_const 4)
  have ig2 := integrable_finsetSum univ fun k _ => ig2k k
  have f2 : ∑ k, ∫ ω, 4 * (∑ i, u k i * e i ω) ^ 2 + (Mp k ω ^ 2 + Mn k ω ^ 2) / 4 ∂P ≤ 6 * vm * Fintype.card q := by
    have : ∀ k ∈ univ, ∫ ω, 4 * (∑ i, u k i * e i ω) ^ 2 + (Mp k ω ^ 2 + Mn k ω ^ 2) / 4 ∂P ≤ 6 * vm := fun k _ => by
      rw [integral_add ((hE k).integrable_sq.const_mul 4) ((integrable_add₂ (Mp2 k).integrable_sq (Mn2 k).integrable_sq).div_const 4), integral_const_mul,
        integral_div, integral_add (Mp2 k).integrable_sq (Mn2 k).integrable_sq]
      linarith [Mpv k, Mnv k, Uv k, hEv k]
    refine (sum_le_sum this).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, card_univ]; ring
  have f1 : ∫ ω, M ω ∂P ≤ 2 * √κ * √(vm * V) := by
    have : ∑ j, ∫ ω, (e j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * (vm * V) := by
      refine (sum_le_sum fun j _ => m4 j).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      rw [hV, mul_sum]
      exact sum_le_sum fun j _ => by nlinarith [mul_le_mul_of_nonneg_right (hvm j) (hv j)]
    refine (integral_le_sqrt M2 (Mv.trans (mul_le_mul_of_nonneg_left this (by norm_num)))).trans (le_of_eq ?_)
    rw [show 4 * (κ * (vm * V)) = 2 ^ 2 * (κ * (vm * V)) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_mul hκ]; ring
  have sc0 : 0 ≤ spreadCost δ := mul_nonneg (by linarith) (Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith)))
  -- for every cut-off `N`
  have each : ∀ N : ℕ, ∫ ω, loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (ph ω) ∂P
      ≤ ∫ ω, loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) p ∂P
        + 2 * √B * √(vm * spreadCost δ) + 4 * √κ * √(vm * V) + 6 * vm * Fintype.card q + ∫ ω, F ω ∂P + δ ^ N * (2 * ∫ ω, A ω ∂P) := fun N => by
    obtain ⟨iN, EN⟩ := integral_noiseAll_le hie h2 m0 m2 hvm hm d0 d1 y a N
    have n0 : ∀ ω, 0 ≤ noiseAll δ y a (fun j => e j ω) N := fun ω =>
      sum_nonneg fun n _ => mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (sum_nonneg fun j _ => sq_nonneg _))
    have Z2 : MemLp (fun ω => (1 + δ) * √(noiseAll δ y a (fun j => e j ω) N)) 2 P := (sqL n0 iN).const_mul _
    have EZ : ∫ ω, ((1 + δ) * √(noiseAll δ y a (fun j => e j ω) N)) ^ 2 ∂P ≤ vm * spreadCost δ := by
      simp only [mul_pow, Real.sq_sqrt (n0 _)]; rwa [integral_const_mul]
    have c1 := integral_mul_le_sqrt Y2 Z2 EY EZ
    have iYZ := (integrable_mul₂ Y2 Z2).const_mul 2
    have ig1 := (M2.integrable one_le_two).const_mul 2
    have il1 := integrable_add₂ lo fl.1
    have il2 := integrable_add₂ il1 iYZ
    have il3 := integrable_add₂ il2 (iA.const_mul (2 * δ ^ N))
    have il4 := integrable_add₂ il3 ig1
    have il5 := integrable_add₂ il4 ig2
    have main := integral_mono_of_nonneg (μ := P) (.of_forall fun ω => (sum_nonneg fun _ _ => sq_nonneg _ :
        (0 : ℝ) ≤ loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) (ph ω)))
      (integrable_add₂ il5 iF) (.of_forall fun ω => by
        have b1 := loss_le_cross hw a (fun j => e j ω) (fun j => d j ω) (fun j => g j ω) (s := fun j => s j ω)
          (fun j => t0 j ω) (Mb ω) (Mp := fun k => Mp k ω) (Mn := fun k => Mn k ω) (fun k => Mpb k ω) (fun k => Mnb k ω) (hph ω).1 (hph ω).2 (hbest ω) (hF ω)
        have b2 := hY ω
        obtain ⟨g0, g1, gc⟩ := shrink_eq hw h1 (hph ω).1 (hph ω).2
        have b3 := cross_le d1 y0 yd d0 a (fun j => e j ω) g0 g1 gc N
        have b4 := mul_le_mul_of_nonneg_right b2 (mul_nonneg (by linarith : 0 ≤ 1 + δ) (Real.sqrt_nonneg (noiseAll δ y a (fun j => e j ω) N)))
        refine b1.trans ?_
        have b6 : |∑ j, shrink w (ph ω) j * a j * e j ω| ≤ Y ω * ((1 + δ) * √(noiseAll δ y a (fun j => e j ω) N)) + δ ^ N * A ω := by
          refine b3.trans (add_le_add_left (le_trans (le_of_eq (by ring)) b4) _)
        linarith)
    refine main.trans ?_
    rw [integral_add il5 iF, integral_add il4 ig2, integral_add il3 ig1, integral_add il2 (iA.const_mul _), integral_add il1 iYZ, integral_add lo fl.1, fl.2, integral_const_mul 2, integral_const_mul,
      integral_const_mul 2, integral_finsetSum _ fun k _ => ig2k k]
    linarith
  have lim : Filter.Tendsto (fun N : ℕ => ∫ ω, loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) p ∂P
        + 2 * √B * √(vm * spreadCost δ) + 4 * √κ * √(vm * V) + 6 * vm * Fintype.card q + ∫ ω, F ω ∂P + δ ^ N * (2 * ∫ ω, A ω ∂P)) Filter.atTop
      (nhds (∫ ω, loss w (fun j => e j ω + g j ω) (fun j => a j + rest u (fun i => e i ω) j + d j ω) p ∂P
        + 2 * √B * √(vm * spreadCost δ) + 4 * √κ * √(vm * V) + 6 * vm * Fintype.card q + ∫ ω, F ω ∂P + 0 * (2 * ∫ ω, A ω ∂P))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one d0 d1).mul_const _).const_add _
  simpa using ge_of_tendsto' lim each

/-- **The price of choosing `k` by the score, for every claims law**, own-noise units. Independent cohorts; `e j` has mean zero and variance `v j ≤ vm`; `t j ≥ 0` is cohort `j`'s own unbiased estimate of `v j`,
in any dependence on `e j`, with `E(e² − t)² ≤ κv²`: with separate years `κ ≤ 4` for every law with a variance (`years_sq`), so no kurtosis enters. Volumes between `w₁` and `w₁/(1 − δ)`; any levels `a`.
The score uses `s ≥ 0`, equal to `t` or near it (`F` pays for the difference). The choice need only do no worse in the score than the fixed `p` compared with and than own experience (`1`). -/
theorem integral_loss_law_le {v : J → ℝ} {vm δ w₁ : ℝ} (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {w : J → ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j)
    (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1) (a : J → ℝ) (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {t : J → Ω → ℝ}
    (hi : iIndepFun (fun j ω => (e j ω, t j ω)) P) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v j)
    (hq : ∀ j, MemLp (fun ω => e j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω) (tm : ∀ j, ∫ ω, t j ω ∂P = v j) (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2)
    {s : J → Ω → ℝ} (s0 : ∀ j ω, 0 ≤ s j ω) (st : ∀ ω, ∑ j, s j ω ≤ ∑ j, t j ω) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) {p : ℝ}
    (hbest : ∀ ω, score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => s j ω) (ph ω)
      ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => s j ω) p)
    (hown : ∀ ω, score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => s j ω) (ph ω)
      ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => s j ω) 1)
    {F : Ω → ℝ} (iF : Integrable F P) (hF : ∀ ω, 2 * ∑ j, (shrink w (ph ω) j - shrink w p j) * (1 - ∑ k, u k j ^ 2) * (s j ω - t j ω) ≤ F ω) :
    ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) (ph ω) ∂P
      ≤ ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) p ∂P
        + (2 * (1 + √2) * √(spreadCost δ) + 4 * √κ) * √(vm * ∑ j, v j) + 6 * vm * Fintype.card q + ∫ ω, F ω ∂P := by
  set V := ∑ j, v j with hV
  have V0 : 0 ≤ V := sum_nonneg fun j _ => hv j
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have it : ∀ j, Integrable (t j) P := fun j => by
    refine ((h2 j).integrable_sq.sub ((hq j).integrable one_le_two)).congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  -- the size of the adjustments
  set S : Ω → ℝ := fun ω => ∑ j, t j ω with hS
  set X : Ω → ℝ := fun ω => ∑ j, e j ω ^ 2 with hX
  have S0 : ∀ ω, 0 ≤ S ω := fun ω => sum_nonneg fun j _ => t0 j ω
  have X0 : ∀ ω, 0 ≤ X ω := fun ω => sum_nonneg fun j _ => sq_nonneg _
  have iS : Integrable S P := integrable_finsetSum _ fun j _ => it j
  have iX : Integrable X P := integrable_finsetSum _ fun j _ => (h2 j).integrable_sq
  have ES : ∫ ω, S ω ∂P = V := by simp only [hS]; rw [integral_finsetSum _ fun j _ => it j]; simp only [tm, hV]
  have EX : ∫ ω, X ω ∂P = V := by simp only [hX]; rw [integral_finsetSum _ fun j _ => (h2 j).integrable_sq]; simp only [m2, hV]
  have r2 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have r2' : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set Y : Ω → ℝ := fun ω => √(2 * S ω) + √(X ω) with hY
  have sqL : ∀ {f : Ω → ℝ}, (∀ ω, 0 ≤ f ω) → Integrable f P → MemLp (fun ω => √(f ω)) 2 P := fun {f} f0 hf => by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 (hf.congr (.of_forall fun ω => ?_))
    simp only [Real.sq_sqrt (f0 ω)]
  have Y2 : MemLp Y 2 P := (sqL (fun ω => mul_nonneg zero_le_two (S0 ω)) (iS.const_mul 2)).add (sqL X0 iX)
  have EY : ∫ ω, Y ω ^ 2 ∂P ≤ (1 + √2) ^ 2 * V := by
    calc ∫ ω, Y ω ^ 2 ∂P ≤ ∫ ω, (1 + √2) * (√2 * S ω) + (1 + √2) * X ω ∂P := by
          refine integral_mono Y2.integrable_sq (((iS.const_mul _).const_mul _).add (iX.const_mul _)) fun ω => ?_
          simp only [hY, Real.sqrt_mul zero_le_two]
          have b1 := Real.mul_self_sqrt (S0 ω)
          have b2 := Real.mul_self_sqrt (X0 ω)
          set x := √(S ω); set z := √(X ω)
          rw [← b1, ← b2]
          have : 0 ≤ √2 * (x - z) ^ 2 := by positivity
          nlinarith
      _ = _ := by rw [integral_add ((iS.const_mul _).const_mul _) (iX.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, ES, EX]; ring
  have key := integral_loss_path_le (u := u) (e := e) (s := s) (d := fun _ _ => 0) (g := fun _ _ => 0) (ph := ph) (p := p) hu h1 hlo hhi d0 d1 a hv hvm hm hκ hi h2 m0 m2 hq t0 tm m4
    (fun _ => memLp_const 0) (fun _ => memLp_const 0) hph (by simpa only [add_zero] using hbest) Y2 EY (fun ω => by
      have k := sqrt_shrink_level_le (lev_le_one hu) (fun b => by rw [sum_sq_rest hu]; linarith [sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (∑ i, u k i * b i)]) hw a (fun j => e j ω)
        (fun _ => 0) (fun j => s0 j ω) (hph ω).1 (hph ω).2 (by simpa only [add_zero] using hown ω)
      simp only [zero_pow two_ne_zero, sum_const_zero, Real.sqrt_zero, add_zero] at k
      exact k.trans (add_le_add_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (st ω) zero_le_two)) _)) iF
    fun ω => by simpa only [mul_zero, zero_mul, sub_zero, mul_assoc] using hF ω
  simp only [add_zero] at key
  have c2 : √((1 + √2) ^ 2 * V) * √(vm * spreadCost δ) = (1 + √2) * √(spreadCost δ) * √(vm * V) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hm, Real.sqrt_mul hm]; ring
  rw [mul_assoc 2 √((1 + √2) ^ 2 * V), c2] at key
  linarith

/-! ### Equal volumes -/

omit [Fintype J] in
/-- Every number in `[0, 1]` is the credibility of some `k`. -/
lemma exists_shrink_eq {w : J → ℝ} (hw : ∀ j, 0 < w j) (o : J) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) : ∃ p, 0 ≤ p ∧ p ≤ 1 ∧ shrink w p o = c := by
  have wo := hw o
  have D : 0 < 1 - c + c * w o := shrink_denom_pos (w := fun _ : Unit => w o) (fun _ => wo) c0 c1 ()
  refine ⟨(1 - c) / (1 - c + c * w o), div_nonneg (by linarith) D.le, (div_le_one D).2 (by nlinarith), ?_⟩
  have e1 : 1 - (1 - c) / (1 - c + c * w o) = c * w o / (1 - c + c * w o) := by rw [eq_div_iff D.ne', sub_mul, div_mul_cancel₀ _ D.ne']; ring
  have e2 : c * w o / (1 - c + c * w o) + (1 - c) / (1 - c + c * w o) * w o = w o / (1 - c + c * w o) := by rw [div_mul_eq_mul_div, ← add_div]; congr 1; ring
  rw [shrink, e1, e2, div_div_div_cancel_right₀ D.ne', mul_div_cancel_right₀ _ wo.ne']

/-- One credibility `d` with the least `d²B − 2dS` over `[0, 1]`: `dB ≤ S`. -/
lemma best_mul_le {d B S : ℝ} (d1 : d ≤ 1) (B0 : 0 ≤ B) (S0 : 0 ≤ S) (h : ∀ c, 0 ≤ c → c ≤ 1 → d ^ 2 * B - 2 * (d * S) ≤ c ^ 2 * B - 2 * (c * S)) : d * B ≤ S := by
  rcases le_total B S with l | l
  · nlinarith
  rcases B0.eq_or_lt with b | b
  · rw [← b, mul_zero]; exact S0
  have k := h (S / B) (div_nonneg S0 B0) ((div_le_one b).2 l)
  have k2 : (S / B) ^ 2 * B - 2 * (S / B * S) = -S ^ 2 / B := by field_simp; ring
  rw [k2, le_div_iff₀ b] at k
  nlinarith [sq_nonneg (d * B - S)]

omit [DecidableEq q] in
/-- **In every data set, equal volumes**: what the best score can lose to a fixed `p`, `c` its credibility. The first two terms and `2c(H − G)` have mean zero. -/
lemma loss_le_equal {u : q → J → ℝ} (hu1 : ∀ j, ∑ k, u k j ^ 2 ≤ 1) (hr : ∀ b : J → ℝ, ∑ j, rest u b j ^ 2 ≤ ∑ j, b j ^ 2) {w : J → ℝ} (hw : ∀ j, 0 < w j) (o : J)
    (one : ∀ p j, shrink w p j = shrink w p o) (a e : J → ℝ) {t : J → ℝ} (ht : ∀ j, 0 ≤ t j) {ph p : ℝ} (g0 : 0 ≤ ph) (g1 : ph ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbest : ∀ p, 0 ≤ p → p ≤ 1 → score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u e j) t ph ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u e j) t p)
    {Z : ℝ} (z0 : 0 ≤ Z) (hZ : |∑ j, a j * e j| = Z * √(∑ j, a j ^ 2)) :
    loss w e (fun j => a j + rest u e j) ph ≤ loss w e (fun j => a j + rest u e j) p + 2 * shrink w p o * ∑ j, a j * e j + (2 * shrink w p o - 1) * ∑ j, (e j ^ 2 - t j)
      + 2 * ((√(∑ j, t j) + √(∑ j, e j ^ 2)) * Z) + |∑ j, (e j ^ 2 - t j)| + 2 * shrink w p o * (∑ j, (∑ k, u k j ^ 2) * t j - ∑ k, (∑ i, u k i * e i) ^ 2)
      + 2 * ∑ k, (∑ i, u k i * e i) ^ 2 := by
  set h : J → ℝ := fun j => ∑ k, u k j ^ 2 with hh
  have h0 : ∀ j, 0 ≤ h j ∧ h j ≤ 1 := fun j => ⟨sum_nonneg fun _ _ => sq_nonneg _, hu1 j⟩
  set x : J → ℝ := fun j => a j + rest u e j with hx
  set d := shrink w ph o with hd
  have d0 : 0 ≤ d := shrink_nonneg hw g0 g1 o
  have d1 : d ≤ 1 := shrink_le_one hw g0 g1 o
  set c := shrink w p o
  set A := ∑ j, a j * e j with hA
  set Q := ∑ j, (e j ^ 2 - t j) with hQ
  set H := ∑ j, h j * t j with hH
  set G := ∑ k, (∑ i, u k i * e i) ^ 2 with hG
  set n := √(∑ j, a j ^ 2)
  set B := ∑ j, x j ^ 2 with hB
  set S' := ∑ j, t j * (1 - h j) with hS'
  have B0 : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have S1 : 0 ≤ S' ∧ S' ≤ ∑ j, t j := ⟨sum_nonneg fun j _ => mul_nonneg (ht j) (by linarith [(h0 j).2]), sum_le_sum fun j _ => mul_le_of_le_one_right (ht j) (by linarith [(h0 j).1])⟩
  have sc : ∀ p', score w h x t p' = shrink w p' o ^ 2 * B - 2 * (shrink w p' o * S') := fun p' => by
    simp only [score, one p', mul_pow, ← mul_sum]; ring
  have G0 : 0 ≤ G := sum_nonneg fun _ _ => sq_nonneg _
  have H0 : 0 ≤ H := sum_nonneg fun j _ => mul_nonneg (h0 j).1 (ht j)
  have opt : d * B ≤ S' := best_mul_le d1 B0 S1.1 fun c' c0 c1 => by
    obtain ⟨p', a1, a2, a3⟩ := exists_shrink_eq hw o c0 c1
    have := hbest p' a1 a2
    rwa [sc, sc, a3] at this
  have small : d * n ≤ √(∑ j, t j) + √(∑ j, e j ^ 2) := by
    have R0 : 0 ≤ ∑ j, rest u e j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have r1 : n ≤ √B + √(∑ j, rest u e j ^ 2) := by
      refine Real.sqrt_le_left (by positivity) |>.2 ?_
      have cs := abs_le_of_sq_le_sq (a := ∑ j, x j * rest u e j) (b := √B * √(∑ j, rest u e j ^ 2))
        (by rw [mul_pow, Real.sq_sqrt B0, Real.sq_sqrt R0]; exact sum_mul_sq_le_sq_mul_sq _ _ _) (by positivity)
      have e1 : ∑ j, a j ^ 2 = B + ∑ j, rest u e j ^ 2 - 2 * ∑ j, x j * rest u e j := by
        rw [hB, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by simp only [hx]; ring
      rw [e1, add_sq, Real.sq_sqrt B0, Real.sq_sqrt R0]
      linarith [neg_abs_le (∑ j, x j * rest u e j)]
    have r3 : d * √B ≤ √(∑ j, t j) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt B0]; nlinarith [S1.2]
    have r2 := Real.sqrt_le_sqrt (hr e)
    have r4 := mul_le_mul_of_nonneg_left r1 d0
    have r5 : d * √(∑ j, rest u e j ^ 2) ≤ √(∑ j, rest u e j ^ 2) := mul_le_of_le_one_left (Real.sqrt_nonneg _) d1
    linarith
  have cr : -(d * A) ≤ (√(∑ j, t j) + √(∑ j, e j ^ 2)) * Z := by
    have k1 := mul_le_mul_of_nonneg_right small z0
    have k2 := mul_le_mul_of_nonneg_left (neg_abs_le A) d0
    rw [hZ] at k2
    linarith
  have qq : -((2 * d - 1) * Q) ≤ |Q| := by
    have : |2 * d - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have := mul_le_mul_of_nonneg_right this (abs_nonneg Q)
    rw [← abs_mul, one_mul] at this
    linarith [neg_abs_le ((2 * d - 1) * Q)]
  have A5 := loss_eq_score w h x e t ph
  have A6 := loss_eq_score w h x e t p
  have A7 := hbest p hp0 hp1
  have A8 : ∑ j, (e j * x j - t j * (1 - h j)) = A + Q - G + H := by
    have k1 : ∑ j, e j * ∑ k, u k j * ∑ i, u k i * e i = G := by
      have : ∀ j, e j * ∑ k, u k j * ∑ i, u k i * e i = ∑ k, u k j * e j * ∑ i, u k i * e i := fun j => by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      simp only [this, hG]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => by rw [← sum_mul, sq]
    rw [← k1, hA, hQ, hH, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [hx, rest]; ring
  simp only [one ph, one p, ← mul_sum] at A5 A6
  rw [A8] at A5 A6
  have g1 : d * (G - H) ≤ G := by nlinarith
  linarith

/-- **Equal volumes: a smaller constant.** All credibilities are one number, and the bound of `integral_loss_law_le` becomes `(4 + √κ)·√(vm·V) + 2q·vm`: at most `6√J` cohorts' noise and 2 for every claims
law with a variance. Here `ph` is the best of all `p`. -/
theorem integral_loss_law_equal_le [Nonempty J] {v : J → ℝ} {vm : ℝ} (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {w : J → ℝ} (hw : ∀ j, 0 < w j) (he : ∀ i j, w i = w j)
    (a : J → ℝ) (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {t : J → Ω → ℝ}
    (hi : iIndepFun (fun j ω => (e j ω, t j ω)) P) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v j)
    (hq : ∀ j, MemLp (fun ω => e j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω) (tm : ∀ j, ∫ ω, t j ω ∂P = v j) (m4 : ∀ j, ∫ ω, (e j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2)
    {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 → score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => t j ω) (ph ω)
      ≤ score w (fun j => ∑ k, u k j ^ 2) (fun j => a j + rest u (fun i => e i ω) j) (fun j => t j ω) p) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) (ph ω) ∂P
      ≤ ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) p ∂P + (4 + √κ) * √(vm * ∑ j, v j) + 2 * vm * Fintype.card q := by
  set V := ∑ j, v j with hV
  have V0 : 0 ≤ V := sum_nonneg fun j _ => hv j
  have hie : iIndepFun e P := hi.comp (fun _ y => y.1) fun j => by fun_prop
  have it : ∀ j, Integrable (t j) P := fun j => by
    refine ((h2 j).integrable_sq.sub ((hq j).integrable one_le_two)).congr (.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  set h : J → ℝ := fun j => ∑ k, u k j ^ 2 with hh
  have h0 : ∀ j, 0 ≤ h j ∧ h j ≤ 1 := fun j => ⟨sum_nonneg fun _ _ => sq_nonneg _, lev_le_one hu j⟩
  let o : J := Classical.arbitrary J
  have one : ∀ p j, shrink w p j = shrink w p o := fun p j => by simp only [shrink, he j o]
  set x : Ω → J → ℝ := fun ω j => a j + rest u (fun i => e i ω) j with hx
  have uv : ∀ k, ∑ j, u k j ^ 2 * v j ≤ vm := fun k => by
    have := hu k k
    simp only [← sq, ite_true] at this
    calc _ ≤ ∑ j, u k j ^ 2 * vm := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvm j) (sq_nonneg _)
      _ = vm := by rw [← sum_mul, this, one_mul]
  have linv : ∀ b : J → ℝ, MemLp (fun ω => ∑ i, b i * e i ω) 2 P ∧ ∫ ω, ∑ i, b i * e i ω ∂P = 0 ∧ ∫ ω, (∑ i, b i * e i ω) ^ 2 ∂P = ∑ i, b i ^ 2 * v i := fun b => by
    have m := memLp_finsetSum univ fun i (_ : i ∈ univ) => (h2 i).const_mul (b i)
    refine ⟨m, ?_, ?_⟩
    · rw [integral_finsetSum _ fun i _ => ((h2 i).integrable one_le_two).const_mul _]; simp [integral_const_mul, m0]
    · have k1 : ∀ ω, (∑ i, b i * e i ω) ^ 2 = ∑ j, b j * ((∑ i, b i * e i ω) * e j ω) := fun ω => by
        rw [sq, mul_sum]; exact sum_congr rfl fun j _ => by ring
      simp only [k1]
      rw [integral_finsetSum _ fun j _ => (integrable_mul₂ m (h2 j)).const_mul _]
      simp only [integral_const_mul, integral_lin_mul_own hie h2 m0 m2]
      exact sum_congr rfl fun j _ => by ring
  -- the levels' noise and the noise of the squares
  set A : Ω → ℝ := fun ω => ∑ j, a j * e j ω with hA
  set G : Ω → ℝ := fun ω => ∑ k, (∑ i, u k i * e i ω) ^ 2 with hG
  set H : Ω → ℝ := fun ω => ∑ j, h j * t j ω with hH
  set Q : Ω → ℝ := fun ω => ∑ j, (e j ω ^ 2 - t j ω) with hQ
  have sumh : ∀ b : J → ℝ, ∑ j, h j * b j = ∑ k, ∑ j, u k j ^ 2 * b j := fun b => by
    simp only [hh, sum_mul]; exact sum_comm
  have iG : Integrable G P := integrable_finsetSum _ fun k _ => (linv (u k)).1.integrable_sq
  have iH : Integrable H P := integrable_finsetSum _ fun j _ => (it j).const_mul _
  have EG : ∫ ω, G ω ∂P = ∑ j, h j * v j := by
    simp only [hG]; rw [integral_finsetSum _ fun k _ => (linv (u k)).1.integrable_sq, sumh]
    exact sum_congr rfl fun k _ => (linv (u k)).2.2
  have EH : ∫ ω, H ω ∂P = ∑ j, h j * v j := by
    simp only [hH]; rw [integral_finsetSum _ fun j _ => (it j).const_mul _]; simp only [integral_const_mul, tm]
  have hvq : ∑ j, h j * v j ≤ vm * Fintype.card q := by
    rw [sumh]; refine (sum_le_sum fun k _ => uv k).trans (le_of_eq ?_); rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]
  have Q2 : MemLp Q 2 P := memLp_finsetSum univ fun j _ => hq j
  have qz : ∀ j, ∫ ω, e j ω ^ 2 - t j ω ∂P = 0 := fun j => by rw [integral_sub (h2 j).integrable_sq (it j), m2, tm, sub_self]
  have Q0 : ∫ ω, Q ω ∂P = 0 := by simp only [hQ]; rw [integral_finsetSum _ fun j _ => (hq j).integrable one_le_two]; simp [qz]
  have Qv : ∫ ω, Q ω ^ 2 ∂P ≤ κ * (vm * V) := by
    have ind : iIndepFun (fun j ω => e j ω ^ 2 - t j ω) P := hi.comp (fun j y => y.1 ^ 2 - y.2) fun j => by fun_prop
    have k1 : ∀ ω, Q ω ^ 2 = ∑ j, (∑ i, 1 * (e i ω ^ 2 - t i ω)) * (e j ω ^ 2 - t j ω) := fun ω => by simp only [hQ, one_mul]; rw [sq, mul_sum]
    have m := memLp_finsetSum univ fun i (_ : i ∈ univ) => (hq i).const_mul (1 : ℝ)
    simp only [k1]
    rw [integral_finsetSum _ fun j _ => integrable_mul₂ m (hq j)]
    have k2 := fun j => integral_lin_mul_own (v := fun j => ∫ ω, (e j ω ^ 2 - t j ω) ^ 2 ∂P) ind hq qz (fun j => rfl) j fun _ => (1 : ℝ)
    simp only [k2]
    simp only [one_mul]
    refine (sum_le_sum fun j _ => m4 j).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    rw [hV, mul_sum]
    exact sum_le_sum fun j _ => by nlinarith [mul_le_mul_of_nonneg_right (hvm j) (hv j)]
  have absQ : ∫ ω, |Q ω| ∂P ≤ √κ * √(vm * V) := by
    rw [← Real.sqrt_mul hκ]; exact integral_le_sqrt (M := fun ω => |Q ω|) Q2.abs (by simpa only [sq_abs] using Qv)
  -- sizes
  set S : Ω → ℝ := fun ω => ∑ j, t j ω with hS
  set X : Ω → ℝ := fun ω => ∑ j, e j ω ^ 2 with hX
  have S0 : ∀ ω, 0 ≤ S ω := fun ω => sum_nonneg fun j _ => t0 j ω
  have X0 : ∀ ω, 0 ≤ X ω := fun ω => sum_nonneg fun j _ => sq_nonneg _
  have iS : Integrable S P := integrable_finsetSum _ fun j _ => it j
  have iX : Integrable X P := integrable_finsetSum _ fun j _ => (h2 j).integrable_sq
  have ES : ∫ ω, S ω ∂P = V := by simp only [hS]; rw [integral_finsetSum _ fun j _ => it j]; simp only [tm, hV]
  have EX : ∫ ω, X ω ∂P = V := by simp only [hX]; rw [integral_finsetSum _ fun j _ => (h2 j).integrable_sq]; simp only [m2, hV]
  have sqL : ∀ {f : Ω → ℝ}, (∀ ω, 0 ≤ f ω) → Integrable f P → MemLp (fun ω => √(f ω)) 2 P := fun {f} f0 hf => by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2 (hf.congr (.of_forall fun ω => ?_))
    simp only [Real.sq_sqrt (f0 ω)]
  set Y : Ω → ℝ := fun ω => √(S ω) + √(X ω) with hY
  have Y2 : MemLp Y 2 P := (sqL S0 iS).add (sqL X0 iX)
  have EY : ∫ ω, Y ω ^ 2 ∂P ≤ 2 ^ 2 * V := by
    calc ∫ ω, Y ω ^ 2 ∂P ≤ ∫ ω, 2 * S ω + 2 * X ω ∂P := by
          refine integral_mono Y2.integrable_sq ((iS.const_mul _).add (iX.const_mul _)) fun ω => ?_
          simp only [hY]
          nlinarith [Real.sq_sqrt (S0 ω), Real.sq_sqrt (X0 ω), sq_nonneg (√(S ω) - √(X ω))]
      _ = _ := by rw [integral_add (iS.const_mul _) (iX.const_mul _), integral_const_mul, integral_const_mul, ES, EX]; ring
  set n := √(∑ j, a j ^ 2) with hn
  have n0 : 0 ≤ n := Real.sqrt_nonneg _
  have n2 : n ^ 2 = ∑ j, a j ^ 2 := Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
  set Z : Ω → ℝ := fun ω => |A ω| / n with hZ
  have Z2 : MemLp Z 2 P := by
    have : MemLp (fun ω => n⁻¹ * |A ω|) 2 P := (linv a).1.abs.const_mul n⁻¹
    simpa only [hZ, div_eq_mul_inv, mul_comm _ n⁻¹] using this
  have EZ : ∫ ω, Z ω ^ 2 ∂P ≤ vm := by
    simp only [hZ, div_pow, sq_abs]
    rw [integral_div, (linv a).2.2]
    rcases n0.eq_or_lt with h | h
    · rw [← h]; simpa using hm
    · rw [div_le_iff₀ (by positivity), n2, mul_sum]; exact sum_le_sum fun j _ => by nlinarith [mul_le_mul_of_nonneg_left (hvm j) (sq_nonneg (a j))]
  have hA0 : ∀ ω, n = 0 → A ω = 0 := fun ω h => by
    rw [h, zero_pow two_ne_zero, eq_comm, sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at n2
    exact sum_eq_zero fun j hj => by rw [pow_eq_zero_iff two_ne_zero |>.1 (n2 j hj), zero_mul]
  have cross := integral_mul_le_sqrt Y2 Z2 EY EZ
  have ro : MemLp (fun ω => fun j => x ω j) 2 P := by
    refine MemLp.of_eval fun j => (memLp_const (a j)).add ((h2 j).sub (memLp_finsetSum univ fun k _ => (linv (u k)).1.const_mul _))
  have lo : Integrable (fun ω => loss w (fun j => e j ω) (x ω) p) P :=
    integrable_finsetSum _ fun j _ => MemLp.integrable_sq ((h2 j).sub (MemLp.const_mul (ro.eval j) _))
  set c := shrink w p o
  have iA : Integrable A P := (linv a).1.integrable one_le_two
  have iQ : Integrable Q P := Q2.integrable one_le_two
  have dom : ∀ ω, loss w (fun j => e j ω) (x ω) (ph ω) ≤ loss w (fun j => e j ω) (x ω) p + 2 * c * A ω + (2 * c - 1) * Q ω + 2 * (Y ω * Z ω) + |Q ω| + 2 * c * (H ω - G ω) + 2 * G ω := fun ω =>
    loss_le_equal (lev_le_one hu) (fun b => by rw [sum_sq_rest hu]; linarith [sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (∑ i, u k i * b i)]) hw o one a (fun j => e j ω) (fun j => t0 j ω)
      (hph ω).1 (hph ω).2 hp0 hp1 (hbest ω) (div_nonneg (abs_nonneg _) n0) (by
        rcases n0.eq_or_lt with l | l
        · have := hA0 ω l.symm
          simp only [hA] at this
          rw [this, abs_zero, ← hn, ← l, mul_zero]
        · exact (div_mul_cancel₀ _ l.ne').symm)
  have iYZ := (integrable_mul₂ Y2 Z2).const_mul 2
  have il1 := integrable_add₂ lo (iA.const_mul (2 * c))
  have il2 := integrable_add₂ il1 (iQ.const_mul (2 * c - 1))
  have il3 := integrable_add₂ il2 iYZ
  have il4 := integrable_add₂ il3 iQ.abs
  have il5 := integrable_add₂ il4 ((integrable_sub₂ iH iG).const_mul (2 * c))
  have main := integral_mono_of_nonneg (μ := P) (.of_forall fun ω => (sum_nonneg fun _ _ => sq_nonneg _ : (0 : ℝ) ≤ loss w (fun j => e j ω) (x ω) (ph ω)))
    (integrable_add₂ il5 (iG.const_mul 2)) (.of_forall dom)
  refine main.trans ?_
  rw [integral_add il5 (iG.const_mul 2), integral_add il4 ((integrable_sub₂ iH iG).const_mul _), integral_add il3 iQ.abs, integral_add il2 iYZ, integral_add il1 (iQ.const_mul _),
    integral_add lo (iA.const_mul _), integral_const_mul (2 * c), integral_const_mul (2 * c - 1), integral_const_mul 2, integral_const_mul (2 * c), integral_const_mul 2, integral_sub iH iG,
    (linv a).2.1, Q0, EG, EH]
  have c2 : √(2 ^ 2 * V) * √vm = 2 * √(vm * V) := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_mul hm]; ring
  rw [c2] at cross
  linarith

/-! ### Volumes and levels -/

/-- What choosing `k` can cost, in cohorts' noise and apart from the 6 for the fitted average: `(2(1 + √2)√spreadCost + 4√κ)·√J` when all noise variances are equal. -/
noncomputable def lawCost (δ κ : ℝ) : ℝ := 2 * (1 + √2) * √(spreadCost δ) + 4 * √κ

/-- **The same in volumes and levels**, with the volume-weighted average of the same data: cohort `j`'s own mean has variance `v j/w j`; `t j` is its own unbiased estimate of `v j`, `s j` the one used. -/
theorem integral_ownScore_law_le [DecidableEq J] {w μ v : J → ℝ} {vm δ w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j) (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1)
    (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {ε t : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, t j ω)) P) (h2 : ∀ j, MemLp (ε j) 2 P)
    (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v j / w j) (hq : ∀ j, MemLp (fun ω => w j * ε j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω)
    (tm : ∀ j, ∫ ω, t j ω ∂P = v j) (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2)
    {s : J → Ω → ℝ} (s0 : ∀ j ω, 0 ≤ s j ω) (st : ∀ ω, ∑ j, s j ω ≤ ∑ j, t j ω) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) {p : ℝ}
    (hbest : ∀ ω, ownScore w (fun j => μ j + ε j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => μ j + ε j ω) (fun j => s j ω) p)
    (hown : ∀ ω, ownScore w (fun j => μ j + ε j ω) (fun j => s j ω) (ph ω) ≤ ownScore w (fun j => μ j + ε j ω) (fun j => s j ω) 1)
    {F : Ω → ℝ} (iF : Integrable F P) (hF : ∀ ω, 2 * ∑ j, (shrink w (ph ω) j - shrink w p j) * (1 - w j / ∑ i, w i) * (s j ω - t j ω) ≤ F ω) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) p j - μ j) ^ 2 ∂P + lawCost δ κ * √(vm * ∑ j, v j) + 6 * vm + ∫ ω, F ω ∂P := by
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  rcases isEmpty_or_nonempty J with ne | ne
  · have F0 : 0 ≤ ∫ ω, F ω ∂P := integral_nonneg fun ω => by simpa using hF ω
    simp only [univ_eq_empty, sum_empty, mul_zero, Real.sqrt_zero, integral_zero]; linarith
  have sq' : ∀ j, √(w j) ^ 2 = w j := fun j => Real.sq_sqrt (hw j).le
  have key := integral_loss_law_le (u := volCol w) (e := fun j ω => √(w j) * ε j ω) (t := t) (s := s) (ph := ph) (p := p) (volCol_orth hw) h1 hlo hhi d0 d1
    (fun j => √(w j) * (μ j - wAvg w μ)) hv hvm hm hκ (hi.comp (fun j y => (√(w j) * y.1, y.2)) fun j => by fun_prop)
    (fun j => (h2 j).const_mul _) (fun j => by rw [integral_const_mul, m0, mul_zero])
    (fun j => by simp only [mul_pow, sq']; rw [integral_const_mul, m2, mul_div_cancel₀ _ (hw j).ne']) (fun j => by simpa only [mul_pow, sq'] using hq j) t0 tm
    (fun j => by simpa only [mul_pow, sq'] using m4 j) s0 st hph
    (fun ω => by rw [score_volCol hw, score_volCol hw]; exact hbest ω) (fun ω => by rw [score_volCol hw, score_volCol hw]; exact hown ω) iF
    fun ω => by simpa only [volCol_sq hw] using hF ω
  simpa only [loss_volCol hw, Fintype.card_unit, Nat.cast_one, mul_one, lawCost] using key

/-- **Equal volumes, in the units of the tariff**: `4 + √κ`, at most 6, in place of `lawCost`. -/
theorem integral_ownScore_law_equal_le [DecidableEq J] {w μ v : J → ℝ} {vm : ℝ} (hw : ∀ j, 0 < w j) (he : ∀ i j, w i = w j)
    (hv : ∀ j, 0 ≤ v j) (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hκ : 0 ≤ κ) {ε t : J → Ω → ℝ} (hi : iIndepFun (fun j ω => (ε j ω, t j ω)) P) (h2 : ∀ j, MemLp (ε j) 2 P)
    (m0 : ∀ j, ∫ ω, ε j ω ∂P = 0) (m2 : ∀ j, ∫ ω, ε j ω ^ 2 ∂P = v j / w j) (hq : ∀ j, MemLp (fun ω => w j * ε j ω ^ 2 - t j ω) 2 P) (t0 : ∀ j ω, 0 ≤ t j ω)
    (tm : ∀ j, ∫ ω, t j ω ∂P = v j) (m4 : ∀ j, ∫ ω, (w j * ε j ω ^ 2 - t j ω) ^ 2 ∂P ≤ κ * v j ^ 2) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1)
    (hbest : ∀ ω p, 0 ≤ p → p ≤ 1 → ownScore w (fun j => μ j + ε j ω) (fun j => t j ω) (ph ω) ≤ ownScore w (fun j => μ j + ε j ω) (fun j => t j ω) p)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + ε j ω) (wAvg w fun j => μ j + ε j ω) p j - μ j) ^ 2 ∂P + (4 + √κ) * √(vm * ∑ j, v j) + 2 * vm := by
  rcases isEmpty_or_nonempty J with ne | ne
  · simp only [univ_eq_empty, sum_empty, mul_zero, Real.sqrt_zero, integral_zero]; linarith
  have sq' : ∀ j, √(w j) ^ 2 = w j := fun j => Real.sq_sqrt (hw j).le
  have key := integral_loss_law_equal_le (u := volCol w) (e := fun j ω => √(w j) * ε j ω) (t := t) (ph := ph) (p := p) (volCol_orth hw) hw he
    (fun j => √(w j) * (μ j - wAvg w μ)) hv hvm hm hκ (hi.comp (fun j y => (√(w j) * y.1, y.2)) fun j => by fun_prop)
    (fun j => (h2 j).const_mul _) (fun j => by rw [integral_const_mul, m0, mul_zero])
    (fun j => by simp only [mul_pow, sq']; rw [integral_const_mul, m2, mul_div_cancel₀ _ (hw j).ne']) (fun j => by simpa only [mul_pow, sq'] using hq j) t0 tm
    (fun j => by simpa only [mul_pow, sq'] using m4 j) hph
    (fun ω p a b => by rw [score_volCol hw, score_volCol hw]; exact hbest ω p a b) hp0 hp1
  simpa only [loss_volCol hw, Fintype.card_unit, Nat.cast_one, mul_one] using key

/-- **From the claims history, any law with a variance.** Cohorts independent of each other, each with the same number `n ≥ 2` of independent years `x j t` of equal volume `w j/n`; own noise estimate from the
spread of the years. No kurtosis and no fourth moment: a finite variance of each year is all that is used. -/
theorem integral_ownScore_years_law_le [DecidableEq J] {T : Type*} [Fintype T] (hT : 1 < Fintype.card T) {w μ v : J → ℝ} {vm δ w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j)
    (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1) {x : J → T → Ω → ℝ} {τ : J → T → ℝ} (hv : ∀ j, v j = w j * ((∑ t, τ j t) / Fintype.card T ^ 2)) (v0 : ∀ j, 0 ≤ v j)
    (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hJ : iIndepFun (fun j ω t => x j t ω) P) (hi : ∀ j, iIndepFun (x j) P) (h2 : ∀ j t, MemLp (x j t) 2 P) (m0 : ∀ j t, ∫ ω, x j t ω ∂P = 0)
    (m2 : ∀ j t, ∫ ω, x j t ω ^ 2 ∂P = τ j t) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) {p : ℝ}
    (hbest : ∀ ω, ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * yearVar fun t => μ j + x j t ω) (ph ω)
        ≤ ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * yearVar fun t => μ j + x j t ω) p)
    (hown : ∀ ω, ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * yearVar fun t => μ j + x j t ω) (ph ω)
        ≤ ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * yearVar fun t => μ j + x j t ω) 1) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (wAvg w fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (wAvg w fun j => μ j + (∑ t, x j t ω) / Fintype.card T) p j - μ j) ^ 2 ∂P
        + lawCost δ (2 * Fintype.card T / (Fintype.card T - 1)) * √(vm * ∑ j, v j) + 6 * vm := by
  have n1 : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have Y := fun j => years_sq hT (hi j) (h2 j) (m0 j) (m2 j)
  have he : ∀ j, MemLp (fun ω => (∑ t, x j t ω) / Fintype.card T) 2 P := fun j => by
    simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun t _ => h2 j t).const_mul (Fintype.card T : ℝ)⁻¹
  simp only [yearVar_add _ hT] at hbest hown
  have key := integral_ownScore_law_le (μ := μ) (ε := fun j ω => (∑ t, x j t ω) / Fintype.card T) (t := fun j ω => w j * yearVar fun t => x j t ω) (s := fun j ω => w j * yearVar fun t => x j t ω)
    (κ := 2 * Fintype.card T / (Fintype.card T - 1)) h1 hlo hhi d0 d1 v0 hvm hm (by have := sub_pos.2 n1; positivity)
    (hJ.comp (fun j y => ((∑ t, y t) / Fintype.card T, w j * yearVar y)) fun j => by unfold yearVar; fun_prop) he (fun j => ?_) (fun j => ?_) (fun j => ?_)
    (fun j ω => mul_nonneg (hw j).le (yearVar_nonneg _ hT)) (fun j => ?_) (fun j => ?_) (fun j ω => mul_nonneg (hw j).le (yearVar_nonneg _ hT)) (fun _ => le_rfl) hph hbest hown
    (F := fun _ => 0) (integrable_const _) fun ω => by simp
  · simpa using key
  · rw [integral_div, integral_finsetSum _ fun t _ => (h2 j t).integrable one_le_two]; simp [m0]
  · rw [(Y j).2.1, hv, mul_div_cancel_left₀ _ (hw j).ne']
  · simpa only [mul_sub] using (Y j).1.const_mul (w j)
  · rw [integral_const_mul, (Y j).2.2.1, hv]
  · have : ∀ ω, (w j * ((∑ t, x j t ω) / Fintype.card T) ^ 2 - w j * yearVar fun t => x j t ω) ^ 2
        = w j ^ 2 * (((∑ t, x j t ω) / Fintype.card T) ^ 2 - yearVar fun t => x j t ω) ^ 2 := fun ω => by ring
    simp only [this]
    rw [integral_const_mul, hv, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Y j).2.2.2 (sq_nonneg _)

end Credibility.KPrice
