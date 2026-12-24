import Credibility.Selection.ScorePrice
/-!
# When the error has one valley in `k` (Finding 169)

The mean total error as a function of `k` falls and then rises, once, for all levels, if the largest volume is at most **four** times the smallest (`error_le_max`).
For every larger ratio some portfolio with enough cohorts has two valleys (`exists_two_valleys`). The border is a fact about the volumes, which the actuary knows.
-/

open Finset MeasureTheory ProbabilityTheory
open Credibility.KPrice

namespace Credibility.OneValley

variable {J : Type*} [Fintype J]

/-- Mean total error at `k`, up to a constant, in units of the noise variance: cohort `j` has volume `w j`, squared distance to the reference `b j` in own-noise units,
and noise weight `n j ≥ 0`: `n = 1` for a given tariff, `n j = 1 − w j/Σw` for the volume-weighted average of the same data. -/
noncomputable def err (w b n : J → ℝ) (k : ℝ) : ℝ := ∑ j, ((k / (w j + k)) ^ 2 * b j + n j * (w j / (w j + k)) ^ 2)

/-- What the levels gain by less shrinkage, and what the noise costs. -/
noncomputable def gain (w b : J → ℝ) (k : ℝ) : ℝ := ∑ j, b j * (w j * k / (w j + k) ^ 3)
/-- See `gain`. -/
noncomputable def cost (w n : J → ℝ) (k : ℝ) : ℝ := ∑ j, n j * (w j ^ 2 / (w j + k) ^ 3)

/-- **`err` is the mean total error** of the rates at `k` with independent cohorts and any claims law, in units of the noise variance `v` and up to a constant:
`a` is the levels' distance to the reference, `h j = Σₖ uₖⱼ²` cohort `j`'s own weight in it (`u` empty: a given tariff; `u = √w/√Σw`: the volume-weighted average). -/
theorem integral_loss_eq_err {q Ω : Type*} [Fintype q] [DecidableEq q] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {u : q → J → ℝ}
    (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) {e : J → Ω → ℝ} {v : ℝ} (hv : v ≠ 0) (hi : iIndepFun e P) (h2 : ∀ j, MemLp (e j) 2 P)
    (m0 : ∀ j, ∫ ω, e j ω ∂P = 0) (m2 : ∀ j, ∫ ω, e j ω ^ 2 ∂P = v) {w : J → ℝ} (hw : ∀ j, 0 < w j) (a : J → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ∫ ω, loss w (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) (1 / (1 + k)) ∂P
      = v * (err w (fun j => a j ^ 2 / v) (fun j => 1 - ∑ l, u l j ^ 2) k + ∑ j, ∑ l, u l j ^ 2) := by
  classical
  have hE : ∀ l, MemLp (fun ω => ∑ i, u l i * e i ω) 2 P := fun l => memLp_finsetSum univ fun i _ => (h2 i).const_mul _
  have hr : ∀ j, MemLp (fun ω => rest u (fun i => e i ω) j) 2 P := fun j => (h2 j).sub (memLp_finsetSum univ fun l _ => (hE l).const_mul _)
  have hr0 : ∀ j, ∫ ω, rest u (fun i => e i ω) j ∂P = 0 := fun j => by
    simp only [rest]
    rw [integral_sub ((h2 j).integrable one_le_two) (integrable_finsetSum _ fun l _ => ((hE l).integrable one_le_two).const_mul _), m0,
      integral_finsetSum _ fun l _ => ((hE l).integrable one_le_two).const_mul _]
    simp only [integral_const_mul]
    simp [integral_finsetSum _ fun i _ => ((h2 i).integrable one_le_two).const_mul _, integral_const_mul, m0]
  -- `rest` is linear in the noise
  have lin : ∀ j ω, rest u (fun i => e i ω) j = ∑ i, ((if i = j then 1 else 0) - ∑ l, u l j * u l i) * e i ω := fun j ω => by
    simp only [rest, sub_mul, sum_sub_distrib, sum_mul, mul_sum]
    congr 1
    · simp
    · rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  have er : ∀ i j, ∫ ω, rest u (fun i => e i ω) j * e i ω ∂P = ((if i = j then 1 else 0) - ∑ l, u l j * u l i) * v := fun i j => by
    simp only [lin]; exact integral_lin_mul hi h2 m0 m2 i _
  have er' : ∀ j, ∫ ω, e j ω * rest u (fun i => e i ω) j ∂P = (1 - ∑ l, u l j ^ 2) * v := fun j => by
    simp only [mul_comm (e j _)]; rw [er]; simp [sq]
  have rr : ∀ j, ∫ ω, rest u (fun i => e i ω) j ^ 2 ∂P = (1 - ∑ l, u l j ^ 2) * v := fun j => by
    have k1 : ∀ ω, rest u (fun i => e i ω) j ^ 2 = e j ω * rest u (fun i => e i ω) j
        - ∑ l, u l j * ∑ i, u l i * (rest u (fun i => e i ω) j * e i ω) := fun ω => by
      have : ∑ l, u l j * ∑ i, u l i * (rest u (fun i => e i ω) j * e i ω) = rest u (fun i => e i ω) j * ∑ l, u l j * ∑ i, u l i * e i ω := by
        rw [mul_sum]; refine sum_congr rfl fun l _ => ?_
        rw [mul_left_comm, mul_sum (s := univ) (f := fun i => u l i * e i ω)]; congr 1; exact sum_congr rfl fun i _ => by ring
      rw [this, sq]; nth_rewrite 1 [rest]; ring
    have ii : ∀ i, Integrable (fun ω => rest u (fun i => e i ω) j * e i ω) P := fun i => integrable_mul₂ (hr j) (h2 i)
    have i3 : ∀ l, Integrable (fun ω => u l j * ∑ i, u l i * (rest u (fun i => e i ω) j * e i ω)) P := fun l =>
      (integrable_finsetSum _ fun i _ => (ii i).const_mul _).const_mul _
    simp only [k1]
    rw [integral_sub (integrable_mul₂ (h2 j) (hr j)) (integrable_finsetSum _ fun l _ => i3 l), er', integral_finsetSum _ fun l _ => i3 l]
    have z : ∀ l, ∫ ω, u l j * ∑ i, u l i * (rest u (fun i => e i ω) j * e i ω) ∂P = 0 := fun l => by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (ii i).const_mul _]
      simp only [integral_const_mul, er]
      have : ∑ i, u l i * (((if i = j then 1 else 0) - ∑ l', u l' j * u l' i) * v) = v * (u l j - ∑ l', u l' j * ∑ i, u l' i * u l i) := by
        simp only [mul_sum, sub_mul, mul_sub, sum_sub_distrib, sum_mul]
        congr 1
        · simp [mul_comm]
        · rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun l' _ => by ring
      rw [this]; simp [hu]
    simp [z]
  have sh : ∀ j, shrink w (1 / (1 + k)) j = k / (w j + k) := fun j => by
    have p1 : w j + k ≠ 0 := by have := hw j; positivity
    have p2 : 1 + k ≠ 0 := by positivity
    have e1 : 1 - 1 / (1 + k) = k / (1 + k) := by field_simp; ring
    have e2 : 1 - 1 / (1 + k) + 1 / (1 + k) * w j = (w j + k) / (1 + k) := by field_simp; ring
    rw [shrink, e2, e1]; field_simp
  have term : ∀ j, ∫ ω, (e j ω - shrink w (1 / (1 + k)) j * (a j + rest u (fun i => e i ω) j)) ^ 2 ∂P
      = v * ((k / (w j + k)) ^ 2 * (a j ^ 2 / v) + (1 - ∑ l, u l j ^ 2) * (w j / (w j + k)) ^ 2 + ∑ l, u l j ^ 2) := fun j => by
    set c := shrink w (1 / (1 + k)) j with hc
    have k1 : ∀ ω, (e j ω - c * (a j + rest u (fun i => e i ω) j)) ^ 2 = e j ω ^ 2 - 2 * c * (e j ω * rest u (fun i => e i ω) j)
        + c ^ 2 * rest u (fun i => e i ω) j ^ 2 + (c ^ 2 * a j ^ 2 + (2 * c ^ 2 * a j * rest u (fun i => e i ω) j - 2 * c * a j * e j ω)) := fun ω => by ring
    have i1 := (h2 j).integrable_sq
    have i2 := (integrable_mul₂ (h2 j) (hr j)).const_mul (2 * c)
    have i3 := (hr j).integrable_sq.const_mul (c ^ 2)
    have i4 := ((hr j).integrable one_le_two).const_mul (2 * c ^ 2 * a j)
    have i5 := ((h2 j).integrable one_le_two).const_mul (2 * c * a j)
    simp only [k1]
    rw [integral_add (integrable_add₂ (integrable_sub₂ i1 i2) i3) (integrable_add₂ (integrable_const _) (integrable_sub₂ i4 i5)),
      integral_add (integrable_sub₂ i1 i2) i3, integral_sub i1 i2, integral_add (integrable_const _) (integrable_sub₂ i4 i5), integral_sub i4 i5]
    simp only [integral_const_mul, m2, er', rr, hr0, m0]
    have cw : w j / (w j + k) = 1 - c := by have := hw j; rw [hc, sh]; field_simp; ring
    rw [cw, ← sh, ← hc]
    simp only [integral_const, probReal_univ, one_smul]; field_simp; ring
  simp only [loss]
  have int : ∀ j, Integrable (fun ω => (e j ω - shrink w (1 / (1 + k)) j * (a j + rest u (fun i => e i ω) j)) ^ 2) P := fun j =>
    ((h2 j).sub (((memLp_const (a j)).add (hr j)).const_mul _)).integrable_sq
  rw [integral_finsetSum _ fun j _ => int j]
  simp only [term, err, ← mul_sum, sum_add_distrib]

lemma hasDerivAt_err {w : J → ℝ} (hw : ∀ j, 0 < w j) (b n : J → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    HasDerivAt (err w b n) (2 * (gain w b k - cost w n k)) k := by
  have : ∀ j ∈ univ, HasDerivAt (fun k => (k / (w j + k)) ^ 2 * b j + n j * (w j / (w j + k)) ^ 2)
      (2 * (b j * (w j * k / (w j + k) ^ 3) - n j * (w j ^ 2 / (w j + k) ^ 3))) k := fun j _ => by
    have p : w j + k ≠ 0 := by have := hw j; positivity
    have d : HasDerivAt (fun k => w j + k) 1 k := (hasDerivAt_id k).const_add (w j)
    have h1 := (((hasDerivAt_id k).div d p).pow 2).mul_const (b j)
    have h2 := ((((hasDerivAt_const k (w j)).div d p)).pow 2).const_mul (n j)
    refine (h1.add h2).congr_deriv ?_
    simp only [id, Pi.div_apply]; push_cast; field_simp; ring
  refine (HasDerivAt.fun_sum this).congr_deriv ?_
  rw [gain, cost, ← mul_sum, ← sum_sub_distrib]

/-- **Where the four comes from**: `k(b + k)³/(a + k)³` rises in `k` for volumes `a`, `b` with `b ≤ 4a`. -/
lemma ratio_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ 4 * a) {k l : ℝ} (hk : 0 < k) (hkl : k ≤ l) :
    k * ((b + k) ^ 3 * (a + l) ^ 3) ≤ l * ((b + l) ^ 3 * (a + k) ^ 3) := by
  have hf : MonotoneOn (fun k : ℝ => k * (b + k) ^ 3 / (a + k) ^ 3) (Set.Ioi 0) := by
    have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun k : ℝ => k * (b + k) ^ 3 / (a + k) ^ 3)
        ((b + x) ^ 2 * (x ^ 2 + (4 * a - 2 * b) * x + a * b) / (a + x) ^ 4) x := fun x hx => by
      have p : a + x ≠ 0 := by have : 0 < x := hx; positivity
      have d1 : HasDerivAt (fun k => b + k) 1 x := (hasDerivAt_id x).const_add b
      have d2 : HasDerivAt (fun k => a + k) 1 x := (hasDerivAt_id x).const_add a
      refine (((hasDerivAt_id x).mul (d1.pow 3)).div (d2.pow 3) (pow_ne_zero 3 p)).congr_deriv ?_
      simp only [id, Pi.mul_apply, Pi.pow_apply]; push_cast; field_simp; ring
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ((hd x (interior_subset hx)).differentiableAt).differentiableWithinAt) fun x hx => ?_
    rw [(hd x (interior_subset hx)).deriv]
    have hx0 : 0 < x := interior_subset hx
    refine div_nonneg (mul_nonneg (sq_nonneg _) ?_) (by positivity)
    rcases le_total b (2 * a) with h2 | h2
    · have : 0 ≤ (4 * a - 2 * b) * x := mul_nonneg (by linarith) hx0.le
      positivity
    · nlinarith [sq_nonneg (x - (b - 2 * a)), mul_nonneg (sub_nonneg.2 h) (show 0 ≤ b - a by linarith)]
  have := hf hk (hk.trans_le hkl) hkl
  simp only at this
  rw [div_le_div_iff₀ (by positivity) (by have := hk.trans_le hkl; positivity)] at this
  linarith

/-- **One valley.** Largest volume at most four times the smallest: between two values of `k` the mean total error is never above both, whatever the levels and however
many cohorts. (For the mean error: the unbiased score of one data set can have two valleys even then.) -/
theorem error_le_max {w b n : J → ℝ} (hw : ∀ j, 0 < w j) (h4 : ∀ i j, w j ≤ 4 * w i) (hb : ∀ j, 0 ≤ b j) (hn : ∀ j, 0 ≤ n j)
    {k₁ k₂ k₃ : ℝ} (h1 : 0 < k₁) (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) : err w b n k₂ ≤ max (err w b n k₁) (err w b n k₃) := by
  by_contra! hc
  obtain ⟨c1, c3⟩ := max_lt_iff.1 hc
  have h12' : k₁ < k₂ := h12.lt_of_ne fun h => by simp [h] at c1
  have h23' : k₂ < k₃ := h23.lt_of_ne fun h => by simp [h] at c3
  obtain ⟨x, hx, ex⟩ := exists_hasDerivAt_eq_slope (err w b n) (fun k => 2 * (gain w b k - cost w n k)) h12'
    (fun x hx => (hasDerivAt_err hw b n (h1.le.trans hx.1)).continuousAt.continuousWithinAt) fun x hx => hasDerivAt_err hw b n (h1.le.trans hx.1.le)
  have h2 : 0 < k₂ := h1.trans h12'
  obtain ⟨y, hy, ey⟩ := exists_hasDerivAt_eq_slope (err w b n) (fun k => 2 * (gain w b k - cost w n k)) h23'
    (fun x hx => (hasDerivAt_err hw b n (h2.le.trans hx.1)).continuousAt.continuousWithinAt) fun x hx => hasDerivAt_err hw b n (h2.le.trans hx.1.le)
  have px : 0 < 2 * (gain w b x - cost w n x) := by rw [ex]; exact div_pos (by linarith) (by linarith)
  have py : 2 * (gain w b y - cost w n y) < 0 := by rw [ey]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have x0 : 0 < x := h1.trans hx.1
  have y0 : 0 < y := h2.trans hy.1
  have xy : x ≤ y := (hx.2.trans hy.1).le
  have cross : gain w b x * cost w n y ≤ gain w b y * cost w n x := by
    rw [gain, gain, cost, cost, sum_mul_sum, sum_mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have r := ratio_mono (hw i) (hw j) (h4 i j) x0 xy
    have wi := hw i
    have wj := hw j
    have bn := mul_nonneg (hb i) (hn j)
    rw [show b i * (w i * x / (w i + x) ^ 3) * (n j * (w j ^ 2 / (w j + y) ^ 3)) = b i * n j * (w i * w j ^ 2 * (x / ((w i + x) ^ 3 * (w j + y) ^ 3))) by
        field_simp,
      show b i * (w i * y / (w i + y) ^ 3) * (n j * (w j ^ 2 / (w j + x) ^ 3)) = b i * n j * (w i * w j ^ 2 * (y / ((w i + y) ^ 3 * (w j + x) ^ 3))) by
        field_simp]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) bn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have cx : 0 ≤ cost w n x := sum_nonneg fun j _ => mul_nonneg (hn j) (by have := hw j; positivity)
  have gy : 0 ≤ gain w b y := sum_nonneg fun j _ => mul_nonneg (hb j) (by have := hw j; positivity)
  nlinarith

/-- **Beyond four there can be two valleys.** For every ratio `r > 4` of the largest to the smallest volume there are a number of cohorts, levels and a given tariff
such that the mean total error at some `k₂` lies strictly above that at a smaller and at a larger `k`. -/
theorem exists_two_valleys {r : ℝ} (hr : 4 < r) :
    ∃ (m : ℕ) (b : Option (Fin m) → ℝ) (k₁ k₂ k₃ : ℝ), (∀ j, 0 ≤ b j) ∧ 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      max (err (fun o => o.elim 1 fun _ => r) b 1 k₁) (err (fun o => o.elim 1 fun _ => r) b 1 k₃) < err (fun o => o.elim 1 fun _ => r) b 1 k₂ := by
  -- two points where the ratio falls
  obtain ⟨x, y, x0, xy, hxy⟩ : ∃ x y : ℝ, 0 < x ∧ x < y ∧ y * ((r + y) ^ 3 * (1 + x) ^ 3) < x * ((r + x) ^ 3 * (1 + y) ^ 3) := by
    by_contra! hc
    have s2 : 2 < √r := by rw [Real.lt_sqrt (by norm_num)]; linarith
    have sr : √r ^ 2 = r := Real.sq_sqrt (by linarith)
    have hd : HasDerivAt (fun k : ℝ => k * (r + k) ^ 3 / (1 + k) ^ 3)
        ((r + √r) ^ 2 * (√r ^ 2 + (4 * 1 - 2 * r) * √r + 1 * r) / (1 + √r) ^ 4) √r := by
      have p : 1 + √r ≠ 0 := by positivity
      have d1 : HasDerivAt (fun k => r + k) 1 √r := (hasDerivAt_id _).const_add r
      have d2 : HasDerivAt (fun k => 1 + k) 1 √r := (hasDerivAt_id _).const_add 1
      refine (((hasDerivAt_id _).mul (d1.pow 3)).div (d2.pow 3) (pow_ne_zero 3 p)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply]; push_cast; field_simp; ring
    have hm : MonotoneOn (fun k : ℝ => k * (r + k) ^ 3 / (1 + k) ^ 3) (Set.Ioi 0) := fun x hx y hy hxy => by
      have hx0 : 0 < x := hx
      have hy0 : 0 < y := hy
      rcases hxy.eq_or_lt with rfl | h
      · exact le_rfl
      simp only
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hc x y hx0 h]
    have nn : 0 ≤ (r + √r) ^ 2 * (√r ^ 2 + (4 * 1 - 2 * r) * √r + 1 * r) / (1 + √r) ^ 4 := by
      rw [← hd.deriv, ← derivWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < √r by linarith))]
      exact hm.derivWithin_nonneg
    have neg : √r ^ 2 + (4 * 1 - 2 * r) * √r + 1 * r < 0 := by
      nlinarith [mul_pos (mul_pos (show 0 < √r by linarith) (show 0 < √r - 2 by linarith)) (show 0 < √r + 1 by linarith)]
    have : (r + √r) ^ 2 * (√r ^ 2 + (4 * 1 - 2 * r) * √r + 1 * r) / (1 + √r) ^ 4 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by have := Real.sqrt_nonneg r; positivity) neg) (by have := Real.sqrt_nonneg r; positivity)
    linarith
  have y0 := x0.trans xy
  have r0 : 0 < r := by linarith
  set w : ∀ m : ℕ, Option (Fin m) → ℝ := fun m o => o.elim 1 fun _ => r with hwd
  have w0 : ∀ m o, 0 < w m o := fun m o => by cases o <;> simp [hwd, r0]
  have cst : ∀ (m : ℕ) (k : ℝ), cost (w m) 1 k = 1 / (1 + k) ^ 3 + m * (r ^ 2 / (r + k) ^ 3) := fun m k => by simp [cost, Fintype.sum_option, hwd]
  -- enough large cohorts
  set A := y * ((r + y) ^ 3 * (1 + x) ^ 3) with hA
  set C := x * ((r + x) ^ 3 * (1 + y) ^ 3) with hC
  obtain ⟨m, hm⟩ := exists_nat_gt ((y * ((r + x) ^ 3 * (r + y) ^ 3) / r ^ 2) / (C - A))
  have CA : 0 < C - A := by linarith
  have hm' : y * ((r + x) ^ 3 * (r + y) ^ 3) < m * r ^ 2 * (C - A) := by
    rw [div_lt_iff₀ CA, div_lt_iff₀ (by positivity)] at hm; linarith
  -- `x/(1+x)³ · cost(y) > y/(1+y)³ · cost(x)`
  have key : y / (1 + y) ^ 3 * cost (w m) 1 x < x / (1 + x) ^ 3 * cost (w m) 1 y := by
    rw [cst, cst]
    have e1 : y / (1 + y) ^ 3 * (1 / (1 + x) ^ 3 + m * (r ^ 2 / (r + x) ^ 3))
        = (y * ((r + x) ^ 3 * (r + y) ^ 3) + m * r ^ 2 * A) / ((1 + x) ^ 3 * (1 + y) ^ 3 * ((r + x) ^ 3 * (r + y) ^ 3)) := by
      rw [hA]; field_simp
    have e2 : x / (1 + x) ^ 3 * (1 / (1 + y) ^ 3 + m * (r ^ 2 / (r + y) ^ 3))
        = (x * ((r + x) ^ 3 * (r + y) ^ 3) + m * r ^ 2 * C) / ((1 + x) ^ 3 * (1 + y) ^ 3 * ((r + x) ^ 3 * (r + y) ^ 3)) := by
      rw [hC]; field_simp
    rw [e1, e2]
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have : 0 < x * ((r + x) ^ 3 * (r + y) ^ 3) := by positivity
    linarith
  have cx : 0 < cost (w m) 1 x := by rw [cst]; positivity
  have cy : 0 < cost (w m) 1 y := by rw [cst]; positivity
  have gx : 0 < x / (1 + x) ^ 3 := by positivity
  have gy : 0 < y / (1 + y) ^ 3 := by positivity
  -- a level between
  obtain ⟨L, hL1, hL2⟩ : ∃ L, cost (w m) 1 x / (x / (1 + x) ^ 3) < L ∧ L < cost (w m) 1 y / (y / (1 + y) ^ 3) := by
    refine exists_between ?_
    rw [div_lt_div_iff₀ gx gy]; linarith
  rw [div_lt_iff₀ gx] at hL1
  rw [lt_div_iff₀ gy] at hL2
  have L0 : 0 ≤ L := by
    by_contra! h
    have := mul_neg_of_neg_of_pos h gx
    linarith
  set b : Option (Fin m) → ℝ := fun o => o.elim L fun _ => 0 with hb
  have gn : ∀ k, gain (w m) b k = L * (k / (1 + k) ^ 3) := fun k => by simp [gain, Fintype.sum_option, hwd, hb]
  have dx := hasDerivAt_err (w0 m) b 1 x0.le
  have dy := hasDerivAt_err (w0 m) b 1 y0.le
  rw [gn] at dx dy
  -- the highest point between `x` and `y` is inside
  have co : ContinuousOn (err (w m) b 1) (Set.Icc x y) := fun z hz => (hasDerivAt_err (w0 m) b 1 (x0.le.trans hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, Set.left_mem_Icc.2 xy.le⟩ co
  have up : ∃ u ∈ Set.Ioo x y, err (w m) b 1 x < err (w m) b 1 u := by
    have ev := ((hasDerivAt_iff_tendsto_slope.1 dx).mono_left (nhdsWithin_mono x (show Set.Ioi x ⊆ {x}ᶜ from fun u hu => ne_of_gt hu))).eventually
      (lt_mem_nhds (show 0 < 2 * (L * (x / (1 + x) ^ 3) - cost (w m) 1 x) by linarith))
    obtain ⟨u, h1, h2⟩ := (ev.and (Ioo_mem_nhdsGT xy)).exists
    rw [slope_def_field] at h1
    have := (div_pos_iff_of_pos_right (sub_pos.2 h2.1)).1 h1
    exact ⟨u, h2, by linarith⟩
  have dn : ∃ u ∈ Set.Ioo x y, err (w m) b 1 y < err (w m) b 1 u := by
    have ev := ((hasDerivAt_iff_tendsto_slope.1 dy).mono_left (nhdsWithin_mono y (show Set.Iio y ⊆ {y}ᶜ from fun u hu => ne_of_lt hu))).eventually
      (gt_mem_nhds (show 2 * (L * (y / (1 + y) ^ 3) - cost (w m) 1 y) < 0 by linarith))
    obtain ⟨u, h1, h2⟩ := (ev.and (Ioo_mem_nhdsLT xy)).exists
    rw [slope_def_field] at h1
    have := (div_neg_iff.1 h1).resolve_right fun h => absurd h.2 (not_lt.2 (sub_nonpos.2 h2.2.le))
    exact ⟨u, h2, by linarith [this.1]⟩
  obtain ⟨u, hu, hu'⟩ := up
  obtain ⟨v, hv, hv'⟩ := dn
  have zu := hu'.trans_le (hmax (Set.Ioo_subset_Icc_self hu))
  have zv := hv'.trans_le (hmax (Set.Ioo_subset_Icc_self hv))
  refine ⟨m, b, x, z, y, fun o => by cases o <;> simp [hb, L0], x0, hz.1.lt_of_ne ?_, hz.2.lt_of_ne ?_, max_lt zu zv⟩
  · rintro rfl; exact lt_irrefl _ zu
  · rintro rfl; exact lt_irrefl _ zv

/-- Two cohorts are enough at a ratio of 10: valleys near `k = 1.2` and `k = 36`, and higher in between. -/
example : err ![1, 10] ![1.472, 0] 1 1.2 < err ![1, 10] ![1.472, 0] 1 5 ∧ err ![1, 10] ![1.472, 0] 1 36 < err ![1, 10] ![1.472, 0] 1 5 := by
  constructor <;> simp [err, Fin.sum_univ_two] <;> norm_num

end Credibility.OneValley
