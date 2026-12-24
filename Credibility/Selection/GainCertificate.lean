import Credibility.Selection.ScorePrice
import Credibility.Selection.OneValley
import Credibility.HigherMoments.Cumulants
/-!
# A gain the data can show, for any claims law (Finding 173)

Rates `y − c(y − m)`: own experience `y` moved by fixed weights `c` towards a reference `m` fitted on the same data; `d ≤ c` are the weights to compare with (`d = 0`: own experience).
`integral_gain` is the mean gain, `gain_shown` a number computed from the data that is below it except with a stated small probability, whatever the skewness and kurtosis of the claims.
It needs uncorrelated cohorts, one noise variance `v` per unit of volume, weights fixed in advance, and a number `vL` that rarely exceeds `v`: `lower_limit` gives one from
independent own estimates, again for any law. Two steps: Chebyshev's one-sided inequality for the cross term of levels and noise (`levels_le`), and Cauchy–Schwarz.
`GainKurtosis.lean` has the sharper bounds under a kurtosis bound, `GainPortfolio.lean` the statements in volumes and levels, `GainLimits.lean` what no data can show.
-/

open Finset MeasureTheory ProbabilityTheory Matrix

open Credibility.SpreadPrice (wAvg)
open Credibility.KPrice Credibility.Cumulants

namespace Credibility.GainShown

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### Two facts about means and probabilities -/

/-- **Cantelli's inequality**: a deviation with mean zero and standard deviation at most `σ` exceeds `qσ` with probability at most `1/(1 + q²)`. -/
lemma cantelli {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (h0 : ∫ ω, Z ω ∂P = 0) {σ q t : ℝ} (hσ : 0 ≤ σ) (hq : 0 < q) (h2 : ∫ ω, Z ω ^ 2 ∂P ≤ σ ^ 2) (ht : q * σ ≤ t) :
    P.real {ω | t < Z ω} ≤ 1 / (1 + q ^ 2) := by
  rcases hσ.eq_or_lt with rfl | hσ
  · have z : ∫ ω, Z ω ^ 2 ∂P = 0 := le_antisymm (by simpa using h2) (integral_nonneg fun ω => sq_nonneg _)
    rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hZ.integrable_sq] at z
    have : P {ω | t < Z ω} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 z)
      have : 0 < Z ω := by have := ht.trans_lt hω; simpa using this
      simpa using this.ne'
    rw [measureReal_def, this]; simp; positivity
  · set u := σ / q with hu
    have u0 : 0 < u := div_pos hσ hq
    have t0 : 0 < q * σ + u := by positivity
    have i1 : Integrable (fun ω => (Z ω + u) ^ 2) P := (hZ.add (memLp_const u)).integrable_sq
    have m := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall fun ω => sq_nonneg (Z ω + u)) i1 ((q * σ + u) ^ 2)
    have e : ∫ ω, (Z ω + u) ^ 2 ∂P ≤ σ ^ 2 + u ^ 2 := by
      have : ∀ ω, (Z ω + u) ^ 2 = Z ω ^ 2 + 2 * u * Z ω + u ^ 2 := fun ω => by ring
      simp only [this]
      rw [integral_add (integrable_add₂ hZ.integrable_sq ((hZ.integrable one_le_two).const_mul _)) (integrable_const _),
        integral_add hZ.integrable_sq ((hZ.integrable one_le_two).const_mul _), integral_const_mul, h0]
      simpa using h2
    have s : P.real {ω | t < Z ω} ≤ P.real {ω | (q * σ + u) ^ 2 ≤ (Z ω + u) ^ 2} :=
      measureReal_mono fun ω (hω : t < Z ω) => pow_le_pow_left₀ t0.le (by linarith) 2
    refine s.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have k : (q * σ + u) ^ 2 = (σ ^ 2 + u ^ 2) * (1 + q ^ 2) := by rw [hu]; field_simp; ring
    rw [measureReal_def] at *
    have pos : 0 < σ ^ 2 + u ^ 2 := by positivity
    have := m.trans e
    rw [k] at this ⊢
    rw [← measureReal_def] at this ⊢
    by_contra! hc
    nlinarith

variable {J q : Type*} [Fintype J] [DecidableEq J] {e : J → Ω → ℝ} {v κ : ℝ}

/-! ### Deviations from a reference fitted on the same data -/

variable [Fintype q] [DecidableEq q] {u : q → J → ℝ}

/-- The matrix of `rest u`: what is left after the least-squares fit in the orthonormal columns `u`. -/
def proj (u : q → J → ℝ) (j i : J) : ℝ := (if i = j then 1 else 0) - ∑ l, u l j * u l i

omit [DecidableEq q] in
lemma rest_eq (b : J → ℝ) (j : J) : rest u b j = ∑ i, proj u j i * b i := by
  simp only [rest, proj, sub_mul, sum_sub_distrib, sum_mul, mul_sum]
  congr 1
  · simp
  · rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

omit [Fintype J] [DecidableEq q] in
lemma proj_comm (i j : J) : proj u j i = proj u i j := by
  simp only [proj, eq_comm (a := i)]; congr 1; exact sum_congr rfl fun l _ => mul_comm _ _

lemma proj_mul (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (i k : J) : ∑ j, proj u i j * proj u j k = proj u i k := by
  have := rest_eq (u := u) (fun j => proj u j k) i
  rw [← this, rest]
  have z : ∀ l, ∑ j, u l j * proj u j k = 0 := fun l => by
    simp only [proj, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    have : ∀ m, ∑ j, u l j * (u m j * u m k) = (if l = m then 1 else 0) * u m k := fun m => by
      rw [← hu l m, sum_mul]; exact sum_congr rfl fun j _ => by ring
    simp [this]
  simp [z]

omit [Fintype J] [DecidableEq q] in
lemma proj_self (j : J) : proj u j j = 1 - ∑ l, u l j ^ 2 := by simp [proj, sq]

lemma sum_proj_sq (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (i : J) : ∑ j, proj u i j ^ 2 = 1 - ∑ l, u l i ^ 2 := by
  rw [← proj_self, ← proj_mul hu i i]; exact sum_congr rfl fun j _ => by rw [sq, proj_comm i j]

/-! ### The gain of one fixed credibility over another -/

/-- Mean gain of the rates `y − c(y − m)` over the rates `y − d(y − m)`, own-noise units: `h` the cohorts' own weights in the reference `m`, `a` the levels' distance to it.
`d = 0` is own experience, `d = 1` the reference itself (the average), `d = k/(w + k)` another credibility. -/
noncomputable def gain (c d a h : J → ℝ) (v : ℝ) : ℝ :=
  v * ∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - h j) - ∑ j, (c j ^ 2 - d j ^ 2) * a j ^ 2

/-- Total squared error of the rates `y − c(y − m)`: `e` the noise, `x` own experience minus the reference. -/
noncomputable def err (c e x : J → ℝ) : ℝ := ∑ j, (e j - c j * x j) ^ 2

omit [DecidableEq q] in
/-- A weighted sum of deviations, as a linear form in the noise. -/
lemma sum_mul_rest (g b : J → ℝ) : ∑ j, g j * rest u b j = ∑ i, rest u g i * b i := by
  simp only [rest_eq, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [proj_comm]; ring

omit [DecidableEq J] in
lemma sum_rest_sq_le (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (b : J → ℝ) : ∑ j, rest u b j ^ 2 ≤ ∑ j, b j ^ 2 := by
  rw [sum_sq_rest hu]; linarith [sum_nonneg fun k (_ : k ∈ univ) => sq_nonneg (∑ i, u k i * b i)]

omit [IsProbabilityMeasure P] in
/-- Uncorrelated terms with one variance: mean square of a linear form. -/
lemma integral_lin_sq (h2 : ∀ j, MemLp (e j) 2 P) (cov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v else 0) (b : J → ℝ) :
    ∫ ω, (∑ j, b j * e j ω) ^ 2 ∂P = v * ∑ j, b j ^ 2 := by
  have k : ∀ ω, (∑ i, b i * e i ω) ^ 2 = ∑ i, ∑ j, b i * b j * (e i ω * e j ω) := fun ω => by
    rw [sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [k]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_mul₂ (h2 i) (h2 j)).const_mul _]
  simp only [integral_finsetSum _ fun j _ => (integrable_mul₂ (h2 _) (h2 j)).const_mul _, integral_const_mul, cov]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Mean total error with fixed weights, any claims law: uncorrelated cohorts with one noise variance. -/
theorem integral_err (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0)
    (cov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v else 0) (c a : J → ℝ) :
    ∫ ω, err c (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) ∂P
      = ∑ j, (c j ^ 2 * a j ^ 2 + v * (1 - (2 * c j - c j ^ 2) * (1 - ∑ l, u l j ^ 2))) := by
  have hr : ∀ j ω, rest u (fun i => e i ω) j = ∑ i, proj u j i * e i ω := fun j ω => rest_eq _ _
  have hl : ∀ j ω, e j ω - c j * (a j + rest u (fun i => e i ω) j) = -(c j * a j) + ∑ i, ((if i = j then 1 else 0) - c j * proj u j i) * e i ω := fun j ω => by
    rw [hr]; simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]; simp; ring
  have lin : ∀ b : J → ℝ, MemLp (fun ω => ∑ i, b i * e i ω) 2 P := fun b => memLp_finsetSum univ fun i _ => (h2 i).const_mul _
  have lin0 : ∀ b : J → ℝ, ∫ ω, ∑ i, b i * e i ω ∂P = 0 := fun b => by
    rw [integral_finsetSum _ fun j _ => ((h2 j).integrable one_le_two).const_mul _]; simp [integral_const_mul, m0]
  have aff : ∀ (t : ℝ) (b : J → ℝ), Integrable (fun ω => (t + ∑ i, b i * e i ω) ^ 2) P ∧ ∫ ω, (t + ∑ i, b i * e i ω) ^ 2 ∂P = t ^ 2 + v * ∑ i, b i ^ 2 := fun t b => by
    refine ⟨((memLp_const t).add (lin b)).integrable_sq, ?_⟩
    have : ∀ ω, (t + ∑ i, b i * e i ω) ^ 2 = t ^ 2 + 2 * t * (∑ i, b i * e i ω) + (∑ i, b i * e i ω) ^ 2 := fun ω => by ring
    simp only [this]
    have i1 := ((lin b).integrable one_le_two).const_mul (2 * t)
    rw [integral_add (integrable_add₂ (integrable_const _) i1) (lin b).integrable_sq, integral_add (integrable_const _) i1, integral_const_mul, lin0,
      integral_lin_sq h2 cov]
    simp
  simp only [err, hl]
  rw [integral_finsetSum _ fun j _ => (aff _ _).1]
  simp only [(aff _ _).2]
  have sq' : ∀ j, ∑ i, ((if i = j then 1 else 0) - c j * proj u j i) ^ 2 = 1 - (2 * c j - c j ^ 2) * (1 - ∑ l, u l j ^ 2) := fun j => by
    have k1 : ∀ i, ((if i = j then 1 else 0) - c j * proj u j i) ^ 2 = (if i = j then 1 else 0) - 2 * c j * (if i = j then proj u j i else 0) + c j ^ 2 * proj u j i ^ 2 := fun i => by
      split_ifs <;> ring
    simp only [k1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_proj_sq hu]
    simp [proj_self]; ring
  simp only [sq']
  exact sum_congr rfl fun j _ => by ring

/-- **The mean gain, any claims law.** Of the independent cohorts only the zero correlation is used; the reference is fitted on the same data. -/
theorem integral_gain (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0)
    (cov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v else 0) (c d a : J → ℝ) :
    ∫ ω, err d (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) ∂P - ∫ ω, err c (fun j => e j ω) (fun j => a j + rest u (fun i => e i ω) j) ∂P
      = gain c d a (fun j => ∑ l, u l j ^ 2) v := by
  rw [integral_err hu h2 m0 cov, integral_err hu h2 m0 cov, gain, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-! ### Any claims law -/

/-- **What the levels can hide, any claims law.** With probability at least `1 − 1/(1 + t²)` the levels' own weighted distance to the reference is at most the one seen plus
`t` standard errors of one cohort. Only uncorrelated cohorts and a common noise variance are used: no kurtosis, no independence. -/
theorem levels_le (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (hv : 0 < v) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0)
    (cov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v else 0) {g : J → ℝ} {γ : ℝ} (g0 : ∀ j, 0 ≤ g j) (gγ : ∀ j, g j ≤ γ ^ 2) (hγ : 0 ≤ γ) (a : J → ℝ)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | √(∑ j, g j * (a j + rest u (fun i => e i ω) j) ^ 2) + t * γ * √v < √(∑ j, g j * a j ^ 2)} ≤ 1 / (1 + t ^ 2) := by
  set B := ∑ j, g j * a j ^ 2 with hB
  have B0 : 0 ≤ B := sum_nonneg fun j _ => mul_nonneg (g0 j) (sq_nonneg _)
  set f : J → ℝ := rest u fun j => -(g j * a j) with hf
  have hfs : ∑ j, f j ^ 2 ≤ γ ^ 2 * B := by
    refine (sum_rest_sq_le hu _).trans ?_
    rw [hB, mul_sum]
    refine sum_le_sum fun j _ => ?_
    nlinarith [mul_le_mul_of_nonneg_right (gγ j) (mul_nonneg (g0 j) (sq_nonneg (a j)))]
  have Z2 : MemLp (fun ω => ∑ j, f j * e j ω) 2 P := memLp_finsetSum univ fun i _ => (h2 i).const_mul _
  have Z0 : ∫ ω, ∑ j, f j * e j ω ∂P = 0 := by
    rw [integral_finsetSum _ fun j _ => ((h2 j).integrable one_le_two).const_mul _]; simp [integral_const_mul, m0]
  have Zv : ∫ ω, (∑ j, f j * e j ω) ^ 2 ∂P ≤ (γ * √v * √B) ^ 2 := by
    rw [integral_lin_sq h2 cov, mul_pow, mul_pow, Real.sq_sqrt hv.le, Real.sq_sqrt B0]
    nlinarith [mul_le_mul_of_nonneg_left hfs hv.le]
  refine le_trans (measureReal_mono ?_) (cantelli Z2 Z0 (by positivity) ht Zv le_rfl)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  set x : J → ℝ := fun j => a j + rest u (fun i => e i ω) j with hx
  set X := ∑ j, g j * (a j + rest u (fun i => e i ω) j) ^ 2 with hX
  have X0 : 0 ≤ X := sum_nonneg fun j _ => mul_nonneg (g0 j) (sq_nonneg _)
  have B1 : 0 < √B := lt_of_le_of_lt (by positivity) hω
  have cs : ∑ j, g j * (a j * x j) ≤ √B * √X := by
    rw [← Real.sqrt_mul B0]
    exact Real.le_sqrt_of_sq_le (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => mul_nonneg (g0 j) (sq_nonneg _)) (fun j _ => mul_nonneg (g0 j) (sq_nonneg _))
      fun j _ => le_of_eq (by simp only [hx]; ring))
  have ex : ∑ j, g j * (a j * x j) = B - ∑ j, f j * e j ω := by
    rw [hf, ← sum_mul_rest, hB, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by simp only [hx]; ring
  have := Real.mul_self_sqrt B0
  nlinarith [mul_lt_mul_of_pos_right hω B1]

omit [DecidableEq J] in
/-- The arithmetic of `gain_shown`, in one data set: if the levels' distance is within `t` standard errors of the one seen and `vL` does not exceed the noise variance `v`, a positive number at `vL` is at most the one at `v`. -/
lemma le_gain {g a x : J → ℝ} {S γ t vL : ℝ} (hv : 0 < v) (hγ : 0 ≤ γ) (ht : 0 < t) (g0 : ∀ j, 0 ≤ g j) (vL0 : 0 ≤ vL) (hvL : vL ≤ v)
    (hB : √(∑ j, g j * a j ^ 2) ≤ √(∑ j, g j * x j ^ 2) + t * γ * √v) (h1 : 0 < vL * S - (√(∑ j, g j * x j ^ 2) + t * γ * √vL) ^ 2) :
    vL * S - (√(∑ j, g j * x j ^ 2) + t * γ * √vL) ^ 2 ≤ v * S - ∑ j, g j * a j ^ 2 := by
  set X := √(∑ j, g j * x j ^ 2) with hX
  have X0 : 0 ≤ X := Real.sqrt_nonneg _
  have B1 := Real.sq_sqrt (sum_nonneg fun j (_ : j ∈ univ) => mul_nonneg (g0 j) (sq_nonneg (a j)))
  have k1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2
  rw [B1] at k1
  have k2 := Real.sqrt_le_sqrt hvL
  have p := Real.sq_sqrt hv.le
  have p' := Real.sq_sqrt vL0
  set y := √v
  set y' := √vL
  have y0 : 0 ≤ y' := Real.sqrt_nonneg _
  have yp : 0 < y' := by
    rcases y0.eq_or_lt with h | h
    · rw [← p', ← h] at h1; nlinarith [sq_nonneg (X + t * γ * 0)]
    · exact h
  rw [← p, ← p']
  rw [← p'] at h1
  have T0 : 0 ≤ t * γ := by positivity
  set T := t * γ
  -- `(X + T y)/y` falls in `y`
  have k3 : (X + T * y) * y' ≤ (X + T * y') * y := by nlinarith
  have k4 : ((X + T * y) * y') ^ 2 ≤ ((X + T * y') * y) ^ 2 := pow_le_pow_left₀ (by positivity) k3 2
  have yp2 : 0 < y' ^ 2 := by positivity
  have yy : y' ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ y0 k2 2
  have k5 : (y' ^ 2 * S - (X + T * y') ^ 2) * y ^ 2 ≤ (y ^ 2 * S - (X + T * y) ^ 2) * y' ^ 2 := by nlinarith
  have k6 : y' ^ 2 * S - (X + T * y') ^ 2 ≤ y ^ 2 * S - (X + T * y) ^ 2 := by
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_right hh yp2, mul_le_mul_of_nonneg_left yy h1.le]
  linarith

/-- **A gain the data show after paying `C`, for any claims law.** `d ≤ c`: more weight on the reference than today's rates give (`d = 0`: own experience). `vL` is any number the data give
that exceeds the noise variance with probability at most `β`. Outside events of probability `1/(1 + t²) + β` in all, a positive number
`L = vL·(Σ((2c − c²) − (2d − d²))(1 − h) − C) − (√Σ(c² − d²)x² + tγ√vL)²` is a lower bound for the mean gain at the levels at hand less `C` cohorts' noise, `C` any fixed number (`GainChosen.lean`: the price
of choosing `k`). The claims law may have any skewness and any kurtosis; the reference is fitted on the same data. -/
theorem gain_shown_less (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (hv : 0 < v) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0)
    (cov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v else 0) {c d : J → ℝ} {γ : ℝ} (d0 : ∀ j, 0 ≤ d j) (dc : ∀ j, d j ≤ c j)
    (hγ : 0 ≤ γ) (cγ : ∀ j, c j ^ 2 - d j ^ 2 ≤ γ ^ 2) (a : J → ℝ) {t : ℝ} (ht : 0 < t) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω) {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β) (C : ℝ)
    {L : Ω → ℝ} (hL : ∀ ω, L ω = vL ω * (∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - ∑ l, u l j ^ 2) - C)
      - (√(∑ j, (c j ^ 2 - d j ^ 2) * (a j + rest u (fun i => e i ω) j) ^ 2) + t * γ * √(vL ω)) ^ 2) :
    P.real {ω | 0 < L ω ∧ gain c d a (fun j => ∑ l, u l j ^ 2) v - v * C < L ω} ≤ 1 / (1 + t ^ 2) + β := by
  have g0 : ∀ j, 0 ≤ c j ^ 2 - d j ^ 2 := fun j => sub_nonneg.2 (pow_le_pow_left₀ (d0 j) (dc j) 2)
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add (levels_le hu hv h2 m0 cov g0 cγ hγ a ht) hβ))
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union, hL] at hω ⊢
  by_contra! hc
  have := le_gain hv hγ ht g0 (vL0 ω) hc.2 hc.1 hω.1
  rw [gain] at hω
  linarith [hω.2]

/-- **A gain the data show, for any claims law.** `d ≤ c`: more weight on the reference than today's rates give (`d = 0`: own experience). `vL` is any number the data give
that exceeds the noise variance with probability at most `β`. Outside events of probability `1/(1 + t²) + β` in all, a positive number
`L = vL·Σ((2c − c²) − (2d − d²))(1 − h) − (√Σ(c² − d²)x² + tγ√vL)²` is a lower bound for the mean gain at the levels at hand.
The claims law may have any skewness and any kurtosis; the reference is fitted on the same data. -/
theorem gain_shown (hu : ∀ k l, ∑ j, u k j * u l j = if k = l then 1 else 0) (hv : 0 < v) (h2 : ∀ j, MemLp (e j) 2 P) (m0 : ∀ j, ∫ ω, e j ω ∂P = 0)
    (cov : ∀ i j, ∫ ω, e i ω * e j ω ∂P = if i = j then v else 0) {c d : J → ℝ} {γ : ℝ} (d0 : ∀ j, 0 ≤ d j) (dc : ∀ j, d j ≤ c j)
    (hγ : 0 ≤ γ) (cγ : ∀ j, c j ^ 2 - d j ^ 2 ≤ γ ^ 2) (a : J → ℝ) {t : ℝ} (ht : 0 < t) {vL : Ω → ℝ} (vL0 : ∀ ω, 0 ≤ vL ω) {β : ℝ} (hβ : P.real {ω | v < vL ω} ≤ β)
    {L : Ω → ℝ} (hL : ∀ ω, L ω = vL ω * ∑ j, ((2 * c j - c j ^ 2) - (2 * d j - d j ^ 2)) * (1 - ∑ l, u l j ^ 2)
      - (√(∑ j, (c j ^ 2 - d j ^ 2) * (a j + rest u (fun i => e i ω) j) ^ 2) + t * γ * √(vL ω)) ^ 2) :
    P.real {ω | 0 < L ω ∧ gain c d a (fun j => ∑ l, u l j ^ 2) v < L ω} ≤ 1 / (1 + t ^ 2) + β := by
  have := gain_shown_less hu hv h2 m0 cov d0 dc hγ cγ a ht vL0 hβ 0 (L := L) (by simpa only [sub_zero] using hL)
  simpa only [mul_zero, sub_zero] using this

omit [DecidableEq J] in
/-- **A lower limit for the noise variance, any claims law.** Independent own estimates `S j ≥ 0` with mean `v`, bets `η ≤ 1`: with probability at least `1 − β` the product
`Π(1 + η(Sⱼ/v − 1))` stays below `1/β`. A value `v'` for which it does not can be ruled out, and with it every smaller one (`prod_anti`). -/
theorem prod_ge_le {S : J → Ω → ℝ} (S0 : ∀ j ω, 0 ≤ S j ω) (iS : ∀ j, Integrable (S j) P) (hi : iIndepFun S P) (hv : 0 < v)
    (m : ∀ j, ∫ ω, S j ω ∂P = v) {η β : ℝ} (e0 : 0 ≤ η) (e1 : η ≤ 1) (hβ : 0 < β) :
    P.real {ω | 1 / β ≤ ∏ j, (1 + η * (S j ω / v - 1))} ≤ β := by
  have f0 : ∀ j ω, 0 ≤ 1 + η * (S j ω / v - 1) := fun j ω => by
    have := mul_nonneg e0 (div_nonneg (S0 j ω) hv.le); nlinarith
  have hi' : iIndepFun (fun j ω => 1 + η * (S j ω / v - 1)) P := hi.comp (fun _ y => 1 + η * (y / v - 1)) fun j => by fun_prop
  have ii : ∀ j, Integrable (fun ω => 1 + η * (S j ω / v - 1)) P := fun j =>
    (integrable_const _).add ((((iS j).div_const v).sub (integrable_const _)).const_mul η)
  have me : ∀ j, ∫ ω, (1 + η * (S j ω / v - 1)) ∂P = 1 := fun j => by
    have i1 : Integrable (fun ω => S j ω / v - 1) P := ((iS j).div_const v).sub (integrable_const _)
    rw [integral_add (integrable_const _) (i1.const_mul η), integral_const_mul, integral_sub ((iS j).div_const v) (integrable_const _), integral_div, m,
      div_self hv.ne']
    simp
  have E : ∫ ω, ∏ j, (1 + η * (S j ω / v - 1)) ∂P = 1 := by
    rw [hi'.integral_fun_prod_eq_prod_integral fun j => (ii j).aestronglyMeasurable]; simp [me]
  have I : Integrable (fun ω => ∏ j, (1 + η * (S j ω / v - 1))) P := by
    by_contra hc; rw [integral_undef hc] at E; norm_num at E
  have := mul_meas_ge_le_integral_of_nonneg (μ := P) (.of_forall fun ω => prod_nonneg fun j _ => f0 j ω) I (1 / β)
  rw [E, one_div, inv_mul_le_iff₀ hβ, mul_one] at this
  simpa only [one_div] using this

omit [DecidableEq J] in
/-- The product falls in the variance tried: ruling out one value rules out every smaller one. -/
lemma prod_anti {S : J → ℝ} (S0 : ∀ j, 0 ≤ S j) {η v v' : ℝ} (e0 : 0 ≤ η) (e1 : η ≤ 1) (hv : 0 < v') (h : v' ≤ v) :
    ∏ j, (1 + η * (S j / v - 1)) ≤ ∏ j, (1 + η * (S j / v' - 1)) := by
  refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
  · have := mul_nonneg e0 (div_nonneg (S0 j) (hv.trans_le h).le); nlinarith
  · have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (S0 j) hv h) e0; linarith

omit [DecidableEq J] in
/-- **A noise variance the data rule out.** `vL` is any number at which, when positive, the product has reached `1/β`: it exceeds the noise variance with probability at most `β`. -/
theorem lower_limit {S : J → Ω → ℝ} (S0 : ∀ j ω, 0 ≤ S j ω) (iS : ∀ j, Integrable (S j) P) (hi : iIndepFun S P) (hv : 0 < v)
    (m : ∀ j, ∫ ω, S j ω ∂P = v) {η β : ℝ} (e0 : 0 ≤ η) (e1 : η ≤ 1) (hβ : 0 < β) {vL : Ω → ℝ}
    (h : ∀ ω, 0 < vL ω → 1 / β ≤ ∏ j, (1 + η * (S j ω / vL ω - 1))) : P.real {ω | v < vL ω} ≤ β := by
  refine le_trans (measureReal_mono fun ω hω => ?_) (prod_ge_le S0 iS hi hv m e0 e1 hβ)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact (h ω (hv.trans hω)).trans (prod_anti (fun j => S0 j ω) e0 e1 hv hω.le)

end Credibility.GainShown
