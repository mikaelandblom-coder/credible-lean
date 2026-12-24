import Credibility.Selection.OwnYears
/-!
# A guard that reads the separate years: better than own experience for every claims law (Finding 176)

Over all claims laws no rule on the cohorts' own means has a smaller guaranteed price than own experience (Finding 168). A rule that also reads the spread between two or more independent years has:
with `y` the mean of the years, `v` its known variance and `S` the variance estimate from the years, move `y` towards the tariff by `(9/50)·y·b/(b + y²)`, `b = 4v + S`. For every level, every number of years from two on and
every claims law with a variance its mean error is at most that of **any** fixed credibility, chosen knowing the level, plus `0.93v` (`years_guard`); for own experience the last term is `v`. It adds up over cohorts
(`years_guard_sum`). The idea: a rare large claim shows in the spread between the years, and then the mean is moved less than its size says.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.KPrice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The step towards the tariff `0`, before its factor `9/50`. -/
noncomputable def step (b y : ℝ) : ℝ := y * b / (b + y ^ 2)

lemma step_sq_le {b : ℝ} (hb : 0 < b) (y : ℝ) : step b y ^ 2 ≤ b / 4 := by
  have h : 0 < b + y ^ 2 := by positivity
  rw [step, div_pow, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hb.le (sq_nonneg (b - y ^ 2))]

lemma abs_step_sub_le {b : ℝ} (hb : 0 < b) (y z : ℝ) : |step b y - step b z| ≤ |y - z| := by
  have h : 0 < b + y ^ 2 := by positivity
  have h' : 0 < b + z ^ 2 := by positivity
  have e : step b y - step b z = (y - z) * (b * (b - y * z) / ((b + y ^ 2) * (b + z ^ 2))) := by unfold step; field_simp; ring
  rw [e, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  rw [abs_div, abs_of_pos (mul_pos h h'), div_le_one (mul_pos h h'), abs_le]
  constructor
  · nlinarith [mul_nonneg hb.le (sq_nonneg (y - z)), mul_nonneg hb.le (sq_nonneg (y + z)), sq_nonneg (y * z), sq_nonneg b]
  · nlinarith [mul_nonneg hb.le (sq_nonneg (y - z)), mul_nonneg hb.le (sq_nonneg (y + z)), sq_nonneg (y * z), sq_nonneg b]

/-- Small levels: the step helps against noise as large as its own estimate says. -/
lemma mul_step_ge {l S e : ℝ} (hl : 0 < l) (hS : 0 ≤ S) : e ^ 2 / 2 - 7 / (80 * l) * (e ^ 2 - S) ^ 2 ≤ e * step (l + S) e := by
  have h : 0 < l + S + e ^ 2 := by positivity
  have k : e * step (l + S) e = e ^ 2 * (l + S) / (l + S + e ^ 2) := by unfold step; ring
  have x0 := sq_nonneg e
  have key : 0 ≤ 40 * l * e ^ 2 * (l + S - e ^ 2) + 7 * (e ^ 2 - S) ^ 2 * (l + S + e ^ 2) := by
    generalize e ^ 2 = x at *
    rcases le_total x S with hx | hx
    · have : 0 ≤ l + S - x := by linarith
      positivity
    · obtain ⟨d, rfl⟩ : ∃ d, x = S + d := ⟨x - S, by ring⟩
      have d0 : 0 ≤ d := by linarith
      have a1 : 0 ≤ 40 * l ^ 2 - 40 * l * d + 14 * d ^ 2 := by nlinarith [sq_nonneg (2 * l - d)]
      have a2 : 0 ≤ 40 * l ^ 2 - 33 * l * d + 7 * d ^ 2 := by nlinarith [sq_nonneg (80 * l - 33 * d), sq_nonneg d]
      nlinarith [mul_nonneg hS a1, mul_nonneg d0 a2]
  have : e ^ 2 * (l + S) / (l + S + e ^ 2) - (e ^ 2 / 2 - 7 / (80 * l) * (e ^ 2 - S) ^ 2)
      = (40 * l * e ^ 2 * (l + S - e ^ 2) + 7 * (e ^ 2 - S) ^ 2 * (l + S + e ^ 2)) / (80 * l * (l + S + e ^ 2)) := by field_simp; ring
  rw [k, ← sub_nonneg, this]
  positivity

/-- The number behind `0.93`: `m` is the level in own standard errors, `A` the mean of noise times step, bounded in three ways. -/
lemma guard_number {m A : ℝ} (hm : 0 ≤ m) (h1 : -(m ^ 2 / 4) ≤ A) (h2 : -(161 / 144) ≤ A) (h3 : 33 / 80 - m ≤ A) :
    -(9 / 25) * A + 81 / 2000 ≤ 93 / 100 - 1 / (1 + m ^ 2) := by
  have h : 0 < 1 + m ^ 2 := by positivity
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h]
  rcases le_total m (47 / 100) with a | a
  · nlinarith [mul_le_mul_of_nonneg_right h3 h.le, mul_nonneg hm (sq_nonneg (m - 1 / 5)), sq_nonneg (m - 1 / 5), mul_nonneg hm (sub_nonneg.2 a)]
  rcases le_total m 2 with b | b
  · nlinarith [mul_le_mul_of_nonneg_right h1 h.le, mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b), mul_nonneg (mul_nonneg hm hm) (mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b)), mul_nonneg hm (mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 b))]
  · nlinarith [mul_le_mul_of_nonneg_right h2 h.le, mul_nonneg (sub_nonneg.2 b) (sub_nonneg.2 b)]

/-- **The core**: noise `e` with variance `v`, an estimate `S ≥ 0` of `v` right on average, and `E(e² − S)² ≤ 4v²`. For every level `μ` the guarded rate's mean error is at most that of any fixed
credibility `1 − c` plus `0.93v`. -/
theorem guard_le {e S : Ω → ℝ} {v : ℝ} (hv : 0 < v) (he : MemLp e 2 P) (hS : Integrable S P) (S0 : ∀ ω, 0 ≤ S ω) (m2 : ∫ ω, e ω ^ 2 ∂P = v) (mS : ∫ ω, S ω ∂P = v)
    (hU : MemLp (fun ω => e ω ^ 2 - S ω) 2 P) (m4 : ∫ ω, (e ω ^ 2 - S ω) ^ 2 ∂P ≤ 4 * v ^ 2) (μ c : ℝ) :
    ∫ ω, (μ + e ω - 9 / 50 * step (4 * v + S ω) (μ + e ω) - μ) ^ 2 ∂P ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 + 93 / 100 * v := by
  have b0 : ∀ ω, 0 < 4 * v + S ω := fun ω => by linarith [S0 ω]
  have ms : AEStronglyMeasurable (fun ω => step (4 * v + S ω) (μ + e ω)) P := by
    have a := he.aestronglyMeasurable.aemeasurable
    have b := hS.aestronglyMeasurable.aemeasurable
    unfold step
    exact (((a.const_add μ).mul (b.const_add (4 * v))).div ((b.const_add (4 * v)).add ((a.const_add μ).pow_const 2))).aestronglyMeasurable
  have ib : Integrable (fun ω => (4 * v + S ω) / 4) P := ((integrable_const _).add hS).div_const _
  have hf : MemLp (fun ω => step (4 * v + S ω) (μ + e ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq ms).2 (ib.mono' (ms.pow 2) (.of_forall fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact step_sq_le (b0 ω) _
  have ief := integrable_mul₂ he hf
  have i2 := he.integrable_sq
  have iU := hU.integrable_sq
  set A := ∫ ω, e ω * step (4 * v + S ω) (μ + e ω) ∂P with hA
  set B := ∫ ω, step (4 * v + S ω) (μ + e ω) ^ 2 ∂P with hB
  have hB1 : B ≤ 5 / 4 * v := by
    refine (integral_mono hf.integrable_sq ib fun ω => step_sq_le (b0 ω) _).trans_eq ?_
    rw [integral_div, integral_add (integrable_const _) hS, mS]; simp; ring
  have hE : ∫ ω, (μ + e ω - 9 / 50 * step (4 * v + S ω) (μ + e ω) - μ) ^ 2 ∂P = v - 9 / 25 * A + 81 / 2500 * B := by
    have : ∀ ω, (μ + e ω - 9 / 50 * step (4 * v + S ω) (μ + e ω) - μ) ^ 2
        = e ω ^ 2 - 9 / 25 * (e ω * step (4 * v + S ω) (μ + e ω)) + 81 / 2500 * step (4 * v + S ω) (μ + e ω) ^ 2 := fun ω => by ring
    simp only [this]
    rw [integral_add (integrable_sub₂ i2 (ief.const_mul _)) (hf.integrable_sq.const_mul _), integral_sub i2 (ief.const_mul _), integral_const_mul, integral_const_mul, m2]
  -- three bounds for the mean of noise times step
  have A1 : -(μ ^ 2 / 4) ≤ A := by
    have : ∫ _ : Ω, -(μ ^ 2 / 4) ∂P ≤ A := integral_mono (integrable_const _) ief fun ω => by
      have h : 0 < 4 * v + S ω + (μ + e ω) ^ 2 := by have := b0 ω; positivity
      simp only [step]
      rw [mul_div_assoc', le_div_iff₀ h]
      nlinarith [mul_nonneg (b0 ω).le (sq_nonneg (e ω + μ / 2)), mul_nonneg (sq_nonneg μ) (sq_nonneg (μ + e ω))]
    simpa using this
  have A2 : -(161 / 144) * v ≤ A := by
    have j1 : Integrable (fun ω => 9 / 4 * e ω ^ 2) P := i2.const_mul _
    have j3 : Integrable (fun ω => 4 * v + S ω) P := (integrable_const _).add hS
    have j2 : Integrable (fun ω => 4 / 9 * (4 * v + S ω)) P := j3.const_mul _
    have : ∫ ω, -((9 / 4 * e ω ^ 2 + 4 / 9 * (4 * v + S ω)) / 4) ∂P ≤ A := by
      refine integral_mono ((integrable_add₂ j1 j2).div_const 4).neg ief fun ω => ?_
      have := step_sq_le (b0 ω) (μ + e ω)
      simp only
      nlinarith [sq_nonneg (3 / 4 * e ω + 2 / 3 * step (4 * v + S ω) (μ + e ω))]
    refine le_trans (le_of_eq ?_) this
    rw [integral_neg, integral_div, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_add (integrable_const _) hS, m2, mS]
    simp; ring
  have A3 : 33 / 80 * v - |μ| * √v ≤ A := by
    have iab : Integrable (fun ω => |e ω|) P := (he.integrable one_le_two).abs
    have : ∫ ω, (e ω ^ 2 / 2 - 7 / (80 * (4 * v)) * (e ω ^ 2 - S ω) ^ 2 - |μ| * |e ω|) ∂P ≤ A := by
      refine integral_mono (integrable_sub₂ (integrable_sub₂ (i2.div_const _) (iU.const_mul _)) (iab.const_mul _)) ief fun ω => ?_
      have h1 := mul_step_ge (l := 4 * v) (S := S ω) (e := e ω) (by positivity) (S0 ω)
      have h2 := abs_step_sub_le (b0 ω) (μ + e ω) (e ω)
      rw [add_sub_cancel_right] at h2
      have h3 : -(|e ω| * |μ|) ≤ e ω * (step (4 * v + S ω) (μ + e ω) - step (4 * v + S ω) (e ω)) := by
        refine (neg_le_neg (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))).trans ?_
        rw [← abs_mul]; exact neg_abs_le _
      simp only
      linarith
    refine le_trans ?_ this
    rw [integral_sub (integrable_sub₂ (i2.div_const _) (iU.const_mul _)) (iab.const_mul _), integral_sub (i2.div_const _) (iU.const_mul _), integral_div, integral_const_mul,
      integral_const_mul, m2]
    have k1 : ∫ ω, |e ω| ∂P ≤ √v := by
      exact integral_le_sqrt he.abs (by simpa only [Pi.abs_apply, sq_abs] using m2.le)
    have k2 : 7 / (80 * (4 * v)) * ∫ ω, (e ω ^ 2 - S ω) ^ 2 ∂P ≤ 7 / 80 * v := by
      refine (mul_le_mul_of_nonneg_left m4 (by positivity)).trans_eq ?_
      field_simp
    have := mul_le_mul_of_nonneg_left k1 (abs_nonneg μ)
    linarith
  -- in own standard errors
  have r0 := Real.sqrt_pos.2 hv
  have rr := Real.sq_sqrt hv.le
  set m := |μ| / √v with hm
  have em : |μ| = m * √v := by rw [hm]; field_simp
  have em2 : μ ^ 2 = m ^ 2 * v := by rw [← sq_abs, em, mul_pow, rr]
  have g := guard_number (m := m) (A := A / v) (by positivity) (by rw [le_div_iff₀ hv]; linarith) (by rw [le_div_iff₀ hv]; exact A2)
    (by rw [le_div_iff₀ hv]; have : |μ| * √v = m * v := by rw [em, mul_assoc, ← sq, rr]
        linarith)
  have g' := mul_le_mul_of_nonneg_right g hv.le
  have eA : A / v * v = A := div_mul_cancel₀ _ hv.ne'
  have best : v - 1 / (1 + m ^ 2) * v ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 := by
    rw [em2, ← sub_nonneg]
    have : (1 - c) ^ 2 * v + c ^ 2 * (m ^ 2 * v) - (v - 1 / (1 + m ^ 2) * v) = v * (c * (1 + m ^ 2) - 1) ^ 2 / (1 + m ^ 2) := by field_simp; ring
    rw [this]; positivity
  rw [hE]
  nlinarith

section Years
variable {T : Type*} [Fintype T] {x : T → Ω → ℝ} {τ : T → ℝ}

/-- The guarded rate of one cohort: `y` the mean of the years, measured from the tariff, `v` its variance. -/
noncomputable def guard (v : ℝ) (x : T → ℝ) : ℝ :=
  (∑ t, x t) / Fintype.card T - 9 / 50 * step (4 * v + yearVar x) ((∑ t, x t) / Fintype.card T)

/-- **Better than own experience, any claims law**: `n ≥ 2` independent years at level `μ` from the tariff, any laws with a variance, `v = Στ/n²` the variance of their mean. The guarded rate's mean
error is at most that of any fixed credibility, chosen knowing `μ`, plus `0.93v`. With own experience for the guarded rate the last term is `v` (take `μ = 0`). -/
theorem years_guard (hT : 1 < Fintype.card T) (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t)
    {v : ℝ} (hv : v = (∑ t, τ t) / Fintype.card T ^ 2) (v0 : 0 < v) (μ c : ℝ) :
    ∫ ω, (guard v (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 + 93 / 100 * v := by
  obtain ⟨U, e1, s1, e4⟩ := years_sq hT hi h2 m0 m2
  have n0 : (Fintype.card T : ℝ) ≠ 0 := by positivity
  have n2 : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
  have he : MemLp (fun ω => (∑ t, x t ω) / Fintype.card T) 2 P := by
    simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun t _ => h2 t).const_mul (Fintype.card T : ℝ)⁻¹
  have hS : Integrable (fun ω => yearVar fun t => x t ω) P := by
    by_contra h
    rw [integral_undef h, ← hv] at s1; exact v0.ne s1
  have hy : ∀ ω, (∑ t, (μ + x t ω)) / Fintype.card T = μ + (∑ t, x t ω) / Fintype.card T := fun ω => by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ n0]
  simp only [guard, hy, yearVar_add _ hT]
  refine guard_le v0 he hS (fun ω => yearVar_nonneg _ hT) (by rw [e1, hv]) (by rw [s1, hv]) U (e4.trans ?_) μ c
  rw [← hv]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg v)
  rw [div_le_iff₀ (by linarith)]; linarith

/-- **It adds up**: cohorts with given tariffs, `μ j` the level's distance from its tariff, any numbers of years from two on, any weights. Against every table of fixed credibilities, one per cohort, at
most `0.93` of own experience's error is lost. The cohorts may depend on each other. -/
theorem years_guard_sum {J : Type*} [Fintype J] {T : J → Type*} [∀ j, Fintype (T j)] {x : ∀ j, T j → Ω → ℝ} {τ : ∀ j, T j → ℝ} (hT : ∀ j, 1 < Fintype.card (T j))
    (hi : ∀ j, iIndepFun (x j) P) (h2 : ∀ j t, MemLp (x j t) 2 P) (m0 : ∀ j t, ∫ ω, x j t ω ∂P = 0) (m2 : ∀ j t, ∫ ω, x j t ω ^ 2 ∂P = τ j t)
    {v w : J → ℝ} (hv : ∀ j, v j = (∑ t, τ j t) / Fintype.card (T j) ^ 2) (v0 : ∀ j, 0 < v j) (hw : ∀ j, 0 ≤ w j) (μ c : J → ℝ) :
    ∑ j, w j * ∫ ω, (guard (v j) (fun t => μ j + x j t ω) - μ j) ^ 2 ∂P
      ≤ ∑ j, w j * ((1 - c j) ^ 2 * v j + c j ^ 2 * μ j ^ 2) + 93 / 100 * ∑ j, w j * v j := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have := mul_le_mul_of_nonneg_left (years_guard (hT j) (hi j) (h2 j) (m0 j) (m2 j) (hv j) (v0 j) (μ j) (c j)) (hw j)
  linarith

end Years

end Credibility.KPrice
