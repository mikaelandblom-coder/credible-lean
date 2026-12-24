import Credibility.Selection.KFloor
import Credibility.Selection.ScorePrice
import Credibility.Distribution.PreTestNormal
/-!
# The price of not knowing `k` grows like `√J` under normal noise (Finding 168)

`KFloor.lean` for normal noise. `gaussian_mills`: the upper tail of the standard normal is at least `φ(h)·h/(h² + 1)`. `overlap_gaussian`: two normal levels three
standard deviations apart are confused with total probability at least 0.119. `exists_normal_floor`: for every rule for `k` some portfolio of `n + 1` cohorts
costs it at least `√n/60 − 1` cohorts' noise more than the best fixed `k`.
-/

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Credibility.KPrice

local notation "φ" => gaussianPDFReal 0 1

lemma hasDerivAt_pdf (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
    have := ((((hasDerivAt_id x).sub_const 0).pow 2).neg).div_const (2 * ((1 : ℝ≥0) : ℝ))
    refine this.congr_deriv ?_
    simp; ring
  have h2 := h1.exp.const_mul (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
  refine h2.congr_deriv ?_
  simp only [gaussianPDFReal]; ring

lemma integrable_pow_pdf (n : ℕ) : Integrable fun x => φ x * x ^ n := by
  refine PreTest.integrable_pdf_mul one_ne_zero ?_
  have : MemLp id n (gaussianReal 0 1) := memLp_id_gaussianReal n
  have h := this.integrable_norm_pow'
  refine h.mono' (by fun_prop) (.of_forall fun x => by simp)

lemma integral_sq_pdf : ∫ x, φ x * x ^ 2 = 1 := by
  have h : ∫ x, φ x * (1 - x ^ 2) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => x * φ x) (fun x => ?_) ?_ ?_
    · exact ((hasDerivAt_id x).mul (hasDerivAt_pdf x)).congr_deriv (by simp only [id]; ring)
    · refine ((integrable_pow_pdf 0).sub (integrable_pow_pdf 2)).congr (.of_forall fun x => ?_)
      simp only [Pi.sub_apply]; ring
    · simpa [mul_comm] using integrable_pow_pdf 1
  have i0 : Integrable φ := integrable_gaussianPDFReal 0 1
  simp only [mul_sub, mul_one] at h
  rw [integral_sub i0 (integrable_pow_pdf 2), integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
  linarith

lemma integral_four_pdf : ∫ x, φ x * x ^ 4 = 3 := by
  have h : ∫ x, (3 * (φ x * x ^ 2) - φ x * x ^ 4) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => x ^ 3 * φ x) (fun x => ?_) ?_ ?_
    · exact ((hasDerivAt_pow 3 x).mul (hasDerivAt_pdf x)).congr_deriv (by push_cast; ring)
    · exact ((integrable_pow_pdf 2).const_mul 3).sub (integrable_pow_pdf 4)
    · simpa [mul_comm] using integrable_pow_pdf 3
  rw [integral_sub ((integrable_pow_pdf 2).const_mul 3) (integrable_pow_pdf 4), integral_const_mul, integral_sq_pdf] at h
  linarith

lemma integral_sq_gaussian : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simpa using integral_sq_pdf

/-- `Var e² = 2` for a standard normal `e`. -/
lemma integral_sq_sub_one_sq : ∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : ∀ x, φ x • (x ^ 2 - 1) ^ 2 = φ x * x ^ 4 - 2 * (φ x * x ^ 2) + φ x := fun x => by simp only [smul_eq_mul]; ring
  simp only [this]
  have i0 : Integrable φ := integrable_gaussianPDFReal 0 1
  have i4 : Integrable fun x => φ x * x ^ 4 - 2 * (φ x * x ^ 2) := (integrable_pow_pdf 4).sub ((integrable_pow_pdf 2).const_mul 2)
  rw [integral_add i4 i0, integral_sub (integrable_pow_pdf 4) ((integrable_pow_pdf 2).const_mul 2), integral_const_mul,
    integral_sq_pdf, integral_four_pdf, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  norm_num

/-- **A lower bound for the normal tail** (Mills). -/
lemma gaussian_mills (h : ℝ) : φ h * (h / (h ^ 2 + 1)) ≤ (gaussianReal 0 1).real (Set.Ioi h) := by
  have hd : ∀ x ∈ Set.Ici h, HasDerivAt (fun x => -(φ x * (x / (x ^ 2 + 1)))) (φ x * (1 - 2 / (x ^ 2 + 1) ^ 2)) x := fun x _ => by
    have p : x ^ 2 + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => x / (x ^ 2 + 1)) ((1 * (x ^ 2 + 1) - x * (2 * x)) / (x ^ 2 + 1) ^ 2) x := by
      have := (hasDerivAt_id x).div (((hasDerivAt_pow 2 x).add_const 1)) p
      refine this.congr_deriv ?_
      simp only [id]; push_cast; ring
    refine (((hasDerivAt_pdf x).mul h1).neg).congr_deriv ?_
    field_simp; ring
  have i0 : Integrable φ := integrable_gaussianPDFReal 0 1
  have i1 : IntegrableOn (fun x => φ x * (1 - 2 / (x ^ 2 + 1) ^ 2)) (Set.Ioi h) := by
    refine (i0.const_mul 1).integrableOn.mono' ?_ (.of_forall fun x => ?_)
    · have m1 : Measurable fun x : ℝ => (x ^ 2 + 1) ^ 2 := by fun_prop
      exact ((measurable_gaussianPDFReal 0 1).mul (measurable_const.sub (measurable_const.div m1))).aestronglyMeasurable
    · have p : 1 ≤ (x ^ 2 + 1) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg x])
      have q0 : 0 ≤ 2 / (x ^ 2 + 1) ^ 2 := by positivity
      have q1 : 2 / (x ^ 2 + 1) ^ 2 ≤ 2 := div_le_self (by norm_num) p
      have := gaussianPDFReal_nonneg 0 1 x
      rw [norm_mul, norm_of_nonneg this, one_mul]
      exact mul_le_of_le_one_right this (by rw [norm_eq_abs, abs_le]; constructor <;> linarith)
  have lim : Filter.Tendsto (fun x => -(φ x * (x / (x ^ 2 + 1)))) Filter.atTop (nhds 0) := by
    have t1 : Filter.Tendsto φ Filter.atTop (nhds 0) := by
      have := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (f := φ) (f' := fun x => -x * φ x) (fun x _ => hasDerivAt_pdf x)
        (by simpa [mul_comm] using (integrable_pow_pdf 1).neg.integrableOn) i0.integrableOn
      exact this
    have : Filter.Tendsto (fun x => φ x * (x / (x ^ 2 + 1))) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (.of_forall fun x => ?_) t1
      have := gaussianPDFReal_nonneg 0 1 x
      rw [norm_mul, norm_of_nonneg this]
      refine mul_le_of_le_one_right this ?_
      rw [norm_eq_abs, abs_div, abs_of_pos (show 0 < x ^ 2 + 1 by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]
    simpa using this.neg
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' hd i1 lim
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
  have : ∫ x in Set.Ioi h, φ x * (1 - 2 / (x ^ 2 + 1) ^ 2) ≤ ∫ x in Set.Ioi h, φ x := by
    refine setIntegral_mono i1 i0.integrableOn fun x => ?_
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 x) (by have : 0 ≤ 2 / (x ^ 2 + 1) ^ 2 := by positivity
                                                                    linarith)
  linarith

/-- **Two levels `2h` standard deviations apart are confused with total probability at least twice the tail beyond `h`**, whatever set of data
is read as the higher one. -/
lemma overlap_gaussian {a b h : ℝ} (hh : 0 ≤ h) (hab : b - a = 2 * h) {A : Set ℝ} (hA : MeasurableSet A) :
    2 * (gaussianReal 0 1).real (Set.Ioi h) ≤ (gaussianReal 0 1).real {e | a + e ∉ A} + (gaussianReal 0 1).real {e | b + e ∈ A} := by
  have i0 : Integrable φ := integrable_gaussianPDFReal 0 1
  have re : ∀ (D : ℝ) (S : Set ℝ), MeasurableSet S → (gaussianReal 0 1).real {e | D + e ∈ S} = ∫ x, S.indicator (fun x => φ (x - D)) x := fun D S hS => by
    have mS : MeasurableSet {e | D + e ∈ S} := (measurable_const.add measurable_id) hS
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x),
      ← integral_indicator mS, ← integral_sub_right_eq_self _ D]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx]
  have isub : ∀ (D : ℝ) (S : Set ℝ), MeasurableSet S → Integrable (S.indicator fun x => φ (x - D)) := fun D S hS => (i0.comp_sub_right D).indicator hS
  set c := a + h with hc
  have sy : ∀ x, φ (-x) = φ x := fun x => by simp [gaussianPDFReal]
  have mono : ∀ {x y : ℝ}, |x| ≤ |y| → φ y ≤ φ x := fun {x y} hxy => by
    simp only [gaussianPDFReal, sub_zero]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have := sq_le_sq.2 hxy
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e1 : (gaussianReal 0 1).real (Set.Ioi h) = ∫ x, (Set.Ioi c).indicator (fun x => φ (x - a)) x := by
    rw [← re a _ measurableSet_Ioi]; congr 1; ext e; simp [hc]
  have e2 : (gaussianReal 0 1).real (Set.Ioi h) = ∫ x, (Set.Iic c).indicator (fun x => φ (x - b)) x := by
    rw [← re b _ measurableSet_Iic]
    have : (gaussianReal 0 1).real (Set.Ioi h) = (gaussianReal 0 1).real (Set.Iio (-h)) := by
      have k := gaussianReal_map_neg (μ := 0) (v := 1)
      rw [neg_zero] at k
      nth_rewrite 1 [← k]
      rw [map_measureReal_apply measurable_neg measurableSet_Ioi]; congr 1; ext e; simp
    have na : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [this, measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 1) (a := -h))]
    congr 1; ext e; simp only [Set.mem_Iic, Set.mem_ofPred_eq]; constructor <;> intro _ <;> linarith
  have l : (gaussianReal 0 1).real {e | a + e ∉ A} = ∫ x, (Aᶜ).indicator (fun x => φ (x - a)) x := re a Aᶜ hA.compl
  rw [two_mul, l, re b A hA]
  nth_rewrite 1 [e1]
  rw [e2, ← integral_add (isub a _ measurableSet_Ioi) (isub b _ measurableSet_Iic), ← integral_add (isub a _ hA.compl) (isub b _ hA)]
  refine integral_mono ((isub a _ measurableSet_Ioi).add (isub b _ measurableSet_Iic)) ((isub a _ hA.compl).add (isub b _ hA)) fun x => ?_
  simp only
  rcases le_or_gt x c with hx | hx
  · have : φ (x - b) ≤ φ (x - a) := by
      refine mono (sq_le_sq.1 ?_)
      nlinarith [mul_nonneg hh (sub_nonneg.2 hx)]
    by_cases hxA : x ∈ A <;> simp [Set.indicator, hxA, hx, not_lt.2 hx, this]
  · have : φ (x - a) ≤ φ (x - b) := by
      refine mono (sq_le_sq.1 ?_)
      nlinarith [mul_nonneg hh (sub_nonneg.2 hx.le)]
    by_cases hxA : x ∈ A <;> simp [Set.indicator, hxA, hx, not_le.2 hx, this]

lemma tail_bound : 0.119 ≤ 2 * (gaussianReal 0 1).real (Set.Ioi (3 / 2)) := by
  have h := gaussian_mills (3 / 2)
  have h1 : (0.1294 : ℝ) ≤ φ (3 / 2) := by
    have e : φ (3 / 2) = (√(2 * π))⁻¹ * exp (-(9 / 8)) := by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one]; norm_num
    have s1 : √(2 * π) ≤ 2.5067 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [pi_lt_d4]
    have s0 : 0 < √(2 * π) := by positivity
    have x1 : (0.3246 : ℝ) ≤ exp (-(9 / 8)) := by
      have a1 : exp (1 / 8 : ℝ) ≤ 1.1332 := by
        have := Real.exp_bound' (x := 1 / 8) (by norm_num) (by norm_num) (n := 4) (by norm_num)
        refine this.trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have a2 : exp (9 / 8 : ℝ) ≤ 1.1332 * 2.7182818286 := by
        rw [show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, exp_add]
        exact mul_le_mul a1 exp_one_lt_d9.le (exp_pos _).le (by norm_num)
      rw [exp_neg]
      refine le_trans ?_ (inv_anti₀ (exp_pos _) a2)
      norm_num
    rw [e]
    have := inv_anti₀ s0 s1
    calc (0.1294 : ℝ) ≤ 2.5067⁻¹ * 0.3246 := by norm_num
      _ ≤ _ := mul_le_mul this x1 (by norm_num) (by positivity)
  nlinarith

variable {B : Type*} [Fintype B]

/-- **Not knowing `k` costs of the order of `√J` in some portfolio, whatever the rule.** Normal noise with known variance, a given average, and `n ≥ 100` cohorts of one very
large volume beside one small cohort. Whatever the data are used for to choose the credibility `ph`, there is a level `D` of the small cohort (the large ones stand at the
average) and a fixed `p` whose mean total error is lower by `√n/60 − 1` cohorts' noise. -/
theorem exists_normal_floor (hn : 100 ≤ Fintype.card B) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ ph : (Option B → ℝ) → ℝ, Measurable ph → (∀ x, 0 ≤ ph x ∧ ph x ≤ 1) → ∃ D p, 0 ≤ p ∧ p ≤ 1 ∧
      risk (gaussianReal 0 1) (Measure.pi fun _ : B => gaussianReal 0 1) N D (fun _ => p) + (√(Fintype.card B) / 60 - 1)
        ≤ risk (gaussianReal 0 1) (Measure.pi fun _ : B => gaussianReal 0 1) N D ph := by
  set n : ℝ := (Fintype.card B : ℝ) with hnn
  have n0 : 100 ≤ n := by rw [hnn]; exact_mod_cast hn
  set r := √(n - 9 / 4) with hr
  have r2 : r ^ 2 = n - 9 / 4 := sq_sqrt (by linarith)
  have rn : 0.988 * √n ≤ r := by
    rw [hr]; refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt (by linarith)]; norm_num; linarith
  have sn : √n ^ 2 = n := sq_sqrt (by linarith)
  have s0 : 0 < √n := sqrt_pos.2 (by linarith)
  have r3 : 3 / 2 ≤ r := le_sqrt_of_sq_le (by norm_num; linarith)
  refine ⟨2 * (4 * n + (r - 3 / 2) + (r + 3 / 2)), by linarith, fun ph hm hph => ?_⟩
  have g2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  let P : Measure (B → ℝ) := Measure.pi fun _ : B => gaussianReal 0 1
  have ev : ∀ b : B, MeasurePreserving (fun E : B → ℝ => E b) P (gaussianReal 0 1) := fun b => measurePreserving_eval _ b
  have ind : iIndepFun (fun (b : B) (E : B → ℝ) => E b) P := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h2 : ∀ b : B, MemLp (fun E : B → ℝ => E b) 2 P := fun b => g2.comp_measurePreserving (ev b)
  have q4 : MemLp (fun x : ℝ => x ^ 2 - 1) 2 (gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
    have h4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
      have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow'
      refine this.mono' (by fun_prop) (.of_forall fun x => by simp)
    have h2' : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := g2.integrable_sq
    refine ((h4.sub (h2'.const_mul 2)).add (integrable_const 1)).congr (.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hq : ∀ b : B, MemLp (fun E : B → ℝ => E b ^ 2 - 1) 2 P := fun b => q4.comp_measurePreserving (ev b)
  have m2 : ∀ b : B, ∫ E, E b ^ 2 ∂P = 1 := fun b => by
    rw [← integral_sq_gaussian, ← (ev b).map_eq, integral_map (ev b).measurable.aemeasurable (by fun_prop)]
  have m4 : ∀ b : B, ∫ E, (E b ^ 2 - 1) ^ 2 ∂P ≤ 2 * 1 ^ 2 := fun b => by
    refine le_of_eq ?_
    rw [one_pow, mul_one, ← integral_sq_sub_one_sq, ← (ev b).map_eq, integral_map (ev b).measurable.aemeasurable (by fun_prop)]
  obtain ⟨tS, tv⟩ := sq_total (v := 1) ind h2 hq m2 m4
  simp only [one_mul, one_pow, mul_one, ← hnn] at tS tv
  have E2 : MemLp (fun E : B → ℝ => ∑ b, E b ^ 2) 2 P := by
    refine (memLp_congr_ae (.of_forall fun E => ?_)).1 (tS.add (memLp_const n))
    simp
  have En : ∫ E, ∑ b, E b ^ 2 ∂P = n := by
    rw [integral_finsetSum _ fun b _ => (h2 b).integrable_sq]; simp [m2, hnn]
  set τ : ℝ := 0.119 with hτ
  obtain ⟨D, -, p, p0, p1, h⟩ := exists_floor (ν := gaussianReal 0 1) (Q := P) hm hph g2 integral_sq_gaussian.le E2 En tv (g := 3 * r) (by linarith)
    (a := r - 3 / 2) (b := r + 3 / 2) (by linarith) (by linarith) (by nlinarith) (by nlinarith) (τ := τ) (by norm_num) (by norm_num)
    (fun A hA => tail_bound.trans (overlap_gaussian (by norm_num) (by ring) hA)) (N := 2 * (4 * n + (r - 3 / 2) + (r + 3 / 2))) (by linarith)
  refine ⟨D, p, p0, p1, le_trans (add_le_add le_rfl ?_) h⟩
  have N0 : (0 : ℝ) < 4 * n + (r - 3 / 2) + (r + 3 / 2) := by linarith
  rw [show 2 / (2 * (4 * n + (r - 3 / 2) + (r + 3 / 2))) * (4 * n + (r - 3 / 2) + (r + 3 / 2)) = 1 by
    rw [div_mul_eq_mul_div, div_self (mul_pos two_pos N0).ne']]
  have k1 : √(2 * n) ≤ 1.4143 * √n := by
    rw [sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by rw [sqrt_le_left (by norm_num)]; norm_num) s0.le
  have k2 : (1 - τ) * (2 * n) / (4 * (3 * r)) ≤ 0.1488 * √n := by
    rw [div_le_iff₀ (by linarith), hτ]
    nlinarith [mul_le_mul_of_nonneg_left rn s0.le]
  rw [hτ] at k2 ⊢
  linarith

end Credibility.KPrice
