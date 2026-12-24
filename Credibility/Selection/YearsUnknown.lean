import Credibility.Selection.YearsGuard
import Credibility.Selection.ScoreOwn
/-!
# A guard that does not know the noise variance (Finding 183)

Finding 176's rule needs the variance `v` of the cohort's own mean. Without it:
* `two_years_never`: with two years no rule has a smaller guaranteed price than own experience, whatever it does with the two numbers.
* `three_step_ge`, `block_facts`: with three independent years, or three blocks of years, the step `m·S/(S + m²)`, `S` the variance estimate from the three means and `m` their mean, follows the noise for every claims law.
* `years_unknown`: so own experience less an eighth of that step, averaged over the ways to cut the years into three blocks, has a price of at most `0.982v` for every number of years from three on, every level and every claims law
  with a variance; the years' variances may differ.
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

/-- What a pair of years contributes when a third one multiplies it. -/
noncomputable def pairTerm (y z : ℝ) : ℝ := y * z * (y + z) / (y ^ 2 + y * z + z ^ 2)

lemma pair_pos {y z : ℝ} (h : y ≠ 0 ∨ z ≠ 0) : 0 < y ^ 2 + y * z + z ^ 2 := by
  rcases h with h | h
  · nlinarith [sq_nonneg (y + 2 * z), sq_pos_of_ne_zero h]
  · nlinarith [sq_nonneg (2 * y + z), sq_pos_of_ne_zero h]

lemma abs_pairTerm_le (y z : ℝ) : |pairTerm y z| ≤ |y + z| := by
  by_cases h : y ≠ 0 ∨ z ≠ 0
  · have p := pair_pos h
    rw [pairTerm, abs_div, abs_of_pos p, div_le_iff₀ p, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y + z), sq_nonneg y, sq_nonneg z]
  · push Not at h
    simp [pairTerm, h.1, h.2]

/-- **The inequality behind three years.** The last three terms have mean zero for independent years with mean zero. -/
lemma three_pointwise (x y z : ℝ) :
    (x + y + z) ^ 2 / 54 - 1 / 12 * (x * pairTerm y z + y * pairTerm z x + z * pairTerm x y)
      ≤ (x + y + z) ^ 2 * (3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2) / (9 * (3 * (x ^ 2 + y ^ 2 + z ^ 2) + (x + y + z) ^ 2)) := by
  have deg : ∀ a : ℝ, a ^ 2 / 54 ≤ a ^ 2 * (3 * a ^ 2 - a ^ 2) / (9 * (3 * a ^ 2 + a ^ 2)) := fun a => by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · have : a ^ 2 * (3 * a ^ 2 - a ^ 2) / (9 * (3 * a ^ 2 + a ^ 2)) = a ^ 2 / 18 := by field_simp; ring
      rw [this]; linarith [sq_nonneg a]
  by_cases h1 : y ≠ 0 ∨ z ≠ 0
  swap
  · push Not at h1; obtain ⟨rfl, rfl⟩ := h1; simpa [pairTerm] using deg x
  by_cases h2 : z ≠ 0 ∨ x ≠ 0
  swap
  · push Not at h2; obtain ⟨rfl, rfl⟩ := h2; simpa [pairTerm] using deg y
  by_cases h3 : x ≠ 0 ∨ y ≠ 0
  swap
  · push Not at h3; obtain ⟨rfl, rfl⟩ := h3; simpa [pairTerm] using deg z
  have p1 := pair_pos h1
  have p2 := pair_pos h2
  have p3 := pair_pos h3
  have d : 0 < 3 * (x ^ 2 + y ^ 2 + z ^ 2) + (x + y + z) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg (y + z), sq_nonneg (x + y + z)]
  have b1 : 0 ≤ 2 * (x + y + z) ^ 2 - 3 * (x * y + y * z + z * x) := by nlinarith [sq_nonneg (x + y + z), sq_nonneg x, sq_nonneg y, sq_nonneg z]
  have b2 : 0 ≤ (x + y + z) ^ 2 - 3 * (x * y + y * z + z * x) := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  have key : (x + y + z) ^ 2 * (3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2) / (9 * (3 * (x ^ 2 + y ^ 2 + z ^ 2) + (x + y + z) ^ 2))
        - ((x + y + z) ^ 2 / 54 - 1 / 12 * (x * pairTerm y z + y * pairTerm z x + z * pairTerm x y))
      = (x + y + z) ^ 2 * ((2 * (x + y + z) ^ 2 - 3 * (x * y + y * z + z * x)) * ((x - y) * (y - z) * (z - x)) ^ 2
          + 3 * (x * y + y * z + z * x) ^ 2 * (3 / 4 * (((y - z) * (y + z - x)) ^ 2 + ((z - x) * (z + x - y)) ^ 2 + ((x - y) * (x + y - z)) ^ 2)
            + 1 / 2 * (x + y + z) ^ 2 * ((x + y + z) ^ 2 - 3 * (x * y + y * z + z * x))))
        / (54 * (3 * (x ^ 2 + y ^ 2 + z ^ 2) + (x + y + z) ^ 2) * ((y ^ 2 + y * z + z ^ 2) * (z ^ 2 + z * x + x ^ 2) * (x ^ 2 + x * y + y ^ 2))) := by
    have n1 := p1.ne'
    have n2 := p2.ne'
    have n3 := p3.ne'
    have n4 := d.ne'
    unfold pairTerm
    generalize hA : y ^ 2 + y * z + z ^ 2 = A at *
    generalize hB : z ^ 2 + z * x + x ^ 2 = B at *
    generalize hC : x ^ 2 + x * y + y ^ 2 = C at *
    generalize hD : 3 * (x ^ 2 + y ^ 2 + z ^ 2) + (x + y + z) ^ 2 = D at *
    field_simp
    subst hA hB hC hD
    ring
  rw [← sub_nonneg, key]
  positivity

/-! ### The rule -/

lemma step_sq_le' {b : ℝ} (hb : 0 ≤ b) (y : ℝ) : step b y ^ 2 ≤ b / 4 := by
  rcases hb.eq_or_lt with rfl | h
  · simp [step]
  · exact step_sq_le h y

lemma abs_step_sub_le' {b : ℝ} (hb : 0 ≤ b) (y z : ℝ) : |step b y - step b z| ≤ |y - z| := by
  rcases hb.eq_or_lt with rfl | h
  · simp [step]
  · exact abs_step_sub_le h y z

/-- Noise times step in one table of three years, at the tariff. -/
lemma three_step_ge (x : Fin 3 → ℝ) :
    (x 0 + x 1 + x 2) ^ 2 / 54 - 1 / 12 * (x 0 * pairTerm (x 1) (x 2) + x 1 * pairTerm (x 2) (x 0) + x 2 * pairTerm (x 0) (x 1))
      ≤ (∑ t, x t) / 3 * step (yearVar x) ((∑ t, x t) / 3) := by
  refine (three_pointwise (x 0) (x 1) (x 2)).trans (le_of_eq ?_)
  have e : yearVar x = (3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - (x 0 + x 1 + x 2) ^ 2) / 18 := by
    simp only [yearVar, Fin.sum_univ_three, Fintype.card_fin]; push_cast; ring
  rw [step, e, Fin.sum_univ_three]
  by_cases h : 3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (x 0 + x 1 + x 2) ^ 2 = 0
  · have : x 0 + x 1 + x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 0 + x 1 + x 2)]
    simp [this]
  · have h' : (3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - (x 0 + x 1 + x 2) ^ 2) / 18 + ((x 0 + x 1 + x 2) / 3) ^ 2 = (3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (x 0 + x 1 + x 2) ^ 2) / 18 := by ring
    rw [h']; field_simp; ring

/-- The number behind `0.98`: `m` the level in own standard errors, `A` the mean of noise times step. -/
lemma three_number {m A : ℝ} (hm : 0 ≤ m) (h1 : 1 / 6 - m ≤ A) (h2 : -(1 / 2) ≤ A) : -(1 / 4) * A ≤ 39 / 40 - 1 / (1 + m ^ 2) := by
  have h : 0 < 1 + m ^ 2 := by positivity
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h]
  rcases le_total m (1 / 4) with a | a
  · nlinarith [mul_le_mul_of_nonneg_right h1 h.le, mul_nonneg (mul_nonneg hm hm) (sub_nonneg.2 a), sq_nonneg (m - 13 / 100)]
  rcases le_total m 1 with b | b
  · nlinarith [mul_le_mul_of_nonneg_right h1 h.le, mul_nonneg (mul_nonneg hm hm) (sub_nonneg.2 b), mul_nonneg (sub_nonneg.2 a) (sub_nonneg.2 a)]
  · nlinarith [mul_le_mul_of_nonneg_right h2 h.le]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- What three independent years give, whatever their laws: `v` the variance of their mean, `f` the step at level `μ`. -/
lemma three_facts {x : Fin 3 → Ω → ℝ} {τ : Fin 3 → ℝ} (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0) (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t)
    {v : ℝ} (hv : v = (∑ t, τ t) / 9) (μ : ℝ) :
    MemLp (fun ω => step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3)) 2 P ∧ ∫ ω, step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) ^ 2 ∂P ≤ v / 4 ∧
      v / 6 - |μ| * √v ≤ ∫ ω, (∑ t, x t ω) / 3 * step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) ∂P ∧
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
  · have hk : ∀ i j k : Fin 3, i ≠ j → i ≠ k → Integrable (fun ω => x i ω * pairTerm (x j ω) (x k ω)) P ∧ ∫ ω, x i ω * pairTerm (x j ω) (x k ω) ∂P = 0 := fun i j k hj hk => by
      have mk : Measurable fun p : ℝ × ℝ => pairTerm p.1 p.2 := by unfold pairTerm; fun_prop
      have am : AEStronglyMeasurable (fun ω => pairTerm (x j ω) (x k ω)) P :=
        (mk.comp_aemeasurable ((h2 j).aestronglyMeasurable.aemeasurable.prodMk (h2 k).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
      have l2 : MemLp (fun ω => pairTerm (x j ω) (x k ω)) 2 P := ((h2 j).add (h2 k)).mono am (.of_forall fun ω => by
        simpa only [Real.norm_eq_abs, Pi.add_apply] using abs_pairTerm_le (x j ω) (x k ω))
      have ind : IndepFun (x i) (fun ω => pairTerm (x j ω) (x k ω)) P :=
        ((hi.indepFun_prodMk₀ (fun t => (h2 t).aestronglyMeasurable.aemeasurable) j k i hj.symm hk.symm).symm).comp measurable_id mk
      exact ⟨integrable_mul₂ (h2 i) l2, by rw [ind.integral_fun_mul_eq_mul_integral (h2 i).aestronglyMeasurable am, m0, zero_mul]⟩
    obtain ⟨k1, z1⟩ := hk 0 1 2 (by decide) (by decide)
    obtain ⟨k2, z2⟩ := hk 1 2 0 (by decide) (by decide)
    obtain ⟨k3, z3⟩ := hk 2 0 1 (by decide) (by decide)
    have iab : Integrable (fun ω => |(∑ t, x t ω) / 3|) P := (he.integrable one_le_two).abs
    have iK : Integrable (fun ω => x 0 ω * pairTerm (x 1 ω) (x 2 ω) + x 1 ω * pairTerm (x 2 ω) (x 0 ω) + x 2 ω * pairTerm (x 0 ω) (x 1 ω)) P := (k1.add k2).add k3
    have i6 : Integrable (fun ω => ((∑ t, x t ω) / 3) ^ 2 / 6 - 1 / 12 * (x 0 ω * pairTerm (x 1 ω) (x 2 ω) + x 1 ω * pairTerm (x 2 ω) (x 0 ω) + x 2 ω * pairTerm (x 0 ω) (x 1 ω))) P :=
      (i2.div_const _).sub (iK.const_mul _)
    have : ∫ ω, (((∑ t, x t ω) / 3) ^ 2 / 6 - 1 / 12 * (x 0 ω * pairTerm (x 1 ω) (x 2 ω) + x 1 ω * pairTerm (x 2 ω) (x 0 ω) + x 2 ω * pairTerm (x 0 ω) (x 1 ω))
        - |μ| * |(∑ t, x t ω) / 3|) ∂P ≤ ∫ ω, (∑ t, x t ω) / 3 * step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) ∂P := by
      refine integral_mono (i6.sub (iab.const_mul _)) ief fun ω => ?_
      have h1 := three_step_ge fun t => x t ω
      have h2 := abs_step_sub_le' (S0 ω) (μ + (∑ t, x t ω) / 3) ((∑ t, x t ω) / 3)
      rw [add_sub_cancel_right] at h2
      have h3 : -(|(∑ t, x t ω) / 3| * |μ|) ≤ (∑ t, x t ω) / 3 * (step (yearVar fun t => x t ω) (μ + (∑ t, x t ω) / 3) - step (yearVar fun t => x t ω) ((∑ t, x t ω) / 3)) := by
        refine (neg_le_neg (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))).trans ?_
        rw [← abs_mul]; exact neg_abs_le _
      have h4 : ((∑ t, x t ω) / 3) ^ 2 / 6 = (x 0 ω + x 1 ω + x 2 ω) ^ 2 / 54 := by rw [Fin.sum_univ_three]; ring
      simp only [h4]
      linarith
    refine le_trans ?_ this
    rw [integral_sub i6 (iab.const_mul _), integral_sub (i2.div_const _) (iK.const_mul _), integral_div, integral_const_mul, integral_const_mul, e1,
      integral_add (integrable_add₂ k1 k2) k3, integral_add k1 k2, z1, z2, z3]
    have k1 : ∫ ω, |(∑ t, x t ω) / 3| ∂P ≤ √v := integral_le_sqrt he.abs (by simpa only [Pi.abs_apply, sq_abs] using e1.le)
    have := mul_le_mul_of_nonneg_left k1 (abs_nonneg μ)
    linarith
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
      3 * n * (V / 6 - |μ| * √V) ≤ ∫ ω, (∑ t, x t ω) * blockStep μ (fun i => (∑ t ∈ a i, x t ω) / n) ∂P ∧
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

/-- **The guarded rate without a known variance**: `y` the mean of the `N` years measured from the tariff, less an eighth of the step `m·S/(S + m²)` averaged over the `N` ways to cut `3⌊N/3⌋` consecutive years into three equal blocks;
`m` is the mean of the three block means and `S` its usual variance estimate. With three years it is `y − ⅛·y·S/(S + y²)`. -/
noncomputable def freeGuard {N : ℕ} [NeZero N] (x : ZMod N → ℝ) : ℝ :=
  (∑ t, x t) / N - 1 / 8 * ((∑ k, blockStep 0 fun i => (∑ t ∈ cyc (N / 3) k i, x t) / (N / 3 : ℕ)) / N)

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

/-- **From three years on no variance need be known.** `N ≥ 3` independent years at level `μ` from a given tariff, any claims laws with a variance, `v = Στ/N²` the variance of their mean. The guarded rate, which sees only the years
and the tariff, has mean error at most that of any fixed credibility, chosen knowing `μ` and `v`, plus `0.982v`. For own experience the last term is `v`. -/
theorem years_unknown {N : ℕ} [NeZero N] (hN : 3 ≤ N) {x : ZMod N → Ω → ℝ} {τ : ZMod N → ℝ} (hi : iIndepFun x P) (h2 : ∀ t, MemLp (x t) 2 P) (m0 : ∀ t, ∫ ω, x t ω ∂P = 0)
    (m2 : ∀ t, ∫ ω, x t ω ^ 2 ∂P = τ t) {v : ℝ} (hv : v = (∑ t, τ t) / N ^ 2) (v0 : 0 < v) (μ c : ℝ) :
    ∫ ω, (freeGuard (fun t => μ + x t ω) - μ) ^ 2 ∂P ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 + 491 / 500 * v := by
  set n := N / 3 with hn
  have n1 : 1 ≤ n := by omega
  have n3 : 3 * n ≤ N := by omega
  have n5 : N ≤ 5 * n := by omega
  have r1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have r3 : 3 * (n : ℝ) ≤ N := by exact_mod_cast n3
  have r5 : (N : ℝ) ≤ 5 * n := by exact_mod_cast n5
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
  have iB : ∫ ω, (∑ k, f k ω) ^ 2 ∂P ≤ N ^ 2 * (5 / 12 * v) := by
    have : ∀ ω, (∑ k, f k ω) ^ 2 ≤ N * ∑ k, f k ω ^ 2 := fun ω => by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod N))) (f := fun k => f k ω)
      rwa [card_univ, cN] at this
    refine (integral_mono hF.integrable_sq ((integrable_finsetSum _ fun k _ => (F2 k).integrable_sq).const_mul _) this).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (F2 k).integrable_sq]
    have a : ∑ k, ∫ ω, f k ω ^ 2 ∂P ≤ N ^ 2 * v / (3 * n) / 4 := by
      rw [← sV, sum_div]; exact sum_le_sum fun k _ => (B k).2.1
    have b : (N : ℝ) ^ 2 * v / (3 * n) / 4 ≤ N * (5 / 12 * v) := by
      rw [div_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right r5 (mul_nonneg N0.le v0.le)]
    calc _ ≤ (N : ℝ) * (N * (5 / 12 * v)) := mul_le_mul_of_nonneg_left (a.trans b) N0.le
      _ = _ := by ring
  have iA : ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P = ∑ k, ∫ ω, (∑ t, x t ω) * f k ω ∂P := by
    simp only [mul_sum]
    rw [integral_finsetSum _ fun k _ => integrable_mul₂ he (F2 k)]
  have A2 : -(1 / 2) * (N ^ 2 * v) ≤ ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P := by
    rw [iA]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun k _ => (B k).2.2.2)
    rw [← mul_sum, sum_neg_distrib, ← sum_div, sV]; field_simp
  have A1 : N ^ 2 * (v / 6 - |μ| * √v) ≤ ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P := by
    rw [iA]
    refine le_trans ?_ (sum_le_sum fun k _ => (B k).2.2.1)
    rw [← mul_sum, sum_sub_distrib, ← sum_div, ← mul_sum, sV]
    have q : 3 * n * ∑ k, √(V k) ≤ N ^ 2 * √v := by
      have s1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod N))) (f := fun k => √(V k))
      rw [card_univ, cN] at s1
      simp only [Real.sq_sqrt (V0 _), sV] at s1
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow (3 * (n : ℝ)), mul_pow _ (√v), Real.sq_sqrt v0.le]
      calc _ ≤ (3 * (n : ℝ)) ^ 2 * (N * (N ^ 2 * v / (3 * n))) := mul_le_mul_of_nonneg_left s1 (by positivity)
        _ = 3 * n * (N ^ 3 * v) := by field_simp
        _ ≤ N * (N ^ 3 * v) := mul_le_mul_of_nonneg_right r3 (by positivity)
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left q (abs_nonneg μ)
    have e : 3 * (n : ℝ) * (N ^ 2 * v / (3 * n) / 6) = N ^ 2 * (v / 6) := by field_simp
    linarith
  -- the loss
  have hT : 1 < Fintype.card (Fin 3) := by simp
  have g : ∀ ω, freeGuard (fun t => μ + x t ω) - μ = (∑ t, x t ω) / N - 1 / 8 * ((∑ k, f k ω) / N) := fun ω => by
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
  have E : ∫ ω, (freeGuard (fun t => μ + x t ω) - μ) ^ 2 ∂P
      = (N ^ 2 * v - 1 / 4 * ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P + 1 / 64 * ∫ ω, (∑ k, f k ω) ^ 2 ∂P) / N ^ 2 := by
    have : ∀ ω, (freeGuard (fun t => μ + x t ω) - μ) ^ 2
        = ((∑ t, x t ω) ^ 2 - 1 / 4 * ((∑ t, x t ω) * ∑ k, f k ω) + 1 / 64 * (∑ k, f k ω) ^ 2) / N ^ 2 := fun ω => by rw [g]; field_simp; ring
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
  have A1' : v / 6 - |μ| * √v ≤ A := by rw [hA, le_div_iff₀ NN]; linarith
  have A2' : -(1 / 2) * v ≤ A := by rw [hA, le_div_iff₀ NN]; linarith
  have g := three_number (m := m) (A := A / v) (by positivity) (by rw [le_div_iff₀ v0]; have : |μ| * √v = m * v := by rw [em, mul_assoc, ← sq, rr]
                                                                   linarith) (by rw [le_div_iff₀ v0]; exact A2')
  have g' := mul_le_mul_of_nonneg_right g v0.le
  have eA : A / v * v = A := div_mul_cancel₀ _ v0.ne'
  have best : v - 1 / (1 + m ^ 2) * v ≤ (1 - c) ^ 2 * v + c ^ 2 * μ ^ 2 := by
    rw [em2, ← sub_nonneg]
    have : (1 - c) ^ 2 * v + c ^ 2 * (m ^ 2 * v) - (v - 1 / (1 + m ^ 2) * v) = v * (c * (1 + m ^ 2) - 1) ^ 2 / (1 + m ^ 2) := by field_simp; ring
    rw [this]; positivity
  have L : (∫ ω, (freeGuard (fun t => μ + x t ω) - μ) ^ 2 ∂P) ≤ v - 1 / 4 * A + 5 / 768 * v := by
    rw [E, hA, div_le_iff₀ NN]
    have : (v - 1 / 4 * ((∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P) / N ^ 2) + 5 / 768 * v) * (N : ℝ) ^ 2
        = N ^ 2 * v - 1 / 4 * ∫ ω, (∑ t, x t ω) * ∑ k, f k ω ∂P + 1 / 64 * (N ^ 2 * (5 / 12 * v)) := by field_simp; ring
    rw [this]; linarith
  nlinarith

end Credibility.KPrice
