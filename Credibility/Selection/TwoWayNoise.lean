import Credibility.Selection.ShockTimes
/-!
# Own noise estimates when every year has its own shock (Finding 182)

`J` cohorts, `T` years, one shock a year common to all cohorts. A cohort's spread between its years contains the shocks.
* `no_own_estimate`: no nonnegative estimate from the table is right on average for one cohort in every such world, even if all noise is ±b by fair coins.
* `twoWay`: the spread between the years after each year's volume-weighted average is taken off. `twoWay_price_le`: with these estimates, too low by a little on average, `k` chosen by the score keeps the bound for any
  claims law; the shocks cost at most 18 more cohorts' noise, whatever their size and the number of cohorts. Equally large years. `twoWay_shock_le`: the same for the loss with the shocks in it.
-/

open Finset MeasureTheory ProbabilityTheory

open Credibility.SpreadPrice (wAvg)

namespace Credibility.KPrice

variable {J T : Type*} [Fintype J] [Fintype T]

/-! ### No estimate for one cohort -/

/-- **None is right on average.** `s` estimates `c` times cohort `j`'s sum of squared noise sizes from the table; year shocks `ζ` any numbers, cell noise `±b` by independent fair coins (`σ`). If `s ≥ 0` it cannot be
right on average for all `ζ` and `b`: another table is always explained by a world where cohort `j` has no noise and its years' differences are the shocks. -/
theorem no_own_estimate [DecidableEq J] [DecidableEq T] [Nonempty T] (j : J) {c : ℝ} (hc : 0 < c) {s : (J → T → ℝ) → ℝ} (s0 : ∀ X, 0 ≤ s X) :
    ¬ ∀ (ζ : T → ℝ) (b : J → T → ℝ), (∑ σ : J → T → Bool, s fun i t => ζ t + (if σ i t then b i t else -b i t)) / Fintype.card (J → T → Bool) = c * ∑ t, b j t ^ 2 := by
  intro h
  have n0 : (0 : ℝ) < Fintype.card (J → T → Bool) := by exact_mod_cast Fintype.card_pos
  have z : ∀ X, s X = 0 := fun X => by
    have k := h (fun t => X j t) (fun i t => X i t - X j t)
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero, div_eq_zero_iff, n0.ne', or_false] at k
    rw [sum_eq_zero_iff_of_nonneg fun σ _ => s0 _] at k
    simpa using k (fun _ _ => true) (mem_univ _)
  have k := h 0 fun _ _ => 1
  simp only [z, sum_const_zero, zero_div, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at k
  have : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  exact (mul_pos hc this).ne k

/-! ### Residuals after the year effect -/

/-- Cohort `j`'s own noise estimate, per unit of volume, after each year's volume-weighted average over the cohorts is taken off. -/
noncomputable def twoWay (w : J → ℝ) (x : J → T → ℝ) (j : J) : ℝ := yearVar fun t => x j t - wAvg w fun i => x i t

/-- The years' common shocks and the levels drop out. -/
lemma twoWay_shock {w : J → ℝ} (hW : ∑ j, w j ≠ 0) (hT : 1 < Fintype.card T) (μ : J → ℝ) (ζ : T → ℝ) (x : J → T → ℝ) (j : J) :
    twoWay w (fun j t => μ j + ζ t + x j t) j = twoWay w x j := by
  rw [twoWay, twoWay, ← yearVar_add (fun t => x j t - wAvg w fun i => x i t) hT (μ j - wAvg w μ)]
  congr 1; ext t
  have : wAvg w (fun i => μ i + ζ t + x i t) = wAvg w μ + ζ t + wAvg w fun i => x i t := by
    simp only [wAvg, mul_add, sum_add_distrib, ← sum_mul]; field_simp
  rw [this]; ring

/-- The product of two rows' deviations from their means, on the scale of `yearVar`. -/
noncomputable def yearCov (x y : T → ℝ) : ℝ := (∑ t, (x t - (∑ i, x i) / Fintype.card T) * (y t - (∑ i, y i) / Fintype.card T)) / (Fintype.card T * (Fintype.card T - 1))

lemma yearVar_sub (x y : T → ℝ) : yearVar (fun t => x t - y t) = yearVar x - 2 * yearCov x y + yearVar y := by
  simp only [yearVar, yearCov]
  rw [← mul_div_assoc, ← sub_div, ← add_div, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun t _ => by rw [sum_sub_distrib, sub_div]; ring

lemma yearCov_sum (a : J → ℝ) (x : J → T → ℝ) (y : T → ℝ) : yearCov (fun t => ∑ j, a j * x j t) y = ∑ j, a j * yearCov (x j) y := by
  simp only [yearCov, ← mul_div_assoc, ← sum_div]
  congr 1
  simp only [mul_sum]; rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset T))]
  refine sum_congr rfl fun t _ => ?_
  have : (∑ i, ∑ j, a j * x j i) / (Fintype.card T : ℝ) = ∑ j, a j * ((∑ i, x j i) / Fintype.card T) := by
    rw [sum_comm, sum_div]; exact sum_congr rfl fun j _ => by rw [← mul_sum, mul_div_assoc]
  rw [this, ← sum_sub_distrib, sum_mul]; exact sum_congr rfl fun j _ => by ring

lemma yearCov_self (x : T → ℝ) : yearCov x x = yearVar x := by
  simp only [yearCov, yearVar, sq]

/-- In every table the residual estimates sum to no more than the estimates without year effects. -/
lemma sum_twoWay {w : J → ℝ} (hW : ∑ j, w j ≠ 0) (x : J → T → ℝ) :
    ∑ j, w j * twoWay w x j = ∑ j, w j * yearVar (x j) - (∑ j, w j) * yearVar fun t => wAvg w fun i => x i t := by
  have e : ∑ j, w j * yearCov (x j) (fun t => wAvg w fun i => x i t) = (∑ j, w j) * yearVar fun t => wAvg w fun i => x i t := by
    rw [← yearCov_sum, ← yearCov_self]
    have : (fun t => ∑ j, w j * x j t) = fun t => ∑ _i : Unit, (∑ j, w j) * wAvg w fun i => x i t := by
      ext t; simp only [univ_unique, sum_singleton, wAvg]; field_simp
    rw [this, yearCov_sum (J := Unit) (fun _ => ∑ j, w j) (fun _ t => wAvg w fun i => x i t)]; simp
  simp only [twoWay, yearVar_sub, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  have : ∑ j, w j * (2 * yearCov (x j) fun t => wAvg w fun i => x i t) = 2 * ∑ j, w j * yearCov (x j) (fun t => wAvg w fun i => x i t) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [this, e]; ring

/-- One pair of credibilities (`d` their difference times the own-weight correction) in one table. -/
lemma twoWay_diff_le [Nonempty J] (hT : 1 < Fintype.card T) {w d : J → ℝ} (hw : ∀ j, 0 < w j) (d1 : ∀ j, d j ≤ 1) (x : J → T → ℝ) {D : T → ℝ}
    (hD : ∀ t, |∑ j, d j * (w j * (x j t - (∑ i, x j i) / Fintype.card T))| ≤ D t) :
    2 * ∑ j, d j * (w j * twoWay w x j - w j * yearVar (x j))
      ≤ (∑ t, D t ^ 2) / (2 * (∑ j, w j) * (Fintype.card T * (Fintype.card T - 1))) + 10 * (∑ j, w j) * yearVar fun t => wAvg w fun i => x i t := by
  have n1 : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have hW : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  set W := ∑ j, w j with hWd
  set g : T → ℝ := fun t => wAvg w fun i => x i t with hg
  set N : ℝ := Fintype.card T * (Fintype.card T - 1) with hN
  have N0 : 0 < N := mul_pos (by linarith) (by linarith)
  set g' : T → ℝ := fun t => g t - (∑ i, g i) / Fintype.card T with hg'
  set Z : T → ℝ := fun t => ∑ j, d j * (w j * (x j t - (∑ i, x j i) / Fintype.card T)) with hZ
  have V0 : 0 ≤ yearVar g := yearVar_nonneg _ hT
  have Vg : yearVar g = (∑ t, g' t ^ 2) / N := rfl
  have cv : ∑ j, d j * (w j * yearCov (x j) g) = (∑ t, Z t * g' t) / N := by
    simp only [yearCov, ← mul_div_assoc, ← sum_div, ← hN]
    congr 1
    simp only [hZ, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun j _ => by ring
  have e : ∑ j, d j * (w j * twoWay w x j - w j * yearVar (x j)) = -2 * ((∑ t, Z t * g' t) / N) + (∑ j, d j * w j) * yearVar g := by
    rw [← cv, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [twoWay, yearVar_sub (x j) g]; ring
  have dW : (∑ j, d j * w j) * yearVar g ≤ W * yearVar g :=
    mul_le_mul_of_nonneg_right (sum_le_sum fun j _ => by nlinarith [hw j, d1 j]) V0
  have pt : ∀ t, -4 * (Z t * g' t) ≤ D t ^ 2 / (2 * W) + 8 * W * g' t ^ 2 := fun t => by
    have a : Z t ^ 2 ≤ D t ^ 2 := sq_le_sq' (by linarith [neg_abs_le (Z t), hD t]) ((le_abs_self _).trans (hD t))
    have b : Z t ^ 2 / (2 * W) ≤ D t ^ 2 / (2 * W) := by gcongr
    have c : 0 ≤ (Z t + 4 * W * g' t) ^ 2 / (2 * W) := by positivity
    have : (Z t + 4 * W * g' t) ^ 2 / (2 * W) = Z t ^ 2 / (2 * W) + 4 * (Z t * g' t) + 8 * W * g' t ^ 2 := by field_simp; ring
    linarith
  have sm : -4 * ((∑ t, Z t * g' t) / N) ≤ (∑ t, D t ^ 2) / (2 * W * N) + 8 * W * yearVar g := by
    have := sum_le_sum fun t (_ : t ∈ univ) => pt t
    rw [← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum] at this
    have k := div_le_div_of_nonneg_right this N0.le
    rw [add_div, div_div, mul_div_assoc, mul_div_assoc, ← Vg] at k
    exact k
  rw [e]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The mean of the variance estimate of a combination of the cohorts. -/
lemma integral_yearVar_comb (hT : 1 < Fintype.card T) (a : J → ℝ) {x : J → T → Ω → ℝ} {τ : J → T → ℝ} (hJ : iIndepFun (fun j ω t => x j t ω) P) (hi : ∀ j, iIndepFun (x j) P)
    (h2 : ∀ j t, MemLp (x j t) 2 P) (m0 : ∀ j t, ∫ ω, x j t ω ∂P = 0) (m2 : ∀ j t, ∫ ω, x j t ω ^ 2 ∂P = τ j t) :
    Integrable (fun ω => yearVar fun t => ∑ j, a j * x j t ω) P ∧
      ∫ ω, yearVar (fun t => ∑ j, a j * x j t ω) ∂P = (∑ j, a j ^ 2 * ∑ t, τ j t) / Fintype.card T ^ 2 := by
  classical
  have hs : ∀ j, MemLp (fun ω => ∑ t, x j t ω) 2 P := fun j => memLp_finsetSum univ fun t _ => h2 j t
  have hg : ∀ t, MemLp (fun ω => ∑ j, a j * x j t ω) 2 P := fun t => memLp_finsetSum univ fun j _ => (h2 j t).const_mul _
  have hS : MemLp (fun ω => ∑ t, ∑ j, a j * x j t ω) 2 P := memLp_finsetSum univ fun t _ => hg t
  have e1 : ∀ t, ∫ ω, (∑ j, a j * x j t ω) ^ 2 ∂P = ∑ j, a j ^ 2 * τ j t := fun t => by
    rw [integral_sum_sq (Y := fun j ω => a j * x j t ω) (hJ.comp (fun j y => a j * y t) fun j => by fun_prop) (fun j => (h2 j t).const_mul _) fun j => by
      rw [integral_const_mul, m0, mul_zero]]
    exact sum_congr rfl fun j _ => by simp only [mul_pow]; rw [integral_const_mul, m2]
  have e2 : ∫ ω, (∑ t, ∑ j, a j * x j t ω) ^ 2 ∂P = ∑ j, a j ^ 2 * ∑ t, τ j t := by
    have : ∀ ω, ∑ t, ∑ j, a j * x j t ω = ∑ j, a j * ∑ t, x j t ω := fun ω => by rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [mul_sum]
    simp only [this]
    rw [integral_sum_sq (Y := fun j ω => a j * ∑ t, x j t ω) (hJ.comp (fun j y => a j * ∑ t, y t) fun j => by fun_prop) (fun j => (hs j).const_mul _) fun j => by
      rw [integral_const_mul, integral_finsetSum _ fun t _ => (h2 j t).integrable one_le_two]; simp [m0]]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_pow]
    rw [integral_const_mul, integral_sum_sq (hi j) (h2 j) (m0 j)]; simp only [m2]
  have k : ∀ ω, yearVar (fun t => ∑ j, a j * x j t ω) = (∑ t, ∑ j, a j * x j t ω) ^ 2 / (Fintype.card T : ℝ) ^ 2
      - ((∑ t, ∑ j, a j * x j t ω) ^ 2 - ∑ t, (∑ j, a j * x j t ω) ^ 2) / (Fintype.card T * (Fintype.card T - 1)) := fun ω => by
    have := sq_sub_yearVar (fun t => ∑ j, a j * x j t ω) hT
    rw [div_pow] at this; linarith
  have i1 := hS.integrable_sq
  have i2 : Integrable (fun ω => ∑ t, (∑ j, a j * x j t ω) ^ 2) P := integrable_finsetSum _ fun t _ => (hg t).integrable_sq
  have i12 : Integrable (fun ω => (∑ t, ∑ j, a j * x j t ω) ^ 2 - ∑ t, (∑ j, a j * x j t ω) ^ 2) P := i1.sub i2
  simp only [k]
  refine ⟨(i1.div_const _).sub (i12.div_const _), ?_⟩
  rw [integral_sub (i1.div_const _) (i12.div_const _), integral_div, integral_div, integral_sub i1 i2, integral_finsetSum _ fun t _ => (hg t).integrable_sq, e2]
  simp only [e1]
  rw [sum_comm]; simp [mul_sum]

/-- **The price of the year effects**: one random number that bounds, for every pair of credibilities at once, what the residual estimates add to the price; its mean is at most `18` cohorts' noise. -/
lemma exists_twoWay_bound [DecidableEq J] [Nonempty J] (hT : 1 < Fintype.card T) {w : J → ℝ} {vm : ℝ} (hw : ∀ j, 0 < w j) {x : J → T → Ω → ℝ} {τ : J → T → ℝ}
    (hvm : ∀ j, w j * ((∑ t, τ j t) / Fintype.card T ^ 2) ≤ vm) (hJ : iIndepFun (fun j ω t => x j t ω) P) (hi : ∀ j, iIndepFun (x j) P) (h2 : ∀ j t, MemLp (x j t) 2 P)
    (m0 : ∀ j t, ∫ ω, x j t ω ∂P = 0) (m2 : ∀ j t, ∫ ω, x j t ω ^ 2 ∂P = τ j t) :
    ∃ F : Ω → ℝ, Integrable F P ∧ ∫ ω, F ω ∂P ≤ 18 * vm ∧ ∀ ω p q, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      2 * ∑ j, (shrink w p j - shrink w q j) * (1 - w j / ∑ i, w i) * (w j * twoWay w (fun j t => x j t ω) j - w j * yearVar fun t => x j t ω) ≤ F ω := by
  classical
  have n1 : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have hW : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  set W := ∑ j, w j with hWd
  set N : ℝ := Fintype.card T * (Fintype.card T - 1) with hN
  have N0 : 0 < N := mul_pos (by linarith) (by linarith)
  let X : T → J → Ω → ℝ := fun t j ω => w j * (x j t ω - (∑ i, x j i ω) / Fintype.card T)
  have hX : ∀ t j, MemLp (X t j) 2 P := fun t j => by
    have : MemLp (fun ω => (∑ i, x j i ω) / Fintype.card T) 2 P := by
      simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun t _ => h2 j t).const_mul (Fintype.card T : ℝ)⁻¹
    exact ((h2 j t).sub this).const_mul _
  have X0 : ∀ t j, ∫ ω, X t j ω ∂P = 0 := fun t j => by
    have i1 : Integrable (fun ω => (∑ i, x j i ω) / Fintype.card T) P := (integrable_finsetSum _ fun t _ => (h2 j t).integrable one_le_two).div_const _
    change ∫ ω, w j * (x j t ω - (∑ i, x j i ω) / Fintype.card T) ∂P = 0
    rw [integral_const_mul, integral_sub ((h2 j t).integrable one_le_two) i1, integral_div, integral_finsetSum _ fun t _ => (h2 j t).integrable one_le_two]
    simp [m0]
  have Xi : ∀ t, iIndepFun (X t) P := fun t => hJ.comp (fun j y => w j * (y t - (∑ i, y i) / Fintype.card T)) fun j => by fun_prop
  have Xn : ∀ t, iIndepFun (fun j ω => -X t j ω) P := fun t => (Xi t).comp (fun j y => -y) fun j => by fun_prop
  choose A A2 A0 Am AX using fun t => exists_uniform_bound w (Xi t) (hX t) (X0 t)
  choose B B2 B0 Bm BX using fun t => exists_uniform_bound w (Xn t) (fun j => (hX t j).neg) fun j => by rw [integral_neg, X0, neg_zero]
  have hY := fun j => years_sq hT (hi j) (h2 j) (m0 j) (m2 j)
  have Vm : ∀ j, ∑ t, ∫ ω, X t j ω ^ 2 ∂P ≤ w j * (N * vm) := fun j => by
    rw [← integral_finsetSum _ fun t _ => (hX t j).integrable_sq]
    have : ∀ ω, ∑ t, X t j ω ^ 2 = w j ^ 2 * N * yearVar fun t => x j t ω := fun ω => by
      simp only [X, yearVar, mul_pow, ← mul_sum, ← hN]; rw [mul_assoc, mul_div_cancel₀ _ N0.ne']
    simp only [this]
    rw [integral_const_mul, (hY j).2.2.1]
    have := mul_le_mul_of_nonneg_left (hvm j) (mul_pos (hw j) N0).le
    calc _ = w j * N * (w j * ((∑ t, τ j t) / (Fintype.card T : ℝ) ^ 2)) := by ring
      _ ≤ _ := this.trans (le_of_eq (by ring))
  obtain ⟨iV, eV⟩ := integral_yearVar_comb hT (fun j => w j / W) hJ hi h2 m0 m2
  have gV : ∀ ω, (yearVar fun t => wAvg w fun i => x i t ω) = yearVar fun t => ∑ j, w j / W * x j t ω := fun ω => by
    congr 1; ext t; simp only [wAvg, sum_div, ← hWd]; exact sum_congr rfl fun j _ => by ring
  have eV' : W * ∫ ω, yearVar (fun t => ∑ j, w j / W * x j t ω) ∂P ≤ vm := by
    rw [eV, sum_div, mul_sum]
    calc _ = ∑ j, w j / W * (w j * ((∑ t, τ j t) / (Fintype.card T : ℝ) ^ 2)) := sum_congr rfl fun j _ => by field_simp
      _ ≤ ∑ j, w j / W * vm := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvm j) (div_nonneg (hw j).le hW.le)
      _ = vm := by rw [← sum_mul, ← sum_div, ← hWd, div_self hW.ne', one_mul]
  have iD : ∀ t, Integrable (fun ω => (A t ω + B t ω) ^ 2) P := fun t => ((A2 t).add (B2 t)).integrable_sq
  have iS : Integrable (fun ω => ∑ t, (A t ω + B t ω) ^ 2) P := integrable_finsetSum _ fun t _ => iD t
  refine ⟨fun ω => (∑ t, (A t ω + B t ω) ^ 2) / (2 * W * N) + 10 * W * yearVar fun t => ∑ j, w j / W * x j t ω, (iS.div_const _).add (iV.const_mul _), ?_, fun ω p q p0 p1 q0 q1 => ?_⟩
  · rw [integral_add (iS.div_const _) (iV.const_mul _), integral_div, integral_const_mul, integral_finsetSum _ fun t _ => iD t]
    have k : ∀ t, ∫ ω, (A t ω + B t ω) ^ 2 ∂P ≤ 16 * ∑ j, ∫ ω, X t j ω ^ 2 ∂P := fun t => by
      have i2 : Integrable (fun ω => 2 * A t ω ^ 2 + 2 * B t ω ^ 2) P := ((A2 t).integrable_sq.const_mul _).add ((B2 t).integrable_sq.const_mul _)
      refine (integral_mono (iD t) i2 fun ω => ?_).trans ?_
      · change (A t ω + B t ω) ^ 2 ≤ 2 * A t ω ^ 2 + 2 * B t ω ^ 2
        nlinarith [sq_nonneg (A t ω - B t ω)]
      · rw [integral_add ((A2 t).integrable_sq.const_mul _) ((B2 t).integrable_sq.const_mul _), integral_const_mul, integral_const_mul]
        have b := Bm t
        simp only [neg_sq] at b
        linarith [Am t]
    have tot : ∑ t, ∫ ω, (A t ω + B t ω) ^ 2 ∂P ≤ 16 * (W * (N * vm)) := by
      refine (sum_le_sum fun t _ => k t).trans ?_
      rw [← mul_sum, sum_comm, hWd, sum_mul]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => Vm j) (by norm_num)
    have : (∑ t, ∫ ω, (A t ω + B t ω) ^ 2 ∂P) / (2 * W * N) ≤ 8 * vm := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · have a0 : ∀ j, 0 ≤ 1 - w j / W := fun j => by
      rw [sub_nonneg, div_le_one hW]; exact single_le_sum (f := w) (fun i _ => (hw i).le) (mem_univ j)
    have a1 : ∀ j, 1 - w j / W ≤ 1 := fun j => by linarith [div_nonneg (hw j).le hW.le]
    have sh : ∀ r, 0 ≤ r → r ≤ 1 → (∀ i j, w i ≤ w j → shrink w r j * (1 - w j / W) ≤ shrink w r i * (1 - w i / W)) ∧
        (∀ j, 0 ≤ shrink w r j * (1 - w j / W)) ∧ ∀ j, shrink w r j * (1 - w j / W) ≤ 1 := fun r r0 r1 =>
      ⟨fun i j h => mul_le_mul (div_le_div_of_nonneg_left (by linarith) (shrink_denom_pos hw r0 r1 i) (by nlinarith))
          (by have := div_le_div_of_nonneg_right h hW.le; linarith) (a0 j) (shrink_nonneg hw r0 r1 i),
        fun j => mul_nonneg (shrink_nonneg hw r0 r1 j) (a0 j), fun j => (mul_le_mul (shrink_le_one hw r0 r1 j) (a1 j) (a0 j) zero_le_one).trans (one_mul _).le⟩
    obtain ⟨sp1, sp2, sp3⟩ := sh p p0 p1
    obtain ⟨sq1, sq2, sq3⟩ := sh q q0 q1
    have := twoWay_diff_le hT hw (d := fun j => (shrink w p j - shrink w q j) * (1 - w j / W)) (fun j => by
      have := sp3 j; have := sq2 j; simp only [sub_mul]; linarith) (fun j t => x j t ω) (D := fun t => A t ω + B t ω) fun t => by
        have a := AX t ω _ sp1 sp2 sp3; have b := BX t ω _ sp1 sp2 sp3
        have c := AX t ω _ sq1 sq2 sq3; have d := BX t ω _ sq1 sq2 sq3
        simp only [mul_neg, sum_neg_distrib] at b d
        have e : ∑ j, (shrink w p j - shrink w q j) * (1 - w j / W) * (w j * (x j t ω - (∑ i, x j i ω) / Fintype.card T))
            = ∑ j, shrink w p j * (1 - w j / W) * X t j ω - ∑ j, shrink w q j * (1 - w j / W) * X t j ω := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
        rw [e, abs_le]; constructor <;> linarith
    rw [gV] at this
    exact this

/-- **`k` chosen by the score with residual noise estimates.** Independent cohorts, `T ≥ 2` equally large independent years, any claims law with a variance. Whatever common year shocks the table contains, the estimates
(`twoWay_shock`) and hence the choice do not see them; the price is that of `integral_ownScore_years_law_le` and `18 vm` more. This is about the noise part of the loss; `twoWay_shock_le` puts the shocks in. -/
theorem twoWay_price_le [DecidableEq J] [Nonempty J] (hT : 1 < Fintype.card T) {w μ v : J → ℝ} {vm δ w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j)
    (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1) {x : J → T → Ω → ℝ} {τ : J → T → ℝ} (hv : ∀ j, v j = w j * ((∑ t, τ j t) / Fintype.card T ^ 2)) (v0 : ∀ j, 0 ≤ v j)
    (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hJ : iIndepFun (fun j ω t => x j t ω) P) (hi : ∀ j, iIndepFun (x j) P) (h2 : ∀ j t, MemLp (x j t) 2 P) (m0 : ∀ j t, ∫ ω, x j t ω ∂P = 0)
    (m2 : ∀ j t, ∫ ω, x j t ω ^ 2 ∂P = τ j t) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbest : ∀ ω, ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * twoWay w (fun j t => x j t ω) j) (ph ω)
        ≤ ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * twoWay w (fun j t => x j t ω) j) p)
    (hown : ∀ ω, ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * twoWay w (fun j t => x j t ω) j) (ph ω)
        ≤ ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * twoWay w (fun j t => x j t ω) j) 1) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (wAvg w fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (wAvg w fun j => μ j + (∑ t, x j t ω) / Fintype.card T) p j - μ j) ^ 2 ∂P
        + lawCost δ (2 * Fintype.card T / (Fintype.card T - 1)) * √(vm * ∑ j, v j) + 24 * vm := by
  have n1 : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have hW : ∑ j, w j ≠ 0 := (sum_pos (fun j _ => hw j) univ_nonempty).ne'
  have Y := fun j => years_sq hT (hi j) (h2 j) (m0 j) (m2 j)
  have he : ∀ j, MemLp (fun ω => (∑ t, x j t ω) / Fintype.card T) 2 P := fun j => by
    simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun t _ => h2 j t).const_mul (Fintype.card T : ℝ)⁻¹
  obtain ⟨F, iF, eF, hF⟩ := exists_twoWay_bound hT hw (fun j => hv j ▸ hvm j) hJ hi h2 m0 m2
  have key := integral_ownScore_law_le (μ := μ) (ε := fun j ω => (∑ t, x j t ω) / Fintype.card T) (t := fun j ω => w j * yearVar fun t => x j t ω)
    (s := fun j ω => w j * twoWay w (fun j t => x j t ω) j)
    (κ := 2 * Fintype.card T / (Fintype.card T - 1)) h1 hlo hhi d0 d1 v0 hvm hm (by have := sub_pos.2 n1; positivity)
    (hJ.comp (fun j y => ((∑ t, y t) / Fintype.card T, w j * yearVar y)) fun j => by unfold yearVar; fun_prop) he (fun j => ?_) (fun j => ?_) (fun j => ?_)
    (fun j ω => mul_nonneg (hw j).le (yearVar_nonneg _ hT)) (fun j => ?_) (fun j => ?_) (fun j ω => mul_nonneg (hw j).le (yearVar_nonneg _ hT)) (fun ω => ?_) hph hbest hown
    iF fun ω => hF ω _ _ (hph ω).1 (hph ω).2 hp0 hp1
  · linarith
  · rw [integral_div, integral_finsetSum _ fun t _ => (h2 j t).integrable one_le_two]; simp [m0]
  · rw [(Y j).2.1, hv, mul_div_cancel_left₀ _ (hw j).ne']
  · simpa only [mul_sub] using (Y j).1.const_mul (w j)
  · rw [integral_const_mul, (Y j).2.2.1, hv]
  · have : ∀ ω, (w j * ((∑ t, x j t ω) / Fintype.card T) ^ 2 - w j * yearVar fun t => x j t ω) ^ 2
        = w j ^ 2 * (((∑ t, x j t ω) / Fintype.card T) ^ 2 - yearVar fun t => x j t ω) ^ 2 := fun ω => by ring
    simp only [this]
    rw [integral_const_mul, hv, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Y j).2.2.2 (sq_nonneg _)
  · rw [sum_twoWay hW]
    exact sub_le_self _ (mul_nonneg (sum_nonneg fun j _ => (hw j).le) (yearVar_nonneg _ hT))

/-- **The same with the shocks in the loss.** The data are `μ j + ζ t + x j t`: a level, a shock common to all cohorts in year `t`, own noise. `k` is chosen from the table by the score with residual estimates. If the
mean shock has mean zero and is independent of the noise and of the chosen `k`, the price is that of `twoWay_price_le`. (The chosen `k` is a function of the table that does not change when a shock is added, so it is
independent of the shocks when the noise is.) -/
theorem twoWay_shock_le [DecidableEq J] [Nonempty J] (hT : 1 < Fintype.card T) {w μ v : J → ℝ} {vm δ w₁ : ℝ} (h1 : 0 < w₁) (hlo : ∀ j, w₁ ≤ w j)
    (hhi : ∀ j, (1 - δ) * w j ≤ w₁) (d0 : 0 ≤ δ) (d1 : δ < 1) {x : J → T → Ω → ℝ} {τ : J → T → ℝ} (hv : ∀ j, v j = w j * ((∑ t, τ j t) / Fintype.card T ^ 2)) (v0 : ∀ j, 0 ≤ v j)
    (hvm : ∀ j, v j ≤ vm) (hm : 0 ≤ vm) (hJ : iIndepFun (fun j ω t => x j t ω) P) (hi : ∀ j, iIndepFun (x j) P) (h2 : ∀ j t, MemLp (x j t) 2 P) (m0 : ∀ j t, ∫ ω, x j t ω ∂P = 0)
    (m2 : ∀ j t, ∫ ω, x j t ω ^ 2 ∂P = τ j t) {ζ : T → Ω → ℝ} (hζ : ∀ t, MemLp (ζ t) 2 P) (z0 : ∀ t, ∫ ω, ζ t ω ∂P = 0) {ph : Ω → ℝ} (hph : ∀ ω, 0 ≤ ph ω ∧ ph ω ≤ 1) (mp : Measurable ph)
    (hx : IndepFun (fun ω => (∑ t, ζ t ω) / Fintype.card T) (fun ω => ((fun j => (∑ t, x j t ω) / Fintype.card T), ph ω)) P) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hbest : ∀ ω, ∀ q ∈ ({p, 1} : Set ℝ), ownScore w (fun j => (∑ t, (μ j + ζ t ω + x j t ω)) / Fintype.card T) (fun j => w j * twoWay w (fun j t => μ j + ζ t ω + x j t ω) j) (ph ω)
        ≤ ownScore w (fun j => (∑ t, (μ j + ζ t ω + x j t ω)) / Fintype.card T) (fun j => w j * twoWay w (fun j t => μ j + ζ t ω + x j t ω) j) q) :
    ∫ ω, ∑ j, w j * (rateP w (fun j => (∑ t, (μ j + ζ t ω + x j t ω)) / Fintype.card T) (wAvg w fun j => (∑ t, (μ j + ζ t ω + x j t ω)) / Fintype.card T) (ph ω) j - μ j) ^ 2 ∂P
      ≤ ∫ ω, ∑ j, w j * (rateP w (fun j => (∑ t, (μ j + ζ t ω + x j t ω)) / Fintype.card T) (wAvg w fun j => (∑ t, (μ j + ζ t ω + x j t ω)) / Fintype.card T) p j - μ j) ^ 2 ∂P
        + lawCost δ (2 * Fintype.card T / (Fintype.card T - 1)) * √(vm * ∑ j, v j) + 24 * vm := by
  have n0 : (Fintype.card T : ℝ) ≠ 0 := by have : (1 : ℝ) < Fintype.card T := by exact_mod_cast hT
                                           linarith
  have hw : ∀ j, 0 < w j := fun j => h1.trans_le (hlo j)
  have hW : ∑ j, w j ≠ 0 := (sum_pos (fun j _ => hw j) univ_nonempty).ne'
  have e : ∀ ω, (fun j => (∑ t, (μ j + ζ t ω + x j t ω)) / (Fintype.card T : ℝ)) = fun j => μ j + (∑ t, x j t ω) / Fintype.card T + (∑ t, ζ t ω) / Fintype.card T := fun ω => by
    ext j; simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring
  have m : ∀ {y : T → Ω → ℝ}, (∀ t, MemLp (y t) 2 P) → MemLp (fun ω => (∑ t, y t ω) / Fintype.card T) 2 P := fun h => by
    simpa only [div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹] using (memLp_finsetSum univ fun t _ => h t).const_mul (Fintype.card T : ℝ)⁻¹
  have x0 : ∫ ω, (∑ t, ζ t ω) / Fintype.card T ∂P = 0 := by
    rw [integral_div, integral_finsetSum _ fun t _ => (hζ t).integrable one_le_two]; simp [z0]
  have hb : ∀ ω, ∀ q ∈ ({p, 1} : Set ℝ), ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * twoWay w (fun j t => x j t ω) j) (ph ω)
      ≤ ownScore w (fun j => μ j + (∑ t, x j t ω) / Fintype.card T) (fun j => w j * twoWay w (fun j t => x j t ω) j) q := fun ω q hq => by
    have := hbest ω q hq
    simp only [twoWay_shock hW hT μ (fun t => ζ t ω) fun j t => x j t ω] at this
    rwa [e, ownScore_add hW, ownScore_add hW] at this
  simp only [e]
  have r1 := shock_rateP (μ := μ) hw (fun j => m (h2 j)) hph mp (m hζ) x0 hx
  have r2 := shock_rateP (μ := μ) hw (fun j => m (h2 j)) (q := fun _ => p) (fun _ => ⟨hp0, hp1⟩) measurable_const (m hζ) x0
    (hx.comp (φ := fun y => y) (ψ := fun z : (J → ℝ) × ℝ => (z.1, p)) measurable_id (by fun_prop))
  rw [r1, r2]
  have := twoWay_price_le (μ := μ) hT h1 hlo hhi d0 d1 hv v0 hvm hm hJ hi h2 m0 m2 hph hp0 hp1 (fun ω => hb ω p (by simp)) fun ω => hb ω 1 (by simp)
  linarith

end Credibility.KPrice
