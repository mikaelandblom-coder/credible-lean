import Credibility.Distribution.CompoundPoisson
import Credibility.ForMathlib.Probability.ChebyshevIntegral
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-!
# A cohort of frequency–severity years: a noisy record goes with a high mean

**Distribution layer:** compound Poisson claims (`Distribution/CompoundPoisson`); nothing in the core depends on this file.

* `cohortLaw F Q ι`: the level is random (law `Q` of the expected number of claims a year; the size law `F` does not depend on it), the years
  independent given it, equal volumes.
* `lintegral_cohortLaw_mul_le`: `E[xₛ e^{-u·spread}] ≤ E[xₛ] E[e^{-u·spread}]`, for every claim-size law, level law and number of years.

Idea: `e^{-u·spread}` is an average over centres `m` of `∏ₜ e^{-u(xₜ - m)²}`, so the years separate. Weighting a year by its claims adds
one claim to it, which moves that year's factor away from the others', and a product of equal factors is largest unshifted
(`lintegral_shift_mul_pow_le`). A higher level means more claims in every year, which spreads them more (`lintegral_seen_pow_antitone`).
-/

open MeasureTheory ProbabilityTheory Finset Measure
open scoped NNReal ENNReal

namespace Credibility.FreqSev

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

/-! ### A cohort's years -/

/-- The Gaussian window `exp(-u(x - m)²)`. -/
noncomputable def win (u m : ℝ) (x : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(u * (x - m) ^ 2)))

@[fun_prop]
lemma measurable_win (u : ℝ) : Measurable fun p : ℝ × ℝ≥0 => win u p.1 p.2 := by unfold win; fun_prop

@[fun_prop]
lemma measurable_win_right (u m : ℝ) : Measurable (win u m) := by unfold win; fun_prop

/-- A year's claims seen through the window. -/
noncomputable def seen (u : ℝ) (r : ℝ≥0) (m : ℝ) : ℝ≥0∞ := ∫⁻ x, win u m x ∂yearLaw F r

@[fun_prop]
lemma measurable_seen (u : ℝ) (r : ℝ≥0) : Measurable (seen F u r) :=
  (measurable_win u).lintegral_prod_right'

omit [IsProbabilityMeasure F] in
lemma lintegral_win_add (u : ℝ) (r : ℝ≥0) (m : ℝ) (y : ℝ≥0) :
    ∫⁻ x, win u m (x + y) ∂yearLaw F r = seen F u r (m - y) := by
  refine lintegral_congr fun x => ?_
  unfold win; congr 4; push_cast; ring

/-- More expected claims, less seen in total. -/
theorem lintegral_seen_pow_antitone (u : ℝ) (n : ℕ) {r r' : ℝ≥0} (h : r ≤ r') :
    ∫⁻ m, seen F u r' m ^ n ≤ ∫⁻ m, seen F u r m ^ n := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  have e : ∀ m, seen F u (r + d) m = ∫⁻ y, seen F u r (m - y) ∂yearLaw F d := fun m => by
    rw [seen, add_comm, yearLaw_add, lintegral_conv (by fun_prop)]
    refine lintegral_congr fun y => ?_
    rw [← lintegral_win_add]
    exact lintegral_congr fun x => by rw [add_comm]
  calc ∫⁻ m, seen F u (r + d) m ^ n ≤ ∫⁻ m, ∫⁻ y, seen F u r (m - y) ^ n ∂yearLaw F d := by
        refine lintegral_mono fun m => ?_
        rw [e]
        exact lintegral_pow_le (by fun_prop) n
    _ = ∫⁻ y, (∫⁻ m, seen F u r (m - y) ^ n) ∂yearLaw F d := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ _, (∫⁻ m, seen F u r m ^ n) ∂yearLaw F d :=
        lintegral_congr fun y => lintegral_sub_right_eq_self (fun m => seen F u r m ^ n) _
    _ = _ := by simp

variable {ι : Type*} [Fintype ι]

/-- A cohort's average year. -/
noncomputable def avg (x : ι → ℝ≥0) : ℝ := (∑ t, (x t : ℝ)) / Fintype.card ι

/-- The spread of a cohort's years, `Σₜ(xₜ - x̄)²`: any variance estimate of a cohort with equal yearly volumes is a multiple. -/
noncomputable def spread (x : ι → ℝ≥0) : ℝ := ∑ t, ((x t : ℝ) - avg x) ^ 2

@[fun_prop]
lemma measurable_spread : Measurable (spread : (ι → ℝ≥0) → ℝ) := by unfold spread avg; fun_prop

lemma prod_win [Nonempty ι] (u m : ℝ) (x : ι → ℝ≥0) :
    ∏ t, win u m (x t) = ENNReal.ofReal (Real.exp (-(u * spread x)))
      * ENNReal.ofReal (Real.exp (-(u * Fintype.card ι * (avg x - m) ^ 2))) := by
  have hT : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have hs : ∑ t, (x t : ℝ) = Fintype.card ι * avg x := by rw [avg]; field_simp
  unfold win
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  rw [spread, sum_neg_distrib, ← mul_sum]
  have e : ∑ t, ((x t : ℝ) - m) ^ 2 = ∑ t, ((x t : ℝ) - avg x) ^ 2 + Fintype.card ι * (avg x - m) ^ 2 := by
    have h2 : ∀ t, ((x t : ℝ) - m) ^ 2 = ((x t : ℝ) - avg x) ^ 2 + (2 * (avg x - m) * x t + (m ^ 2 - avg x ^ 2)) :=
      fun t => by ring
    simp_rw [h2, sum_add_distrib, ← mul_sum, hs]
    simp; ring
  rw [e]; ring

/-- The window's total mass. -/
noncomputable def mass (ι : Type*) [Fintype ι] (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ m : ℝ, ENNReal.ofReal (Real.exp (-(u * Fintype.card ι * m ^ 2)))

lemma lintegral_prod_win [Nonempty ι] (u : ℝ) (x : ι → ℝ≥0) :
    ∫⁻ m, ∏ t, win u m (x t) = mass ι u * ENNReal.ofReal (Real.exp (-(u * spread x))) := by
  simp_rw [prod_win]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm, mass]
  congr 1
  exact lintegral_sub_left_eq_self (fun m => ENNReal.ofReal (Real.exp (-(u * Fintype.card ι * m ^ 2)))) (avg x)

lemma mass_ne [Nonempty ι] {u : ℝ} (hu : 0 < u) : mass ι u ≠ 0 ∧ mass ι u ≠ ⊤ := by
  have hb : 0 < u * Fintype.card ι := by positivity
  have hi := integrable_exp_neg_mul_sq hb
  have : mass ι u = ENNReal.ofReal (√(Real.pi / (u * Fintype.card ι))) := by
    rw [← integral_gaussian, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (Real.exp_pos _).le), mass]
    simp only [neg_mul]
  rw [this]
  exact ⟨by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity, ENNReal.ofReal_ne_top⟩

lemma lintegral_pi_prod (P : Measure ℝ≥0) [IsProbabilityMeasure P] (f : ι → ℝ≥0 → ℝ≥0∞) (hf : ∀ t, Measurable (f t)) :
    ∫⁻ x, ∏ t, f t (x t) ∂Measure.pi (fun _ : ι => P) = ∏ t, ∫⁻ x, f t x ∂P := by
  have hi : iIndepFun (fun t (x : ι → ℝ≥0) => f t (x t)) (Measure.pi fun _ : ι => P) :=
    iIndepFun_pi (X := f) fun t => (hf t).aemeasurable
  have := lintegral_prod_eq_prod_lintegral_of_indepFun univ _ hi fun t => (hf t).comp (measurable_pi_apply t)
  rw [this]
  exact prod_congr rfl fun t _ => (measurePreserving_eval (fun _ : ι => P) t).lintegral_comp (hf t)

variable [Nonempty ι]

/-- `E exp(-u·spread)` for a cohort with `r` expected claims a year. -/
lemma mass_mul_lintegral (u : ℝ) (r : ℝ≥0) :
    mass ι u * ∫⁻ x, ENNReal.ofReal (Real.exp (-(u * spread x))) ∂Measure.pi (fun _ : ι => yearLaw F r)
      = ∫⁻ m, seen F u r m ^ Fintype.card ι := by
  rw [← lintegral_const_mul _ (by fun_prop)]
  simp_rw [← lintegral_prod_win]
  rw [lintegral_lintegral_swap (by unfold win; fun_prop)]
  refine lintegral_congr fun m => ?_
  rw [lintegral_pi_prod _ (fun _ => win u m) fun _ => by fun_prop]
  simp [seen]

/-- **The sign, one year's claims, given the level:** a year's claims and `exp(-u·spread)` pull against each other. -/
lemma mass_mul_lintegral_mul_le (u : ℝ) (r : ℝ≥0) (s : ι) :
    mass ι u * ∫⁻ x, x s * ENNReal.ofReal (Real.exp (-(u * spread x))) ∂Measure.pi (fun _ : ι => yearLaw F r)
      ≤ r * (∫⁻ y, y ∂F) * ∫⁻ m, seen F u r m ^ Fintype.card ι := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  rw [← lintegral_const_mul _ (by fun_prop)]
  have e : ∀ x : ι → ℝ≥0, mass ι u * (x s * ENNReal.ofReal (Real.exp (-(u * spread x))))
      = ∫⁻ m, ∏ t, (if t = s then (x t : ℝ≥0∞) else 1) * win u m (x t) := fun x => by
    simp_rw [prod_mul_distrib, prod_ite_eq' univ s, mem_univ, ite_true]
    rw [lintegral_const_mul _ (by unfold win; fun_prop), lintegral_prod_win]
    ring
  simp_rw [e]
  rw [lintegral_lintegral_swap (by
    refine Measurable.aemeasurable (Finset.measurable_prod _ fun t _ => ?_)
    by_cases h : t = s <;> simp only [h, ite_true, ite_false] <;> unfold win <;> fun_prop)]
  have e2 : ∀ m, ∫⁻ x, ∏ t, (if t = s then (x t : ℝ≥0∞) else 1) * win u m (x t) ∂Measure.pi (fun _ : ι => yearLaw F r)
      = r * ∫⁻ y, y * (seen F u r (m - y) * seen F u r m ^ n) ∂F := fun m => by
    rw [lintegral_pi_prod _ (fun t z => (if t = s then (z : ℝ≥0∞) else 1) * win u m z) fun t => by
      by_cases h : t = s <;> simp only [h, ite_true, ite_false] <;> fun_prop]
    rw [← mul_prod_erase univ _ (mem_univ s)]
    have : ∀ t ∈ univ.erase s, ∫⁻ z, (if t = s then (z : ℝ≥0∞) else 1) * win u m z ∂yearLaw F r = seen F u r m :=
      fun t ht => by simp [(mem_erase.1 ht).1, seen]
    rw [prod_congr rfl this, prod_const, card_erase_of_mem (mem_univ s), card_univ, hn, Nat.add_sub_cancel]
    simp only [ite_true]
    rw [lintegral_yearLaw_mul F r (by fun_prop), mul_assoc, ← lintegral_mul_const _ (by
      simp_rw [lintegral_win_add]; fun_prop)]
    simp_rw [lintegral_win_add, mul_assoc]
  simp_rw [e2]
  have hms : Measurable fun m => ∫⁻ y : ℝ≥0, y * (seen F u r (m - y) * seen F u r m ^ n) ∂F :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ≥0 => (p.2 : ℝ≥0∞) * (seen F u r (p.1 - p.2) * seen F u r p.1 ^ n))
      (by fun_prop)
  rw [lintegral_const_mul _ hms, lintegral_lintegral_swap (by fun_prop), mul_assoc]
  gcongr
  rw [← lintegral_mul_const (μ := F) _ (measurable_coe_nnreal_ennreal), hn]
  refine lintegral_mono fun y => ?_
  beta_reduce
  rw [lintegral_const_mul (y : ℝ≥0∞) (f := fun m => seen F u r (m - y) * seen F u r m ^ n) (by fun_prop)]
  exact mul_le_mul' le_rfl (lintegral_shift_mul_pow_le (measurable_seen F u r) n y)

/-- **A cohort's years.** The level is random: the expected number of claims a year has any law `Q`; given it, the years
are independent with the frequency–severity law. Every claim is counted in units where the yearly volumes are equal. -/
noncomputable def cohortLaw (Q : Measure ℝ≥0) (ι : Type*) [Fintype ι] : Measure (ι → ℝ≥0) :=
  Q.bind fun r => Measure.pi fun _ : ι => yearLaw F r

omit [Nonempty ι] in
lemma measurable_pi_yearLaw : Measurable fun r => Measure.pi fun _ : ι => yearLaw F r := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun t _ => (Measure.measurable_coe (hs t (Set.mem_univ t))).comp (measurable_yearLaw F)

omit [Nonempty ι] in
lemma lintegral_cohortLaw (Q : Measure ℝ≥0) {h : (ι → ℝ≥0) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x, h x ∂cohortLaw F Q ι = ∫⁻ r, ∫⁻ x, h x ∂Measure.pi (fun _ : ι => yearLaw F r) ∂Q :=
  lintegral_bind (measurable_pi_yearLaw F).aemeasurable hh.aemeasurable

omit [Nonempty ι] in
/-- The expected claims of a year. -/
lemma lintegral_cohortLaw_eval (Q : Measure ℝ≥0) (s : ι) :
    ∫⁻ x, x s ∂cohortLaw F Q ι = (∫⁻ r, r ∂Q) * ∫⁻ y, y ∂F := by
  rw [lintegral_cohortLaw F Q (by fun_prop), ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun r => ?_
  have h := lintegral_yearLaw_mul F r (h := 1) measurable_one
  simp only [Pi.one_apply, mul_one, lintegral_const, measure_univ] at h
  rw [← h]
  exact (measurePreserving_eval (fun _ : ι => yearLaw F r) s).lintegral_comp (f := fun x : ℝ≥0 => (x : ℝ≥0∞)) (by fun_prop)

/-- **Frequency–severity claims: a noisy record goes with a high mean.** Years of equal volume, any number of them, any
law of claim size, any law of the level (the expected number of claims; the sizes do not depend on it). For every `u ≥ 0`, `E[xₛ exp(-u·spread)] ≤ E[xₛ] E[exp(-u·spread)]`: among cohorts,
those whose years agree closely have, on average, claims below the mean. No condition on skewness, tails or variance. -/
theorem lintegral_cohortLaw_mul_le (Q : Measure ℝ≥0) [IsProbabilityMeasure Q] {u : ℝ} (hu : 0 ≤ u) (s : ι) :
    ∫⁻ x, x s * ENNReal.ofReal (Real.exp (-(u * spread x))) ∂cohortLaw F Q ι
      ≤ (∫⁻ x, x s ∂cohortLaw F Q ι) * ∫⁻ x, ENNReal.ofReal (Real.exp (-(u * spread x))) ∂cohortLaw F Q ι := by
  have hP : IsProbabilityMeasure (cohortLaw F Q ι) :=
    ⟨by have := lintegral_cohortLaw F Q (ι := ι) (h := 1) measurable_one; simpa using this⟩
  rcases hu.eq_or_lt with rfl | hu
  · simp
  obtain ⟨h0, h1⟩ := mass_ne (ι := ι) hu
  set M := ∫⁻ y, (y : ℝ≥0∞) ∂F
  set H : ℝ≥0 → ℝ≥0∞ := fun r => ∫⁻ x, ENNReal.ofReal (Real.exp (-(u * spread x))) ∂Measure.pi (fun _ : ι => yearLaw F r)
  have hHm : Measurable H := (Measure.measurable_lintegral (by fun_prop)).comp (measurable_pi_yearLaw F)
  have hH : ∀ r r', r ≤ r' → H r' ≤ H r := fun r r' h => by
    refine (ENNReal.mul_le_mul_iff_right h0 h1).1 ?_
    rw [mass_mul_lintegral, mass_mul_lintegral]
    exact lintegral_seen_pow_antitone F u _ h
  rw [lintegral_cohortLaw_eval, lintegral_cohortLaw F Q (by fun_prop), lintegral_cohortLaw F Q (by fun_prop)]
  calc _ ≤ ∫⁻ r, M * (r * H r) ∂Q := lintegral_mono fun r => by
        refine (ENNReal.mul_le_mul_iff_right h0 h1).1 ((mass_mul_lintegral_mul_le F u r s).trans_eq ?_)
        rw [← mass_mul_lintegral]; ring
    _ = M * ∫⁻ r, r * H r ∂Q := lintegral_const_mul _ (by fun_prop)
    _ ≤ M * ((∫⁻ r, r ∂Q) * ∫⁻ r, H r ∂Q) := by
        gcongr
        exact lintegral_mul_le_of_monotone_antitone (by fun_prop) hHm (fun _ _ h => ENNReal.coe_le_coe.2 h) hH
    _ = _ := by ring

end Credibility.FreqSev
