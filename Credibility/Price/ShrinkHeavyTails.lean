import Credibility.Price.ShrinkRates
import Credibility.HigherMoments.VcKappa
import Credibility.Selection.OwnYears
/-!
# Heavy tails turn the answer round: the own variance knows the own mean's error (Finding 191) [E]

`ShrinkRates` has conditions under which pulling a cohort's noise variance towards the pool helps the rate, if the own estimate is independent
of the own mean. For claims with heavy tails it is not: a large year moves both.

* `integral_rate_sq`: for a factor `z` computed from the noise, `E(z(θ + ε) − θ)² = E[z²ε² + (1 − z)²τ²]`. So the variance the rate wants is not
  `v` but the mean of `ε²` given the own estimate.
* `covariance_mean_sq_sigHat`: `Cov(ε², σ̂²) = κ/w²` for any yearly volumes with sum `w` (`κ` the fourth cumulant per unit of volume): zero for normal claims,
  positive for heavy tails. The fourth cumulant that a credibility formula *for the variances* counts as noise in `σ̂²` is information for the *rate*.
* `exact_pool_unbounded`: **no condition on `τ²`, volumes, number of years and spread of the variances can make pulling safe for every claims law.** For any
  number of years from two on, any `τ²`, `v`, weight `W < 1` and factor `C` there is a symmetric bounded law of independent equal-volume years, with the pool
  *exactly right*, for which pulling costs more than `C` times the own estimate's error.

The law is one where most cohorts have no noise at all, so the own rule is almost always exactly right; the full pool still has the best *linear* error, so the loss is relative, not
absolute. The level is added to noise that does not depend on it. If the noise grows with the level, as claim counts do, the own estimate is also high because the level is high, which works
against trusting it; which effect wins depends on the claim sizes (Finding 191, explored only).
-/

open MeasureTheory ProbabilityTheory Finset

namespace Credibility.NoiseMisstated

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The error of a rate whose factor is computed from the noise**, level independent of the noise with mean zero. -/
theorem integral_rate_sq {β : Type*} [MeasurableSpace β] {θ : Ω → ℝ} {Y : Ω → β} {z e : β → ℝ} {τ2 B : ℝ} (hθ : MemLp θ 2 P) (hY : Measurable Y)
    (hind : IndepFun θ Y P) (h0 : ∫ ω, θ ω ∂P = 0) (h2 : ∫ ω, θ ω ^ 2 ∂P = τ2) (hz : Measurable z) (he : Measurable e)
    (hz1 : ∀ y, 0 ≤ z y ∧ z y ≤ 1) (hB : ∀ᵐ ω ∂P, |e (Y ω)| ≤ B) :
    ∫ ω, (z (Y ω) * (θ ω + e (Y ω)) - θ ω) ^ 2 ∂P = ∫ ω, (z (Y ω) ^ 2 * e (Y ω) ^ 2 + (1 - z (Y ω)) ^ 2 * τ2) ∂P := by
  have mz : Measurable fun ω => z (Y ω) := hz.comp hY
  have me : Measurable fun ω => e (Y ω) := he.comp hY
  have hw : ∀ y, 0 ≤ (1 - z y) ^ 2 ∧ (1 - z y) ^ 2 ≤ 1 := fun y => ⟨sq_nonneg _, by nlinarith [hz1 y]⟩
  have hB' : ∀ᵐ ω ∂P, 0 ≤ B := hB.mono fun ω h => (abs_nonneg _).trans h
  have i1 : Integrable (fun ω => z (Y ω) ^ 2 * e (Y ω) ^ 2) P := by
    refine Integrable.of_bound (C := B ^ 2) (((mz.pow_const 2).mul (me.pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [hB] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have a1 : z (Y ω) ^ 2 ≤ 1 := by nlinarith [hz1 (Y ω)]
    have a2 : e (Y ω) ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [sq_nonneg (e (Y ω)), sq_nonneg (z (Y ω))]
  have i2 : Integrable (fun ω => (1 - z (Y ω)) ^ 2) P :=
    Integrable.of_bound (C := 1) ((measurable_const.sub mz).pow_const 2).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw _).1]; exact (hw _).2)
  have i3 : Integrable (fun ω => z (Y ω) * (1 - z (Y ω)) * e (Y ω)) P := by
    refine Integrable.of_bound (C := B) (((mz.mul (measurable_const.sub mz)).mul me).aestronglyMeasurable) ?_
    filter_upwards [hB] with ω h
    rw [Real.norm_eq_abs, abs_mul]
    have a1 : |z (Y ω) * (1 - z (Y ω))| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hz1 (Y ω)]
    calc _ ≤ 1 * |e (Y ω)| := mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
      _ ≤ B := by simpa using h
  have ind1 : IndepFun (fun ω => θ ω ^ 2) (fun ω => (1 - z (Y ω)) ^ 2) P :=
    hind.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun y => (1 - z y) ^ 2) (by fun_prop) (by fun_prop)
  have ind2 : IndepFun θ (fun ω => z (Y ω) * (1 - z (Y ω)) * e (Y ω)) P :=
    hind.comp (φ := fun x : ℝ => x) (ψ := fun y => z y * (1 - z y) * e y) (by fun_prop) (by fun_prop)
  have j1 : Integrable (fun ω => θ ω ^ 2 * (1 - z (Y ω)) ^ 2) P := ind1.integrable_mul hθ.integrable_sq i2
  have j2 : Integrable (fun ω => θ ω * (z (Y ω) * (1 - z (Y ω)) * e (Y ω))) P := ind2.integrable_mul (hθ.integrable one_le_two) i3
  have m1 : ∫ ω, θ ω ^ 2 * (1 - z (Y ω)) ^ 2 ∂P = τ2 * ∫ ω, (1 - z (Y ω)) ^ 2 ∂P := by
    rw [← h2]; exact ind1.integral_fun_mul_eq_mul_integral hθ.integrable_sq.1 i2.1
  have m2 : ∫ ω, θ ω * (z (Y ω) * (1 - z (Y ω)) * e (Y ω)) ∂P = 0 := by
    have := ind2.integral_fun_mul_eq_mul_integral hθ.aestronglyMeasurable i3.1
    rw [this, h0, zero_mul]
  have ex : ∀ ω, (z (Y ω) * (θ ω + e (Y ω)) - θ ω) ^ 2 = (z (Y ω) ^ 2 * e (Y ω) ^ 2 + θ ω ^ 2 * (1 - z (Y ω)) ^ 2)
      - 2 * (θ ω * (z (Y ω) * (1 - z (Y ω)) * e (Y ω))) := fun ω => by ring
  simp only [ex]
  rw [integral_sub (by exact i1.add j1) (j2.const_mul 2), integral_add i1 j1, integral_const_mul, m1, m2, integral_add i1 (i2.mul_const _), integral_mul_const]
  ring

/-! ### The covariance of the squared error of the own mean with the own variance estimate -/

section Covariance

open Credibility.VcW Credibility.VcKappa Credibility.Cumulants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`Cov(ε², σ̂²) = κ/w²`**: independent centred years with variance `σ²/wₜ` and fourth cumulant `κ/wₜ³`, any volumes `wₜ ≠ 0` with sum `w ≠ 0`; `ε` the noise of the
volume-weighted mean, `σ̂²` the cohort's own variance estimate per unit of volume. No skewness and no `σ²` enter. -/
theorem covariance_mean_sq_sigHat (ξ : ι → Ω → ℝ) (hind : iIndepFun ξ P) (hmeas : ∀ s, Measurable (ξ s)) (hL : ∀ s, MemLp (ξ s) 4 P)
    (h0 : ∀ s, ∫ ω, ξ s ω ∂P = 0) (w : ι → ℝ) (hw0 : ∀ t, w t ≠ 0) (hw : ∑ r, w r ≠ 0) (hn : 2 ≤ Fintype.card ι) (σ2 κ : ℝ)
    (hv : ∀ s, ∫ ω, ξ s ω * ξ s ω ∂P = σ2 / w s)
    (h4 : ∀ s, ∫ ω, ξ s ω * ξ s ω * ξ s ω * ξ s ω ∂P = κ / w s ^ 3 + 3 * (σ2 / w s) ^ 2) (L : Ω → ℝ) :
    covariance (fun ω => (∑ t, w t / (∑ r, w r) * ξ t ω) ^ 2) (fun ω => sigHat w (fun s => L ω + ξ s ω)) P = κ / (∑ r, w r) ^ 2 := by
  set S := ∑ r, w r with hS
  set A : Matrix ι ι ℝ := fun i j => w i / S * (w j / S) with hA
  set B : Matrix ι ι ℝ := sigForm w with hB
  have eA : (fun ω => (∑ t, w t / S * ξ t ω) ^ 2) = fun ω => ∑ i, ∑ j, A i j * ξ i ω * ξ j ω := by
    funext ω; rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [hA]; ring
  have eB : (fun ω => sigHat w (fun s => L ω + ξ s ω)) = fun ω => ∑ i, ∑ j, B i j * ξ i ω * ξ j ω := by
    funext ω; exact sigHat_eq w (fun s => ξ s ω) (L ω) hw
  have sA : ∀ i j, A j i = A i j := fun i j => by simp only [hA]; ring
  have sB : ∀ i j, B j i = B i j := fun i j => sigForm_symm w i j
  have V := fun (G : Matrix ι ι ℝ) (hG : ∀ i j, G j i = G i j) =>
    variance_quadForm_of_sources ξ hind hmeas hL h0 (fun s => σ2 / w s) (fun s => κ / w s ^ 3) hv h4 G hG
  have hsum : (fun ω => ∑ i, ∑ j, (A + B) i j * ξ i ω * ξ j ω)
      = (fun ω => ∑ i, ∑ j, A i j * ξ i ω * ξ j ω) + fun ω => ∑ i, ∑ j, B i j * ξ i ω * ξ j ω := by
    funext ω; simp only [Matrix.add_apply, add_mul, sum_add_distrib, Pi.add_apply]
  have hadd := variance_add (memLp_quadForm hL A) (memLp_quadForm hL B)
  rw [← hsum, V (A + B) (fun i j => by simp [sA i j, sB i j]), V A sA, V B sB] at hadd
  rw [eA, eB]
  have n0 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  -- the normal part vanishes: the variance estimate does not see the mean
  have c1 : ∑ s, ∑ r, A s r * B s r * (σ2 / w s) * (σ2 / w r) = 0 := by
    have : ∀ s r, A s r * B s r * (σ2 / w s) * (σ2 / w r)
        = σ2 ^ 2 / S ^ 2 / ((Fintype.card ι : ℝ) - 1) * ((if s = r then w s else 0) - w s * w r / S) := fun s r => by
      rw [← sigForm_mul w hw hn s r]
      have := hw0 s; have := hw0 r
      simp only [hA, hB]; field_simp
    simp only [this, ← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
    have e : ∑ s, ∑ r, w s * w r / S = S := by
      simp only [← sum_div, ← mul_sum, ← sum_mul]; rw [← hS]; field_simp
    rw [e, ← hS]; simp
  have c2 : ∑ s, κ / w s ^ 3 * (A s s * B s s) = κ / S ^ 2 := by
    have : ∀ s, κ / w s ^ 3 * (A s s * B s s) = κ / S ^ 2 / ((Fintype.card ι : ℝ) - 1) * (1 - w s / S) := fun s => by
      have e := sigForm_mul w hw hn s s
      rw [ite_eq_left rfl] at e
      have e2 : B s s = (w s - w s * w s / S) / ((Fintype.card ι : ℝ) - 1) := by
        rw [eq_div_iff n0, mul_comm]; exact e
      have := hw0 s
      rw [e2]; simp only [hA]; field_simp
    simp only [this, ← mul_sum, sum_sub_distrib, ← sum_div]
    rw [← hS, div_self hw]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    field_simp
  have d1 : ∑ s, ∑ r, (A + B) s r ^ 2 * (σ2 / w s) * (σ2 / w r) = ∑ s, ∑ r, A s r ^ 2 * (σ2 / w s) * (σ2 / w r)
      + ∑ s, ∑ r, B s r ^ 2 * (σ2 / w s) * (σ2 / w r) + 2 * ∑ s, ∑ r, A s r * B s r * (σ2 / w s) * (σ2 / w r) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => by simp only [Matrix.add_apply]; ring
  have d2 : ∑ s, κ / w s ^ 3 * (A + B) s s ^ 2 = ∑ s, κ / w s ^ 3 * A s s ^ 2 + ∑ s, κ / w s ^ 3 * B s s ^ 2
      + 2 * ∑ s, κ / w s ^ 3 * (A s s * B s s) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by simp only [Matrix.add_apply]; ring
  rw [d1, d2, c1, c2] at hadd
  linarith

end Covariance

/-! ### An exactly right pool can still cost any multiple -/

section Unbounded

open Credibility.KPrice (yearVar yearVar_nonneg)

variable {ι : Type*} [Fintype ι]

/-- The own mean of equal-volume years. -/
noncomputable def yearMean (y : ι → ℝ) : ℝ := (∑ t, y t) / Fintype.card ι
lemma measurable_yearMean : Measurable (yearMean : (ι → ℝ) → ℝ) := by unfold yearMean; fun_prop
lemma measurable_yearVar : Measurable (yearVar : (ι → ℝ) → ℝ) := by
  have := measurable_yearMean (ι := ι)
  unfold yearMean at this; unfold yearVar; fun_prop

/-- With one year that is not zero, the own estimate is exactly the squared error of the mean. -/
lemma yearVar_single [DecidableEq ι] (hn : 2 ≤ Fintype.card ι) (u : ι) (c : ℝ) :
    yearVar (Pi.single u c) = yearMean (Pi.single u c) ^ 2 := by
  have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hm : yearMean (Pi.single u c : ι → ℝ) = c / Fintype.card ι := by simp [yearMean]
  have : ∀ t, ((Pi.single u c : ι → ℝ) t - c / Fintype.card ι) ^ 2
      = (if t = u then c ^ 2 - 2 * c * (c / Fintype.card ι) else 0) + (c / Fintype.card ι) ^ 2 := fun t => by
    by_cases h : t = u
    · subst h; simp; ring
    · simp [h]
  change (∑ t, ((Pi.single u c : ι → ℝ) t - yearMean (Pi.single u c : ι → ℝ)) ^ 2) / _ = _
  rw [hm]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Zero with probability `1 − q`, else `a` or `−a` equally often. -/
noncomputable def rareLaw (q a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 + (ENNReal.ofReal (q / 2) • Measure.dirac a + ENNReal.ofReal (q / 2) • Measure.dirac (-a))

lemma integral_rareLaw {q a : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂rareLaw q a = (1 - q) * f 0 + q / 2 * (f a + f (-a)) := by
  have i : ∀ (c x : ℝ), Integrable f (ENNReal.ofReal c • Measure.dirac x) := fun c x =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [rareLaw, integral_add_measure (i _ _) ((i _ _).add_measure (i _ _)), integral_add_measure (i _ _) (i _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

lemma isProbabilityMeasure_rareLaw {q a : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsProbabilityMeasure (rareLaw q a) := ⟨by
  simp only [rareLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith)]
  norm_num⟩

lemma map_neg_rareLaw (q a : ℝ) : (rareLaw q a).map (fun x => -x) = rareLaw q a := by
  have m : Measurable fun x : ℝ => -x := measurable_neg
  rw [rareLaw, Measure.map_add _ _ m, Measure.map_add _ _ m, Measure.map_smul, Measure.map_smul, Measure.map_smul, Measure.map_dirac' m, Measure.map_dirac' m,
    Measure.map_dirac' m, neg_zero, neg_neg, add_comm (ENNReal.ofReal (q / 2) • Measure.dirac (-a))]
  all_goals exact m.aemeasurable

lemma ae_rareLaw (q a : ℝ) : ∀ᵐ x ∂rareLaw q a, x = 0 ∨ |x| = |a| := by
  have h : MeasurableSet {x : ℝ | x = 0 ∨ |x| = |a|} :=
    (measurableSet_singleton 0).union (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  rw [rareLaw, ae_add_measure_iff, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ((ae_dirac_iff h).2 (by simp)) _, Measure.ae_smul_measure ((ae_dirac_iff h).2 (by simp)) _,
    Measure.ae_smul_measure ((ae_dirac_iff h).2 (by simp)) _⟩

/-- `z²ε² + (1 − z)²τ²`, the error given the noise, for the plugged-in variance `s`. -/
noncomputable def condErr (τ2 s e : ℝ) : ℝ := zOf τ2 s ^ 2 * e ^ 2 + (1 - zOf τ2 s) ^ 2 * τ2

lemma condErr_nonneg {τ2 : ℝ} (hτ : 0 < τ2) (s e : ℝ) : 0 ≤ condErr τ2 s e := by unfold condErr; positivity

lemma condErr_le {τ2 s : ℝ} (hτ : 0 < τ2) (hs : 0 ≤ s) (e : ℝ) : condErr τ2 s e ≤ e ^ 2 + τ2 := by
  obtain ⟨h0, h1⟩ := zOf_mem hτ hs
  have a1 : zOf τ2 s ^ 2 ≤ 1 := by nlinarith
  have a2 : (1 - zOf τ2 s) ^ 2 ≤ 1 := by nlinarith
  unfold condErr
  nlinarith [mul_le_mul_of_nonneg_right a1 (sq_nonneg e), mul_le_mul_of_nonneg_right a2 hτ.le]

lemma condErr_self_le {τ2 : ℝ} (hτ : 0 < τ2) (e : ℝ) : condErr τ2 (e ^ 2) e ≤ τ2 := by
  have h : τ2 + e ^ 2 ≠ 0 := by positivity
  have : condErr τ2 (e ^ 2) e = τ2 * (e ^ 2 / (τ2 + e ^ 2)) := by unfold condErr zOf; field_simp; ring
  rw [this]
  have : e ^ 2 / (τ2 + e ^ 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  nlinarith

/-- 1 if the year is not zero. -/
noncomputable def big (x : ℝ) : ℝ := if x = 0 then 0 else 1

lemma measurable_big : Measurable big := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
lemma big_mem (x : ℝ) : 0 ≤ big x ∧ big x ≤ 1 := by unfold big; split_ifs <;> norm_num

/-- The own estimate's error given the years: at most `τ²` if one year is not zero, at most `a² + τ²` if several are. -/
lemma condErr_own_le [DecidableEq ι] {τ2 a : ℝ} (hτ : 0 < τ2) (hn : 2 ≤ Fintype.card ι) (y : ι → ℝ) (hy : ∀ t, y t = 0 ∨ |y t| = |a|) :
    condErr τ2 (yearVar y) (yearMean y) ≤ τ2 * ∑ t, big (y t) + a ^ 2 * ∑ t, ∑ u ∈ univ.erase t, big (y t) * big (y u) := by
  have hp : ∀ t u, 0 ≤ big (y t) * big (y u) := fun t u => mul_nonneg (big_mem _).1 (big_mem _).1
  have hD : 0 ≤ a ^ 2 * ∑ t, ∑ u ∈ univ.erase t, big (y t) * big (y u) :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun t _ => sum_nonneg fun u _ => hp t u)
  by_cases h0 : ∃ u, y u ≠ 0
  · obtain ⟨u, hu⟩ := h0
    have b1 : big (y u) = 1 := by simp [big, hu]
    have hS : 1 ≤ ∑ t, big (y t) := b1 ▸ single_le_sum (f := fun t => big (y t)) (fun t _ => (big_mem _).1) (mem_univ u)
    by_cases h1 : ∃ t, t ≠ u ∧ y t ≠ 0
    · obtain ⟨t, htu, ht⟩ := h1
      have b2 : big (y t) = 1 := by simp [big, ht]
      have d1 : 1 ≤ ∑ t, ∑ u ∈ univ.erase t, big (y t) * big (y u) := by
        have e1 : big (y t) * big (y u) ≤ ∑ u ∈ univ.erase t, big (y t) * big (y u) :=
          single_le_sum (f := fun u => big (y t) * big (y u)) (fun u _ => hp t u) (mem_erase.2 ⟨htu.symm, mem_univ u⟩)
        have e2 := single_le_sum (f := fun t => ∑ u ∈ univ.erase t, big (y t) * big (y u))
          (fun t _ => sum_nonneg fun u _ => hp t u) (mem_univ t)
        have e3 : big (y t) * big (y u) = 1 := by rw [b1, b2, one_mul]
        exact e3.symm.le.trans (e1.trans e2)
      have m1 : yearMean y ^ 2 ≤ a ^ 2 := by
        have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
        have hb : ∀ t, |y t| ≤ |a| := fun t => by rcases hy t with h | h <;> simp [h]
        have : |yearMean y| ≤ |a| := by
          unfold yearMean
          rw [abs_div, abs_of_pos n0, div_le_iff₀ n0]
          calc |∑ t, y t| ≤ ∑ t, |y t| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _t : ι, |a| := sum_le_sum fun t _ => hb t
            _ = |a| * Fintype.card ι := by simp [mul_comm]
        exact sq_le_sq.2 this
      have := condErr_le hτ (yearVar_nonneg y hn) (yearMean y)
      nlinarith [mul_le_mul_of_nonneg_left hS hτ.le, mul_le_mul_of_nonneg_left d1 (sq_nonneg a)]
    · push Not at h1
      have : y = Pi.single u (y u) := by
        funext t
        by_cases h : t = u
        · subst h; simp
        · simp [h, h1 t h]
      have h3 : yearVar y = yearMean y ^ 2 := by rw [this]; exact yearVar_single hn u _
      rw [h3]
      have := condErr_self_le hτ (yearMean y)
      nlinarith [mul_le_mul_of_nonneg_left hS hτ.le]
  · push Not at h0
    have : condErr τ2 (yearVar y) (yearMean y) = 0 := by
      have m0 : yearMean y = 0 := by simp [yearMean, h0]
      have s0 : yearVar y = 0 := by simp [yearVar, h0]
      rw [m0, s0]; simp [condErr, zOf, hτ.ne']
    rw [this]
    exact add_nonneg (mul_nonneg hτ.le (sum_nonneg fun t _ => (big_mem _).1)) hD

/-- **An exactly right pool can cost any multiple of the own estimate's error**, for any number of years from two on, any `τ²`, `v`, weight `W < 1`. The law `ν` of a
year's noise is bounded and symmetric, has mean zero and variance `Tv` (so the own mean has noise variance exactly `v`, the pool), is the same in every year; years are independent of each
other and of the level. -/
theorem exact_pool_unbounded [DecidableEq ι] (hn : 2 ≤ Fintype.card ι) {τ2 v W C : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (h0 : 0 ≤ W) (h1 : W < 1) (hC : 0 < C) :
    ∃ (ν : Measure ℝ) (B : ℝ), IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, |x| ≤ B) ∧ ν.map (fun x => -x) = ν ∧ ∫ x, x ∂ν = 0 ∧ ∫ x, x ^ 2 ∂ν = (Fintype.card ι : ℝ) * v ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (θ : Ω → ℝ) (Y : ι → Ω → ℝ), MemLp θ 2 P → (∀ t, Measurable (Y t)) →
        IndepFun θ (fun ω t => Y t ω) P → iIndepFun Y P → (∀ t, P.map (Y t) = ν) → ∫ ω, θ ω ∂P = 0 → ∫ ω, θ ω ^ 2 ∂P = τ2 →
        C * ∫ ω, (zOf τ2 (yearVar fun t => Y t ω) * (θ ω + yearMean fun t => Y t ω) - θ ω) ^ 2 ∂P
          < ∫ ω, (zOf τ2 (W * yearVar (fun t => Y t ω) + (1 - W) * v) * (θ ω + yearMean fun t => Y t ω) - θ ω) ^ 2 ∂P := by
  set T : ℝ := (Fintype.card ι : ℝ) with hT
  have hT2 : 2 ≤ T := by rw [hT]; exact_mod_cast hn
  -- the pulled rate's error when no year has a claim
  set c0 : ℝ := (1 - zOf τ2 ((1 - W) * v)) ^ 2 * τ2 with hc0
  have hWv : 0 < (1 - W) * v := mul_pos (by linarith) hv
  have c0pos : 0 < c0 := by
    have : 1 - zOf τ2 ((1 - W) * v) = (1 - W) * v / (τ2 + (1 - W) * v) := by unfold zOf; field_simp; ring
    rw [hc0, this]; positivity
  set D : ℝ := C * (T * τ2 + T ^ 3 * v) with hD
  have Dpos : 0 < D := by positivity
  set q : ℝ := min (1 / (2 * T)) (c0 / (4 * D)) with hq
  have q0 : 0 < q := lt_min (by positivity) (by positivity)
  have q1 : T * q ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_left (1 / (2 * T)) (c0 / (4 * D))) (by linarith : 0 ≤ T)
    calc _ ≤ T * (1 / (2 * T)) := this
      _ = 1 / 2 := by field_simp
  have q2 : D * q ≤ c0 / 4 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / (2 * T)) (c0 / (4 * D))) Dpos.le
    calc _ ≤ D * (c0 / (4 * D)) := this
      _ = c0 / 4 := by field_simp
  have q3 : q ≤ 1 := by nlinarith
  set a : ℝ := √(T * v / q) with ha
  have a2 : q * a ^ 2 = T * v := by rw [ha, Real.sq_sqrt (by positivity)]; field_simp
  have a0 : a ≠ 0 := by rw [ha]; positivity
  refine ⟨rareLaw q a, |a|, isProbabilityMeasure_rareLaw q0.le q3, ?_, map_neg_rareLaw q a, ?_, ?_, ?_⟩
  · filter_upwards [ae_rareLaw q a] with x hx
    rcases hx with h | h <;> simp [h]
  · rw [integral_rareLaw q0.le q3]; ring
  · rw [integral_rareLaw q0.le q3 fun x => x ^ 2]; linear_combination a2
  intro Ω _ P _ θ Y hθ hY hind hiid hlaw hθ0 hθ2
  have hYm : Measurable fun ω => fun t => Y t ω := Measurable.of_eval hY
  have mM := measurable_yearMean (ι := ι)
  have mV := measurable_yearVar (ι := ι)
  have hae : ∀ᵐ ω ∂P, ∀ t, Y t ω = 0 ∨ |Y t ω| = |a| := by
    rw [ae_all_iff]; intro t
    have := ae_rareLaw q a
    rw [← hlaw t] at this
    exact ae_of_ae_map (hY t).aemeasurable this
  have hbd : ∀ᵐ ω ∂P, |yearMean fun t => Y t ω| ≤ |a| := by
    filter_upwards [hae] with ω h
    have n0 : (0 : ℝ) < Fintype.card ι := by linarith
    unfold yearMean
    rw [abs_div, abs_of_pos n0, div_le_iff₀ n0]
    calc |∑ t, Y t ω| ≤ ∑ t, |Y t ω| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t : ι, |a| := sum_le_sum fun t _ => by rcases h t with h | h <;> simp [h]
      _ = |a| * Fintype.card ι := by simp [mul_comm]
  have mz : Measurable (zOf τ2) := by unfold zOf; fun_prop
  have main := fun (g : (ι → ℝ) → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y) =>
    integral_rate_sq (P := P) (z := fun y => zOf τ2 (g y)) (e := yearMean) hθ hYm hind hθ0 hθ2 (mz.comp hg) mM (fun y => zOf_mem hτ (hg0 y)) hbd
  rw [main yearVar mV (fun y => yearVar_nonneg y hn), main (fun y => W * yearVar y + (1 - W) * v) (by fun_prop)
    fun y => add_nonneg (mul_nonneg h0 (yearVar_nonneg y hn)) hWv.le]
  change C * ∫ ω, condErr τ2 (yearVar fun t => Y t ω) (yearMean fun t => Y t ω) ∂P
    < ∫ ω, condErr τ2 (W * yearVar (fun t => Y t ω) + (1 - W) * v) (yearMean fun t => Y t ω) ∂P
  have mc : ∀ g : (ι → ℝ) → ℝ, Measurable g → Measurable fun ω => condErr τ2 (g fun t => Y t ω) (yearMean fun t => Y t ω) := fun g hg => by
    have e1 : Measurable fun ω => zOf τ2 (g fun t => Y t ω) := mz.comp (hg.comp hYm)
    have e2 : Measurable fun ω => yearMean fun t => Y t ω := mM.comp hYm
    unfold condErr; fun_prop
  have ic : ∀ g : (ι → ℝ) → ℝ, Measurable g → (∀ y, 0 ≤ g y) →
      Integrable (fun ω => condErr τ2 (g fun t => Y t ω) (yearMean fun t => Y t ω)) P := fun g hg hg0 => by
    refine Integrable.of_bound (C := a ^ 2 + τ2) (mc g hg).aestronglyMeasurable ?_
    filter_upwards [hbd] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg (condErr_nonneg hτ _ _)]
    have := sq_le_sq.2 h
    linarith [condErr_le hτ (hg0 fun t => Y t ω) (yearMean fun t => Y t ω)]
  -- how often a year is not zero
  have mb : ∀ t, Measurable fun ω => big (Y t ω) := fun t => measurable_big.comp (hY t)
  have ib : ∀ t, Integrable (fun ω => big (Y t ω)) P := fun t =>
    Integrable.of_bound (C := 1) (mb t).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (big_mem _).1]; exact (big_mem _).2)
  have eb : ∀ t, ∫ ω, big (Y t ω) ∂P = q := fun t => by
    rw [← integral_map (hY t).aemeasurable measurable_big.aestronglyMeasurable, hlaw t, integral_rareLaw q0.le q3]
    simp [big, a0]; ring
  have ind : ∀ t u, u ≠ t → IndepFun (fun ω => big (Y t ω)) (fun ω => big (Y u ω)) P := fun t u h =>
    (hiid.indepFun h.symm).comp measurable_big measurable_big
  have ib2 : ∀ t, ∀ u ∈ univ.erase t, Integrable (fun ω => big (Y t ω) * big (Y u ω)) P := fun t u hu =>
    (ind t u (ne_of_mem_erase hu)).integrable_mul (ib t) (ib u)
  have eb2 : ∀ t, ∀ u ∈ univ.erase t, ∫ ω, big (Y t ω) * big (Y u ω) ∂P = q ^ 2 := fun t u hu => by
    rw [(ind t u (ne_of_mem_erase hu)).integral_fun_mul_eq_mul_integral (ib t).1 (ib u).1, eb, eb, sq]
  have own : ∫ ω, condErr τ2 (yearVar fun t => Y t ω) (yearMean fun t => Y t ω) ∂P ≤ (T * τ2 + T ^ 3 * v) * q := by
    have i1 : Integrable (fun ω => τ2 * ∑ t, big (Y t ω)) P := (integrable_finsetSum _ fun t _ => ib t).const_mul _
    have i2 : Integrable (fun ω => a ^ 2 * ∑ t, ∑ u ∈ univ.erase t, big (Y t ω) * big (Y u ω)) P :=
      (integrable_finsetSum _ fun t _ => integrable_finsetSum _ (ib2 t)).const_mul _
    have k := integral_mono_ae (ic yearVar mV (fun y => yearVar_nonneg y hn)) (i1.add i2)
      (hae.mono fun ω h => condErr_own_le hτ hn (fun t => Y t ω) h)
    simp only [Pi.add_apply] at k
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_finsetSum _ fun t _ => ib t,
      integral_finsetSum _ fun t _ => integrable_finsetSum _ (ib2 t)] at k
    simp only [eb, sum_const, card_univ, nsmul_eq_mul, ← hT] at k
    have k2 : ∑ t, ∫ ω, ∑ u ∈ univ.erase t, big (Y t ω) * big (Y u ω) ∂P ≤ T * (T * q ^ 2) := by
      have : ∀ t : ι, ∫ ω, ∑ u ∈ univ.erase t, big (Y t ω) * big (Y u ω) ∂P ≤ T * q ^ 2 := fun t => by
        rw [integral_finsetSum _ (ib2 t), sum_congr rfl (eb2 t), sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [hT]; exact_mod_cast card_le_univ _
      calc _ ≤ ∑ _t : ι, T * q ^ 2 := sum_le_sum fun t _ => this t
        _ = _ := by simp [hT]
    have k3 := mul_le_mul_of_nonneg_left k2 (sq_nonneg a)
    have k4 : a ^ 2 * (T * (T * q ^ 2)) = T ^ 3 * v * q := by linear_combination T ^ 2 * q * a2
    linarith
  have pulled : c0 / 2 ≤ ∫ ω, condErr τ2 (W * yearVar (fun t => Y t ω) + (1 - W) * v) (yearMean fun t => Y t ω) ∂P := by
    have i1 : Integrable (fun ω => c0 * (1 - ∑ t, big (Y t ω))) P := ((integrable_const _).sub (integrable_finsetSum _ fun t _ => ib t)).const_mul _
    have k := integral_mono i1 (ic (fun y => W * yearVar y + (1 - W) * v) (by fun_prop) fun y => add_nonneg (mul_nonneg h0 (yearVar_nonneg y hn)) hWv.le)
      fun ω => by
        by_cases hz : ∃ u, Y u ω ≠ 0
        · obtain ⟨u, hu⟩ := hz
          have b1 : big (Y u ω) = 1 := by simp [big, hu]
          have hS : 1 ≤ ∑ t, big (Y t ω) := b1 ▸ single_le_sum (f := fun t => big (Y t ω)) (fun t _ => (big_mem _).1) (mem_univ u)
          exact (mul_nonpos_of_nonneg_of_nonpos c0pos.le (by linarith)).trans (condErr_nonneg hτ _ _)
        · push Not at hz
          have m0 : (yearMean fun _ : ι => (0 : ℝ)) = 0 := by simp [yearMean]
          have s0 : (yearVar fun _ : ι => (0 : ℝ)) = 0 := by simp [yearVar]
          simp only [hz, m0, s0]
          simp [condErr, big, hc0]
    rw [integral_const_mul, integral_sub (integrable_const _) (integrable_finsetSum _ fun t _ => ib t), integral_finsetSum _ fun t _ => ib t] at k
    simp only [eb, integral_const, probReal_univ, one_smul, sum_const, card_univ, nsmul_eq_mul, ← hT] at k
    refine le_trans ?_ k
    nlinarith
  calc _ ≤ C * ((T * τ2 + T ^ 3 * v) * q) := mul_le_mul_of_nonneg_left own hC.le
    _ = D * q := by rw [hD]; ring
    _ < c0 / 2 := by linarith
    _ ≤ _ := pulled

end Unbounded

end Credibility.NoiseMisstated
