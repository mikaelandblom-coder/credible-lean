import Credibility.Price.ShrinkWholeFit
/-!
# The answer for known `τ²` can turn round in the whole fit (Finding 202) [E]

Setting of `ShrinkWholeFit`, equal volumes, all cohorts with the same noise variance `v`, so the pool is exactly right in the limit. A year's noise is usually zero, seldom large
(`NoiseMisstated.rareLaw`), independent of the level and between years.

* `pull_reverses`: let `0 < W < 1` and `(1 − W)v > τ²`. For seldom enough large years, any pull that keeps weight `W` on the own variance beats full pooling when mean and `τ²` are known, and also
  in the whole fit with eq. (13)/(39). With one MINQUE step instead, `τ̂²` ends at zero, every cohort is charged the average, and the same pull is the worst of all: its error is `τ²`,
  against `τ²v/(τ² + v)` for full pooling (with either `τ̂²`).

*Why.* MINQUE weighs a cohort by `1/(τ² + ṽⱼ)²` with its own `ṽⱼ`. The few cohorts with a large year get next to no weight, and with them goes the noise; the others are still charged
`(1 − W)v` of noise they did not have. Eq. (39) weighs by volume alone and is not moved.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Credibility.WholeFit

open NoiseMisstated
open Credibility.KPrice (yearVar yearVar_nonneg years_sq)

variable {ι : Type*} [Fintype ι]

lemma yearMean_neg (y : ι → ℝ) : yearMean (fun t => -y t) = -yearMean y := by simp [yearMean, neg_div]
lemma yearVar_neg (y : ι → ℝ) : yearVar (fun t => -y t) = yearVar y := by
  unfold yearVar; congr 1; refine sum_congr rfl fun t _ => ?_; rw [sum_neg_distrib]; ring

/-- The number of years that are not zero, and of ordered pairs of them. -/
noncomputable def cnt (y : ι → ℝ) : ℝ := ∑ t, big (y t)
noncomputable def cnt2 [DecidableEq ι] (y : ι → ℝ) : ℝ := ∑ t, ∑ u ∈ univ.erase t, big (y t) * big (y u)

lemma cnt_nonneg (y : ι → ℝ) : 0 ≤ cnt y := sum_nonneg fun _ _ => (big_mem _).1
lemma cnt2_nonneg [DecidableEq ι] (y : ι → ℝ) : 0 ≤ cnt2 y := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (big_mem _).1 (big_mem _).1

lemma abs_yearMean_le {a : ℝ} (hn : 2 ≤ Fintype.card ι) {y : ι → ℝ} (hy : ∀ t, y t = 0 ∨ |y t| = |a|) : |yearMean y| ≤ |a| := by
  have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  unfold yearMean
  rw [abs_div, abs_of_pos n0, div_le_iff₀ n0]
  calc |∑ t, y t| ≤ ∑ t, |y t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : ι, |a| := sum_le_sum fun t _ => by rcases hy t with h | h <;> simp [h]
    _ = |a| * Fintype.card ι := by simp [mul_comm]

/-- No large year; one, and then the own estimate is exactly the squared error; or several. -/
lemma rare_cases [DecidableEq ι] {a : ℝ} (hn : 2 ≤ Fintype.card ι) (y : ι → ℝ) (hy : ∀ t, y t = 0 ∨ |y t| = |a|) :
    (yearMean y = 0 ∧ yearVar y = 0) ∨ (1 ≤ cnt y ∧ yearVar y = yearMean y ^ 2) ∨ (1 ≤ cnt y ∧ 1 ≤ cnt2 y ∧ yearMean y ^ 2 ≤ a ^ 2) := by
  by_cases h0 : ∃ u, y u ≠ 0
  · obtain ⟨u, hu⟩ := h0
    have b1 : big (y u) = 1 := by simp [big, hu]
    have hS : 1 ≤ cnt y := b1 ▸ single_le_sum (f := fun t => big (y t)) (fun t _ => (big_mem _).1) (mem_univ u)
    by_cases h1 : ∃ t, t ≠ u ∧ y t ≠ 0
    · obtain ⟨t, htu, ht⟩ := h1
      have b2 : big (y t) = 1 := by simp [big, ht]
      have hp : ∀ t u, 0 ≤ big (y t) * big (y u) := fun t u => mul_nonneg (big_mem _).1 (big_mem _).1
      have e1 : big (y t) * big (y u) ≤ ∑ u ∈ univ.erase t, big (y t) * big (y u) :=
        single_le_sum (f := fun u => big (y t) * big (y u)) (fun u _ => hp t u) (mem_erase.2 ⟨htu.symm, mem_univ u⟩)
      have e2 := single_le_sum (f := fun t => ∑ u ∈ univ.erase t, big (y t) * big (y u)) (fun t _ => sum_nonneg fun u _ => hp t u) (mem_univ t)
      have e3 : big (y t) * big (y u) = 1 := by rw [b1, b2, one_mul]
      exact Or.inr (Or.inr ⟨hS, e3.symm.le.trans (e1.trans e2), sq_le_sq.2 (abs_yearMean_le hn hy)⟩)
    · push Not at h1
      have : y = Pi.single u (y u) := by
        funext t
        by_cases h : t = u
        · subst h; simp
        · simp [h, h1 t h]
      exact Or.inr (Or.inl ⟨hS, by rw [this]; exact yearVar_single hn u _⟩)
  · push Not at h0
    exact Or.inl ⟨by simp [yearMean, h0], by simp [yearVar, h0]⟩

/-- The law of a cohort's years of noise. -/
noncomputable abbrev yearsLaw (ι : Type*) [Fintype ι] (q a : ℝ) : Measure (ι → ℝ) := Measure.pi fun _ => rareLaw q a

section Years

variable {q a v : ℝ} (q0 : 0 < q) (q1 : q ≤ 1)
include q0 q1

lemma prob_years : IsProbabilityMeasure (yearsLaw ι q a) := by
  have := isProbabilityMeasure_rareLaw (a := a) q0.le q1; infer_instance

lemma map_eval (t : ι) : (yearsLaw ι q a).map (fun y => y t) = rareLaw q a := by
  have := isProbabilityMeasure_rareLaw (a := a) q0.le q1
  exact (measurePreserving_eval (fun _ : ι => rareLaw q a) t).map_eq

lemma ae_years : ∀ᵐ y ∂yearsLaw ι q a, ∀ t, y t = 0 ∨ |y t| = |a| := by
  rw [ae_all_iff]; intro t
  have := ae_rareLaw q a
  rw [← map_eval (ι := ι) q0 q1 t] at this
  exact ae_of_ae_map (measurable_pi_apply t).aemeasurable this

lemma indep_years : iIndepFun (fun (t : ι) (y : ι → ℝ) => y t) (yearsLaw ι q a) := by
  have := isProbabilityMeasure_rareLaw (a := a) q0.le q1
  exact iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id

/-- An even function of the years is uncorrelated with their mean. -/
lemma integral_even {k : (ι → ℝ) → ℝ} (hk : ∀ y, k (fun t => -y t) = k y) (mk : Measurable k) : ∫ y, k y * yearMean y ∂yearsLaw ι q a = 0 := by
  have := isProbabilityMeasure_rareLaw (a := a) q0.le q1
  have mn : Measurable fun (y : ι → ℝ) t => -y t := by fun_prop
  have e : (yearsLaw ι q a).map (fun y t => -y t) = yearsLaw ι q a := by
    have := Measure.pi_map_pi (μ := fun _ : ι => rareLaw q a) (f := fun _ x => -x) fun _ => by
      exact measurable_neg.aemeasurable
    rw [this]; simp only [map_neg_rareLaw]
  have h : ∫ y, k y * yearMean y ∂yearsLaw ι q a = ∫ y, k (fun t => -y t) * yearMean (fun t => -y t) ∂yearsLaw ι q a := by
    conv_lhs => rw [← e]
    exact integral_map mn.aemeasurable (mk.mul measurable_yearMean).aestronglyMeasurable
  simp only [hk, yearMean_neg, mul_neg, integral_neg] at h
  linarith

/-- Mean and own estimate: both have mean `v` where they should. -/
lemma years_moments (hn : 2 ≤ Fintype.card ι) (hq : q * a ^ 2 = Fintype.card ι * v) :
    ∫ y, yearMean y ^ 2 ∂yearsLaw ι q a = v ∧ ∫ y, yearVar y ∂yearsLaw ι q a = v := by
  have := isProbabilityMeasure_rareLaw (a := a) q0.le q1
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card ι ≠ 0)
  have I : ∀ (f : ℝ → ℝ), Measurable f → ∀ t : ι, ∫ y : ι → ℝ, f (y t) ∂yearsLaw ι q a = ∫ x, f x ∂rareLaw q a := fun f hf t => by
    rw [← map_eval (ι := ι) (a := a) q0 q1 t, integral_map (measurable_pi_apply t).aemeasurable hf.aestronglyMeasurable]
  have h := years_sq (P := yearsLaw ι q a) (x := fun t y => y t) (τ := fun _ => Fintype.card ι * v) hn (indep_years q0 q1)
    (fun t => MemLp.of_bound (measurable_pi_apply t).aestronglyMeasurable |a| ((ae_years q0 q1).mono fun y h => by
      rcases h t with h | h <;> simp [h]))
    (fun t => by rw [I (fun x => x) measurable_id t, integral_rareLaw q0.le q1]; ring)
    (fun t => by rw [I (fun x => x ^ 2) (by fun_prop) t, integral_rareLaw q0.le q1]; linear_combination hq)
  have e : (∑ _t : ι, (Fintype.card ι : ℝ) * v) / (Fintype.card ι : ℝ) ^ 2 = v := by simp; field_simp
  exact ⟨h.2.1.trans e, h.2.2.1.trans e⟩

/-- **What rare large years can add to a mean.** -/
lemma integral_le_of_rare [DecidableEq ι] (hq : q * a ^ 2 = Fintype.card ι * v) (a0 : a ≠ 0) {g : (ι → ℝ) → ℝ} {A0 C1 C2 : ℝ} (h2 : 0 ≤ C2)
    (hg : Integrable g (yearsLaw ι q a)) (h : ∀ᵐ y ∂yearsLaw ι q a, g y ≤ A0 + C1 * cnt y + C2 * (a ^ 2 * cnt2 y)) :
    ∫ y, g y ∂yearsLaw ι q a ≤ A0 + (C1 * Fintype.card ι + C2 * ((Fintype.card ι : ℝ) ^ 3 * v)) * q := by
  have := prob_years (ι := ι) (a := a) q0 q1
  set T : ℝ := (Fintype.card ι : ℝ) with hT
  have mb : ∀ t : ι, Measurable fun y : ι → ℝ => big (y t) := fun t => measurable_big.comp (measurable_pi_apply t)
  have ib : ∀ t : ι, Integrable (fun y : ι → ℝ => big (y t)) (yearsLaw ι q a) := fun t =>
    Integrable.of_bound (C := 1) (mb t).aestronglyMeasurable (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (big_mem _).1]; exact (big_mem _).2)
  have eb : ∀ t : ι, ∫ y : ι → ℝ, big (y t) ∂yearsLaw ι q a = q := fun t => by
    rw [← integral_map (φ := fun y : ι → ℝ => y t) (measurable_pi_apply t).aemeasurable measurable_big.aestronglyMeasurable, map_eval q0 q1 t, integral_rareLaw q0.le q1]
    simp [big, a0]; ring
  have ind : ∀ t u : ι, u ≠ t → IndepFun (fun y : ι → ℝ => big (y t)) (fun y => big (y u)) (yearsLaw ι q a) := fun t u h =>
    ((indep_years q0 q1).indepFun h.symm).comp measurable_big measurable_big
  have ib2 : ∀ t : ι, ∀ u ∈ univ.erase t, Integrable (fun y : ι → ℝ => big (y t) * big (y u)) (yearsLaw ι q a) := fun t u hu =>
    (ind t u (ne_of_mem_erase hu)).integrable_mul (ib t) (ib u)
  have eb2 : ∀ t : ι, ∀ u ∈ univ.erase t, ∫ y : ι → ℝ, big (y t) * big (y u) ∂yearsLaw ι q a = q ^ 2 := fun t u hu => by
    rw [(ind t u (ne_of_mem_erase hu)).integral_fun_mul_eq_mul_integral (ib t).1 (ib u).1, eb, eb, sq]
  have c1 : Mean (yearsLaw ι q a) cnt (T * q) := ⟨integrable_finsetSum _ fun t _ => ib t, by
    unfold cnt; rw [integral_finsetSum _ fun t _ => ib t]; simp [eb, hT]⟩
  have i2 : Integrable (cnt2 : (ι → ℝ) → ℝ) (yearsLaw ι q a) := integrable_finsetSum _ fun t _ => integrable_finsetSum _ (ib2 t)
  have k2 : ∫ y, cnt2 y ∂yearsLaw ι q a ≤ T * (T * q ^ 2) := by
    unfold cnt2
    rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ (ib2 t)]
    have : ∀ t : ι, ∫ y : ι → ℝ, ∑ u ∈ univ.erase t, big (y t) * big (y u) ∂yearsLaw ι q a ≤ T * q ^ 2 := fun t => by
      rw [integral_finsetSum _ (ib2 t), sum_congr rfl (eb2 t), sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hT]; exact_mod_cast card_le_univ _
    calc _ ≤ ∑ _t : ι, T * q ^ 2 := sum_le_sum fun t _ => this t
      _ = _ := by simp [hT]
  have cA : Mean (yearsLaw ι q a) (fun _ => A0) A0 := ⟨integrable_const _, by simp⟩
  have cB : Mean (yearsLaw ι q a) cnt2 _ := ⟨i2, rfl⟩
  have R := (cA.add (c1.mul C1)).add ((cB.mul (a ^ 2)).mul C2)
  have k := integral_mono_ae hg R.1 h
  rw [R.2] at k
  have k3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k2 (sq_nonneg a)) h2
  have k4 : a ^ 2 * (T * (T * q ^ 2)) = T ^ 3 * v * q := by linear_combination T ^ 2 * q * hq
  rw [k4] at k3
  linarith

end Years

/-! ### One cohort: a level and its years -/

section World

variable {lam : Measure ℝ} [IsProbabilityMeasure lam] {Q : Measure (ι → ℝ)} [IsProbabilityMeasure Q]

lemma mean_prod {f : ℝ → ℝ} {g : (ι → ℝ) → ℝ} {c d : ℝ} (hf : Mean lam f c) (hg : Mean Q g d) : Mean (lam.prod Q) (fun b => f b.1 * g b.2) (c * d) :=
  ⟨hf.1.mul_prod hg.1, by rw [integral_prod_mul, hf.2, hg.2]⟩

/-- A cohort's own mean, own variance and level; volume one. -/
noncomputable def cx (m : ℝ) (b : ℝ × (ι → ℝ)) : ℝ := m + b.1 + yearMean b.2
noncomputable def cs (b : ℝ × (ι → ℝ)) : ℝ := yearVar b.2
def cμ (m : ℝ) (b : ℝ × (ι → ℝ)) : ℝ := m + b.1
def cw (_ : ℝ × (ι → ℝ)) : ℝ := 1

variable {q a v m τ2 W : ℝ}

/-- What is used of the level and the years. -/
structure World (lam : Measure ℝ) (Q : Measure (ι → ℝ)) (a v τ2 : ℝ) : Prop where
  hn : 2 ≤ Fintype.card ι
  l2 : MemLp id 2 lam
  l0 : ∫ θ, θ ∂lam = 0
  lv : ∫ θ, θ ^ 2 ∂lam = τ2
  τ : 0 < τ2
  v0 : 0 < v
  bd : ∀ᵐ y ∂Q, ∀ t, y t = 0 ∨ |y t| = |a|
  e2 : ∫ y, yearMean y ^ 2 ∂Q = v
  es : ∫ y, yearVar y ∂Q = v
  even : ∀ k : (ι → ℝ) → ℝ, (∀ y, k (fun t => -y t) = k y) → Measurable k → ∫ y, k y * yearMean y ∂Q = 0

variable (H : World lam Q a v τ2)
include H

omit [IsProbabilityMeasure lam] [IsProbabilityMeasure Q] in
lemma World.int_s : Integrable (yearVar : (ι → ℝ) → ℝ) Q := by
  by_contra h
  have := H.es; rw [integral_undef h] at this; linarith [H.v0]

omit [IsProbabilityMeasure lam] in
lemma World.memLp_e : MemLp (yearMean : (ι → ℝ) → ℝ) 2 Q :=
  MemLp.of_bound measurable_yearMean.aestronglyMeasurable |a| (H.bd.mono fun _ h => abs_yearMean_le H.hn h)

lemma World.es' : ∫ b, cs b ∂(lam.prod Q) = v := by
  have h1 : Mean lam (fun _ => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  have := (mean_prod h1 ⟨H.int_s, H.es⟩).2
  simpa [cs] using this

lemma World.cohort (m : ℝ) : Cohort (lam.prod Q) cw (cx m) cs (cμ m) 1 := by
  have mM := measurable_yearMean (ι := ι)
  have mV := measurable_yearVar (ι := ι)
  have lθ : MemLp (fun b : ℝ × (ι → ℝ) => b.1) 2 (lam.prod Q) := H.l2.comp_measurePreserving measurePreserving_fst
  have lε : MemLp (fun b : ℝ × (ι → ℝ) => yearMean b.2) 2 (lam.prod Q) := H.memLp_e.comp_measurePreserving measurePreserving_snd
  have lm := (memLp_const (μ := lam.prod Q) (p := 2) m).add lθ
  exact { mw := measurable_const
          mx := by unfold cx; fun_prop
          ms := by unfold cs; fun_prop
          mμ := by unfold cμ; fun_prop
          w0 := fun _ => ⟨one_pos, le_rfl⟩
          x2 := lm.add lε
          μ2 := lm
          s0 := fun b => yearVar_nonneg b.2 H.hn
          is := H.int_s.comp_snd _
          p0 := by rw [H.es']; exact H.v0 }

/-- Means of an even, bounded function `k` of the years times powers of level and noise. -/
lemma World.parts {k : (ι → ℝ) → ℝ} (hk : ∀ y, k (fun t => -y t) = k y) (mk : Measurable k) {K : ℝ} (bk : ∀ y, |k y| ≤ K) :
    Mean (lam.prod Q) (fun b => k b.2) (∫ y, k y ∂Q) ∧ Mean (lam.prod Q) (fun b => b.1 * k b.2) 0 ∧ Mean (lam.prod Q) (fun b => k b.2 * yearMean b.2) 0
      ∧ Mean (lam.prod Q) (fun b => b.1 * (k b.2 * yearMean b.2)) 0 ∧ Mean (lam.prod Q) (fun b => b.1 ^ 2 * k b.2) (τ2 * ∫ y, k y ∂Q)
      ∧ Mean (lam.prod Q) (fun b => k b.2 * yearMean b.2 ^ 2) (∫ y, k y * yearMean y ^ 2 ∂Q) := by
  have ik : Integrable k Q := Integrable.of_bound (C := K) mk.aestronglyMeasurable (.of_forall bk)
  have B := fun {g : (ι → ℝ) → ℝ} (hg : Integrable g Q) => hg.bdd_mul (c := K) mk.aestronglyMeasurable (.of_forall bk)
  have h1 : Mean lam (fun _ => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  have hθ : Mean lam (fun θ => θ) 0 := ⟨H.l2.integrable one_le_two, H.l0⟩
  have hθ2 : Mean lam (fun θ => θ ^ 2) τ2 := ⟨H.l2.integrable_sq, H.lv⟩
  have h2 : Mean Q k _ := ⟨ik, rfl⟩
  have h3 : Mean Q (fun y => k y * yearMean y) 0 := ⟨B (H.memLp_e.integrable one_le_two), H.even k hk mk⟩
  have h4 : Mean Q (fun y => k y * yearMean y ^ 2) _ := ⟨B H.memLp_e.integrable_sq, rfl⟩
  exact ⟨(mean_prod h1 h2).of (fun b => by ring) (by ring), (mean_prod hθ h2).of (fun b => rfl) (by ring), (mean_prod h1 h3).of (fun b => by ring) (by ring),
    (mean_prod hθ h3).of (fun b => rfl) (by ring), mean_prod hθ2 h2, (mean_prod h1 h4).of (fun b => by ring) (by ring)⟩

lemma World.tLim (m : ℝ) : tLim (lam.prod Q) cw (cx m) cs = τ2 := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := H.parts (k := fun _ => 1) (fun _ => rfl) measurable_const (K := 1) (fun _ => by simp)
  have e1 := ((((p0.mul m).add p1).add p2).of (g := fun b => cw b * cx m b) (fun b => by simp only [cw, cx]; ring) rfl).2
  have e2 := (((((p0.mul (m ^ 2)).add (p1.mul (2 * m))).add ((p2.mul (2 * m)).add (p3.mul 2))).add (p4.add p5)).of (g := fun b => cw b * cx m b ^ 2)
    (fun b => by simp only [cw, cx]; ring) rfl).2
  unfold WholeFit.tLim
  rw [e1, e2, H.es']
  simp only [cw, one_mul, H.e2, integral_const, probReal_univ, smul_eq_mul]
  ring

/-- The weight as a function of the years: even, measurable, bounded. -/
lemma World.om_even {t : ℝ} (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 ≤ t) (k : ℕ) :
    (∀ y : ι → ℝ, om t 1 (pull W v (yearVar fun t => -y t)) ^ k = om t 1 (pull W v (yearVar y)) ^ k) ∧ Measurable (fun y : ι → ℝ => om t 1 (pull W v (yearVar y)) ^ k)
      ∧ ∃ K, ∀ y : ι → ℝ, |om t 1 (pull W v (yearVar y)) ^ k| ≤ K := by
  have mV := measurable_yearVar (ι := ι)
  refine ⟨fun y => by rw [yearVar_neg], by unfold om pull; fun_prop, ?_⟩
  obtain ⟨M, hM⟩ := (H.cohort 0).om_bdd h0 h1 ht
  rw [H.es'] at hM
  refine ⟨M ^ k, fun y => ?_⟩
  have := hM (0, y)
  simp only [cw, cs] at this
  rw [abs_of_nonneg (pow_nonneg this.1 k)]; exact pow_le_pow_left₀ this.1 this.2 k

lemma World.mLim (m : ℝ) {t : ℝ} (h0 : 0 ≤ W) (h1 : W < 1) (ht : 0 ≤ t) : mLim (lam.prod Q) cw (cx m) cs W t = m := by
  obtain ⟨a1, a2, K, a3⟩ := H.om_even h0 h1 ht 1
  obtain ⟨p0, p1, p2, -, -, -⟩ := H.parts a1 a2 a3
  have pos := (H.cohort m).integral_om_pow_pos h0 h1 ht 1
  rw [H.es'] at pos
  unfold WholeFit.mLim
  rw [H.es']
  simp only [pow_one] at pos p0 p1 p2
  rw [div_eq_iff pos.ne']
  refine ((((p0.mul m).add p1).add p2).of (fun b => by simp only [cw, cs, cx]; ring) ?_).2
  have := p0.2
  simp only [cw, cs]; rw [this]; ring

/-- The limiting error with the true `τ²` and mean. -/
lemma World.err (m : ℝ) (h0 : 0 ≤ W) (h1 : W < 1) :
    ∫ b, sqErr cw (cx m) cs (cμ m) W τ2 v m b ∂(lam.prod Q) = ∫ y, condErr τ2 (pull W v (yearVar y)) (yearMean y) ∂Q := by
  obtain ⟨a1, a2, K, a3⟩ := H.om_even h0 h1 H.τ.le 1
  obtain ⟨b1, b2, L, b3⟩ := H.om_even h0 h1 H.τ.le 2
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := H.parts a1 a2 a3
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := H.parts b1 b2 b3
  obtain ⟨-, -, -, -, s4, -⟩ := H.parts (k := fun _ => 1) (fun _ => rfl) measurable_const (K := 1) (fun _ => by simp)
  have L1 := ((((s4.add (p4.mul (-2 * τ2))).add (r4.mul (τ2 ^ 2))).add (r5.mul (τ2 ^ 2))).add ((p3.mul (-2 * τ2)).add (r3.mul (2 * τ2 ^ 2)))).of
    (g := sqErr cw (cx m) cs (cμ m) W τ2 v m) (fun b => by simp only [sqErr, cw, cx, cs, cμ, pow_one]; ring) rfl
  have i0 : Mean Q (fun _ => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  have i1 : Mean Q (fun y => om τ2 1 (pull W v (yearVar y)) ^ 1) _ := ⟨Integrable.of_bound (C := K) a2.aestronglyMeasurable (.of_forall a3), rfl⟩
  have i2 : Mean Q (fun y => om τ2 1 (pull W v (yearVar y)) ^ 2) _ := ⟨Integrable.of_bound (C := L) b2.aestronglyMeasurable (.of_forall b3), rfl⟩
  have i3 : Mean Q (fun y => om τ2 1 (pull W v (yearVar y)) ^ 2 * yearMean y ^ 2) _ :=
    ⟨H.memLp_e.integrable_sq.bdd_mul (c := L) b2.aestronglyMeasurable (.of_forall b3), rfl⟩
  have R1 := ((((i0.mul τ2).add (i1.mul (-2 * τ2 ^ 2))).add (i2.mul (τ2 ^ 3))).add (i3.mul (τ2 ^ 2))).of
    (g := fun y => condErr τ2 (pull W v (yearVar y)) (yearMean y)) (fun y => by simp only [condErr, zOf, om]; ring) rfl
  rw [L1.2, R1.2]; simp; ring

/-- The limit of the MINQUE step. -/
lemma World.mqLim (m : ℝ) (h0 : 0 ≤ W) (h1 : W < 1) : mqLim (lam.prod Q) cw (cx m) cs W τ2
    = (∫ y, (om τ2 1 (pull W v (yearVar y)) ^ 2 * (yearMean y ^ 2 + 2 * τ2) - om τ2 1 (pull W v (yearVar y))) ∂Q) / ∫ y, om τ2 1 (pull W v (yearVar y)) ^ 2 ∂Q := by
  obtain ⟨a1, a2, K, a3⟩ := H.om_even h0 h1 H.τ.le 1
  obtain ⟨b1, b2, L, b3⟩ := H.om_even h0 h1 H.τ.le 2
  obtain ⟨p0, -, -, -, -, -⟩ := H.parts a1 a2 a3
  obtain ⟨r0, r1, r2, r3, r4, r5⟩ := H.parts b1 b2 b3
  have i1 : Mean Q (fun y => om τ2 1 (pull W v (yearVar y)) ^ 1) _ := ⟨Integrable.of_bound (C := K) a2.aestronglyMeasurable (.of_forall a3), rfl⟩
  have i2 : Mean Q (fun y => om τ2 1 (pull W v (yearVar y)) ^ 2) _ := ⟨Integrable.of_bound (C := L) b2.aestronglyMeasurable (.of_forall b3), rfl⟩
  have i3 : Mean Q (fun y => om τ2 1 (pull W v (yearVar y)) ^ 2 * yearMean y ^ 2) _ :=
    ⟨H.memLp_e.integrable_sq.bdd_mul (c := L) b2.aestronglyMeasurable (.of_forall b3), rfl⟩
  have R1 := ((i3.add (i2.mul (2 * τ2))).add (i1.mul (-1))).of
    (g := fun y => om τ2 1 (pull W v (yearVar y)) ^ 2 * (yearMean y ^ 2 + 2 * τ2) - om τ2 1 (pull W v (yearVar y))) (fun y => by ring) rfl
  have e0 := p0.2; have e2 := r0.2
  have ex2 := (((((r0.mul (m ^ 2)).add (r1.mul (2 * m))).add ((r2.mul (2 * m)).add (r3.mul 2))).add (r4.add r5)).of
    (g := fun b => om τ2 (cw b) (pull W v (cs b)) ^ 2 * cx m b ^ 2) (fun b => by simp only [cw, cx, cs]; ring) rfl).2
  have ex1 := ((((r0.mul m).add r1).add r2).of (g := fun b => om τ2 (cw b) (pull W v (cs b)) ^ 2 * cx m b) (fun b => by simp only [cw, cx, cs]; ring) rfl).2
  unfold WholeFit.mqLim
  simp only [H.mLim m h0 h1 H.τ.le, H.es']
  rw [ex2, ex1, R1.2]
  simp only [cw, cs, pow_one] at e0 e2 ⊢
  rw [e0, e2]; congr 1; ring

lemma World.int_fw (h0 : 0 ≤ W) (h1 : W < 1) :
    Integrable (fun y => condErr τ2 (pull W v (yearVar y)) (yearMean y)) Q ∧
    Integrable (fun y => om τ2 1 (pull W v (yearVar y)) ^ 2 * (yearMean y ^ 2 + 2 * τ2) - om τ2 1 (pull W v (yearVar y))) Q := by
  obtain ⟨a1, a2, K, a3⟩ := H.om_even h0 h1 H.τ.le 1
  obtain ⟨b1, b2, L, b3⟩ := H.om_even h0 h1 H.τ.le 2
  have i1 : Integrable (fun y => om τ2 1 (pull W v (yearVar y)) ^ 1) Q := Integrable.of_bound (C := K) a2.aestronglyMeasurable (.of_forall a3)
  have i2 : Integrable (fun y => om τ2 1 (pull W v (yearVar y)) ^ 2) Q := Integrable.of_bound (C := L) b2.aestronglyMeasurable (.of_forall b3)
  have i3 : Integrable (fun y => om τ2 1 (pull W v (yearVar y)) ^ 2 * yearMean y ^ 2) Q :=
    H.memLp_e.integrable_sq.bdd_mul (c := L) b2.aestronglyMeasurable (.of_forall b3)
  constructor
  · refine ((((integrable_const τ2).add (i1.const_mul (-2 * τ2 ^ 2))).add (i2.const_mul (τ2 ^ 3))).add (i3.const_mul (τ2 ^ 2))).congr (.of_forall fun y => ?_)
    simp only [Pi.add_apply, condErr, zOf, om]; ring
  · refine ((i3.add (i2.const_mul (2 * τ2))).add (i1.const_mul (-1))).congr (.of_forall fun y => ?_)
    simp only [Pi.add_apply]; ring

/-- Full pooling at the right pool has the best linear rule's error, and leaves the MINQUE step at `τ²`. -/
lemma World.pooled (m : ℝ) : ∫ b, sqErr cw (cx m) cs (cμ m) 0 τ2 v m b ∂(lam.prod Q) = τ2 * v / (τ2 + v) ∧ WholeFit.mqLim (lam.prod Q) cw (cx m) cs 0 τ2 = τ2 := by
  have hτ := H.τ; have hv := H.v0
  have ps : ∀ s, pull 0 v s = v := fun s => by unfold pull; ring
  have e : Mean Q (fun y => yearMean y ^ 2) v := ⟨H.memLp_e.integrable_sq, H.e2⟩
  have c1 : Mean Q (fun _ => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
  constructor
  · rw [H.err m le_rfl one_pos]
    refine ((e.mul (zOf τ2 v ^ 2)).add (c1.mul ((1 - zOf τ2 v) ^ 2 * τ2))).of (fun y => by rw [ps, condErr]; ring) ?_ |>.2
    unfold zOf; field_simp; ring
  · rw [H.mqLim m le_rfl one_pos]
    have hn := (((e.mul (om τ2 1 v ^ 2)).add (c1.mul (om τ2 1 v ^ 2 * (2 * τ2) - om τ2 1 v))).of
      (g := fun y => om τ2 1 (pull 0 v (yearVar y)) ^ 2 * (yearMean y ^ 2 + 2 * τ2) - om τ2 1 (pull 0 v (yearVar y))) (fun y => by rw [ps]; ring) rfl).2
    rw [hn]; simp only [ps, integral_const, probReal_univ, one_smul]
    unfold om; field_simp; ring

end World

/-! ### The sign turns round -/

section Bounds

variable [DecidableEq ι] {a v τ2 W : ℝ}

lemma sq_mul_le (hτ : 0 < τ2) (hW : 0 < W) {σ e : ℝ} (hσ : W * e ^ 2 ≤ σ) : 4 * τ2 * W * e ^ 2 ≤ (τ2 + σ) ^ 2 := by
  have h0 : 0 ≤ W * e ^ 2 := by positivity
  nlinarith [sq_nonneg (τ2 - W * e ^ 2), pow_le_pow_left₀ (by positivity : 0 ≤ τ2 + W * e ^ 2) (by linarith : τ2 + W * e ^ 2 ≤ τ2 + σ) 2]

/-- The rate's error with known `τ²`: that of a cohort without a large year, plus what large years add. -/
lemma condErr_pull_le (hn : 2 ≤ Fintype.card ι) (hτ : 0 < τ2) (hv : 0 < v) (hW : 0 < W) (hW1 : W < 1) (y : ι → ℝ) (hy : ∀ t, y t = 0 ∨ |y t| = |a|) :
    condErr τ2 (pull W v (yearVar y)) (yearMean y)
      ≤ (1 - zOf τ2 ((1 - W) * v)) ^ 2 * τ2 + (1 / (4 * W) * τ2 + τ2) * cnt y + 1 * (a ^ 2 * cnt2 y) := by
  have k1 := cnt_nonneg y; have k2 := cnt2_nonneg y
  have a0 : 0 < (1 - W) * v := mul_pos (by linarith) hv
  have s0 := yearVar_nonneg y hn
  have hσ : 0 ≤ pull W v (yearVar y) := a0.le.trans (pull_ge hW.le s0)
  have c0 : 0 ≤ (1 - zOf τ2 ((1 - W) * v)) ^ 2 * τ2 := by positivity
  rcases rare_cases (a := a) hn y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have : pull W v 0 = (1 - W) * v := by unfold pull; ring
    rw [h1, h2, this, condErr]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / (4 * W) * τ2 + τ2) k1, mul_nonneg (sq_nonneg a) k2]
  · obtain ⟨z0, z1⟩ := zOf_mem hτ hσ
    have q1 : zOf τ2 (pull W v (yearVar y)) ^ 2 * yearMean y ^ 2 ≤ 1 / (4 * W) * τ2 := by
      have := sq_mul_le (e := yearMean y) hτ hW (σ := pull W v (yearVar y)) (by unfold pull; rw [h2]; linarith)
      unfold zOf
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left this hτ.le]
    have q2 : (1 - zOf τ2 (pull W v (yearVar y))) ^ 2 * τ2 ≤ τ2 := by nlinarith [mul_nonneg z0 (by linarith : 0 ≤ 2 - zOf τ2 (pull W v (yearVar y)))]
    unfold condErr at *
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (4 * W) * τ2 + τ2), mul_nonneg (sq_nonneg a) k2]
  · have q := condErr_le hτ hσ (yearMean y)
    nlinarith [mul_le_mul_of_nonneg_left h1 hτ.le, mul_le_mul_of_nonneg_left h2 (sq_nonneg a), mul_nonneg (by positivity : 0 ≤ 1 / (4 * W) * τ2) k1]

/-- The numerator of the MINQUE step: negative for a cohort without a large year, if it is charged more noise than `τ²`. -/
lemma mq_pull_le (hn : 2 ≤ Fintype.card ι) (hτ : 0 < τ2) (hv : 0 < v) (hW : 0 < W) (hW1 : W < 1) (hb : τ2 < (1 - W) * v) (y : ι → ℝ) (hy : ∀ t, y t = 0 ∨ |y t| = |a|) :
    om τ2 1 (pull W v (yearVar y)) ^ 2 * (yearMean y ^ 2 + 2 * τ2) - om τ2 1 (pull W v (yearVar y))
      ≤ -(((1 - W) * v - τ2) / (τ2 + (1 - W) * v) ^ 2) + (((1 - W) * v - τ2) / (τ2 + (1 - W) * v) ^ 2 + 1 / (4 * τ2 * W) + 1 / τ2) * cnt y
        + 1 / τ2 ^ 2 * (a ^ 2 * cnt2 y) := by
  have k1 := cnt_nonneg y; have k2 := cnt2_nonneg y
  have a0 : 0 < (1 - W) * v := mul_pos (by linarith) hv
  have s0 := yearVar_nonneg y hn
  have hσ : 0 ≤ pull W v (yearVar y) := a0.le.trans (pull_ge hW.le s0)
  set h : ℝ := ((1 - W) * v - τ2) / (τ2 + (1 - W) * v) ^ 2 with hh
  have h0 : 0 < h := div_pos (by linarith) (by positivity)
  have d : 0 < τ2 + pull W v (yearVar y) := by linarith
  have e : om τ2 1 (pull W v (yearVar y)) ^ 2 * (yearMean y ^ 2 + 2 * τ2) - om τ2 1 (pull W v (yearVar y))
      = yearMean y ^ 2 / (τ2 + pull W v (yearVar y)) ^ 2 + (τ2 - pull W v (yearVar y)) / (τ2 + pull W v (yearVar y)) ^ 2 := by
    unfold om; rw [mul_one]; field_simp; ring
  have q2 : (τ2 - pull W v (yearVar y)) / (τ2 + pull W v (yearVar y)) ^ 2 ≤ 1 / τ2 := by
    rw [div_le_div_iff₀ (by positivity) hτ]; nlinarith
  have c1 : 0 ≤ 1 / (4 * τ2 * W) := by positivity
  have c2 : 0 ≤ 1 / τ2 := by positivity
  have c3 : 0 ≤ 1 / τ2 ^ 2 := by positivity
  rw [e]
  rcases rare_cases (a := a) hn y hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have : pull W v 0 = (1 - W) * v := by unfold pull; ring
    rw [h1, h2, this]
    have r : (τ2 - (1 - W) * v) / (τ2 + (1 - W) * v) ^ 2 = -h := by rw [hh, ← neg_div, neg_sub]
    rw [r]
    have := mul_nonneg (by linarith : 0 ≤ h + 1 / (4 * τ2 * W) + 1 / τ2) k1
    have := mul_nonneg c3 (mul_nonneg (sq_nonneg a) k2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    linarith
  · have q1 : yearMean y ^ 2 / (τ2 + pull W v (yearVar y)) ^ 2 ≤ 1 / (4 * τ2 * W) := by
      have := sq_mul_le (e := yearMean y) hτ hW (σ := pull W v (yearVar y)) (by unfold pull; rw [h2]; linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ h + 1 / (4 * τ2 * W) + 1 / τ2)
    have := mul_nonneg c3 (mul_nonneg (sq_nonneg a) k2)
    linarith
  · have q1 : yearMean y ^ 2 / (τ2 + pull W v (yearVar y)) ^ 2 ≤ 1 / τ2 ^ 2 * a ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div₀ (sq_nonneg a) h3 (by positivity) (pow_le_pow_left₀ hτ.le (by linarith) 2)
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ h + 1 / (4 * τ2 * W) + 1 / τ2)
    have := mul_le_mul_of_nonneg_left h2 (mul_nonneg c3 (sq_nonneg a))
    linarith

end Bounds

/-- **The answer for known `τ²` turns round in the whole fit.** Any number of years `T ≥ 2`, any `τ²`, `v`, and a pull that keeps weight `0 < W < 1` on the own variance with
`(1 − W)v > τ²`. There is a bounded symmetric law `κ` for a year's noise, with mean zero and variance `Tv` (so the own mean has noise variance `v`, for every cohort), such that for every law of
the level with mean `m` and variance `τ²`, levels and years independent:
* with mean and `τ²` known the pull has error `E < τ²v/(τ² + v)`, the error of full pooling;
* in almost every sequence of cohorts, with everything fitted: with eq. (13)/(39) the pulled fit's error settles at the same `E` and the pooled fit's at `τ²v/(τ² + v)`; with one MINQUE step the pooled
  fit's settles there too, but the pulled fit's at `τ²`, the error of charging everyone the average. -/
theorem pull_reverses [DecidableEq ι] (hn : 2 ≤ Fintype.card ι) {τ2 v W : ℝ} (hτ : 0 < τ2) (hv : 0 < v) (hW : 0 < W) (hW1 : W < 1) (hb : τ2 < (1 - W) * v) :
    ∃ (κ : Measure ℝ) (B : ℝ), IsProbabilityMeasure κ ∧ (∀ᵐ x ∂κ, |x| ≤ B) ∧ κ.map (fun x => -x) = κ ∧ ∫ x, x ∂κ = 0 ∧ ∫ x, x ^ 2 ∂κ = (Fintype.card ι : ℝ) * v ∧
      ∀ (lam : Measure ℝ) [IsProbabilityMeasure lam], MemLp id 2 lam → ∫ θ, θ ∂lam = 0 → ∫ θ, θ ^ 2 ∂lam = τ2 → ∀ m : ℝ,
        ∃ E, ∫ b, sqErr cw (cx m) cs (cμ m) W τ2 v m b ∂(lam.prod (Measure.pi fun _ : ι => κ)) = E ∧
          ∫ b, sqErr cw (cx m) cs (cμ m) 0 τ2 v m b ∂(lam.prod (Measure.pi fun _ : ι => κ)) = τ2 * v / (τ2 + v) ∧ E < τ2 * v / (τ2 + v) ∧ τ2 * v / (τ2 + v) < τ2 ∧
          ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℕ → Ω → ℝ × (ι → ℝ)), (∀ j, Measurable (Y j)) → (Pairwise fun i j => IndepFun (Y i) (Y j) P) →
            (∀ j, P.map (Y j) = lam.prod (Measure.pi fun _ : ι => κ)) → ∀ᵐ ω ∂P,
              Tendsto (fun J => lossBS cw (cx m) cs (cμ m) W (fun j => Y j ω) J) atTop (𝓝 E) ∧
              Tendsto (fun J => lossBS cw (cx m) cs (cμ m) 0 (fun j => Y j ω) J) atTop (𝓝 (τ2 * v / (τ2 + v))) ∧
              Tendsto (fun J => lossMQ cw (cx m) cs (cμ m) 0 (fun j => Y j ω) J) atTop (𝓝 (τ2 * v / (τ2 + v))) ∧
              Tendsto (fun J => lossMQ cw (cx m) cs (cμ m) W (fun j => Y j ω) J) atTop (𝓝 τ2) := by
  set T : ℝ := (Fintype.card ι : ℝ) with hT
  have hT2 : 2 ≤ T := by rw [hT]; exact_mod_cast hn
  have a0 : 0 < (1 - W) * v := by linarith
  have a1 : (1 - W) * v ≤ v := by nlinarith
  set h : ℝ := ((1 - W) * v - τ2) / (τ2 + (1 - W) * v) ^ 2 with hh
  have h0 : 0 < h := div_pos (by linarith) (by positivity)
  set c : ℝ := (1 - zOf τ2 ((1 - W) * v)) ^ 2 * τ2 with hc
  have gap : 0 < τ2 * v / (τ2 + v) - c := by
    have e1 : 1 - zOf τ2 ((1 - W) * v) = (1 - W) * v / (τ2 + (1 - W) * v) := by unfold zOf; field_simp; ring
    have e2 : (1 - W) * v / (τ2 + (1 - W) * v) ≤ v / (τ2 + v) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have e3 : v / (τ2 + v) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have e4 : 0 < v / (τ2 + v) := by positivity
    have e5 := pow_le_pow_left₀ (by positivity) e2 2
    rw [hc, e1]
    have e6 : τ2 * v / (τ2 + v) = v / (τ2 + v) * τ2 := by ring
    rw [e6]; nlinarith [mul_pos (mul_pos e4 (by linarith : 0 < 1 - v / (τ2 + v))) hτ, mul_le_mul_of_nonneg_right e5 hτ.le]
  set K1 : ℝ := (1 / (4 * W) * τ2 + τ2) * T + 1 * (T ^ 3 * v) with hK1
  set K2 : ℝ := (h + 1 / (4 * τ2 * W) + 1 / τ2) * T + 1 / τ2 ^ 2 * (T ^ 3 * v) with hK2
  have k1 : 0 < K1 := by positivity
  have k2 : 0 < K2 := by positivity
  set q : ℝ := min 1 (min ((τ2 * v / (τ2 + v) - c) / (2 * K1)) (h / (2 * K2))) with hq
  have q0 : 0 < q := lt_min one_pos (lt_min (by positivity) (by positivity))
  have q1 : q ≤ 1 := min_le_left _ _
  have r1 : K1 * q < τ2 * v / (τ2 + v) - c := by
    have := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _) : q ≤ (τ2 * v / (τ2 + v) - c) / (2 * K1)) k1.le
    have e : K1 * ((τ2 * v / (τ2 + v) - c) / (2 * K1)) = (τ2 * v / (τ2 + v) - c) / 2 := by field_simp
    linarith
  have r2 : K2 * q < h := by
    have := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _) : q ≤ h / (2 * K2)) k2.le
    have e : K2 * (h / (2 * K2)) = h / 2 := by field_simp
    linarith
  set a : ℝ := √(T * v / q) with ha
  have a2 : q * a ^ 2 = T * v := by rw [ha, Real.sq_sqrt (by positivity)]; field_simp
  have an : a ≠ 0 := by rw [ha]; positivity
  have pr := isProbabilityMeasure_rareLaw (a := a) q0.le q1
  refine ⟨rareLaw q a, |a|, pr, ?_, map_neg_rareLaw q a, ?_, ?_, ?_⟩
  · filter_upwards [ae_rareLaw q a] with x hx
    rcases hx with h | h <;> simp [h]
  · rw [integral_rareLaw q0.le q1]; ring
  · rw [integral_rareLaw q0.le q1 fun x => x ^ 2]; linear_combination a2
  intro lam _ l2 l0 lv m
  obtain ⟨m1, m2⟩ := years_moments (ι := ι) q0 q1 hn a2
  have H : World lam (yearsLaw ι q a) a v τ2 := ⟨hn, l2, l0, lv, hτ, hv, ae_years q0 q1, m1, m2, fun k hk mk => integral_even q0 q1 hk mk⟩
  obtain ⟨i1, i2⟩ := H.int_fw (W := W) hW.le hW1
  have b1 := integral_le_of_rare q0 q1 a2 an zero_le_one i1 ((ae_years q0 q1).mono fun y hy => condErr_pull_le hn hτ hv hW hW1 y hy)
  have b2 := integral_le_of_rare q0 q1 a2 an (by positivity) i2 ((ae_years q0 q1).mono fun y hy => mq_pull_le hn hτ hv hW hW1 hb y hy)
  obtain ⟨P0, P1⟩ := H.pooled m
  have C := H.cohort m
  have tl := H.tLim m
  refine ⟨_, rfl, P0, ?_, ?_, ?_⟩
  · rw [H.err m hW.le hW1]; linarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  have neg : WholeFit.mqLim (lam.prod (yearsLaw ι q a)) cw (cx m) cs W τ2 < 0 := by
    rw [H.mqLim m hW.le hW1]
    refine div_neg_of_neg_of_pos (by linarith) ?_
    have := C.integral_om_pow_pos hW.le hW1 hτ.le 2
    rw [H.es'] at this
    obtain ⟨u1, u2, L, u3⟩ := H.om_even hW.le hW1 hτ.le 2
    rwa [← (H.parts u1 u2 u3).1.2]
  intro Ω _ P Y hY hind hlaw
  filter_upwards [ae_typical hY hind hlaw C hW.le hW1 hτ.le, ae_typical hY hind hlaw C hW.le hW1 le_rfl, ae_typical hY hind hlaw C le_rfl one_pos hτ.le] with ω t1 t2 t3
  rw [← tl] at t1 t3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := t1.tendsto_lossBS C hW.le hW1 (tl ▸ hτ)
    rwa [tl, H.mLim m hW.le hW1 hτ.le, H.es'] at this
  · have := t3.tendsto_lossBS C le_rfl one_pos (tl ▸ hτ)
    rwa [tl, H.mLim m le_rfl one_pos hτ.le, H.es', P0] at this
  · have e : WholeFit.mqLim (lam.prod (yearsLaw ι q a)) cw (cx m) cs 0 (WholeFit.tLim (lam.prod (yearsLaw ι q a)) cw (cx m) cs) = τ2 := by rw [tl, P1]
    have := t3.tendsto_lossMQ (by rw [e, ← tl]; exact t3) C le_rfl one_pos (tl ▸ hτ) (e ▸ hτ)
    rwa [e, H.mLim m le_rfl one_pos hτ.le, H.es', P0] at this
  · have := t1.tendsto_lossMQ_zero t2 C hW.le hW1 (tl ▸ hτ) (by rw [tl]; exact neg)
    rw [H.mLim m hW.le hW1 le_rfl] at this
    have e : ∫ b, cw b * (m - cμ m b) ^ 2 ∂(lam.prod (yearsLaw ι q a)) = τ2 := by
      obtain ⟨-, -, -, -, s4, -⟩ := H.parts (k := fun _ => 1) (fun _ => rfl) measurable_const (K := 1) (fun _ => by simp)
      exact (s4.of (fun b => by simp only [cw, cμ]; ring) (by simp)).2
    rwa [e] at this

end Credibility.WholeFit
