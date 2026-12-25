import Credibility.Price.ShrinkProportional
/-!
# Half pooling or none: the moments do not always decide (Finding 193) [E]

The setting of `ShrinkProportional`. `ShrinkLarge` gives a condition in the level's three and the noise's four moments under which a fixed pull `W` beats an exactly right pool. It cannot be made to cover
every case: `same_moments_opposite_sign` has two kinds of cohorts with the same level law, volumes, pool and moments. In one, half pooling (`W = 1/2`) has at least 30 % more error than full pooling and the own
variance alone 78 % more; in the other both have less, by at least 31 % and 17 %.

The example: two years of volume one; three cohorts in four have level 0 (no claims), one in four level 4. A year's cost given level 4 takes three values. It is a discrete law with the moments asked for,
not a compound Poisson one; for Poisson counts pairs like this were found by calculation only (Finding 193).
-/

open MeasureTheory ProbabilityTheory Finset

namespace Credibility.NoiseMisstated.TwoWorlds

/-- The level's deviation from its mean 1: `−1` for three cohorts in four, `3` for one in four. -/
noncomputable def lvl : Measure ℝ := ENNReal.ofReal (3 / 4) • Measure.dirac (-1) + ENNReal.ofReal (1 / 4) • Measure.dirac 3

lemma integrable_lvl (f : ℝ → ℝ) : Integrable f lvl :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

lemma integral_lvl (f : ℝ → ℝ) : ∫ θ, f θ ∂lvl = 3 / 4 * f (-1) + 1 / 4 * f 3 := by
  have i := fun (c a : ℝ) => (integrable_dirac (a := a) (f := f) (by simp)).smul_measure (c := ENNReal.ofReal c) ENNReal.ofReal_ne_top
  rw [lvl, integral_add_measure (i _ _) (i _ _), integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]

instance : IsProbabilityMeasure lvl := ⟨by
  simp only [lvl, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩

lemma ae_lvl {q : ℝ → Prop} (h1 : q (-1)) (h2 : q 3) : ∀ᵐ θ ∂lvl, q θ := by
  rw [lvl, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact h1) _, Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact h2) _⟩

/-- A year's draw: three outcomes with probabilities `p`. -/
noncomputable def draw (p : Fin 3 → ℝ) : Measure (Fin 3) := ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

lemma integral_draw {p : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i) (f : Fin 3 → ℝ) : ∫ i, f i ∂draw p = ∑ i, p i * f i := by
  rw [draw, integral_finsetSum_measure fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  exact sum_congr rfl fun i _ => by rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp i), smul_eq_mul]

lemma isProbabilityMeasure_draw {p : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) : IsProbabilityMeasure (draw p) := ⟨by
  simp only [draw, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hp i, h1, ENNReal.ofReal_one]⟩

/-- Two years, independent. -/
noncomputable def years (p : Fin 3 → ℝ) : Measure (Fin 2 → Fin 3) := Measure.pi fun _ => draw p

/-- The noise of year `t`: `v` of the outcome at level 4, nothing at level 0. -/
noncomputable def noise (v : Fin 3 → ℝ) (t : Fin 2) (θ : ℝ) (b : Fin 2 → Fin 3) : ℝ := if θ = 3 then v (b t) else 0

lemma integral_years {p : Fin 3 → ℝ} [IsProbabilityMeasure (draw p)] (hp : ∀ i, 0 ≤ p i) (f : (Fin 2 → Fin 3) → ℝ) :
    ∫ b, f b ∂years p = ∑ i, ∑ j, p i * p j * f ![i, j] := by
  have mp := (measurePreserving_finTwoArrow (draw p)).symm
  have e : ∫ b, f b ∂years p = ∫ x, f ((MeasurableEquiv.finTwoArrow).symm x) ∂(draw p).prod (draw p) := by
    rw [mp.integral_comp' (g := f)]; rfl
  rw [e, integral_prod _ .of_finite, integral_draw hp]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_draw hp, mul_sum]
  exact sum_congr rfl fun j _ => by rw [mul_assoc]; rfl

/-- The assumptions of the setting hold as soon as the three-point law has the right moments. -/
theorem proportionalNoise_noise {p v : Fin 3 → ℝ} [IsProbabilityMeasure (draw p)] [IsProbabilityMeasure (years p)] (hp : ∀ i, 0 ≤ p i) {φ2 φ3 φ4 : ℝ} (h1 : ∑ i, p i * v i = 0)
    (h2 : ∑ i, p i * (v i * v i) = 4 * φ2) (h3 : ∑ i, p i * (v i * v i * v i) = 4 * φ3) (h4 : ∑ i, p i * (v i * v i * v i * v i) = 4 * φ4 + 3 * (4 * φ2) ^ 2) :
    ProportionalNoise lvl (Kernel.const ℝ (years p)) (noise v) (fun _ => 1) 1 3 6 φ2 φ3 φ4 := by
  have T : ∀ (f : Fin 3 → ℝ) t, ∫ b, f (b t) ∂years p = ∑ i, p i * f i := fun f t => by
    have mp : MeasurePreserving (fun b : Fin 2 → Fin 3 => b t) (years p) (draw p) := measurePreserving_eval (fun _ => draw p) t
    rw [← integral_draw hp, ← mp.map_eq, integral_map mp.measurable.aemeasurable .of_discrete]
  have n1 : ¬ ((-1 : ℝ) = 3) := by norm_num
  refine ⟨fun t => ?_, ?_, ?_, ?_, ?_, ae_lvl ?_ ?_, .of_forall fun θ t => .of_discrete, ae_lvl ?_ ?_, ae_lvl ?_ ?_, ae_lvl ?_ ?_, ae_lvl ?_ ?_⟩
  · exact Measurable.ite (measurable_fst (measurableSet_singleton 3)) ((measurable_of_finite v).comp ((measurable_pi_apply t).comp measurable_snd)) measurable_const
  · exact (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable (by norm_num) (by norm_num)).1 (integrable_lvl _)
  · rw [integral_lvl]; norm_num
  · rw [integral_lvl]; norm_num
  · rw [integral_lvl]; norm_num
  · exact iIndepFun_pi (μ := fun _ : Fin 2 => draw p) (X := fun _ i => if (-1 : ℝ) = 3 then v i else 0) fun t => .of_discrete
  · exact iIndepFun_pi (μ := fun _ : Fin 2 => draw p) (X := fun _ i => if (3 : ℝ) = 3 then v i else 0) fun t => .of_discrete
  · intro t; simp [noise, n1]
  · intro t; simp only [noise, ite_true, Kernel.const_apply]; exact (T v t).trans h1
  · intro t; simp [noise, n1]
  · intro t; simp only [noise, ite_true, Kernel.const_apply]; rw [T (fun i => v i * v i) t, h2]; norm_num
  · intro t; simp [noise, n1]
  · intro t; simp only [noise, ite_true, Kernel.const_apply]; rw [T (fun i => v i * v i * v i) t, h3]; norm_num
  · intro t; simp [noise, n1]
  · intro t; simp only [noise, ite_true, Kernel.const_apply]; rw [T (fun i => v i * v i * v i * v i) t, h4]; norm_num

/-- The rate's error in the example, as a finite sum; `q` the pool. -/
noncomputable def err (p v : Fin 3 → ℝ) (q W : ℝ) : ℝ :=
  3 / 4 * (1 - zOf 3 ((1 - W) * q)) ^ 2 + 1 / 4 * ∑ i, ∑ j, p i * p j * (zOf 3 (W * ((v i - v j) ^ 2 / 4) + (1 - W) * q) * (3 + (v i + v j) / 2) - 3) ^ 2

theorem pullErr_noise {p v : Fin 3 → ℝ} [IsProbabilityMeasure (draw p)] [IsProbabilityMeasure (years p)] (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (q W : ℝ) :
    pullErr (lvl ⊗ₘ Kernel.const ℝ (years p)) 3 q Prod.fst (fun x => volMean (fun _ => 1) (ratios (noise v) 1 x) - 1) (fun x => ownVarMean (fun _ => 1) (ratios (noise v) 1 x)) W = err p v q W := by
  have mn : ∀ t, Measurable fun x : ℝ × (Fin 2 → Fin 3) => noise v t x.1 x.2 := fun t =>
    Measurable.ite (measurable_fst (measurableSet_singleton 3)) ((measurable_of_finite v).comp ((measurable_pi_apply t).comp measurable_snd)) measurable_const
  have a : ∀ x, volMean (fun _ : Fin 2 => (1 : ℝ)) (ratios (noise v) 1 x) - 1 = x.1 + (noise v 0 x.1 x.2 + noise v 1 x.1 x.2) / 2 := fun x => by
    simp only [volMean, ratios, Fin.sum_univ_two]; ring
  have b : ∀ x, ownVarMean (fun _ : Fin 2 => (1 : ℝ)) (ratios (noise v) 1 x) = (noise v 0 x.1 x.2 - noise v 1 x.1 x.2) ^ 2 / 4 := fun x => by
    simp only [ownVarMean, VcW.sigHat, VcW.resid, ratios, Fin.sum_univ_two, Fintype.card_fin]; norm_num; ring
  unfold pullErr
  simp only [a, b]
  rw [(integral_compProd_of_nonneg (g := fun θ => ∫ b, (zOf 3 (W * ((noise v 0 θ b - noise v 1 θ b) ^ 2 / 4) + (1 - W) * q) * (θ + (noise v 0 θ b + noise v 1 θ b) / 2) - θ) ^ 2 ∂years p)
    (by unfold zOf; fun_prop) (fun x => sq_nonneg _) (.of_forall fun θ => .of_finite) (.of_forall fun θ => rfl) (integrable_lvl _)).2, integral_lvl, integral_years hp, integral_years hp, err]
  have n1 : ¬ ((-1 : ℝ) = 3) := by norm_num
  have e : ∑ i, ∑ j, p i * p j = 1 := by simp only [← mul_sum, hs, mul_one]
  simp only [noise, n1, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, add_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    ← sum_mul, e, one_mul]
  ring

/-- **Equal moments, opposite answers.** Two kinds of cohorts with the same level law (mean 1, variance 3, third moment 6), two years of volume one, the same `φ₂, φ₃, φ₄` and the pool exactly right (`9/80`);
yearly costs are never negative and the `φₖ` satisfy what claim sizes always satisfy. In the first, half pooling costs over 30 % more than full pooling and the own variance alone 78 % more; in the second they
cost at least 31 % and 17 % less. So no condition in these moments, volumes and `W` decides every case, for `W = 1/2` or `W = 1`. -/
theorem same_moments_opposite_sign :
    ∃ (Q Q' : Measure (Fin 2 → Fin 3)) (_ : IsProbabilityMeasure Q) (_ : IsProbabilityMeasure Q') (ξ ξ' : Fin 2 → ℝ → (Fin 2 → Fin 3) → ℝ) (φ2 φ3 φ4 : ℝ),
      ProportionalNoise lvl (Kernel.const ℝ Q) ξ (fun _ => 1) 1 3 6 φ2 φ3 φ4 ∧ ProportionalNoise lvl (Kernel.const ℝ Q') ξ' (fun _ => 1) 1 3 6 φ2 φ3 φ4 ∧
      0 < φ2 ∧ φ2 ^ 2 ≤ φ3 ∧ φ2 * φ3 ≤ φ4 ∧
      (∀ᵐ θ ∂lvl, ∀ t b, 0 ≤ ratios ξ 1 (θ, b) t ∧ 0 ≤ ratios ξ' 1 (θ, b) t) ∧
      let pool := 1 * φ2 / ∑ _t : Fin 2, (1 : ℝ)
      let e := pullErr (lvl ⊗ₘ Kernel.const ℝ Q) 3 pool Prod.fst (fun x => volMean (fun _ => 1) (ratios ξ 1 x) - 1) (fun x => ownVarMean (fun _ => 1) (ratios ξ 1 x))
      let e' := pullErr (lvl ⊗ₘ Kernel.const ℝ Q') 3 pool Prod.fst (fun x => volMean (fun _ => 1) (ratios ξ' 1 x) - 1) (fun x => ownVarMean (fun _ => 1) (ratios ξ' 1 x))
      1.3 * e 0 < e (1 / 2) ∧ 1.78 * e 0 < e 1 ∧ e' (1 / 2) < 0.69 * e' 0 ∧ e' 1 < 0.83 * e' 0 := by
  set p : Fin 3 → ℝ := ![15 / 52, 120 / 169, 1 / 676] with hp
  set v : Fin 3 → ℝ := ![-7 / 5, 11 / 20, 9] with hv
  set p' : Fin 3 → ℝ := ![3 / 143, 12 / 13, 8 / 143] with hp'
  set v' : Fin 3 → ℝ := ![-4, -1 / 10, 63 / 20] with hv'
  have a : ∀ i, 0 ≤ p i := fun i => by fin_cases i <;> simp [hp] <;> norm_num
  have a' : ∀ i, 0 ≤ p' i := fun i => by fin_cases i <;> simp [hp'] <;> norm_num
  have s : ∑ i, p i = 1 := by simp [hp, Fin.sum_univ_three]; norm_num
  have s' : ∑ i, p' i = 1 := by simp [hp', Fin.sum_univ_three]; norm_num
  have := isProbabilityMeasure_draw a s
  have := isProbabilityMeasure_draw a' s'
  have : IsProbabilityMeasure (years p) := by unfold years; infer_instance
  have : IsProbabilityMeasure (years p') := by unfold years; infer_instance
  have pool : 1 * (9 / 40 : ℝ) / ∑ _t : Fin 2, (1 : ℝ) = 9 / 80 := by simp; norm_num
  refine ⟨years p, years p', inferInstance, inferInstance, noise v, noise v', 9 / 40, 81 / 800, 6759 / 3200, proportionalNoise_noise a ?_ ?_ ?_ ?_, proportionalNoise_noise a' ?_ ?_ ?_ ?_,
    by norm_num, by norm_num, by norm_num, ae_lvl ?_ ?_, ?_⟩
  rotate_left 8
  · intro t b
    have n1 : ¬ ((-1 : ℝ) = 3) := by norm_num
    simp [ratios, noise, n1]
  · intro t b
    have k : ∀ i, 0 ≤ 1 + 3 + v i := fun i => by fin_cases i <;> simp [hv] <;> norm_num
    have k' : ∀ i, 0 ≤ 1 + 3 + v' i := fun i => by fin_cases i <;> simp [hv'] <;> norm_num
    simp only [ratios, noise, ite_true]; exact ⟨k _, k' _⟩
  · intro q e e'
    have h : ∀ W, e W = err p v (9 / 80) W := fun W => by simp only [e, q, pool]; exact pullErr_noise a s _ _
    have h' : ∀ W, e' W = err p' v' (9 / 80) W := fun W => by simp only [e', q, pool]; exact pullErr_noise a' s' _ _
    simp only [h, h', err, zOf, hp, hv, hp', hv', Fin.sum_univ_three, Matrix.cons_val]
    norm_num
  all_goals simp only [hp, hv, hp', hv', Fin.sum_univ_three, Matrix.cons_val]; norm_num

end Credibility.NoiseMisstated.TwoWorlds
