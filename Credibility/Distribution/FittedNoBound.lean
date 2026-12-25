import Credibility.Distribution.FittedBestNormal
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
/-!
# Under normal noise: where the fitted Bühlmann–Straub has no bound against the best rule (Finding 195) [E]

* `two_normal_ge`, `no_bound_unequal`: two independent cohorts, `σ²` known. The small cohort's error with the random `τ̂²` is at least
  `1 + 0.078·v₁/(v₂ + 2τ²)` times that of some fixed weights, so no constant works for all volumes.
* `uncut_not_integrable`: if `τ̂²` is not cut at zero, two cohorts have infinite mean squared error, whatever the noise covariance.
-/

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
open Credibility.SpreadPrice

namespace Credibility.FittedBest

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `P(Z² ≥ 2)` for a standard normal `Z`, about 0.157. -/
noncomputable def tail2 : ℝ := (gaussianReal 0 1).real {z | 2 ≤ z ^ 2}

lemma tail2_pos : 0 < tail2 := by
  have h1 : (gaussianReal 0 1) (Set.Ioi 2) ≠ 0 := fun h => by
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    simp at this
  have h2 : (gaussianReal 0 1).real (Set.Ioi 2) ≤ tail2 := measureReal_mono fun z hz => by
    have : (2 : ℝ) < z := hz
    change 2 ≤ z ^ 2
    nlinarith
  exact (ENNReal.toReal_pos h1 (measure_ne_top _ _)).trans_le h2

section Two

variable [IsProbabilityMeasure P] {m τ2 a b σ2 : ℝ} {N : J → J → ℝ} {L e : J → Ω → ℝ} {w : J → ℝ} {i k : J}

/-- **Two independent cohorts, normal noise, known `σ²`, any volumes and any `τ² > 0`**: some fixed weights beat Bühlmann–Straub with its own random `τ̂²` by
the factor `1 + 0.078·v₁/(v₂ + 2τ²)` at least, for cohort 1. -/
theorem two_normal_ge (H : World P m τ2 N L e) (hG : HasGaussianLaw (fun x => (fun j => L j x, fun j => e j x)) P) (hik : i ≠ k)
    (hU : (univ : Finset J) = {i, k}) (hw : ∀ j, 0 < w j) (hσ : 0 < σ2) (hτ : 0 < τ2) (ha : N i i = σ2 / w i) (hb : N k k = σ2 / w k)
    (hc : N i k = 0) (hc' : N k i = 0) :
    ∃ d : J → ℝ, ∑ j, d j = 1 ∧ 0 < ∫ x, (∑ j, d j * (L j x + e j x) - L i x) ^ 2 ∂P ∧
      (1 + tail2 / 2 * (σ2 / w i / (σ2 / w k + 2 * τ2))) * ∫ x, (∑ j, d j * (L j x + e j x) - L i x) ^ 2 ∂P
        ≤ ∫ x, (fitted w σ2 (fun j => L j x + e j x) i - L i x) ^ 2 ∂P := by
  have a0 : 0 < σ2 / w i := div_pos hσ (hw i)
  have b0 : 0 < σ2 / w k := div_pos hσ (hw k)
  set a := σ2 / w i with had
  set b := σ2 / w k with hbd
  have hM : 0 < a + b - 2 * 0 + 2 * τ2 := by linarith
  have hreg := two_regression H (s := fun _ => σ2) ⟨hG, indepFun_const_right _ σ2⟩ measurable_const hik hU ha hb hc hc' hM.ne'
  simp only [mul_zero, sub_zero] at hreg hM
  set M := a + b + 2 * τ2 with hMd
  set β := a / M with hβ
  set D : Ω → ℝ := fun x => L i x + e i x - (L k x + e k x) with hD
  let p : J → ℝ := fun j => (if j = i then 1 else 0) - if j = k then 1 else 0
  let d : J → ℝ := fun j => if j = i then 1 - β else β
  have hd : ∑ j, d j = 1 := by simp [hU, sum_pair hik, d, hik.symm]
  have eD : D = World.lin m L e p p := by
    funext x; simp only [World.lin, hU, sum_pair hik, p, hD, ite_true, hik, hik.symm, ite_false]; ring
  have mD : MemLp D 2 P := eD ▸ H.memLp_lin p p
  have measD : Measurable D := eD ▸ H.measurable_lin p p
  have hDM : ∫ x, D x ^ 2 ∂P = M := by
    simp only [eD, sq]; rw [H.integral_lin_lin]
    simp only [hU, sum_pair hik, p, ite_true, hik, hik.symm, ite_false, ha, hb, hc, hc']; ring
  have er : ∀ x, ∑ j, d j * (L j x + e j x) - L i x = e i x - β * D x := fun x => by
    simp only [hU, sum_pair hik, d, ite_true, hik.symm, ite_false, hD]; ring
  have hR : ∫ x, (e i x - β * D x) ^ 2 ∂P = a * (b + 2 * τ2) / M := by
    have h := H.integral_rule hd i
    simp only [er] at h
    rw [h]
    simp only [hU, sum_pair hik, d, ite_true, hik.symm, ite_false, ha, hb, hc, hc', hβ]
    field_simp; rw [hMd]; ring
  refine ⟨d, hd, ?_, ?_⟩
  · simp only [er]; rw [hR]; positivity
  simp only [er]
  let ψ : Ω → ℝ := fun x => β - a / max (D x ^ 2) (a + b)
  have ef : ∀ x, fitted w σ2 (fun j => L j x + e j x) i - L i x = (e i x - β * D x) + ψ x * D x := fun x => by
    rw [fitted_two hik hU hw hσ.le, ← had, ← hbd]; simp only [ψ, hD]; ring
  have mψ : Measurable ψ := by fun_prop
  have bψ : ∀ x, ‖ψ x‖ ≤ β + a / (a + b) := fun x => by
    have h1 : 0 < max (D x ^ 2) (a + b) := lt_max_of_lt_right (by positivity)
    have h2 : a / max (D x ^ 2) (a + b) ≤ a / (a + b) := div_le_div_of_nonneg_left a0.le (by positivity) (le_max_right _ _)
    have h3 : 0 ≤ a / max (D x ^ 2) (a + b) := by positivity
    have h4 : 0 ≤ β := by positivity
    rw [Real.norm_eq_abs, abs_le]; constructor <;> simp only [ψ] <;> linarith
  have mr : MemLp (fun x => e i x - β * D x) 2 P := (H.meme i).sub (mD.const_mul β)
  have mψD : MemLp (fun x => ψ x * D x) 2 P := (mD.const_mul (β + a / (a + b))).of_le (mψ.mul measD).aestronglyMeasurable (.of_forall fun x => by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((bψ x).trans (le_abs_self _)) (norm_nonneg _))
  have hX : ∫ x, (e i x - β * D x) * (ψ x * D x) ∂P = 0 := by
    let h : ℝ × ℝ → ℝ := fun z => (β - a / max (z.1 ^ 2) (a + b)) * z.1
    have h0 := integral_comp_mul_eq_zero (measD.prodMk (measurable_const (a := σ2))) hreg (mr.integrable one_le_two) (h := h) (by fun_prop)
      ((mr.integrable_mul mψD).congr (.of_forall fun x => mul_comm _ _))
    rw [← h0]; exact integral_congr_ae (.of_forall fun x => mul_comm _ _)
  have e1 : ∫ x, (fitted w σ2 (fun j => L j x + e j x) i - L i x) ^ 2 ∂P = a * (b + 2 * τ2) / M + ∫ x, (ψ x * D x) ^ 2 ∂P := by
    have : ∀ x, (fitted w σ2 (fun j => L j x + e j x) i - L i x) ^ 2
        = (e i x - β * D x) ^ 2 + 2 * ((e i x - β * D x) * (ψ x * D x)) + (ψ x * D x) ^ 2 := fun x => by rw [ef]; ring
    simp only [this]
    have k0 : Integrable (fun x => (e i x - β * D x) * (ψ x * D x)) P := mr.integrable_mul mψD
    have k1 : Integrable (fun x => (e i x - β * D x) ^ 2 + 2 * ((e i x - β * D x) * (ψ x * D x))) P :=
      mr.integrable_sq.add (k0.const_mul 2)
    rw [integral_add k1 mψD.integrable_sq, integral_add mr.integrable_sq (k0.const_mul 2), integral_const_mul, hX, hR]
    ring
  -- where `D² ≥ 2M` the fitted factor is at most half the best one
  have mS : MeasurableSet {x | 2 * M ≤ D x ^ 2} := measurableSet_le measurable_const (measD.pow_const 2)
  have hP : P.real {x | 2 * M ≤ D x ^ 2} = tail2 := by
    have hmap : P.map D = gaussianReal 0 M.toNNReal := by
      have := map_lin H hG p p
      rw [← eD, hDM] at this; exact this
    have h1 : gaussianReal 0 M.toNNReal = (gaussianReal 0 1).map (fun x => √M * x) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · simp
      · ext; simp [Real.sq_sqrt hM.le, hM.le]
    have h2 : P {x | 2 * M ≤ D x ^ 2} = (gaussianReal 0 1) {z | 2 ≤ z ^ 2} := by
      have m1 : MeasurableSet {z : ℝ | 2 * M ≤ z ^ 2} := measurableSet_le measurable_const (by fun_prop)
      calc _ = P.map D {z | 2 * M ≤ z ^ 2} := (Measure.map_apply measD m1).symm
        _ = _ := by
          rw [hmap, h1, Measure.map_apply (by fun_prop) m1]
          congr 1; ext z
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_pow, Real.sq_sqrt hM.le]
          rw [mul_comm M, mul_le_mul_iff_of_pos_right hM]
    rw [measureReal_def, h2]; rfl
  have hge : a ^ 2 / (2 * M) * tail2 ≤ ∫ x, (ψ x * D x) ^ 2 ∂P := by
    have h1 : ∀ x, {x | 2 * M ≤ D x ^ 2}.indicator (fun _ => a ^ 2 / (2 * M)) x ≤ (ψ x * D x) ^ 2 := fun x => by
      by_cases hx : 2 * M ≤ D x ^ 2
      · rw [Set.indicator_of_mem (by exact hx)]
        have h2 : a / max (D x ^ 2) (a + b) ≤ β / 2 := by
          have h3 : M * 2 ≤ max (D x ^ 2) (a + b) := le_trans (by linarith) (le_max_left _ _)
          have h4 : β / 2 = a / (M * 2) := by rw [hβ]; field_simp
          rw [h4]
          exact div_le_div_of_nonneg_left a0.le (by positivity) h3
        have h3 : (β / 2) ^ 2 ≤ ψ x ^ 2 := pow_le_pow_left₀ (by positivity) (by simp only [ψ]; linarith) 2
        calc a ^ 2 / (2 * M) = (β / 2) ^ 2 * (2 * M) := by rw [hβ]; field_simp
          _ ≤ ψ x ^ 2 * D x ^ 2 := mul_le_mul h3 hx (by positivity) (sq_nonneg _)
          _ = _ := by ring
      · rw [Set.indicator_of_notMem (by exact hx)]; exact sq_nonneg _
    have h2 := integral_mono ((integrable_const (a ^ 2 / (2 * M))).indicator mS) mψD.integrable_sq h1
    rw [integral_indicator_const _ mS, hP, smul_eq_mul, mul_comm] at h2
    exact h2
  rw [e1, hR]
  refine le_trans (le_of_eq ?_) (add_le_add_right hge _)
  have : b + 2 * τ2 ≠ 0 := by positivity
  field_simp

end Two

/-! ### Normal worlds exist -/

/-- Independent normal levels and noise with given variances. -/
noncomputable def stdWorld (τ2 : ℝ) (v : J → ℝ) : Measure (J ⊕ J → ℝ) :=
  Measure.pi fun l => gaussianReal 0 (Sum.elim (fun _ => τ2) v l).toNNReal

instance (τ2 : ℝ) (v : J → ℝ) : IsProbabilityMeasure (stdWorld τ2 v) := by unfold stdWorld; infer_instance

lemma stdWorld_spec {τ2 : ℝ} {v : J → ℝ} (hτ : 0 ≤ τ2) (hv : ∀ j, 0 ≤ v j) :
    World (stdWorld τ2 v) 0 τ2 (fun i j => if i = j then v i else 0) (fun j x => x (.inl j)) (fun j x => x (.inr j))
      ∧ HasGaussianLaw (fun x : J ⊕ J → ℝ => (fun j => x (.inl j), fun j => x (.inr j))) (stdWorld τ2 v) := by
  set V : J ⊕ J → ℝ := Sum.elim (fun _ => τ2) v with hV
  have V0 : ∀ l, 0 ≤ V l := by rintro (l | l) <;> simp [hV, hτ, hv]
  have hmp : ∀ l, MeasurePreserving (fun x : J ⊕ J → ℝ => x l) (stdWorld τ2 v) (gaussianReal 0 (V l).toNNReal) := fun l =>
    measurePreserving_eval (fun l => gaussianReal 0 (V l).toNNReal) l
  have hmem : ∀ l, MemLp (fun x : J ⊕ J → ℝ => x l) 2 (stdWorld τ2 v) := fun l =>
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (hmp l)
  have h1 : ∀ l, ∫ x, x l ∂stdWorld τ2 v = 0 := fun l => by
    have := integral_map (μ := stdWorld τ2 v) (φ := fun x => x l) (f := id) (measurable_pi_apply l).aemeasurable aestronglyMeasurable_id
    rw [(hmp l).map_eq] at this
    simpa [integral_id_gaussianReal] using this.symm
  have hind : iIndepFun (fun l (x : J ⊕ J → ℝ) => x l) (stdWorld τ2 v) :=
    iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have h2 : ∀ l l', ∫ x, x l * x l' ∂stdWorld τ2 v = if l = l' then V l else 0 := fun l l' => by
    split_ifs with h
    · subst h
      have hv := variance_id_gaussianReal (μ := 0) (v := (V l).toNNReal)
      rw [variance_eq_integral measurable_id.aemeasurable] at hv
      simp only [id, integral_id_gaussianReal, sub_zero] at hv
      have h3 := integral_map (μ := stdWorld τ2 v) (φ := fun x => x l) (f := fun z : ℝ => z ^ 2) (measurable_pi_apply l).aemeasurable (by fun_prop)
      rw [(hmp l).map_eq, hv, Real.coe_toNNReal _ (V0 l)] at h3
      rw [h3]; exact integral_congr_ae (.of_forall fun x => (sq _).symm)
    · have h3 := (hind.indepFun h).integral_mul_eq_mul_integral (hmem l).aestronglyMeasurable (hmem l').aestronglyMeasurable
      simp only [h1, mul_zero] at h3
      exact h3
  refine ⟨⟨fun j => measurable_pi_apply _, fun j => measurable_pi_apply _, fun j => hmem _, fun j => hmem _, fun j => h1 _, fun j => h1 _,
    fun i j => ?_, fun i j => ?_, fun i j => ?_⟩, ?_⟩
  · simp only [sub_zero, h2, Sum.inl.injEq]; rfl
  · simp only [h2, Sum.inr.injEq]; rfl
  · simp only [sub_zero, h2]; simp
  · have h3 : HasGaussianLaw (fun x : J ⊕ J → ℝ => fun l => x l) (stdWorld τ2 v) :=
      hind.hasGaussianLaw fun l => (hmp l).hasLaw.hasGaussianLaw
    let f : (J ⊕ J → ℝ) →ₗ[ℝ] (J → ℝ) × (J → ℝ) :=
      { toFun := fun x => (fun j => x (.inl j), fun j => x (.inr j)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact h3.map_fun (LinearMap.toContinuousLinearMap f)

/-- **No bound against the best rule when the volumes are very unequal**, even for independent cohorts, normal claims and known `σ²`: whatever `τ² > 0`, `σ²`
and the volume `w₂` of the other cohort, for every `B` there is a volume `w₁` for which cohort 1's error with the fitted `τ̂²` is more than `B` times that of
some fixed weights. -/
theorem no_bound_unequal {τ2 σ2 w2 : ℝ} (hτ : 0 < τ2) (hσ : 0 < σ2) (hw2 : 0 < w2) (B : ℝ) :
    ∃ w1 : ℝ, 0 < w1 ∧
      let w : Fin 2 → ℝ := ![w1, w2]
      let P := stdWorld τ2 fun j => σ2 / w j
      World P 0 τ2 (fun i j => if i = j then σ2 / w i else 0) (fun j x => x (.inl j)) (fun j x => x (.inr j)) ∧
      HasGaussianLaw (fun x : Fin 2 ⊕ Fin 2 → ℝ => (fun j => x (.inl j), fun j => x (.inr j))) P ∧
      ∃ d : Fin 2 → ℝ, ∑ j, d j = 1 ∧
        B * ∫ x, (∑ j, d j * (x (.inl j) + x (.inr j)) - x (.inl 0)) ^ 2 ∂P
          < ∫ x, (fitted w σ2 (fun j => x (.inl j) + x (.inr j)) 0 - x (.inl 0)) ^ 2 ∂P := by
  have hT := tail2_pos
  have hb : 0 < σ2 / w2 + 2 * τ2 := by positivity
  set A := 2 * (σ2 / w2 + 2 * τ2) * (|B| + 1) / tail2 with hA
  have A0 : 0 < A := by positivity
  refine ⟨σ2 / A, by positivity, ?_⟩
  intro w P
  have hw : ∀ j, 0 < w j := by intro j; fin_cases j <;> simp [w] <;> positivity
  obtain ⟨H, hG⟩ := stdWorld_spec (J := Fin 2) (v := fun j => σ2 / w j) hτ.le fun j => (div_pos hσ (hw j)).le
  refine ⟨H, hG, ?_⟩
  obtain ⟨d, hd, hpos, hge⟩ := two_normal_ge (i := (0 : Fin 2)) (k := 1) H hG (by decide) (by decide) hw hσ hτ (by simp) (by simp) (by simp) (by simp)
  refine ⟨d, hd, lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ hpos) hge⟩
  have e0 : σ2 / w 0 = A := by simp only [w, Matrix.cons_val_zero]; field_simp
  have e1 : w 1 = w2 := rfl
  have e2 : tail2 / 2 * (σ2 / w 0 / (σ2 / w 1 + 2 * τ2)) = |B| + 1 := by rw [e0, e1, hA]; field_simp
  rw [e2]; linarith [le_abs_self B]

/-! ### Without the cut at zero the error is infinite -/

/-- Eq. (13) as printed, not cut at zero. -/
noncomputable def rawTau (w : J → ℝ) (s : ℝ) (y : J → ℝ) : ℝ :=
  (∑ j, w j * (y j - wAvg w y) ^ 2 - (Fintype.card J - 1) * s) / (∑ j, w j - (∑ j, w j ^ 2) / ∑ j, w j)

/-- Two cohorts, `τ̂²` not cut: the rate moves cohort `i` by `v̂ᵢ/D`, which is large when the two means happen to be close. -/
lemma rate_uncut {i k : J} (hik : i ≠ k) (hU : (univ : Finset J) = {i, k}) {w : J → ℝ} (hw : ∀ j, 0 < w j) {s : ℝ} (y : J → ℝ)
    (h0 : (y i - y k) ^ 2 ≠ 0) (h1 : (y i - y k) ^ 2 ≠ s / w i + s / w k) (h2 : (y i - y k) ^ 2 ≠ s / w k - s / w i)
    (h3 : (y i - y k) ^ 2 ≠ s / w i - s / w k) :
    rateAt w y s (rawTau w s y) i = y i - s / w i / (y i - y k) := by
  have hc : (Fintype.card J : ℝ) = 2 := by rw [← card_univ, hU, card_pair hik]; norm_num
  have a0 := hw i
  have b0 := hw k
  set a := w i with ha
  set b := w k with hb
  set D := y i - y k with hD
  have hyk : y k = y i - D := by rw [hD]; ring
  have hD0 : D ≠ 0 := fun h => h0 (by rw [h]; ring)
  have hab : a + b ≠ 0 := by positivity
  have hτ : rawTau w s y = (D ^ 2 - (s / a + s / b)) / 2 := by
    rw [rawTau, hc]
    simp only [wAvg, hU, sum_pair hik, ← ha, ← hb, hyk]
    have h1 : a + b - (a ^ 2 + b ^ 2) / (a + b) = 2 * (a * b) / (a + b) := by field_simp; ring
    rw [h1]; field_simp; ring
  rw [hτ]
  obtain ⟨t, ht⟩ : ∃ t, t = (D ^ 2 - (s / a + s / b)) / 2 := ⟨_, rfl⟩
  rw [← ht]
  have hD2 : D ^ 2 = 2 * t + s / a + s / b := by rw [ht]; ring
  have t0 : t ≠ 0 := fun h => h1 (by rw [hD2, h]; ring)
  have q1 : a * t + s ≠ 0 := fun h => h2 (by rw [hD2]; field_simp; linear_combination (2 * b) * h)
  have q2 : b * t + s ≠ 0 := fun h => h3 (by rw [hD2]; field_simp; linear_combination (2 * a) * h)
  have q3 : a * (b * t + s) + b * (a * t + s) ≠ 0 := fun h => h0 (by
    rw [hD2]; field_simp; linear_combination h)
  have e2 : a * (b * t + s) + b * (a * t + s) = a * b * D ^ 2 := by rw [hD2]; field_simp; ring
  simp only [rateAt, t0, ite_false, wAvg, hU, sum_pair hik, ← ha, ← hb, hyk]
  obtain ⟨p, hp⟩ : ∃ p, p = a * t + s := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = b * t + s := ⟨_, rfl⟩
  rw [← hp] at q1 e2 ⊢
  rw [← hq] at q2 e2 ⊢
  have e : a * t / p + b * t / q = t * (a * b * D ^ 2) / (p * q) := by rw [← e2]; field_simp
  have e3 : (a * t / p * y i + b * t / q * (y i - D)) = (a * t / p + b * t / q) * y i - b * t / q * D := by ring
  have e4 : b * t / q * D / (t * (a * b * D ^ 2) / (p * q)) = p / (a * D) := by field_simp
  have e5 : a * t / p = 1 - s / p := by rw [eq_sub_iff_add_eq, ← add_div, ← hp, div_self q1]
  have e6 : t * (a * b * D ^ 2) / (p * q) ≠ 0 := by positivity
  rw [e3, e, sub_div, mul_div_cancel_left₀ _ e6, e4, e5]
  field_simp
  ring

lemma not_integrable_inv_sq {V : ℝ≥0} (hV : V ≠ 0) : ¬ Integrable (fun x : ℝ => (1 / x) ^ 2) (gaussianReal 0 V) := by
  intro h
  rw [gaussianReal_of_var_ne_zero _ hV, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 V)
    (.of_forall fun x => gaussianPDF_lt_top)] at h
  simp only [toReal_gaussianPDF, smul_eq_mul] at h
  set c := gaussianPDFReal 0 V 1 with hc
  have c0 : 0 < c := gaussianPDFReal_pos 0 V 1 hV
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioo 0 1) := by
    refine Integrable.mono' ((h.integrableOn (s := Set.Ioo 0 1)).const_mul c⁻¹) (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun x hx => ?_)
    have x0 : 0 < x := hx.1
    have e : x ^ (-2 : ℝ) = (1 / x) ^ 2 := by rw [Real.rpow_neg x0.le]; norm_num
    have hle : c ≤ gaussianPDFReal 0 V x := by
      rw [hc]; simp only [gaussianPDFReal, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ x0.le hx.2.le 2) (by positivity)
    rw [e, Real.norm_of_nonneg (by positivity), ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [← div_eq_inv_mul, one_le_div c0]; exact hle
  exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h1) (by norm_num)

/-- A finite-variance error less `a/D`, `D` normal: not square integrable. -/
lemma not_integrable_sub_inv {f D : Ω → ℝ} {V : ℝ≥0} {a : ℝ} (hf : MemLp f 2 P) (measD : Measurable D) (hV : V ≠ 0)
    (hmap : P.map D = gaussianReal 0 V) (ha : a ≠ 0) : ¬ Integrable (fun x => (f x - a / D x) ^ 2) P := by
  intro h1
  have hm : AEStronglyMeasurable (fun x => f x - a / D x) P :=
    hf.aestronglyMeasurable.sub ((measurable_const (a := a)).div measD).aestronglyMeasurable
  have h2 : MemLp (fun x => f x - a / D x) 2 P := (memLp_two_iff_integrable_sq hm).2 h1
  have h3 : MemLp (fun x => 1 / D x) 2 P := by
    have h4 : MemLp (fun x => a⁻¹ * (f x - (f x - a / D x))) 2 P := (hf.sub h2).const_mul a⁻¹
    have h5 : (fun x => 1 / D x) = fun x => a⁻¹ * (f x - (f x - a / D x)) := by
      funext x
      rw [sub_sub_cancel, ← mul_div_assoc, inv_mul_cancel₀ ha]
    rw [h5]; exact h4
  have h4 : Integrable (fun z : ℝ => (1 / z) ^ 2) (P.map D) :=
    (integrable_map_measure (by fun_prop) measD.aemeasurable).2 h3.integrable_sq
  rw [hmap] at h4
  exact not_integrable_inv_sq hV h4

/-- **`τ̂²` not cut at zero, two cohorts, normal claims, any correlation: the mean squared error is infinite** (the squared error is not integrable). -/
theorem uncut_not_integrable [IsProbabilityMeasure P] {m τ2 σ2 : ℝ} {N : J → J → ℝ} {L e : J → Ω → ℝ} {w : J → ℝ} {i k : J}
    (H : World P m τ2 N L e) (hG : HasGaussianLaw (fun x => (fun j => L j x, fun j => e j x)) P) (hik : i ≠ k)
    (hU : (univ : Finset J) = {i, k}) (hw : ∀ j, 0 < w j) (hσ : 0 < σ2) (hM : 0 < N i i + N k k - N i k - N k i + 2 * τ2) :
    ¬ Integrable (fun x => (rateAt w (fun j => L j x + e j x) σ2 (rawTau w σ2 fun j => L j x + e j x) i - L i x) ^ 2) P := by
  intro h
  set D : Ω → ℝ := fun x => L i x + e i x - (L k x + e k x) with hD
  let p : J → ℝ := fun j => (if j = i then 1 else 0) - if j = k then 1 else 0
  have eD : D = World.lin m L e p p := by
    funext x; simp only [World.lin, hU, sum_pair hik, p, hD, ite_true, hik, hik.symm, ite_false]; ring
  have measD : Measurable D := eD ▸ H.measurable_lin p p
  set M := N i i + N k k - N i k - N k i + 2 * τ2 with hMd
  have hDM : ∫ x, D x ^ 2 ∂P = M := by
    simp only [eD, sq]; rw [H.integral_lin_lin]
    simp only [hU, sum_pair hik, p, ite_true, hik, hik.symm, ite_false]; ring
  have hmap : P.map D = gaussianReal 0 M.toNNReal := by
    have := map_lin H hG p p
    rw [← eD, hDM] at this; exact this
  have hV : M.toNNReal ≠ 0 := by simpa using hM
  have := nullSingletonClass_gaussianReal (μ := 0) hV
  have hne : ∀ c : ℝ, ∀ᵐ x ∂P, D x ^ 2 ≠ c := fun c => by
    have hf : ({z : ℝ | z ^ 2 = c}).Finite := by
      refine (Set.toFinite {√c, -√c}).subset fun z hz => ?_
      have hz' : z ^ 2 = c := hz
      have : √c = |z| := by rw [← hz', Real.sqrt_sq_eq_abs]
      rcases abs_choice z with h | h <;> simp [this, h]
    have h0 : P.map D {z : ℝ | z ^ 2 = c} = 0 := by rw [hmap]; exact hf.measure_zero _
    rw [Measure.map_apply measD hf.measurableSet] at h0
    exact measure_eq_zero_iff_ae_notMem.1 h0
  set a := σ2 / w i with ha
  have a0 : 0 < a := div_pos hσ (hw i)
  have h1 : Integrable (fun x => (e i x - a / D x) ^ 2) P := by
    refine h.congr ?_
    filter_upwards [hne 0, hne (σ2 / w i + σ2 / w k), hne (σ2 / w k - σ2 / w i), hne (σ2 / w i - σ2 / w k)] with x x0 x1 x2 x3
    have hr := rate_uncut hik hU hw (s := σ2) (fun j => L j x + e j x) x0 x1 x2 x3
    change rateAt w (fun j => L j x + e j x) σ2 (rawTau w σ2 fun j => L j x + e j x) i = L i x + e i x - a / D x at hr
    rw [hr]; ring
  exact not_integrable_sub_inv (H.meme i) measD hV hmap a0.ne' h1

end Credibility.FittedBest
