import Credibility.Price.FittedTwo
import Credibility.Price.FittedEqual
import Credibility.Distribution.KFloorNormal
/-!
# Under normal noise: the fitted Bühlmann–Straub against the best rule (Finding 195) [E]

Levels and noise jointly normal, `σ̂²` independent of the own means.

* `two_regression`, `equal_regression`: the assumption of `two_fitted_le` and `equal_fitted_le` holds.
* `equal_normal_le`: equal volumes, one correlation `0 ≤ ρ ≤ 1`, `σ²` known: the portfolio's error with the random `τ̂²` is at most `3 + ρ` times the best
  rules', for every number of cohorts and every `τ² > 0`. Not sharp.
-/

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
open Credibility.SpreadPrice

namespace Credibility.FittedBest

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Levels and noise jointly normal, and the noise estimate `s` independent of both (as `σ̂²` is of the own means for normal claims). -/
structure Normal (P : Measure Ω) (L e : J → Ω → ℝ) (s : Ω → ℝ) : Prop where
  gauss : HasGaussianLaw (fun x => (fun j => L j x, fun j => e j x)) P
  indep : IndepFun (fun x => (fun j => L j x, fun j => e j x)) s P

/-! ### Uncorrelated linear forms are independent, also given `s` -/

lemma indepFun_prod_right [IsProbabilityMeasure P] {F G : Type*} [MeasurableSpace F] [MeasurableSpace G] {r : Ω → ℝ} {Z : Ω → F} {s : Ω → G}
    (mr : Measurable r) (mZ : Measurable Z) (ms : Measurable s) (h1 : IndepFun r Z P) (h2 : IndepFun (fun x => (r x, Z x)) s P) :
    IndepFun r (fun x => (Z x, s x)) P := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mr.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mZ.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) ms.aemeasurable).2 inferInstance
  rw [indepFun_iff_map_prod_eq_prod_map_map mr.aemeasurable (mZ.prodMk ms).aemeasurable]
  have e2 := (indepFun_iff_map_prod_eq_prod_map_map (mr.prodMk mZ).aemeasurable ms.aemeasurable).1 h2
  have e1 := (indepFun_iff_map_prod_eq_prod_map_map mr.aemeasurable mZ.aemeasurable).1 h1
  have hs : IndepFun Z s P := h2.comp measurable_snd measurable_id
  have e3 := (indepFun_iff_map_prod_eq_prod_map_map mZ.aemeasurable ms.aemeasurable).1 hs
  rw [e3, ← Measure.prodAssoc_prod, ← e1, ← e2, Measure.map_map MeasurableEquiv.prodAssoc.measurable ((mr.prodMk mZ).prodMk ms)]
  rfl

section Lin

variable [IsProbabilityMeasure P] {m τ2 : ℝ} {N : J → J → ℝ} {L e : J → Ω → ℝ} {s : Ω → ℝ}

lemma integral_lin (H : World P m τ2 N L e) (a b : J → ℝ) : ∫ x, World.lin m L e a b x ∂P = 0 := by
  have i1 : ∀ i, Integrable (fun x => a i * (L i x - m)) P := fun i =>
    (((H.memL i).integrable one_le_two).sub (integrable_const m)).const_mul _
  have i2 : ∀ i, Integrable (fun x => b i * e i x) P := fun i => ((H.meme i).integrable one_le_two).const_mul _
  simp only [World.lin]
  rw [integral_add (integrable_finsetSum _ fun i _ => i1 i) (integrable_finsetSum _ fun i _ => i2 i), integral_finsetSum _ fun i _ => i1 i,
    integral_finsetSum _ fun i _ => i2 i]
  have h1 : ∀ i, ∫ x, (L i x - m) ∂P = 0 := fun i => by
    rw [integral_sub ((H.memL i).integrable one_le_two) (integrable_const m), H.meanL]; simp
  simp [integral_const_mul, h1, H.meane]

lemma cov_lin (H : World P m τ2 N L e) (a b c d : J → ℝ) :
    cov[World.lin m L e a b, World.lin m L e c d; P] = ∫ x, World.lin m L e a b x * World.lin m L e c d x ∂P := by
  rw [covariance, integral_lin H, integral_lin H]; simp

/-- A family of linear forms is jointly normal with another one. -/
lemma gauss_lin (hG : HasGaussianLaw (fun x => (fun j => L j x, fun j => e j x)) P) {κ : Type*} [Fintype κ] (a b : J → ℝ) (c d : κ → J → ℝ) :
    HasGaussianLaw (fun x => (fun _ : Unit => World.lin m L e a b x, fun l => World.lin m L e (c l) (d l) x)) P := by
  let f : (J → ℝ) × (J → ℝ) →ₗ[ℝ] (Unit → ℝ) × (κ → ℝ) :=
    { toFun := fun z => (fun _ => a ⬝ᵥ z.1 + b ⬝ᵥ z.2, fun l => c l ⬝ᵥ z.1 + d l ⬝ᵥ z.2)
      map_add' := fun x y => by
        ext <;> simp [dotProduct_add] <;> ring
      map_smul' := fun r x => by
        ext <;> simp [dotProduct_smul] <;> ring }
  have h1 := hG.map_fun (LinearMap.toContinuousLinearMap f)
  have := h1.isProbabilityMeasure
  have ig := h1.isGaussian_map
  let k : (Unit → ℝ) × (κ → ℝ) := (fun _ => -(m * ∑ i, a i), fun l => -(m * ∑ i, c l i))
  have h2 : HasGaussianLaw (fun x => LinearMap.toContinuousLinearMap f (fun j => L j x, fun j => e j x) + k) P := by
    have mk : Measurable fun z : (Unit → ℝ) × (κ → ℝ) => z + k := by fun_prop
    refine ⟨mk.comp_aemeasurable h1.aemeasurable, ?_⟩
    have h3 := AEMeasurable.map_map_of_aemeasurable (μ := P) (g := fun z : (Unit → ℝ) × (κ → ℝ) => z + k) (by fun_prop) h1.aemeasurable
    rw [show (fun x => LinearMap.toContinuousLinearMap f (fun j => L j x, fun j => e j x) + k)
      = (fun z : (Unit → ℝ) × (κ → ℝ) => z + k) ∘ fun x => LinearMap.toContinuousLinearMap f (fun j => L j x, fun j => e j x) from rfl, ← h3]
    infer_instance
  convert h2 using 1
  funext x
  ext
  · simp [f, k, World.lin, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul]; ring
  · simp [f, k, World.lin, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul]; ring

/-- **Under normal noise** a linear form uncorrelated with others is independent of them and `s` together. -/
lemma indep_lin (H : World P m τ2 N L e) (hN : Normal P L e s) (ms : Measurable s) {κ : Type*} [Fintype κ] (a b : J → ℝ) (c d : κ → J → ℝ)
    (h0 : ∀ l, ∫ x, World.lin m L e a b x * World.lin m L e (c l) (d l) x ∂P = 0) :
    IndepFun (World.lin m L e a b) (fun x => (fun l => World.lin m L e (c l) (d l) x, s x)) P := by
  have h1 := (gauss_lin (m := m) hN.gauss a b c d).indepFun_of_covariance_eval (X := fun _ : Unit => World.lin m L e a b)
    (Y := fun l => World.lin m L e (c l) (d l)) (fun _ l => by rw [cov_lin H, h0 l])
  have h2 : IndepFun (World.lin m L e a b) (fun x l => World.lin m L e (c l) (d l) x) P :=
    h1.comp (φ := fun z : Unit → ℝ => z ()) (ψ := id) (measurable_pi_apply ()) measurable_id
  refine indepFun_prod_right (H.measurable_lin a b) (Measurable.of_eval fun l => H.measurable_lin _ _) ms h2 ?_
  let g : (J → ℝ) × (J → ℝ) → ℝ × (κ → ℝ) := fun z =>
    (∑ i, a i * (z.1 i - m) + ∑ i, b i * z.2 i, fun l => ∑ i, c l i * (z.1 i - m) + ∑ i, d l i * z.2 i)
  have mg : Measurable g := by fun_prop
  exact hN.indep.comp mg measurable_id

lemma condExp_lin (H : World P m τ2 N L e) {F : Type*} [MeasurableSpace F] {Z : Ω → F} (mZ : Measurable Z) (a b : J → ℝ)
    (h : IndepFun (World.lin m L e a b) Z P) : P[World.lin m L e a b | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
  have h1 := condExp_indep_eq (H.measurable_lin a b).comap_le mZ.comap_le (comap_measurable (World.lin m L e a b)).stronglyMeasurable h
  rw [integral_lin H] at h1
  exact h1

/-- **Under normal noise** the assumption of `two_fitted_le` holds. -/
theorem two_regression (H : World P m τ2 N L e) (hN : Normal P L e s) (ms : Measurable s) {i k : J} (hik : i ≠ k) (hU : (univ : Finset J) = {i, k})
    {a b c : ℝ} (ha : N i i = a) (hb : N k k = b) (hc : N i k = c) (hc' : N k i = c) (hM : a + b - 2 * c + 2 * τ2 ≠ 0) :
    P[fun x => e i x - (a - c) / (a + b - 2 * c + 2 * τ2) * (L i x + e i x - (L k x + e k x)) |
      MeasurableSpace.comap (fun x => (L i x + e i x - (L k x + e k x), s x)) inferInstance] =ᵐ[P] 0 := by
  set β := (a - c) / (a + b - 2 * c + 2 * τ2) with hβ
  let p : J → ℝ := fun j => (if j = i then 1 else 0) - if j = k then 1 else 0
  let q : J → ℝ := fun j => (if j = i then 1 else 0) - β * p j
  have eD : (fun x => L i x + e i x - (L k x + e k x)) = World.lin m L e p p := by
    funext x; simp only [World.lin, hU, sum_pair hik, p, ite_true, hik, hik.symm, ite_false]; ring
  have er : (fun x => e i x - β * (L i x + e i x - (L k x + e k x))) = World.lin m L e (fun j => -β * p j) q := by
    funext x; simp only [World.lin, hU, sum_pair hik, p, q, ite_true, hik, hik.symm, ite_false]; ring
  rw [er]
  have h0 : ∫ x, World.lin m L e (fun j => -β * p j) q x * World.lin m L e p p x ∂P = 0 := by
    rw [H.integral_lin_lin]
    simp only [hU, sum_pair hik, p, q, ite_true, hik, hik.symm, ite_false, ha, hb, hc, hc']
    have : β * (a + b - 2 * c + 2 * τ2) = a - c := by rw [hβ]; exact div_mul_cancel₀ _ hM
    linear_combination -this
  have h1 := indep_lin H hN ms (κ := Unit) (fun j => -β * p j) q (fun _ => p) (fun _ => p) fun _ => h0
  have h2 : IndepFun (World.lin m L e (fun j => -β * p j) q) (fun x => (World.lin m L e p p x, s x)) P :=
    h1.comp (φ := id) (ψ := fun z : (Unit → ℝ) × ℝ => (z.1 (), z.2)) measurable_id (by fun_prop)
  have := condExp_lin H ((H.measurable_lin p p).prodMk ms) _ _ h2
  simp only [← eD] at this
  exact this

omit [MeasurableSpace Ω] in
lemma dev_eq_lin [Nonempty J] (j : J) (x : Ω) : dev (fun i => L i x + e i x) j = World.lin m L e (devW j) (devW j) x := by
  have h1 : ∑ i, devW j i * (L i x - m) = ∑ i, devW j i * L i x := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_devW, zero_mul, sub_zero]
  simp only [World.lin, h1, ← sum_add_distrib, ← mul_add]; exact (sum_devW_mul j _).symm

/-- **Under normal noise** the assumption of `equal_fitted_le` holds. -/
theorem equal_regression [Nonempty J] {v ρ : ℝ} (H : World P m τ2 (equiNoise v ρ) L e) (hN : Normal P L e s) (ms : Measurable s)
    (hM : τ2 + v * (1 - ρ) ≠ 0) : Regression P (v * (1 - ρ) / (τ2 + v * (1 - ρ))) L e s := by
  intro j
  set β := v * (1 - ρ) / (τ2 + v * (1 - ρ)) with hβ
  have er : (fun x => dev (fun i => e i x) j - β * dev (fun i => L i x + e i x) j)
      = World.lin m L e (fun i => -β * devW j i) (fun i => (1 - β) * devW j i) := by
    funext x
    rw [dev_eq_lin (m := m), ← sum_devW_mul]
    simp only [World.lin, mul_assoc, ← mul_sum]; ring
  have eZ : (fun x => (dev (fun i => L i x + e i x), s x)) = fun x => (fun l => World.lin m L e (devW l) (devW l) x, s x) := by
    funext x; congr 1; funext l; exact dev_eq_lin l x
  rw [er, eZ]
  refine condExp_lin H ((Measurable.of_eval fun l => H.measurable_lin _ _).prodMk ms) _ _ (indep_lin H hN ms _ _ _ _ fun l => ?_)
  rw [H.integral_lin_lin, sum_equiNoise]
  simp only [mul_assoc, ← mul_sum, sum_devW_mul_devW, sum_devW]
  have : β * (τ2 + v * (1 - ρ)) = v * (1 - ρ) := by rw [hβ]; field_simp
  linear_combination (-devW l j) * this

/-! ### Fourth moments: the spread has `κ = 2` -/

lemma integral_gaussianReal_four (V : ℝ≥0) : ∫ x, x ^ 4 ∂gaussianReal 0 V = 3 * (V : ℝ) ^ 2 := by
  have h1 : gaussianReal 0 V = (gaussianReal 0 1).map (fun x => √(V : ℝ) * x) := by
    rw [gaussianReal_map_const_mul]; congr 1
    · simp
    · ext; simp
  have h2 : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; simpa using KPrice.integral_four_pdf
  rw [h1, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul, h2]
  have : √(V : ℝ) ^ 4 = (V : ℝ) ^ 2 := by
    rw [show √(V : ℝ) ^ 4 = (√(V : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt V.coe_nonneg]
  rw [this]; ring

/-- The law of a linear form. -/
lemma map_lin (H : World P m τ2 N L e) (hG : HasGaussianLaw (fun x => (fun j => L j x, fun j => e j x)) P) (a b : J → ℝ) :
    P.map (World.lin m L e a b) = gaussianReal 0 (∫ x, World.lin m L e a b x ^ 2 ∂P).toNNReal := by
  have h1 : HasGaussianLaw (World.lin m L e a b) P := (gauss_lin (m := m) hG a b (fun _ : Unit => a) (fun _ => b)).fst.eval ()
  rw [h1.map_eq_gaussianReal, integral_lin H, ← covariance_self (H.measurable_lin a b).aemeasurable, cov_lin H]
  simp only [sq]

lemma memLp_lin_four (H : World P m τ2 N L e) (hG : HasGaussianLaw (fun x => (fun j => L j x, fun j => e j x)) P) (a b : J → ℝ) :
    MemLp (World.lin m L e a b) 4 P := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := (∫ x, World.lin m L e a b x ^ 2 ∂P).toNNReal) 4 (by simp)
  rw [← map_lin H hG a b, memLp_map_measure_iff aestronglyMeasurable_id (H.measurable_lin a b).aemeasurable] at h
  exact h

lemma integral_lin_four (H : World P m τ2 N L e) (hG : HasGaussianLaw (fun x => (fun j => L j x, fun j => e j x)) P) (a b : J → ℝ) :
    ∫ x, World.lin m L e a b x ^ 4 ∂P = 3 * (∫ x, World.lin m L e a b x ^ 2 ∂P) ^ 2 := by
  have h := integral_gaussianReal_four (∫ x, World.lin m L e a b x ^ 2 ∂P).toNNReal
  rw [← map_lin H hG a b, integral_map (H.measurable_lin a b).aemeasurable (by fun_prop),
    Real.coe_toNNReal _ (integral_nonneg fun x => sq_nonneg _)] at h
  exact h

lemma integrable_four {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) : Integrable (fun x => f x ^ 2 * g x ^ 2) P := by
  have h : ∀ {f : Ω → ℝ}, MemLp f 4 P → MemLp (fun x => f x ^ 2) 2 P := fun {f} hf => by
    refine (memLp_two_iff_integrable_sq (f := fun x => f x ^ 2) (hf.aestronglyMeasurable.pow 2)).2 ?_
    have h1 : Integrable (fun x => ‖f x‖ ^ 4) P := MemLp.integrable_norm_pow (p := 4) (by exact_mod_cast hf) (by norm_num)
    refine h1.congr (.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs]
    rw [show |f x| ^ 4 = (|f x| ^ 2) ^ 2 by ring, sq_abs]
  exact (h hf).integrable_mul (h hg)

/-- `E a²b² = E a² E b² + 2(E ab)²` for two linear forms under normal noise (Isserlis), by polarization. -/
lemma integral_sq_mul_sq (H : World P m τ2 N L e) (hG : HasGaussianLaw (fun x => (fun j => L j x, fun j => e j x)) P) (a b c d : J → ℝ) :
    ∫ x, World.lin m L e a b x ^ 2 * World.lin m L e c d x ^ 2 ∂P
      = (∫ x, World.lin m L e a b x ^ 2 ∂P) * (∫ x, World.lin m L e c d x ^ 2 ∂P)
        + 2 * (∫ x, World.lin m L e a b x * World.lin m L e c d x ∂P) ^ 2 := by
  set f := World.lin m L e a b with hf
  set g := World.lin m L e c d with hg
  have e1 : ∀ x, World.lin m L e (a + c) (b + d) x = f x + g x := fun x => by
    simp only [hf, hg, World.lin, Pi.add_apply, add_mul, sum_add_distrib]; ring
  have e2 : ∀ x, World.lin m L e (a - c) (b - d) x = f x - g x := fun x => by
    simp only [hf, hg, World.lin, Pi.sub_apply, sub_mul, sum_sub_distrib]; ring
  have h1 := integral_lin_four H hG (a + c) (b + d)
  have h2 := integral_lin_four H hG (a - c) (b - d)
  have h3 := integral_lin_four H hG a b
  have h4 := integral_lin_four H hG c d
  simp only [e1, e2] at h1 h2
  rw [← hf] at h3
  rw [← hg] at h4
  have mf := memLp_lin_four H hG a b
  have mg := memLp_lin_four H hG c d
  have mf2 := H.memLp_lin a b
  have mg2 := H.memLp_lin c d
  have i1 : Integrable (fun x => f x ^ 2) P := mf2.integrable_sq
  have i2 : Integrable (fun x => g x ^ 2) P := mg2.integrable_sq
  have i3 : Integrable (fun x => f x * g x) P := mf2.integrable_mul mg2
  have i4 : Integrable (fun x => f x ^ 4) P := by simpa [← pow_add] using integrable_four mf mf
  have i5 : Integrable (fun x => g x ^ 4) P := by simpa [← pow_add] using integrable_four mg mg
  have i6 : Integrable (fun x => f x ^ 2 * g x ^ 2) P := integrable_four mf mg
  have j1 : Integrable (fun x => (f x + g x) ^ 4) P := by
    have := memLp_lin_four H hG (a + c) (b + d)
    simpa [← pow_add, e1] using integrable_four this this
  have j2 : Integrable (fun x => (f x - g x) ^ 4) P := by
    have := memLp_lin_four H hG (a - c) (b - d)
    simpa [← pow_add, e2] using integrable_four this this
  have q1 : ∫ x, (f x + g x) ^ 2 ∂P = ∫ x, f x ^ 2 ∂P + 2 * ∫ x, f x * g x ∂P + ∫ x, g x ^ 2 ∂P := by
    have : ∀ x, (f x + g x) ^ 2 = f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := fun x => by ring
    simp only [this]
    have k : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) P := i1.add (i3.const_mul 2)
    rw [integral_add k i2, integral_add i1 (i3.const_mul 2), integral_const_mul]
  have q2 : ∫ x, (f x - g x) ^ 2 ∂P = ∫ x, f x ^ 2 ∂P - 2 * ∫ x, f x * g x ∂P + ∫ x, g x ^ 2 ∂P := by
    have : ∀ x, (f x - g x) ^ 2 = f x ^ 2 - 2 * (f x * g x) + g x ^ 2 := fun x => by ring
    simp only [this]
    have k : Integrable (fun x => f x ^ 2 - 2 * (f x * g x)) P := i1.sub (i3.const_mul 2)
    rw [integral_add k i2, integral_sub i1 (i3.const_mul 2), integral_const_mul]
  have q3 : ∫ x, ((f x + g x) ^ 4 + (f x - g x) ^ 4) ∂P = ∫ x, (2 * f x ^ 4 + 12 * (f x ^ 2 * g x ^ 2) + 2 * g x ^ 4) ∂P :=
    integral_congr_ae (.of_forall fun x => by ring)
  have k : Integrable (fun x => 2 * f x ^ 4 + 12 * (f x ^ 2 * g x ^ 2)) P := (i4.const_mul 2).add (i6.const_mul 12)
  rw [integral_add j1 j2, integral_add k (i5.const_mul 2), integral_add (i4.const_mul 2) (i6.const_mul 12)] at q3
  simp only [integral_const_mul] at q3
  rw [h1, h2, h3, h4, q1, q2] at q3
  linear_combination -q3 / 12

/-- **Any number of cohorts of equal volume, one common correlation `0 ≤ ρ ≤ 1`, normal noise: Bühlmann–Straub with its own random `τ̂²` has at
most `3 + ρ` times the error of the best rules**, for the portfolio, for every `τ² > 0`. Noise variance known. -/
theorem equal_normal_le [Nonempty J] {v ρ σ2 W : ℝ} (hJ : 2 ≤ Fintype.card J) (H : World P m τ2 (equiNoise v ρ) L e)
    (hG : HasGaussianLaw (fun x => (fun j => L j x, fun j => e j x)) P) (hW : 0 < W) (hσ : 0 < σ2) (hv : v = σ2 / W) (hτ : 0 < τ2)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {d : J → J → ℝ} (hd : ∀ j, ∑ i, d j i = 1) :
    ∑ j, ∫ x, (fitted (fun _ => W) σ2 (fun i => L i x + e i x) j - L j x) ^ 2 ∂P
      ≤ (3 + ρ) * ∑ j, ∫ x, (∑ i, d j i * (L i x + e i x) - L j x) ^ 2 ∂P := by
  have hv0 : 0 < v := hv ▸ div_pos hσ hW
  have hM : 0 < τ2 + v * (1 - ρ) := by have := mul_nonneg hv0.le (by linarith : 0 ≤ 1 - ρ); linarith
  have hN : Normal P L e fun _ => σ2 := ⟨hG, indepFun_const_right _ σ2⟩
  have hreg := equal_regression H hN measurable_const hM.ne'
  have ii : ∀ i j, Integrable (fun x => World.lin m L e (devW i) (devW i) x ^ 2 * World.lin m L e (devW j) (devW j) x ^ 2) P := fun i j =>
    integrable_four (memLp_lin_four H hG _ _) (memLp_lin_four H hG _ _)
  have eq : ∀ x, (∑ i, dev (fun i => L i x + e i x) i ^ 2) ^ 2
      = ∑ i, ∑ j, World.lin m L e (devW i) (devW i) x ^ 2 * World.lin m L e (devW j) (devW j) x ^ 2 := fun x => by
    simp only [dev_eq_lin (m := m)]; rw [sq, sum_mul_sum]
  have hc : ∀ i j, ∫ x, World.lin m L e (devW i) (devW i) x * World.lin m L e (devW j) (devW j) x ∂P = (τ2 + v * (1 - ρ)) * devW j i := fun i j => by
    rw [H.integral_lin_lin, sum_equiNoise, sum_devW_mul_devW, sum_devW]; ring
  have hs : ∀ i, ∫ x, World.lin m L e (devW i) (devW i) x ^ 2 ∂P = (τ2 + v * (1 - ρ)) * devW i i := fun i => by simp only [sq]; exact hc i i
  have hn : ∑ i : J, devW i i = (Fintype.card J : ℝ) - 1 := by
    have : (Fintype.card J : ℝ) ≠ 0 := by positivity
    simp only [devW, ite_true, sum_const, card_univ, nsmul_eq_mul]; field_simp
  have key := equal_fitted_le_kurtosis hJ H hW hσ hv hτ hρ hρ1 (κ := 2) two_pos
    (by simp only [eq]; exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j)
    (by
      simp only [eq]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j]
      have : ∀ i, ∫ x, ∑ j, World.lin m L e (devW i) (devW i) x ^ 2 * World.lin m L e (devW j) (devW j) x ^ 2 ∂P
          = (τ2 + v * (1 - ρ)) ^ 2 * (devW i i * ((Fintype.card J : ℝ) - 1) + 2 * devW i i) := fun i => by
        rw [integral_finsetSum _ fun j _ => ii i j]
        have h1 : ∀ j, ∫ x, World.lin m L e (devW i) (devW i) x ^ 2 * World.lin m L e (devW j) (devW j) x ^ 2 ∂P
            = (τ2 + v * (1 - ρ)) ^ 2 * (devW i i * devW j j) + 2 * (τ2 + v * (1 - ρ)) ^ 2 * (devW i j * devW i j) := fun j => by
          have hsym : devW j i = devW i j := by simp only [devW, eq_comm]
          rw [integral_sq_mul_sq H hG, hs, hs, hc, hsym]; ring
        simp only [h1, sum_add_distrib, ← mul_sum, hn, sum_devW_mul_devW]; ring
      rw [sum_congr rfl fun i _ => this i]
      simp only [← mul_sum, sum_add_distrib, ← sum_mul, hn]
      apply le_of_eq; ring)
    hreg hd
  calc _ ≤ _ := key
    _ = _ := by norm_num

end Lin

end Credibility.FittedBest
