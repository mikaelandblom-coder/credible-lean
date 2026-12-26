import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-!
# The sign of the bias when weights fall with a cohort's own noise estimate (extension, distribution-free)

A fit that gives each cohort its own noise variance `sᵢ` lowers the weight of a cohort whose record looks noisy. If noisy records are the
expensive ones, the rates come out too low on average (Finding 35, first order there). Here the sign is exact, at any size of portfolio.

* `NoisyRunsHigh m s μ P`: the condition on the claims, `E[m e^{-us}] ≤ μ E[e^{-us}]` for all `u ≥ 0`.
* `LaplaceMix`: weights `f(s) = ∫ e^{-us} dν(u)`; closed under sums, series and products, and contains `k/(C + βs)`, so all credibility weights.
* `integral_rate_le`: independent cohorts that meet the condition, any weights that sum to one and are such mixtures in the
  cohort's own `sᵢ`: the rate is at or below `μ` on average.

`Price/OwnVarianceSign` applies it to the fits, `Distribution/FreqSevUnderprice` to claims, `Price/OwnVarianceOverprices` has the counterexamples.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace Credibility.WeightSign

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Weights that fall with the noise estimate -/

/-- `f(x) = ∫ exp(-ux) dν(u)` for `x ≥ 0`: a decreasing weight of the kind every credibility formula gives. -/
def LaplaceMix (f : ℝ → ℝ≥0∞) : Prop :=
  ∃ ν : Measure ℝ≥0, SFinite ν ∧ ∀ x, 0 ≤ x → f x = ∫⁻ u, ENNReal.ofReal (Real.exp (-(u * x))) ∂ν

namespace LaplaceMix

lemma congr {f g : ℝ → ℝ≥0∞} (hf : LaplaceMix f) (h : ∀ x, 0 ≤ x → g x = f x) : LaplaceMix g := by
  obtain ⟨ν, i, hν⟩ := hf
  exact ⟨ν, i, fun x hx => (h x hx).trans (hν x hx)⟩

lemma const (k : ℝ≥0∞) (hk : k ≠ ⊤) : LaplaceMix fun _ => k := by
  lift k to ℝ≥0 using hk
  exact ⟨k • Measure.dirac 0, inferInstance, fun x _ => by
    rw [lintegral_smul_measure, lintegral_dirac]; simp [ENNReal.smul_def]⟩

lemma add {f g : ℝ → ℝ≥0∞} (hf : LaplaceMix f) (hg : LaplaceMix g) : LaplaceMix fun x => f x + g x := by
  obtain ⟨ν, i, hν⟩ := hf
  obtain ⟨ρ, j, hρ⟩ := hg
  exact ⟨ν + ρ, inferInstance, fun x hx => by
    rw [lintegral_add_measure, ← hν x hx, ← hρ x hx]⟩

lemma sum {α : Type*} (S : Finset α) (f : α → ℝ → ℝ≥0∞) (hf : ∀ a ∈ S, LaplaceMix (f a)) :
    LaplaceMix fun x => ∑ a ∈ S, f a x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 0 (by simp)
  | insert a S ha ih =>
    exact ((hf a (mem_insert_self _ _)).add (ih fun b hb => hf b (mem_insert_of_mem hb))).congr
      fun x _ => by rw [sum_insert ha]

lemma tsum (f : ℕ → ℝ → ℝ≥0∞) (hf : ∀ a, LaplaceMix (f a)) : LaplaceMix fun x => ∑' a, f a x := by
  choose ν i hν using hf
  exact ⟨Measure.sum ν, inferInstance, fun x hx => by
    rw [lintegral_sum_measure]; exact tsum_congr fun a => hν a x hx⟩

lemma mul {f g : ℝ → ℝ≥0∞} (hf : LaplaceMix f) (hg : LaplaceMix g) : LaplaceMix fun x => f x * g x := by
  obtain ⟨ν, i, hν⟩ := hf
  obtain ⟨ρ, j, hρ⟩ := hg
  refine ⟨ν ∗ ρ, inferInstance, fun x hx => ?_⟩
  beta_reduce
  rw [Measure.lintegral_conv (by fun_prop), hν x hx, hρ x hx, ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun v => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; push_cast; ring

lemma pow {f : ℝ → ℝ≥0∞} (hf : LaplaceMix f) (n : ℕ) : LaplaceMix fun x => f x ^ n := by
  induction n with
  | zero => simpa using const 1 (by simp)
  | succ n ih => exact (ih.mul hf).congr fun x _ => pow_succ _ _

/-- The credibility weight `k/(C + βx)`. -/
lemma div_affine {k C β : ℝ} (hk : 0 ≤ k) (hC : 0 < C) (hβ : 0 ≤ β) :
    LaplaceMix fun x => ENNReal.ofReal (k / (C + β * x)) := by
  refine ⟨((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal (k * Real.exp (-(C * t)))).map
    fun t => (β * t).toNNReal, inferInstance, fun x hx => ?_⟩
  have hc : 0 < C + β * x := by positivity
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have e : ∫⁻ t in Set.Ioi (0 : ℝ), ((fun t => ENNReal.ofReal (k * Real.exp (-(C * t)))) * fun t =>
        ENNReal.ofReal (Real.exp (-(((β * t).toNNReal : ℝ) * x)))) t
      = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (k * Real.exp (-(C + β * x) * t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    simp only [Pi.mul_apply]
    rw [Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3; ring
  have hi := (integrableOn_exp_mul_Ioi (a := -(C + β * x)) (by linarith) 0).const_mul k
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun t => by positivity), integral_const_mul,
    integral_exp_mul_Ioi (by linarith)]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]

end LaplaceMix

/-! ### The condition on the claims -/

/-- **Noisy records run high.** `m` a cohort's observed mean, `s ≥ 0` its own noise estimate, `μ` the expected claims:
`E[m e^{-us}] ≤ μ E[e^{-us}]` for every `u ≥ 0`. In words: weight cohorts by how quiet their record looks, and the average claims
come out at or below the true mean. Fails when quiet records are the expensive ones. -/
def NoisyRunsHigh (m s : Ω → ℝ) (μ : ℝ) (P : Measure Ω) : Prop :=
  ∀ u : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (m ω) * ENNReal.ofReal (Real.exp (-(u * s ω))) ∂P
    ≤ ENNReal.ofReal μ * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(u * s ω))) ∂P

/-- Under the condition every decreasing credibility weight gives an average at or below the mean. -/
lemma NoisyRunsHigh.lintegral_mul_le [SFinite P] {m s : Ω → ℝ} {μ : ℝ} (h : NoisyRunsHigh m s μ P) (hm : Measurable m)
    (hs : Measurable s) (hs0 : ∀ ω, 0 ≤ s ω) {f : ℝ → ℝ≥0∞} (hf : LaplaceMix f) :
    ∫⁻ ω, ENNReal.ofReal (m ω) * f (s ω) ∂P ≤ ENNReal.ofReal μ * ∫⁻ ω, f (s ω) ∂P := by
  obtain ⟨ν, _, hν⟩ := hf
  simp_rw [hν _ (hs0 _)]
  have e : ∀ ω, ENNReal.ofReal (m ω) * ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(u * s ω))) ∂ν
      = ∫⁻ u : ℝ≥0, ENNReal.ofReal (m ω) * ENNReal.ofReal (Real.exp (-(u * s ω))) ∂ν := fun ω =>
    (lintegral_const_mul _ (by fun_prop)).symm
  have hF : Measurable fun u : ℝ≥0 => ∫⁻ ω, ENNReal.ofReal (Real.exp (-(u * s ω))) ∂P :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ≥0 × Ω => ENNReal.ofReal (Real.exp (-(p.1 * s p.2)))) (by fun_prop)
  simp_rw [e]
  calc _ = ∫⁻ u : ℝ≥0, (∫⁻ ω, ENNReal.ofReal (m ω) * ENNReal.ofReal (Real.exp (-(u * s ω))) ∂P) ∂ν :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ ∫⁻ u : ℝ≥0, ENNReal.ofReal μ * (∫⁻ ω, ENNReal.ofReal (Real.exp (-(u * s ω))) ∂P) ∂ν := lintegral_mono fun u => h u
    _ = ENNReal.ofReal μ * ∫⁻ u : ℝ≥0, (∫⁻ ω, ENNReal.ofReal (Real.exp (-(u * s ω))) ∂P) ∂ν := lintegral_const_mul _ hF
    _ = _ := by rw [lintegral_lintegral_swap (by fun_prop)]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The sign for any fit whose weights fall with the cohort's own noise estimate.** Independent cohorts with observed
means `mᵢ ≥ 0`, own noise estimates `sᵢ ≥ 0` and expected claims `μ`; noisy records run high. The rate is `Σᵢ Wᵢ(s) mᵢ`, the
weights sum to one, and `Wᵢ` as a function of `sᵢ` is a Laplace mixture (`k/(C + βsᵢ)`, for one). Then the rate is at most `μ` on
average. Nothing is assumed about how `mᵢ` and `sᵢ` depend on each other beyond the condition. -/
theorem integral_rate_le [IsProbabilityMeasure P] {m s : J → Ω → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hm : ∀ i, Measurable (m i)) (hs : ∀ i, Measurable (s i)) (hm0 : ∀ i ω, 0 ≤ m i ω) (hs0 : ∀ i ω, 0 ≤ s i ω)
    (hind : iIndepFun (fun i ω => (m i ω, s i ω)) P) (hN : ∀ i, NoisyRunsHigh (m i) (s i) μ P)
    (W : J → (J → ℝ) → ℝ) (hW : ∀ i, Measurable (W i)) (hW0 : ∀ i r, (∀ l, 0 ≤ r l) → 0 ≤ W i r)
    (hW1 : ∀ r, (∀ l, 0 ≤ r l) → ∑ i, W i r = 1)
    (hL : ∀ i r, (∀ l, 0 ≤ r l) → LaplaceMix fun x => ENNReal.ofReal (W i (Function.update r i x))) :
    ∫ ω, ∑ i, W i (fun l => s l ω) * m i ω ∂P ≤ μ := by
  have hsv : Measurable fun ω l => s l ω := measurable_pi_iff.2 hs
  have key : ∀ i, ∫⁻ ω, ENNReal.ofReal (m i ω) * ENNReal.ofReal (W i fun l => s l ω) ∂P
      ≤ ENNReal.ofReal μ * ∫⁻ ω, ENNReal.ofReal (W i fun l => s l ω) ∂P := fun i => by
    set A : Ω → ℝ × ℝ := fun ω => (m i ω, s i ω) with hAdef
    set B : Ω → J → ℝ := fun ω => Function.update (fun l => s l ω) i 0 with hBdef
    have hA : Measurable A := by fun_prop
    have hB : Measurable B := measurable_pi_iff.2 fun l => by
      by_cases h : l = i
      · subst h; simp [hBdef]
      · simpa [hBdef, h] using hs l
    have hAB : IndepFun A B P := by
      have h := hind.indepFun_finset {i} (univ.erase i) (by simp) fun i => by fun_prop
      let φ : ({x // x ∈ ({i} : Finset J)} → ℝ × ℝ) → ℝ × ℝ := fun f => f ⟨i, by simp⟩
      let ψ : ({x // x ∈ univ.erase i} → ℝ × ℝ) → J → ℝ := fun f l =>
        if hl : l = i then 0 else (f ⟨l, by simp [hl]⟩).2
      have hψ : Measurable ψ := measurable_pi_iff.2 fun l => by
        by_cases hl : l = i <;> simp only [ψ, hl, dite_true, dite_false] <;> fun_prop
      have := h.comp (φ := φ) (ψ := ψ) (by fun_prop) hψ
      have e : B = ψ ∘ fun ω (l : {x // x ∈ univ.erase i}) => (m l ω, s l ω) := by
        funext ω l
        by_cases hl : l = i
        · subst hl; simp [hBdef, ψ]
        · simp [hBdef, ψ, hl]
      rw [e]
      exact this
    have hB0 : ∀ ω l, 0 ≤ B ω l := fun ω l => by
      by_cases h : l = i
      · subst h; simp [hBdef]
      · simpa [hBdef, h] using hs0 l ω
    have hupd : ∀ ω, (fun l => s l ω) = Function.update (B ω) i (A ω).2 := fun ω => by simp [hAdef, hBdef]
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1 hAB
    have hG : Measurable fun p : (ℝ × ℝ) × (J → ℝ) => ENNReal.ofReal (W i (Function.update p.2 i p.1.2)) := by
      refine ENNReal.measurable_ofReal.comp ((hW i).comp (measurable_pi_iff.2 fun l => ?_))
      by_cases h : l = i
      · subst h; simp; fun_prop
      · simp [h]; fun_prop
    have split : ∀ k : ℝ → ℝ≥0∞, Measurable k →
        ∫⁻ ω, k (m i ω) * ENNReal.ofReal (W i fun l => s l ω) ∂P
          = ∫⁻ ω', ∫⁻ ω, k (m i ω) * ENNReal.ofReal (W i (Function.update (B ω') i (s i ω))) ∂P ∂P := fun k hk => by
      have hF : Measurable fun p : (ℝ × ℝ) × (J → ℝ) =>
          k p.1.1 * ENNReal.ofReal (W i (Function.update p.2 i p.1.2)) := by fun_prop
      calc _ = ∫⁻ ω, (fun p : (ℝ × ℝ) × (J → ℝ) => k p.1.1 * ENNReal.ofReal (W i (Function.update p.2 i p.1.2)))
              (A ω, B ω) ∂P := lintegral_congr fun ω => by rw [hupd ω]
        _ = _ := by
          rw [← lintegral_map (f := fun p : (ℝ × ℝ) × (J → ℝ) => k p.1.1 * ENNReal.ofReal (W i (Function.update p.2 i p.1.2)))
            hF (hA.prodMk hB), hmap, lintegral_prod_symm' _ hF, lintegral_map hF.lintegral_prod_left' hB]
          refine lintegral_congr fun ω' => ?_
          exact lintegral_map (hF.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q, B ω'))) hA
    have s1 := split ENNReal.ofReal (by fun_prop)
    have s2 := split (fun _ => 1) (by fun_prop)
    simp only [one_mul] at s2
    rw [s1, s2, ← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_mono fun ω' => (hN i).lintegral_mul_le (hm i) (hs i) (hs0 i) (hL i (B ω') (hB0 ω'))
  have hs0' : ∀ ω l, 0 ≤ (fun l => s l ω) l := fun ω l => hs0 l ω
  have hnn : ∀ ω, 0 ≤ ∑ i, W i (fun l => s l ω) * m i ω := fun ω =>
    sum_nonneg fun i _ => mul_nonneg (hW0 i _ (hs0' ω)) (hm0 i ω)
  have hWm : ∀ i, Measurable fun ω => W i fun l => s l ω := fun i => (hW i).comp hsv
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnn)
    (Finset.measurable_sum _ fun i _ => (hWm i).mul (hm i)).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hμ ?_
  calc ∫⁻ ω, ENNReal.ofReal (∑ i, W i (fun l => s l ω) * m i ω) ∂P
      = ∑ i, ∫⁻ ω, ENNReal.ofReal (m i ω) * ENNReal.ofReal (W i fun l => s l ω) ∂P := by
        rw [← lintegral_finsetSum _ fun i _ => by have := hWm i; have := hm i; fun_prop]
        refine lintegral_congr fun ω => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hW0 i _ (hs0' ω)) (hm0 i ω)]
        exact sum_congr rfl fun i _ => by rw [mul_comm, ENNReal.ofReal_mul (hm0 i ω)]
    _ ≤ ∑ i, ENNReal.ofReal μ * ∫⁻ ω, ENNReal.ofReal (W i fun l => s l ω) ∂P := sum_le_sum fun i _ => key i
    _ = ENNReal.ofReal μ := by
        rw [← mul_sum, ← lintegral_finsetSum _ fun i _ => by have := hWm i; fun_prop]
        have : ∀ ω, ∑ i, ENNReal.ofReal (W i fun l => s l ω) = 1 := fun ω => by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hW0 i _ (hs0' ω), hW1 _ (hs0' ω), ENNReal.ofReal_one]
        simp [this]

end Credibility.WeightSign
