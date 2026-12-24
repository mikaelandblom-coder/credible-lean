import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Credibility.Distribution.LinexGammaPoisson

/-!
# An unbiased estimate of the error of any fit, under normal noise (Finding 163) [F]

When does shrinking the noise variances pay, with pool, weight, `τ̂²` and average all from the same data? With normal noise the mean squared error
of *any* fit has an unbiased estimate from the data themselves; the difference between two fits' estimates is a border the data can check.

* `integral_shrunkMean`: for a variance estimate `s`, gamma with mean `v`, `E V h(s) = v·E h(s)`, `V h(s) = a s^{1−a}∫₀ˢu^{a−1}h(u)du`: the unknown `v`
  is traded for the function at lower values of `s`.
* `integral_sub_mul_gaussian`: Stein's identity for a function with kinks (rates with `τ̂²` cut at zero).
* `integral_sq_error_eq`: both together, for one cohort of a whole fit; sum over the cohorts for the portfolio.

Assumes normal own means, gamma variance estimates (what `T` normal years give, `a = (T − 1)/2`; that is not proved here) independent of the mean and of the rest
of the data. With skewed claims mean and variance estimate depend on each other and the identity fails. Unbiased is not precise: the estimate varies from
portfolio to portfolio by far more than two fits differ, unless there are many cohorts.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Credibility.ErrorEstimate

/-! ### Fubini on a triangle -/

/-- `∫ₛ A(s)∫_{c<u<s} B(u) = ∫ᵤ B(u)∫_{s>u} A(s)`, and the outer integrand on the left is integrable. -/
lemma triangle {c : ℝ} {A B : ℝ → ℝ} (hA : IntegrableOn A (Ioi c)) (hAm : Measurable A) (hA0 : ∀ s, 0 ≤ A s)
    (hB : Measurable B) (h : IntegrableOn (fun u => B u * ∫ s in Ioi u, A s) (Ioi c)) :
    IntegrableOn (fun s => A s * ∫ u in Ioo c s, B u) (Ioi c)
      ∧ ∫ s in Ioi c, A s * ∫ u in Ioo c s, B u = ∫ u in Ioi c, B u * ∫ s in Ioi u, A s := by
  set ν := volume.restrict (Ioi c) with hν
  set F : ℝ × ℝ → ℝ := fun p => {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => A p.1 * B p.2) p with hF
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have hFm : Measurable F := ((hAm.comp measurable_fst).mul (hB.comp measurable_snd)).indicator hS
  have inner : ∀ u ∈ Ioi c, ∀ G : ℝ → ℝ, ∫ s, (Ioi u).indicator G s ∂ν = ∫ s in Ioi u, G s := by
    intro u hu G
    rw [integral_indicator measurableSet_Ioi, hν, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi (le_of_lt hu))]
  have hFs : ∀ u, (fun s => F (s, u)) = (Ioi u).indicator fun s => A s * B u := by
    intro u; funext s; simp [hF, indicator, mem_Ioi]
  have hFu : ∀ s, (fun u => F (s, u)) = (Iio s).indicator fun u => A s * B u := by
    intro s; funext u; simp [hF, indicator, mem_Iio]
  have hint : Integrable F (ν.prod ν) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    constructor
    · refine .of_forall fun u => ?_
      rw [hFs]
      exact (hA.integrable.mul_const _).indicator measurableSet_Ioi
    · refine (h.norm).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have e : (fun s => ‖F (s, u)‖) = (Ioi u).indicator fun s => A s * |B u| := by
        funext s
        have := congrFun (hFs u) s
        rw [this, norm_indicator_eq_indicator_norm]
        congr 1; funext s; rw [norm_mul, norm_of_nonneg (hA0 s), norm_eq_abs]
      rw [e, inner u hu, integral_mul_const, norm_mul, norm_eq_abs, mul_comm,
        norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun s _ => hA0 s)]
  have hl : ∀ s, ∫ u, F (s, u) ∂ν = A s * ∫ u in Ioo c s, B u := by
    intro s
    rw [show (fun u => F (s, u)) = _ from hFu s, integral_indicator measurableSet_Iio, hν,
      Measure.restrict_restrict measurableSet_Iio, integral_const_mul]
    congr 3
    ext u; simp [and_comm]
  constructor
  · have := hint.integral_prod_left
    exact this.congr (.of_forall fun s => hl s)
  · have h1 := integral_integral_swap (f := fun s u => F (s, u)) hint
    simp only [hl] at h1
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    show ∫ s, F (s, u) ∂ν = _
    rw [hFs, inner u hu, integral_mul_const, mul_comm]

/-! ### The gamma identity: an unbiased estimate of `v·h` -/

/-- `V h(s) = a s^{1−a} ∫₀ˢ u^{a−1} h(u) du`: `s` times the mean of `h` at `s·y^{1/a}`, `y` uniform on `(0, 1)`. -/
noncomputable def shrunkMean (a : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ := a * s ^ (1 - a) * ∫ u in Ioo 0 s, u ^ (a - 1) * h u

lemma integrable_gamma_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    Integrable f (gammaMeasure a b) ↔ IntegrableOn (fun x => gammaPDFReal a b x * f x) (Ioi 0) := by
  have hm : Measurable (gammaPDF a b) := (measurable_gammaPDFReal a b).ennreal_ofReal
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integrableOn_Ici_iff_integrableOn_Ioi]
  have e : (fun x => (gammaPDF a b x).toReal • f x) = fun x => gammaPDFReal a b x * f x := by
    funext x; rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hb x), smul_eq_mul]
  rw [e]
  refine ⟨fun h => h.integrableOn, fun h => ?_⟩
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h
  by_contra hx'
  exact hx (by simp [gammaPDFReal, show ¬ 0 ≤ x from hx'])

lemma integral_gamma_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂gammaMeasure a b = ∫ x in Ioi 0, gammaPDFReal a b x * f x := by
  rw [LinexGammaPoisson.integral_gammaMeasure ha hb, ← integral_Ici_eq_integral_Ioi]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [gammaPDFReal, show ¬ 0 ≤ x from hx]).symm

/-- **`E[V h(s)] = v·E h(s)`** for `s` gamma with shape `a` and mean `v` (`a = (T − 1)/2` for the variance of `T` normal years). -/
theorem integral_shrunkMean {a v : ℝ} (ha : 0 < a) (hv : 0 < v) {h : ℝ → ℝ} (hm : Measurable h)
    (hi : Integrable h (gammaMeasure a (a / v))) :
    Integrable (shrunkMean a h) (gammaMeasure a (a / v))
      ∧ ∫ s, shrunkMean a h s ∂gammaMeasure a (a / v) = v * ∫ s, h s ∂gammaMeasure a (a / v) := by
  have hb : 0 < a / v := div_pos ha hv
  set b := a / v with hbd
  set C := b ^ a / Gamma a with hC
  have hC0 : 0 ≤ C := (div_pos (rpow_pos_of_pos hb a) (Gamma_pos_of_pos ha)).le
  have pdf : ∀ s ∈ Ioi (0 : ℝ), gammaPDFReal a b s = C * s ^ (a - 1) * exp (-(b * s)) := fun s hs => by
    simp [gammaPDFReal, le_of_lt (show (0 : ℝ) < s from hs), hC]
  have tail : ∀ u : ℝ, ∫ s in Ioi u, a * C * exp (-(b * s)) = v * (C * exp (-(b * u))) := by
    intro u
    have h1 := integral_exp_mul_Ioi (a := -b) (by linarith) u
    simp only [neg_mul] at h1
    have h2 : b * v = a := by rw [hbd]; field_simp
    have hb' := hb.ne'
    rw [integral_const_mul, h1, neg_div_neg_eq]
    calc a * C * (exp (-(b * u)) / b) = b * v * C * (exp (-(b * u)) / b) := by rw [h2]
      _ = _ := by field_simp
  have key := triangle (c := 0) (A := fun s => a * C * exp (-(b * s))) (B := fun u => u ^ (a - 1) * h u)
    (by
      have h0 := integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0
      simp only [neg_mul] at h0
      exact Integrable.const_mul h0 (a * C))
    (by fun_prop) (fun s => by positivity) (by fun_prop)
    (by
      rw [integrable_gamma_iff ha hb] at hi
      have h1 : IntegrableOn (fun x => v * (gammaPDFReal a b x * h x)) (Ioi 0) := Integrable.const_mul hi v
      refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
      simp only [tail, pdf u hu]; ring)
  have e1 : ∀ s ∈ Ioi (0 : ℝ), gammaPDFReal a b s * shrunkMean a h s
      = a * C * exp (-(b * s)) * ∫ u in Ioo 0 s, u ^ (a - 1) * h u := fun s hs => by
    have : s ^ (a - 1) * s ^ (1 - a) = 1 := by
      rw [← rpow_add hs]; simp
    rw [pdf s hs, shrunkMean]
    linear_combination (C * exp (-(b * s)) * a * ∫ u in Ioo 0 s, u ^ (a - 1) * h u) * this
  constructor
  · rw [integrable_gamma_iff ha hb]
    exact key.1.congr_fun (fun s hs => (e1 s hs).symm) measurableSet_Ioi
  · rw [integral_gamma_eq ha hb, integral_gamma_eq ha hb, setIntegral_congr_fun measurableSet_Ioi e1, key.2,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [tail, pdf u hu]; ring

/-! ### Stein's identity, kinks allowed -/

/-- Half of it: above the mean. -/
lemma stein_half {μ : ℝ} {V : ℝ≥0} (hV : V ≠ 0) {g' : ℝ → ℝ} (hm : Measurable g')
    (hi : IntegrableOn (fun u => g' u * gaussianPDFReal μ V u) (Ioi μ)) :
    ∫ x in Ioi μ, (x - μ) * gaussianPDFReal μ V x * ∫ u in Ioo μ x, g' u
      = V * ∫ u in Ioi μ, g' u * gaussianPDFReal μ V u := by
  have hV0 : (V : ℝ) ≠ 0 := by exact_mod_cast hV
  have hd : ∀ x, HasDerivAt (fun x => -(V * gaussianPDFReal μ V x)) ((x - μ) * gaussianPDFReal μ V x) x := by
    intro x
    have h1 : HasDerivAt (fun x => -(x - μ) ^ 2 / (2 * V)) (-(x - μ) / V) x := by
      have := ((((hasDerivAt_id x).sub_const μ).pow 2).neg).div_const (2 * (V : ℝ))
      refine this.congr_deriv ?_
      simp only [id, Nat.add_one_sub_one, pow_one, mul_one]; push_cast; field_simp
    have h2 := (h1.exp.const_mul (√(2 * π * V))⁻¹).const_mul (-(V : ℝ))
    convert h2 using 1
    · funext x; simp [gaussianPDFReal]
    · simp only [gaussianPDFReal]; field_simp
  have ht : Filter.Tendsto (fun x => -(V * gaussianPDFReal μ V x)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => -(x - μ) ^ 2 / (2 * V)) Filter.atTop Filter.atBot := by
      have hp : (0 : ℝ) < 2 * V := by positivity
      refine Filter.Tendsto.atBot_div_const hp (Filter.tendsto_neg_atTop_atBot.comp ?_)
      exact (Filter.tendsto_pow_atTop two_ne_zero).comp (Filter.tendsto_atTop_add_const_right _ (-μ) Filter.tendsto_id)
    have h2 := ((tendsto_exp_atBot.comp h1).const_mul (√(2 * π * V))⁻¹).const_mul (-(V : ℝ))
    simpa [gaussianPDFReal, Function.comp_def] using h2
  have hpos : ∀ u, μ ≤ u → ∀ x ∈ Ioi u, 0 ≤ (x - μ) * gaussianPDFReal μ V x := fun u hu x hx =>
    mul_nonneg (by have : u < x := hx; linarith) (gaussianPDFReal_nonneg _ _ _)
  have tail : ∀ u, μ ≤ u → ∫ x in Ioi u, (x - μ) * gaussianPDFReal μ V x = V * gaussianPDFReal μ V u := fun u hu => by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x) (hpos u hu) ht]; ring
  have hA : IntegrableOn (fun x => (x - μ) * gaussianPDFReal μ V x) (Ioi μ) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) (hpos μ le_rfl) ht
  have h1 : IntegrableOn (fun u => V * (g' u * gaussianPDFReal μ V u)) (Ioi μ) := Integrable.const_mul hi (V : ℝ)
  -- the first factor made nonnegative everywhere
  have key := (triangle (c := μ) (A := fun x => max (x - μ) 0 * gaussianPDFReal μ V x) (B := g')
    (hA.congr_fun (fun x (hx : μ < x) => by simp [max_eq_left (show 0 ≤ x - μ by linarith)]) measurableSet_Ioi)
    (((measurable_id.sub_const μ).max measurable_const).mul (measurable_gaussianPDFReal μ V))
    (fun x => mul_nonneg (le_max_right _ _) (gaussianPDFReal_nonneg _ _ _)) hm
    (h1.congr_fun (fun u (hu : μ < u) => by
      rw [setIntegral_congr_fun (g := fun x => (x - μ) * gaussianPDFReal μ V x) measurableSet_Ioi
        (fun x (hx : u < x) => by simp [max_eq_left (show 0 ≤ x - μ by linarith)]), tail u hu.le]
      ring) measurableSet_Ioi)).2
  rw [setIntegral_congr_fun (g := fun x => max (x - μ) 0 * gaussianPDFReal μ V x * ∫ u in Ioo μ x, g' u) measurableSet_Ioi
    (fun x (hx : μ < x) => by simp [max_eq_left (show 0 ≤ x - μ by linarith)]), key, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : μ < u) => ?_
  rw [setIntegral_congr_fun (g := fun x => (x - μ) * gaussianPDFReal μ V x) measurableSet_Ioi
    (fun x (hx : u < x) => by simp [max_eq_left (show 0 ≤ x - μ by linarith)]), tail u hu.le]
  ring

/-- **Stein's identity for a function with kinks**: `E(x − μ)g(x) = V·E g'(x)` when `g` is the integral of `g'`. -/
theorem integral_sub_mul_gaussian {μ : ℝ} {V : ℝ≥0} (hV : V ≠ 0) {g g' : ℝ → ℝ} (hm : Measurable g')
    (hgg : ∀ x y, g y - g x = ∫ t in x..y, g' t) (hg : Integrable (fun x => (x - μ) * g x) (gaussianReal μ V))
    (hi : Integrable g' (gaussianReal μ V)) :
    ∫ x, (x - μ) * g x ∂gaussianReal μ V = V * ∫ x, g' x ∂gaussianReal μ V := by
  have iff : ∀ f : ℝ → ℝ, Integrable f (gaussianReal μ V) ↔ Integrable fun x => f x * gaussianPDFReal μ V x := fun f => by
    rw [gaussianReal_of_var_ne_zero _ hV, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF μ V)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    refine integrable_congr (.of_forall fun x => ?_)
    simp [toReal_gaussianPDF, mul_comm]
  have hid : Integrable (fun x : ℝ => x - μ) (gaussianReal μ V) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const _)
  have h0 : ∫ x, (x - μ) ∂gaussianReal μ V = 0 := by
    have := integral_sub ((memLp_id_gaussianReal (μ := μ) (v := V) 1).integrable le_rfl) (integrable_const μ)
    simp only [id] at this
    rw [this, integral_id_gaussianReal]; simp
  have i1 : Integrable (fun x => (x - μ) * (g x - g μ)) (gaussianReal μ V) := by
    refine (hg.sub (hid.mul_const (g μ))).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have e1 : ∫ x, (x - μ) * g x ∂gaussianReal μ V = ∫ x, (x - μ) * (g x - g μ) ∂gaussianReal μ V := by
    have : ∀ x, (x - μ) * (g x - g μ) = (x - μ) * g x - (x - μ) * g μ := fun x => by ring
    simp only [this]
    rw [integral_sub hg (hid.mul_const _), integral_mul_const, h0]; ring
  have j1 := (iff _).1 i1
  have j2 := (iff _).1 hi
  have dens : ∀ f : ℝ → ℝ, ∫ x, f x ∂gaussianReal μ V = ∫ x, f x * gaussianPDFReal μ V x := fun f => by
    rw [integral_gaussianReal_eq_integral_smul hV]; simp [mul_comm]
  rw [e1, dens, dens, ← integral_add_compl measurableSet_Ioi j1 (s := Ioi μ), ← integral_add_compl measurableSet_Ioi j2 (s := Ioi μ),
    mul_add]
  congr 1
  · rw [← stein_half hV hm j2.integrableOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : μ < x) => ?_
    rw [hgg, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]; ring
  · rw [compl_Ioi, integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
    have pdf : ∀ x, gaussianPDFReal μ V (2 * μ - x) = gaussianPDFReal μ V x := fun x => by
      simp only [gaussianPDFReal]; congr 3; ring
    have refl : ∀ f : ℝ → ℝ, ∫ x in Iio μ, f x = ∫ x in Ioi μ, f (2 * μ - x) := fun f => by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_sub_left_eq_self (fun x => (Iio μ).indicator f x) volume (2 * μ)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [indicator, mem_Iio, mem_Ioi]
      by_cases h : μ < x
      · simp [h, show 2 * μ - x < μ by linarith]
      · simp [h, show ¬ 2 * μ - x < μ by linarith]
    have hint : IntegrableOn (fun u => -g' (2 * μ - u) * gaussianPDFReal μ V u) (Ioi μ) := by
      have := (j2.comp_sub_left (2 * μ)).neg
      refine (this.congr (.of_forall fun x => ?_)).integrableOn
      simp only [Pi.neg_apply, pdf]; ring
    have hs := stein_half hV (g' := fun u => -g' (2 * μ - u)) (by fun_prop) hint
    rw [refl, refl]
    simp only [pdf]
    have e2 : ∫ u in Ioi μ, -g' (2 * μ - u) * gaussianPDFReal μ V u
        = -∫ u in Ioi μ, g' (2 * μ - u) * gaussianPDFReal μ V u := by
      rw [← integral_neg]; congr 1; funext u; ring
    rw [e2] at hs
    have e3 : ∫ x in Ioi μ, (2 * μ - x - μ) * (g (2 * μ - x) - g μ) * gaussianPDFReal μ V x
        = -∫ x in Ioi μ, (x - μ) * gaussianPDFReal μ V x * ∫ u in Ioo μ x, -g' (2 * μ - u) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : μ < x) => ?_
      have h1 : g (2 * μ - x) - g μ = ∫ u in Ioo μ x, -g' (2 * μ - u) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_sub_left (fun u => g' u) (2 * μ), show 2 * μ - μ = μ by ring, ← hgg]
        ring
      rw [h1]; ring
    rw [e3, hs]; ring

/-! ### A whole fit -/

section Lift

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {κ : Measure β} [SFinite ν] [SFinite κ]

/-- An identity `∫W = v∫D` for almost every section holds for the product. -/
lemma lift {W D : α × β → ℝ} (hW : Measurable W) (hD : Integrable D (ν.prod κ)) {v : ℝ}
    (h : ∀ x, Integrable (fun y => D (x, y)) κ → Integrable (fun y => W (x, y)) κ
      ∧ ∫ y, W (x, y) ∂κ = v * ∫ y, D (x, y) ∂κ ∧ ∫ y, |W (x, y)| ∂κ ≤ v * ∫ y, |D (x, y)| ∂κ) :
    Integrable W (ν.prod κ) ∧ ∫ p, W p ∂ν.prod κ = v * ∫ p, D p ∂ν.prod κ
      ∧ ∫ p, |W p| ∂ν.prod κ ≤ v * ∫ p, |D p| ∂ν.prod κ := by
  have hae := hD.prod_right_ae
  have iW : Integrable W (ν.prod κ) := by
    rw [integrable_prod_iff hW.aestronglyMeasurable]
    refine ⟨hae.mono fun x hx => (h x hx).1, ?_⟩
    refine (hD.integral_norm_prod_left.const_mul v).mono' hW.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (hae.mono fun x hx => ?_)
    rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (h x hx).2.2
  refine ⟨iW, ?_, ?_⟩
  · rw [integral_prod _ iW, integral_prod _ hD, ← integral_const_mul]
    exact integral_congr_ae (hae.mono fun x hx => (h x hx).2.1)
  · rw [integral_prod _ iW.abs, integral_prod _ hD.abs, ← integral_const_mul]
    exact integral_mono_ae iW.abs.integral_prod_left (hD.abs.integral_prod_left.const_mul v)
      (hae.mono fun x hx => (h x hx).2.2)

end Lift

lemma abs_shrunkMean_le {a : ℝ} (ha : 0 < a) (h : ℝ → ℝ) (s : ℝ) :
    |shrunkMean a h s| ≤ shrunkMean a (fun u => |h u|) s := by
  unfold shrunkMean
  rcases le_or_gt s 0 with hs | hs
  · simp [Ioo_eq_empty (not_lt.2 hs)]
  · have h1 : 0 ≤ a * s ^ (1 - a) := by positivity
    rw [abs_mul, abs_of_nonneg h1]
    refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans (le_of_eq ?_)) h1
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [abs_mul, abs_of_nonneg (rpow_nonneg hu.1.le _)]

lemma measurable_shrunkMean {γ : Type*} [MeasurableSpace γ] {a : ℝ} {h : γ → ℝ → ℝ} {f : γ → ℝ}
    (hh : Measurable (Function.uncurry h)) (hf : Measurable f) : Measurable fun c => shrunkMean a (h c) (f c) := by
  unfold shrunkMean
  refine (measurable_const.mul (hf.pow_const _)).mul ?_
  have e : ∀ c, ∫ u in Ioo 0 (f c), u ^ (a - 1) * h c u
      = ∫ u, {p : γ × ℝ | 0 < p.2 ∧ p.2 < f p.1}.indicator (fun p => p.2 ^ (a - 1) * h p.1 p.2) (c, u) := fun c => by
    rw [← integral_indicator measurableSet_Ioo]
    congr 1
  simp only [e]
  refine (StronglyMeasurable.integral_prod_right' (f := {p : γ × ℝ | 0 < p.2 ∧ p.2 < f p.1}.indicator
    (fun p => p.2 ^ (a - 1) * h p.1 p.2)) (Measurable.stronglyMeasurable ?_)).measurable
  have hset : MeasurableSet {p : γ × ℝ | 0 < p.2 ∧ p.2 < f p.1} :=
    (measurableSet_lt (f := fun _ => (0 : ℝ)) measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  exact ((measurable_snd.pow_const _).mul hh).indicator hset

/-- **An unbiased estimate of the error of any fit, one cohort at a time.** Own mean `x ~ N(μ, V)`, own variance estimate `s` gamma with
shape `a` and mean `V`, everything else in the data `o` of any law, the three independent. The rate `R(x, s, o)` may be any function of all the data:
pool, weight, `τ̂²` and average refitted from them, cut at zero or not; it only has to be the integral of a derivative `D` in the own mean. Then
`(R − x)² + 2V_s(D) − s` has the mean of `(R − μ)²`, where `V_s(D) = as^{1−a}∫₀ˢu^{a−1}D(x, u, o)du` refits with the own variance estimate
lowered. The true `μ` and `V` do not enter it. -/
theorem integral_sq_error_eq {O : Type*} [MeasurableSpace O] {ρ : Measure O} [IsProbabilityMeasure ρ] {μ a : ℝ} {V : ℝ≥0}
    (hV : V ≠ 0) (ha : 0 < a) {R D : ℝ × ℝ × O → ℝ}
    (hR : MemLp R 2 ((gaussianReal μ V).prod ((gammaMeasure a (a / V)).prod ρ))) (hDm : Measurable D)
    (hD : Integrable D ((gaussianReal μ V).prod ((gammaMeasure a (a / V)).prod ρ)))
    (hRD : ∀ x y s o, R (y, s, o) - R (x, s, o) = ∫ t in x..y, D (t, s, o)) :
    ∫ p, (R p - μ) ^ 2 ∂(gaussianReal μ V).prod ((gammaMeasure a (a / V)).prod ρ)
      = ∫ p, ((R p - p.1) ^ 2 + 2 * shrunkMean a (fun u => D (p.1, u, p.2.2)) p.2.1 - p.2.1)
          ∂(gaussianReal μ V).prod ((gammaMeasure a (a / V)).prod ρ) := by
  have hV' : (0 : ℝ) < V := by exact_mod_cast pos_iff_ne_zero.2 hV
  have hb : 0 < a / (V : ℝ) := div_pos ha hV'
  have := isProbabilityMeasure_gammaMeasure ha hb
  set Γ := gammaMeasure a (a / (V : ℝ)) with hΓ
  set G := gaussianReal μ V with hG
  have hx : MemLp (fun p : ℝ × ℝ × O => p.1 - μ) 2 (G.prod (Γ.prod ρ)) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const μ)).comp_fst (Γ.prod ρ)
  -- Stein
  have i1 : Integrable (fun p : ℝ × ℝ × O => (p.1 - μ) * R p) (G.prod (Γ.prod ρ)) := hx.integrable_mul hR
  have h1 : ∫ p, (p.1 - μ) * R p ∂G.prod (Γ.prod ρ) = V * ∫ p, D p ∂G.prod (Γ.prod ρ) := by
    rw [integral_prod_symm _ i1, integral_prod_symm _ hD, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [i1.prod_left_ae, hD.prod_left_ae] with z hz1 hz2
    exact integral_sub_mul_gaussian hV (g := fun x => R (x, z)) (g' := fun x => D (x, z)) (by fun_prop)
      (fun x y => hRD x y z.1 z.2) hz1 hz2
  -- the gamma identity
  have one : ∀ h : ℝ → ℝ, Measurable h → Integrable h Γ → Integrable (shrunkMean a h) Γ
      ∧ ∫ s, shrunkMean a h s ∂Γ = V * ∫ s, h s ∂Γ ∧ ∫ s, |shrunkMean a h s| ∂Γ ≤ V * ∫ s, |h s| ∂Γ := fun h hm hi => by
    have k1 := integral_shrunkMean ha hV' hm hi
    have k2 := integral_shrunkMean ha hV' (measurable_norm.comp hm) hi.abs
    exact ⟨k1.1, k1.2, k2.2 ▸ integral_mono k1.1.abs k2.1 fun s => abs_shrunkMean_le ha h s⟩
  have two : ∀ h : ℝ × O → ℝ, Measurable h → Integrable h (Γ.prod ρ) →
      Integrable (fun z : ℝ × O => shrunkMean a (fun u => h (u, z.2)) z.1) (Γ.prod ρ)
      ∧ ∫ z, shrunkMean a (fun u => h (u, z.2)) z.1 ∂Γ.prod ρ = V * ∫ z, h z ∂Γ.prod ρ
      ∧ ∫ z, |shrunkMean a (fun u => h (u, z.2)) z.1| ∂Γ.prod ρ ≤ V * ∫ z, |h z| ∂Γ.prod ρ := fun h hm hi => by
    have hm2 : Measurable fun z : O × ℝ => shrunkMean a (fun u => h (u, z.1)) z.2 :=
      measurable_shrunkMean (h := fun (z : O × ℝ) u => h (u, z.1)) (by unfold Function.uncurry; fun_prop) measurable_snd
    have := lift (ν := ρ) (κ := Γ) (W := fun z => shrunkMean a (fun u => h (u, z.1)) z.2) (D := h ∘ Prod.swap) hm2 hi.swap
      (v := V) fun o ho => one (fun u => h (u, o)) (by fun_prop) ho
    refine ⟨this.1.swap, ?_, ?_⟩
    · rw [← integral_prod_swap, ← integral_prod_swap (f := h)]; exact this.2.1
    · rw [← integral_prod_swap, ← integral_prod_swap (f := fun z => |h z|)]; exact this.2.2
  have hWm : Measurable fun p : ℝ × ℝ × O => shrunkMean a (fun u => D (p.1, u, p.2.2)) p.2.1 :=
    measurable_shrunkMean (h := fun (p : ℝ × ℝ × O) u => D (p.1, u, p.2.2)) (by unfold Function.uncurry; fun_prop) (by fun_prop)
  obtain ⟨iW, hW, -⟩ := lift (W := fun p : ℝ × ℝ × O => shrunkMean a (fun u => D (p.1, u, p.2.2)) p.2.1) hWm hD (v := V)
    fun x hx => two (fun z => D (x, z)) (by fun_prop) hx
  -- the moments of `x` and `s`
  have is0 : Integrable (fun s : ℝ => s) Γ ∧ ∫ s, s ∂Γ = V := by
    have m := LinexGammaPoisson.integral_id_gammaMeasure ha hb
    have e : a / (a / (V : ℝ)) = V := by field_simp
    rw [e] at m
    exact ⟨by_contra fun h => hV'.ne' (by rw [← m, integral_undef h]), m⟩
  have is : Integrable (fun p : ℝ × ℝ × O => p.2.1) (G.prod (Γ.prod ρ)) := (is0.1.comp_fst ρ).comp_snd G
  have hs : ∫ p, p.2.1 ∂G.prod (Γ.prod ρ) = V := by
    rw [integral_fun_snd (f := fun z : ℝ × O => z.1), integral_fun_fst (f := fun s : ℝ => s)]; simp [is0.2]
  have hx2 : ∫ p, (p.1 - μ) ^ 2 ∂G.prod (Γ.prod ρ) = V := by
    rw [integral_fun_fst (f := fun x : ℝ => (x - μ) ^ 2)]
    have h := variance_fun_id_gaussianReal (μ := μ) (v := V)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
    simp [hG, h]
  have i2 : Integrable (fun p : ℝ × ℝ × O => (R p - p.1) ^ 2) (G.prod (Γ.prod ρ)) := by
    refine (((hR.sub (memLp_const μ)).sub hx).integrable_sq).congr (.of_forall fun p => ?_)
    simp
  have e : ∀ p : ℝ × ℝ × O, (R p - μ) ^ 2 = (R p - p.1) ^ 2 + 2 * ((p.1 - μ) * R p) - 2 * μ * (p.1 - μ) - (p.1 - μ) ^ 2 :=
    fun p => by ring
  have hx1 : ∫ p, (p.1 - μ) ∂G.prod (Γ.prod ρ) = 0 := by
    rw [integral_fun_fst (f := fun x : ℝ => x - μ)]
    have := integral_sub ((memLp_id_gaussianReal (μ := μ) (v := V) 1).integrable le_rfl) (integrable_const μ)
    simp only [id] at this
    rw [this, integral_id_gaussianReal]; simp
  simp only [e]
  have a1 := i1.const_mul 2
  have a2 := (hx.integrable one_le_two).const_mul (2 * μ)
  have a3 := iW.const_mul 2
  rw [integral_sub (by exact (i2.add a1).sub a2) hx.integrable_sq, integral_sub (by exact i2.add a1) a2, integral_add i2 a1,
    integral_sub (by exact i2.add a3) is, integral_add i2 a3, integral_const_mul, integral_const_mul, integral_const_mul,
    h1, hW, hx1, hx2, hs]
  ring

end Credibility.ErrorEstimate
