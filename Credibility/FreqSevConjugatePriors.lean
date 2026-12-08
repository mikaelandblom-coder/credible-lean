import Credibility.FreqSevConjugate
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Analysis.Analytic.Binomial

/-!
# Conjugate beta priors: binomial–beta and negative binomial–beta posterior means

**Distribution layer** (Finding 72): this file assumes noise families, binomial or negative binomial
counts with a beta prior. Nothing in the core depends on it. Beside Poisson–gamma
(`FreqSevPoissonGamma`) it discharges the hypothesis `hpost` of `FreqSevConjugate` for the other
two conjugate members of the `(a, b, 0)` family.

**Shared part.** A parameter `p` with the beta density `Beta_{a,b}` (Mathlib's `betaPDF`) and a
count `N` with joint law `P(N = k, p ∈ A) = ∫_A Beta_{a,b}(x) q_k(x) dx`. If on `(0, 1)` the joint
density on `{N = k}` is `C_k · Beta_{s,t}`, then `P(N = k) = C_k`
(`measureReal_eq_of_betaMixture`) and `E[h(p); N = k] = C_k ∫ h · Beta_{s,t}`
(`setIntegral_comp_eq_of_betaMixture`); summing over `k`, `p ~ Beta(a, b)` (`map_eq_betaMeasure`).
The two moments needed are `∫ x Beta_{s,t} = s/(s + t)` (`mul_betaPDFReal`) and
`∫ (1 - x)/x Beta_{s,t} = t/(s - 1)` for `s > 1` (`odds_mul_betaPDFReal`), both from
`Γ(z + 1) = zΓ(z)`. The step from atoms to `E[· | N]` is the distribution-free
`condExp_comap_nat_eq_of_setIntegral`.

**Binomial–beta** (`condExp_eq_binomialBeta`). `m` policies with claim probability `p`, given
`p = x` the count is `Bin(m, x)` (Mathlib's `binomial`): `E[p | N] = (a + N)/(a + b + m)`.

**Negative binomial–beta** (to come). Given `p = x`, `N` is negative binomial
with size `ρ = rW` proportional to the volume `W`, `P(N = k) = (ρ + k - 1 choose k) x^ρ (1 - x)^k`
(`negBinomialPMF`; Mathlib has no negative binomial law with real size), mean `ρ(1 - x)/x`. The claim
rate per unit volume is `φ = r(1 - p)/p` and `E[φ | N] = r(b + N)/(a + rW - 1)`. This needs `a > 1`:
for `a ≤ 1`, `E φ = ∞` and the conditional expectation is not defined by the formula.

Jewell (1974); Diaconis & Ylvisaker (1979). A single power-series-family statement was not
attempted: the three instances share the atom lemma, and each family needs only its kernel algebra.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace Credibility
namespace FreqSev

section Beta

variable {s t : ℝ}

lemma betaPDFReal_nonneg (hs : 0 < s) (ht : 0 < t) (x : ℝ) : 0 ≤ betaPDFReal s t x := by
  by_cases hx : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos hx.1 hx.2 hs ht).le
  · simp [betaPDFReal, hx]

lemma betaPDFReal_of_not_mem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : betaPDFReal s t x = 0 := by
  simp [betaPDFReal, show ¬ (0 < x ∧ x < 1) from hx]

lemma betaPDF_of_not_mem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : betaPDF s t x = 0 := by
  simp [betaPDF, betaPDFReal_of_not_mem hx]

/-- The beta density integrates to one, as a real integral. -/
lemma integral_betaPDFReal (hs : 0 < s) (ht : 0 < t) : ∫ x, betaPDFReal s t x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (betaPDFReal_nonneg hs ht))
    (measurable_betaPDFReal s t).aestronglyMeasurable]
  change (∫⁻ x, betaPDF s t x).toReal = 1
  rw [lintegral_betaPDF_eq_one hs ht, ENNReal.toReal_one]

lemma integrable_betaPDFReal (hs : 0 < s) (ht : 0 < t) : Integrable (betaPDFReal s t) := by
  by_contra h
  have := integral_undef h
  rw [integral_betaPDFReal hs ht] at this
  exact one_ne_zero this

/-- `B(s + 1, t) = s/(s + t) · B(s, t)`. -/
lemma beta_add_one_left (hs : 0 < s) (ht : 0 < t) : beta (s + 1) t = s / (s + t) * beta s t := by
  unfold beta
  rw [add_right_comm, Gamma_add_one hs.ne', Gamma_add_one (by linarith : s + t ≠ 0)]
  have := Gamma_pos_of_pos (add_pos hs ht)
  field_simp

/-- `B(s - 1, t + 1) = t/(s - 1) · B(s, t)` for `s > 1`. -/
lemma beta_sub_one_add_one (hs : 1 < s) (ht : 0 < t) :
    beta (s - 1) (t + 1) = t / (s - 1) * beta s t := by
  unfold beta
  have e : s - 1 + (t + 1) = s + t := by ring
  have hG : Gamma s = (s - 1) * Gamma (s - 1) := by
    have := Gamma_add_one (by linarith : s - 1 ≠ 0)
    rwa [sub_add_cancel] at this
  rw [e, Gamma_add_one ht.ne', hG]
  have := Gamma_pos_of_pos (by linarith : 0 < s + t)
  have : s - 1 ≠ 0 := by linarith
  field_simp

/-- `x · Beta_{s,t}(x) = s/(s + t) · Beta_{s+1,t}(x)`. -/
lemma mul_betaPDFReal (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    x * betaPDFReal s t x = s / (s + t) * betaPDFReal (s + 1) t x := by
  by_cases hx : 0 < x ∧ x < 1
  · simp only [betaPDFReal, if_pos hx, beta_add_one_left hs ht, add_sub_cancel_right]
    rw [rpow_sub_one hx.1.ne' s]
    have := beta_pos hs ht
    have : 0 < x ^ s := rpow_pos_of_pos hx.1 s
    have : x ≠ 0 := hx.1.ne'
    field_simp
  · simp [betaPDFReal, hx]

/-- `(1 - x)/x · Beta_{s,t}(x) = t/(s - 1) · Beta_{s-1,t+1}(x)` for `s > 1`. -/
lemma odds_mul_betaPDFReal (hs : 1 < s) (ht : 0 < t) (x : ℝ) :
    (1 - x) / x * betaPDFReal s t x = t / (s - 1) * betaPDFReal (s - 1) (t + 1) x := by
  by_cases hx : 0 < x ∧ x < 1
  · simp only [betaPDFReal, if_pos hx, beta_sub_one_add_one hs ht, add_sub_cancel_right]
    have h1 : 0 < 1 - x := by linarith [hx.2]
    rw [show s - 1 - 1 = (s - 1) - 1 by ring, rpow_sub_one hx.1.ne' (s - 1),
      rpow_sub_one h1.ne' t]
    have := beta_pos (by linarith : 0 < s) ht
    have : 0 < x ^ (s - 1) := rpow_pos_of_pos hx.1 _
    have : 0 < (1 - x) ^ t := rpow_pos_of_pos h1 _
    have : s - 1 ≠ 0 := by linarith
    field_simp
  · simp [betaPDFReal, hx]

end Beta

section Mixture

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {p : Ω → ℝ} {N : Ω → ℕ}
  {a b : ℝ} {q : ℕ → ℝ → ℝ≥0∞}

/-- Given a beta-mixed joint law, the parameter restricted to `{N = k}` has density
`Beta_{a,b}(x) q_k(x)`. -/
lemma map_restrict_eq_withDensity_beta (hp : Measurable p) (k : ℕ)
    (hjoint : ∀ k A, MeasurableSet A →
      P ({ω | N ω = k} ∩ p ⁻¹' A) = ∫⁻ x in A, betaPDF a b x * q k x) :
    (P.restrict {ω | N ω = k}).map p = volume.withDensity (fun x => betaPDF a b x * q k x) := by
  ext A hA
  rw [Measure.map_apply hp hA, Measure.restrict_apply (hp hA), inter_comm, hjoint k A hA,
    withDensity_apply _ hA]

/-- **The parameter is beta distributed**: summing a beta-mixed joint law over the counts, when the
count law `q · x` sums to one for every `x ∈ (0, 1)`. -/
lemma map_eq_betaMeasure (hp : Measurable p) (hN : Measurable N) (hq : ∀ k, Measurable (q k))
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, ∑' k, q k x = 1)
    (hjoint : ∀ k A, MeasurableSet A →
      P ({ω | N ω = k} ∩ p ⁻¹' A) = ∫⁻ x in A, betaPDF a b x * q k x) :
    P.map p = betaMeasure a b := by
  ext A hA
  have hU : p ⁻¹' A = ⋃ k, {ω | N ω = k} ∩ p ⁻¹' A := by ext ω; simp
  rw [Measure.map_apply hp hA, hU, measure_iUnion, betaMeasure, withDensity_apply _ hA]
  · simp_rw [hjoint _ A hA]
    have hfm : ∀ k, Measurable fun x => betaPDF a b x * q k x := fun k =>
      (measurable_betaPDFReal a b).ennreal_ofReal.mul (hq k)
    rw [← lintegral_tsum fun k => (hfm k).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.tsum_mul_left]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [hsum x hx, mul_one]
    · rw [betaPDF_of_not_mem hx, zero_mul]
  · intro i j hij
    refine Disjoint.mono inter_subset_left inter_subset_left ?_
    exact Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj)
  · exact fun k => (hN (measurableSet_singleton k)).inter (hp hA)

/-- Under a beta-mixed joint law, `h(p)` is integrable when `h` is integrable against the beta
prior. -/
lemma integrable_comp_of_betaMixture (ha : 0 < a) (hb : 0 < b) (hp : Measurable p) (hN : Measurable N)
    (hq : ∀ k, Measurable (q k)) (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, ∑' k, q k x = 1)
    (hjoint : ∀ k A, MeasurableSet A →
      P ({ω | N ω = k} ∩ p ⁻¹' A) = ∫⁻ x in A, betaPDF a b x * q k x)
    {h : ℝ → ℝ} (hh : Measurable h) (hi : Integrable (fun x => h x * betaPDFReal a b x)) :
    Integrable (fun ω => h (p ω)) P := by
  refine (integrable_map_measure (μ := P) hh.aestronglyMeasurable hp.aemeasurable).1 ?_
  rw [map_eq_betaMeasure hp hN hq hsum hjoint, betaMeasure,
    integrable_withDensity_iff_integrable_smul' (f := betaPDF a b)
      (measurable_betaPDFReal a b).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : 0 < x ∧ x < 1
  · simp only [smul_eq_mul, betaPDF, ENNReal.toReal_ofReal (betaPDFReal_pos hx.1 hx.2 ha hb).le]
    ring
  · simp [betaPDF, betaPDFReal, hx]

/-- **A first moment on an atom.** If on `(0, 1)` the joint density on `{N = k}` is
`C · Beta_{s,t}`, then `E[h(p); N = k] = C ∫ h · Beta_{s,t}`. -/
lemma setIntegral_comp_eq_of_betaMixture (hp : Measurable p) (k : ℕ) (hqm : Measurable (q k))
    (hqt : ∀ x, q k x ≠ ∞) {C s t : ℝ}
    (hatom : ∀ x ∈ Ioo (0 : ℝ) 1, (betaPDF a b x * q k x).toReal = C * betaPDFReal s t x)
    (hjoint : ∀ k A, MeasurableSet A →
      P ({ω | N ω = k} ∩ p ⁻¹' A) = ∫⁻ x in A, betaPDF a b x * q k x)
    {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ ω in {ω | N ω = k}, h (p ω) ∂P = C * ∫ x, h x * betaPDFReal s t x := by
  have hfm : Measurable fun x => betaPDF a b x * q k x :=
    (measurable_betaPDFReal a b).ennreal_ofReal.mul hqm
  have hlt : ∀ᵐ x ∂(volume : Measure ℝ), betaPDF a b x * q k x < ∞ :=
    Filter.Eventually.of_forall fun x =>
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hqt x)).lt_top
  rw [← integral_map hp.aemeasurable hh.aestronglyMeasurable,
    map_restrict_eq_withDensity_beta hp k hjoint,
    integral_withDensity_eq_integral_toReal_smul hfm hlt, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [hatom x hx]; ring
  · rw [betaPDF_of_not_mem hx, zero_mul, ENNReal.toReal_zero, betaPDFReal_of_not_mem hx]
    ring

/-- **The mass of an atom**: if the joint density on `{N = k}` is `C · Beta_{s,t}`, then
`P(N = k) = C`. -/
lemma measureReal_eq_of_betaMixture (hp : Measurable p) (k : ℕ) (hqm : Measurable (q k))
    (hqt : ∀ x, q k x ≠ ∞) {C s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hatom : ∀ x ∈ Ioo (0 : ℝ) 1, (betaPDF a b x * q k x).toReal = C * betaPDFReal s t x)
    (hjoint : ∀ k A, MeasurableSet A →
      P ({ω | N ω = k} ∩ p ⁻¹' A) = ∫⁻ x in A, betaPDF a b x * q k x) :
    P.real {ω | N ω = k} = C := by
  have := setIntegral_comp_eq_of_betaMixture hp k hqm hqt hatom hjoint
    (h := fun _ => (1 : ℝ)) measurable_const
  simp only [setIntegral_const, smul_eq_mul, mul_one, one_mul, integral_betaPDFReal hs ht] at this
  exact this

end Mixture

section BinomialBeta

/-- The binomial law `Bin(m, x)` for a real `x`, clamped to `[0, 1]`. -/
lemma binomial_projIcc_singleton (m k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    binomial m (projIcc 0 1 zero_le_one x) {k}
      = ENNReal.ofReal (m.choose k * x ^ k * (1 - x) ^ (m - k)) := by
  rw [binomial_singleton, projIcc_of_mem _ hx]

lemma measurable_binomial_projIcc_singleton (m k : ℕ) :
    Measurable fun x : ℝ => binomial m (projIcc 0 1 zero_le_one x) {k} := by
  simp_rw [binomial_singleton]
  have hc : Continuous fun x : ℝ => ((projIcc (0 : ℝ) 1 zero_le_one x : unitInterval) : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  exact ENNReal.measurable_ofReal.comp
    ((continuous_const.mul (hc.pow k)).mul ((continuous_const.sub hc).pow _)).measurable

lemma tsum_binomial_singleton (m : ℕ) (x : unitInterval) : ∑' k, binomial m x {k} = 1 := by
  have := (binomial m x).tsum_indicator_apply_singleton univ MeasurableSet.univ
  simp only [indicator_univ, measure_univ] at this
  exact this

/-- On `(0, 1)` the binomial–beta joint density on `{N = k}` is
`C_k · Beta_{a+k, b+m-k}` with `C_k = (m choose k) B(a + k, b + m - k)/B(a, b)`. -/
lemma toReal_binomialBeta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    (betaPDF a b x * binomial m (projIcc 0 1 zero_le_one x) {k}).toReal
      = m.choose k * beta (a + k) (b + (m - k : ℕ)) / beta a b
        * betaPDFReal (a + k) (b + (m - k : ℕ)) x := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hx' : 0 < x ∧ x < 1 := hx
  have hB := beta_pos (by positivity : 0 < a + k) (by positivity : 0 < b + (m - k : ℕ))
  have hB0 := beta_pos ha hb
  rw [binomial_projIcc_singleton m k (Ioo_subset_Icc_self hx), ENNReal.toReal_mul, betaPDF,
    ENNReal.toReal_ofReal (betaPDFReal_nonneg ha hb x),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx.1.le _))
      (pow_nonneg h1.le _))]
  simp only [betaPDFReal, hx', and_self, if_true]
  rw [add_sub_right_comm, rpow_add hx.1, rpow_natCast, add_sub_right_comm (b : ℝ),
    rpow_add h1, rpow_natCast]
  field_simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {p : Ω → ℝ} {N : Ω → ℕ}
  {a b : ℝ}

/-- **Binomial–beta conjugacy: the posterior mean of the claim probability is
`(a + N)/(a + b + m)`.** Under binomial–beta: `m` policies, each with claim probability `p`; `p` has
the beta density with shapes `a, b > 0`, and given `p = x` the claim count `N` is binomial
`Bin(m, x)`. That is the joint law `P(N = k, p ∈ A) = ∫_A Beta_{a,b}(x) · Bin(m, x){k} dx` for every
`k` and measurable `A`. Then, given the counts `σ(N)`, `E[p | N] = (a + N)/(a + b + m)` almost
surely. -/
theorem condExp_eq_binomialBeta [IsFiniteMeasure P] (ha : 0 < a) (hb : 0 < b) (m : ℕ)
    (hp : Measurable p) (hN : Measurable N)
    (hjoint : ∀ (k : ℕ) (A : Set ℝ), MeasurableSet A →
      P ({ω | N ω = k} ∩ p ⁻¹' A)
        = ∫⁻ x in A, betaPDF a b x * binomial m (projIcc 0 1 zero_le_one x) {k}) :
    P[p | MeasurableSpace.comap N ⊤] =ᵐ[P] fun ω => (a + N ω) / (a + b + m) := by
  have hq := measurable_binomial_projIcc_singleton m
  have hsum : ∀ x ∈ Ioo (0 : ℝ) 1, ∑' k, binomial m (projIcc 0 1 zero_le_one x) {k} = 1 :=
    fun x _ => tsum_binomial_singleton m _
  have hqt : ∀ k x, binomial m (projIcc 0 1 zero_le_one x) {k} ≠ ∞ := fun _ _ => measure_ne_top _ _
  have hint : Integrable p P := by
    refine integrable_comp_of_betaMixture (h := id) ha hb hp hN hq hsum hjoint measurable_id ?_
    refine ((integrable_betaPDFReal (s := a + 1) (by linarith) hb).const_mul (a / (a + b))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [id, mul_betaPDFReal ha hb]
  refine condExp_comap_nat_eq_of_setIntegral (fun k : ℕ => (a + k) / (a + b + m)) hN hint
    fun k => ?_
  have hs : 0 < a + k := by positivity
  have ht : 0 < b + (m - k : ℕ) := by positivity
  have hatom := fun x (hx : x ∈ Ioo (0 : ℝ) 1) => toReal_binomialBeta ha hb m k hx
  have e := setIntegral_comp_eq_of_betaMixture (h := id) hp k (hq k) (hqt k) hatom hjoint
    measurable_id
  simp only [id] at e
  rw [e, measureReal_eq_of_betaMixture hp k (hq k) (hqt k) hs ht hatom hjoint]
  simp only [mul_betaPDFReal hs ht, integral_const_mul,
    integral_betaPDFReal (s := a + k + 1) (by linarith) ht,
    mul_one]
  by_cases hk : k ≤ m
  · rw [Nat.cast_sub hk]
    have : a + k + (b + (m - k)) = a + b + m := by ring
    rw [this]
    ring
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hk)]
    simp

/-- **`hpost` under binomial–beta**: the posterior mean is affine in the count,
`E[p | N] = α₀ + α₁N` with `α₀ = a/(a + b + m)`, `α₁ = 1/(a + b + m)`. -/
theorem condExp_eq_affine_binomialBeta [IsFiniteMeasure P] (ha : 0 < a) (hb : 0 < b) (m : ℕ)
    (hp : Measurable p) (hN : Measurable N)
    (hjoint : ∀ (k : ℕ) (A : Set ℝ), MeasurableSet A →
      P ({ω | N ω = k} ∩ p ⁻¹' A)
        = ∫⁻ x in A, betaPDF a b x * binomial m (projIcc 0 1 zero_le_one x) {k}) :
    P[p | MeasurableSpace.comap N ⊤] =ᵐ[P]
      fun ω => a / (a + b + m) + 1 / (a + b + m) * (N ω : ℝ) := by
  filter_upwards [condExp_eq_binomialBeta ha hb m hp hN hjoint] with ω h
  rw [h]
  ring

/-- **Under binomial–beta, `(a + N)/(a + b + m)` is the Bühlmann–Straub frequency**: it beats every
predictor `c₀ + c₁N` affine in the count. `integral_sq_sub_le_affine_of_condExp` with `hpost`
discharged by `condExp_eq_affine_binomialBeta`. -/
theorem integral_sq_sub_le_affine_of_binomialBeta [IsProbabilityMeasure P] (ha : 0 < a)
    (hb : 0 < b) (m : ℕ) (hp : Measurable p) (hN : Measurable N)
    (hjoint : ∀ (k : ℕ) (A : Set ℝ), MeasurableSet A →
      P ({ω | N ω = k} ∩ p ⁻¹' A)
        = ∫⁻ x in A, betaPDF a b x * binomial m (projIcc 0 1 zero_le_one x) {k})
    (hF : MemLp p 2 P) (hN2 : MemLp (fun ω => (N ω : ℝ)) 2 P) (c₀ c₁ : ℝ) :
    ∫ ω, (a / (a + b + m) + 1 / (a + b + m) * (N ω : ℝ) - p ω) ^ 2 ∂P
      ≤ ∫ ω, (c₀ + c₁ * (N ω : ℝ) - p ω) ^ 2 ∂P := by
  have hm : MeasurableSpace.comap N ⊤ ≤ mΩ := by
    rintro s ⟨A, -, rfl⟩
    exact hN (Set.to_countable A).measurableSet
  have hNm : StronglyMeasurable[MeasurableSpace.comap N ⊤] fun ω => (N ω : ℝ) :=
    ((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp (comap_measurable N)).stronglyMeasurable
  exact integral_sq_sub_le_affine_of_condExp hm hNm
    (condExp_eq_affine_binomialBeta ha hb m hp hN hjoint) hF hN2

end BinomialBeta

end FreqSev
end Credibility
