import Credibility.Core.Blend
import Credibility.Price.NoiseMisstated
import Credibility.ForMathlib.BigOperators.Chebyshev
import Credibility.ForMathlib.BigOperators.SampleVariance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Moments.Covariance

/-!
# Volume `w` or `w·p` for young accident years (Finding 201)

One company, accident years `t` with premium `w t > 0` and developed share `p t > 0`. The
chain-ladder loss ratio of year `t` has noise variance `s t = A + φ/(w t · p t)` about the
company's level, uncorrelated between years: `A` the year's own part, the rest cell noise. The
company's mean is a weighted mean of the years. Two rules: weights `w` and weights `w·p`.

* `meanVar v s`: error variance of the mean with weights `v` (`variance_weightedMean`). It is linear
  in `s`, so each rule is described by two numbers, its value at `s = 1` and at `s = 1/(w p)`.
* **Border** (`meanVar_lt_iff`, `meanVar_volume_lt_iff`): `w` beats `w·p` iff
  `φ·(J_w − J_wp) < A·(H_wp − H_w)`, `H v = Σv²/(Σv)²`. No border when `H_wp ≤ H_w`: then `w·p` is
  never worse, whatever `A` (`meanVar_volume_mul_le_of_le`; `growing_company`). It exists when
  premium and developed share are similarly ordered (`sum_sq_volume_le_of_monovary`). Equal
  premiums: `meanVar_const_lt_iff`, the hand result of `notes/roadmap.md` §2r.
* **Credibility factor** (`rateErr_volume_le`): one noise level fitted within companies (its mean),
  equal premiums over the years, every company with the same years and the same pattern: `w·p` gives every company at least as much credibility as `w`, and
  for a company at least as large as the average and above its border `w` has the smaller error of
  the whole rate. Neither half holds for all companies: `small_company`, `below_border`.
* **Ratio `A/φ` not known**: a rule is within the factor `C` of the best weights for all `A`, `φ` iff it
  is at the two ends (`meanVar_le_mul_bestVar_iff`); with equal premiums the ends compare by the
  third and fourth moments of `p` (`worst_sub_worst`). A guess of `A/φ` that is too low is
  never worse than `w·p` for the company's mean, if the form of the year part is right
  (`meanVar_guess_le`, `meanVar_lowGuess_le`).

Second moments only; `p`, `τ²` and the portfolio mean are given numbers. No effects shared between
companies or years.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility.VolumeRule

variable {ι : Type*} [Fintype ι]

/-- The error variance of the mean with weights `v ∝`, for uncorrelated noise with variances `s`. -/
noncomputable def meanVar (v s : ι → ℝ) : ℝ := (∑ t, v t ^ 2 * s t) / (∑ t, v t) ^ 2

/-- The smallest error variance, `1/Σ(1/s)`. -/
noncomputable def bestVar (s : ι → ℝ) : ℝ := (∑ t, (s t)⁻¹)⁻¹

/-- The noise of a year: own part `A`, cell noise `φ/(w p)`. -/
noncomputable def yearVar (A φ : ℝ) (w p : ι → ℝ) : ι → ℝ := fun t => A + φ * (w t * p t)⁻¹

/-- What the usual one-noise-level estimate within a company, `Σ v (X − X̄)²/(T − 1)`, has as its mean
(`integral_withinSS`). -/
noncomputable def within (v s : ι → ℝ) : ℝ :=
  (∑ t, v t * s t - (∑ t, v t) * meanVar v s) / ((Fintype.card ι : ℝ) - 1)

/-! ### These are the moments of random variables -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem variance_weightedSum [DecidableEq ι] {e : ι → Ω → ℝ} (he : ∀ t, MemLp (e t) 2 P)
    (hc : ∀ t u, t ≠ u → cov[e t, e u; P] = 0) (v : ι → ℝ) :
    Var[fun ω => ∑ t, v t * e t ω; P] = ∑ t, v t ^ 2 * Var[e t; P] := by
  have h : (fun ω => ∑ t, v t * e t ω) = ∑ t, (fun ω => v t * e t ω) := by
    funext ω; simp
  rw [h, variance_sum fun t => (he t).const_mul (v t)]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single t]
  · rw [covariance_const_mul_left, covariance_const_mul_right, covariance_self (he t).aemeasurable]
    ring
  · intro u _ hu
    rw [covariance_const_mul_left, covariance_const_mul_right, hc t u hu.symm]; ring
  · simp

/-- `meanVar` is the variance of the weighted mean. -/
theorem variance_weightedMean [DecidableEq ι] {e : ι → Ω → ℝ} (he : ∀ t, MemLp (e t) 2 P)
    (hc : ∀ t u, t ≠ u → cov[e t, e u; P] = 0) (v : ι → ℝ) :
    Var[fun ω => (∑ t, v t * e t ω) / ∑ t, v t; P] = meanVar v fun t => Var[e t; P] := by
  have : (fun ω => (∑ t, v t * e t ω) / ∑ t, v t)
      = fun ω => (∑ t, v t)⁻¹ * ∑ t, v t * e t ω := by funext ω; ring
  rw [this, variance_const_mul, variance_weightedSum he hc, meanVar, div_eq_mul_inv]
  ring

/-- **The within-company estimate of one noise level has the mean `within v s`**, for years with one
mean `m`, uncorrelated, with any variances. -/
theorem integral_withinSS [DecidableEq ι] {X : ι → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hc : ∀ t u, t ≠ u → cov[X t, X u; P] = 0) {m : ℝ} (hm : ∀ t, ∫ ω, X t ω ∂P = m)
    {v : ι → ℝ} (hv : ∑ t, v t ≠ 0) :
    ∫ ω, (∑ t, v t * (X t ω - (∑ u, v u * X u ω) / ∑ u, v u) ^ 2)
        / ((Fintype.card ι : ℝ) - 1) ∂P = within v fun t => Var[X t; P] := by
  set V := ∑ t, v t with hV
  have hpt : ∀ ω, ∑ t, v t * (X t ω - (∑ u, v u * X u ω) / V) ^ 2
      = ∑ t, v t * (X t ω - m) ^ 2 - V⁻¹ * (∑ t, v t * X t ω - V * m) ^ 2 := by
    intro ω
    have e1 : ∀ c : ℝ, ∑ t, v t * (X t ω - c) ^ 2
        = ∑ t, v t * X t ω ^ 2 - 2 * c * ∑ t, v t * X t ω + c ^ 2 * V := by
      intro c
      rw [hV, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by ring
    rw [e1, e1]; field_simp; ring
  have hS : MemLp (fun ω => ∑ t, v t * X t ω) 2 P :=
    memLp_finsetSum _ fun t _ => (hX t).const_mul (v t)
  have hSm : ∫ ω, ∑ t, v t * X t ω ∂P = V * m := by
    rw [integral_finsetSum _ fun t _ => ((hX t).const_mul (v t)).integrable (by norm_num)]
    simp only [integral_const_mul, hm, ← sum_mul, hV]
  have hvar : ∀ t, ∫ ω, (X t ω - m) ^ 2 ∂P = Var[X t; P] := fun t => by
    rw [variance_eq_integral (hX t).aemeasurable, hm t]
  have hvarS : ∫ ω, (∑ t, v t * X t ω - V * m) ^ 2 ∂P = ∑ t, v t ^ 2 * Var[X t; P] := by
    rw [← variance_weightedSum hX hc, variance_eq_integral hS.aemeasurable, hSm]
  have i1 : ∀ t ∈ (univ : Finset ι), Integrable (fun ω => v t * (X t ω - m) ^ 2) P := fun t _ =>
    (((hX t).sub (memLp_const m)).integrable_sq).const_mul _
  have i2 : Integrable (fun ω => V⁻¹ * (∑ t, v t * X t ω - V * m) ^ 2) P :=
    ((hS.sub (memLp_const (V * m))).integrable_sq).const_mul _
  rw [integral_div]
  simp only [hpt]
  rw [integral_sub (integrable_finsetSum _ i1) i2, integral_finsetSum _ i1]
  simp only [integral_const_mul, hvar, hvarS]
  rw [within, meanVar, ← hV]
  congr 2
  field_simp

end Moments

/-! ### The border for the company's mean -/

lemma meanVar_add (v a b : ι → ℝ) (A φ : ℝ) :
    meanVar v (fun t => A * a t + φ * b t) = A * meanVar v a + φ * meanVar v b := by
  simp only [meanVar, mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun t _ => by ring

lemma meanVar_yearVar (v w p : ι → ℝ) (A φ : ℝ) :
    meanVar v (yearVar A φ w p)
      = A * meanVar v (fun _ => 1) + φ * meanVar v (fun t => (w t * p t)⁻¹) := by
  rw [← meanVar_add]; simp only [mul_one]; rfl

/-- **The border, for any two rules and any two parts of the noise.** -/
theorem meanVar_lt_iff (v v' a b : ι → ℝ) (A φ : ℝ) :
    meanVar v (fun t => A * a t + φ * b t) < meanVar v' (fun t => A * a t + φ * b t)
      ↔ φ * (meanVar v b - meanVar v' b) < A * (meanVar v' a - meanVar v a) := by
  rw [meanVar_add, meanVar_add]
  constructor <;> intro h <;> linarith

variable [Nonempty ι]

/-- No weights do better than `1/s`: `1/Σ(1/s) ≤ Σv²s/(Σv)²`. -/
theorem bestVar_le_meanVar {v s : ι → ℝ} (hs : ∀ t, 0 < s t) (hv : ∑ t, v t ≠ 0) :
    bestVar s ≤ meanVar v s := by
  have hS : 0 < ∑ t, (s t)⁻¹ := sum_pos (fun t _ => inv_pos.2 (hs t)) univ_nonempty
  have hV : 0 < (∑ t, v t) ^ 2 := by positivity
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := v) (f := fun t => v t ^ 2 * s t)
    (g := fun t => (s t)⁻¹) (fun t _ => mul_nonneg (sq_nonneg _) (hs t).le)
    (fun t _ => (inv_pos.2 (hs t)).le)
    (fun t _ => by have := (hs t).ne'; exact le_of_eq (by field_simp))
  rw [bestVar, meanVar, inv_eq_one_div, div_le_div_iff₀ hS hV]
  linarith

omit [Nonempty ι] in
/-- The weights `1/s` reach it. -/
theorem meanVar_inv {s : ι → ℝ} (hs : ∀ t, s t ≠ 0) : meanVar (fun t => (s t)⁻¹) s = bestVar s := by
  have : ∀ t, (s t)⁻¹ ^ 2 * s t = (s t)⁻¹ := fun t => by have := hs t; field_simp
  simp only [meanVar, bestVar, this]
  by_cases h : ∑ t, (s t)⁻¹ = 0
  · simp [h]
  · field_simp

variable {w p : ι → ℝ}

/-- On the cell noise alone `w·p` is the best rule. -/
theorem meanVar_volume_mul_cell_le (hw : ∀ t, 0 < w t) (hp : ∀ t, 0 < p t) {v : ι → ℝ}
    (hv : ∑ t, v t ≠ 0) :
    meanVar (fun t => w t * p t) (fun t => (w t * p t)⁻¹) ≤ meanVar v (fun t => (w t * p t)⁻¹) := by
  have hpos : ∀ t, 0 < (w t * p t)⁻¹ := fun t => inv_pos.2 (mul_pos (hw t) (hp t))
  have h := meanVar_inv (s := fun t => (w t * p t)⁻¹) fun t => (hpos t).ne'
  simp only [inv_inv] at h
  rw [h]
  exact bestVar_le_meanVar hpos hv

omit [Nonempty ι] in
/-- **Question 1, any premiums**: `w` beats `w·p` for the company's mean iff the year part `A` times
what `w` gains on it exceeds `φ` times what `w` loses on the cell noise. -/
theorem meanVar_volume_lt_iff (w p : ι → ℝ) (A φ : ℝ) :
    meanVar w (yearVar A φ w p) < meanVar (fun t => w t * p t) (yearVar A φ w p)
      ↔ φ * (meanVar w (fun t => (w t * p t)⁻¹)
            - meanVar (fun t => w t * p t) (fun t => (w t * p t)⁻¹))
          < A * (meanVar (fun t => w t * p t) (fun _ => 1) - meanVar w (fun _ => 1)) := by
  rw [meanVar_yearVar, meanVar_yearVar]
  constructor <;> intro h <;> linarith

/-- **No border**: if the volumes `w·p` are spread at least as evenly over the years as the premiums
(`Σ(wp)²/(Σwp)² ≤ Σw²/(Σw)²`), then `w·p` is never worse than `w`, however large the year part. -/
theorem meanVar_volume_mul_le_of_le (hw : ∀ t, 0 < w t) (hp : ∀ t, 0 < p t)
    (h : meanVar (fun t => w t * p t) (fun _ => 1) ≤ meanVar w (fun _ => 1))
    {A φ : ℝ} (hA : 0 ≤ A) (hφ : 0 ≤ φ) :
    meanVar (fun t => w t * p t) (yearVar A φ w p) ≤ meanVar w (yearVar A φ w p) := by
  have hW : ∑ t, w t ≠ 0 := (sum_pos (fun t _ => hw t) univ_nonempty).ne'
  rw [meanVar_yearVar, meanVar_yearVar]
  exact add_le_add (mul_le_mul_of_nonneg_left h hA)
    (mul_le_mul_of_nonneg_left (meanVar_volume_mul_cell_le hw hp hW) hφ)

/-- **When larger premiums go with more developed years** (equal premiums included), `w` is at least as good
on the year part, so a border exists unless the two sides are equal: `Σw²/(Σw)² ≤ Σ(wp)²/(Σwp)²`. -/
theorem sum_sq_volume_le_of_monovary (hw : ∀ t, 0 < w t) (hp : ∀ t, 0 < p t)
    (hmono : ∀ t u, 0 ≤ (w t - w u) * (p t - p u)) :
    meanVar w (fun _ => 1) ≤ meanVar (fun t => w t * p t) (fun _ => 1) := by
  have hW : 0 < ∑ t, w t := sum_pos (fun t _ => hw t) univ_nonempty
  have hWP : 0 < ∑ t, w t * p t := sum_pos (fun t _ => mul_pos (hw t) (hp t)) univ_nonempty
  -- weighted Chebyshev with weights `w` for `w` and `p²`
  have hC := sum_sum_mul_mul_sub_mul_sub univ w w (fun t => p t ^ 2)
  have hCn : 0 ≤ ∑ i, ∑ l, w i * w l * ((w i - w l) * (p i ^ 2 - p l ^ 2)) :=
    sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (mul_pos (hw i) (hw l)).le (by
      have := mul_nonneg (hmono i l) (add_pos (hp i) (hp l)).le
      calc (0 : ℝ) ≤ _ := this
        _ = _ := by ring)
  have hS := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun t => w t * p t) (f := w)
    (g := fun t => w t * p t ^ 2) (fun t _ => (hw t).le)
    (fun t _ => mul_nonneg (hw t).le (sq_nonneg _)) (fun t _ => le_of_eq (by ring))
  have e1 : ∑ t, w t * w t * p t ^ 2 = ∑ t, (w t * p t) ^ 2 := sum_congr rfl fun t _ => by ring
  have e2 : ∑ t, w t * w t = ∑ t, w t ^ 2 := sum_congr rfl fun t _ => by ring
  rw [e1, e2] at hC
  have hC' : (∑ t, w t ^ 2) * (∑ t, w t * p t ^ 2) ≤ (∑ t, w t) * ∑ t, (w t * p t) ^ 2 := by linarith
  have hsq : 0 ≤ ∑ t, w t ^ 2 := sum_nonneg fun t _ => sq_nonneg _
  simp only [meanVar, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ t, w t ^ 2) * (∑ t, w t * p t) ^ 2
      ≤ (∑ t, w t ^ 2) * ((∑ t, w t) * ∑ t, w t * p t ^ 2) := mul_le_mul_of_nonneg_left hS hsq
    _ = (∑ t, w t) * ((∑ t, w t ^ 2) * ∑ t, w t * p t ^ 2) := by ring
    _ ≤ (∑ t, w t) * ((∑ t, w t) * ∑ t, (w t * p t) ^ 2) := mul_le_mul_of_nonneg_left hC' hW.le
    _ = _ := by ring

/-- **A growing company without a border**: premiums `1, 2`, developed shares `1, 1/2`. `w·p` is
strictly better for every `A ≥ 0`, `φ > 0`. -/
theorem growing_company {A φ : ℝ} (hA : 0 ≤ A) (hφ : 0 < φ) :
    meanVar (fun t => (![1, 2] : Fin 2 → ℝ) t * (![1, 1 / 2] : Fin 2 → ℝ) t)
        (yearVar A φ ![1, 2] ![1, 1 / 2])
      < meanVar ![1, 2] (yearVar A φ ![1, 2] ![1, 1 / 2]) := by
  simp only [meanVar, yearVar, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num
  linarith

/-- **A year part that falls with the premium, `a/w`: a border always exists**, for any premiums:
plain volume `w` is then the best rule on the year part. -/
theorem meanVar_volume_invVolume_le (hw : ∀ t, 0 < w t) {v : ι → ℝ} (hv : ∑ t, v t ≠ 0) :
    meanVar w (fun t => (w t)⁻¹) ≤ meanVar v (fun t => (w t)⁻¹) := by
  have h := meanVar_inv (s := fun t => (w t)⁻¹) fun t => (inv_pos.2 (hw t)).ne'
  simp only [inv_inv] at h
  rw [h]
  exact bestVar_le_meanVar (fun t => inv_pos.2 (hw t)) hv

/-! ### Equal premiums -/

section EqualPremiums

omit [Nonempty ι] in
lemma meanVar_const {x : ℝ} (hx : x ≠ 0) (s : ι → ℝ) :
    meanVar (fun _ => x) s = (∑ t, s t) / (Fintype.card ι : ℝ) ^ 2 := by
  simp only [meanVar, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  by_cases h : (Fintype.card ι : ℝ) = 0
  · simp [h]
  · field_simp

omit [Nonempty ι] in
lemma meanVar_const_mul {x : ℝ} (hx : x ≠ 0) (v s : ι → ℝ) :
    meanVar (fun t => x * v t) s = meanVar v s := by
  have : ∀ t, (x * v t) ^ 2 * s t = x ^ 2 * (v t ^ 2 * s t) := fun t => by ring
  rw [meanVar, meanVar]
  simp only [this]
  rw [← mul_sum, ← mul_sum, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hx)

/-- `1/T ≤ Σv²/(Σv)²`: equal weights spread the most evenly. -/
lemma inv_card_le_meanVar_one {v : ι → ℝ} (hv : ∑ t, v t ≠ 0) :
    ((Fintype.card ι : ℝ))⁻¹ ≤ meanVar v (fun _ => 1) := by
  simpa [bestVar] using bestVar_le_meanVar (s := fun _ : ι => (1 : ℝ)) (fun _ => one_pos) hv

/-- **The hand result of §2r**: equal premiums `x`, shares not all equal; `m₁`, `m₂`, `m₋` the means of
`p`, `p²`, `1/p`. Volume `w` beats `w·p` iff `(m₋ − 1/m₁)/(m₂/m₁² − 1) < A/(φ/x)`. -/
theorem meanVar_const_lt_iff (hp : ∀ t, 0 < p t) (hne : ∃ t u, p t ≠ p u) {x A φ : ℝ}
    (hx : 0 < x) (hφ : 0 < φ) :
    meanVar (fun _ => x) (yearVar A φ (fun _ => x) p)
        < meanVar (fun t => x * p t) (yearVar A φ (fun _ => x) p)
      ↔ ((∑ t, (p t)⁻¹) / Fintype.card ι - ((∑ t, p t) / Fintype.card ι)⁻¹)
          / ((∑ t, p t ^ 2) / Fintype.card ι / ((∑ t, p t) / Fintype.card ι) ^ 2 - 1)
        < A / (φ / x) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hP : 0 < ∑ t, p t := sum_pos (fun t _ => hp t) univ_nonempty
  have hL := card_mul_sum_sq_sub_sq_sum (univ : Finset ι) p
  have hgap : 0 < (Fintype.card ι : ℝ) * ∑ t, p t ^ 2 - (∑ t, p t) ^ 2 := by
    rw [card_univ] at hL
    rw [hL]
    obtain ⟨t, u, htu⟩ := hne
    refine mul_pos (by norm_num) (sum_pos' (fun i _ => sum_nonneg fun l _ => sq_nonneg _)
      ⟨t, mem_univ _, sum_pos' (fun l _ => sq_nonneg _) ⟨u, mem_univ _, ?_⟩⟩)
    exact sq_pos_of_ne_zero (sub_ne_zero.2 htu)
  have key := meanVar_volume_lt_iff (fun _ : ι => x) p A φ
  rw [key]
  have e1 : meanVar (fun _ : ι => x) (fun t => (x * p t)⁻¹)
      = x⁻¹ * (∑ t, (p t)⁻¹) / (Fintype.card ι : ℝ) ^ 2 := by
    rw [meanVar_const hx.ne']; simp only [mul_inv, ← mul_sum]
  have e2 : meanVar (fun t => x * p t) (fun t => (x * p t)⁻¹) = x⁻¹ * (∑ t, p t)⁻¹ := by
    have h := meanVar_inv (s := fun t => (x * p t)⁻¹) fun t => (inv_pos.2 (mul_pos hx (hp t))).ne'
    simp only [inv_inv] at h
    rw [h, bestVar]; simp only [inv_inv, ← mul_sum, mul_inv]
  have e3 : meanVar (fun t => x * p t) (fun _ => 1) = (∑ t, p t ^ 2) / (∑ t, p t) ^ 2 := by
    rw [meanVar_const_mul hx.ne']; simp [meanVar]
  have e4 : meanVar (fun _ : ι => x) (fun _ => 1) = (Fintype.card ι : ℝ)⁻¹ := by
    rw [meanVar_const hx.ne']; simp; field_simp
  rw [e1, e2, e3, e4]
  set n : ℝ := (Fintype.card ι : ℝ)
  set S1 := ∑ t, p t
  set S2 := ∑ t, p t ^ 2
  set I := ∑ t, (p t)⁻¹
  have hD : 0 < S2 / n / (S1 / n) ^ 2 - 1 := by
    have : S2 / n / (S1 / n) ^ 2 - 1 = (n * S2 - S1 ^ 2) / S1 ^ 2 := by field_simp
    rw [this]; positivity
  rw [div_lt_div_iff₀ hD (div_pos hφ hx)]
  have l : (I / n - (S1 / n)⁻¹) * (φ / x)
      = n * (φ * (x⁻¹ * I / n ^ 2 - x⁻¹ * S1⁻¹)) := by field_simp
  have r : A * (S2 / n / (S1 / n) ^ 2 - 1) = n * (A * (S2 / S1 ^ 2 - n⁻¹)) := by field_simp
  rw [l, r]
  exact (mul_lt_mul_iff_of_pos_left hn).symm

end EqualPremiums

/-! ### The whole credibility rate, with one noise level -/

/-- The error of the rate `z X̄ + (1 − z) μ` for the company's level: known portfolio mean, variance
`τ²` of the levels, error variance `E` of the company's mean. -/
def rateErr (τ2 E z : ℝ) : ℝ := (1 - z) ^ 2 * τ2 + z ^ 2 * E

/-- It is the thesis's blend error, eq. (6), with a known portfolio mean. -/
theorem rateErr_eq_errVar (τ2 E z : ℝ) :
    rateErr τ2 E z = BlendMoments.errVar ⟨τ2 + E, 0, τ2, 0, τ2, 0⟩ z := by
  simp only [rateErr, BlendMoments.errVar]; ring

/-- **More error in the mean and more credibility than the other rule, which already gives too much,
cannot pay**: if `b ≤ a ≤ E₀ ≤ E₁`, the rate with error variance `E₁` stated as `b` is no better than the
rate with `E₀` stated as `a`. -/
theorem rateErr_le_of_stated_le {τ2 a b E₀ E₁ : ℝ} (hτ : 0 < τ2) (hb : 0 ≤ b) (hba : b ≤ a)
    (ha : a ≤ E₀) (hE : E₀ ≤ E₁) :
    rateErr τ2 E₀ (NoiseMisstated.zOf τ2 a) ≤ rateErr τ2 E₁ (NoiseMisstated.zOf τ2 b) := by
  set z₀ := NoiseMisstated.zOf τ2 a with h₀
  set z₁ := NoiseMisstated.zOf τ2 b with h₁
  have ha0 : 0 ≤ a := hb.trans hba
  have hz : z₀ ≤ z₁ := div_le_div_of_nonneg_left hτ.le (by linarith) (by linarith)
  have hz0 : z₀ * (τ2 + a) = τ2 := div_mul_cancel₀ _ (by positivity)
  have hz00 : 0 ≤ z₀ := div_nonneg hτ.le (by linarith)
  have hge : τ2 ≤ z₀ * (τ2 + E₀) := by nlinarith
  have hs : 0 ≤ (z₁ - z₀) * ((z₁ + z₀) * (τ2 + E₀) - 2 * τ2) :=
    mul_nonneg (by linarith) (by
      have := mul_nonneg (sub_nonneg.2 hz) (by linarith : (0 : ℝ) ≤ τ2 + E₀)
      linarith)
  have hm : z₁ ^ 2 * E₀ ≤ z₁ ^ 2 * E₁ := mul_le_mul_of_nonneg_left hE (sq_nonneg _)
  unfold rateErr
  nlinarith

omit [Nonempty ι] in
/-- **Equal weights get their own error right**: with equal premiums the within-company estimate for
plain volume has exactly the mean that makes the stated error variance `ν/(T·x)` true, for **every**
set of yearly variances `s`, not only `A + φ/(w p)`. -/
theorem within_const (hn : 1 < Fintype.card ι) {x : ℝ} (hx : x ≠ 0) (s : ι → ℝ) :
    within (fun _ => x) s = (∑ _t : ι, x) * meanVar (fun _ => x) s := by
  have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h0 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  rw [within, meanVar_const hx]
  simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- For volume `w·p`: `A·Σwp·(1 − H)/(T − 1) + φ`. -/
theorem within_volume_mul (hn : 1 < Fintype.card ι) (hw : ∀ t, 0 < w t) (hp : ∀ t, 0 < p t)
    (A φ : ℝ) :
    within (fun t => w t * p t) (yearVar A φ w p)
      = A * ((∑ t, w t * p t) * (1 - meanVar (fun t => w t * p t) (fun _ => 1))
          / ((Fintype.card ι : ℝ) - 1)) + φ := by
  have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h0 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hS : 0 < ∑ t, w t * p t := sum_pos (fun t _ => mul_pos (hw t) (hp t)) univ_nonempty
  have hpos : ∀ t, (w t * p t)⁻¹ ≠ 0 := fun t => (inv_pos.2 (mul_pos (hw t) (hp t))).ne'
  have e := meanVar_inv (s := fun t => (w t * p t)⁻¹) hpos
  simp only [inv_inv, bestVar] at e
  have e2 : ∑ t, w t * p t * yearVar A φ w p t = A * ∑ t, w t * p t + φ * Fintype.card ι := by
    have : ∀ t, w t * p t * yearVar A φ w p t = A * (w t * p t) + φ := fun t => by
      have := (mul_pos (hw t) (hp t)).ne'
      unfold yearVar; rw [mul_add, mul_left_comm (w t * p t) φ, mul_inv_cancel₀ this]; ring
    simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]; ring
  rw [within, meanVar_yearVar, e, e2]
  field_simp
  ring

/-- **The noise level fitted for `w·p` is too low for the company it is fitted on**, for any premiums:
the stated error variance is at most the true one, so the company gets too much credibility. -/
theorem within_volume_mul_le (hn : 1 < Fintype.card ι) (hw : ∀ t, 0 < w t) (hp : ∀ t, 0 < p t)
    {A φ : ℝ} (hA : 0 ≤ A) :
    within (fun t => w t * p t) (yearVar A φ w p)
      ≤ (∑ t, w t * p t) * meanVar (fun t => w t * p t) (yearVar A φ w p) := by
  have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hS : 0 < ∑ t, w t * p t := sum_pos (fun t _ => mul_pos (hw t) (hp t)) univ_nonempty
  have hH := inv_card_le_meanVar_one hS.ne'
  have e := meanVar_inv (s := fun t => (w t * p t)⁻¹) fun t =>
    (inv_pos.2 (mul_pos (hw t) (hp t))).ne'
  simp only [inv_inv, bestVar] at e
  rw [within_volume_mul hn hw hp, meanVar_yearVar, e]
  set H := meanVar (fun t => w t * p t) (fun _ => 1)
  set S := ∑ t, w t * p t
  have hg : S * (1 - H) / ((Fintype.card ι : ℝ) - 1) ≤ S * H := by
    rw [div_le_iff₀ (by linarith), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hS.le
    have : 1 ≤ H * Fintype.card ι := by
      rwa [inv_le_iff_one_le_mul₀ (by linarith)] at hH
    linarith
  have h3 : S * (A * H + φ * S⁻¹) = A * (S * H) + φ := by field_simp
  rw [h3]
  linarith [mul_le_mul_of_nonneg_left hg hA]

section Portfolio

variable {J : Type*} [Fintype J] [Nonempty J]

/-- The one noise level of a portfolio: the average of the companies' within-company estimates (all with
the same number of years), in the mean. Company `j` has premium `W j` every year; `r` gives the
weights of a unit premium: `1` for plain volume, `p` for `w·p`. -/
noncomputable def oneLevel (r p : ι → ℝ) (W : J → ℝ) (A φ : ℝ) : ℝ :=
  (∑ j, within (fun t => W j * r t) (yearVar A φ (fun _ => W j) p)) / Fintype.card J

/-- The credibility factor that company `k` gets from it: `τ²/(τ² + ν/V)`, `V` its volume. -/
noncomputable def oneLevelZ (r p : ι → ℝ) (W : J → ℝ) (A φ τ2 : ℝ) (k : J) : ℝ :=
  NoiseMisstated.zOf τ2 (oneLevel r p W A φ / ∑ t, W k * r t)

omit [Nonempty ι] in
lemma oneLevel_volume (hn : 1 < Fintype.card ι) {W : J → ℝ} (hW : ∀ j, 0 < W j) (A φ : ℝ) :
    oneLevel (fun _ => 1) p W A φ
      = A * ((∑ j, W j) / Fintype.card J) + φ * ((∑ t, (p t)⁻¹) / Fintype.card ι) := by
  have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h2 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : ∀ j, within (fun _ : ι => W j * 1) (yearVar A φ (fun _ => W j) p)
      = A * W j + φ * ((∑ t, (p t)⁻¹) / Fintype.card ι) := fun j => by
    have hj := (hW j).ne'
    simp only [mul_one]
    rw [within_const hn hj, meanVar_const hj]
    simp only [yearVar, mul_inv, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  simp only [oneLevel, this, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma oneLevel_volume_mul (hn : 1 < Fintype.card ι) (hp : ∀ t, 0 < p t) {W : J → ℝ}
    (hW : ∀ j, 0 < W j) (A φ : ℝ) :
    oneLevel p p W A φ
      = A * ((∑ j, W j) / Fintype.card J)
          * ((∑ t, p t) * (1 - meanVar p (fun _ => 1)) / ((Fintype.card ι : ℝ) - 1)) + φ := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h0 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have : ∀ j, within (fun t => W j * p t) (yearVar A φ (fun _ => W j) p)
      = W j * (A * ((∑ t, p t) * (1 - meanVar p (fun _ => 1)) / ((Fintype.card ι : ℝ) - 1))) + φ :=
    fun j => by
      rw [within_volume_mul (w := fun _ => W j) hn (fun _ => hW j) hp,
        meanVar_const_mul (hW j).ne', ← mul_sum]
      ring
  simp only [oneLevel, this, sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- The stated error variance is smaller under `w·p` than under `w`, for every company. -/
lemma stated_volume_mul_le (hn : 1 < Fintype.card ι) (hp : ∀ t, 0 < p t) {W : J → ℝ}
    (hW : ∀ j, 0 < W j) {A φ : ℝ} (hA : 0 ≤ A) (hφ : 0 ≤ φ) (k : J) :
    0 ≤ oneLevel p p W A φ / (∑ t, W k * p t) ∧
    oneLevel p p W A φ / (∑ t, W k * p t)
      ≤ oneLevel (fun _ : ι => 1) p W A φ / ∑ _t : ι, W k * 1 := by
  have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have h0 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < Fintype.card ι := by linarith
  have hk := hW k
  have hP : 0 < ∑ t, p t := sum_pos (fun t _ => hp t) univ_nonempty
  have hH := inv_card_le_meanVar_one hP.ne'
  have hH1 : meanVar p (fun _ => 1) ≤ 1 := by
    simp only [meanVar, mul_one]
    rw [div_le_one (by positivity)]
    exact sum_sq_le_sq_sum_of_nonneg fun t _ => (hp t).le
  have hWb : 0 ≤ (∑ j, W j) / Fintype.card J :=
    div_nonneg (sum_nonneg fun j _ => (hW j).le) (Nat.cast_nonneg _)
  -- harmonic mean at most arithmetic mean
  have hHM : (Fintype.card ι : ℝ) ^ 2 ≤ (∑ t, p t) * ∑ t, (p t)⁻¹ := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun _ : ι => (1 : ℝ)) (f := p)
      (g := fun t => (p t)⁻¹) (fun t _ => (hp t).le) (fun t _ => (inv_pos.2 (hp t)).le)
      (fun t _ => by have := (hp t).ne'; exact le_of_eq (by field_simp))
    simpa using h
  rw [oneLevel_volume hn hW, oneLevel_volume_mul hn hp hW]
  simp only [mul_one, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  set B := (∑ j, W j) / Fintype.card J
  set H := meanVar p (fun _ => 1)
  set S := ∑ t, p t
  set I := ∑ t, (p t)⁻¹
  set n : ℝ := (Fintype.card ι : ℝ)
  have hg0 : 0 ≤ (1 - H) / (n - 1) := div_nonneg (by linarith) h0.le
  have hg : (1 - H) / (n - 1) ≤ n⁻¹ := by
    rw [div_le_iff₀ h0]
    have : n⁻¹ * (n - 1) = 1 - n⁻¹ := by field_simp
    linarith
  have hi : S⁻¹ ≤ I / n ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hP (by positivity)]; linarith
  have e1 : (A * B * (S * (1 - H) / (n - 1)) + φ) / (W k * S)
      = (A * B * ((1 - H) / (n - 1)) + φ * S⁻¹) / W k := by field_simp
  have e2 : (A * B + φ * (I / n)) / (n * W k) = (A * B * n⁻¹ + φ * (I / n ^ 2)) / W k := by
    field_simp
  rw [e1, e2]
  have hAB := mul_nonneg hA hWb
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hAB hg0) (mul_nonneg hφ (inv_pos.2 hP).le)) hk.le, ?_⟩
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hg hAB)
    (mul_le_mul_of_nonneg_left hi hφ)) hk.le

/-- **`w·p` with one noise level gives every company at least as much credibility as `w` with one noise
level** (premiums equal over the years, one pattern, any company sizes). -/
theorem oneLevelZ_volume_le (hn : 1 < Fintype.card ι) (hp : ∀ t, 0 < p t) {W : J → ℝ}
    (hW : ∀ j, 0 < W j) {A φ τ2 : ℝ} (hA : 0 ≤ A) (hφ : 0 ≤ φ) (hτ : 0 < τ2) (k : J) :
    oneLevelZ (fun _ : ι => 1) p W A φ τ2 k ≤ oneLevelZ p p W A φ τ2 k := by
  obtain ⟨h0, h1⟩ := stated_volume_mul_le hn hp hW hA hφ k
  exact div_le_div_of_nonneg_left hτ.le (by linarith) (by linarith)

/-- **Question 2.** Premiums equal over the years, one pattern, one noise level fitted within companies.
For a company at least as large as the average company and at or above its own border, plain volume `w`
has the smaller (or equal) error of the whole credibility rate. -/
theorem rateErr_volume_le (hn : 1 < Fintype.card ι) (hp : ∀ t, 0 < p t) {W : J → ℝ}
    (hW : ∀ j, 0 < W j) {A φ τ2 : ℝ} (hA : 0 ≤ A) (hφ : 0 ≤ φ) (hτ : 0 < τ2) (k : J)
    (hk : (∑ j, W j) / Fintype.card J ≤ W k)
    (hborder : meanVar (fun _ : ι => W k) (yearVar A φ (fun _ => W k) p)
      ≤ meanVar (fun t => W k * p t) (yearVar A φ (fun _ => W k) p)) :
    rateErr τ2 (meanVar (fun _ : ι => W k) (yearVar A φ (fun _ => W k) p))
        (oneLevelZ (fun _ : ι => 1) p W A φ τ2 k)
      ≤ rateErr τ2 (meanVar (fun t => W k * p t) (yearVar A φ (fun _ => W k) p))
        (oneLevelZ p p W A φ τ2 k) := by
  obtain ⟨h0, h1⟩ := stated_volume_mul_le hn hp hW hA hφ k
  refine rateErr_le_of_stated_le hτ h0 h1 ?_ hborder
  have h1' : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < Fintype.card ι := by linarith
  have hk0 := hW k
  rw [oneLevel_volume hn hW, meanVar_const hk0.ne']
  simp only [mul_one, yearVar, mul_inv, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul]
  set B := (∑ j, W j) / Fintype.card J
  set I := ∑ t, (p t)⁻¹
  set n : ℝ := (Fintype.card ι : ℝ)
  have e : (n * A + φ * ((W k)⁻¹ * I)) / n ^ 2 = (A * W k + φ * (I / n)) / (n * W k) := by
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left hk hA]) (by positivity)

end Portfolio

/-- **A small company above its border for which `w·p` is better.** Two years with shares `1, 1/4`,
two companies with premiums `1` and `10`, `A = 3`, `φ = 1`, `τ² = 4`. For the small company the mean
with volume `w` has the smaller error variance, and the whole rate the larger error: the noise
level is set by the large company, `w` then gives the small one too little credibility. -/
theorem small_company :
    let p : Fin 2 → ℝ := ![1, 1 / 4]
    let W : Fin 2 → ℝ := ![1, 10]
    meanVar (fun _ : Fin 2 => W 0) (yearVar 3 1 (fun _ => W 0) p)
        < meanVar (fun t => W 0 * p t) (yearVar 3 1 (fun _ => W 0) p)
      ∧ rateErr 4 (meanVar (fun t => W 0 * p t) (yearVar 3 1 (fun _ => W 0) p))
          (oneLevelZ p p W 3 1 4 0)
        < rateErr 4 (meanVar (fun _ : Fin 2 => W 0) (yearVar 3 1 (fun _ => W 0) p))
          (oneLevelZ (fun _ => 1) p W 3 1 4 0) := by
  simp only [meanVar, yearVar, rateErr, oneLevelZ, oneLevel, within, NoiseMisstated.zOf,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
  norm_num

/-- **Companies of one size below the border for which `w` is better.** Same shares, premium `1`, `A = 2`,
`φ = 1`, `τ² = 1`: the mean is better with `w·p`, the whole rate with `w`. -/
theorem below_border :
    let p : Fin 2 → ℝ := ![1, 1 / 4]
    let W : Fin 1 → ℝ := ![1]
    meanVar (fun t => W 0 * p t) (yearVar 2 1 (fun _ => W 0) p)
        < meanVar (fun _ : Fin 2 => W 0) (yearVar 2 1 (fun _ => W 0) p)
      ∧ rateErr 1 (meanVar (fun _ : Fin 2 => W 0) (yearVar 2 1 (fun _ => W 0) p))
          (oneLevelZ (fun _ => 1) p W 2 1 1 0)
        < rateErr 1 (meanVar (fun t => W 0 * p t) (yearVar 2 1 (fun _ => W 0) p))
          (oneLevelZ p p W 2 1 1 0) := by
  simp only [meanVar, yearVar, rateErr, oneLevelZ, oneLevel, within, NoiseMisstated.zOf,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fintype.card_fin, Matrix.cons_val_fin_one]
  norm_num

/-! ### When `A/φ` is not known -/

/-- The best error variance of a sum of two noise parts is at least the sum of the best ones. -/
theorem bestVar_add_le {a b : ι → ℝ} (ha : ∀ t, 0 < a t) (hb : ∀ t, 0 < b t) {A φ : ℝ}
    (hA : 0 ≤ A) (hφ : 0 ≤ φ) :
    A * bestVar a + φ * bestVar b ≤ bestVar (fun t => A * a t + φ * b t) := by
  rcases hA.eq_or_lt with rfl | hA'
  · rcases hφ.eq_or_lt with rfl | hφ'
    · simp [bestVar]
    · simp only [bestVar, zero_mul, zero_add, mul_inv, ← mul_sum, inv_inv, le_refl]
  have hs : ∀ t, 0 < A * a t + φ * b t := fun t =>
    add_pos_of_pos_of_nonneg (mul_pos hA' (ha t)) (mul_nonneg hφ (hb t).le)
  have hS : ∑ t, (A * a t + φ * b t)⁻¹ ≠ 0 :=
    (sum_pos (fun t _ => inv_pos.2 (hs t)) univ_nonempty).ne'
  rw [← meanVar_inv fun t => (hs t).ne', meanVar_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (bestVar_le_meanVar ha hS) hA)
    (mul_le_mul_of_nonneg_left (bestVar_le_meanVar hb hS) hφ)

/-- **Question 3, the worst case is at an end**: a fixed rule `v` is within the factor `C` of the best
weights for every `A, φ ≥ 0` iff it is so for the first part alone and for the second part alone. -/
theorem meanVar_le_mul_bestVar_iff (v : ι → ℝ) {a b : ι → ℝ} (ha : ∀ t, 0 < a t)
    (hb : ∀ t, 0 < b t) {C : ℝ} (hC : 0 ≤ C) :
    (∀ A φ : ℝ, 0 ≤ A → 0 ≤ φ → meanVar v (fun t => A * a t + φ * b t)
        ≤ C * bestVar (fun t => A * a t + φ * b t))
      ↔ meanVar v a ≤ C * bestVar a ∧ meanVar v b ≤ C * bestVar b := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 0 zero_le_one le_rfl, by simpa using h 0 1 le_rfl zero_le_one⟩
  · rintro ⟨h1, h2⟩ A φ hA hφ
    rw [meanVar_add]
    calc A * meanVar v a + φ * meanVar v b
        ≤ A * (C * bestVar a) + φ * (C * bestVar b) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hA) (mul_le_mul_of_nonneg_left h2 hφ)
      _ = C * (A * bestVar a + φ * bestVar b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (bestVar_add_le ha hb hA hφ) hC

/-- **The two ends for `w` and `w·p`, any premiums.** `w`: `T·Σw²/(Σw)²` and `Σ(w/p)·Σwp/(Σw)²`.
`w·p`: `T·Σ(wp)²/(Σwp)²` only. -/
theorem worst_volume_iff (hw : ∀ t, 0 < w t) (hp : ∀ t, 0 < p t) {C : ℝ} (hC : 0 ≤ C) :
    ((∀ A φ : ℝ, 0 ≤ A → 0 ≤ φ →
        meanVar w (yearVar A φ w p) ≤ C * bestVar (yearVar A φ w p))
      ↔ Fintype.card ι * meanVar w (fun _ => 1) ≤ C
        ∧ (∑ t, w t * p t) * meanVar w (fun t => (w t * p t)⁻¹) ≤ C)
    ∧ ((∀ A φ : ℝ, 0 ≤ A → 0 ≤ φ →
        meanVar (fun t => w t * p t) (yearVar A φ w p) ≤ C * bestVar (yearVar A φ w p))
      ↔ Fintype.card ι * meanVar (fun t => w t * p t) (fun _ => 1) ≤ C) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hS : 0 < ∑ t, w t * p t := sum_pos (fun t _ => mul_pos (hw t) (hp t)) univ_nonempty
  have hb : ∀ t, 0 < (w t * p t)⁻¹ := fun t => inv_pos.2 (mul_pos (hw t) (hp t))
  have e : ∀ A φ, yearVar A φ w p = fun t => A * (1 : ℝ) + φ * (w t * p t)⁻¹ := fun A φ => by
    funext t; simp [yearVar]
  have b1 : bestVar (fun _ : ι => (1 : ℝ)) = (Fintype.card ι : ℝ)⁻¹ := by simp [bestVar]
  have b2 : bestVar (fun t => (w t * p t)⁻¹) = (∑ t, w t * p t)⁻¹ := by simp [bestVar]
  have m2 := meanVar_inv (s := fun t => (w t * p t)⁻¹) fun t => (hb t).ne'
  simp only [inv_inv] at m2
  simp only [e]
  have r : ∀ {x y : ℝ}, 0 < y → (x ≤ C * y⁻¹ ↔ y * x ≤ C) := fun {x y} hy => by
    rw [← div_eq_mul_inv, le_div_iff₀ hy, mul_comm]
  constructor
  · rw [meanVar_le_mul_bestVar_iff w (a := fun _ => 1) (fun _ => one_pos) hb hC, b1, b2, r hn, r hS]
  · rw [meanVar_le_mul_bestVar_iff (fun t => w t * p t) (a := fun _ => 1) (fun _ => one_pos) hb hC,
      m2, b1, b2, r hn, r hS, mul_inv_cancel₀ hS.ne']
    refine ⟨fun h => h.1, fun h => ⟨h, le_trans ?_ h⟩⟩
    have := inv_card_le_meanVar_one hS.ne'
    rwa [inv_le_iff_one_le_mul₀ hn, mul_comm] at this

/-- **Equal premiums: which worst case is larger.** With `m` the mean of `p` and `d = p/m − 1`:
`mean(p)·mean(1/p) − mean(p²)/mean(p)² = mean(d⁴/(1 + d)) − mean(d³)`. -/
theorem worst_sub_worst (hp : ∀ t, 0 < p t) {m : ℝ} (hm : m = (∑ t, p t) / Fintype.card ι) :
    m * ((∑ t, (p t)⁻¹) / Fintype.card ι) - (∑ t, p t ^ 2) / Fintype.card ι / m ^ 2
      = (∑ t, (p t / m - 1) ^ 4 / (p t / m)) / Fintype.card ι
        - (∑ t, (p t / m - 1) ^ 3) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hP : 0 < ∑ t, p t := sum_pos (fun t _ => hp t) univ_nonempty
  have hm0 : 0 < m := by rw [hm]; positivity
  have hS : ∑ t, p t = m * Fintype.card ι := by rw [hm]; field_simp
  have key : ∀ t, (p t / m - 1) ^ 4 / (p t / m) - (p t / m - 1) ^ 3
      = m * (p t)⁻¹ - p t ^ 2 / m ^ 2 + 3 * (p t / m) - 3 := fun t => by
    have := (hp t).ne'; field_simp; ring
  rw [← sub_div, ← sum_sub_distrib]
  simp only [key, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, hS, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp
  ring

/-- If the shares have no positive skewness (many developed years, a few young ones), the worst case
of `w·p` is at most that of `w`. -/
theorem worst_volume_mul_le (hp : ∀ t, 0 < p t) {m : ℝ} (hm : m = (∑ t, p t) / Fintype.card ι)
    (hskew : ∑ t, (p t / m - 1) ^ 3 ≤ 0) :
    (∑ t, p t ^ 2) / Fintype.card ι / m ^ 2 ≤ m * ((∑ t, (p t)⁻¹) / Fintype.card ι) := by
  have h := worst_sub_worst hp hm
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hm0 : 0 < m := by
    rw [hm]; exact div_pos (sum_pos (fun t _ => hp t) univ_nonempty) hn
  have h1 : 0 ≤ (∑ t, (p t / m - 1) ^ 4 / (p t / m)) / (Fintype.card ι : ℝ) :=
    div_nonneg (sum_nonneg fun t _ => div_nonneg (by positivity) (div_pos (hp t) hm0).le) hn.le
  have h2 : (∑ t, (p t / m - 1) ^ 3) / (Fintype.card ι : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hskew hn.le
  linarith

/-- With one developed year and three young ones (`1, 1/5, 1/5, 1/5`) the order is the other way. -/
theorem worst_mostly_young :
    let p : Fin 4 → ℝ := ![1, 1 / 5, 1 / 5, 1 / 5]
    (∑ t, p t) / 4 * ((∑ t, (p t)⁻¹) / 4) < (∑ t, p t ^ 2) / 4 / ((∑ t, p t) / 4) ^ 2 := by
  simp [Fin.sum_univ_four]
  norm_num

/-- **Weights with a guessed ratio.** Truth `r·a + b`, weights `1/(q·a + b)`. A guess nearer to the truth
from the same side is never worse. `q = 0` is `w·p` when `b = 1/(w p)`. -/
theorem meanVar_guess_le {a b : ι → ℝ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 < b t) {q₁ q₂ r : ℝ}
    (h0 : 0 ≤ q₁) (h0' : 0 ≤ q₂) (h : q₁ < q₂ ∧ q₂ ≤ r ∨ r ≤ q₂ ∧ q₂ < q₁) :
    meanVar (fun t => (q₂ * a t + b t)⁻¹) (fun t => r * a t + b t)
      ≤ meanVar (fun t => (q₁ * a t + b t)⁻¹) (fun t => r * a t + b t) := by
  have pos : ∀ {q}, 0 ≤ q → ∀ t, 0 < q * a t + b t := fun hq t =>
    add_pos_of_nonneg_of_pos (mul_nonneg hq (ha t)) (hb t)
  have lin : ∀ (v : ι → ℝ) (q : ℝ),
      meanVar v (fun t => q * a t + b t) = q * meanVar v a + meanVar v b := fun v q => by
    simpa using meanVar_add v a b q 1
  have opt : ∀ {q q'}, 0 ≤ q → 0 ≤ q' →
      meanVar (fun t => (q * a t + b t)⁻¹) (fun t => q * a t + b t)
        ≤ meanVar (fun t => (q' * a t + b t)⁻¹) (fun t => q * a t + b t) := fun hq hq' => by
    rw [meanVar_inv fun t => (pos hq t).ne']
    exact bestVar_le_meanVar (pos hq) (sum_pos (fun t _ => inv_pos.2 (pos hq' t)) univ_nonempty).ne'
  have o1 := opt h0 h0'
  have o2 := opt h0' h0
  rw [lin, lin] at o1 o2
  rw [lin, lin]
  set α₁ := meanVar (fun t => (q₁ * a t + b t)⁻¹) a
  set α₂ := meanVar (fun t => (q₂ * a t + b t)⁻¹) a
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : α₂ ≤ α₁ := by
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 (not_le.1 hc))]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 this)]
  · have : α₁ ≤ α₂ := by
      by_contra hc
      nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 (not_le.1 hc))]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 this)]

/-- **A low guess of the year part is safe, for any premiums** (the part being the same number `A` in
every year): with weights `1/(q + 1/(w p))` and any
`0 ≤ q ≤ A/φ`, the company's mean is never worse than with `w·p`. -/
theorem meanVar_lowGuess_le (hw : ∀ t, 0 < w t) (hp : ∀ t, 0 < p t) {A φ q : ℝ} (hφ : 0 < φ)
    (hq : 0 ≤ q) (hqA : q ≤ A / φ) :
    meanVar (fun t => (q + (w t * p t)⁻¹)⁻¹) (yearVar A φ w p)
      ≤ meanVar (fun t => w t * p t) (yearVar A φ w p) := by
  rcases hq.eq_or_lt with rfl | hq'
  · simp
  have h := meanVar_guess_le (a := fun _ : ι => (1 : ℝ)) (b := fun t => (w t * p t)⁻¹)
    (fun _ => zero_le_one) (fun t => inv_pos.2 (mul_pos (hw t) (hp t))) le_rfl hq (r := A / φ)
    (Or.inl ⟨hq', hqA⟩)
  simp only [mul_one, zero_add, inv_inv] at h
  have e : yearVar A φ w p = fun t => φ * (A / φ + (w t * p t)⁻¹) + 0 * (0 : ℝ) := by
    funext t; simp only [yearVar]; field_simp; ring
  rw [e, meanVar_add, meanVar_add]
  simpa using mul_le_mul_of_nonneg_left h hφ.le

end Credibility.VolumeRule
