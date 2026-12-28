import Credibility.Reserving.VolumeRule
/-!
# An honest error for a portfolio total from the years alone (Finding 204 (a)) [E]

The spread of the yearly totals estimates the squared error of own experience's total without bias, and
no correlation between the cohorts has to be estimated.

* **Yearly rates** (`integral_spreadError`). `Rₜ`, uncorrelated between years, one mean, *any* finite
  variances, year shares `aₜ < 1/2` with sum one, `R̄ = Σ aₜRₜ`, `Qₜ = (Rₜ - R̄)²`. Then
  `Ŝ = [Σ aₜ²Qₜ/(1 - 2aₜ)]/[1 + Σ aₜ²/(1 - 2aₜ)]` (`spreadError`) has expectation `Var R̄`. It is never
  negative (`spreadError_nonneg`). Shares `aₜ > 0` are not needed, only `aₜ < 1/2` (so at least three years).
* **Equal years** (`spreadError_equal`, `integral_sampleVar_div`): `Ŝ` is `s²/T`, and that is unbiased from
  two years on, whatever the variances.
* **A portfolio** (`integral_spreadError_portfolio`). Cohorts `j`, years `t`, volumes `wⱼₜ` with each
  cohort's share of the year's volume constant, `Xⱼₜ = θⱼ + εⱼₜ`, noise with mean zero and uncorrelated
  between years, any covariance between cohorts within a year. For *any* rates whose volume-weighted total
  is own experience's (`integral_spreadError_shifted`: any rates, shifted to it), `Ŝ` of the yearly portfolio rates is on
  average exactly the squared error of the rates' total against the true one. The levels may be fixed or
  random, and even follow the noise: only that they do not change over the years is used.

*Needed*: no correlation between years, constant shares, levels constant over the years; Finding 204 says what
goes wrong without the first two. Right on average is not a kept probability. Second moments only.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Credibility
namespace TotalSpread

variable {T J : Type*} [Fintype T] [Fintype J]

/-- `Ŝ = [Σₜ aₜ²(rₜ - r̄)²/(1 - 2aₜ)]/[1 + Σₜ aₜ²/(1 - 2aₜ)]`, `r̄ = Σₜ aₜrₜ`: the weighted spread of yearly
rates `r` with year shares `a`. -/
noncomputable def spreadError (a r : T → ℝ) : ℝ :=
  (∑ t, a t ^ 2 * (r t - ∑ u, a u * r u) ^ 2 / (1 - 2 * a t)) / (1 + ∑ t, a t ^ 2 / (1 - 2 * a t))

lemma spreadError_denom_pos {a : T → ℝ} (ha : ∀ t, a t < 1 / 2) :
    0 < 1 + ∑ t, a t ^ 2 / (1 - 2 * a t) :=
  add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun t _ => div_nonneg (sq_nonneg _) (by linarith [ha t]))

/-- The stated error is never negative. -/
theorem spreadError_nonneg {a : T → ℝ} (ha : ∀ t, a t < 1 / 2) (r : T → ℝ) : 0 ≤ spreadError a r :=
  div_nonneg (sum_nonneg fun t _ => div_nonneg (by positivity) (by linarith [ha t]))
    (spreadError_denom_pos ha).le

/-- A level that is the same every year does not change the spread. -/
lemma spreadError_const_add {a : T → ℝ} (ha1 : ∑ t, a t = 1) (c : ℝ) (r : T → ℝ) :
    spreadError a (fun t => c + r t) = spreadError a r := by
  have : ∑ u, a u * (c + r u) = c + ∑ u, a u * r u := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, ha1, one_mul]
  simp only [spreadError, this, add_sub_add_left_eq_sub]

/-- **Equal years**: `Ŝ = s²/T`, the sample variance of the yearly rates over their number. -/
theorem spreadError_equal (hT : 3 ≤ Fintype.card T) (r : T → ℝ) :
    spreadError (fun _ => (Fintype.card T : ℝ)⁻¹) r
      = (∑ t, (r t - ∑ u, (Fintype.card T : ℝ)⁻¹ * r u) ^ 2) / (Fintype.card T - 1)
          / Fintype.card T := by
  have hn : (3 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
  simp only [spreadError]
  set n : ℝ := (Fintype.card T : ℝ)
  have h2 : n - 2 ≠ 0 := by linarith
  have h1 : n - 1 ≠ 0 := by linarith
  have h0 : n ≠ 0 := by linarith
  have e : 1 - 2 * n⁻¹ = (n - 2) / n := by field_simp
  have hs : ∀ x : ℝ, n⁻¹ ^ 2 * x / (1 - 2 * n⁻¹) = (n * (n - 2))⁻¹ * x := fun x => by
    rw [e]; field_simp
  simp only [hs, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have hs' : n⁻¹ ^ 2 / (1 - 2 * n⁻¹) = (n * (n - 2))⁻¹ := by simpa using hs 1
  rw [hs']
  have hd : 1 + n * (n * (n - 2))⁻¹ = (n - 1) / (n - 2) := by field_simp; ring
  rw [hd]
  field_simp

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : T → Ω → ℝ} {a : T → ℝ} {m : ℝ}

/-- `E Qₜ = (1 - 2aₜ)Var Rₜ + Var R̄`, for yearly rates with one mean, uncorrelated between years. -/
theorem integral_sq_sub_mean (hR : ∀ t, MemLp (R t) 2 P) (hm : ∀ t, P[R t] = m)
    (hc : ∀ t u, t ≠ u → cov[R t, R u; P] = 0) (ha1 : ∑ t, a t = 1) (t : T) :
    P[fun ω => (R t ω - ∑ u, a u * R u ω) ^ 2]
      = (1 - 2 * a t) * Var[R t; P] + Var[fun ω => ∑ u, a u * R u ω; P] := by
  classical
  have hS : MemLp (fun ω => ∑ u, a u * R u ω) 2 P :=
    memLp_finsetSum _ fun u _ => (hR u).const_mul (a u)
  have hD : MemLp (fun ω => R t ω - ∑ u, a u * R u ω) 2 P := (hR t).sub hS
  have hmean : P[fun ω => R t ω - ∑ u, a u * R u ω] = 0 := by
    rw [integral_sub ((hR t).integrable (by norm_num)) (hS.integrable (by norm_num)),
      integral_finsetSum _ fun u _ => ((hR u).const_mul (a u)).integrable (by norm_num)]
    simp only [integral_const_mul, hm, ← sum_mul, ha1, one_mul, sub_self]
  have hcov : cov[R t, fun ω => ∑ u, a u * R u ω; P] = a t * Var[R t; P] := by
    rw [covariance_fun_sum_right (fun u => (hR u).const_mul (a u)) (hR t)]
    simp only [covariance_const_mul_right]
    rw [sum_eq_single t (fun u _ hu => by rw [hc t u hu.symm, mul_zero])
      (fun h => absurd (mem_univ t) h), covariance_self (hR t).aestronglyMeasurable.aemeasurable]
  rw [← variance_of_integral_eq_zero hD.aestronglyMeasurable.aemeasurable hmean,
    variance_fun_sub (hR t) hS, hcov]
  ring

omit [IsProbabilityMeasure P] in
lemma integrable_sq_sub_mean (hR : ∀ t, MemLp (R t) 2 P) (t : T) :
    Integrable (fun ω => (R t ω - ∑ u, a u * R u ω) ^ 2) P :=
  ((hR t).sub (memLp_finsetSum _ fun u _ => (hR u).const_mul (a u))).integrable_sq

/-- **Finding 204 (a), yearly rates.** Uncorrelated between years, one mean, any finite variances, year
shares under one half: the weighted spread `Ŝ` of the yearly rates has expectation `Var R̄`. -/
theorem integral_spreadError (hR : ∀ t, MemLp (R t) 2 P) (hm : ∀ t, P[R t] = m)
    (hc : ∀ t u, t ≠ u → cov[R t, R u; P] = 0) (ha1 : ∑ t, a t = 1) (ha : ∀ t, a t < 1 / 2) :
    P[fun ω => spreadError a fun t => R t ω] = Var[fun ω => ∑ t, a t * R t ω; P] := by
  classical
  set S := Var[fun ω => ∑ t, a t * R t ω; P] with hS
  have hd := (spreadError_denom_pos ha).ne'
  unfold spreadError
  rw [integral_div, integral_finsetSum _ fun t _ =>
    ((integrable_sq_sub_mean hR t).const_mul (a t ^ 2)).div_const _]
  simp only [integral_div, integral_const_mul, integral_sq_sub_mean hR hm hc ha1, ← hS]
  rw [div_eq_iff hd]
  have e : ∀ t, a t ^ 2 * ((1 - 2 * a t) * Var[R t; P] + S) / (1 - 2 * a t)
      = a t ^ 2 * Var[R t; P] + S * (a t ^ 2 / (1 - 2 * a t)) := fun t => by
    have : 1 - 2 * a t ≠ 0 := by linarith [ha t]
    generalize 1 - 2 * a t = b at this ⊢
    field_simp
  rw [sum_congr rfl fun t _ => e t, sum_add_distrib, ← VolumeRule.variance_weightedSum hR hc, ← mul_sum, ← hS]
  ring

/-- **Equal years, from two on**: `s²/T` has expectation `Var R̄`, whatever the years' variances. -/
theorem integral_sampleVar_div (hT : 2 ≤ Fintype.card T) (hR : ∀ t, MemLp (R t) 2 P)
    (hm : ∀ t, P[R t] = m) (hc : ∀ t u, t ≠ u → cov[R t, R u; P] = 0) :
    P[fun ω => (∑ t, (R t ω - ∑ u, (Fintype.card T : ℝ)⁻¹ * R u ω) ^ 2) / (Fintype.card T - 1)
        / Fintype.card T]
      = Var[fun ω => ∑ t, (Fintype.card T : ℝ)⁻¹ * R t ω; P] := by
  classical
  have hn : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
  have h1 : (Fintype.card T : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (Fintype.card T : ℝ) ≠ 0 := by linarith
  have ha1 : ∑ _t : T, (Fintype.card T : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h0]
  rw [integral_div, integral_div, integral_finsetSum _ fun t _ => integrable_sq_sub_mean hR t]
  simp only [integral_sq_sub_mean hR hm hc ha1]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have hV := VolumeRule.variance_weightedSum hR hc fun _ => (Fintype.card T : ℝ)⁻¹
  rw [← mul_sum] at hV
  have hV' : ∑ t, Var[R t; P]
      = (Fintype.card T : ℝ) ^ 2 * Var[fun ω => ∑ t, (Fintype.card T : ℝ)⁻¹ * R t ω; P] := by
    rw [hV]; field_simp
  rw [hV']
  field_simp
  ring

end Moments

/-! ### A portfolio -/

/-- Rates `f` shifted by one amount so that their total with shares `s` is `x`. -/
def shiftTo (s f : J → ℝ) (x : ℝ) (j : J) : ℝ := f j + (x - ∑ i, s i * f i)

lemma sum_mul_shiftTo {s : J → ℝ} (hs : ∑ j, s j = 1) (f : J → ℝ) (x : ℝ) :
    ∑ j, s j * shiftTo s f x j = x := by
  simp only [shiftTo, mul_add, sum_add_distrib, ← sum_mul, hs]
  ring

/-- Year `t`'s share of all volume. -/
noncomputable def yearShare (w : J → T → ℝ) (t : T) : ℝ := (∑ j, w j t) / ∑ u, ∑ j, w j u

/-- The portfolio's rate in year `t`, `Σⱼ wⱼₜxⱼₜ/Σⱼ wⱼₜ`. -/
noncomputable def yearRate (w x : J → T → ℝ) (t : T) : ℝ := (∑ j, w j t * x j t) / ∑ j, w j t

/-- Cohort `j`'s own experience over all years, `Σₜ wⱼₜxⱼₜ/Σₜ wⱼₜ`. -/
noncomputable def ownRate (w x : J → T → ℝ) (j : J) : ℝ := (∑ t, w j t * x j t) / ∑ t, w j t

/-- With constant shares, own experience's total is the average of the yearly portfolio rates with the
year shares. -/
lemma sum_share_mul_ownRate [Nonempty T] {w : J → T → ℝ} {s : J → ℝ}
    (hW : ∀ t, 0 < ∑ j, w j t) (hs : ∀ j t, w j t / ∑ i, w i t = s j) (x : J → T → ℝ) :
    ∑ j, s j * ownRate w x j = ∑ t, yearShare w t * yearRate w x t := by
  have hw : ∀ j t, w j t = s j * ∑ i, w i t := fun j t => by
    rw [← hs j t, div_mul_cancel₀ _ (hW t).ne']
  have hA : 0 < ∑ u, ∑ j, w j u := sum_pos (fun t _ => hW t) univ_nonempty
  have h1 : ∀ j, s j * ownRate w x j = (∑ t, w j t * x j t) / ∑ u, ∑ i, w i u := fun j => by
    have hj : ∑ t, w j t = s j * ∑ u, ∑ i, w i u := by
      rw [mul_sum]; exact sum_congr rfl fun t _ => hw j t
    rw [ownRate, hj]
    by_cases h0 : s j = 0
    · have : ∑ t, w j t * x j t = 0 := sum_eq_zero fun t _ => by rw [hw j t, h0]; ring
      rw [h0, this]; simp
    · field_simp
  have h2 : ∀ t, yearShare w t * yearRate w x t = (∑ j, w j t * x j t) / ∑ u, ∑ i, w i u :=
    fun t => by
      have := (hW t).ne'
      rw [yearShare, yearRate]; field_simp
  rw [sum_congr rfl fun j _ => h1 j, sum_congr rfl fun t _ => h2 t, ← sum_div, ← sum_div, sum_comm]

/-- **Finding 204 (a), a portfolio.** Cohort `j` has rate `θⱼ + εⱼₜ` and volume `wⱼₜ` in year `t`; its share
`sⱼ` of the year's volume is the same every year; every year has less than half of all volume. The noise has
mean zero and is uncorrelated between years, with *any* covariance between cohorts within a year. Let `p` be
*any* rates whose total `Σ sⱼpⱼ` is own experience's. Then the spread of the yearly portfolio rates is on
average exactly the squared error of that total against the true `Σ sⱼθⱼ`. The levels are any constants over
the years, fixed numbers (constant functions) or random. -/
theorem integral_spreadError_portfolio [Nonempty T] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : J → T → ℝ} {s : J → ℝ} {θ p : J → Ω → ℝ} {ε : J → T → Ω → ℝ}
    (hW : ∀ t, 0 < ∑ j, w j t) (hs : ∀ j t, w j t / ∑ i, w i t = s j)
    (ha : ∀ t, yearShare w t < 1 / 2) (hε : ∀ j t, MemLp (ε j t) 2 P) (hε0 : ∀ j t, P[ε j t] = 0)
    (hc : ∀ i j t u, t ≠ u → cov[ε i t, ε j u; P] = 0)
    (hp : ∀ ω, ∑ j, s j * p j ω = ∑ j, s j * ownRate w (fun i t => θ i ω + ε i t ω) j) :
    P[fun ω => spreadError (yearShare w) (yearRate w fun j t => θ j ω + ε j t ω)]
      = P[fun ω => (∑ j, s j * p j ω - ∑ j, s j * θ j ω) ^ 2] := by
  have hA : 0 < ∑ u, ∑ j, w j u := sum_pos (fun t _ => hW t) univ_nonempty
  have ha1 : ∑ t, yearShare w t = 1 := by
    simp only [yearShare, ← sum_div]; exact div_self hA.ne'
  -- the yearly rate is the total level plus the year's noise `Σⱼ sⱼεⱼₜ`
  have hr : ∀ ω t, yearRate w (fun j t => θ j ω + ε j t ω) t
      = ∑ j, s j * θ j ω + ∑ j, s j * ε j t ω := fun ω t => by
    rw [yearRate, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← hs j t]; ring
  have hR : ∀ t, MemLp (fun ω => ∑ j, s j * ε j t ω) 2 P := fun t =>
    memLp_finsetSum _ fun j _ => (hε j t).const_mul (s j)
  have hR0 : ∀ t, P[fun ω => ∑ j, s j * ε j t ω] = 0 := fun t => by
    rw [integral_finsetSum _ fun j _ => ((hε j t).const_mul (s j)).integrable (by norm_num)]
    simp [integral_const_mul, hε0]
  have hRc : ∀ t u, t ≠ u → cov[fun ω => ∑ j, s j * ε j t ω, fun ω => ∑ j, s j * ε j u ω; P] = 0 :=
    fun t u htu => by
      rw [covariance_fun_sum_fun_sum (fun j => (hε j t).const_mul (s j))
        (fun j => (hε j u).const_mul (s j))]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, hc i j t u htu]; ring
  have hS : MemLp (fun ω => ∑ t, yearShare w t * ∑ j, s j * ε j t ω) 2 P :=
    memLp_finsetSum _ fun t _ => (hR t).const_mul _
  have hS0 : P[fun ω => ∑ t, yearShare w t * ∑ j, s j * ε j t ω] = 0 := by
    rw [integral_finsetSum _ fun t _ => ((hR t).const_mul _).integrable (by norm_num)]
    simp only [integral_const_mul, hR0, mul_zero, sum_const_zero]
  have hl : ∀ ω, spreadError (yearShare w) (yearRate w fun j t => θ j ω + ε j t ω)
      = spreadError (yearShare w) fun t => ∑ j, s j * ε j t ω := fun ω => by
    rw [funext (hr ω), spreadError_const_add ha1]
  have he : ∀ ω, ∑ j, s j * p j ω - ∑ j, s j * θ j ω
      = ∑ t, yearShare w t * ∑ j, s j * ε j t ω := fun ω => by
    rw [hp, sum_share_mul_ownRate hW hs]
    simp only [hr, mul_add, sum_add_distrib, ← sum_mul, ha1]
    ring
  simp only [hl, he]
  rw [integral_spreadError hR hR0 hRc ha1 ha,
    variance_of_integral_eq_zero hS.aestronglyMeasurable.aemeasurable hS0]

/-- **Finding 204 (a), whatever fit made the rates**: take any rates `f` (any model, any function of any
data) and shift them by one amount so that their total is own experience's. The squared error of the total
of the shifted rates is estimated without bias by the spread of the yearly portfolio rates. -/
theorem integral_spreadError_shifted [Nonempty T] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : J → T → ℝ} {s : J → ℝ} {θ : J → Ω → ℝ} {ε : J → T → Ω → ℝ}
    (hW : ∀ t, 0 < ∑ j, w j t) (hs : ∀ j t, w j t / ∑ i, w i t = s j)
    (ha : ∀ t, yearShare w t < 1 / 2) (hε : ∀ j t, MemLp (ε j t) 2 P) (hε0 : ∀ j t, P[ε j t] = 0)
    (hc : ∀ i j t u, t ≠ u → cov[ε i t, ε j u; P] = 0) (f : J → Ω → ℝ) :
    P[fun ω => spreadError (yearShare w) (yearRate w fun j t => θ j ω + ε j t ω)]
      = P[fun ω => (∑ j, s j * shiftTo s (fun i => f i ω)
            (∑ i, s i * ownRate w (fun k t => θ k ω + ε k t ω) i) j - ∑ j, s j * θ j ω) ^ 2] := by
  have t₀ : T := Classical.arbitrary T
  have h1 : ∑ j, s j = 1 := by
    rw [← sum_congr rfl fun j _ => hs j t₀, ← sum_div, div_self (hW t₀).ne']
  exact integral_spreadError_portfolio
    (p := fun j ω => shiftTo s (fun i => f i ω)
      (∑ i, s i * ownRate w (fun k t => θ k ω + ε k t ω) i) j)
    hW hs ha hε hε0 hc fun ω => sum_mul_shiftTo h1 _ _

end TotalSpread
end Credibility
