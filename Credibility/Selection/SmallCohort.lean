import Credibility.Selection.SpreadGuarantee
import Credibility.Fitting.TariffTau2
import Credibility.Fitting.YearShift
/-!
# One small cohort far out: Bühlmann–Straub's `τ̂²` and one-step MINQUE have no guarantee (Finding 164) [F]

`J ≥ 3` cohorts, one of volume 1 and level `D`, the others of volume `M` and level 0. Both estimators of the level variance weigh the small cohort's square
down as `M` grows (`bsTau_le`, `mqTau_le`: at most a constant over `M`), so with `M` large the estimate is below the small cohort's noise, whatever `D` is, and the
small cohort's own weight is at most a half and it is moved about a third of the way to the others or more (`rateAt_error`). `D` is free, so the error is too.

`exists_rateAt_error_gt`: for either estimator, any joint law of the noise and of `s` (not always zero) and any `C`, there are volumes and levels with a mean total error above
`C`, while own experience's does not depend on them. The Fay–Herriot `τ̂²` cannot do this (`integral_rate_le_any`).
How far the levels spread is what limits the damage, for every `τ̂² ≥ 0` (`rateAt_loss_le`).

One-step MINQUE here is `YearShift.minqueTau` with the noise table `s·diag(1/w)`, started at Bühlmann–Straub's `τ̂²`: the project's default fit
(`corrBS/3`) without its correlations and with one common `s`.
-/

open Finset Matrix MeasureTheory
open Credibility.Core
namespace Credibility.SpreadPrice
/-! ### Bühlmann–Straub's own `τ̂²` has no guarantee -/

section BS

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Volume-weighted average. -/
noncomputable def wAvg (w y : J → ℝ) : ℝ := (∑ j, w j * y j) / ∑ j, w j

/-- Bühlmann–Straub's `τ̂²` from own means `y`, volumes `w` and noise estimate `s`, cut at zero. -/
noncomputable def bsTau (w y : J → ℝ) (s : ℝ) : ℝ :=
  max 0 (TariffTau2.tau2BS w y s)

/-- One step of MINQUE from Bühlmann–Straub's `τ̂²`, noise table `s·diag(1/w)`, cut at zero. -/
noncomputable def mqTau (w y : J → ℝ) (s : ℝ) : ℝ :=
  max 0 (YearShift.minqueTau (diagonal fun j => s / w j) (bsTau w y s) y)

/-- The credibility rate with level variance `τ`: factor `z = wτ/(wτ + s)`, average weighted by `z` (by volume if `τ = 0`). -/
noncomputable def rateAt (w y : J → ℝ) (s τ : ℝ) (j : J) : ℝ :=
  let z : J → ℝ := fun i => w i * τ / (w i * τ + s)
  z j * y j + (1 - z j) * wAvg (if τ = 0 then w else z) y

section Formula

variable {w : J → ℝ} (hw : ∀ j, 0 < w j) [Nonempty J]

omit [DecidableEq J] in
lemma injective_ones : Function.Injective (Matrix.of fun (_ : J) (_ : Unit) => (1 : ℝ)).mulVec := by
  intro a b hab
  funext u
  simpa [mulVec, dotProduct] using congrFun hab (Classical.arbitrary J)

omit [Nonempty J] in
lemma fit_ones (y : J → ℝ) (j : J) :
    TariffTau2.fit w (Matrix.of fun (_ : J) (_ : Unit) => (1 : ℝ)) y j = wAvg w y := by
  have h1 : (Matrix.of fun (_ : J) (_ : Unit) => (1 : ℝ))ᵀ * diagonal w * (Matrix.of fun (_ : J) (_ : Unit) => (1 : ℝ))
      = diagonal fun _ => ∑ i, w i := by
    ext a b
    simp [Matrix.mul_apply, diagonal_apply]
  rw [TariffTau2.fit, h1, wAvg]
  simp [mulVec, dotProduct, diagonal_apply, Ring.inverse_eq_inv', div_eq_inv_mul]

include hw

omit [Nonempty J] in
/-- The formula with a factor and a weighted average is the best linear unbiased predictor of `SpreadGuarantee.lean` at `κ = τ/s`, average fitted. -/
theorem rateAt_eq_rate (y : J → ℝ) {s τ : ℝ} (s0 : 0 < s) (τ0 : 0 ≤ τ) (j : J) :
    rateAt w y s τ j = rate w (Matrix.of fun (_ : J) (_ : Unit) => (1 : ℝ)) (τ / s) y j := by
  have κ0 : 0 ≤ τ / s := by positivity
  have hd : ∀ i, 0 < (w i)⁻¹ + τ / s := fun i => add_pos_of_pos_of_nonneg (inv_pos.2 (hw i)) κ0
  have hv : ∀ i, 0 < ((w i)⁻¹ + τ / s)⁻¹ := fun i => inv_pos.2 (hd i)
  have hK : diagonal (fun i => (w i)⁻¹) + (τ / s) • (1 : Matrix J J ℝ) = diagonal fun i => (((w i)⁻¹ + τ / s)⁻¹)⁻¹ := by
    rw [smul_one_eq_diagonal, diagonal_add]; simp
  have hr := congrFun (TariffTau2.sub_fit hv (X := Matrix.of fun (_ : J) (_ : Unit) => (1 : ℝ)) y) j
  rw [mulVec_diagonal, inv_inv, Pi.sub_apply, fit_ones] at hr
  rw [rate, hK, ← sub_eq_zero]
  set r := (residK (diagonal fun i => (((w i)⁻¹ + τ / s)⁻¹)⁻¹) (Matrix.of fun (_ : J) (_ : Unit) => (1 : ℝ)) *ᵥ y) j with hrd
  have hr' : r = (y j - wAvg (fun i => ((w i)⁻¹ + τ / s)⁻¹) y) / ((w j)⁻¹ + τ / s) := by
    rw [hr, mul_div_cancel_left₀ _ (hd j).ne']
  have wj := (hw j).ne'
  have havg : wAvg (fun i => ((w i)⁻¹ + τ / s)⁻¹) y = wAvg (if τ = 0 then w else fun i => w i * τ / (w i * τ + s)) y := by
    by_cases h : τ = 0
    · simp [h]
    · have hs : ∀ i, w i * τ / (w i * τ + s) = (τ / s) * ((w i)⁻¹ + τ / s)⁻¹ := fun i => by
        have := hw i; have := lt_of_le_of_ne τ0 (Ne.symm h)
        field_simp; ring
      have hc : τ / s ≠ 0 := div_ne_zero h s0.ne'
      simp only [h, ite_false, wAvg, hs, mul_assoc, ← mul_sum]
      rw [mul_div_mul_left _ _ hc]
  have hz : w j * τ / (w j * τ + s) = 1 - 1 / (w j * ((w j)⁻¹ + τ / s)) := by
    have : 0 < w j * τ + s := add_pos_of_nonneg_of_pos (mul_nonneg (hw j).le τ0) s0
    have h2 : w j * ((w j)⁻¹ + τ / s) = (w j * τ + s) / s := by field_simp; ring
    rw [h2]; field_simp; ring
  have hq : r / w j = (y j - wAvg (fun i => ((w i)⁻¹ + τ / s)⁻¹) y) * (1 / (w j * ((w j)⁻¹ + τ / s))) := by
    rw [hr', div_div, mul_one_div, mul_comm (w j)]
  simp only [rateAt]
  rw [← havg, hz, hq]
  ring

/-- **What limits the damage for every `τ̂² ≥ 0`**, Bühlmann–Straub's included: in every data set the total error is at most own experience's plus the levels'
own weighted square around their average. -/
theorem rateAt_loss_le (μ ε : J → ℝ) {s τ : ℝ} (s0 : 0 < s) (τ0 : 0 ≤ τ) :
    ∑ j, w j * (rateAt w (μ + ε) s τ j - μ j) ^ 2 ≤ ∑ j, w j * ε j ^ 2 + ∑ j, w j * (μ j - wAvg w μ) ^ 2 := by
  have hf := isFamily_residK (V := diagonal fun i => (w i)⁻¹) (L := (1 : Matrix J J ℝ)) (TariffTau2.posDef_diagonal_inv hw) PosDef.one
    (injective_ones (J := J))
  have h1 := hf.loss_le_of_levels (div_nonneg τ0 s0.le) μ ε
  have h2 := TariffTau2.resSS_eq_quad hw injective_ones μ
  simp only [TariffTau2.resSS, fit_ones] at h2
  have hi : (diagonal fun i => (w i)⁻¹)⁻¹ = diagonal w := TariffTau2.inv_diagonal_inv hw
  have hq : ∀ a : J → ℝ, a ⬝ᵥ (diagonal w *ᵥ a) = ∑ j, w j * a j ^ 2 := fun a => by
    simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun j _ => by ring
  rw [hi, hq, hq] at h1
  simp only [zero_smul, add_zero] at h1
  have h3 : ∑ j, w j * (μ j - wAvg w μ) ^ 2
      = μ ⬝ᵥ (residK (diagonal fun i => (w i)⁻¹) (Matrix.of fun (_ : J) (_ : Unit) => (1 : ℝ)) *ᵥ μ) := by
    rw [h2]; simp only [quad, dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [← h3] at h1
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) h1
  rw [rateAt_eq_rate hw _ s0 τ0, rate]
  simp only [Pi.sub_apply, mulVec_diagonal]
  ring

end Formula

/-- One cohort of volume 1, all others of volume `M`; only the small one has a level different from zero. -/
def oneSmall (i₀ : J) (M : ℝ) (j : J) : ℝ := if j = i₀ then 1 else M

lemma sum_oneSmall (i₀ : J) (f : J → ℝ) : ∑ j, f j = f i₀ + ∑ j ∈ univ.erase i₀, f j := (add_sum_erase _ _ (mem_univ _)).symm

/-- The data: level `D` for the small cohort, zero for the others, noise `e` in own standard errors. -/
noncomputable def smallData (i₀ : J) (D M : ℝ) (e : J → ℝ) (j : J) : ℝ := (if j = i₀ then D else 0) + e j / √(oneSmall i₀ M j)

/-- A level variance below the noise of the small cohort gives it at most half weight, and at most a third of the average: it is moved at least `(D − 5R)/3`. -/
lemma rateAt_error (hJ : 3 ≤ Fintype.card J) (i₀ : J) {R D M s τ : ℝ} (hR : 0 ≤ R) (hD : 5 * R ≤ D) (hM1 : 1 ≤ M)
    {e : J → ℝ} (he : ∀ j, |e j| ≤ R) (s0 : 0 < s) (τ0 : 0 ≤ τ) (τs : τ ≤ s) :
    ((D - 5 * R) / 3) ^ 2 ≤ ∑ j, oneSmall i₀ M j *
      (rateAt (oneSmall i₀ M) (smallData i₀ D M e) s τ j - if j = i₀ then D else 0) ^ 2 := by
  set w := oneSmall i₀ M with hw
  set y : J → ℝ := smallData i₀ D M e with hy
  have w0 : w i₀ = 1 := by simp [hw, oneSmall]
  have wM : ∀ j ≠ i₀, w j = M := fun j hj => by simp [hw, oneSmall, hj]
  have w1 : ∀ j, 1 ≤ w j := fun j => by
    rcases eq_or_ne j i₀ with rfl | hj
    · rw [w0]
    · rw [wM j hj]; exact hM1
  have wpos : ∀ j, 0 < w j := fun j => zero_lt_one.trans_le (w1 j)
  have y0 : y i₀ = D + e i₀ := by simp [hy, smallData, ← hw, w0]
  have yj : ∀ j ≠ i₀, |y j| ≤ R := fun j hj => by
    simp only [hy, smallData, ← hw, ite_eq_right hj, zero_add, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.2 (w1 j))).trans (he j)
  have c2 : ((univ.erase i₀).card : ℝ) = Fintype.card J - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega)]; simp
  have hn : (3 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  set N : ℝ := (Fintype.card J : ℝ)
  set z : J → ℝ := fun i => w i * τ / (w i * τ + s) with hz
  have z0 : ∀ j, 0 ≤ z j := fun j => div_nonneg (mul_nonneg (wpos j).le τ0) (add_nonneg (mul_nonneg (wpos j).le τ0) s0.le)
  have z1 : z i₀ ≤ 1 / 2 := by
    simp only [hz, w0, one_mul]; rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
  -- the average gives the small cohort at most a third
  have avg : wAvg (if τ = 0 then w else z) y ≤ (D + R) / 3 + R := by
    set c : J → ℝ := if τ = 0 then w else z with hc
    have cpos : ∀ j, 0 < c j := fun j => by
      by_cases h : τ = 0
      · simp only [hc, ite_eq_left h]; exact wpos j
      · simp only [hc, ite_eq_right h, hz]
        have := mul_pos (wpos j) (lt_of_le_of_ne τ0 (Ne.symm h))
        positivity
    have cle : ∀ j, c i₀ ≤ c j := fun j => by
      by_cases h : τ = 0
      · simp only [hc, ite_eq_left h, w0]; exact w1 j
      · simp only [hc, ite_eq_right h, hz, w0, one_mul]
        rw [div_le_div_iff₀ (by linarith) (by have := mul_nonneg (wpos j).le τ0; linarith)]
        nlinarith [mul_le_mul_of_nonneg_right (w1 j) (mul_nonneg τ0 s0.le)]
    have C0 : 0 < ∑ j, c j := sum_pos (fun j _ => cpos j) ⟨i₀, mem_univ _⟩
    have h3 : 3 * c i₀ ≤ ∑ j, c j := by
      have : ∑ _j : J, c i₀ ≤ ∑ j, c j := sum_le_sum fun j _ => cle j
      rw [sum_const, card_univ, nsmul_eq_mul] at this
      nlinarith [cpos i₀]
    rw [wAvg, div_le_iff₀ C0, sum_oneSmall i₀]
    have h4 : ∑ j ∈ univ.erase i₀, c j * y j ≤ R * ∑ j, c j := by
      rw [mul_sum]
      refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => mul_nonneg hR (cpos j).le)
      rw [mul_comm R]; exact mul_le_mul_of_nonneg_left (abs_le.1 (yj j (ne_of_mem_erase hj))).2 (cpos j).le
    have h5 : c i₀ * y i₀ ≤ c i₀ * (D + R) := mul_le_mul_of_nonneg_left (by rw [y0]; linarith [(abs_le.1 (he i₀)).2]) (cpos i₀).le
    nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ D + R by linarith)]
  have one : ((D - 5 * R) / 3) ^ 2 ≤ w i₀ * (rateAt w y s τ i₀ - D) ^ 2 := by
    have r : rateAt w y s τ i₀ - D = -((1 - z i₀) * (y i₀ - wAvg (if τ = 0 then w else z) y) - e i₀) := by
      simp only [rateAt, ← hz, y0]; ring
    rw [w0, one_mul, r, neg_sq]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    have h1 : 2 / 3 * D - 7 / 3 * R ≤ y i₀ - wAvg (if τ = 0 then w else z) y := by rw [y0]; linarith [(abs_le.1 (he i₀)).1]
    have h2 : 0 ≤ 2 / 3 * D - 7 / 3 * R := by linarith
    nlinarith [(abs_le.1 (he i₀)).2, mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - z i₀ by linarith), mul_nonneg (show 0 ≤ 1 / 2 - z i₀ by linarith) h2]
  rw [sum_oneSmall i₀, ite_eq_left rfl]
  exact one.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (wpos j).le (sq_nonneg _)))

/-- Bühlmann–Straub's `τ̂²` falls like `1/M` when the other volumes grow, whatever the small cohort's level. -/
lemma bsTau_le (hJ : 3 ≤ Fintype.card J) (i₀ : J) {R D M s : ℝ} (hD : 0 ≤ D) (hM1 : 1 ≤ M) {e : J → ℝ} (he : ∀ j, |e j| ≤ R)
    (s0 : 0 < s) : bsTau (oneSmall i₀ M) (smallData i₀ D M e) s ≤ ((D + R) ^ 2 + Fintype.card J * R ^ 2) / M := by
  set w := oneSmall i₀ M with hw
  set y : J → ℝ := smallData i₀ D M e with hy
  have w0 : w i₀ = 1 := by simp [hw, oneSmall]
  have wM : ∀ j ≠ i₀, w j = M := fun j hj => by simp [hw, oneSmall, hj]
  have w1 : ∀ j, 1 ≤ w j := fun j => by
    rcases eq_or_ne j i₀ with rfl | hj
    · rw [w0]
    · rw [wM j hj]; exact hM1
  have wpos : ∀ j, 0 < w j := fun j => zero_lt_one.trans_le (w1 j)
  have y0 : y i₀ = D + e i₀ := by simp [hy, smallData, ← hw, w0]
  have hn : (3 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have c2 : ((univ.erase i₀).card : ℝ) = Fintype.card J - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega)]; simp
  set N : ℝ := (Fintype.card J : ℝ)
  have sw : ∑ j, w j = 1 + (N - 1) * M := by
    rw [sum_oneSmall i₀, w0, sum_congr rfl fun j hj => wM j (ne_of_mem_erase hj), sum_const, nsmul_eq_mul, c2]
  have sw2 : ∑ j, w j ^ 2 = 1 + (N - 1) * M ^ 2 := by
    rw [sum_oneSmall i₀, w0, sum_congr rfl fun j hj => by rw [wM j (ne_of_mem_erase hj)], sum_const, nsmul_eq_mul, c2]; simp
  have W0 : 0 < ∑ j, w j := by rw [sw]; nlinarith
  -- the denominator
  have den : M ≤ ∑ j, w j - (∑ j, w j ^ 2) / ∑ j, w j := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ W0, sw, sw2]
    nlinarith [mul_nonneg (show 0 ≤ N - 3 by linarith) (show 0 ≤ M ^ 2 by positivity), mul_nonneg (show 0 ≤ N - 3 by linarith) (show 0 ≤ (N - 3) * M ^ 2 from mul_nonneg (by linarith) (by positivity)), mul_nonneg (show 0 ≤ N - 3 by linarith) (show 0 ≤ M by linarith)]
  -- the spread is at most the square around zero
  have spread : ∑ j, w j * (y j - wAvg w y) ^ 2 ≤ (D + R) ^ 2 + N * R ^ 2 := by
    have h1 : ∑ j, w j * (y j - wAvg w y) ^ 2 = ∑ j, w j * y j ^ 2 - (∑ j, w j) * wAvg w y ^ 2 := by
      have h2 : ∑ j, w j * y j = (∑ j, w j) * wAvg w y := by rw [wAvg, mul_div_cancel₀ _ W0.ne']
      have h3 : ∀ j, w j * (y j - wAvg w y) ^ 2 = w j * y j ^ 2 - 2 * wAvg w y * (w j * y j) + wAvg w y ^ 2 * w j := fun j => by ring
      simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2]; ring
    have h4 : ∀ j ≠ i₀, w j * y j ^ 2 ≤ R ^ 2 := fun j hj => by
      have : w j * y j ^ 2 = e j ^ 2 := by
        simp only [hy, smallData, ← hw, ite_eq_right hj, zero_add, div_pow, Real.sq_sqrt (wpos j).le]; exact mul_div_cancel₀ _ (wpos j).ne'
      rw [this]; exact sq_le_sq' (abs_le.1 (he j)).1 (abs_le.1 (he j)).2
    have h5 : ∑ j ∈ univ.erase i₀, w j * y j ^ 2 ≤ (N - 1) * R ^ 2 := by
      refine (sum_le_sum fun j hj => h4 j (ne_of_mem_erase hj)).trans ?_
      rw [sum_const, nsmul_eq_mul, c2]
    have h6 : w i₀ * y i₀ ^ 2 ≤ (D + R) ^ 2 := by
      rw [w0, y0, one_mul]; have := abs_le.1 (he i₀); nlinarith
    rw [h1, sum_oneSmall i₀ fun j => w j * y j ^ 2]
    nlinarith [mul_nonneg W0.le (sq_nonneg (wAvg w y)), sq_nonneg R]
  have M0 : 0 < M := by linarith
  refine max_le (by positivity) ?_
  change (∑ j, w j * (y j - wAvg w y) ^ 2 - (N - 1) * s) / (∑ j, w j - (∑ j, w j ^ 2) / ∑ j, w j) ≤ _
  refine div_le_div₀ (by positivity) (by nlinarith) M0 den

omit [DecidableEq J] in
lemma weight_bound {N g d : ℝ} (hN : 3 ≤ N) (hg : 0 < g) (hd : (N - 1) * g ≤ d) :
    g ^ 2 / 2 ≤ (N - 1) * (g - g * g / d) ^ 2 := by
  have hn : 0 < N - 1 := by linarith
  have d0 : 0 < d := lt_of_lt_of_le (mul_pos hn hg) hd
  have h1 : g * g / d ≤ g / (N - 1) := by
    rw [div_le_div_iff₀ d0 hn]
    have := mul_le_mul_of_nonneg_left hd hg.le
    linarith
  have h2 : 0 ≤ g - g / (N - 1) := by
    rw [sub_nonneg, div_le_iff₀ hn]; exact le_mul_of_one_le_right hg.le (by linarith)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 (show g - g / (N - 1) ≤ g - g * g / d by linarith) 2) hn.le
  refine le_trans ?_ h3
  have : (N - 1) * (g - g / (N - 1)) ^ 2 = g ^ 2 * ((N - 2) ^ 2 / (N - 1)) := by field_simp; ring
  rw [this, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg g)
  rw [div_le_div_iff₀ two_pos hn]; nlinarith

lemma trace_sq_mul_diagonal {R : Matrix J J ℝ} (h : ∀ i j, R i j = R j i) (v : J → ℝ) :
    trace (R * R * diagonal v) = ∑ i, v i * ∑ j, R i j ^ 2 := by
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, mul_comm]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [h j i, sq])

/-- The projection for the average with precisions `k`: `Rᵢⱼ = kᵢδᵢⱼ − kᵢkⱼ/Σk`. -/
lemma minqueR_one_apply {k : J → ℝ} (hk : ∀ j, 0 < k j) (hJ : Nonempty J) (i j : J) :
    Model.minqueR (diagonal fun j => (k j)⁻¹) (YearShift.oneCol J) i j = (if i = j then k i else 0) - k i * k j / ∑ j, k j := by
  have d0 : 0 < ∑ j, k j := sum_pos (fun j _ => hk j) univ_nonempty
  have hsum : ((YearShift.oneCol J)ᵀ * diagonal k * YearShift.oneCol J)⁻¹ = (∑ j, k j)⁻¹ • (1 : Matrix Unit Unit ℝ) := by
    refine inv_eq_right_inv ?_
    ext a b
    simp [Matrix.mul_apply, YearShift.oneCol, diagonal_apply, d0.ne']
  refine (TariffTau2.residK_apply hk (X := YearShift.oneCol J) i j).trans ?_
  rw [hsum]
  simp [Matrix.mul_apply, YearShift.oneCol]
  ring

set_option maxHeartbeats 800000 in
/-- One step of MINQUE from there also falls to zero: the step's square for the small cohort is divided by the squared weight of the others. -/
lemma mqTau_le (hJ : 3 ≤ Fintype.card J) (i₀ : J) {R D M s s₀ : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hM1 : 1 ≤ M) {e : J → ℝ} (he : ∀ j, |e j| ≤ R)
    (hs₀ : 0 < s₀) (hs : s₀ ≤ s) : mqTau (oneSmall i₀ M) (smallData i₀ D M e) s ≤
      2 * (4 * (1 + ((D + R) ^ 2 + Fintype.card J * R ^ 2) / s₀) ^ 2 * (D + R) ^ 2
        + Fintype.card J * (8 * R ^ 2 + 2 * (1 + ((D + R) ^ 2 + Fintype.card J * R ^ 2) / s₀) ^ 2 * (D + R) ^ 2)) / M := by
  have s0 : 0 < s := hs₀.trans_le hs
  have hτ := bsTau_le hJ i₀ hD hM1 he s0
  set t := bsTau (oneSmall i₀ M) (smallData i₀ D M e) s with ht
  have t0 : 0 ≤ t := le_max_left _ _
  set w := oneSmall i₀ M with hw
  set y : J → ℝ := smallData i₀ D M e with hy
  set A := (D + R) ^ 2 + Fintype.card J * R ^ 2 with hA
  have A0 : 0 ≤ A := by positivity
  set c := 1 + A / s₀ with hc
  have c0 : 0 ≤ c := by positivity
  have M0 : 0 < M := by linarith
  have w0 : w i₀ = 1 := by simp [hw, oneSmall]
  have wM : ∀ j ≠ i₀, w j = M := fun j hj => by simp [hw, oneSmall, hj]
  have wpos : ∀ j, 0 < w j := fun j => by
    rcases eq_or_ne j i₀ with rfl | hj
    · rw [w0]; exact one_pos
    · rw [wM j hj]; exact M0
  have hn : (3 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have c2 : ((univ.erase i₀).card : ℝ) = Fintype.card J - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega)]; simp
  set N : ℝ := (Fintype.card J : ℝ)
  have y0 : |y i₀| ≤ D + R := by
    have : y i₀ = D + e i₀ := by simp [hy, smallData, ← hw, w0]
    rw [this]; exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hD]; linarith [he i₀])
  set r := R / √M with hr
  have r0 : 0 ≤ r := by positivity
  have r2 : r ^ 2 = R ^ 2 / M := by rw [hr, div_pow, Real.sq_sqrt M0.le]
  have rR : r ≤ R := div_le_self hR (Real.one_le_sqrt.2 hM1)
  have yj : ∀ j ≠ i₀, |y j| ≤ r := fun j hj => by
    simp only [hy, smallData, ← hw, ite_eq_right hj, zero_add, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), wM j hj]
    exact div_le_div_of_nonneg_right (he j) (Real.sqrt_nonneg _)
  -- precisions
  set k : J → ℝ := fun j => (s / w j + t)⁻¹ with hk
  have kpos : ∀ j, 0 < k j := fun j => inv_pos.2 (add_pos_of_pos_of_nonneg (div_pos s0 (wpos j)) t0)
  set g := (s / M + t)⁻¹ with hg
  have g0 : 0 < g := inv_pos.2 (by positivity)
  have kj : ∀ j ≠ i₀, k j = g := fun j hj => by simp only [hk, wM j hj, hg]
  set q := k i₀ / g with hq
  have q0 : 0 ≤ q := (div_pos (kpos _) g0).le
  have kq : k i₀ = q * g := by rw [hq, div_mul_cancel₀ _ g0.ne']
  have q1 : q ≤ c / M := by
    have e1 : q = (s / M + t) / (s + t) := by simp only [hq, hk, hg, w0, div_one]; rw [inv_div_inv]
    rw [e1, div_le_div_iff₀ (by positivity) M0]
    have h1 : t * M ≤ A := (le_div_iff₀ M0).1 hτ
    have h2 : A ≤ A / s₀ * s := by rw [div_mul_eq_mul_div, le_div_iff₀ hs₀]; exact mul_le_mul_of_nonneg_left hs A0
    have h3 : (s / M + t) * M = s + t * M := by field_simp
    rw [h3, hc]
    nlinarith [mul_nonneg (div_nonneg A0 hs₀.le) t0]
  set d := ∑ j, k j with hd
  have dS : d = k i₀ + (N - 1) * g := by
    rw [hd, sum_oneSmall i₀, sum_congr rfl fun j hj => kj j (ne_of_mem_erase hj), sum_const, nsmul_eq_mul, c2]
  have dge : (N - 1) * g ≤ d := by rw [dS]; linarith [kpos i₀]
  have d0 : 0 < d := lt_of_lt_of_le (mul_pos (by linarith) g0) dge
  -- the projection
  have hK : diagonal (fun j => s / w j) + t • (1 : Matrix J J ℝ) = diagonal fun j => (k j)⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hk]
    · simp [h]
  set Rr := Model.minqueR (diagonal (fun j => s / w j) + t • (1 : Matrix J J ℝ)) (YearShift.oneCol J) with hRr
  have Rij : ∀ i j, Rr i j = (if i = j then k i else 0) - k i * k j / d := fun i j => by rw [hRr, hK]; exact minqueR_one_apply kpos ⟨i₀⟩ i j
  set a := (∑ j, k j * y j) / d with ha
  have ua : ∀ j, (Rr *ᵥ y) j = k j * (y j - a) := fun j => by
    simp only [mulVec, dotProduct, Rij, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
    have : ∑ x, k j * k x / d * y x = k j * a := by
      rw [ha, mul_div_assoc', mul_sum, sum_div]; exact sum_congr rfl fun x _ => by ring
    rw [this]; ring
  -- the average
  have a1 : |a| ≤ r + q * (D + R) := by
    rw [ha, abs_div, abs_of_pos d0, div_le_iff₀ d0]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_oneSmall i₀]
    have h1 : ∑ j ∈ univ.erase i₀, |k j * y j| ≤ (N - 1) * (g * r) := by
      refine (sum_le_sum fun j hj => ?_).trans (by rw [sum_const, nsmul_eq_mul, c2])
      rw [abs_mul, abs_of_pos (kpos j), kj j (ne_of_mem_erase hj)]
      exact mul_le_mul_of_nonneg_left (yj j (ne_of_mem_erase hj)) g0.le
    have h2 : |k i₀ * y i₀| ≤ q * g * (D + R) := by
      rw [abs_mul, abs_of_pos (kpos _), kq]; exact mul_le_mul_of_nonneg_left y0 (by positivity)
    have h3 := mul_le_mul_of_nonneg_left dge (show 0 ≤ r + q * (D + R) by positivity)
    have h4 : 0 ≤ (N - 2) * (q * g * (D + R)) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have a2 : |a| ≤ D + R := by
    rw [ha, abs_div, abs_of_pos d0, div_le_iff₀ d0]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hd, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_pos (kpos j), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (kpos j).le
    rcases eq_or_ne j i₀ with rfl | hj
    · exact y0
    · linarith [yj j hj]
  -- the numerator
  have num : (Rr *ᵥ y) ⬝ᵥ (Rr *ᵥ y) ≤ g ^ 2 * (4 * q ^ 2 * (D + R) ^ 2 + N * (8 * r ^ 2 + 2 * q ^ 2 * (D + R) ^ 2)) := by
    simp only [dotProduct, ua]
    rw [sum_oneSmall i₀ fun j => k j * (y j - a) * (k j * (y j - a))]
    have h1 : k i₀ * (y i₀ - a) * (k i₀ * (y i₀ - a)) ≤ g ^ 2 * (4 * q ^ 2 * (D + R) ^ 2) := by
      have : (y i₀ - a) ^ 2 ≤ (2 * (D + R)) ^ 2 := sq_le_sq' (by linarith [abs_le.1 y0, abs_le.1 a2]) (by linarith [abs_le.1 y0, abs_le.1 a2])
      have h := mul_le_mul_of_nonneg_left this (sq_nonneg (q * g))
      rw [kq]; linarith
    have h2 : ∑ j ∈ univ.erase i₀, k j * (y j - a) * (k j * (y j - a)) ≤ (N - 1) * (g ^ 2 * (8 * r ^ 2 + 2 * q ^ 2 * (D + R) ^ 2)) := by
      refine (sum_le_sum fun j hj => ?_).trans (by rw [sum_const, nsmul_eq_mul, c2])
      rw [kj j (ne_of_mem_erase hj)]
      have h3 := abs_le.1 (yj j (ne_of_mem_erase hj))
      have h4 := abs_le.1 a1
      have : (y j - a) ^ 2 ≤ (2 * r + q * (D + R)) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      have h5 : (2 * r + q * (D + R)) ^ 2 ≤ 8 * r ^ 2 + 2 * q ^ 2 * (D + R) ^ 2 := by nlinarith [sq_nonneg (2 * r - q * (D + R))]
      have h := mul_le_mul_of_nonneg_left (this.trans h5) (sq_nonneg g)
      linarith
    have h6 : 0 ≤ g ^ 2 * (8 * r ^ 2 + 2 * q ^ 2 * (D + R) ^ 2) := by positivity
    linarith
  -- the denominator
  have Rs : ∀ i j, Rr i j = Rr j i := fun i j => by
    rw [Rij, Rij]; congr 1
    · by_cases h : i = j
      · subst h; rfl
      · simp [h, Ne.symm h]
    · ring
  have trD := trace_sq_mul_diagonal Rs
  have tr1 : trace (Rr * Rr) = ∑ i, ∑ j, Rr i j ^ 2 := by simpa using trD fun _ => 1
  have den : g ^ 2 / 2 ≤ trace (Rr * Rr) := by
    rw [tr1]
    calc g ^ 2 / 2 ≤ (N - 1) * (g - g * g / d) ^ 2 := weight_bound hn g0 dge
      _ ≤ ∑ j ∈ univ.erase i₀, Rr j j ^ 2 := by
          rw [← c2, ← nsmul_eq_mul, ← sum_const]; refine sum_le_sum fun j hj => le_of_eq ?_
          rw [Rij, kj j (ne_of_mem_erase hj), ite_eq_left rfl]
      _ ≤ ∑ j, Rr j j ^ 2 := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => sq_nonneg _
      _ ≤ _ := sum_le_sum fun i _ => single_le_sum (f := fun j => Rr i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  have trS : 0 ≤ trace (Rr * Rr * diagonal fun j => s / w j) := by
    rw [trD]; exact sum_nonneg fun i _ => mul_nonneg (div_pos s0 (wpos i)).le (sum_nonneg fun j _ => sq_nonneg _)
  -- together
  have qs : q ^ 2 ≤ c ^ 2 / M := by
    have h1 := pow_le_pow_left₀ q0 q1 2
    refine h1.trans ?_
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg c) M0 (le_self_pow₀ hM1 two_ne_zero)
  refine max_le (by positivity) ?_
  change ((Rr *ᵥ y) ⬝ᵥ (Rr *ᵥ y) - trace (Rr * Rr * diagonal fun j => s / w j)) / trace (Rr * Rr) ≤ _
  have h7 : (4 * q ^ 2 * (D + R) ^ 2 + N * (8 * r ^ 2 + 2 * q ^ 2 * (D + R) ^ 2))
      ≤ (4 * c ^ 2 * (D + R) ^ 2 + N * (8 * R ^ 2 + 2 * c ^ 2 * (D + R) ^ 2)) / M := by
    have h := mul_le_mul_of_nonneg_right qs (sq_nonneg (D + R))
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ N by linarith)
    rw [r2]
    refine (show _ ≤ 4 * (c ^ 2 / M * (D + R) ^ 2) + (8 * (N * (R ^ 2 / M)) + 2 * (N * (c ^ 2 / M * (D + R) ^ 2))) by linarith).trans (le_of_eq ?_)
    ring
  set Z := (4 * c ^ 2 * (D + R) ^ 2 + N * (8 * R ^ 2 + 2 * c ^ 2 * (D + R) ^ 2)) with hZ
  have Z0 : 0 ≤ Z := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) den)]
  have h8 := num.trans (mul_le_mul_of_nonneg_left h7 (sq_nonneg g))
  have h9 := mul_le_mul_of_nonneg_left den (show 0 ≤ 2 * Z / M by positivity)
  have : 2 * Z / M * (g ^ 2 / 2) = g ^ 2 * (Z / M) := by ring
  linarith

/-- The two estimators of the level variance, both cut at zero: Bühlmann–Straub's, and one step of MINQUE from it. -/
inductive Fit | bs | minque

/-- The estimator's value. -/
noncomputable def Fit.tau : Fit → (J → ℝ) → (J → ℝ) → ℝ → ℝ
  | .bs => bsTau
  | .minque => mqTau

omit [DecidableEq J] in
lemma Fit.tau_nonneg [DecidableEq J] (f : Fit) (w y : J → ℝ) (s : ℝ) : 0 ≤ f.tau w y s := by cases f <;> exact le_max_left _ _

/-- Whatever the small cohort's level, large enough others bring the estimate below the noise. -/
lemma Fit.exists_tau_le (f : Fit) (hJ : 3 ≤ Fintype.card J) (i₀ : J) {R D s₀ : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hs₀ : 0 < s₀) :
    ∃ M, 1 ≤ M ∧ ∀ e : J → ℝ, (∀ j, |e j| ≤ R) → ∀ s, s₀ ≤ s → f.tau (oneSmall i₀ M) (smallData i₀ D M e) s ≤ s := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, ∀ M, 1 ≤ M → ∀ e : J → ℝ, (∀ j, |e j| ≤ R) → ∀ s, s₀ ≤ s → f.tau (oneSmall i₀ M) (smallData i₀ D M e) s ≤ Z / M := by
    cases f
    · exact ⟨_, fun M hM e he s hs => bsTau_le hJ i₀ hD hM he (hs₀.trans_le hs)⟩
    · exact ⟨_, fun M hM e he s hs => mqTau_le hJ i₀ hR hD hM he hs₀ hs⟩
  refine ⟨max 1 (Z / s₀), le_max_left _ _, fun e he s hs => (hZ _ (le_max_left _ _) e he s hs).trans (le_trans ?_ hs)⟩
  rw [div_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)), mul_comm, ← div_le_iff₀ hs₀]
  exact le_max_right _ _

/-- **Neither Bühlmann–Straub's own `τ̂²` nor one step of MINQUE from it has a guarantee**: at least three cohorts, *any* law of the standardized noise `e` and of the noise estimate `s`
(not always zero; from the same data or not). For every bound `C` there are volumes and levels for which the rates' mean total error exceeds `C`,
while own experience's stays `E Σeⱼ²`, the same for all volumes and levels. -/
theorem exists_rateAt_error_gt (f : Fit) (hJ : 3 ≤ Fintype.card J) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {e : Ω → J → ℝ} {s : Ω → ℝ} (me : ∀ j, Measurable fun x => e x j) (ms : Measurable s) (hs : Pr {x | 0 < s x} ≠ 0) (C : ℝ) :
    ∃ w μ : J → ℝ, (∀ j, 1 ≤ w j) ∧ (∀ x, ∑ j, w j * ((μ j + e x j / √(w j)) - μ j) ^ 2 = ∑ j, e x j ^ 2) ∧
      ENNReal.ofReal C < ∫⁻ x, ENNReal.ofReal (∑ j, w j * (rateAt w (fun j => μ j + e x j / √(w j)) (s x) (f.tau w (fun j => μ j + e x j / √(w j)) (s x)) j - μ j) ^ 2) ∂Pr := by
  obtain ⟨i₀⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  -- a set of positive probability on which the noise is bounded
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Pr {x | (∀ j, |e x j| ≤ k) ∧ 1 / ((k : ℝ) + 1) ≤ s x} ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hs (measure_mono_null (fun x (hx : 0 < s x) => ?_) (measure_iUnion_null hc))
    obtain ⟨k₁, h₁⟩ := exists_nat_one_div_lt hx
    obtain ⟨k₂, h₂⟩ := exists_nat_ge (∑ j, |e x j|)
    refine Set.mem_iUnion.2 ⟨max k₁ k₂, fun j => ?_, ?_⟩
    · exact (single_le_sum (f := fun j => |e x j|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans (h₂.trans (by exact_mod_cast le_max_right _ _))
    · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) h₁.le
      have : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left _ _
      linarith
  set G := {x | (∀ j, |e x j| ≤ k) ∧ 1 / ((k : ℝ) + 1) ≤ s x} with hG
  have mG : MeasurableSet G := by
    have : G = (⋂ j, {x | |e x j| ≤ k}) ∩ {x | 1 / ((k : ℝ) + 1) ≤ s x} := by ext x; simp [hG]
    rw [this]
    exact (MeasurableSet.iInter fun j => measurableSet_le (continuous_abs.measurable.comp (me j)) measurable_const).inter
      (measurableSet_le measurable_const ms)
  have hG1 : Pr G ≠ ⊤ := measure_ne_top _ _
  set p := (Pr G).toReal with hp
  have p0 : 0 < p := ENNReal.toReal_pos hk hG1
  set E := (max C 0 + 1) / p with hE
  have E0 : 0 < E := div_pos (by positivity) p0
  set D : ℝ := 3 * √E + 5 * k with hD
  obtain ⟨M, M1, hM⟩ := f.exists_tau_le hJ i₀ (R := k) (D := D) (s₀ := 1 / ((k : ℝ) + 1)) (by positivity) (by positivity) (by positivity)
  have w1 : ∀ j, 1 ≤ oneSmall i₀ M j := fun j => by unfold oneSmall; split_ifs <;> [exact le_rfl; exact M1]
  refine ⟨oneSmall i₀ M, fun j => if j = i₀ then D else 0, w1, fun x => sum_congr rfl fun j _ => ?_, ?_⟩
  · have := zero_lt_one.trans_le (w1 j)
    rw [add_sub_cancel_left, div_pow, Real.sq_sqrt this.le, mul_div_cancel₀ _ this.ne']
  have low : ∀ x ∈ G, ENNReal.ofReal E ≤ ENNReal.ofReal (∑ j, oneSmall i₀ M j * (rateAt (oneSmall i₀ M) (smallData i₀ D M (e x)) (s x)
      (f.tau (oneSmall i₀ M) (smallData i₀ D M (e x)) (s x)) j - if j = i₀ then D else 0) ^ 2) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (rateAt_error hJ i₀ (R := k) (D := D) (by positivity) ?_ M1 hx.1
      (lt_of_lt_of_le (by positivity) hx.2) (f.tau_nonneg _ _ _) (hM _ hx.1 _ hx.2)))
    · rw [hD, show (3 * √E + 5 * (k : ℝ) - 5 * k) / 3 = √E by ring, Real.sq_sqrt E0.le]
    · rw [hD]; linarith [Real.sqrt_nonneg E]
  calc ENNReal.ofReal C < ENNReal.ofReal (E * p) := by
        rw [hE, div_mul_cancel₀ _ p0.ne']
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith [le_max_left C 0])
    _ = ENNReal.ofReal E * Pr G := by rw [ENNReal.ofReal_mul E0.le, hp, ENNReal.ofReal_toReal hG1]
    _ = ∫⁻ _ in G, ENNReal.ofReal E ∂Pr := (setLIntegral_const _ _).symm
    _ ≤ _ := (setLIntegral_mono' mG low).trans (setLIntegral_le_lintegral _ _)
end BS
end Credibility.SpreadPrice
