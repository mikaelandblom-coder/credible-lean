import Credibility.Selection.SpreadGuarantee
import Credibility.Fitting.TariffTau2
import Credibility.Fitting.YearShift
import Credibility.Price.PortfolioSafe
/-!
# One small cohort far out: the package's default and Bühlmann–Straub's `τ̂²` have no guarantee (Findings 164, 186) [F]

`J ≥ 3` cohorts, one of volume 1 and level `D`, the others of volume `M` and level 0. The noise table comes from differences within cohorts and does not see the levels. The moment estimate of the level
variance and one step of MINQUE from it weigh the small cohort's square down as `M` grows (`startTau_le`, `stepTau_le`: at most a constant over `M`), so its rate goes to the others' level, whatever `D` is
(`abs_blendRate_le`, `Fit.exists_abs_rate_le`). `D` is free, so the error is too.

* `exists_blendRate_error_gt`: either estimator, any noise table within constant factors of a noise estimate `s` (correlations, own variances), any joint law of the noise and of `s` (not always zero): the
  mean total error has no bound, while own experience's does not depend on volumes and levels. One variance and no correlation gives the usual rate (`blendRate_diagonal`).
* `default_no_guarantee`: the same for the table that `corrBS/3` fits (`fitTable`, `between_fitTable`, `ownWeight_le`).

The Fay–Herriot `τ̂²` cannot do this (`integral_rate_le_any`). How far the levels spread is what limits the damage, for every `τ̂² ≥ 0` (`rateAt_loss_le`).
-/

open Finset Matrix MeasureTheory
open Credibility.Core
namespace Credibility.SpreadPrice
/-! ### The credibility rate on its own table -/

section BS

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Volume-weighted average. -/
noncomputable def wAvg (w y : J → ℝ) : ℝ := (∑ j, w j * y j) / ∑ j, w j

/-- The credibility rate with level variance `τ`: factor `z = wτ/(wτ + s)`, average weighted by `z` (by volume if `τ = 0`). -/
noncomputable def rateAt (w y : J → ℝ) (s τ : ℝ) (j : J) : ℝ :=
  let z : J → ℝ := fun i => w i * τ / (w i * τ + s)
  z j * y j + (1 - z j) * wAvg (if τ = 0 then w else z) y

section Formula

variable {w : J → ℝ} (hw : ∀ j, 0 < w j) [Nonempty J]

omit [DecidableEq J] [Fintype J] in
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

end BS

section Table

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The noise table of the own means: `C` in standardized units, `Sᵢⱼ = Cᵢⱼ/√(wᵢwⱼ)`. -/
noncomputable def noiseTable (w : J → ℝ) (C : Matrix J J ℝ) : Matrix J J ℝ := of fun i j => C i j / (√(w i) * √(w j))

/-- The moment estimate of the level variance with a given noise table (thesis eq. (39)), cut at zero. -/
noncomputable def startTau (w : J → ℝ) (S : Matrix J J ℝ) (y : J → ℝ) : ℝ :=
  max 0 ((∑ j, w j * (y j - wAvg w y) ^ 2 - (∑ j, w j * S j j - (w ⬝ᵥ (S *ᵥ w)) / ∑ j, w j)) / (∑ j, w j - (∑ j, w j ^ 2) / ∑ j, w j))

/-- One step of MINQUE from there, cut at zero. -/
noncomputable def stepTau (w : J → ℝ) (S : Matrix J J ℝ) (y : J → ℝ) : ℝ := max 0 (YearShift.minqueTau S (startTau w S y) y)

/-- The blend of own mean and average with the best weights on the table `S + τ·1`. -/
noncomputable def blendRate (S : Matrix J J ℝ) (τ : ℝ) (y : J → ℝ) (j : J) : ℝ :=
  let K := S + τ • (1 : Matrix J J ℝ)
  let z := (1 - glsWeight K j) * τ / (K j j - (invTotal K)⁻¹)
  z * y j + (1 - z) * (glsWeight K ⬝ᵥ y)

/-- `C` lies between `a` and `b`. -/
def Between (C : Matrix J J ℝ) (a b : ℝ) : Prop := C.IsHermitian ∧ ∀ x : J → ℝ, a * ∑ j, x j ^ 2 ≤ x ⬝ᵥ (C *ᵥ x) ∧ x ⬝ᵥ (C *ᵥ x) ≤ b * ∑ j, x j ^ 2

variable {w y : J → ℝ} {C : Matrix J J ℝ} {a b : ℝ}

omit [DecidableEq J] in
lemma form_noiseTable (x : J → ℝ) : x ⬝ᵥ (noiseTable w C *ᵥ x) = (fun j => x j / √(w j)) ⬝ᵥ (C *ᵥ fun j => x j / √(w j)) := by
  simp only [dotProduct, mulVec, noiseTable, of_apply, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable (hw : ∀ j, 0 < w j) (h : Between C a b)
include hw h

omit [DecidableEq J] in
lemma form_ge (x : J → ℝ) : a * ∑ j, x j ^ 2 / w j ≤ x ⬝ᵥ (noiseTable w C *ᵥ x) ∧ x ⬝ᵥ (noiseTable w C *ᵥ x) ≤ b * ∑ j, x j ^ 2 / w j := by
  have := h.2 fun j => x j / √(w j)
  simp only [div_pow, Real.sq_sqrt (hw _).le] at this
  rwa [form_noiseTable]

omit hw h in
lemma form_add (x : J → ℝ) (τ : ℝ) : x ⬝ᵥ ((noiseTable w C + τ • (1 : Matrix J J ℝ)) *ᵥ x) = x ⬝ᵥ (noiseTable w C *ᵥ x) + τ * ∑ j, x j ^ 2 := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, sq]

variable (a0 : 0 < a)
include a0

lemma posDef_table {τ : ℝ} (τ0 : 0 ≤ τ) : (noiseTable w C + τ • (1 : Matrix J J ℝ)).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i j
    have := congrFun (congrFun h.1 i) j
    simp only [conjTranspose_apply, star_trivial] at this
    by_cases e : i = j
    · subst e; simp [noiseTable]
    · simp [noiseTable, e, Ne.symm e, this, mul_comm]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h1 : 0 < ∑ j, x j ^ 2 / w j := sum_pos' (fun j _ => div_nonneg (sq_nonneg _) (hw j).le) ⟨i, mem_univ _, div_pos (pow_pos (abs_pos.2 hi) 2 |>.trans_eq (sq_abs _)) (hw i)⟩
    rw [star_trivial, form_add]
    have := (form_ge hw h x).1
    have := mul_pos a0 h1
    have := mul_nonneg τ0 (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (x j))
    linarith

/-- The start is at most the weighted square of the data over the denominator. -/
lemma startTau_le [Nonempty J] {G : ℝ} (hG : 0 < G) (den : G ≤ ∑ j, w j - (∑ j, w j ^ 2) / ∑ j, w j) :
    startTau w (noiseTable w C) y ≤ (∑ j, w j * y j ^ 2) / G := by
  have W0 : 0 < ∑ j, w j := sum_pos (fun j _ => hw j) univ_nonempty
  have Q0 : 0 ≤ ∑ j, w j * y j ^ 2 := sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)
  refine max_le (by positivity) (div_le_div₀ Q0 ?_ hG den)
  have h1 : ∑ j, w j * (y j - wAvg w y) ^ 2 = ∑ j, w j * y j ^ 2 - (∑ j, w j) * wAvg w y ^ 2 := by
    have h2 : ∑ j, w j * y j = (∑ j, w j) * wAvg w y := by rw [wAvg, mul_div_cancel₀ _ W0.ne']
    have h3 : ∀ j, w j * (y j - wAvg w y) ^ 2 = w j * y j ^ 2 - 2 * wAvg w y * (w j * y j) + wAvg w y ^ 2 * w j := fun j => by ring
    simp only [h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, h2]; ring
  -- the noise part is nonnegative: Cauchy for the table
  have hS := posDef_table hw h a0 le_rfl
  rw [zero_smul, add_zero] at hS
  have h4 : (w ⬝ᵥ (noiseTable w C *ᵥ w)) / ∑ j, w j ≤ ∑ j, w j * noiseTable w C j j := by
    have hf : ∀ i j, 2 * (w i * w j * noiseTable w C i j) ≤ w i * w j * (noiseTable w C i i + noiseTable w C j j) := fun i j => by
      have h5 := form_nonneg hS (Pi.single i 1 - Pi.single j 1)
      have h6 : noiseTable w C j i = noiseTable w C i j := congrFun (congrFun (posDef_symm hS) i) j
      simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_single_one, single_one_dotProduct, col_apply, h6] at h5
      nlinarith [mul_pos (hw i) (hw j)]
    have h7 := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => hf i j
    have h8 : ∑ i, ∑ j, w i * w j * (noiseTable w C i i + noiseTable w C j j) = 2 * ((∑ j, w j) * ∑ j, w j * noiseTable w C j j) := by
      have e1 : ∀ i j, w i * w j * (noiseTable w C i i + noiseTable w C j j) = (w i * noiseTable w C i i) * w j + w i * (w j * noiseTable w C j j) := fun i j => by ring
      simp only [e1, sum_add_distrib, ← mul_sum, ← sum_mul]; ring
    have h9 : ∑ i, ∑ j, 2 * (w i * w j * noiseTable w C i j) = 2 * (w ⬝ᵥ (noiseTable w C *ᵥ w)) := by
      simp only [dotProduct, mulVec, mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [h8, h9] at h7
    rw [div_le_iff₀ W0]; linarith
  rw [h1]
  nlinarith [mul_nonneg W0.le (sq_nonneg (wAvg w y))]

/-- One step of MINQUE: at most the weighted square of the data times the noise of the largest cohorts plus the start. -/
lemma stepTau_le {M : ℝ} (hM : ∀ j, w j ≤ M) {i k : J} (hik : i ≠ k) (hi : w i = M) (hk : w k = M) (hab : a ≤ b) :
    stepTau w (noiseTable w C) y ≤ (∑ j, w j * y j ^ 2) / a * ((b / a) ^ 2 * (a / M + startTau w (noiseTable w C) y)) := by
  have M0 : 0 < M := hi ▸ hw i
  set t := startTau w (noiseTable w C) y with ht
  have t0 : 0 ≤ t := le_max_left _ _
  set S := noiseTable w C with hSd
  set Q := ∑ j, w j * y j ^ 2 with hQ
  have Q0 : 0 ≤ Q := sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)
  have hK := posDef_table hw h a0 t0
  have hKs := posDef_symm hK
  have : Nonempty J := ⟨i⟩
  have hX : Function.Injective (YearShift.oneCol J).mulVec := injective_ones
  set K := S + t • (1 : Matrix J J ℝ) with hKd
  set R := residK K (YearShift.oneCol J) with hR
  have hRs : Rᵀ = R := residK_transpose hKs _
  set v := R *ᵥ y with hv
  set ℓ := a / M + t with hℓ
  have ℓ0 : 0 < ℓ := by positivity
  -- the numerator
  have quadv : v ⬝ᵥ (K *ᵥ v) = y ⬝ᵥ v := by rw [hv, residK_quad hK hX, dotProduct_comm]
  have n1 : ℓ * (v ⬝ᵥ v) ≤ y ⬝ᵥ v := by
    rw [← quadv, form_add]
    refine le_trans ?_ (add_le_add_left (form_ge hw h v).1 _)
    have : ∑ j, v j ^ 2 / M ≤ ∑ j, v j ^ 2 / w j := sum_le_sum fun j _ => div_le_div_of_nonneg_left (sq_nonneg _) (hw j) (hM j)
    rw [← sum_div] at this
    have h2 := mul_le_mul_of_nonneg_left this a0.le
    have h3 : v ⬝ᵥ v = ∑ j, v j ^ 2 := by simp only [dotProduct, sq]
    rw [h3, hℓ, add_mul]
    have h4 : a / M * ∑ j, v j ^ 2 = a * ((∑ j, v j ^ 2) / M) := by ring
    linarith
  have n2 : y ⬝ᵥ v ≤ Q / a := by
    have c1 : (y ⬝ᵥ v) ^ 2 ≤ Q * ∑ j, v j ^ 2 / w j := by
      have := sum_mul_sq_le_sq_mul_sq univ (fun j => √(w j) * y j) fun j => v j / √(w j)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · simp only [dotProduct]; congr 1; exact sum_congr rfl fun j _ => by have := (Real.sqrt_pos.2 (hw j)).ne'; field_simp
      · simp only [mul_pow, div_pow, Real.sq_sqrt (hw _).le, hQ]
    have c2 : a * ∑ j, v j ^ 2 / w j ≤ y ⬝ᵥ v := by
      rw [← quadv, form_add]
      have := (form_ge hw h v).1
      have := mul_nonneg t0 (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (v j))
      linarith
    rw [le_div_iff₀ a0]
    by_contra hc
    push Not at hc
    have p0 : 0 < y ⬝ᵥ v := by by_contra hn; push Not at hn; nlinarith
    have := mul_le_mul_of_nonneg_left c2 Q0
    nlinarith
  have num : v ⬝ᵥ v ≤ Q / a / ℓ := by rw [le_div_iff₀ ℓ0]; linarith
  -- the denominator
  set u : J → ℝ := Pi.single i 1 - Pi.single k 1 with hu
  have uu : ∀ f : J → ℝ, ∑ j, u j ^ 2 * f j = f i + f k := fun f => by
    have : ∀ j, u j ^ 2 * f j = (if j = i then f j else 0) + if j = k then f j else 0 := fun j => by
      simp only [hu, Pi.sub_apply, Pi.single_apply]
      by_cases e1 : j = i
      · subst e1; simp [hik]
      · by_cases e2 : j = k
        · subst e2; simp [e1]
        · simp [e1, e2]
    simp [this, sum_add_distrib]
  have u2 : ∑ j, u j ^ 2 = 2 := by have := uu fun _ => 1; simp only [mul_one] at this; rw [this]; norm_num
  have uK : u ⬝ᵥ (K *ᵥ u) ≤ 2 * (b / M + t) := by
    rw [form_add, u2]
    have h1 := (form_ge hw h u).2
    have h2 := uu fun j => (w j)⁻¹
    simp only [← div_eq_mul_inv, hi, hk] at h2
    rw [h2] at h1
    have : b * (M⁻¹ + M⁻¹) = 2 * (b / M) := by ring
    linarith
  have hu0 : (YearShift.oneCol J)ᵀ *ᵥ u = 0 := by
    ext x; simp [mulVec, dotProduct, YearShift.oneCol, hu, sum_sub_distrib]
  have uR : (2 : ℝ) ^ 2 ≤ (u ⬝ᵥ (R *ᵥ u)) * (u ⬝ᵥ (K *ᵥ u)) := by
    have h1 : (R *ᵥ u) ⬝ᵥ (K *ᵥ u) = 2 := by
      have : (R *ᵥ u) ⬝ᵥ (K *ᵥ u) = u ⬝ᵥ (R *ᵥ (K *ᵥ u)) := by
        rw [dotProduct_mulVec u R, ← mulVec_transpose, hRs]
      rw [this, residK_mulVec_mulVec hK hX hu0, ← u2]; simp only [dotProduct, sq]
    have h2 := sq_form_le hK (R *ᵥ u) u
    rwa [h1, residK_quad hK hX, dotProduct_comm (R *ᵥ u) u] at h2
  have trR : trace (R * R) = ∑ p, ∑ q, R p q ^ 2 := by
    simp only [trace, diag_apply]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
      have : R q p = R p q := congrFun (congrFun hRs p) q
      simp only [this, sq]
  have tr1 : (u ⬝ᵥ (R *ᵥ u)) ^ 2 ≤ 4 * trace (R * R) := by
    have h1 : u ⬝ᵥ (R *ᵥ u) = ∑ p, u p * (R *ᵥ u) p := rfl
    have h2 := sum_mul_sq_le_sq_mul_sq univ u (R *ᵥ u)
    have h3 : ∀ p, (R *ᵥ u) p ^ 2 ≤ (∑ q, R p q ^ 2) * 2 := fun p => by rw [← u2]; exact sum_mul_sq_le_sq_mul_sq univ (R p) u
    have h4 := sum_le_sum fun p (_ : p ∈ univ) => h3 p
    rw [h1, trR]; rw [u2] at h2; rw [← sum_mul] at h4; linarith
  set β := b / M + t with hβ
  have β0 : 0 < β := by have := a0.trans_le hab; positivity
  have den : 1 / β ^ 2 ≤ trace (R * R) := by
    have h1 : 0 ≤ u ⬝ᵥ (R *ᵥ u) := by simpa using (residK_posSemidef (X := YearShift.oneCol J) hX hK).dotProduct_mulVec_nonneg u
    have h2 : 2 ≤ (u ⬝ᵥ (R *ᵥ u)) * β := by have := mul_le_mul_of_nonneg_left uK h1; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right tr1 (sq_nonneg β), pow_le_pow_left₀ (by norm_num) h2 2]
  have trS : 0 ≤ trace (R * R * S) := by
    have hS := posDef_table hw h a0 le_rfl
    rw [zero_smul, add_zero] at hS
    have := (hS.posSemidef.conjTranspose_mul_mul_same R).trace_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial, hRs, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm] at this
  have βℓ : β ≤ b / a * ℓ := by
    rw [hβ, hℓ, mul_add]
    have h1 : b / a * (a / M) = b / M := by field_simp
    have h2 : 1 ≤ b / a := (one_le_div a0).2 hab
    nlinarith
  refine max_le (by have := a0.trans_le hab; positivity) ?_
  change (v ⬝ᵥ v - trace (R * R * S)) / trace (R * R) ≤ _
  have T0 : 0 < trace (R * R) := lt_of_lt_of_le (by positivity) den
  calc (v ⬝ᵥ v - trace (R * R * S)) / trace (R * R) ≤ (Q / a / ℓ) / (1 / β ^ 2) :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) den
    _ = Q / a / ℓ * β ^ 2 := by rw [div_div_eq_mul_div, div_one]
    _ ≤ Q / a / ℓ * (b / a * ℓ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ β0.le βℓ 2) (by positivity)
    _ = _ := by field_simp

/-- With a small level variance a cohort of volume 1 loses its own experience: its rate is near zero if the others' data are. -/
lemma abs_blendRate_le {τ θ M : ℝ} (τ0 : 0 ≤ τ) (θ0 : 0 < θ) (θ1 : θ ≤ 1) {i₀ i : J} (h1 : w i₀ = 1) (hi : w i = M)
    (hτ : 4 * τ ≤ θ * a) (hs : b / M + τ ≤ θ ^ 2 * a / 2) :
    |blendRate (noiseTable w C) τ y i₀| ≤ 3 * θ * √(∑ j, w j * y j ^ 2) := by
  have : Nonempty J := ⟨i₀⟩
  have hK := posDef_table hw h a0 τ0
  set K := noiseTable w C + τ • (1 : Matrix J J ℝ) with hKd
  set g := glsWeight K with hg
  set s2 := (invTotal K)⁻¹ with hs2
  set Q := ∑ j, w j * y j ^ 2 with hQ
  have Q0 : 0 ≤ Q := sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)
  have gK : g ⬝ᵥ (K *ᵥ g) = s2 := by
    have := quadForm_eq_invTotal_add hK (sum_glsWeight hK); simpa using this
  have s2le : s2 ≤ b / M + τ := by
    have h2 := quadForm_eq_invTotal_add hK (d := Pi.single i 1) (by simp)
    have h3 := form_nonneg hK (Pi.single i 1 - glsWeight K)
    have h4 : (Pi.single i (1 : ℝ) : J → ℝ) ⬝ᵥ (K *ᵥ Pi.single i 1) ≤ b / M + τ := by
      rw [form_add]
      have h5 := (form_ge hw h (Pi.single i 1)).2
      have e1 : ∑ j, (Pi.single i (1 : ℝ) : J → ℝ) j ^ 2 / w j = 1 / M := by
        rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp [hi]
      have e2 : ∑ j, (Pi.single i (1 : ℝ) : J → ℝ) j ^ 2 = 1 := by
        rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
      rw [e1] at h5; rw [e2]
      have : b * (1 / M) = b / M := by ring
      linarith
    linarith
  have gw : a * ∑ j, g j ^ 2 / w j ≤ s2 := by
    rw [← gK, form_add]
    have := (form_ge hw h g).1
    have := mul_nonneg τ0 (sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (g j))
    linarith
  have gw' : ∑ j, g j ^ 2 / w j ≤ θ ^ 2 := by
    have : a * ∑ j, g j ^ 2 / w j ≤ a * θ ^ 2 := by nlinarith [mul_pos (pow_pos θ0 2) a0]
    exact le_of_mul_le_mul_left this a0
  have g1 : g i₀ ^ 2 ≤ θ ^ 2 := by
    refine le_trans (le_of_eq ?_) ((single_le_sum (f := fun j => g j ^ 2 / w j) (fun j _ => div_nonneg (sq_nonneg _) (hw j).le) (mem_univ i₀)).trans gw')
    simp [h1]
  have g2 := abs_le.1 (abs_le_of_sq_le_sq g1 θ0.le)
  have avg : |g ⬝ᵥ y| ≤ θ * √Q := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt Q0]
    have := sum_mul_sq_le_sq_mul_sq univ (fun j => g j / √(w j)) fun j => √(w j) * y j
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · simp only [dotProduct]; congr 1; exact sum_congr rfl fun j _ => by have := (Real.sqrt_pos.2 (hw j)).ne'; field_simp
    · simp only [mul_pow, div_pow, Real.sq_sqrt (hw _).le]; exact mul_le_mul_of_nonneg_right gw' Q0
  have own : |y i₀| ≤ √Q := by
    refine Real.abs_le_sqrt (le_trans (le_of_eq ?_) (single_le_sum (f := fun j => w j * y j ^ 2) (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (mem_univ i₀)))
    simp [h1]
  have dia : a ≤ K i₀ i₀ := by
    have h5 := (form_ge hw h (Pi.single i₀ 1)).1
    rw [sum_eq_single i₀ (fun j _ hj => by simp [hj]) (by simp)] at h5
    simp [h1] at h5
    simp [hKd]; linarith
  have gap : a / 2 ≤ K i₀ i₀ - s2 := by nlinarith [mul_pos a0 (show (0:ℝ) < 1 by norm_num), pow_le_one₀ (n := 2) θ0.le θ1]
  set z := (1 - g i₀) * τ / (K i₀ i₀ - s2) with hz
  have z1 : |z| ≤ θ := by
    rw [hz, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) gap), div_le_iff₀ (lt_of_lt_of_le (by positivity) gap), abs_mul, abs_of_nonneg τ0]
    have : |1 - g i₀| ≤ 2 := by rw [abs_le]; constructor <;> linarith [g2.1, g2.2]
    nlinarith [mul_le_mul_of_nonneg_right this τ0, mul_le_mul_of_nonneg_left gap θ0.le]
  change |z * y i₀ + (1 - z) * (g ⬝ᵥ y)| ≤ _
  have hz2 : |1 - z| ≤ 2 := by have := abs_le.1 z1; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  calc _ ≤ |z| * |y i₀| + |1 - z| * |g ⬝ᵥ y| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ θ * √Q + 2 * (θ * √Q) := add_le_add (mul_le_mul z1 own (abs_nonneg _) θ0.le) (mul_le_mul hz2 avg (abs_nonneg _) (by norm_num))
    _ = _ := by ring
end Table

/-! ### No guarantee -/

section Unbounded

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- On an independent table with one common variance the blend is the usual credibility rate. -/
theorem blendRate_diagonal [Nonempty J] {w : J → ℝ} (hw : ∀ j, 0 < w j) (y : J → ℝ) {s τ : ℝ} (s0 : 0 < s) (τ0 : 0 ≤ τ) (j : J) :
    blendRate (noiseTable w (s • (1 : Matrix J J ℝ))) τ y j = rateAt w y s τ j := by
  set d : J → ℝ := fun i => s / w i + τ with hd
  have d0 : ∀ i, 0 < d i := fun i => add_pos_of_pos_of_nonneg (div_pos s0 (hw i)) τ0
  have hK : noiseTable w (s • (1 : Matrix J J ℝ)) + τ • (1 : Matrix J J ℝ) = diagonal d := by
    ext i k
    by_cases h : i = k
    · subst h; simp [noiseTable, hd, Real.mul_self_sqrt (hw i).le]
    · simp [noiseTable, h]
  have pd : (diagonal d).PosDef := PosDef.diagonal d0
  have hx : diagonal d *ᵥ (fun i => (d i)⁻¹) = 1 := by ext i; simp [mulVec_diagonal, (d0 i).ne']
  set P := ∑ i, (d i)⁻¹ with hP
  have P0 : 0 < P := sum_pos (fun i _ => inv_pos.2 (d0 i)) univ_nonempty
  have hg : ∀ i, glsWeight (diagonal d) i = (d i)⁻¹ / P := glsWeight_of_mulVec pd hx
  have hT : invTotal (diagonal d) = P := by
    have : (diagonal d)⁻¹ *ᵥ 1 = fun i => (d i)⁻¹ := by
      rw [← hx, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 pd.det_pos.ne'), one_mulVec]
    rw [invTotal, this, one_dotProduct]
  have pz : ∀ i, w i * τ / (w i * τ + s) = τ * (d i)⁻¹ := fun i => by
    have := hw i; have h1 : 0 < w i * τ + s := by positivity
    have h2 : d i = (w i * τ + s) / w i := by simp only [hd]; field_simp; ring
    rw [h2]; field_simp
  have avg : glsWeight (diagonal d) ⬝ᵥ y = wAvg (fun i => (d i)⁻¹) y := by
    simp only [dotProduct, hg, wAvg, sum_div]; exact sum_congr rfl fun i _ => by ring
  have scale : ∀ (c : ℝ) (f : J → ℝ), c ≠ 0 → wAvg (fun i => c * f i) y = wAvg f y := fun c f hc => by
    simp only [wAvg, mul_assoc, ← mul_sum]; exact mul_div_mul_left _ _ hc
  have avg' : wAvg (if τ = 0 then w else fun i => w i * τ / (w i * τ + s)) y = wAvg (fun i => (d i)⁻¹) y := by
    by_cases h : τ = 0
    · have : (fun i => (d i)⁻¹) = fun i => s⁻¹ * w i := by ext i; simp only [hd, h, add_zero, inv_div]; ring
      rw [ite_eq_left h, this, scale _ _ (inv_ne_zero s0.ne')]
    · rw [ite_eq_right h, funext pz, scale _ _ h]
  simp only [blendRate, rateAt]
  rw [avg', hK, hT, avg, pz, hg, diagonal_apply_eq]
  by_cases hp : (d j)⁻¹ = P
  · -- one cohort: both are its own mean
    have h0 : ∀ i, i ≠ j → False := fun i hi => by
      have h1 : (d i)⁻¹ + (d j)⁻¹ ≤ P := add_le_sum (f := fun i => (d i)⁻¹) (s := univ) (fun i _ => (inv_pos.2 (d0 i)).le) (mem_univ i) (mem_univ j) hi
      have := inv_pos.2 (d0 i); linarith
    have : wAvg (fun i => (d i)⁻¹) y = y j := by
      have hu : (univ : Finset J) = {j} := by ext i; simp only [mem_univ, mem_singleton, true_iff]; by_contra hi; exact h0 i hi
      rw [wAvg, hu, sum_singleton, sum_singleton, mul_div_cancel_left₀ _ (inv_pos.2 (d0 j)).ne']
    rw [this]; ring
  · have hz : (1 - (d j)⁻¹ / P) * τ / (d j - P⁻¹) = τ * (d j)⁻¹ := by
      have h1 : d j - P⁻¹ ≠ 0 := fun h => hp (by rw [sub_eq_zero.1 h, inv_inv])
      rw [div_eq_iff h1]
      have := (d0 j).ne'; field_simp
    rw [hz]

/-- The two estimators of the level variance, both cut at zero: the moment estimate, and one step of MINQUE from it. -/
inductive Fit | bs | minque

/-- The estimator's value on a noise table. -/
noncomputable def Fit.tau : Fit → (J → ℝ) → Matrix J J ℝ → (J → ℝ) → ℝ
  | .bs => startTau
  | .minque => stepTau

lemma Fit.tau_nonneg (f : Fit) (w : J → ℝ) (S : Matrix J J ℝ) (y : J → ℝ) : 0 ≤ f.tau w S y := by cases f <;> exact le_max_left _ _

/-- Whatever the small cohort's level, large enough others leave its rate near theirs. The bounds hold for all noise tables between `a₁` and `b₁` whose own bounds are within a factor `r`. -/
lemma Fit.exists_abs_rate_le (f : Fit) (hJ : 3 ≤ Fintype.card J) (i₀ : J) {R D a₁ b₁ r : ℝ} (ha₁ : 0 < a₁) (hr : 1 ≤ r) :
    ∃ M, 1 ≤ M ∧ ∀ e : J → ℝ, (∀ j, |e j| ≤ R) → ∀ (C : Matrix J J ℝ) (a : ℝ), a₁ ≤ a → r * a ≤ b₁ → Between C a (r * a) →
      |blendRate (noiseTable (oneSmall i₀ M) C) (f.tau (oneSmall i₀ M) (noiseTable (oneSmall i₀ M) C) (smallData i₀ D M e)) (smallData i₀ D M e) i₀| ≤ 1 := by
  have hn : (3 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  set N : ℝ := (Fintype.card J : ℝ)
  set Q := 2 * D ^ 2 + 2 * (N * R ^ 2) with hQ
  have Q0 : 0 ≤ Q := by positivity
  set Z := Q + Q * r ^ 2 * (1 + Q / a₁) with hZ
  have Z0 : 0 ≤ Z := by positivity
  set θ := 1 / (3 * √Q + 1) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith [Real.sqrt_nonneg Q]
  have θQ : 3 * θ * √Q ≤ 1 := by
    rw [hθ, mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  set M := max 1 (max (4 * Z / (θ * a₁)) (2 * (b₁ + Z) / (θ ^ 2 * a₁))) with hM
  have M1 : 1 ≤ M := le_max_left _ _
  have M0 : 0 < M := by linarith
  refine ⟨M, M1, fun e he C a ha hab hC => ?_⟩
  set w := oneSmall i₀ M with hw
  set y := smallData i₀ D M e with hy
  have a0 : 0 < a := ha₁.trans_le ha
  have w0 : w i₀ = 1 := by simp [hw, oneSmall]
  have wM : ∀ j ≠ i₀, w j = M := fun j hj => by simp [hw, oneSmall, hj]
  have wp : ∀ j, 0 < w j := fun j => by by_cases h : j = i₀ <;> simp [hw, oneSmall, h, M0]
  have wle : ∀ j, w j ≤ M := fun j => by by_cases h : j = i₀ <;> simp [hw, oneSmall, h, M1]
  have : Nonempty J := ⟨i₀⟩
  have c2 : ((univ.erase i₀).card : ℝ) = N - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega)]; simp [N]
  obtain ⟨i, hi, k, hk, hik⟩ : ∃ i ∈ univ.erase i₀, ∃ k ∈ univ.erase i₀, i ≠ k :=
    one_lt_card.1 (by rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  have hi := wM i (ne_of_mem_erase hi)
  have hk := wM k (ne_of_mem_erase hk)
  -- the data's weighted square
  have hq : ∑ j, w j * y j ^ 2 ≤ Q := by
    have h1 : ∀ j, w j * y j ^ 2 ≤ (if j = i₀ then 2 * D ^ 2 else 0) + 2 * R ^ 2 := fun j => by
      have he2 : e j ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 (he j)).1 (abs_le.1 (he j)).2
      by_cases h : j = i₀
      · subst h
        have : y j = D + e j := by simp [hy, smallData, ← hw, w0]
        rw [w0, this, one_mul, ite_eq_left rfl]; nlinarith [sq_nonneg (D - e j)]
      · have : w j * y j ^ 2 = e j ^ 2 := by
          simp only [hy, smallData, ← hw, ite_eq_right h, zero_add, div_pow, Real.sq_sqrt (wp j).le]; exact mul_div_cancel₀ _ (wp j).ne'
        rw [this, ite_eq_right h]; nlinarith [sq_nonneg R]
    refine (sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_ite_eq' univ i₀, ite_eq_left (mem_univ _), sum_const, card_univ, nsmul_eq_mul, hQ]; ring
  have q0 : 0 ≤ ∑ j, w j * y j ^ 2 := sum_nonneg fun j _ => mul_nonneg (wp j).le (sq_nonneg _)
  have den : M ≤ ∑ j, w j - (∑ j, w j ^ 2) / ∑ j, w j := by
    have sw : ∑ j, w j = 1 + (N - 1) * M := by
      rw [sum_oneSmall i₀, w0, sum_congr rfl fun j hj => wM j (ne_of_mem_erase hj), sum_const, nsmul_eq_mul, c2]
    have sw2 : ∑ j, w j ^ 2 = 1 + (N - 1) * M ^ 2 := by
      rw [sum_oneSmall i₀, w0, sum_congr rfl fun j hj => by rw [wM j (ne_of_mem_erase hj)], sum_const, nsmul_eq_mul, c2]; simp
    have W0 : 0 < ∑ j, w j := by rw [sw]; nlinarith
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ W0, sw, sw2]
    nlinarith [mul_nonneg (show 0 ≤ N - 3 by linarith) (show 0 ≤ M ^ 2 by positivity), mul_nonneg (show 0 ≤ N - 3 by linarith) (show 0 ≤ (N - 3) * M ^ 2 from mul_nonneg (by linarith) (by positivity)), mul_nonneg (show 0 ≤ N - 3 by linarith) (show 0 ≤ M by linarith)]
  have hs : startTau w (noiseTable w C) y ≤ Q / M := (startTau_le wp hC a0 M0 den).trans (div_le_div_of_nonneg_right hq M0.le)
  have s0 : 0 ≤ startTau w (noiseTable w C) y := le_max_left _ _
  have hτ : f.tau w (noiseTable w C) y ≤ Z / M := by
    cases f
    · have h1 : 0 ≤ Q * r ^ 2 * (1 + Q / a₁) := by positivity
      exact hs.trans (div_le_div_of_nonneg_right (by linarith) M0.le)
    · refine (stepTau_le wp hC a0 wle hik hi hk (by nlinarith)).trans ?_
      rw [mul_div_cancel_right₀ _ a0.ne']
      calc (∑ j, w j * y j ^ 2) / a * (r ^ 2 * (a / M + startTau w (noiseTable w C) y))
          ≤ Q / a * (r ^ 2 * (a / M + Q / M)) := by gcongr
        _ = Q * r ^ 2 * (1 + Q / a) / M := by field_simp
        _ ≤ Q * r ^ 2 * (1 + Q / a₁) / M := by gcongr
        _ ≤ Z / M := div_le_div_of_nonneg_right (by linarith) M0.le
  have m1 : 4 * Z ≤ θ * a₁ * M := by
    have := (le_max_left _ _).trans (le_max_right 1 (max (4 * Z / (θ * a₁)) (2 * (b₁ + Z) / (θ ^ 2 * a₁))))
    rw [← hM, div_le_iff₀ (by positivity)] at this; linarith
  have m2 : 2 * (b₁ + Z) ≤ θ ^ 2 * a₁ * M := by
    have := (le_max_right _ _).trans (le_max_right 1 (max (4 * Z / (θ * a₁)) (2 * (b₁ + Z) / (θ ^ 2 * a₁))))
    rw [← hM, div_le_iff₀ (by positivity)] at this; linarith
  have t0 : 0 ≤ f.tau w (noiseTable w C) y := f.tau_nonneg _ _ _
  generalize f.tau w (noiseTable w C) y = t at hτ t0 ⊢
  refine (abs_blendRate_le (y := y) (τ := t) (θ := θ) (M := M) wp hC a0 t0 θ0 θ1 w0 hi ?_ ?_).trans (le_trans ?_ θQ)
  · have h1 : 4 * (Z / M) ≤ θ * a₁ := by rw [mul_div_assoc', div_le_iff₀ M0]; exact m1
    have h2 := mul_le_mul_of_nonneg_left ha θ0.le
    linarith
  · have h1 : (b₁ + Z) / M ≤ θ ^ 2 * a₁ / 2 := by rw [div_le_iff₀ M0]; linarith
    have h2 : r * a / M ≤ b₁ / M := div_le_div_of_nonneg_right hab M0.le
    have h3 := mul_le_mul_of_nonneg_left ha (sq_nonneg θ)
    rw [add_div] at h1
    linarith
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (by positivity)

/-- **No credibility rule with a level variance from the moment estimate, or one step of MINQUE from it, has a guarantee**: at least three cohorts, *any* law of the standardized noise `e` and of the noise
estimate `s` (not always zero; from the same data or not), any noise table within constant factors of `s`, with correlations and own variances, that may change with the volumes. For every `B` there are volumes
and levels for which the rates' mean total error exceeds `B`, while own experience's stays `E Σeⱼ²`, the same for all volumes and levels. -/
theorem exists_blendRate_error_gt (f : Fit) (hJ : 3 ≤ Fintype.card J) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {e : Ω → J → ℝ} {s : Ω → ℝ} (me : ∀ j, Measurable fun x => e x j) (ms : Measurable s) (hs : Pr {x | 0 < s x} ≠ 0) {c r : ℝ} (c0 : 0 < c) (hr : 1 ≤ r)
    {T : (J → ℝ) → Ω → Matrix J J ℝ} (hT : ∀ w x, 0 < s x → Between (T w x) (c * s x) (r * (c * s x))) (B : ℝ) :
    ∃ w μ : J → ℝ, (∀ j, 1 ≤ w j) ∧ (∀ x, ∑ j, w j * ((μ j + e x j / √(w j)) - μ j) ^ 2 = ∑ j, e x j ^ 2) ∧
      ENNReal.ofReal B < ∫⁻ x, ENNReal.ofReal (∑ j, w j * (blendRate (noiseTable w (T w x))
        (f.tau w (noiseTable w (T w x)) fun j => μ j + e x j / √(w j)) (fun j => μ j + e x j / √(w j)) j - μ j) ^ 2) ∂Pr := by
  obtain ⟨i₀⟩ : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  -- a set of positive probability on which the noise is bounded
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Pr {x | (∀ j, |e x j| ≤ k) ∧ 1 / ((k : ℝ) + 1) ≤ s x ∧ s x ≤ k} ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hs (measure_mono_null (fun x (hx : 0 < s x) => ?_) (measure_iUnion_null hc))
    obtain ⟨k₁, h₁⟩ := exists_nat_one_div_lt hx
    obtain ⟨k₂, h₂⟩ := exists_nat_ge (∑ j, |e x j| + s x)
    have p2 : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right _ _
    refine Set.mem_iUnion.2 ⟨max k₁ k₂, fun j => ?_, ?_, ?_⟩
    · have h3 : |e x j| ≤ ∑ j, |e x j| := single_le_sum (f := fun j => |e x j|) (fun _ _ => abs_nonneg _) (mem_univ j)
      linarith
    · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) h₁.le
      have : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left _ _
      linarith
    · have := sum_nonneg fun j (_ : j ∈ univ) => abs_nonneg (e x j); linarith
  set G := {x | (∀ j, |e x j| ≤ k) ∧ 1 / ((k : ℝ) + 1) ≤ s x ∧ s x ≤ k} with hG
  have mG : MeasurableSet G := by
    have : G = (⋂ j, {x | |e x j| ≤ k}) ∩ ({x | 1 / ((k : ℝ) + 1) ≤ s x} ∩ {x | s x ≤ k}) := by ext x; simp [hG]
    rw [this]
    exact (MeasurableSet.iInter fun j => measurableSet_le (continuous_abs.measurable.comp (me j)) measurable_const).inter
      ((measurableSet_le measurable_const ms).inter (measurableSet_le ms measurable_const))
  have hG1 : Pr G ≠ ⊤ := measure_ne_top _ _
  set p := (Pr G).toReal with hp
  have p0 : 0 < p := ENNReal.toReal_pos hk hG1
  set E := (max B 0 + 1) / p with hE
  have E0 : 0 < E := div_pos (by positivity) p0
  set D : ℝ := √E + 1 with hD
  obtain ⟨M, M1, hM⟩ := f.exists_abs_rate_le hJ i₀ (R := k) (D := D) (a₁ := c * (1 / ((k : ℝ) + 1))) (b₁ := r * (c * k)) (r := r)
    (by positivity) hr
  have w1 : ∀ j, 1 ≤ oneSmall i₀ M j := fun j => by unfold oneSmall; split_ifs <;> [exact le_rfl; exact M1]
  refine ⟨oneSmall i₀ M, fun j => if j = i₀ then D else 0, w1, fun x => sum_congr rfl fun j _ => ?_, ?_⟩
  · have := zero_lt_one.trans_le (w1 j)
    rw [add_sub_cancel_left, div_pow, Real.sq_sqrt this.le, mul_div_cancel₀ _ this.ne']
  have low : ∀ x ∈ G, ENNReal.ofReal E ≤ ENNReal.ofReal (∑ j, oneSmall i₀ M j * (blendRate (noiseTable (oneSmall i₀ M) (T (oneSmall i₀ M) x))
      (f.tau (oneSmall i₀ M) (noiseTable (oneSmall i₀ M) (T (oneSmall i₀ M) x)) (smallData i₀ D M (e x))) (smallData i₀ D M (e x)) j - if j = i₀ then D else 0) ^ 2) := by
    intro x hx
    have sx : 0 < s x := lt_of_lt_of_le (by positivity) hx.2.1
    have h1 := hM (e x) hx.1 _ (c * s x) (mul_le_mul_of_nonneg_left hx.2.1 c0.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.2.2 c0.le) (by linarith)) (hT (oneSmall i₀ M) x sx)
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (single_le_sum (f := fun j => oneSmall i₀ M j * (blendRate (noiseTable (oneSmall i₀ M) (T (oneSmall i₀ M) x))
      (f.tau (oneSmall i₀ M) (noiseTable (oneSmall i₀ M) (T (oneSmall i₀ M) x)) (smallData i₀ D M (e x))) (smallData i₀ D M (e x)) j - if j = i₀ then D else 0) ^ 2)
      (fun j _ => mul_nonneg (zero_le_one.trans (w1 j)) (sq_nonneg _)) (mem_univ i₀)))
    simp only [ite_true, show oneSmall i₀ M i₀ = 1 by simp [oneSmall], one_mul]
    have h2 := (abs_le.1 h1).2
    calc E = √E ^ 2 := (Real.sq_sqrt E0.le).symm
      _ ≤ (D - _) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by rw [hD]; linarith) 2
      _ = _ := by ring
  calc ENNReal.ofReal B < ENNReal.ofReal (E * p) := by
        rw [hE, div_mul_cancel₀ _ p0.ne']
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith [le_max_left B 0])
    _ = ENNReal.ofReal E * Pr G := by rw [ENNReal.ofReal_mul E0.le, hp, ENNReal.ofReal_toReal hG1]
    _ = ∫⁻ _ in G, ENNReal.ofReal E ∂Pr := (setLIntegral_const _ _).symm
    _ ≤ _ := (setLIntegral_mono' mG low).trans (setLIntegral_le_lintegral _ _)

/-! ### The package's default -/

/-- The default's noise table in standardized units: own variances `v` pulled to their mean with weights `ζ`, one correlation `ρ` within a year, `π j t` the year's share of the cohort's volume. -/
noncomputable def fitTable {T : Type*} [Fintype T] (π : J → T → ℝ) (v ζ : J → ℝ) (ρ : ℝ) : Matrix J J ℝ :=
  let s : J → ℝ := fun j => ζ j * v j + (1 - ζ j) * ((∑ i, v i) / Fintype.card J)
  of fun i j => if i = j then s i else ρ * (√(s i) * √(s j)) * ∑ t, √(π i t) * √(π j t)

omit [DecidableEq J] in
/-- The default's weight on an own variance, `β²/(β² + W)` with `W = A(σ̂⁴ + β²) + Cκ`, never exceeds `1/(1 + A)`. -/
lemma ownWeight_le {β A S K : ℝ} (hβ : 0 ≤ β) (hA : 0 < A) (hS : 0 ≤ S) (hK : 0 ≤ K) : β / (β + (A * (S + β) + K)) ≤ 1 / (1 + A) := by
  rcases hβ.eq_or_lt with h | h
  · rw [← h, zero_div]; positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_nonneg hA.le hS]

/-- The default's table stays within constant factors of the pooled variance. -/
lemma between_fitTable [Nonempty J] {T : Type*} [Fintype T] {π : J → T → ℝ} (π0 : ∀ j t, 0 ≤ π j t) (π1 : ∀ j, ∑ t, π j t = 1) {v ζ : J → ℝ} {ρ q r : ℝ} (hv : ∀ j, 0 ≤ v j) (hζ : ∀ j, 0 ≤ ζ j ∧ ζ j ≤ q) (hq : q < 1) (hρ : 0 ≤ ρ ∧ ρ ≤ r) (hr : r < 1) :
    Between (fitTable π v ζ ρ) ((1 - r) * (1 - q) * ((∑ i, v i) / Fintype.card J)) ((Fintype.card J : ℝ) ^ 2 * ((∑ i, v i) / Fintype.card J)) := by
  have N1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  set N : ℝ := (Fintype.card J : ℝ)
  set m := (∑ i, v i) / N with hm
  have m0 : 0 ≤ m := div_nonneg (sum_nonneg fun j _ => hv j) (by linarith)
  set s : J → ℝ := fun j => ζ j * v j + (1 - ζ j) * m with hs
  have vN : ∀ j, v j ≤ N * m := fun j => by
    rw [hm, mul_div_cancel₀ _ (by linarith)]; exact single_le_sum (fun i _ => hv i) (mem_univ j)
  have slo : ∀ j, (1 - q) * m ≤ s j := fun j => by
    have := mul_nonneg (hζ j).1 (hv j); have := mul_le_mul_of_nonneg_right (hζ j).2 m0
    simp only [hs]; linarith
  have shi : ∀ j, s j ≤ N * m := fun j => by
    have h1 := mul_le_mul_of_nonneg_left (vN j) (hζ j).1
    have h2 : (1 - ζ j) * m ≤ (1 - ζ j) * (N * m) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith [(hζ j).2])
    simp only [hs]; linarith
  have s0 : ∀ j, 0 ≤ s j := fun j => (mul_nonneg (by linarith) m0).trans (slo j)
  have form : ∀ x : J → ℝ, x ⬝ᵥ (fitTable π v ζ ρ *ᵥ x) = (1 - ρ) * ∑ j, s j * x j ^ 2 + ρ * ∑ t, (∑ j, √(s j) * x j * √(π j t)) ^ 2 := fun x => by
    have h1 : ∀ i j, x i * (fitTable π v ζ ρ i j * x j) = (if i = j then (1 - ρ) * (s j * x j ^ 2) else 0)
        + ρ * ∑ t, (√(s i) * x i * √(π i t)) * (√(s j) * x j * √(π j t)) := fun i j => by
      have h2 : ∑ t, (√(s i) * x i * √(π i t)) * (√(s j) * x j * √(π j t)) = (√(s i) * √(s j)) * (x i * x j) * ∑ t, √(π i t) * √(π j t) := by
        rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      rw [h2]
      by_cases h : i = j
      · subst h
        have h3 := Real.mul_self_sqrt (s0 i)
        have h4 : ∑ t, √(π i t) * √(π i t) = 1 := by simp only [Real.mul_self_sqrt (π0 i _), π1]
        simp only [fitTable, of_apply, ite_true, h4]
        change x i * (s i * x i) = _
        linear_combination (-ρ * x i ^ 2) * h3
      · simp only [fitTable, of_apply, ite_eq_right h, zero_add]
        change x i * (ρ * (√(s i) * √(s j)) * _ * x j) = _
        ring
    simp only [dotProduct, mulVec, mul_sum, h1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    simp only [← mul_sum]
    congr 2
    simp only [sq, sum_mul_sum]
    exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    by_cases h : i = j
    · subst h; simp
    · simp only [conjTranspose_apply, star_trivial, fitTable, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [show ∑ t, √(π j t) * √(π i t) = ∑ t, √(π i t) * √(π j t) from sum_congr rfl fun t _ => mul_comm _ _]; ring
  · have X0 : 0 ≤ ∑ j, x j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    have l1 : (1 - q) * m * ∑ j, x j ^ 2 ≤ ∑ j, s j * x j ^ 2 := by rw [mul_sum]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (slo j) (sq_nonneg _)
    have l2 : ∑ j, s j * x j ^ 2 ≤ N * m * ∑ j, x j ^ 2 := by rw [mul_sum]; exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (shi j) (sq_nonneg _)
    have l3 : ∑ t, (∑ j, √(s j) * x j * √(π j t)) ^ 2 ≤ N * ∑ j, s j * x j ^ 2 := by
      have h1 : ∀ t, (∑ j, √(s j) * x j * √(π j t)) ^ 2 ≤ N * ∑ j, s j * x j ^ 2 * π j t := fun t => by
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset J)) (f := fun j => √(s j) * x j * √(π j t))
        simpa only [mul_pow, Real.sq_sqrt (s0 _), Real.sq_sqrt (π0 _ _), card_univ] using this
      refine (sum_le_sum fun t _ => h1 t).trans (le_of_eq ?_)
      rw [← mul_sum, sum_comm]; simp only [← mul_sum, π1, mul_one]
    have Y0 : 0 ≤ ∑ j, s j * x j ^ 2 := sum_nonneg fun j _ => mul_nonneg (s0 j) (sq_nonneg _)
    rw [form]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right (show 1 - r ≤ 1 - ρ by linarith [hρ.2]) Y0
      have h2 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 1 - r by linarith)
      have h3 := mul_nonneg hρ.1 (sum_nonneg fun t (_ : t ∈ univ) => sq_nonneg (∑ j, √(s j) * x j * √(π j t)))
      linarith
    · have h1 := mul_le_mul_of_nonneg_left l3 hρ.1
      have h2 : (1 - ρ) * ∑ j, s j * x j ^ 2 ≤ (1 - ρ) * (N * ∑ j, s j * x j ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith [hρ.2])
      have h3 := mul_le_mul_of_nonneg_left l2 (show 0 ≤ N by linarith)
      have h4 : N ^ 2 * m * ∑ j, x j ^ 2 = N * (N * m * ∑ j, x j ^ 2) := by ring
      rw [h4]; linarith

/-- **The package's default has no guarantee.** Its table (own variances `v` from the cohorts' yearly residuals, pulled to their mean, one correlation), its one-step MINQUE and its blend; weights and correlation
in any way from the noise and the volumes, as long as they stay below fixed numbers under one. Any law of the noise for which the pooled variance is not always zero. -/
theorem default_no_guarantee (hJ : 3 ≤ Fintype.card J) {T : Type*} [Fintype T] {π : J → T → ℝ} (π0 : ∀ j t, 0 ≤ π j t) (π1 : ∀ j, ∑ t, π j t = 1) {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {e v : Ω → J → ℝ} (me : ∀ j, Measurable fun x => e x j) (mv : ∀ j, Measurable fun x => v x j) (hv : ∀ x j, 0 ≤ v x j) (hs : Pr {x | 0 < ∑ j, v x j} ≠ 0)
    {ζ : (J → ℝ) → Ω → J → ℝ} {ρ : (J → ℝ) → Ω → ℝ} {q r : ℝ} (hζ : ∀ w x j, 0 ≤ ζ w x j ∧ ζ w x j ≤ q) (hq : q < 1) (hρ : ∀ w x, 0 ≤ ρ w x ∧ ρ w x ≤ r) (hr : r < 1) (B : ℝ) :
    ∃ w μ : J → ℝ, (∀ j, 1 ≤ w j) ∧ (∀ x, ∑ j, w j * ((μ j + e x j / √(w j)) - μ j) ^ 2 = ∑ j, e x j ^ 2) ∧
      ENNReal.ofReal B < ∫⁻ x, ENNReal.ofReal (∑ j, w j * (blendRate (noiseTable w (fitTable π (v x) (ζ w x) (ρ w x)))
        (stepTau w (noiseTable w (fitTable π (v x) (ζ w x) (ρ w x))) fun j => μ j + e x j / √(w j)) (fun j => μ j + e x j / √(w j)) j - μ j) ^ 2) ∂Pr := by
  have : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨i⟩ := this
  obtain ⟨x₀⟩ : Nonempty Ω := by by_contra hc; rw [not_nonempty_iff] at hc; exact hs (by rw [Set.eq_empty_of_isEmpty {x | 0 < ∑ j, v x j}, measure_empty])
  have q0 : 0 ≤ q := (hζ 0 x₀ i).1.trans (hζ 0 x₀ i).2
  have r0 : 0 ≤ r := (hρ 0 x₀).1.trans (hρ 0 x₀).2
  have N1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (by omega : 1 ≤ Fintype.card J)
  set c := (1 - r) * (1 - q) with hc
  have c0 : 0 < c := mul_pos (by linarith) (by linarith)
  have c1 : c ≤ 1 := by nlinarith
  have : Nonempty J := ⟨i⟩
  refine exists_blendRate_error_gt .minque hJ (s := fun x => (∑ j, v x j) / Fintype.card J) (c := c) (r := (Fintype.card J : ℝ) ^ 2 / c) me
    ((Finset.measurable_fun_sum _ fun j _ => mv j).div_const _) ?_ c0 ?_ (T := fun w x => fitTable π (v x) (ζ w x) (ρ w x)) (fun w x _ => ?_) B
  · have h1 : {x | 0 < (∑ j, v x j) / (Fintype.card J : ℝ)} = {x | 0 < ∑ j, v x j} := by
      ext x; exact div_pos_iff_of_pos_right (zero_lt_one.trans_le N1)
    rwa [h1]
  · rw [one_le_div c0]; nlinarith
  · have h1 := between_fitTable π0 π1 (hv x) (hζ w x) hq (hρ w x) hr
    rwa [← mul_assoc, div_mul_cancel₀ _ c0.ne']

end Unbounded
end Credibility.SpreadPrice
