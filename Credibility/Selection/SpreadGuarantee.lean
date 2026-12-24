import Credibility.Price.PortfolioSafe
/-!
# A level variance that keeps the credibility price bounded (Finding 164) [F]

Own experience `y = μ + ε`, the levels `μ` any fixed numbers, noise covariance `V` (usually `σ²/wⱼ` on the diagonal), level pattern `L ≻ 0`
(usually `1`), tariff `X` (usually the average). `P t = residK (V + tL) X` is the residual maker at level variance `t`; the credibility rate with refitted average
or tariff is `y − V P(t) y` (`blup_dotProduct_eq`). The **Fay–Herriot** level variance (Paule–Mandel) is the root of `yᵀP(t)y = ν`, cut at zero
(`IsRoot`): it always exists (`IsFamily.exists_isRoot`) and is a continuous function of the data (`IsFamily.continuous_root`).

No noise law is used in this file.

* `adjustment_le_spread`: for any model (several levels, crossed factors) the squared adjustments in noise units are at most the weighted spread `yᵀRy`.
* `sum_sq_rate_sub_le`: so with the Fay–Herriot `τ̂²` they are at most `νs`, in every data set.
* `integral_rate_le_any`: hence the rates' mean total error is at most `(√A + √B)²`, with own experience's `A` and `B = νE s`; less than four times own
  experience's if `E s ≤ σ²`, for all volumes, levels, skewness and dependence, `s` from the same data or not.
* `integral_error_le_and_adjustment_le`: for a rule of any kind, bounded price and bounded mean squared adjustment are the same thing.
* `IsFamily.loss_le_of_levels`: in every data set and for every `t ≥ 0`, Fay–Herriot's or not, the loss is at most own experience's plus the levels' own spread.

That Bühlmann–Straub's `τ̂²` and one-step MINQUE have no such bound: `SmallCohort.lean`. The sharper bounds under normal noise:
`Distribution/SpreadPriceNormal.lean`.
-/

open Finset Matrix MeasureTheory
open Credibility.Core

namespace Credibility.SpreadPrice

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- What the residual makers `P t = residK (V + tL) X` have in common; nothing else about them is used. -/
structure IsFamily (V L : Matrix n n ℝ) (P : ℝ → Matrix n n ℝ) : Prop where
  V_pos : V.PosDef
  L_pos : L.PosDef
  symm : ∀ t, 0 ≤ t → (P t)ᵀ = P t
  quad : ∀ t, 0 ≤ t → P t * (V + t • L) * P t = P t
  resolvent : ∀ s t, 0 ≤ s → 0 ≤ t → P s - P t = (t - s) • (P s * L * P t)
  cont : ContinuousOn P (Set.Ici 0)

section Algebra

variable {V L : Matrix n n ℝ} {P : ℝ → Matrix n n ℝ}

omit [DecidableEq n] in
lemma symm_form {M : Matrix n n ℝ} (h : Mᵀ = M) (a b : n → ℝ) : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]

omit [Fintype n] [DecidableEq n] in
lemma posDef_symm {M : Matrix n n ℝ} (h : M.PosDef) : Mᵀ = M := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact h.isHermitian

omit [DecidableEq n] in
lemma form_nonneg {M : Matrix n n ℝ} (h : M.PosDef) (a : n → ℝ) : 0 ≤ a ⬝ᵥ (M *ᵥ a) := by
  simpa using h.posSemidef.dotProduct_mulVec_nonneg a

omit [DecidableEq n] in
lemma form_pos {M : Matrix n n ℝ} (h : M.PosDef) {a : n → ℝ} (ha : a ≠ 0) : 0 < a ⬝ᵥ (M *ᵥ a) := by
  simpa using h.dotProduct_mulVec_pos ha

variable (h : IsFamily V L P)
include h

omit [DecidableEq n] in
/-- `yᵀPy = uᵀVu + t·uᵀLu`, `u = Py`. -/
lemma IsFamily.form_eq {t : ℝ} (ht : 0 ≤ t) (y : n → ℝ) :
    y ⬝ᵥ (P t *ᵥ y) = (P t *ᵥ y) ⬝ᵥ (V *ᵥ (P t *ᵥ y)) + t * ((P t *ᵥ y) ⬝ᵥ (L *ᵥ (P t *ᵥ y))) := by
  conv_lhs => rw [← h.quad t ht]
  rw [← mulVec_mulVec, ← mulVec_mulVec, symm_form (h.symm t ht), dotProduct_comm, add_mulVec, dotProduct_add,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [DecidableEq n] in
lemma IsFamily.form_nonneg' {t : ℝ} (ht : 0 ≤ t) (y : n → ℝ) : 0 ≤ y ⬝ᵥ (P t *ᵥ y) := by
  rw [h.form_eq ht]
  exact add_nonneg (form_nonneg h.V_pos _) (mul_nonneg ht (form_nonneg h.L_pos _))

omit [DecidableEq n] in
/-- `|aᵀPb| ≤ (aᵀPa + bᵀPb)/2`. -/
lemma IsFamily.abs_form_le {t : ℝ} (ht : 0 ≤ t) (a b : n → ℝ) :
    |a ⬝ᵥ (P t *ᵥ b)| ≤ (a ⬝ᵥ (P t *ᵥ a) + b ⬝ᵥ (P t *ᵥ b)) / 2 := by
  have h1 := h.form_nonneg' ht (a - b)
  have h2 := h.form_nonneg' ht (a + b)
  have h3 := symm_form (h.symm t ht) b a
  simp only [mulVec_sub, mulVec_add, dotProduct_sub, dotProduct_add, sub_dotProduct, add_dotProduct] at h1 h2
  rw [abs_le]; constructor <;> linarith

omit [DecidableEq n] in
lemma IsFamily.sub_mulVec {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (b : n → ℝ) :
    P s *ᵥ b - P t *ᵥ b = (t - s) • (P s *ᵥ (L *ᵥ (P t *ᵥ b))) := by
  rw [← Matrix.sub_mulVec, h.resolvent s t hs ht, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

omit [DecidableEq n] in
/-- The spread falls in `t`, at least as fast as `uᵀLu` at the later point. -/
lemma IsFamily.form_sub_ge {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (y : n → ℝ) :
    (t - s) * ((P t *ᵥ y) ⬝ᵥ (L *ᵥ (P t *ᵥ y))) ≤ y ⬝ᵥ (P s *ᵥ y) - y ⬝ᵥ (P t *ᵥ y) := by
  have ht := hs.trans hst
  set b := P t *ᵥ y with hb
  have h1 : y ⬝ᵥ (P s *ᵥ y) - y ⬝ᵥ (P t *ᵥ y) = (t - s) * ((P s *ᵥ y) ⬝ᵥ (L *ᵥ b)) := by
    rw [← dotProduct_sub, h.sub_mulVec hs ht, dotProduct_smul, smul_eq_mul, symm_form (h.symm s hs), dotProduct_comm]
  have h2 : (P s *ᵥ y) ⬝ᵥ (L *ᵥ b) = b ⬝ᵥ (L *ᵥ b) + (t - s) * ((L *ᵥ b) ⬝ᵥ (P s *ᵥ (L *ᵥ b))) := by
    have : P s *ᵥ y = b + (t - s) • (P s *ᵥ (L *ᵥ b)) := by rw [← h.sub_mulVec hs ht]; abel
    rw [this, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (P s *ᵥ _)]
  rw [h1, h2]
  have := mul_nonneg (sub_nonneg.2 hst) (h.form_nonneg' hs (L *ᵥ b))
  nlinarith [sub_nonneg.2 hst]

omit [DecidableEq n] in
lemma IsFamily.form_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (y : n → ℝ) : y ⬝ᵥ (P t *ᵥ y) ≤ y ⬝ᵥ (P s *ᵥ y) := by
  have := h.form_sub_ge hs hst y
  linarith [mul_nonneg (sub_nonneg.2 hst) (form_nonneg h.L_pos (P t *ᵥ y))]

omit [DecidableEq n] in
/-- Strictly, as long as something is left of it. -/
lemma IsFamily.form_lt {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {y : n → ℝ} (hy : 0 < y ⬝ᵥ (P t *ᵥ y)) :
    y ⬝ᵥ (P t *ᵥ y) < y ⬝ᵥ (P s *ᵥ y) := by
  have h1 := h.form_sub_ge hs hst.le y
  have h0 : P t *ᵥ y ≠ 0 := fun h0 => by rw [h0] at hy; simp at hy
  linarith [mul_pos (sub_pos.2 hst) (form_pos h.L_pos h0)]

/-- `yᵀP(t)y ≤ yᵀL⁻¹y/t`. -/
lemma IsFamily.form_le_div {t : ℝ} (ht : 0 < t) (y : n → ℝ) : y ⬝ᵥ (P t *ᵥ y) ≤ y ⬝ᵥ (L⁻¹ *ᵥ y) / t := by
  set b := P t *ᵥ y with hb
  have h1 := h.form_eq ht.le y
  rw [← hb] at h1
  have h2 := form_nonneg h.V_pos b
  have h3 := form_nonneg h.L_pos (b - t⁻¹ • (L⁻¹ *ᵥ y))
  have hi : L *ᵥ (L⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.L_pos.det_pos.ne'), one_mulVec]
  have h4 : (L⁻¹ *ᵥ y) ⬝ᵥ (L *ᵥ b) = y ⬝ᵥ b := by rw [symm_form (posDef_symm h.L_pos), hi, dotProduct_comm]
  simp only [mulVec_sub, mulVec_smul, hi, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h4,
    dotProduct_comm b y, dotProduct_comm (L⁻¹ *ᵥ y) y] at h3
  have h5 : t * (b ⬝ᵥ (L *ᵥ b)) ≤ y ⬝ᵥ b := by linarith
  have h6 : b ⬝ᵥ (L *ᵥ b) ≤ t⁻¹ * (y ⬝ᵥ b) := by
    rw [inv_mul_eq_div, le_div_iff₀ ht]; linarith
  have h7 : t⁻¹ * (y ⬝ᵥ b) ≤ t⁻¹ * (t⁻¹ * (y ⬝ᵥ (L⁻¹ *ᵥ y))) := by linarith
  have h8 := le_of_mul_le_mul_left h7 (inv_pos.2 ht)
  rwa [inv_mul_eq_div] at h8

/-! ### The Fay–Herriot equation -/

omit [DecidableEq n] in
omit h in
/-- `t` solves the Fay–Herriot (Paule–Mandel) equation `yᵀP(t)y = ν`, cut at zero. -/
def IsRoot (P : ℝ → Matrix n n ℝ) (ν t : ℝ) (y : n → ℝ) : Prop :=
  0 ≤ t ∧ y ⬝ᵥ (P t *ᵥ y) ≤ ν ∧ (t = 0 ∨ y ⬝ᵥ (P t *ᵥ y) = ν)

lemma IsFamily.exists_isRoot {ν : ℝ} (hν : 0 < ν) (y : n → ℝ) : ∃ t, IsRoot P ν t y := by
  by_cases h0 : y ⬝ᵥ (P 0 *ᵥ y) ≤ ν
  · exact ⟨0, le_rfl, h0, .inl rfl⟩
  push Not at h0
  have hA := form_nonneg h.L_pos.inv y
  set T := y ⬝ᵥ (L⁻¹ *ᵥ y) / ν + 1 with hT
  have hT0 : 0 < T := by positivity
  have h1 : y ⬝ᵥ (P T *ᵥ y) ≤ ν := by
    refine (h.form_le_div hT0 y).trans ?_
    rw [div_le_iff₀ hT0, hT, mul_add, mul_div_cancel₀ _ hν.ne']; linarith
  have hc : ContinuousOn (fun t => y ⬝ᵥ (P t *ᵥ y)) (Set.Icc 0 T) := by
    have := h.cont.mono (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ _)
    exact (show Continuous fun M : Matrix n n ℝ => y ⬝ᵥ (M *ᵥ y) from
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).comp_continuousOn this
  obtain ⟨t, ht, hq⟩ := intermediate_value_Icc' hT0.le hc ⟨h1, h0.le⟩
  exact ⟨t, ht.1, le_of_eq hq, .inr hq⟩

omit [DecidableEq n] in
/-- The root moves continuously with the data. -/
lemma IsFamily.continuous_root {ν : ℝ} (hν : 0 < ν) {T : (n → ℝ) → ℝ} (hT : ∀ y, IsRoot P ν (T y) y) : Continuous T := by
  have hq : ∀ t, Continuous fun y : n → ℝ => y ⬝ᵥ (P t *ᵥ y) := fun t =>
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  refine continuous_iff_continuousAt.2 fun y => tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with h0 | h0
    · exact .of_forall fun y' => h0.trans_le (hT y').1
    · have h1 : ν < y ⬝ᵥ (P a *ᵥ y) := by
        rcases (hT y).2.2 with e | e
        · linarith
        · rw [← e]; exact h.form_lt h0 ha (e ▸ hν)
      filter_upwards [(hq a).continuousAt.eventually_const_lt h1] with y' hy'
      by_contra hc
      push Not at hc
      linarith [h.form_anti (hT y').1 hc y', (hT y').2.1]
  · have hb0 : 0 < b := (hT y).1.trans_lt hb
    have h1 : y ⬝ᵥ (P b *ᵥ y) < ν := by
      rcases (h.form_nonneg' hb0.le y).eq_or_lt with e | e
      · rw [← e]; exact hν
      · exact (h.form_lt (hT y).1 hb e).trans_le (hT y).2.1
    filter_upwards [(hq b).continuousAt.eventually_lt_const h1] with y' hy'
    by_contra hc
    push Not at hc
    rcases (hT y').2.2 with e | e
    · linarith
    · linarith [h.form_anti hb0.le hc y']

end Algebra

variable {V L : Matrix n n ℝ} {P : ℝ → Matrix n n ℝ}

omit [DecidableEq n] in
lemma sq_form_le {M : Matrix n n ℝ} (h : M.PosDef) (a c : n → ℝ) :
    (a ⬝ᵥ (M *ᵥ c)) ^ 2 ≤ (a ⬝ᵥ (M *ᵥ a)) * (c ⬝ᵥ (M *ᵥ c)) := by
  rcases (form_nonneg h c).eq_or_lt with e | e
  · have : c = 0 := by
      by_contra hc
      exact absurd (form_pos h hc) (by rw [← e]; exact lt_irrefl _)
    simp [this]
  · have h1 := form_nonneg h ((c ⬝ᵥ (M *ᵥ c)) • a - (a ⬝ᵥ (M *ᵥ c)) • c)
    have h2 := symm_form (posDef_symm h) c a
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h2] at h1
    have h3 : 0 ≤ (c ⬝ᵥ (M *ᵥ c)) * ((a ⬝ᵥ (M *ᵥ a)) * (c ⬝ᵥ (M *ᵥ c)) - (a ⬝ᵥ (M *ᵥ c)) ^ 2) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right h3 e]

/-! ### Credibility models -/

section Models

variable {q : Type*} [Fintype q] [DecidableEq q] {X : Matrix n q ℝ}

/-- Any noise covariance, any level pattern `L ≻ 0`, any tariff fitted by generalized least squares. -/
theorem isFamily_residK (hV : V.PosDef) (hL : L.PosDef) (hX : Function.Injective X.mulVec) :
    IsFamily V L fun t => residK (V + t • L) X := by
  have hK : ∀ t : ℝ, 0 ≤ t → (V + t • L).PosDef := fun t ht => hV.add_posSemidef (hL.posSemidef.smul ht)
  refine ⟨hV, hL, fun t ht => residK_transpose (posDef_symm (hK t ht)) X, fun t ht => residK_mul_mul_residK_of hX (hK t ht) (hK t ht),
    fun s t hs ht => ?_, fun t ht => ?_⟩
  · have a1 := residK_mul_mul_residK_of hX (hK s hs) (hK t ht)
    have a2 := congrArg transpose (residK_mul_mul_residK_of hX (hK t ht) (hK s hs))
    simp only [transpose_mul, residK_transpose (posDef_symm (hK t ht)) X, residK_transpose (posDef_symm (hK s hs)) X,
      posDef_symm (hK s hs), ← Matrix.mul_assoc] at a2
    have e : V + t • L = V + s • L + (t - s) • L := by rw [sub_smul]; abel
    rw [e, Matrix.mul_add, Matrix.add_mul, ← e, a2, Matrix.mul_smul, Matrix.smul_mul] at a1
    exact sub_eq_of_eq_add' a1.symm
  · have c1 : ContinuousAt (fun t : ℝ => (V + t • L)⁻¹) t := by
      refine ContinuousAt.comp (g := fun M : Matrix n n ℝ => M⁻¹) (f := fun t : ℝ => V + t • L) (continuousAt_matrix_inv _ ?_) (by fun_prop)
      simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hK t ht).det_pos.ne'
    have c2 : ContinuousAt (fun t : ℝ => (Xᵀ * (V + t • L)⁻¹ * X)⁻¹) t := by
      refine ContinuousAt.comp (g := fun M : Matrix q q ℝ => M⁻¹) (f := fun t : ℝ => Xᵀ * (V + t • L)⁻¹ * X)
        (continuousAt_matrix_inv _ ?_) ?_
      · simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ (info_posDef (hK t ht) hX).det_pos.ne'
      · exact (show Continuous fun M : Matrix n n ℝ => Xᵀ * M * X by fun_prop).continuousAt.comp c1
    refine ContinuousAt.continuousWithinAt ?_
    have c3 : Continuous fun M : Matrix n n ℝ × Matrix q q ℝ => M.1 - M.1 * X * M.2 * Xᵀ * M.1 :=
      continuous_fst.sub ((((continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd).matrix_mul continuous_const).matrix_mul
        continuous_fst)
    exact c3.continuousAt.comp (f := fun t : ℝ => ((V + t • L)⁻¹, (Xᵀ * (V + t • L)⁻¹ * X)⁻¹)) (c1.prodMk c2)

/-- **The rate is the credibility rate.** `(y − VRy)ⱼ`, `R = residK (T + V) X`, is the best linear unbiased predictor of level `j` under
level covariance `T` and noise `V`, average or tariff fitted by generalized least squares. -/
theorem blup_dotProduct_eq {T : Matrix n n ℝ} (hK : (T + V).PosDef) (y : n → ℝ) (j : n) :
    blup (T + V) X (T j) (X j) ⬝ᵥ y = y j - (V *ᵥ (residK (T + V) X *ᵥ y)) j := by
  have hKs := posDef_symm hK
  have hKi := posDef_symm hK.inv
  have hG : ((Xᵀ * (T + V)⁻¹ * X)⁻¹)ᵀ = (Xᵀ * (T + V)⁻¹ * X)⁻¹ := by
    rw [transpose_nonsing_inv]; simp only [transpose_mul, transpose_transpose, hKi, Matrix.mul_assoc]
  have k := congrFun (mulVec_residK hK X y) j
  rw [blup_eq_add_residK, add_dotProduct]
  have a1 : (residK (T + V) X *ᵥ T j) ⬝ᵥ y = (T *ᵥ (residK (T + V) X *ᵥ y)) j := by
    rw [dotProduct_comm, symm_form (residK_transpose hKs X)]; rfl
  have a2 : blup (T + V) X 0 (X j) ⬝ᵥ y
      = (X *ᵥ ((Xᵀ * (T + V)⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ ((T + V)⁻¹ *ᵥ y)))) j := by
    simp only [blup, mulVec_zero, sub_zero, zero_add]
    rw [dotProduct_comm, symm_form hKi, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, symm_form hG]
    rfl
  rw [a1, a2]
  rw [add_mulVec, Pi.add_apply, Pi.sub_apply] at k
  linarith

/-- The volume form: volumes `w`, noise `σ²/wⱼ`, one level variance `κσ²`, tariff `X` (one column of ones: the average).
Own experience minus the pull. -/
noncomputable def rate (w : n → ℝ) (X : Matrix n q ℝ) (κ : ℝ) (y : n → ℝ) (j : n) : ℝ :=
  y j - (residK (diagonal (fun i => (w i)⁻¹) + κ • (1 : Matrix n n ℝ)) X *ᵥ y) j / w j

/-- How far cohort `j`'s own weight is below one. -/
noncomputable def pull (w : n → ℝ) (X : Matrix n q ℝ) (κ : ℝ) (j : n) : ℝ :=
  residK (diagonal (fun i => (w i)⁻¹) + κ • (1 : Matrix n n ℝ)) X j j / w j


end Models

/-! ### The guarantee, any noise law -/

section Guarantee

variable {q : Type*} [Fintype q] [DecidableEq q] {X : Matrix n q ℝ}

/-- **The adjustment is never larger than the weighted spread**, for any model: level covariance `T ⪰ 0` (several levels, crossed factors),
working noise `V ≻ 0`, tariff `X`. `VRy` is own experience minus the rate, measured in own working noise. -/
theorem adjustment_le_spread {T : Matrix n n ℝ} (hV : V.PosDef) (hT : T.PosSemidef) (hX : Function.Injective X.mulVec) (y : n → ℝ) :
    (V *ᵥ (residK (T + V) X *ᵥ y)) ⬝ᵥ (V⁻¹ *ᵥ (V *ᵥ (residK (T + V) X *ᵥ y))) ≤ y ⬝ᵥ (residK (T + V) X *ᵥ y) := by
  have hK : (T + V).PosDef := PosDef.posSemidef_add hT hV
  have h1 := residK_quad hK hX y
  have h2 := hT.dotProduct_mulVec_nonneg (residK (T + V) X *ᵥ y)
  rw [star_trivial] at h2
  have hi : V⁻¹ *ᵥ (V *ᵥ (residK (T + V) X *ᵥ y)) = residK (T + V) X *ᵥ y := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hV.det_pos.ne'), one_mulVec]
  rw [add_mulVec, dotProduct_add] at h1
  rw [hi, dotProduct_comm, dotProduct_comm y]
  linarith

/-- **In every data set, for every level variance `t ≥ 0`**, however it was fitted: the loss is at most own experience's plus the levels' own spread around
the tariff, `μᵀP(0)μ`, in own-noise units. No law, any noise covariance, any level pattern and tariff. -/
theorem IsFamily.loss_le_of_levels (h : IsFamily V L P) {t : ℝ} (t0 : 0 ≤ t) (μ ε : n → ℝ) :
    (μ + ε - V *ᵥ (P t *ᵥ (μ + ε)) - μ) ⬝ᵥ (V⁻¹ *ᵥ (μ + ε - V *ᵥ (P t *ᵥ (μ + ε)) - μ)) ≤ ε ⬝ᵥ (V⁻¹ *ᵥ ε) + μ ⬝ᵥ (P 0 *ᵥ μ) := by
  set y := μ + ε with hy
  set u := P t *ᵥ y with hu
  have a2 : V⁻¹ *ᵥ (V *ᵥ u) = u := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h.V_pos.det_pos.ne'), one_mulVec]
  have a3 : (V *ᵥ u) ⬝ᵥ (V⁻¹ *ᵥ ε) = ε ⬝ᵥ u := by rw [symm_form (posDef_symm h.V_pos.inv), a2]
  have a1 : y - V *ᵥ u - μ = ε - V *ᵥ u := by rw [hy]; abel
  rw [a1, mulVec_sub, a2, dotProduct_sub, sub_dotProduct, sub_dotProduct, a3, dotProduct_comm (V *ᵥ u) u]
  have b1 := h.form_eq t0 y
  have b2 := mul_nonneg t0 (form_nonneg h.L_pos u)
  have b3 : ε ⬝ᵥ u = y ⬝ᵥ u - μ ⬝ᵥ u := by rw [hy, add_dotProduct]; ring
  have b4 := h.abs_form_le t0 μ y
  have b5 := h.form_anti le_rfl t0 μ
  have b6 := (abs_le.1 b4).2
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}

omit [DecidableEq n] in
/-- Noise `ε` and an adjustment `b` with mean squares at most `A` and `B`: together at most `(√A + √B)²`, whatever their dependence. -/
lemma integral_quad_sub_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {ε b : Ω → n → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (iε : Integrable (fun x => ε x ⬝ᵥ (Q *ᵥ ε x)) Pr) (hε : ∫ x, ε x ⬝ᵥ (Q *ᵥ ε x) ∂Pr ≤ A)
    {β : Ω → ℝ} (hb : ∀ x, b x ⬝ᵥ (Q *ᵥ b x) ≤ β x) (iβ : Integrable β Pr) (hβ : ∫ x, β x ∂Pr ≤ B) :
    ∫ x, (ε x - b x) ⬝ᵥ (Q *ᵥ (ε x - b x)) ∂Pr ≤ (√A + √B) ^ 2 := by
  have pos : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (Q *ᵥ v) := fun v => by simpa using hQ.dotProduct_mulVec_nonneg v
  have hQs : Qᵀ = Q := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hQ.isHermitian
  set c := √B / √A with hc
  have hc0 : 0 < c := div_pos (Real.sqrt_pos.2 hB) (Real.sqrt_pos.2 hA)
  have pt : ∀ x, (ε x - b x) ⬝ᵥ (Q *ᵥ (ε x - b x)) ≤ (1 + c) * (ε x ⬝ᵥ (Q *ᵥ ε x)) + (1 + c⁻¹) * β x := fun x => by
    have h1 := pos (c • ε x + b x)
    have h2 := symm_form hQs (b x) (ε x)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h2] at h1
    have h3 : -(2 * (ε x ⬝ᵥ (Q *ᵥ b x))) ≤ c * (ε x ⬝ᵥ (Q *ᵥ ε x)) + c⁻¹ * (b x ⬝ᵥ (Q *ᵥ b x)) := by
      have : 0 ≤ c * (c * (ε x ⬝ᵥ (Q *ᵥ ε x)) + c⁻¹ * (b x ⬝ᵥ (Q *ᵥ b x)) + 2 * (ε x ⬝ᵥ (Q *ᵥ b x))) := by
        have e : c * (c⁻¹ * (b x ⬝ᵥ (Q *ᵥ b x))) = b x ⬝ᵥ (Q *ᵥ b x) := by rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
        nlinarith
      linarith [nonneg_of_mul_nonneg_right this hc0]
    have h4 := mul_le_mul_of_nonneg_left (hb x) (show 0 ≤ 1 + c⁻¹ by positivity)
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, h2]
    linarith
  refine (integral_mono_of_nonneg (.of_forall fun x => pos _) ((iε.const_mul (1 + c)).add (iβ.const_mul (1 + c⁻¹))) (.of_forall pt)).trans ?_
  have e := integral_add (iε.const_mul (1 + c)) (iβ.const_mul (1 + c⁻¹))
  simp only [Pi.add_apply]
  rw [e, integral_const_mul, integral_const_mul]
  have h5 := mul_le_mul_of_nonneg_left hε (show 0 ≤ 1 + c by positivity)
  have h6 := mul_le_mul_of_nonneg_left hβ (show 0 ≤ 1 + c⁻¹ by positivity)
  refine (add_le_add h5 h6).trans ?_
  have sA := Real.sq_sqrt hA.le
  have sB := Real.sq_sqrt hB.le
  have pA := (Real.sqrt_pos.2 hA).ne'
  have pB := (Real.sqrt_pos.2 hB).ne'
  have : (1 + c) * √A ^ 2 + (1 + c⁻¹) * √B ^ 2 = (√A + √B) ^ 2 := by rw [hc]; field_simp; ring
  rw [sA, sB] at this
  exact this.le

/-- The squared adjustments in volume weights are at most `νs`, in every data set. -/
theorem sum_sq_rate_sub_le {w : n → ℝ} (hw : ∀ j, 0 < w j) (hX : Function.Injective X.mulVec) {κ c : ℝ} (hκ : 0 ≤ κ) {y : n → ℝ}
    (hy : y ⬝ᵥ (residK (diagonal (fun i => (w i)⁻¹) + κ • (1 : Matrix n n ℝ)) X *ᵥ y) ≤ c) :
    ∑ j, w j * (rate w X κ y j - y j) ^ 2 ≤ c := by
  have h := isFamily_residK (X := X) (PosDef.diagonal fun i => inv_pos.2 (hw i)) PosDef.one hX
  have e := h.form_eq hκ y
  set u := residK (diagonal (fun i => (w i)⁻¹) + κ • (1 : Matrix n n ℝ)) X *ᵥ y with hu
  have e1 : ∑ j, w j * (rate w X κ y j - y j) ^ 2 = u ⬝ᵥ ((diagonal fun i => (w i)⁻¹) *ᵥ u) := by
    simp only [dotProduct, mulVec_diagonal, rate, ← hu]
    refine sum_congr rfl fun j _ => ?_
    have := (hw j).ne'
    field_simp
    ring
  have := mul_nonneg hκ (form_nonneg PosDef.one u)
  linarith

/-- **The guarantee without any noise law.** Credibility rates with any `κ̂ ≥ 0` at which the weighted spread is at most `νs`: the Fay–Herriot root
(`IsRoot`) or anything larger, such as the larger of it and another estimator (`IsFamily.form_anti`). Average or tariff refitted, noise
estimate `s` from the same cells or not, skewed claims, dependent cohorts: if own experience has total error at most `A` and `νs` mean at most `B`, the rates'
is at most `(√A + √B)²`. With `A = Jσ²`, `B = (J − 1)σ²`: less than four times own experience. -/
theorem integral_rate_le_any {w : n → ℝ} (hw : ∀ j, 0 < w j) (hX : Function.Injective X.mulVec) (μ : n → ℝ) {ε : Ω → n → ℝ} {s κ : Ω → ℝ}
    {ν A B : ℝ} (hA : 0 < A) (hB : 0 < B) (iε : Integrable (fun x => ∑ j, w j * ε x j ^ 2) Pr) (hε : ∫ x, ∑ j, w j * ε x j ^ 2 ∂Pr ≤ A)
    (is : Integrable s Pr) (hs : ν * ∫ x, s x ∂Pr ≤ B)
    (hκ : ∀ x, 0 ≤ κ x ∧ (μ + ε x) ⬝ᵥ (residK (diagonal (fun i => (w i)⁻¹) + κ x • (1 : Matrix n n ℝ)) X *ᵥ (μ + ε x)) ≤ ν * s x) :
    ∫ x, ∑ j, w j * (rate w X (κ x) (μ + ε x) j - μ j) ^ 2 ∂Pr ≤ (√A + √B) ^ 2 := by
  have hQ : (diagonal w).PosSemidef := PosSemidef.diagonal fun j => (hw j).le
  have e : ∀ v : n → ℝ, v ⬝ᵥ (diagonal w *ᵥ v) = ∑ j, w j * v j ^ 2 := fun v => by
    simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun j _ => by ring
  have := integral_quad_sub_le (Pr := Pr) hQ (ε := ε) (b := fun x j => (μ + ε x) j - rate w X (κ x) (μ + ε x) j) hA hB (by simpa only [e] using iε)
    (by simpa only [e] using hε) (β := fun x => ν * s x) (fun x => by
      rw [e]
      refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (sum_sq_rate_sub_le hw hX (hκ x).1 (hκ x).2)
      ring) (is.const_mul ν) (by rw [integral_const_mul]; exact hs)
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun x => ?_))) this
  simp only [e]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- **For any rule at all, the price is bounded exactly when the adjustments are**: with own experience's error at most `A`, a mean squared adjustment
of at most `B` gives an error of at most `(√A + √B)²`, and an error of at most `B` can only come from adjustments of at most `(√A + √B)²`.
`r x` is any rate computed any way. -/
theorem integral_error_le_and_adjustment_le {w : n → ℝ} (hw : ∀ j, 0 < w j) (μ : n → ℝ) {ε r : Ω → n → ℝ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (iε : Integrable (fun x => ∑ j, w j * ε x j ^ 2) Pr) (hε : ∫ x, ∑ j, w j * ε x j ^ 2 ∂Pr ≤ A) :
    (Integrable (fun x => ∑ j, w j * (r x j - (μ + ε x) j) ^ 2) Pr → ∫ x, ∑ j, w j * (r x j - (μ + ε x) j) ^ 2 ∂Pr ≤ B →
      ∫ x, ∑ j, w j * (r x j - μ j) ^ 2 ∂Pr ≤ (√A + √B) ^ 2) ∧
    (Integrable (fun x => ∑ j, w j * (r x j - μ j) ^ 2) Pr → ∫ x, ∑ j, w j * (r x j - μ j) ^ 2 ∂Pr ≤ B →
      ∫ x, ∑ j, w j * (r x j - (μ + ε x) j) ^ 2 ∂Pr ≤ (√A + √B) ^ 2) := by
  have hQ : (diagonal w).PosSemidef := PosSemidef.diagonal fun j => (hw j).le
  have e : ∀ v : n → ℝ, v ⬝ᵥ (diagonal w *ᵥ v) = ∑ j, w j * v j ^ 2 := fun v => by
    simp only [dotProduct, mulVec_diagonal]; exact sum_congr rfl fun j _ => by ring
  have key : ∀ f g : Ω → n → ℝ, (∀ x j, (ε x j - f x j) ^ 2 = g x j ^ 2) → Integrable (fun x => ∑ j, w j * f x j ^ 2) Pr →
      ∫ x, ∑ j, w j * f x j ^ 2 ∂Pr ≤ B → ∫ x, ∑ j, w j * g x j ^ 2 ∂Pr ≤ (√A + √B) ^ 2 := fun f g hfg i h => by
    have := integral_quad_sub_le (Pr := Pr) hQ (ε := ε) (b := f) hA hB (by simpa only [e] using iε) (by simpa only [e] using hε)
      (β := fun x => ∑ j, w j * f x j ^ 2) (fun x => (e _).le) i h
    simpa only [e, Pi.sub_apply, hfg] using this
  refine ⟨fun i h => ?_, fun i h => ?_⟩
  · refine key (fun x j => (μ + ε x) j - r x j) _ (fun x j => ?_) (by simpa only [sub_sq_comm] using i) (by simpa only [sub_sq_comm] using h)
    simp only [Pi.add_apply]; ring
  · refine key (fun x j => r x j - μ j) _ (fun x j => ?_) i h
    simp only [Pi.add_apply]; ring

end Guarantee
end Credibility.SpreadPrice
