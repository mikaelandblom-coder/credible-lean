import Credibility.Fitting.MinqueOptimal
/-!
# The level variance read off a tariff fitted on the same data (Finding 138)

Entities `i` with volumes `wᵢ`, data `yᵢ` (an entity's mean, or its ratio to a linearized tariff),
means `Xβ` (the tariff, `q` parameters), covariance `τ²I + σ² diag(1/wᵢ)`: entity level plus noise.
The tariff is fitted by least squares in the volumes on the same `y`; then `τ²` is estimated from
the residuals. Only first and second moments are used.

* `resSS_eq_quad`: the residual sum of squares is `yᵀRy`, `R = residK (diag 1/w) X`, so it is a
  Henderson form: `unbiasedMean_resSS` gives its expectation for **any** covariance table.
* `unbiasedMean_resSS_level`: `E SS = τ² Σ wᵢ(1 − hᵢ) + σ²(n − q)`, `hᵢ` the leverages.
* `integral_tau2Lev`: the leverage-corrected estimator is unbiased, for any unbiased `σ̂²`.
* `integral_tau2BS_resid`: Bühlmann–Straub's `τ̂²` applied to the residuals has the exact bias
  `−(τ²(Σ wᵢhᵢ − Σ wᵢ²/W) + (q − 1)σ²)/(W − Σ wᵢ²/W)` when the tariff contains the constant.
* `div_le_leverage`: then `hᵢ ≥ wᵢ/W`, so the bias is never positive
  (`integral_tau2BS_resid_le`), and negative as soon as `q ≥ 2` and `σ² > 0`
  (`integral_tau2BS_resid_lt`).
* `integral_tau2BS_resid_equal`: equal volumes, any design with the constant:
  `E τ̂² = (τ²(n − q) − (σ²/w)(q − 1))/(n − 1)`.
* `integral_tau2BS_resid_noConst`: without the constant in the tariff the sign can be the other
  one (two entities, volumes `9, 1`, tariff `β·(1, 3)`: `E τ̂² = (20τ² − σ²)/9`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility.TariffTau2
open Credibility.Core

variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]

/-- The tariff fitted by least squares in the volumes `w`: `Xβ̂`, `β̂ = (XᵀWX)⁻¹XᵀWy`. -/
noncomputable def fit (w : n → ℝ) (X : Matrix n q ℝ) (y : n → ℝ) : n → ℝ :=
  X *ᵥ ((Xᵀ * diagonal w * X)⁻¹ *ᵥ (Xᵀ *ᵥ (diagonal w *ᵥ y)))

/-- The leverage `hᵢ = wᵢ(X(XᵀWX)⁻¹Xᵀ)ᵢᵢ` of entity `i` in the fitted tariff. -/
noncomputable def leverage (w : n → ℝ) (X : Matrix n q ℝ) (i : n) : ℝ :=
  w i * (X * (Xᵀ * diagonal w * X)⁻¹ * Xᵀ) i i

/-- The residual sum of squares `Σ wᵢ(yᵢ − (Xβ̂)ᵢ)²`. -/
noncomputable def resSS (w : n → ℝ) (X : Matrix n q ℝ) (y : n → ℝ) : ℝ :=
  ∑ i, w i * (y i - fit w X y i) ^ 2

/-- Entity levels `τ²` and independent noise `σ²/wᵢ`. -/
noncomputable def levelCov (w : n → ℝ) (τ2 σ2 : ℝ) (i k : n) : ℝ :=
  if i = k then τ2 + σ2 / w i else 0

/-- The leverage-corrected estimator `(SS − (n − q)σ̂²)/Σ wᵢ(1 − hᵢ)`. -/
noncomputable def tau2Lev (w : n → ℝ) (X : Matrix n q ℝ) (y : n → ℝ) (s2 : ℝ) : ℝ :=
  (resSS w X y - (Fintype.card n - Fintype.card q) * s2) / ∑ i, w i * (1 - leverage w X i)

/-- Bühlmann–Straub's `τ̂²` (not truncated) from entity values `r` in volumes `w`:
`(Σ wᵢ(rᵢ − r̄)² − (n − 1)σ̂²)/(W − Σ wᵢ²/W)`. -/
noncomputable def tau2BS (w r : n → ℝ) (s2 : ℝ) : ℝ :=
  (∑ i, w i * (r i - (∑ k, w k * r k) / ∑ k, w k) ^ 2 - (Fintype.card n - 1) * s2)
    / (∑ i, w i - (∑ i, w i ^ 2) / ∑ i, w i)

section Forms

variable {w : n → ℝ} (hw : ∀ i, 0 < w i) {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec)
include hw

omit [Fintype n] in
lemma posDef_diagonal_inv : (diagonal fun i => (w i)⁻¹).PosDef :=
  posDef_diagonal_iff.mpr fun i => inv_pos.mpr (hw i)

lemma inv_diagonal_inv : (diagonal fun i => (w i)⁻¹)⁻¹ = diagonal w := by
  refine inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  exact mul_inv_cancel₀ (hw i).ne'

/-- The residual maker's entries: `Rᵢₖ = wᵢδᵢₖ − wᵢ(X(XᵀWX)⁻¹Xᵀ)ᵢₖwₖ`. -/
lemma residK_apply (i k : n) : residK (diagonal fun i => (w i)⁻¹) X i k
    = (if i = k then w i else 0) - w i * (X * (Xᵀ * diagonal w * X)⁻¹ * Xᵀ) i k * w k := by
  rw [residK, inv_diagonal_inv hw, Matrix.sub_apply, diagonal_apply, Matrix.mul_diagonal,
    Matrix.mul_assoc (diagonal w) X, Matrix.mul_assoc (diagonal w), Matrix.diagonal_mul]

lemma residK_diag (i : n) :
    residK (diagonal fun i => (w i)⁻¹) X i i = w i * (1 - leverage w X i) := by
  rw [residK_apply hw, ite_eq_left rfl, leverage]; ring

lemma sub_fit (y : n → ℝ) :
    y - fit w X y
      = (diagonal fun i => (w i)⁻¹) *ᵥ (residK (diagonal fun i => (w i)⁻¹) X *ᵥ y) := by
  rw [mulVec_residK (posDef_diagonal_inv hw), inv_diagonal_inv hw, fit]

include hX

lemma isUnit_info : IsUnit (Xᵀ * diagonal w * X).det := by
  have := info_posDef (posDef_diagonal_inv hw) hX
  rw [inv_diagonal_inv hw] at this
  exact isUnit_iff_ne_zero.2 this.det_pos.ne'

lemma residK_mul_design : residK (diagonal fun i => (w i)⁻¹) X * X = 0 :=
  residK_mul_X X (by rw [inv_diagonal_inv hw]; exact isUnit_info hw hX)

/-- `RKR = R`, `K = diag(1/w)`. -/
lemma residK_mul_mul_residK : residK (diagonal fun i => (w i)⁻¹) X * (diagonal fun i => (w i)⁻¹)
    * residK (diagonal fun i => (w i)⁻¹) X = residK (diagonal fun i => (w i)⁻¹) X :=
  mul_mul_residK_eq (isUnit_iff_ne_zero.2 (posDef_diagonal_inv hw).det_pos.ne') X
    (residK_mul_design hw hX)

/-- **The residual sum of squares is the quadratic form of the residual maker**: `SS = yᵀRy`. -/
theorem resSS_eq_quad (y : n → ℝ) :
    resSS w X y = quad (residK (diagonal fun i => (w i)⁻¹) X) y := by
  set K := diagonal fun i => (w i)⁻¹ with hKdef
  have hRs : (residK K X)ᵀ = residK K X := residK_transpose (diagonal_transpose _) X
  have hRKR : residK K X * K * residK K X = residK K X := residK_mul_mul_residK hw hX
  have hr : ∀ i, y i - fit w X y i = (w i)⁻¹ * (residK K X *ᵥ y) i := fun i => by
    have := congrFun (sub_fit hw (X := X) y) i
    rwa [Pi.sub_apply, mulVec_diagonal] at this
  have h1 : resSS w X y = (residK K X *ᵥ y) ⬝ᵥ (K *ᵥ (residK K X *ᵥ y)) := by
    simp only [resSS, hr, dotProduct, hKdef, mulVec_diagonal]
    refine sum_congr rfl fun i _ => ?_
    have := (hw i).ne'
    field_simp
  have h2 : (residK K X *ᵥ y) ⬝ᵥ (K *ᵥ (residK K X *ᵥ y))
      = y ⬝ᵥ ((residK K X * K * residK K X) *ᵥ y) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_mulVec y, ← mulVec_transpose, hRs]
  rw [h1, h2, hRKR, quad_eq_dotProduct]

/-- **Expectation of the residual sum of squares, any covariance**: `Σᵢₖ RᵢₖCᵢₖ`, whatever the
tariff parameters. -/
theorem unbiasedMean_resSS (C : n → n → ℝ) :
    UnbiasedMean C X (resSS w X)
      (∑ i, ∑ k, residK (diagonal fun i => (w i)⁻¹) X i k * C i k) :=
  ⟨residK (diagonal fun i => (w i)⁻¹) X, fun y => (resSS_eq_quad hw hX y).symm, fun β =>
    (EcovMean_eq C _ _).trans (by
      rw [quad_design_eq_zero (residK_mul_design hw hX), add_zero])⟩

/-- The leverages sum to the number of tariff parameters. -/
theorem sum_leverage : ∑ i, leverage w X i = Fintype.card q := by
  have h : ∑ i, leverage w X i
      = trace (diagonal w * (X * (Xᵀ * diagonal w * X)⁻¹ * Xᵀ)) := by
    simp only [trace, diag_apply, Matrix.diagonal_mul, leverage]
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc _ Xᵀ, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_info hw hX), trace_one]

/-- **Expectation of the residual sum of squares**: `τ² Σ wᵢ(1 − hᵢ) + σ²(n − q)`. The level part
is shrunk by the leverages, the noise part by the number of parameters. -/
theorem unbiasedMean_resSS_level (τ2 σ2 : ℝ) :
    UnbiasedMean (levelCov w τ2 σ2) X (resSS w X)
      (τ2 * ∑ i, w i * (1 - leverage w X i) + σ2 * (Fintype.card n - Fintype.card q)) := by
  refine (unbiasedMean_resSS hw hX _).congr (fun _ => rfl) ?_
  have h1 : ∀ i, ∑ k, residK (diagonal fun i => (w i)⁻¹) X i k * levelCov w τ2 σ2 i k
      = τ2 * (w i * (1 - leverage w X i)) + σ2 * (1 - leverage w X i) := fun i => by
    simp only [levelCov, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [residK_diag hw]
    have := (hw i).ne'
    field_simp
  simp only [h1, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_leverage hw hX]
  simp

/-- A leverage is at most one. -/
theorem leverage_le_one (i : n) : leverage w X i ≤ 1 := by
  set K := diagonal fun i => (w i)⁻¹ with hKdef
  have hRs : (residK K X)ᵀ = residK K X := residK_transpose (diagonal_transpose _) X
  have hRKR : residK K X * K * residK K X = residK K X := residK_mul_mul_residK hw hX
  have h : residK K X i i = ∑ k, (w k)⁻¹ * residK K X i k ^ 2 := by
    conv_lhs => rw [← hRKR]
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [hKdef, Matrix.mul_diagonal, ← hKdef, ← congrFun (congrFun hRs i) k, transpose_apply]
    ring
  have h0 : 0 ≤ w i * (1 - leverage w X i) := by
    rw [← residK_diag hw, ← hKdef, h]
    exact sum_nonneg fun k _ => mul_nonneg (inv_pos.mpr (hw k)).le (sq_nonneg _)
  nlinarith [hw i, nonneg_of_mul_nonneg_right h0 (hw i)]

/-- The corrected estimator's denominator is positive when there are more entities than tariff
parameters. -/
theorem sum_mul_one_sub_leverage_pos (hnq : Fintype.card q < Fintype.card n) :
    0 < ∑ i, w i * (1 - leverage w X i) := by
  refine sum_pos' (fun i _ => mul_nonneg (hw i).le (sub_nonneg.2 (leverage_le_one hw hX i))) ?_
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, 1 - leverage w X i ≤ 0 := fun i =>
    nonpos_of_mul_nonpos_right (hcon i (mem_univ i)) (hw i)
  have h2 : ∑ i, (1 - leverage w X i) ≤ 0 := sum_nonpos fun i _ => h1 i
  rw [sum_sub_distrib, sum_leverage hw hX] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h2
  have : (Fintype.card q : ℝ) < Fintype.card n := by exact_mod_cast hnq
  linarith

/-- **A tariff with the constant gives every entity at least its volume share as leverage**:
`hᵢ ≥ wᵢ/W`. -/
theorem div_le_leverage {c : q → ℝ} (hc : X *ᵥ c = 1) (i : n) :
    w i / ∑ k, w k ≤ leverage w X i := by
  set N := Xᵀ * diagonal w * X with hN
  set A := X * N⁻¹ * Xᵀ with hA
  have hNd := isUnit_info hw hX
  have hNs : Nᵀ = N := by
    simp only [hN, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hAs : Aᵀ = A := by
    simp only [hA, transpose_mul, transpose_transpose, transpose_nonsing_inv, hNs,
      Matrix.mul_assoc]
  have hAX : A * diagonal w * X = X := by
    have : A * diagonal w * X = X * (N⁻¹ * N) := by simp only [hA, hN, Matrix.mul_assoc]
    rw [this, nonsing_inv_mul _ hNd, Matrix.mul_one]
  have hAA : A * diagonal w * A = A := by
    have : A * diagonal w * A = A * diagonal w * X * (N⁻¹ * Xᵀ) := by
      simp only [hA, Matrix.mul_assoc]
    rw [this, hAX, hA, Matrix.mul_assoc]
  have hW : 0 < ∑ k, w k := sum_pos (fun k _ => hw k) ⟨i, mem_univ i⟩
  have h1 : ∑ k, w k * A i k = 1 := by
    have := congrFun (congrArg (· *ᵥ c) hAX) i
    simp only [← mulVec_mulVec, hc] at this
    simpa [mulVec, dotProduct, mul_comm, diagonal_apply] using this
  have h2 : A i i = ∑ k, w k * A i k ^ 2 := by
    conv_lhs => rw [← hAA]
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, ← congrFun (congrFun hAs i) k, transpose_apply]; ring
  have h3 : 1 ≤ (∑ k, w k) * A i i := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun k => √(w k)) fun k => √(w k) * A i k
    have e1 : ∀ k, √(w k) * (√(w k) * A i k) = w k * A i k := fun k => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw k).le]
    simp only [e1, h1, mul_pow, Real.sq_sqrt (hw _).le, ← h2] at h
    simpa using h
  rw [leverage, ← hN, ← hA, div_le_iff₀ hW]
  nlinarith [hw i]

/-- With the constant in the tariff `Σ wᵢ²/W ≤ Σ wᵢhᵢ`. -/
lemma sum_sq_div_le {c : q → ℝ} (hc : X *ᵥ c = 1) :
    (∑ i, w i ^ 2) / ∑ i, w i ≤ ∑ i, w i * leverage w X i := by
  rw [sum_div]
  exact sum_le_sum fun i _ => le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (div_le_leverage hw hX hc i) (hw i).le)

/-- With the constant in the tariff the residuals sum to zero in the volumes. -/
lemma sum_mul_resid {c : q → ℝ} (hc : X *ᵥ c = 1) (y : n → ℝ) :
    ∑ i, w i * (y i - fit w X y i) = 0 := by
  have h := transpose_mulVec_residK (posDef_diagonal_inv hw) hX y
  have h1 : (1 : n → ℝ) ⬝ᵥ (residK (diagonal fun i => (w i)⁻¹) X *ᵥ y) = 0 := by
    rw [← hc, dotProduct_comm, ← dotProduct_transpose_mulVec, h, dotProduct_zero]
  rw [← h1, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  have := congrFun (sub_fit hw (X := X) y) i
  rw [Pi.sub_apply, mulVec_diagonal] at this
  rw [this, mul_inv_cancel_left₀ (hw i).ne', Pi.one_apply, one_mul]

/-- With the constant in the tariff, Bühlmann–Straub on the residuals uses the residual sum of
squares. -/
lemma tau2BS_resid {c : q → ℝ} (hc : X *ᵥ c = 1) (y : n → ℝ) (s2 : ℝ) :
    tau2BS w (y - fit w X y) s2 = (resSS w X y - (Fintype.card n - 1) * s2)
      / (∑ i, w i - (∑ i, w i ^ 2) / ∑ i, w i) := by
  simp only [tau2BS, Pi.sub_apply, sum_mul_resid hw hX hc, zero_div, sub_zero, resSS]

end Forms

omit [DecidableEq n] in
/-- Bühlmann–Straub's denominator is positive with two entities or more. -/
lemma bsDen_pos {w : n → ℝ} (hw : ∀ i, 0 < w i) (hn : 2 ≤ Fintype.card n) :
    0 < ∑ i, w i - (∑ i, w i ^ 2) / ∑ i, w i := by
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨a, b, hab⟩ := exists_pair_ne n
  have hW : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) ⟨a, mem_univ a⟩
  have hlt : ∀ i, w i < ∑ k, w k := fun i => by
    obtain ⟨k, hk⟩ := exists_ne i
    exact single_lt_sum hk (mem_univ i) (mem_univ k) (hw k) fun j _ _ => (hw j).le
  rw [sub_pos, div_lt_iff₀ hW, sum_mul]
  exact sum_lt_sum_of_nonempty ⟨a, mem_univ a⟩ fun i _ => by nlinarith [hw i, hlt i]

section Expectations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {w : n → ℝ} (hw : ∀ i, 0 < w i) {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec)
  (β : q → ℝ) {τ2 σ2 : ℝ} (y : n → Ω → ℝ) (hy : ∀ i, MemLp (y i) 2 P)
  (hm : ∀ i, P[y i] = (X *ᵥ β) i) (hcov : ∀ i k, cov[y i, y k; P] = levelCov w τ2 σ2 i k)
  {s2 : Ω → ℝ} (hs : Integrable s2 P) (hs2 : P[s2] = σ2)
include hw hX hy hm hcov

lemma integral_resSS : ∫ ω, resSS w X (fun i => y i ω) ∂P
    = τ2 * ∑ i, w i * (1 - leverage w X i) + σ2 * (Fintype.card n - Fintype.card q) :=
  (unbiasedMean_resSS_level hw hX τ2 σ2).integral_eq y β hy hm hcov

omit hm hcov [IsProbabilityMeasure P] in
lemma integrable_resSS : Integrable (fun ω => resSS w X fun i => y i ω) P := by
  simp only [resSS_eq_quad hw hX, quad, mul_assoc]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    ((hy i).integrable_mul (hy k)).const_mul _

include hs hs2

/-- **The leverage correction is exactly unbiased** (Finding 138 (a)): for any `y` with these first
and second moments, any design of full column rank with fewer parameters than entities and any
unbiased `σ̂²` (it may depend on `y`). -/
theorem integral_tau2Lev (hnq : Fintype.card q < Fintype.card n) :
    ∫ ω, tau2Lev w X (fun i => y i ω) (s2 ω) ∂P = τ2 := by
  have hD := (sum_mul_one_sub_leverage_pos hw hX hnq).ne'
  simp only [tau2Lev]
  rw [integral_div, integral_sub (integrable_resSS hw hX y hy) (hs.const_mul _),
    integral_const_mul, hs2, integral_resSS hw hX β y hy hm hcov, div_eq_iff hD]
  ring

/-- **Bühlmann–Straub on the residuals of a tariff fitted on the same data: the exact bias**
(Finding 138 (b)). The tariff contains the constant (`Xc = 1`). -/
theorem integral_tau2BS_resid {c : q → ℝ} (hc : X *ᵥ c = 1) (hn : 2 ≤ Fintype.card n) :
    ∫ ω, tau2BS w ((fun i => y i ω) - fit w X fun i => y i ω) (s2 ω) ∂P
      = τ2 - (τ2 * (∑ i, w i * leverage w X i - (∑ i, w i ^ 2) / ∑ i, w i)
          + (Fintype.card q - 1) * σ2) / (∑ i, w i - (∑ i, w i ^ 2) / ∑ i, w i) := by
  have hD := (bsDen_pos hw hn).ne'
  simp only [tau2BS_resid hw hX hc]
  rw [integral_div, integral_sub (integrable_resSS hw hX y hy) (hs.const_mul _),
    integral_const_mul, hs2, integral_resSS hw hX β y hy hm hcov, eq_sub_iff_add_eq, ← add_div,
    div_eq_iff hD]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  ring

/-- **Never too high** (Finding 138 (c)): with the constant in the tariff, Bühlmann–Straub on the
residuals has expectation at most `τ²`. -/
theorem integral_tau2BS_resid_le {c : q → ℝ} (hc : X *ᵥ c = 1) (hn : 2 ≤ Fintype.card n)
    (hτ : 0 ≤ τ2) (hσ : 0 ≤ σ2) :
    ∫ ω, tau2BS w ((fun i => y i ω) - fit w X fun i => y i ω) (s2 ω) ∂P ≤ τ2 := by
  rw [integral_tau2BS_resid hw hX β y hy hm hcov hs hs2 hc hn]
  refine sub_le_self _ (div_nonneg (add_nonneg
    (mul_nonneg hτ (sub_nonneg.2 (sum_sq_div_le hw hX hc))) (mul_nonneg ?_ hσ))
    (bsDen_pos hw hn).le)
  · have : Nonempty q := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
      have := congrFun hc (Classical.arbitrary n)
      simp [mulVec, dotProduct] at this
    have : (1 : ℝ) ≤ Fintype.card q := by exact_mod_cast Fintype.card_pos (α := q)
    linarith

/-- **Too low as soon as there is a rating factor** (Finding 138 (c)): with the constant, at least
two parameters and `σ² > 0` the expectation is strictly below `τ²`. -/
theorem integral_tau2BS_resid_lt {c : q → ℝ} (hc : X *ᵥ c = 1) (hn : 2 ≤ Fintype.card n)
    (hq : 2 ≤ Fintype.card q) (hτ : 0 ≤ τ2) (hσ : 0 < σ2) :
    ∫ ω, tau2BS w ((fun i => y i ω) - fit w X fun i => y i ω) (s2 ω) ∂P < τ2 := by
  rw [integral_tau2BS_resid hw hX β y hy hm hcov hs hs2 hc hn]
  have h2 : (2 : ℝ) ≤ Fintype.card q := by exact_mod_cast hq
  exact sub_lt_self _ (div_pos (add_pos_of_nonneg_of_pos
    (mul_nonneg hτ (sub_nonneg.2 (sum_sq_div_le hw hX hc)))
    (mul_pos (by linarith) hσ)) (bsDen_pos hw hn))

end Expectations

/-- **Equal volumes** (Finding 138 (b)): for any tariff with the constant,
`E τ̂² = (τ²(n − q) − (σ²/v)(q − 1))/(n − 1)`, `v` the common volume. Only the number of
parameters matters, not the design. -/
theorem integral_tau2BS_resid_equal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℝ} (hv : 0 < v) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (β : q → ℝ) {τ2 σ2 : ℝ} (y : n → Ω → ℝ)
    (hy : ∀ i, MemLp (y i) 2 P) (hm : ∀ i, P[y i] = (X *ᵥ β) i)
    (hcov : ∀ i k, cov[y i, y k; P] = levelCov (fun _ => v) τ2 σ2 i k)
    {s2 : Ω → ℝ} (hs : Integrable s2 P) (hs2 : P[s2] = σ2) {c : q → ℝ} (hc : X *ᵥ c = 1)
    (hn : 2 ≤ Fintype.card n) :
    ∫ ω, tau2BS (fun _ => v) ((fun i => y i ω) - fit (fun _ => v) X fun i => y i ω) (s2 ω) ∂P
      = (τ2 * (Fintype.card n - Fintype.card q) - σ2 / v * (Fintype.card q - 1))
        / (Fintype.card n - 1) := by
  rw [integral_tau2BS_resid (fun _ => hv) hX β y hy hm hcov hs hs2 hc hn, ← mul_sum,
    sum_leverage (fun _ => hv) hX]
  have h2 : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  have h1 : (Fintype.card n : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (Fintype.card n : ℝ) ≠ 0 := by linarith
  have hD : (Fintype.card n : ℝ) * v - Fintype.card n * v ^ 2 / (Fintype.card n * v)
      = v * (Fintype.card n - 1) := by field_simp
  simp only [sum_const, card_univ, nsmul_eq_mul, hD]
  field_simp
  ring

/-- **Without the constant Bühlmann–Straub on the residuals can be too high** (Finding 138 (d)).
Two entities, volumes `9` and `1`, tariff `β·(1, 3)`: `E τ̂² = (20τ² − σ²)/9`, above `τ²` whenever
`σ² < 11τ²`. -/
theorem integral_tau2BS_resid_noConst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (β : Fin 1 → ℝ) {τ2 σ2 : ℝ} (y : Fin 2 → Ω → ℝ)
    (hy : ∀ i, MemLp (y i) 2 P) (hm : ∀ i, P[y i] = (!![(1 : ℝ); 3] *ᵥ β) i)
    (hcov : ∀ i k, cov[y i, y k; P] = levelCov ![9, 1] τ2 σ2 i k)
    {s2 : Ω → ℝ} (hs : Integrable s2 P) (hs2 : P[s2] = σ2) :
    ∫ ω, tau2BS ![9, 1] ((fun i => y i ω) - fit ![9, 1] !![(1 : ℝ); 3] fun i => y i ω) (s2 ω) ∂P
      = (20 * τ2 - σ2) / 9 := by
  have hinv : (!![(1 : ℝ); 3]ᵀ * diagonal ![(9 : ℝ), 1] * !![(1 : ℝ); 3])⁻¹ = !![1 / 18] := by
    refine inv_eq_left_inv ?_
    ext a b
    fin_cases a; fin_cases b
    simp [Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two]
    norm_num
  have hpt : ∀ (x : Fin 2 → ℝ) (s : ℝ),
      tau2BS ![9, 1] (x - fit ![9, 1] !![(1 : ℝ); 3] x) s
        = 8 * ((∑ i, ![1 / 2, -1 / 6] i * x i) * ∑ i, ![1 / 2, -1 / 6] i * x i) - 5 / 9 * s := by
    intro x s
    simp only [tau2BS, fit, hinv]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hU := unbiasedMean_mul (levelCov ![9, 1] τ2 σ2) !![(1 : ℝ); 3] ![1 / 2, -1 / 6]
    ![1 / 2, -1 / 6] (by
      ext a; fin_cases a; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
  have hE := hU.integral_eq y β hy hm hcov
  have hL : MemLp (fun ω => ∑ i, ![(1 : ℝ) / 2, -1 / 6] i * y i ω) 2 P :=
    memLp_finsetSum _ fun i _ => (hy i).const_mul _
  have hI : Integrable (fun ω => 8 * ((∑ i, ![(1 : ℝ) / 2, -1 / 6] i * y i ω)
      * ∑ i, ![(1 : ℝ) / 2, -1 / 6] i * y i ω)) P := (hL.integrable_mul hL).const_mul 8
  simp only [hpt]
  rw [integral_sub hI (hs.const_mul _), integral_const_mul,
    integral_const_mul, hs2, hE]
  simp [levelCov, Fin.sum_univ_two]
  ring

end Credibility.TariffTau2
