import Mathlib

/-!
# Fitting `K`, generic: unbiased quadratic estimators and Henderson III / MINQUE (part D)

The Core-level form of `Expectation` and `FactorHenderson` (`notes/unification.md` §3 U1):
data `y` indexed by any finite type `n`, with mean `E y = Xβ` for a design `X` and unknown
fixed effects `β`, and covariance `Cov y = Σₗ θₗVₗ` for known tables `Vₗ` and unknown
parameters `θ`. Only first and second moments; no distribution. Second moments are given
numbers here, as in the Core: `E[yₚy_q] = Cₚq + mₚm_q` is the definition (`EcovMean`).

* `quad Q y = Σₚq Qₚq yₚ y_q`, a quadratic form in the data; `EcovMean C m Q` its expectation
  for means `m` and covariance table `C`; `UnbiasedMean C X f θ`: `f` is such a form, with
  expectation `θ` for every `β`.
* **Henderson III / MINQUE** (`henderson_unbiased`): for invariant forms (`QₖX = 0`) and a
  nonsingular system `Hₖₗ = Σₚq (Qₖ)ₚq(Vₗ)ₚq`, `θ̂ = H⁻¹(quad Qₖ y)ₖ` is unbiased for every `θ`
  and `β`. MINQUE is the choice `Qₖ = RVₖR` (`Model.minque_unbiased`).
* **Only the span of the forms matters** (`henderson_recombine`): `Q'ₖ = Σₘ MₖₘQₘ` with `M`
  invertible gives the same `θ̂`, for every `y`.

`Model.henderson_unbiased` (the `J × T` table) is the case `n = J × T`.

* **The residual step** (`unbiasedMean_res`) and, on given observed periods `obs j`, the cohort
  means, `Qᵢⱼ` and `σ²ᵢⱼρᵢⱼ^` of eq. (39) for any table `[t = s]Nᵢⱼ/√(wᵢₜwⱼₛ) + Lᵢⱼ`
  (`qHat_unbiasedMean`, `sigRhoHat_unbiasedMean`): `Unequal` (`obs = Tⱼ`, `L = τ²δ`) and the
  crossed `Model` (`obs = T`, crossed `L`) take theirs as corollaries.
-/

open Finset Matrix

namespace Credibility.Core

variable {n B L : Type*} [Fintype n] [Fintype B] [Fintype L]

/-- The quadratic form `Σₚ,q Qₚq yₚ y_q` in the data `y`. -/
def quad (Q : n → n → ℝ) (y : n → ℝ) : ℝ := ∑ p, ∑ q, Q p q * y p * y q

/-- Expectation of the quadratic form `quad Q` for data with means `m` and covariance table
`C`: `Σₚ,q Qₚq (Cₚq + mₚm_q)`. -/
def EcovMean (C : n → n → ℝ) (m : n → ℝ) (Q : n → n → ℝ) : ℝ :=
  ∑ p, ∑ q, Q p q * (C p q + m p * m q)

/-- `f` is unbiased for `θ` under the covariance table `C` and the design `X`: a quadratic form
in the data whose expectation is `θ` whatever the fixed effects `β` (means `Xβ`). -/
def UnbiasedMean (C : n → n → ℝ) (X : Matrix n B ℝ) (f : (n → ℝ) → ℝ) (θ : ℝ) : Prop :=
  ∃ Q : n → n → ℝ, (∀ y, quad Q y = f y) ∧ ∀ β, EcovMean C (X *ᵥ β) Q = θ

/-- The expectation splits into the covariance part and the form at the means:
`Σₚ,q QₚqCₚq + quad Q m`. -/
lemma EcovMean_eq (C : n → n → ℝ) (m : n → ℝ) (Q : n → n → ℝ) :
    EcovMean C m Q = ∑ p, ∑ q, Q p q * C p q + quad Q m := by
  simp only [EcovMean, quad, mul_add, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

/-- `quad Q y = yᵀQy`. -/
lemma quad_eq_dotProduct (Q : Matrix n n ℝ) (y : n → ℝ) : quad Q y = y ⬝ᵥ (Q *ᵥ y) := by
  simp only [quad, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

/-- **Invariance**: a form with `QX = 0` vanishes at every mean `Xβ`. -/
lemma quad_design_eq_zero {X : Matrix n B ℝ} {Q : Matrix n n ℝ} (hQ : Q * X = 0) (β : B → ℝ) :
    quad Q (X *ᵥ β) = 0 := by
  rw [quad_eq_dotProduct, mulVec_mulVec, hQ, zero_mulVec, dotProduct_zero]

/-- A form is linear in its matrix: `quad (Σₖ cₖQₖ) = Σₖ cₖ quad Qₖ`. -/
lemma quad_sum (c : L → ℝ) (Q : L → Matrix n n ℝ) (y : n → ℝ) :
    quad (fun p q => ∑ k, c k * Q k p q) y = ∑ k, c k * quad (Q k) y := by
  simp only [quad, sum_mul, mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun k _ => by ring

/-- Regrouping `Σₚq (Σₖ cₖFₖ)ₚq (Σₘ bₘGₘ)ₚq` as `Σₖₘ cₖbₘ Σₚq (Fₖ)ₚq(Gₘ)ₚq`. -/
lemma sum_lin_mul_lin (c b : L → ℝ) (F V : L → Matrix n n ℝ) :
    ∑ p, ∑ q, (∑ k, c k * F k p q) * (∑ m, b m * V m p q)
      = ∑ k, ∑ m, c k * b m * ∑ p, ∑ q, F k p q * V m p q := by
  calc _ = ∑ p, ∑ q, ∑ k, ∑ m, c k * b m * (F k p q * V m p q) :=
        sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
          rw [sum_mul_sum]
          exact sum_congr rfl fun k _ => sum_congr rfl fun m _ => by ring
    _ = ∑ k, ∑ p, ∑ q, ∑ m, c k * b m * (F k p q * V m p q) :=
        (sum_congr rfl fun p _ => sum_comm).trans sum_comm
    _ = ∑ k, ∑ m, ∑ p, ∑ q, c k * b m * (F k p q * V m p q) :=
        sum_congr rfl fun k _ =>
          (sum_congr rfl fun p _ => sum_comm).trans sum_comm
    _ = _ := by simp only [mul_sum]

/-- A covariance table linear in parameters `θ`: `Σₗ θₗVₗ`. -/
def linCov (V : L → Matrix n n ℝ) (θ : L → ℝ) : n → n → ℝ :=
  fun p q => ∑ l, θ l * V l p q

/-- The Henderson III system for forms `Qₖ`: `Hₖₗ = Σₚq (Qₖ)ₚq(Vₗ)ₚq`, so that
`E quad Qₖ = (Hθ)ₖ` when the forms annihilate the design. -/
def hendersonMat (Q V : L → Matrix n n ℝ) : Matrix L L ℝ :=
  of fun k l => ∑ p, ∑ q, Q k p q * V l p q

variable [DecidableEq L]

/-- **Henderson III**: equate the forms to their expectations and solve,
`θ̂ = H⁻¹(quad Qₖ y)ₖ`. -/
noncomputable def henderson (Q V : L → Matrix n n ℝ) (y : n → ℝ) : L → ℝ :=
  (hendersonMat Q V)⁻¹ *ᵥ fun k => quad (Q k) y

/-- Forms recombined by a matrix `M`: `Q'ₖ = Σₘ Mₖₘ Qₘ`. -/
def recombine (M : Matrix L L ℝ) (Q : L → Matrix n n ℝ) : L → Matrix n n ℝ :=
  fun k => ∑ m, M k m • Q m

omit [DecidableEq L] in
lemma recombine_apply (M : Matrix L L ℝ) (Q : L → Matrix n n ℝ) (k : L) (p q : n) :
    recombine M Q k p q = ∑ m, M k m * Q m p q := by
  simp [recombine, Matrix.sum_apply]

omit [DecidableEq L] in
/-- Recombined forms `Q'ₖ = Σₘ Mₖₘ Qₘ` give the Henderson matrix `MH`. -/
lemma hendersonMat_recombine (M : Matrix L L ℝ) (Q V : L → Matrix n n ℝ) :
    hendersonMat (recombine M Q) V = M * hendersonMat Q V := by
  ext k l
  simp only [hendersonMat, of_apply, Matrix.mul_apply, recombine_apply, sum_mul, mul_sum]
  exact (sum_congr rfl fun p _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun m _ =>
    sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring))

omit [DecidableEq L] in
/-- Recombined forms give the recombined quadratic forms `M(yᵀQₖy)ₖ`. -/
lemma quad_recombine (M : Matrix L L ℝ) (Q : L → Matrix n n ℝ) (y : n → ℝ) :
    (fun k => quad (recombine M Q k) y) = M *ᵥ fun k => quad (Q k) y := by
  funext k
  rw [show recombine M Q k = fun p q => ∑ m, M k m * Q m p q from
    funext fun p => funext fun q => recombine_apply M Q k p q, quad_sum]
  rfl

/-- **Henderson III depends only on the span of its forms.** For any invertible `M`, the forms
`Q'ₖ = Σₘ Mₖₘ Qₘ` give the same estimator: `H' = MH` and `(yᵀQ'ₖy)ₖ = M(yᵀQₖy)ₖ`, so
`H'⁻¹(yᵀQ'ₖy)ₖ = H⁻¹M⁻¹M(yᵀQₖy)ₖ = H⁻¹(yᵀQₖy)ₖ`, for every `y`. So every moment of `θ̂`, and every
statement about it (unbiasedness, covariance, the plug-in's cross term), is the same for both
sets of forms. -/
theorem henderson_recombine {M : Matrix L L ℝ} (hM : IsUnit M.det) (Q V : L → Matrix n n ℝ) :
    henderson (recombine M Q) V = henderson Q V := by
  funext y
  rw [henderson, henderson, hendersonMat_recombine, quad_recombine, Matrix.mul_inv_rev,
    mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]

/-- **Henderson III is unbiased, for any data with `E y = Xβ` and `Cov y = Σₗ θₗVₗ`**
(Henderson 1953; Searle, Casella & McCulloch 1992, ch. 5): for invariant forms (`QₖX = 0`)
and a nonsingular system `H`, every `θ̂ₗ` is unbiased for `θₗ`, for every `θ` and every fixed
effect `β`. Only first and second moments are used; the estimator is a quadratic form and
need not be nonnegative. -/
theorem henderson_unbiased {Q V : L → Matrix n n ℝ} {X : Matrix n B ℝ}
    (hQ : ∀ k, Q k * X = 0) (hH : IsUnit (hendersonMat Q V).det) (θ : L → ℝ) (l : L) :
    UnbiasedMean (linCov V θ) X (fun y => henderson Q V y l) (θ l) := by
  set Hi := (hendersonMat Q V)⁻¹ with hHi
  refine ⟨fun p q => ∑ k, Hi l k * Q k p q, fun y => ?_, fun β => ?_⟩
  · rw [quad_sum]
    simp only [henderson, mulVec, dotProduct, ← hHi]
  · rw [EcovMean_eq, quad_sum]
    simp only [quad_design_eq_zero (hQ _), mul_zero, sum_const_zero, add_zero, linCov]
    rw [sum_lin_mul_lin]
    have h : ∑ k, ∑ m, Hi l k * θ m * ∑ p, ∑ q, Q k p q * V m p q
        = (Hi *ᵥ (hendersonMat Q V *ᵥ θ)) l := by
      simp only [mulVec, dotProduct, hendersonMat, of_apply]
      exact sum_congr rfl fun k _ => by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by ring
    rw [h, mulVec_mulVec, hHi, nonsing_inv_mul _ hH, one_mulVec]

/-! ### Unbiasedness: the general tools

Proved once here, for data indexed by any finite type `n`; the models use them at `n = J × T`
(`Expectation`: the thesis table, one mean `oneMean J T`). -/

/-- **For a symmetric table, the expectation depends only on the form, not on the matrix
representing it** (at any means `m`): two matrices with the same quadratic form differ by an
antisymmetric one, and `Cₚq + mₚm_q` is symmetric. -/
lemma EcovMean_congr {C : n → n → ℝ} (hC : ∀ p q, C q p = C p q) (m : n → ℝ)
    {Q Q' : n → n → ℝ} (h : ∀ y, quad Q y = quad Q' y) :
    EcovMean C m Q = EcovMean C m Q' := by
  classical
  set D : n → n → ℝ := fun p q => Q p q - Q' p q with hD
  have h0 : ∀ y, quad D y = 0 := fun y => by
    have := h y
    simp only [quad, hD, sub_mul, sum_sub_distrib] at *
    linarith
  -- Polarization: `D` is antisymmetric.
  have hanti : ∀ p q, D q p = -D p q := by
    intro p q
    have h1 := h0 (Pi.single p 1 + Pi.single q 1)
    have h2 := h0 (Pi.single p 1)
    have h3 := h0 (Pi.single q 1)
    simp only [quad, Pi.add_apply, Pi.single_apply, mul_add, sum_add_distrib, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at h1 h2 h3
    linarith
  have hE : EcovMean C m D = -EcovMean C m D := by
    conv_lhs => rw [EcovMean, sum_comm]
    simp only [EcovMean, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [hanti, hC]; ring
  have : EcovMean C m D = 0 := by linarith
  simp only [EcovMean, hD, sub_mul, sum_sub_distrib] at this
  simp only [EcovMean]; linarith

/-- The form at the means `Xβ` is `βᵀ(XᵀQX)β`. -/
lemma quad_mulVec (X : Matrix n B ℝ) (Q : n → n → ℝ) (β : B → ℝ) :
    quad Q (X *ᵥ β) = β ⬝ᵥ ((Xᵀ * Matrix.of Q * X) *ᵥ β) := by
  have h : ∀ y : n → ℝ, quad Q y = y ⬝ᵥ (Matrix.of Q *ᵥ y) := fun y => quad_eq_dotProduct Q y
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec β Xᵀ,
    Matrix.vecMul_transpose]

/-- Polarization: a quadratic form `βᵀAβ` vanishes for all `β` iff `A + Aᵀ = 0`. -/
lemma dotProduct_mulVec_self_eq_zero_iff [DecidableEq B] (A : Matrix B B ℝ) :
    (∀ β, β ⬝ᵥ (A *ᵥ β) = 0) ↔ A + Aᵀ = 0 := by
  constructor
  · intro h
    ext a b
    have h1 := h (Pi.single a 1 + Pi.single b 1)
    have h2 := h (Pi.single a 1)
    have h3 := h (Pi.single b 1)
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_single,
      single_dotProduct, MulOpposite.op_one, one_smul, Matrix.col_apply, one_mul]
      at h1 h2 h3
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply]
    linarith
  · intro h β
    have hA : Aᵀ = -A := eq_neg_of_add_eq_zero_right h
    have : β ⬝ᵥ (A *ᵥ β) = β ⬝ᵥ (Aᵀ *ᵥ β) := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    rw [hA, Matrix.neg_mulVec, dotProduct_neg] at this
    linarith

/-- **Unbiased for every `β` iff the form annihilates the design**: a quadratic form with
matrix `Q` has expectation `θ` for all means `Xβ` iff `Σₚ,q QₚqCₚq = θ` and
`Xᵀ(Q + Qᵀ)X = 0` (the form vanishes on the column space of `X`). -/
theorem ecovMean_eq_iff {C : n → n → ℝ} [DecidableEq B] (X : Matrix n B ℝ) (Q : n → n → ℝ)
    (θ : ℝ) :
    (∀ β, EcovMean C (X *ᵥ β) Q = θ) ↔
      ∑ p, ∑ q, Q p q * C p q = θ ∧ Xᵀ * (Matrix.of Q + (Matrix.of Q)ᵀ) * X = 0 := by
  have hA : Xᵀ * (Matrix.of Q + (Matrix.of Q)ᵀ) * X
      = Xᵀ * Matrix.of Q * X + (Xᵀ * Matrix.of Q * X)ᵀ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [hA, ← dotProduct_mulVec_self_eq_zero_iff]
  simp only [EcovMean_eq, quad_mulVec]
  constructor
  · intro h
    have h0 := h 0
    simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero] at h0
    exact ⟨h0, fun β => by have := h β; linarith⟩
  · rintro ⟨h0, h⟩ β
    rw [h β, add_zero, h0]

/-- For a symmetric table, an estimator has one expectation under a design: unbiasedness fixes
the value. -/
lemma UnbiasedMean.unique {C : n → n → ℝ} (hC : ∀ p q, C q p = C p q) {X : Matrix n B ℝ}
    {f : (n → ℝ) → ℝ} {θ θ' : ℝ} (h : UnbiasedMean C X f θ) (h' : UnbiasedMean C X f θ') :
    θ = θ' := by
  obtain ⟨Q, hQ, hE⟩ := h
  obtain ⟨Q', hQ', hE'⟩ := h'
  rw [← hE 0, ← hE' 0]
  exact EcovMean_congr hC _ fun y => (hQ y).trans (hQ' y).symm

/-- Unbiasedness is about the function and the value, not their presentation. -/
lemma UnbiasedMean.congr {C : n → n → ℝ} {X : Matrix n B ℝ} {f g : (n → ℝ) → ℝ} {θ θ' : ℝ}
    (h : UnbiasedMean C X f θ) (hf : ∀ y, f y = g y) (hθ : θ = θ') :
    UnbiasedMean C X g θ' := by
  obtain ⟨Q, hQ, hE⟩ := h
  exact ⟨Q, fun y => (hQ y).trans (hf y), fun β => (hE β).trans hθ⟩

/-- Linearity: sums. -/
lemma UnbiasedMean.add {C : n → n → ℝ} {X : Matrix n B ℝ} {f g : (n → ℝ) → ℝ} {θ φ : ℝ}
    (hf : UnbiasedMean C X f θ) (hg : UnbiasedMean C X g φ) :
    UnbiasedMean C X (fun y => f y + g y) (θ + φ) := by
  obtain ⟨Q, hQ, hE⟩ := hf
  obtain ⟨Q', hQ', hE'⟩ := hg
  refine ⟨fun p q => Q p q + Q' p q, fun y => ?_, fun β => ?_⟩
  · beta_reduce; rw [← hQ, ← hQ']; simp only [quad, add_mul, sum_add_distrib]
  · rw [← hE β, ← hE' β]; simp only [EcovMean, add_mul, sum_add_distrib]

/-- Linearity: scalar multiples. -/
lemma UnbiasedMean.const_mul {C : n → n → ℝ} {X : Matrix n B ℝ} {f : (n → ℝ) → ℝ} {θ : ℝ}
    (c : ℝ) (hf : UnbiasedMean C X f θ) : UnbiasedMean C X (fun y => c * f y) (c * θ) := by
  obtain ⟨Q, hQ, hE⟩ := hf
  refine ⟨fun p q => c * Q p q, fun y => ?_, fun β => ?_⟩
  · beta_reduce; rw [← hQ]; simp only [quad, mul_sum, mul_assoc]
  · rw [← hE β]; simp only [EcovMean, mul_sum, mul_assoc]

/-- Linearity: finite sums. -/
lemma UnbiasedMean.sum {C : n → n → ℝ} {X : Matrix n B ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → (n → ℝ) → ℝ} {θ : ι → ℝ} (hf : ∀ k ∈ s, UnbiasedMean C X (f k) (θ k)) :
    UnbiasedMean C X (fun y => ∑ k ∈ s, f k y) (∑ k ∈ s, θ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun y => by simp [quad], fun β => by simp [EcovMean]⟩
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (hf k (mem_insert_self k s)).add (ih fun k' hk' => hf k' (mem_insert_of_mem hk'))

/-- **Shared levels move the expectation by the form at the level patterns.** If `f` is unbiased
for `θ` under `C`, adding rank-one covariance terms `cₖ vₖₚ vₖq` (a level `cₖ` shared by the cells
where the pattern `vₖ` is nonzero) gives a table under which `f` is unbiased for
`θ + Σₖ cₖ f(vₖ)`: evaluate `f` on the noise-free patterns. A negative `cₖ` removes a level
already in `C`. -/
lemma UnbiasedMean.add_outer {C : n → n → ℝ} {X : Matrix n B ℝ} {f : (n → ℝ) → ℝ} {θ : ℝ}
    (h : UnbiasedMean C X f θ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → n → ℝ) :
    UnbiasedMean (fun p q => C p q + ∑ k ∈ s, c k * v k p * v k q) X f
      (θ + ∑ k ∈ s, c k * f (v k)) := by
  obtain ⟨Q, hQ, hE⟩ := h
  refine ⟨Q, hQ, fun β => ?_⟩
  have h1 : ∀ k, ∑ p, ∑ q, Q p q * (c k * v k p * v k q) = c k * f (v k) := fun k => by
    rw [← hQ, quad, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  have h2 : EcovMean (fun p q => C p q + ∑ k ∈ s, c k * v k p * v k q) (X *ᵥ β) Q
      = EcovMean C (X *ᵥ β) Q + ∑ k ∈ s, ∑ p, ∑ q, Q p q * (c k * v k p * v k q) := by
    have h3 : ∀ p q, Q p q * ((C p q + ∑ k ∈ s, c k * v k p * v k q) + (X *ᵥ β) p * (X *ᵥ β) q)
        = Q p q * (C p q + (X *ᵥ β) p * (X *ᵥ β) q)
          + ∑ k ∈ s, Q p q * (c k * v k p * v k q) := fun p q => by
      rw [← mul_sum]; ring
    simp only [EcovMean, h3, sum_add_distrib]
    congr 1
    calc ∑ p, ∑ q, ∑ k ∈ s, Q p q * (c k * v k p * v k q)
        = ∑ p, ∑ k ∈ s, ∑ q, Q p q * (c k * v k p * v k q) :=
          sum_congr rfl fun p _ => sum_comm
      _ = _ := sum_comm
  rw [h2, hE β]
  simp only [h1]

/-- **A smaller design**: unbiased for every `β` under `X` stays so under any design `X * E`
whose columns lie in the column space of `X`. -/
lemma UnbiasedMean.of_mul {C : n → n → ℝ} {B' : Type*} [Fintype B'] {X : Matrix n B ℝ}
    {f : (n → ℝ) → ℝ} {θ : ℝ} (h : UnbiasedMean C X f θ) (E : Matrix B B' ℝ) :
    UnbiasedMean C (X * E) f θ := by
  obtain ⟨Q, hQ, hE⟩ := h
  exact ⟨Q, hQ, fun β => by rw [← Matrix.mulVec_mulVec]; exact hE _⟩

/-- Pushing a matrix along an index map `φ : n' → n`: `Σₚ,q (Σ_{φp'=p, φq'=q} Q'ₚ'q') gₚq = Σₚ',q' Q'ₚ'q' g_{φp'}{φq'}`. -/
lemma sum_comap {n' : Type*} [Fintype n'] [DecidableEq n] (φ : n' → n) (Q' : n' → n' → ℝ) (g : n → n → ℝ) :
    ∑ p, ∑ q, (∑ p', ∑ q', if φ p' = p ∧ φ q' = q then Q' p' q' else 0) * g p q
      = ∑ p', ∑ q', Q' p' q' * g (φ p') (φ q') := by
  have h1 : ∀ p q, (∑ p', ∑ q', if φ p' = p ∧ φ q' = q then Q' p' q' else 0) * g p q
      = ∑ p', ∑ q', if φ p' = p ∧ φ q' = q then Q' p' q' * g p q else 0 := by
    intro p q
    rw [sum_mul]
    refine sum_congr rfl fun p' _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun q' _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  calc ∑ p, ∑ q, ∑ p', ∑ q', (if φ p' = p ∧ φ q' = q then Q' p' q' * g p q else 0)
      = ∑ p, ∑ p', ∑ q, ∑ q', (if φ p' = p ∧ φ q' = q then Q' p' q' * g p q else 0) :=
        sum_congr rfl fun p _ => sum_comm
    _ = ∑ p', ∑ p, ∑ q, ∑ q', (if φ p' = p ∧ φ q' = q then Q' p' q' * g p q else 0) := sum_comm
    _ = ∑ p', ∑ p, ∑ q', ∑ q, (if φ p' = p ∧ φ q' = q then Q' p' q' * g p q else 0) :=
        sum_congr rfl fun p' _ => sum_congr rfl fun p _ => sum_comm
    _ = ∑ p', ∑ q', ∑ p, ∑ q, (if φ p' = p ∧ φ q' = q then Q' p' q' * g p q else 0) :=
        sum_congr rfl fun p' _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun p' _ => sum_congr rfl fun q' _ => ?_
        simp [ite_and]


/-- **A sub-index**: data on a part of the index. If `f` is unbiased for `θ` on the sub-index
`n'` (reached by `φ : n' → n`) with the covariance table and design restricted to it, then
`y ↦ f (y ∘ φ)` is unbiased for `θ` on `n`. -/
lemma UnbiasedMean.comap {n' : Type*} [Fintype n'] [DecidableEq n] {C : n → n → ℝ} {X : Matrix n B ℝ} {C' : n' → n' → ℝ}
    {f : (n' → ℝ) → ℝ} {θ : ℝ} (φ : n' → n)
    (h : UnbiasedMean C' (X.submatrix φ id) f θ) (hC : ∀ p q, C (φ p) (φ q) = C' p q) :
    UnbiasedMean C X (fun y => f (fun p => y (φ p))) θ := by
  obtain ⟨Q', hQ', hE'⟩ := h
  refine ⟨fun p q => ∑ p', ∑ q', if φ p' = p ∧ φ q' = q then Q' p' q' else 0, fun y => ?_,
    fun β => ?_⟩
  · beta_reduce
    rw [← hQ']
    simp only [quad, mul_assoc]
    exact sum_comap φ Q' (fun p q => y p * y q)
  · rw [← hE' β]
    simp only [EcovMean]
    rw [sum_comap φ Q' (fun p q => C p q + (X *ᵥ β) p * (X *ᵥ β) q)]
    refine sum_congr rfl fun p' _ => sum_congr rfl fun q' _ => ?_
    rw [hC]
    rfl

/-- **The product of two linear forms, the first annihilating the design** (`Xᵀℓ = 0`, so the
fixed effects drop out), has expectation `cov(ℓᵀy, mᵀy)` for every `β`. -/
lemma unbiasedMean_mul (C : n → n → ℝ) (X : Matrix n B ℝ) (ℓ m : n → ℝ) (hℓ : Xᵀ *ᵥ ℓ = 0) :
    UnbiasedMean C X (fun y => (∑ p, ℓ p * y p) * (∑ q, m q * y q))
      (∑ p, ∑ q, ℓ p * m q * C p q) := by
  refine ⟨fun p q => ℓ p * m q, fun y => ?_, fun β => ?_⟩
  · simp only [quad, sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  · have h0 : ∑ p, ℓ p * (X *ᵥ β) p = 0 := by
      have : ℓ ⬝ᵥ (X *ᵥ β) = (Xᵀ *ᵥ ℓ) ⬝ᵥ β := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hℓ, zero_dotProduct] at this
      exact this
    have h1 : ∑ p, ∑ q, ℓ p * m q * ((X *ᵥ β) p * (X *ᵥ β) q) = 0 := by
      have : ∀ p q, ℓ p * m q * ((X *ᵥ β) p * (X *ᵥ β) q)
          = (ℓ p * (X *ᵥ β) p) * (m q * (X *ᵥ β) q) := fun p q => by ring
      simp_rw [this, ← mul_sum, ← sum_mul, h0, zero_mul]
    simp only [EcovMean, mul_add, sum_add_distrib, h1, add_zero]

omit [Fintype B] in
/-- **Cells with the same design row differ by a form that annihilates the design**:
`Xᵀ(e_a − e_{a'}) = 0` when `X a = X a'`. -/
lemma mulVec_single_sub_single [DecidableEq n] (X : Matrix n B ℝ) {a a' : n} (h : X a = X a') :
    Xᵀ *ᵥ (Pi.single a 1 - Pi.single a' 1 : n → ℝ) = 0 := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_single, sub_eq_zero]
  funext b
  simp [h]

/-- The covariance `Σₚ,q ℓₚ m_q Cₚq` of the linear forms `ℓᵀy` and `mᵀy` under the table `C`. -/
def bil (C : n → n → ℝ) (ℓ m : n → ℝ) : ℝ := ∑ p, ∑ q, ℓ p * m q * C p q

/-- Differences in both arguments expand to four terms. -/
lemma bil_sub_sub (C : n → n → ℝ) (a b c d : n → ℝ) :
    bil C (a - b) (c - d) = bil C a c - bil C a d - bil C b c + bil C b d := by
  simp only [bil, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]
  ring

/-- The covariance of two single cells is the table entry. -/
lemma bil_single [DecidableEq n] (C : n → n → ℝ) (a b : n) :
    bil C (Pi.single a 1) (Pi.single b 1) = C a b := by
  simp [bil, Pi.single_apply]

/-- **Weighted sum of squares, pairwise**: for weights `vₜ` with `Σₜ vₜ = V ≠ 0` and
`ā = Σₜ (vₜ/V) aₜ`, `Σₜ vₜ(aₜ − ā)(bₜ − b̄) = (1/2V) Σₜ Σₛ vₜvₛ(aₜ − aₛ)(bₜ − bₛ)`. -/
lemma sum_mul_sub_mean_eq {ι : Type*} [Fintype ι] (v : ι → ℝ) (V : ℝ) (hV : ∑ t, v t = V)
    (hV0 : V ≠ 0) (a b : ι → ℝ) :
    ∑ t, v t * ((a t - ∑ s, v s / V * a s) * (b t - ∑ s, v s / V * b s))
      = (1 / (2 * V)) * ∑ t, ∑ s, v t * v s * ((a t - a s) * (b t - b s)) := by
  have hA : ∑ s, v s / V * a s = (∑ s, v s * a s) / V := by
    rw [sum_div]; exact sum_congr rfl fun s _ => by ring
  have hB : ∑ s, v s / V * b s = (∑ s, v s * b s) / V := by
    rw [sum_div]; exact sum_congr rfl fun s _ => by ring
  rw [hA, hB]
  set Sa := ∑ s, v s * a s
  set Sb := ∑ s, v s * b s
  set Sab := ∑ s, v s * (a s * b s)
  have e1 : ∑ t, v t * ((a t - Sa / V) * (b t - Sb / V))
      = Sab - Sa / V * Sb - Sb / V * Sa + Sa / V * (Sb / V) * V := by
    have : ∀ t, v t * ((a t - Sa / V) * (b t - Sb / V))
        = v t * (a t * b t) - Sb / V * (v t * a t) - Sa / V * (v t * b t)
          + Sa / V * (Sb / V) * v t := fun t => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hV, Sa, Sb, Sab]
    ring
  have e2 : ∑ t, ∑ s, v t * v s * ((a t - a s) * (b t - b s))
      = 2 * V * Sab - 2 * Sa * Sb := by
    have : ∀ t s, v t * v s * ((a t - a s) * (b t - b s))
        = (v t * (a t * b t)) * v s - (v t * a t) * (v s * b s) - (v t * b t) * (v s * a s)
          + v t * (v s * (a s * b s)) := fun t s => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hV]
    ring
  rw [e1, e2]
  field_simp
  ring

/-- **Weighted spread of linear estimates sharing one estimand** (Bühlmann–Straub's sums of
squares at table level). Linear forms `ℓₜᵀy`, `ℓ'ₜᵀy` (`t` in a finite index) whose design images
agree, `Xᵀ(ℓₜ − ℓₛ) = 0` (each is unbiased for the same thing), and weights `vₜ`, `Σ vₜ = V ≠ 0`:
`Σₜ vₜ(ℓₜᵀy − ℓ̄ᵀy)(ℓ'ₜᵀy − ℓ̄'ᵀy)` is unbiased, for every `β`, for
`(1/2V) Σₜ Σₛ vₜvₛ cov(ℓₜ − ℓₛ, ℓ'ₜ − ℓ'ₛ)`: only differences of estimates enter, so the common
estimand cancels. The within-cohort sums of squares and the spread of cohort means are this. -/
theorem unbiasedMean_weighted_spread {ι : Type*} [Fintype ι] (C : n → n → ℝ) (X : Matrix n B ℝ)
    (v : ι → ℝ) (V : ℝ) (hV : ∑ t, v t = V) (hV0 : V ≠ 0) (ℓ ℓ' : ι → n → ℝ)
    (hℓ : ∀ t s, Xᵀ *ᵥ (ℓ t - ℓ s) = 0) :
    UnbiasedMean C X
      (fun y => ∑ t, v t * (((∑ x, ℓ t x * y x) - ∑ s, v s / V * ∑ x, ℓ s x * y x) *
        ((∑ x, ℓ' t x * y x) - ∑ s, v s / V * ∑ x, ℓ' s x * y x)))
      ((1 / (2 * V)) * ∑ t, ∑ s, v t * v s * bil C (ℓ t - ℓ s) (ℓ' t - ℓ' s)) := by
  have h : ∀ t s, UnbiasedMean C X (fun y => ((∑ x, ℓ t x * y x) - ∑ x, ℓ s x * y x) *
      ((∑ x, ℓ' t x * y x) - ∑ x, ℓ' s x * y x)) (bil C (ℓ t - ℓ s) (ℓ' t - ℓ' s)) :=
    fun t s => (unbiasedMean_mul C X (ℓ t - ℓ s) (ℓ' t - ℓ' s) (hℓ t s)).congr
      (fun y => by simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]) rfl
  have hs := (UnbiasedMean.sum univ fun t _ => UnbiasedMean.sum univ fun s _ =>
    (h t s).const_mul (v t * v s)).const_mul (1 / (2 * V))
  refine hs.congr (fun y => ?_) rfl
  rw [sum_mul_sub_mean_eq v V hV hV0 (fun t => ∑ x, ℓ t x * y x) (fun t => ∑ x, ℓ' t x * y x)]

/-- `EcovMean` is the actual expectation: for random variables `Zₚ` and a quadratic form
reading only cells in `S`, if on `S` the `Zₚ` are square integrable with means `mₚ` and
`cov(Zₚ, Z_q) = C p q`, then `E[Σₚ,q Qₚq Zₚ Z_q] = EcovMean C m Q`. No distribution is
assumed, and nothing about cells outside `S`. -/
theorem integral_quad_of_mean {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (Z : n → Ω → ℝ) (C : n → n → ℝ)
    (m : n → ℝ) (Q : n → n → ℝ) (S : n → Prop)
    (hQ : ∀ p q, Q p q ≠ 0 → S p ∧ S q) (hZ : ∀ p, S p → MeasureTheory.MemLp (Z p) 2 P)
    (hm : ∀ p, S p → ∫ ω, Z p ω ∂P = m p)
    (hc : ∀ p q, S p → S q → ProbabilityTheory.covariance (Z p) (Z q) P = C p q) :
    ∫ ω, quad Q (fun p => Z p ω) ∂P = EcovMean C m Q := by
  -- Each term is `0` or a product of two square-integrable cells,
  -- with `E[ZₚZ_q] = cov(Zₚ, Z_q) + mₚm_q`.
  have hI : ∀ p q : n, MeasureTheory.Integrable (fun ω => Q p q * (Z p ω * Z q ω)) P := by
    intro p q
    by_cases h : Q p q = 0
    · simp [h]
    obtain ⟨hp, hq⟩ := hQ p q h
    exact ((hZ p hp).integrable_mul (hZ q hq)).const_mul _
  have hE : ∀ p q : n,
      ∫ ω, Q p q * (Z p ω * Z q ω) ∂P = Q p q * (C p q + m p * m q) := by
    intro p q
    by_cases h : Q p q = 0
    · simp [h]
    obtain ⟨hp, hq⟩ := hQ p q h
    have hcov := ProbabilityTheory.covariance_eq_sub (hZ p hp) (hZ q hq)
    rw [hc p q hp hq, hm p hp, hm q hq] at hcov
    rw [MeasureTheory.integral_const_mul, hcov]
    simp only [Pi.mul_def]
    ring
  simp only [quad, EcovMean, mul_assoc]
  rw [MeasureTheory.integral_finsetSum _ fun p _ =>
    MeasureTheory.integrable_finsetSum _ fun q _ => hI p q]
  refine sum_congr rfl fun p _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun q _ => hI p q]
  exact sum_congr rfl fun q _ => hE p q

/-- **Unbiased is about the true expectation**: if `f` is unbiased for `θ` under `C` and `X`,
then for any square-integrable random cells with means `Xβ` and covariances `C`,
`E f(Z) = θ`. No distribution is assumed. -/
theorem UnbiasedMean.integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {C : n → n → ℝ} {X : Matrix n B ℝ}
    {f : (n → ℝ) → ℝ} {θ : ℝ} (h : UnbiasedMean C X f θ) (Z : n → Ω → ℝ) (β : B → ℝ)
    (hZ : ∀ p, MeasureTheory.MemLp (Z p) 2 P) (hm : ∀ p, ∫ ω, Z p ω ∂P = (X *ᵥ β) p)
    (hc : ∀ p q, ProbabilityTheory.covariance (Z p) (Z q) P = C p q) :
    ∫ ω, f (fun p => Z p ω) ∂P = θ := by
  obtain ⟨Q, hQ, hE⟩ := h
  simp_rw [← hQ]
  rw [integral_quad_of_mean Z C _ Q (fun _ => True) (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun p _ => hZ p) (fun p _ => hm p) (fun p q _ _ => hc p q)]
  exact hE β

/-- **An unbiased form vanishes on the design**: `f(Xβ) = 0` for every `β` (its expectation at
means `Xβ` is `θ` for every `β`, and at `β = 0` too, so the part `quad Q (Xβ)` is zero). -/
lemma UnbiasedMean.apply_mulVec_eq_zero {C : n → n → ℝ} {X : Matrix n B ℝ} {f : (n → ℝ) → ℝ}
    {θ : ℝ} (h : UnbiasedMean C X f θ) (β : B → ℝ) : f (X *ᵥ β) = 0 := by
  obtain ⟨Q, hQ, hE⟩ := h
  have h0 := hE 0
  have hβ := hE β
  rw [EcovMean_eq] at h0 hβ
  simp only [Matrix.mulVec_zero, quad, Pi.zero_apply, mul_zero, sum_const_zero, add_zero] at h0
  rw [← hQ]
  unfold quad at hβ ⊢
  linarith

/-- **Misspecified means**: an unbiased form `f` (for `θ` under `C` and `X`) applied to random
cells with covariances `C` and *any* means `μ`, not necessarily of the form `Xβ`, has expectation
`θ + f(μ)`. Distribution-free. `integral_eq` is the case `μ = Xβ` (`apply_mulVec_eq_zero`). -/
theorem UnbiasedMean.integral_eq_add {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {C : n → n → ℝ}
    {X : Matrix n B ℝ} {f : (n → ℝ) → ℝ} {θ : ℝ} (h : UnbiasedMean C X f θ) (Z : n → Ω → ℝ)
    (μ : n → ℝ) (hZ : ∀ p, MeasureTheory.MemLp (Z p) 2 P) (hm : ∀ p, ∫ ω, Z p ω ∂P = μ p)
    (hc : ∀ p q, ProbabilityTheory.covariance (Z p) (Z q) P = C p q) :
    ∫ ω, f (fun p => Z p ω) ∂P = θ + f μ := by
  obtain ⟨Q, hQ, hE⟩ := h
  simp_rw [← hQ]
  rw [integral_quad_of_mean Z C μ Q (fun _ => True) (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun p _ => hZ p) (fun p _ => hm p) (fun p q _ _ => hc p q), EcovMean_eq]
  have h0 := hE 0
  rw [EcovMean_eq] at h0
  simp only [Matrix.mulVec_zero, quad, Pi.zero_apply, mul_zero, sum_const_zero, add_zero] at h0
  rw [h0]

/-! ### Cohort forms: linear forms on one cohort of `J × T`-indexed data

A residual of a cohort mean, or a cohort mean itself, reads only the cells of one cohort `i`:
`X ↦ Σₛ c(s) X(i, s)`. The product of two such forms, summed against a covariance table,
collapses to the two cohorts (`sum_cohort_pair`). Third instance (`Shock`, `CrossedEstimation`,
`UnequalEstimation`), so proved once here. -/

section CohortForm

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T]

/-- The linear form `X ↦ Σₛ c(s) X(i, s)` on one cohort, as coefficients on all cells. -/
def cohortForm (i : J) (c : T → ℝ) : J × T → ℝ := fun p => if p.1 = i then c p.2 else 0

lemma sum_cohortForm_mul (i : J) (c : T → ℝ) (X : J × T → ℝ) :
    ∑ p, cohortForm i c p * X p = ∑ s, c s * X (i, s) := by
  rw [Fintype.sum_prod_type, sum_eq_single i (fun k _ hk => by simp [cohortForm, hk]) (by simp)]
  simp [cohortForm]

lemma sum_cohortForm (i : J) (c : T → ℝ) : ∑ p, cohortForm i c p = ∑ s, c s := by
  simpa using sum_cohortForm_mul i c (fun _ => 1)

/-- Two cohort forms against a table `F`: the double sum collapses to the two cohorts. -/
lemma sum_cohort_pair (i j : J) (c d : T → ℝ) (F : J × T → J × T → ℝ) :
    ∑ p, ∑ q, cohortForm i c p * cohortForm j d q * F p q
      = ∑ s, ∑ u, c s * d u * F (i, s) (j, u) := by
  rw [Fintype.sum_prod_type, sum_eq_single i (fun k _ hk => by simp [cohortForm, hk]) (by simp)]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, sum_eq_single j (fun l _ hl => by simp [cohortForm, hl]) (by simp)]
  simp [cohortForm]

end CohortForm

end Credibility.Core

namespace Credibility

/-- The design of one common mean: one column of ones, `E X = (μ, …, μ)`. -/
def oneMean (J T : Type*) : Matrix (J × T) Unit ℝ := Matrix.of fun _ _ => 1

lemma oneMean_mulVec_eq_zero {J T : Type*} [Fintype J] [Fintype T] (ℓ : J × T → ℝ) :
    (oneMean J T)ᵀ *ᵥ ℓ = 0 ↔ ∑ p, ℓ p = 0 := by
  simp only [oneMean, funext_iff, mulVec, dotProduct, transpose_apply, of_apply, one_mul,
    Pi.zero_apply, forall_const]

end Credibility

namespace Credibility.Core

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

/-- **The residual-product step** (`Shock`, `CrossedEstimation`, `UnequalEstimation`). For a
table of the shape `C((i,t),(j,s)) = [t = s]·n(i, j, t) + L(i, j)` (period-wise noise plus a
level part constant in time) and two cohort forms `Σₛ cₛX(i,s)`, `Σₛ dₛX(j,s)`, the first with
coefficients summing to zero, the product is unbiased for `Σₛ cₛdₛ n(i, j, s)` under one common
mean: the mean and the level part `L` drop out, only the same-period noise remains. -/
theorem unbiasedMean_res {C : J × T → J × T → ℝ} (n : J → J → T → ℝ) (L : J → J → ℝ)
    (hC : ∀ p q, C p q = (if p.2 = q.2 then n p.1 q.1 p.2 else 0) + L p.1 q.1)
    {i j : J} {c d : T → ℝ} (hc : ∑ s, c s = 0) :
    UnbiasedMean C (oneMean J T) (fun X => (∑ s, c s * X (i, s)) * ∑ s, d s * X (j, s))
      (∑ s, c s * d s * n i j s) := by
  refine (unbiasedMean_mul C (oneMean J T) (cohortForm i c) (cohortForm j d)
    ((oneMean_mulVec_eq_zero _).2 (by rw [sum_cohortForm, hc]))).congr
    (fun X => by rw [sum_cohortForm_mul, sum_cohortForm_mul]) ?_
  rw [sum_cohort_pair]
  simp only [hC, mul_add, sum_add_distrib]
  have hL : ∑ s, ∑ u, c s * d u * L i j = 0 := by
    simp only [mul_assoc, ← mul_sum, ← sum_mul, hc, zero_mul]
  rw [hL, add_zero]
  refine sum_congr rfl fun s _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

section ObservedSets

/-! ### The residual step on observed sets

The estimators of eq. (39), for volumes `w` and observed periods `obs j ⊆ T` (`Unequal`: `Tⱼ`;
`Model` and the crossed table: `obs j = T`), each defined once: `Unequal.*` and `Model.*` are
abbreviations at `obs = M.obs` and `obs = univ` (`Model.sigRhoHat_eq` is eq. (39) as printed, with
`T - 2`). The residual step on any table of the shape of `unbiasedMean_res` with
`n(i, j, s) = Nᵢⱼ/√(wᵢₛwⱼₛ)` and any level part `L`: `Unequal` and `Model` (`CrossedEstimation`)
take their versions as corollaries. -/

variable (obs : J → Finset T) (w : J → T → ℝ)

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- `wⱼ* = Σ_{t∈Tⱼ} wⱼₜ`. -/
def wtot (j : J) : ℝ := ∑ t ∈ obs j, w j t

omit [Fintype J] [DecidableEq J] in
/-- `Sᵢⱼ = Σ_{t∈Tᵢ∩Tⱼ} √(wᵢₜwⱼₜ)`. -/
noncomputable def sqrtSum (i j : J) : ℝ := ∑ t ∈ obs i ∩ obs j, √(w i t * w j t)

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- `μ̂ⱼ = Σ_{t∈Tⱼ} (wⱼₜ/wⱼ*) μⱼₜ`. -/
noncomputable def muHat (X : J × T → ℝ) (j : J) : ℝ :=
  ∑ t ∈ obs j, w j t / wtot obs w j * X (j, t)

omit [Fintype J] [DecidableEq J] in
/-- The weight of period `s` in `μ̂ᵢ`: `wᵢₛ/wᵢ*` on `Tᵢ`, `0` outside. -/
noncomputable def aw (i : J) (s : T) : ℝ := if s ∈ obs i then w i s / wtot obs w i else 0

omit [Fintype J] [DecidableEq J] in
/-- The coefficients of the residual `X(i,t) - μ̂ᵢ`: `δₛₜ - aᵢₛ`. -/
noncomputable def cRes (i : J) (t s : T) : ℝ := (if s = t then 1 else 0) - aw obs w i s

omit [Fintype J] [DecidableEq J] in
/-- The per-pair count `nᵢⱼ = |Tᵢⱼ| - Σ_{Tᵢⱼ} wᵢₜ/wᵢ* - Σ_{Tᵢⱼ} wⱼₜ/wⱼ*`. -/
noncomputable def count (i j : J) : ℝ :=
  (#(obs i ∩ obs j) : ℝ) - (∑ t ∈ obs i ∩ obs j, w i t) / wtot obs w i
    - (∑ t ∈ obs i ∩ obs j, w j t) / wtot obs w j

omit [Fintype J] [DecidableEq J] in
/-- The denominator `Sᵢⱼ + nᵢⱼ wᵢ*wⱼ*/Sᵢⱼ` of the `σ²ᵢⱼρᵢⱼ` estimator. -/
noncomputable def den (i j : J) : ℝ :=
  sqrtSum obs w i j + count obs w i j * wtot obs w i * wtot obs w j / sqrtSum obs w i j

omit [Fintype J] [DecidableEq J] in
/-- `Qᵢⱼ = Σ_{t∈Tᵢⱼ} √(wᵢₜwⱼₜ)(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)`. -/
noncomputable def qHat (X : J × T → ℝ) (i j : J) : ℝ :=
  ∑ t ∈ obs i ∩ obs j, √(w i t * w j t) * (X (i, t) - muHat obs w X i) * (X (j, t) - muHat obs w X j)

omit [Fintype J] [DecidableEq J] in
/-- `σ²ᵢⱼρᵢⱼ^ = Qᵢⱼ / (Sᵢⱼ + nᵢⱼ wᵢ*wⱼ*/Sᵢⱼ)`. -/
noncomputable def sigRhoHat (X : J × T → ℝ) (i j : J) : ℝ := qHat obs w X i j / den obs w i j

omit [DecidableEq J] [DecidableEq T] in
/-- `w** = Σⱼ wⱼ*`. -/
def wall : ℝ := ∑ j, wtot obs w j

omit [DecidableEq T] in
/-- `ĉⱼ = Σᵢ (δᵢⱼ - wᵢ*/w**) σ²ᵢⱼρᵢⱼ^`, eq. (39). -/
noncomputable def cHat (X : J × T → ℝ) (j : J) : ℝ :=
  ∑ i, ((if i = j then 1 else 0) - wtot obs w i / wall obs w) * sigRhoHat obs w X i j

omit [DecidableEq T] in
/-- The estimator of `τ²`, eq. (39). -/
noncomputable def tauHat (X : J × T → ℝ) : ℝ :=
  (∑ j, wtot obs w j * ((muHat obs w X j - ∑ i, wtot obs w i / wall obs w * muHat obs w X i) ^ 2
      - cHat obs w X j))
    / (wall obs w - ∑ i, wtot obs w i ^ 2 / wall obs w)

omit [DecidableEq T] in
/-- `K̂ᵢⱼ = σ²ᵢⱼρᵢⱼ^ + τ̂²δᵢⱼ`, last line of eq. (39). -/
noncomputable def KHat (X : J × T → ℝ) (i j : J) : ℝ :=
  sigRhoHat obs w X i j + tauHat obs w X * (if i = j then 1 else 0)

omit [DecidableEq T] in
/-- PLAN G1, one common covariance: `ĉ`, the average of `σ²ᵢⱼρᵢⱼ^` over the pairs `i ≠ j`. -/
noncomputable def commonCovHat (X : J × T → ℝ) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag, sigRhoHat obs w X p.1 p.2) / #(univ : Finset J).offDiag

omit [DecidableEq T] in
/-- PLAN G1, one common correlation: the pooled
`ρ̂ = Σ_{i≠j} Qᵢⱼ / Σ_{i≠j} σᵢσⱼ(nᵢⱼ + Sᵢⱼ²/(wᵢ*wⱼ*))` with given base standard deviations `σⱼ`
(the app plugs in `σ̃ⱼ`). Summing over `i < j` gives the same ratio, both sums being symmetric. -/
noncomputable def rhoPooled (sig : J → ℝ) (X : J × T → ℝ) : ℝ :=
  (∑ p ∈ (univ : Finset J).offDiag, qHat obs w X p.1 p.2)
    / ∑ p ∈ (univ : Finset J).offDiag, sig p.1 * sig p.2
        * (count obs w p.1 p.2 + sqrtSum obs w p.1 p.2 ^ 2 / (wtot obs w p.1 * wtot obs w p.2))

omit [DecidableEq T] in
/-- PLAN G1: the table with every off-diagonal entry replaced by the common `ĉ`. -/
noncomputable def sigCommon (X : J × T → ℝ) (i j : J) : ℝ :=
  if i = j then sigRhoHat obs w X j j else commonCovHat obs w X

omit [DecidableEq T] in
/-- PLAN G1: `ĉⱼ` of eq. (39) on the common-covariance table `sigCommon`. -/
noncomputable def cHatCommon (X : J × T → ℝ) (j : J) : ℝ :=
  ∑ i, ((if i = j then 1 else 0) - wtot obs w i / wall obs w) * sigCommon obs w X i j

omit [DecidableEq T] in
/-- PLAN G1: `τ̂²` of eq. (39) on the common-covariance table `sigCommon`. -/
noncomputable def tauHatCommon (X : J × T → ℝ) : ℝ :=
  (∑ j, wtot obs w j * ((muHat obs w X j - ∑ i, wtot obs w i / wall obs w * muHat obs w X i) ^ 2
      - cHatCommon obs w X j))
    / (wall obs w - ∑ i, wtot obs w i ^ 2 / wall obs w)

omit [Fintype J] [DecidableEq J] in
lemma muHat_eq_aw (X : J × T → ℝ) (i : J) : muHat obs w X i = ∑ s, aw obs w i s * X (i, s) := by
  simp only [muHat, aw, ite_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

/-! #### Every period observed (`obs = univ`)

The full table `J × T` is the case `obs j = univ`; its estimators are these with `fun _ => univ`
(`Model.wtot`, `muHat`, `sqrtSum`, `qHat`, `aw`, `cRes` are abbreviations). The lemmas below put the
sums over `univ` into their plain form. -/

omit [Fintype J] [DecidableEq J] in
@[simp] lemma sqrtSum_univ (i j : J) :
    sqrtSum (fun _ => univ) w i j = ∑ t, √(w i t * w j t) := by
  simp only [sqrtSum, inter_self]

omit [Fintype J] [DecidableEq J] in
@[simp] lemma qHat_univ (X : J × T → ℝ) (i j : J) :
    qHat (fun _ => univ) w X i j
      = ∑ t, √(w i t * w j t) * (X (i, t) - muHat (fun _ => univ) w X i)
          * (X (j, t) - muHat (fun _ => univ) w X j) := by
  simp only [qHat, inter_self]

omit [Fintype J] [DecidableEq J] in
@[simp] lemma aw_univ (i : J) (s : T) :
    aw (fun _ => univ) w i s = w i s / wtot (fun _ => univ) w i := by
  simp only [aw, mem_univ, ite_true]

omit [Fintype J] [DecidableEq J] in
@[simp] lemma cRes_univ (i : J) (t s : T) :
    cRes (fun _ => univ) w i t s = (if s = t then 1 else 0) - w i s / wtot (fun _ => univ) w i := by
  simp only [cRes, aw_univ]

omit [Fintype J] [DecidableEq J] in
/-- With every period observed the per-pair count is `T - 2`. -/
lemma count_univ {i j : J} (hi : wtot (fun _ => univ) w i ≠ 0) (hj : wtot (fun _ => univ) w j ≠ 0) :
    count (fun _ => univ) w i j = (Fintype.card T : ℝ) - 2 := by
  simp only [count, inter_self, card_univ]
  rw [show (∑ t, w i t) / wtot (fun _ => univ) w i = 1 from div_self hi,
    show (∑ t, w j t) / wtot (fun _ => univ) w j = 1 from div_self hj]
  ring

omit [Fintype J] [DecidableEq J] in
/-- The weights `aᵢₛ` sum to one. -/
lemma sum_aw {i : J} (hi : wtot obs w i ≠ 0) : ∑ s, aw obs w i s = 1 := by
  simp only [aw]
  rw [sum_ite_mem, univ_inter, ← sum_div]
  exact div_self hi

omit [Fintype J] [DecidableEq J] in
/-- `Σₛ aᵢₛaⱼₛ/√(wᵢₛwⱼₛ) = Sᵢⱼ/(wᵢ*wⱼ*)`: the noise factor of `cov(μ̂ᵢ, μ̂ⱼ)`. -/
lemma sum_aw_mul_aw (hw : ∀ j t, 0 < w j t) (i j : J) :
    ∑ s, aw obs w i s * aw obs w j s / √(w i s * w j s)
      = sqrtSum obs w i j / (wtot obs w i * wtot obs w j) := by
  have key : ∀ s, aw obs w i s * aw obs w j s / √(w i s * w j s)
      = if s ∈ obs i ∩ obs j then √(w i s * w j s) / (wtot obs w i * wtot obs w j) else 0 :=
    fun s => by
    by_cases hs : s ∈ obs i ∩ obs j
    · simp only [hs, ↓reduceIte]
      have h1 := (mem_inter.mp hs).1
      have h2 := (mem_inter.mp hs).2
      have hr : 0 < √(w i s * w j s) := Real.sqrt_pos.mpr (mul_pos (hw i s) (hw j s))
      have hr2 : √(w i s * w j s) ^ 2 = w i s * w j s := Real.sq_sqrt (mul_pos (hw i s) (hw j s)).le
      simp only [aw, h1, h2, ↓reduceIte]
      field_simp
      rw [hr2]
    · simp only [hs, ↓reduceIte]
      rcases not_and_or.mp (fun h => hs (mem_inter.mpr h)) with h | h <;> simp [aw, h]
  simp only [key]
  rw [sum_ite_mem, univ_inter, ← sum_div]
  rfl

omit [Fintype J] [DecidableEq J] in
/-- The residual coefficients sum to zero, so the levels and the mean drop out. -/
lemma sum_cRes {i : J} (hi : wtot obs w i ≠ 0) (t : T) : ∑ s, cRes obs w i t s = 0 := by
  simp only [cRes, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_aw obs w hi, sub_self]

lemma sum_cohortForm_cRes (i : J) (t : T) (X : J × T → ℝ) :
    ∑ p, cohortForm i (cRes obs w i t) p * X p = X (i, t) - muHat obs w X i := by
  rw [sum_cohortForm_mul, muHat_eq_aw]
  simp only [cRes, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ite_true]

omit [Fintype J] [DecidableEq J] in
/-- The noise factor of `E[(μᵢₜ - μ̂ᵢ)(μⱼₜ - μ̂ⱼ)]` in closed form, for a shared period `t`. -/
lemma sum_cRes_mul (hw : ∀ j t, 0 < w j t) (i j : J) {t : T} (ht : t ∈ obs i ∩ obs j) :
    ∑ s, cRes obs w i t s * cRes obs w j t s / √(w i s * w j s)
      = (1 - w i t / wtot obs w i - w j t / wtot obs w j) / √(w i t * w j t)
        + sqrtSum obs w i j / (wtot obs w i * wtot obs w j) := by
  have hit : aw obs w i t = w i t / wtot obs w i := by simp [aw, (mem_inter.mp ht).1]
  have hjt : aw obs w j t = w j t / wtot obs w j := by simp [aw, (mem_inter.mp ht).2]
  have key : ∀ s, cRes obs w i t s * cRes obs w j t s / √(w i s * w j s)
      = (if s = t then (1 - aw obs w i t - aw obs w j t) / √(w i t * w j t) else 0)
        + aw obs w i s * aw obs w j s / √(w i s * w j s) := fun s => by
    by_cases hst : s = t
    · subst hst
      simp only [cRes, ↓reduceIte]
      ring
    · simp only [cRes, hst, ↓reduceIte]
      ring
  simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [sum_aw_mul_aw obs w hw, hit, hjt]

/-- **`Qᵢⱼ` on observed sets**, for any table `C = [t = s]Nᵢⱼ/√(wᵢₜwⱼₛ) + Lᵢⱼ`:
`E Qᵢⱼ = Nᵢⱼ(nᵢⱼ + Sᵢⱼ²/(wᵢ*wⱼ*))`; the level part and the mean cancel inside each cohort. -/
theorem qHat_unbiasedMean (hw : ∀ j t, 0 < w j t) {C : J × T → J × T → ℝ} (N : Matrix J J ℝ)
    (L : J → J → ℝ)
    (hC : ∀ p q, C p q = (if p.2 = q.2 then N p.1 q.1 / √(w p.1 p.2 * w q.1 q.2) else 0)
      + L p.1 q.1) (i j : J) :
    UnbiasedMean C (oneMean J T) (fun X => qHat obs w X i j)
      (N i j * (count obs w i j + sqrtSum obs w i j ^ 2 / (wtot obs w i * wtot obs w j))) := by
  have hpos : ∀ k, ∀ t ∈ obs k, wtot obs w k ≠ 0 := fun k t ht =>
    (sum_pos (fun s _ => hw k s) ⟨t, ht⟩).ne'
  refine (UnbiasedMean.sum (obs i ∩ obs j) fun t ht =>
    ((unbiasedMean_res (C := C) (i := i) (j := j) (d := cRes obs w j t) (fun i j s => N i j / √(w i s * w j s)) L
      (fun p q => by rw [hC]; by_cases h : p.2 = q.2 <;> simp [h]) (sum_cRes obs w (hpos i t (mem_inter.mp ht).1) t)).const_mul √(w i t * w j t))).congr
    (fun X => ?_) ?_
  · simp only [qHat, ← sum_cohortForm_cRes obs w _ _ X, sum_cohortForm_mul]
    exact sum_congr rfl fun t _ => by ring
  have hS : ∀ t ∈ obs i ∩ obs j, √(w i t * w j t) * ∑ s, cRes obs w i t s * cRes obs w j t s
        * (N i j / √(w i s * w j s))
      = N i j * ((1 - w i t / wtot obs w i - w j t / wtot obs w j)
          + √(w i t * w j t) * (sqrtSum obs w i j / (wtot obs w i * wtot obs w j))) :=
    fun t ht => by
    have hr : √(w i t * w j t) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (hw i t) (hw j t))).ne'
    have e : ∑ s, cRes obs w i t s * cRes obs w j t s * (N i j / √(w i s * w j s))
        = N i j * ∑ s, cRes obs w i t s * cRes obs w j t s / √(w i s * w j s) := by
      rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
    rw [e, sum_cRes_mul obs w hw i j ht]
    field_simp
  rw [sum_congr rfl hS, ← mul_sum, sum_add_distrib, ← sum_mul]
  congr 1
  simp only [count, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div]
  rw [show ∑ t ∈ obs i ∩ obs j, √(w i t * w j t) = sqrtSum obs w i j from rfl]
  ring

/-- **`σ²ᵢⱼρᵢⱼ^` on observed sets**, for any table `C = [t = s]Nᵢⱼ/√(wᵢₜwⱼₛ) + Lᵢⱼ`: unbiased for
`(Sᵢⱼ/(wᵢ*wⱼ*)) Nᵢⱼ`, the covariance of the noise of `μ̂ᵢ, μ̂ⱼ`. Needs the denominator nonzero
when `Tᵢⱼ ≠ ∅`. -/
theorem sigRhoHat_unbiasedMean (hw : ∀ j t, 0 < w j t) {C : J × T → J × T → ℝ}
    (N : Matrix J J ℝ) (L : J → J → ℝ)
    (hC : ∀ p q, C p q = (if p.2 = q.2 then N p.1 q.1 / √(w p.1 p.2 * w q.1 q.2) else 0)
      + L p.1 q.1) (i j : J) (hden : (obs i ∩ obs j).Nonempty → den obs w i j ≠ 0) :
    UnbiasedMean C (oneMean J T) (fun X => sigRhoHat obs w X i j)
      (sqrtSum obs w i j / (wtot obs w i * wtot obs w j) * N i j) := by
  refine ((qHat_unbiasedMean obs w hw N L hC i j).const_mul (den obs w i j)⁻¹).congr
    (fun X => by rw [sigRhoHat, div_eq_inv_mul]) ?_
  rcases (obs i ∩ obs j).eq_empty_or_nonempty with hO | hO
  · simp [count, sqrtSum, hO]
  obtain ⟨t, ht⟩ := hO
  have hden' := hden ⟨t, ht⟩
  have hWi : wtot obs w i ≠ 0 := (sum_pos (fun s _ => hw i s) ⟨t, (mem_inter.mp ht).1⟩).ne'
  have hWj : wtot obs w j ≠ 0 := (sum_pos (fun s _ => hw j s) ⟨t, (mem_inter.mp ht).2⟩).ne'
  have hS : sqrtSum obs w i j ≠ 0 :=
    (sum_pos (fun t _ => Real.sqrt_pos.mpr (mul_pos (hw i t) (hw j t))) ⟨t, ht⟩).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hden']
  simp only [den]
  field_simp
  ring

end ObservedSets

end Credibility.Core
