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

`Model.henderson_unbiased` (the `J × T` table) is the case `n = J × T`.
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

end Credibility.Core
