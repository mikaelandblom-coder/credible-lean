import Credibility.Model
import Credibility.CoreHenderson

/-!
# Expectation of quadratic estimators (thesis §2.8)

Second moments are given numbers, as elsewhere. The estimators of §2.8 are
quadratic forms in the data, so for data with mean `μ` and covariance table
`C` their expectation is a finite sum (`Ecov`): `E[Xₚ X_q] = C p q + μ²` is our
*definition* of the second moment. `UnbiasedCov C f θ` says that `f` is such a
form with expectation `θ` for every `μ`. Everything here is proved once for a
symmetric table `C`: the expectation depends only on the function, not on the
matrix chosen for it (`Ecov_congr`), so an estimator has one expectation
(`UnbiasedCov.unique`), and unbiasedness is linear.

With fixed effects the mean is `Dβ` for a design `D` (`EcovMean`, `UnbiasedMean`): a form is
unbiased for every `β` iff it vanishes on the column space of `D` (`ecovMean_eq_iff`). The
one-mean case is the design with one column of ones (`unbiasedCov_iff_unbiasedMean`), so the
linearity of `UnbiasedCov` is a corollary. `UnbiasedMean` is the Core's `Core.UnbiasedMean`
(`CoreHenderson`, any index type) for data indexed by `J × T` (`unbiasedMean_iff_core`), and
the tools below (`ecovMean_eq_iff`, linearity, `unique`, `unbiasedMean_mul`, the integral
lemmas) are one-line uses of their Core versions (`notes/unification.md` §3 U1).
`oneMean` (the design of one column of ones) lives at the end of this file: `Shock` and
`CrossedEstimation` state their estimators as `Core.UnbiasedMean … (oneMean J T)`.

The thesis is `C = obsCov`, eq. (16) (`Model.E`, `Model.Unbiased`); the
hierarchical bridges (`Hierarchical.lean`) use other tables. `Moments.lean`
shows that `Model.E` is the actual expectation for any random variables with
the moments of eq. (15) (`Noise.integral_quad`), a case of
`integral_quad_of_cov` below.

Data are indexed by `p = (j, t) : J × T`. Used by `Estimation.lean`,
`UnequalEstimation.lean` and `Hierarchical.lean`.
-/

open Finset Matrix

namespace Credibility.Model

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

/-! ### Expectation for a covariance table -/

/-- The quadratic form `Σₚ,q Qₚq Xₚ Xq` in the data `X`. -/
def quad (Q : J × T → J × T → ℝ) (X : J × T → ℝ) : ℝ := ∑ p, ∑ q, Q p q * X p * X q

/-- Expectation of the quadratic form `quad Q` for data with mean `μ` and
covariance table `C`: `Σₚ,q Qₚq (Cₚq + μ²)`. -/
def Ecov (C : J × T → J × T → ℝ) (μ : ℝ) (Q : J × T → J × T → ℝ) : ℝ :=
  ∑ p, ∑ q, Q p q * (C p q + μ ^ 2)

/-- `f` is unbiased for `θ` under the covariance table `C`: a quadratic form in
the data whose expectation is `θ` whatever the mean `μ`. -/
def UnbiasedCov (C : J × T → J × T → ℝ) (f : (J × T → ℝ) → ℝ) (θ : ℝ) : Prop :=
  ∃ Q : J × T → J × T → ℝ, (∀ X, quad Q X = f X) ∧ ∀ μ, Ecov C μ Q = θ

variable {C : J × T → J × T → ℝ}

omit [DecidableEq J] [DecidableEq T] in
/-- For a symmetric table, the expectation depends only on the estimator, not
on the matrix representing it. -/
lemma Ecov_congr (hC : ∀ p q, C q p = C p q) (μ : ℝ) {Q Q' : J × T → J × T → ℝ}
    (h : ∀ X, quad Q X = quad Q' X) : Ecov C μ Q = Ecov C μ Q' := by
  simpa only [Ecov, Core.EcovMean, sq] using Core.EcovMean_congr hC (fun _ => μ) h

omit [DecidableEq J] [DecidableEq T] in
/-- The product of two linear forms, the first with coefficients summing to `0`
(so the mean `μ` drops out), has expectation `cov(ℓᵀX, mᵀX)`. -/
lemma unbiasedCov_mul (C : J × T → J × T → ℝ) (ℓ m : J × T → ℝ) (hℓ : ∑ p, ℓ p = 0) :
    UnbiasedCov C (fun X => (∑ p, ℓ p * X p) * (∑ q, m q * X q))
      (∑ p, ∑ q, ℓ p * m q * C p q) := by
  refine ⟨fun p q => ℓ p * m q, fun X => ?_, fun μ => ?_⟩
  · simp only [quad, sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  · have h0 : ∑ p, ∑ q, ℓ p * m q * μ ^ 2 = 0 := by
      simp_rw [mul_assoc, ← mul_sum, ← sum_mul, hℓ, zero_mul]
    simp only [Ecov, mul_add, sum_add_distrib, h0, add_zero]

/-! ### Means from a design: `E X = Dβ`

The mean need not be one number `μ`: with fixed effects (a cohort mean, a season) it is
`E X = Dβ` for a design `D` and unknown `β`. Then `E[XₚX_q] = Cₚq + mₚm_q` with `m = Dβ`
(`EcovMean`), and an estimator is unbiased if this holds for every `β` (`UnbiasedMean`).
The one-mean case `UnbiasedCov` is the design with one column of ones
(`unbiasedCov_iff_unbiasedMean`). -/

section Design

variable {B : Type*} [Fintype B]

omit [DecidableEq J] [DecidableEq T] in
/-- Expectation of the quadratic form `quad Q` for data with means `m` and covariance table
`C`: `Σₚ,q Qₚq (Cₚq + mₚm_q)`. -/
def EcovMean (C : J × T → J × T → ℝ) (m : J × T → ℝ) (Q : J × T → J × T → ℝ) : ℝ :=
  ∑ p, ∑ q, Q p q * (C p q + m p * m q)

omit [DecidableEq J] [DecidableEq T] in
/-- `f` is unbiased for `θ` under the table `C` and the design `D`: a quadratic form in the
data whose expectation is `θ` whatever the fixed effects `β` (means `Dβ`). -/
def UnbiasedMean (C : J × T → J × T → ℝ) (D : Matrix (J × T) B ℝ) (f : (J × T → ℝ) → ℝ)
    (θ : ℝ) : Prop :=
  ∃ Q : J × T → J × T → ℝ, (∀ X, quad Q X = f X) ∧ ∀ β, EcovMean C (D *ᵥ β) Q = θ

omit [DecidableEq J] [DecidableEq T] in
/-- The expectation splits into the covariance part and the form at the means:
`Σₚ,q QₚqCₚq + quad Q m`. -/
lemma EcovMean_eq (m : J × T → ℝ) (Q : J × T → J × T → ℝ) :
    EcovMean C m Q = ∑ p, ∑ q, Q p q * C p q + quad Q m :=
  Core.EcovMean_eq C m Q

omit [DecidableEq J] [DecidableEq T] in
/-- **The table's unbiasedness is the Core's** (`Core.UnbiasedMean`, data indexed by
`n = J × T`): the same definition. -/
theorem unbiasedMean_iff_core {D : Matrix (J × T) B ℝ} {f : (J × T → ℝ) → ℝ} {θ : ℝ} :
    UnbiasedMean C D f θ ↔ Core.UnbiasedMean C D f θ :=
  Iff.rfl

omit [DecidableEq J] [DecidableEq T] in
/-- One mean `μ` is the constant mean vector. -/
lemma Ecov_eq_EcovMean (μ : ℝ) (Q : J × T → J × T → ℝ) :
    Ecov C μ Q = EcovMean C (fun _ => μ) Q := by
  simp only [Ecov, EcovMean, sq]

omit [DecidableEq J] [DecidableEq T] in
/-- The form at the means `Dβ` is `βᵀ(DᵀQD)β`. -/
lemma quad_mulVec (D : Matrix (J × T) B ℝ) (Q : J × T → J × T → ℝ) (β : B → ℝ) :
    quad Q (D *ᵥ β) = β ⬝ᵥ ((Dᵀ * Matrix.of Q * D) *ᵥ β) :=
  Core.quad_mulVec D Q β

omit [Fintype B] in
/-- Polarization: a quadratic form `βᵀAβ` vanishes for all `β` iff `A + Aᵀ = 0`. -/
lemma dotProduct_mulVec_self_eq_zero_iff [Fintype B] [DecidableEq B] (A : Matrix B B ℝ) :
    (∀ β, β ⬝ᵥ (A *ᵥ β) = 0) ↔ A + Aᵀ = 0 :=
  Core.dotProduct_mulVec_self_eq_zero_iff A

omit [DecidableEq J] [DecidableEq T] in
/-- **Unbiased for every `β` iff the form annihilates the design**: a quadratic form with
matrix `Q` has expectation `θ` for all means `Dβ` iff `Σₚ,q QₚqCₚq = θ` and
`Dᵀ(Q + Qᵀ)D = 0` (the form vanishes on the column space of `D`). -/
theorem ecovMean_eq_iff [DecidableEq B] (D : Matrix (J × T) B ℝ) (Q : J × T → J × T → ℝ)
    (θ : ℝ) :
    (∀ β, EcovMean C (D *ᵥ β) Q = θ) ↔
      ∑ p, ∑ q, Q p q * C p q = θ ∧ Dᵀ * (Matrix.of Q + (Matrix.of Q)ᵀ) * D = 0 :=
  Core.ecovMean_eq_iff D Q θ

omit [DecidableEq J] [DecidableEq T] in
/-- **The one-mean case**: `UnbiasedCov` is `UnbiasedMean` for the design with one column of
ones. -/
theorem unbiasedCov_iff_unbiasedMean {f : (J × T → ℝ) → ℝ} {θ : ℝ} :
    UnbiasedCov C f θ ↔ UnbiasedMean C (Matrix.of fun _ (_ : Unit) => (1 : ℝ)) f θ := by
  have h : ∀ (μ : ℝ) Q, Ecov C μ Q
      = EcovMean C ((Matrix.of fun _ (_ : Unit) => (1 : ℝ)) *ᵥ fun _ => μ) Q := by
    intro μ Q
    rw [Ecov_eq_EcovMean]
    congr 1
    funext p
    simp [Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨Q, hQ, hE⟩
    refine ⟨Q, hQ, fun β => ?_⟩
    have hβ : β = fun _ => β () := funext fun u => rfl
    rw [hβ, ← h]; exact hE _
  · rintro ⟨Q, hQ, hE⟩
    exact ⟨Q, hQ, fun μ => by rw [h]; exact hE _⟩

omit [DecidableEq J] [DecidableEq T] in
/-- For a symmetric table, an estimator has one expectation under a design too. -/
lemma UnbiasedMean.unique (hC : ∀ p q, C q p = C p q) {D : Matrix (J × T) B ℝ}
    {f : (J × T → ℝ) → ℝ} {θ θ' : ℝ} (h : UnbiasedMean C D f θ)
    (h' : UnbiasedMean C D f θ') : θ = θ' :=
  Core.UnbiasedMean.unique hC h h'

omit [DecidableEq J] [DecidableEq T] in
/-- Unbiasedness is about the function and the value, not their presentation. -/
lemma UnbiasedMean.congr {D : Matrix (J × T) B ℝ} {f g : (J × T → ℝ) → ℝ} {θ θ' : ℝ}
    (h : UnbiasedMean C D f θ) (hf : ∀ X, f X = g X) (hθ : θ = θ') :
    UnbiasedMean C D g θ' :=
  Core.UnbiasedMean.congr h hf hθ

omit [DecidableEq J] [DecidableEq T] in
/-- Linearity: sums. -/
lemma UnbiasedMean.add {D : Matrix (J × T) B ℝ} {f g : (J × T → ℝ) → ℝ} {θ φ : ℝ}
    (hf : UnbiasedMean C D f θ) (hg : UnbiasedMean C D g φ) :
    UnbiasedMean C D (fun X => f X + g X) (θ + φ) :=
  Core.UnbiasedMean.add hf hg

omit [DecidableEq J] [DecidableEq T] in
/-- Linearity: scalar multiples. -/
lemma UnbiasedMean.const_mul {D : Matrix (J × T) B ℝ} {f : (J × T → ℝ) → ℝ} {θ : ℝ} (c : ℝ)
    (hf : UnbiasedMean C D f θ) : UnbiasedMean C D (fun X => c * f X) (c * θ) :=
  Core.UnbiasedMean.const_mul c hf

omit [DecidableEq J] [DecidableEq T] in
/-- Linearity: finite sums. -/
lemma UnbiasedMean.sum {ι : Type*} (s : Finset ι) {D : Matrix (J × T) B ℝ}
    {f : ι → (J × T → ℝ) → ℝ} {θ : ι → ℝ} (hf : ∀ k ∈ s, UnbiasedMean C D (f k) (θ k)) :
    UnbiasedMean C D (fun X => ∑ k ∈ s, f k X) (∑ k ∈ s, θ k) :=
  Core.UnbiasedMean.sum s hf

omit [DecidableEq J] [DecidableEq T] in
/-- **The product of two linear forms, the first annihilating the design** (`Dᵀℓ = 0`, so the
fixed effects drop out), has expectation `cov(ℓᵀX, mᵀX)` for every `β`. -/
lemma unbiasedMean_mul (C : J × T → J × T → ℝ) (D : Matrix (J × T) B ℝ) (ℓ m : J × T → ℝ)
    (hℓ : Dᵀ *ᵥ ℓ = 0) :
    UnbiasedMean C D (fun X => (∑ p, ℓ p * X p) * (∑ q, m q * X q))
      (∑ p, ∑ q, ℓ p * m q * C p q) :=
  Core.unbiasedMean_mul C D ℓ m hℓ

omit [DecidableEq J] [DecidableEq T] in
/-- **Differences of cells with the same design row annihilate the design**: if
`Dₚ = D_{p'}` and `D_q = D_{q'}`, then `(Xₚ - X_{p'})(X_q - X_{q'})` is unbiased for
`Cₚq - C_{pq'} - C_{p'q} + C_{p'q'}` whatever `β`. -/
theorem unbiasedMean_diff_mul [DecidableEq (J × T)] (C : J × T → J × T → ℝ)
    (D : Matrix (J × T) B ℝ) {p p' q q' : J × T} (hp : D p = D p') :
    UnbiasedMean C D (fun X => (X p - X p') * (X q - X q'))
      (C p q - C p q' - C p' q + C p' q') := by
  have hℓ : Dᵀ *ᵥ (Pi.single p 1 - Pi.single p' 1 : J × T → ℝ) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_single, sub_eq_zero]
    funext b
    simp [hp]
  refine (unbiasedMean_mul C D _ (Pi.single q 1 - Pi.single q' 1) hℓ).congr
    (fun X => ?_) ?_
  · simp [Pi.single_apply, sub_mul]
  · simp [Pi.single_apply, sub_mul, mul_sub]
    ring

omit [DecidableEq J] [DecidableEq T] in
/-- `EcovMean` is the actual expectation: for random variables `Zₚ` and a quadratic form
reading only cells in `S`, if on `S` the `Zₚ` are square integrable with means `mₚ` and
`cov(Zₚ, Z_q) = C p q`, then `E[Σₚ,q Qₚq Zₚ Z_q] = EcovMean C m Q`. No distribution is
assumed, and nothing about cells outside `S`. -/
theorem integral_quad_of_mean {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (Z : J × T → Ω → ℝ) (C : J × T → J × T → ℝ)
    (m : J × T → ℝ) (Q : J × T → J × T → ℝ) (S : J × T → Prop)
    (hQ : ∀ p q, Q p q ≠ 0 → S p ∧ S q) (hZ : ∀ p, S p → MeasureTheory.MemLp (Z p) 2 P)
    (hm : ∀ p, S p → ∫ ω, Z p ω ∂P = m p)
    (hc : ∀ p q, S p → S q → ProbabilityTheory.covariance (Z p) (Z q) P = C p q) :
    ∫ ω, quad Q (fun p => Z p ω) ∂P = EcovMean C m Q :=
  Core.integral_quad_of_mean Z C m Q S hQ hZ hm hc

omit [DecidableEq J] [DecidableEq T] in
/-- `Ecov` is the actual expectation: for random variables `Zₚ` and a quadratic
form reading only cells in `S` (`Qₚq ≠ 0` only if `p, q ∈ S`), if on `S` the
`Zₚ` are square integrable with mean `μ` and `cov(Zₚ, Z_q) = C p q`, then
`E[Σₚ,q Qₚq Zₚ Z_q] = Ecov C μ Q`. No distribution is assumed, and nothing
about cells outside `S`. -/
theorem integral_quad_of_cov {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] (Z : J × T → Ω → ℝ) (C : J × T → J × T → ℝ) (μ : ℝ)
    (Q : J × T → J × T → ℝ) (S : J × T → Prop) (hQ : ∀ p q, Q p q ≠ 0 → S p ∧ S q)
    (hZ : ∀ p, S p → MeasureTheory.MemLp (Z p) 2 P) (hm : ∀ p, S p → ∫ ω, Z p ω ∂P = μ)
    (hc : ∀ p q, S p → S q → ProbabilityTheory.covariance (Z p) (Z q) P = C p q) :
    ∫ ω, quad Q (fun p => Z p ω) ∂P = Ecov C μ Q := by
  rw [Ecov_eq_EcovMean]
  exact integral_quad_of_mean Z C _ Q S hQ hZ hm hc

omit [DecidableEq J] [DecidableEq T] in
/-- **A smaller design**: unbiased for every `β` under `D` stays so under any design `DE`
whose columns lie in the column space of `D` (e.g. a common season from a per-cohort one). -/
lemma UnbiasedMean.of_mul {B' : Type*} [Fintype B'] {D : Matrix (J × T) B ℝ}
    {f : (J × T → ℝ) → ℝ} {θ : ℝ} (h : UnbiasedMean C D f θ) (E : Matrix B B' ℝ) :
    UnbiasedMean C (D * E) f θ :=
  Core.UnbiasedMean.of_mul h E

omit [DecidableEq J] [DecidableEq T] in
/-- **Unbiased is about the true expectation**: if `f` is unbiased for `θ` under `C` and `D`,
then for any square-integrable random cells with means `Dβ` and covariances `C`,
`E f(Z) = θ`. No distribution is assumed. -/
theorem UnbiasedMean.integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {D : Matrix (J × T) B ℝ} {f : (J × T → ℝ) → ℝ}
    {θ : ℝ} (h : UnbiasedMean C D f θ) (Z : J × T → Ω → ℝ) (β : B → ℝ)
    (hZ : ∀ p, MeasureTheory.MemLp (Z p) 2 P) (hm : ∀ p, ∫ ω, Z p ω ∂P = (D *ᵥ β) p)
    (hc : ∀ p q, ProbabilityTheory.covariance (Z p) (Z q) P = C p q) :
    ∫ ω, f (fun p => Z p ω) ∂P = θ :=
  Core.UnbiasedMean.integral_eq h Z β hZ hm hc

end Design

/-! ### The one-mean case as corollaries -/

omit [DecidableEq J] [DecidableEq T] in
/-- An estimator has one expectation: for a symmetric table, unbiasedness fixes the value. -/
lemma UnbiasedCov.unique (hC : ∀ p q, C q p = C p q) {f : (J × T → ℝ) → ℝ} {θ θ' : ℝ}
    (h : UnbiasedCov C f θ) (h' : UnbiasedCov C f θ') : θ = θ' :=
  UnbiasedMean.unique hC (unbiasedCov_iff_unbiasedMean.1 h) (unbiasedCov_iff_unbiasedMean.1 h')

omit [DecidableEq J] [DecidableEq T] in
/-- Unbiasedness is about the function and the value, not their presentation. -/
lemma UnbiasedCov.congr {f g : (J × T → ℝ) → ℝ} {θ θ' : ℝ} (h : UnbiasedCov C f θ)
    (hf : ∀ X, f X = g X) (hθ : θ = θ') : UnbiasedCov C g θ' :=
  unbiasedCov_iff_unbiasedMean.2 ((unbiasedCov_iff_unbiasedMean.1 h).congr hf hθ)

omit [DecidableEq J] [DecidableEq T] in
/-- Linearity: sums. -/
lemma UnbiasedCov.add {f g : (J × T → ℝ) → ℝ} {θ φ : ℝ} (hf : UnbiasedCov C f θ)
    (hg : UnbiasedCov C g φ) : UnbiasedCov C (fun X => f X + g X) (θ + φ) :=
  unbiasedCov_iff_unbiasedMean.2
    ((unbiasedCov_iff_unbiasedMean.1 hf).add (unbiasedCov_iff_unbiasedMean.1 hg))

omit [DecidableEq J] [DecidableEq T] in
/-- Linearity: scalar multiples. -/
lemma UnbiasedCov.const_mul {f : (J × T → ℝ) → ℝ} {θ : ℝ} (c : ℝ) (hf : UnbiasedCov C f θ) :
    UnbiasedCov C (fun X => c * f X) (c * θ) :=
  unbiasedCov_iff_unbiasedMean.2 ((unbiasedCov_iff_unbiasedMean.1 hf).const_mul c)

omit [DecidableEq J] [DecidableEq T] in
/-- Linearity: finite sums. -/
lemma UnbiasedCov.sum {ι : Type*} (s : Finset ι) {f : ι → (J × T → ℝ) → ℝ} {θ : ι → ℝ}
    (hf : ∀ k ∈ s, UnbiasedCov C (f k) (θ k)) :
    UnbiasedCov C (fun X => ∑ k ∈ s, f k X) (∑ k ∈ s, θ k) :=
  unbiasedCov_iff_unbiasedMean.2
    (UnbiasedMean.sum s fun k hk => unbiasedCov_iff_unbiasedMean.1 (hf k hk))


/-! ### The thesis: `C = obsCov` -/

variable (M : Model J T)

/-- The covariance table of the data, eq. (16), indexed by cells `p = (j, t)`. -/
def cov (p q : J × T) : ℝ := M.obsCov p.1 q.1 p.2 q.2

omit [Fintype J] [Fintype T] in
lemma cov_symm (p q : J × T) : M.cov q p = M.cov p q := by
  simp only [cov, obsCov, M.ρ_symm q.1 p.1, eq_comm (a := q.2), eq_comm (a := q.1)]
  ring

/-- Second moment `E[μᵢₜ μⱼₛ] = cov(μᵢₜ, μⱼₛ) + μ²`, eq. (16) plus the mean `μ`. -/
def mom2 (μ : ℝ) (p q : J × T) : ℝ := M.obsCov p.1 q.1 p.2 q.2 + μ ^ 2

/-- Expectation of the quadratic form `quad Q`. -/
def E (μ : ℝ) (Q : J × T → J × T → ℝ) : ℝ := Ecov M.cov μ Q

lemma E_eq_sum_mom2 (μ : ℝ) (Q : J × T → J × T → ℝ) :
    M.E μ Q = ∑ p, ∑ q, Q p q * M.mom2 μ p q := rfl

/-- The expectation depends only on the estimator, not on the matrix representing it. -/
lemma E_congr (μ : ℝ) {Q Q' : J × T → J × T → ℝ} (h : ∀ X, quad Q X = quad Q' X) :
    M.E μ Q = M.E μ Q' :=
  Ecov_congr M.cov_symm μ h

/-- `f` is unbiased for `θ`: a quadratic form in the data whose expectation is
`θ` whatever the mean `μ`. -/
def Unbiased (f : (J × T → ℝ) → ℝ) (θ : ℝ) : Prop := UnbiasedCov M.cov f θ

/-- The product of two linear forms, the first with coefficients summing to `0`
(so the mean `μ` drops out), has expectation `cov(ℓᵀX, mᵀX)`. -/
lemma unbiased_mul (ℓ m : J × T → ℝ) (hℓ : ∑ p, ℓ p = 0) :
    M.Unbiased (fun X => (∑ p, ℓ p * X p) * (∑ q, m q * X q))
      (∑ p, ∑ q, ℓ p * m q * M.obsCov p.1 q.1 p.2 q.2) :=
  unbiasedCov_mul M.cov ℓ m hℓ

end Credibility.Model

namespace Credibility

/-- The design of one common mean: one column of ones, `E X = (μ, …, μ)`. -/
def oneMean (J T : Type*) : Matrix (J × T) Unit ℝ := Matrix.of fun _ _ => 1

lemma oneMean_mulVec_eq_zero {J T : Type*} [Fintype J] [Fintype T] (ℓ : J × T → ℝ) :
    (oneMean J T)ᵀ *ᵥ ℓ = 0 ↔ ∑ p, ℓ p = 0 := by
  simp only [oneMean, funext_iff, mulVec, dotProduct, transpose_apply, of_apply, one_mul,
    Pi.zero_apply, forall_const]

end Credibility
