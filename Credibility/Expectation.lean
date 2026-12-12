import Credibility.Model
import Credibility.CoreHenderson

/-!
# Expectation of quadratic estimators (thesis §2.8)

Second moments are given numbers, as elsewhere. The estimators of §2.8 are
quadratic forms in the data, so for data with mean `μ` and covariance table
`C` their expectation is a finite sum (`Ecov`): `E[Xₚ X_q] = C p q + μ²` is our
*definition* of the second moment. The expectation depends only on the function, not on the
matrix chosen for it (`Ecov_congr`).

Unbiasedness is the Core's `Core.UnbiasedMean` (`CoreHenderson`, any index type, any design),
used for data indexed by `J × T`: with one mean it is the design `oneMean J T`, and the
tools (`unique`, `congr`, linearity, `unbiasedMean_mul`, `integral_eq`) are the Core ones
(`notes/unification.md` §3 U1, §5 U1c). Here: the thesis table `C = obsCov`, eq. (16)
(`Model.E`, `Model.Unbiased`); the hierarchical bridges (`Hierarchical.lean`) use other
tables. `Moments.lean` shows that `Model.E` is the actual expectation for any random
variables with the moments of eq. (15) (`Noise.integral_quad`), a case of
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

variable {C : J × T → J × T → ℝ}

omit [DecidableEq J] [DecidableEq T] in
/-- For a symmetric table, the expectation depends only on the estimator, not
on the matrix representing it. -/
lemma Ecov_congr (hC : ∀ p q, C q p = C p q) (μ : ℝ) {Q Q' : J × T → J × T → ℝ}
    (h : ∀ X, quad Q X = quad Q' X) : Ecov C μ Q = Ecov C μ Q' := by
  simpa only [Ecov, Core.EcovMean, sq] using Core.EcovMean_congr hC (fun _ => μ) h

omit [DecidableEq J] [DecidableEq T] in
/-- One mean `μ` is the design `oneMean J T` at `β = μ`: `Ecov` is `Core.EcovMean` there. -/
lemma Ecov_eq_EcovMean (C : J × T → J × T → ℝ) (μ : ℝ) (Q : J × T → J × T → ℝ) :
    Ecov C μ Q = Core.EcovMean C (oneMean J T *ᵥ fun _ : Unit => μ) Q := by
  have : oneMean J T *ᵥ (fun _ : Unit => μ) = fun _ => μ := by
    funext p; simp [oneMean, Matrix.mulVec, dotProduct]
  rw [this]; simp only [Ecov, Core.EcovMean, sq]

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
  have h := Core.integral_quad_of_mean Z C (fun _ => μ) Q S hQ hZ hm hc
  have e : Ecov C μ Q = Core.EcovMean C (fun _ => μ) Q := by simp only [Ecov, Core.EcovMean, sq]
  rw [e]
  exact h

omit [DecidableEq J] [DecidableEq T] in
/-- **Differences of cells with the same design row annihilate the design**: if
`Dₚ = D_{p'}` and `D_q = D_{q'}`, then `(Xₚ - X_{p'})(X_q - X_{q'})` is unbiased for
`Cₚq - C_{pq'} - C_{p'q} + C_{p'q'}` whatever `β`. -/
theorem unbiasedMean_diff_mul {B : Type*} [Fintype B] [DecidableEq (J × T)]
    (C : J × T → J × T → ℝ) (D : Matrix (J × T) B ℝ) {p p' q q' : J × T} (hp : D p = D p') :
    Core.UnbiasedMean C D (fun X => (X p - X p') * (X q - X q'))
      (C p q - C p q' - C p' q + C p' q') := by
  have hℓ : Dᵀ *ᵥ (Pi.single p 1 - Pi.single p' 1 : J × T → ℝ) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_single, sub_eq_zero]
    funext b
    simp [hp]
  refine (Core.unbiasedMean_mul C D _ (Pi.single q 1 - Pi.single q' 1) hℓ).congr
    (fun X => ?_) ?_
  · simp [Pi.single_apply, sub_mul]
  · simp [Pi.single_apply, sub_mul, mul_sub]
    ring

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
def Unbiased (f : (J × T → ℝ) → ℝ) (θ : ℝ) : Prop :=
  Core.UnbiasedMean M.cov (oneMean J T) f θ

/-- The product of two linear forms, the first with coefficients summing to `0`
(so the mean `μ` drops out), has expectation `cov(ℓᵀX, mᵀX)`. -/
lemma unbiased_mul (ℓ m : J × T → ℝ) (hℓ : ∑ p, ℓ p = 0) :
    M.Unbiased (fun X => (∑ p, ℓ p * X p) * (∑ q, m q * X q))
      (∑ p, ∑ q, ℓ p * m q * M.obsCov p.1 q.1 p.2 q.2) :=
  Core.unbiasedMean_mul M.cov (oneMean J T) ℓ m ((oneMean_mulVec_eq_zero ℓ).2 hℓ)

end Credibility.Model
