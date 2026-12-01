import Mathlib
import Credibility.ForMathlib.Probability.Integrable

/-!
# Moments of linear forms in a random vector

Field-neutral, stated as it would be in Mathlib: nothing here mentions credibility.
For a random vector `X` in `L⁴` with second moments `C` and fourth moments given by
cumulants `κ₄` plus the three Gaussian pairings of `C`:

* `ProbabilityTheory.integral_lin_mul_lin`: `E[(a·X)(b·X)] = aᵀCb`;
* `ProbabilityTheory.integral_lin_lin_sumSq`: `E[(a·X)(b·X) Σₖ cₖ(uₖ·X)²]
  = Σₖ cₖ((aᵀCb)(uₖᵀCuₖ) + 2(aᵀCuₖ)(bᵀCuₖ) + κ₄(a, b, uₖ, uₖ))`.
-/

open MeasureTheory Finset Matrix

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
/-- `(a·X)(b·X) Σₖ cₖ(uₖ·X)²` as a sum of fourfold products. -/
theorem lin_lin_sumSq_eq {ι K : Type*} [Fintype ι] [Fintype K] (X : ι → Ω → ℝ)
    (a b : ι → ℝ) (c : K → ℝ) (u : K → ι → ℝ) (ω : Ω) :
    (a ⬝ᵥ fun p => X p ω) * (b ⬝ᵥ fun p => X p ω) * ∑ k, c k * (u k ⬝ᵥ fun p => X p ω) ^ 2
      = ∑ k, ∑ p, ∑ q, ∑ r, ∑ s, c k * (a p * b q * u k r * u k s)
          * (X p ω * X q ω * X r ω * X s ω) := by
  simp only [dotProduct, sq, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_congr rfl fun s _ => sum_congr rfl fun r _ => sum_comm]
  rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring

/-- `(a·X)(b·X) Σₖ cₖ(uₖ·X)²` is integrable for `X` in `L⁴`. -/
theorem integrable_lin_lin_sumSq {ι K : Type*} [Fintype ι] [Fintype K] (X : ι → Ω → ℝ)
    (hX : ∀ p, MemLp (X p) 4 P) (a b : ι → ℝ) (c : K → ℝ) (u : K → ι → ℝ) :
    Integrable (fun ω => (a ⬝ᵥ fun p => X p ω) * (b ⬝ᵥ fun p => X p ω)
      * ∑ k, c k * (u k ⬝ᵥ fun p => X p ω) ^ 2) P := by
  simp only [lin_lin_sumSq_eq]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun p _ =>
    integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun s _ =>
        (integrable_mul4 (hX p) (hX q) (hX r) (hX s)).const_mul _

/-- **Two linear statistics times a sum of squares**, from the raw fourth moments
`κ₄ + CC + CC + CC`: `E[(a·X)(b·X) Σₖ cₖ(uₖ·X)²] = Σₖ cₖ((aᵀCb)(uₖᵀCuₖ) + 2(aᵀCuₖ)(bᵀCuₖ)
+ κ₄(a, b, uₖ, uₖ))`. No distribution is assumed. -/
theorem integral_lin_lin_sumSq {ι K : Type*} [Fintype ι] [Fintype K] (X : ι → Ω → ℝ)
    (hX : ∀ p, MemLp (X p) 4 P) (C : Matrix ι ι ℝ) (κ₄ : ι → ι → ι → ι → ℝ)
    (h4 : ∀ p q r s, ∫ ω, X p ω * X q ω * X r ω * X s ω ∂P
      = κ₄ p q r s + C p q * C r s + C p r * C q s + C p s * C q r)
    (a b : ι → ℝ) (c : K → ℝ) (u : K → ι → ℝ) :
    ∫ ω, (a ⬝ᵥ fun p => X p ω) * (b ⬝ᵥ fun p => X p ω)
        * ∑ k, c k * (u k ⬝ᵥ fun p => X p ω) ^ 2 ∂P
      = ∑ k, c k * ((a ⬝ᵥ (C *ᵥ b)) * (u k ⬝ᵥ (C *ᵥ u k))
          + 2 * ((a ⬝ᵥ (C *ᵥ u k)) * (b ⬝ᵥ (C *ᵥ u k)))
          + ∑ p, ∑ q, ∑ r, ∑ s, a p * b q * u k r * u k s * κ₄ p q r s) := by
  have i4 := fun p q r s => integrable_mul4 (hX p) (hX q) (hX r) (hX s)
  simp only [lin_lin_sumSq_eq]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun p _ =>
    integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun r _ =>
      integrable_finsetSum _ fun s _ => (i4 p q r s).const_mul _]
  refine sum_congr rfl fun k _ => ?_
  have dpm : ∀ x y : ι → ℝ, x ⬝ᵥ (C *ᵥ y) = ∑ p, ∑ q, x p * C p q * y q := fun x y => by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have E : ∫ ω, ∑ p, ∑ q, ∑ r, ∑ s, c k * (a p * b q * u k r * u k s)
          * (X p ω * X q ω * X r ω * X s ω) ∂P
      = ∑ p, ∑ q, ∑ r, ∑ s, c k * (a p * b q * u k r * u k s)
          * (κ₄ p q r s + C p q * C r s + C p r * C q s + C p s * C q r) := by
    rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
      integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
        (i4 p q r s).const_mul _]
    refine sum_congr rfl fun p _ => ?_
    rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun r _ =>
        integrable_finsetSum _ fun s _ => (i4 p q r s).const_mul _]
    refine sum_congr rfl fun q _ => ?_
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
        (i4 p q r s).const_mul _]
    refine sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => (i4 p q r s).const_mul _]
    refine sum_congr rfl fun s _ => ?_
    rw [integral_const_mul, h4]
  rw [E]
  have P1 : ∑ p, ∑ q, ∑ r, ∑ s, a p * b q * u k r * u k s * (C p q * C r s)
      = (a ⬝ᵥ (C *ᵥ b)) * (u k ⬝ᵥ (C *ᵥ u k)) := by
    rw [dpm, dpm, sum_mul_sum]; simp only [sum_mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  have P2 : ∑ p, ∑ q, ∑ r, ∑ s, a p * b q * u k r * u k s * (C p r * C q s)
      = (a ⬝ᵥ (C *ᵥ u k)) * (b ⬝ᵥ (C *ᵥ u k)) := by
    rw [dpm, dpm, sum_mul_sum]; simp only [sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
      sum_congr rfl fun s _ => by ring
  have P3 : ∑ p, ∑ q, ∑ r, ∑ s, a p * b q * u k r * u k s * (C p s * C q r)
      = (a ⬝ᵥ (C *ᵥ u k)) * (b ⬝ᵥ (C *ᵥ u k)) := by
    rw [dpm, dpm, sum_mul_sum]; simp only [sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by ring
  have hsplit : ∀ p q r s, c k * (a p * b q * u k r * u k s)
      * (κ₄ p q r s + C p q * C r s + C p r * C q s + C p s * C q r)
      = c k * (a p * b q * u k r * u k s * κ₄ p q r s)
        + c k * (a p * b q * u k r * u k s * (C p q * C r s))
        + c k * (a p * b q * u k r * u k s * (C p r * C q s))
        + c k * (a p * b q * u k r * u k s * (C p s * C q r)) := fun p q r s => by ring
  simp only [hsplit, sum_add_distrib, ← mul_sum, P1, P2, P3]
  ring

section Finite

variable [IsFiniteMeasure P]

/-- `E[(a·X)(b·X)] = aᵀCb` from the second moments `C`. -/
theorem integral_lin_mul_lin {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) (hX : ∀ p, MemLp (X p) 4 P)
    (C : Matrix ι ι ℝ) (h2 : ∀ p q, ∫ ω, X p ω * X q ω ∂P = C p q) (a b : ι → ℝ) :
    ∫ ω, (a ⬝ᵥ fun p => X p ω) * (b ⬝ᵥ fun p => X p ω) ∂P = a ⬝ᵥ (C *ᵥ b) := by
  simp only [dotProduct]
  rw [integral_sum_mul_sum _ _ _ _ _ _ fun p q => integrable_mul2 (hX p) (hX q)]
  simp only [h2, mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

end Finite

end ProbabilityTheory
