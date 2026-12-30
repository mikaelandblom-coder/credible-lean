import Mathlib
/-!
# The best premium in a class closed under mixing, and the price of another one [B]

The base of the book (`book/chapters/ch02.tex`, Definition `def:class` and Theorem `thm:price`).
A premium is a square-integrable random variable `p`, the target is a square-integrable `m`, and the
error is `sqErr P m p = E(p - m)²`. A class `𝒞` of premiums is *closed under mixing* if
`p + t(q - p) ∈ 𝒞` for all `p, q ∈ 𝒞` and **all** real `t`. No matrix, no linearity in data, no
distribution. "Can be computed from the data" is not needed, so it is not assumed: the results hold
for any set of square-integrable functions.

* `isBest_iff_orthogonal`: `p` is best iff `E[(p - m)(q - p)] = 0` for every `q ∈ 𝒞`;
* `IsBest.sqErr_eq`: then `E(q - m)² = E(p - m)² + E(q - p)²`: the last term is the price of `q`;
* `IsBest.ae_eq`: two best premiums are equal almost surely;
* `isBest_iff_cov`, `IsBest.sqErr_eq_var`: the same with covariance and variance when all
  premiums of the class have the same mean;
* `IsBest.sum`: best premiums add over targets; `isBest_add_target_iff`, `sqErr_add_target`: a term of
  the target that no premium can follow changes no ranking (book, `prop:targets`).

Existence of a best premium is not claimed. Mathlib's `EuclideanGeometry.orthogonalProjection` is the
version for an affine subspace whose direction has an orthogonal projection; here the best premium is given,
and no completeness is needed. Classical: the projection theorem.
-/

open MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {m p q : Ω → ℝ}
  {𝒞 : Set (Ω → ℝ)}

/-- The mean squared error `E(p - m)²` of the premium `p` for the target `m`. -/
noncomputable def sqErr (P : Measure Ω) (m p : Ω → ℝ) : ℝ := ∫ ω, (p ω - m ω) ^ 2 ∂P

/-- A class of premiums is closed under mixing: `p + t(q - p)` belongs to it for all its `p`, `q`
and every real `t`, negative or larger than one too. -/
def ClosedUnderMixing (𝒞 : Set (Ω → ℝ)) : Prop :=
  ∀ p ∈ 𝒞, ∀ q ∈ 𝒞, ∀ t : ℝ, p + t • (q - p) ∈ 𝒞

/-- `p` is best in `𝒞` for the target `m`: it belongs to `𝒞` and none has a smaller error. -/
def IsBest (P : Measure Ω) (m : Ω → ℝ) (𝒞 : Set (Ω → ℝ)) (p : Ω → ℝ) : Prop :=
  p ∈ 𝒞 ∧ ∀ q ∈ 𝒞, sqErr P m p ≤ sqErr P m q

/-- **The parabola, homogeneous form**: `E(s(p - m) + t(q - p))²` is a quadratic form in `(s, t)`. -/
theorem integral_sq_quad (hm : MemLp m 2 P) (hp : MemLp p 2 P) (hq : MemLp q 2 P) (s t : ℝ) :
    ∫ ω, (s * (p ω - m ω) + t * (q ω - p ω)) ^ 2 ∂P
      = s ^ 2 * sqErr P m p + 2 * s * t * ∫ ω, (p ω - m ω) * (q ω - p ω) ∂P
        + t ^ 2 * sqErr P p q := by
  have h1 : Integrable (fun ω => (p ω - m ω) ^ 2) P := (hp.sub hm).integrable_sq
  have h2 : Integrable (fun ω => (q ω - p ω) ^ 2) P := (hq.sub hp).integrable_sq
  have h3 : Integrable (fun ω => (p ω - m ω) * (q ω - p ω)) P :=
    (hp.sub hm).integrable_mul (hq.sub hp)
  have e : ∀ ω, (s * (p ω - m ω) + t * (q ω - p ω)) ^ 2
      = s ^ 2 * (p ω - m ω) ^ 2 + 2 * s * t * ((p ω - m ω) * (q ω - p ω))
        + t ^ 2 * (q ω - p ω) ^ 2 := fun ω => by ring
  simp only [e]
  have h13 : Integrable (fun ω => s ^ 2 * (p ω - m ω) ^ 2
      + 2 * s * t * ((p ω - m ω) * (q ω - p ω))) P := (h1.const_mul _).add (h3.const_mul _)
  rw [integral_add h13 (h2.const_mul _), integral_add (h1.const_mul _) (h3.const_mul _)]
  simp only [integral_const_mul, sqErr]

/-- **The parabola**: `E(p + t(q - p) - m)² = E(p - m)² + 2tE[(p - m)(q - p)] + t²E(q - p)²`. -/
theorem sqErr_mix (hm : MemLp m 2 P) (hp : MemLp p 2 P) (hq : MemLp q 2 P) (t : ℝ) :
    sqErr P m (p + t • (q - p))
      = sqErr P m p + 2 * t * ∫ ω, (p ω - m ω) * (q ω - p ω) ∂P + t ^ 2 * sqErr P p q := by
  have h := integral_sq_quad hm hp hq 1 t
  rw [one_pow, one_mul, mul_one] at h
  rw [← h]
  exact integral_congr_ae (.of_forall fun ω => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring)

lemma sqErr_nonneg (P : Measure Ω) (m p : Ω → ℝ) : 0 ≤ sqErr P m p :=
  integral_nonneg fun _ => sq_nonneg _

lemma sqErr_comm (P : Measure Ω) (p q : Ω → ℝ) : sqErr P p q = sqErr P q p :=
  integral_congr_ae (.of_forall fun ω => by ring)

/-- `E(q - p)² = 0` iff `q = p` almost surely. -/
lemma sqErr_eq_zero_iff (hp : MemLp p 2 P) (hq : MemLp q 2 P) : sqErr P p q = 0 ↔ q =ᵐ[P] p := by
  have hi : Integrable (fun ω => (q ω - p ω) ^ 2) P := (hq.sub hp).integrable_sq
  rw [sqErr, integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  refine ⟨fun h => h.mono fun ω hω => ?_, fun h => h.mono fun ω hω => ?_⟩
  · simpa [sub_eq_zero] using hω
  · simp [hω]

/-- `E(q - m)² = E(p - m)² + E(q - p)²` when `E[(p - m)(q - p)] = 0`. -/
theorem sqErr_eq_add_of_orthogonal (hm : MemLp m 2 P) (hp : MemLp p 2 P) (hq : MemLp q 2 P)
    (h : ∫ ω, (p ω - m ω) * (q ω - p ω) ∂P = 0) :
    sqErr P m q = sqErr P m p + sqErr P p q := by
  have := sqErr_mix hm hp hq 1
  rw [h, one_smul, add_sub_cancel] at this
  linarith

/-- **The best premium** (book, `thm:price`, (i) ⟺ (ii)): in a class closed under mixing, `p` is best
iff its error is orthogonal to every difference `q - p`. -/
theorem isBest_iff_orthogonal (hm : MemLp m 2 P) (h𝒞 : ClosedUnderMixing 𝒞)
    (hL : ∀ q ∈ 𝒞, MemLp q 2 P) (hp : p ∈ 𝒞) :
    IsBest P m 𝒞 p ↔ ∀ q ∈ 𝒞, ∫ ω, (p ω - m ω) * (q ω - p ω) ∂P = 0 := by
  constructor
  · rintro ⟨-, h⟩ q hq
    set C := ∫ ω, (p ω - m ω) * (q ω - p ω) ∂P
    -- `2tC + t²E(q - p)² ≥ 0` for every `t`, so the discriminant `C²` is not positive.
    have hpar : ∀ t : ℝ, 0 ≤ sqErr P p q * (t * t) + 2 * C * t + 0 := fun t => by
      have := h _ (h𝒞 p hp q hq t)
      rw [sqErr_mix hm (hL p hp) (hL q hq)] at this
      linarith
    have := discrim_le_zero hpar
    rw [discrim] at this
    nlinarith [sq_nonneg C]
  · refine fun h => ⟨hp, fun q hq => ?_⟩
    rw [sqErr_eq_add_of_orthogonal hm (hL p hp) (hL q hq) (h q hq)]
    linarith [sqErr_nonneg P p q]

namespace IsBest

/-- **The price of another premium** (book, `eq:price`): `E(q - m)² = E(p - m)² + E(q - p)²`. -/
theorem sqErr_eq (h : IsBest P m 𝒞 p) (hm : MemLp m 2 P) (h𝒞 : ClosedUnderMixing 𝒞)
    (hL : ∀ q ∈ 𝒞, MemLp q 2 P) (hq : q ∈ 𝒞) :
    sqErr P m q = sqErr P m p + sqErr P p q :=
  sqErr_eq_add_of_orthogonal hm (hL p h.1) (hL q hq)
    ((isBest_iff_orthogonal hm h𝒞 hL h.1).1 h q hq)

/-- **Uniqueness**: two best premiums are equal almost surely. -/
theorem ae_eq (h : IsBest P m 𝒞 p) (hm : MemLp m 2 P) (h𝒞 : ClosedUnderMixing 𝒞)
    (hL : ∀ q ∈ 𝒞, MemLp q 2 P) (hq : IsBest P m 𝒞 q) : q =ᵐ[P] p := by
  rw [← sqErr_eq_zero_iff (hL p h.1) (hL q hq.1)]
  have := h.sqErr_eq hm h𝒞 hL hq.1
  linarith [hq.2 p h.1, sqErr_nonneg P p q]

end IsBest

/-- **Several targets** (book, `prop:targets` (a)): if `p k` is best in the class `𝒟 k` for the target
`m k`, then `∑ₖ gₖpₖ` is best for `∑ₖ gₖmₖ` in any class `𝒞` containing it in which the differences
`q - ∑ₖ gₖpₖ` are differences allowed in every `𝒟 k`. No condition on the numbers `gₖ`. -/
theorem IsBest.sum {ι : Type*} [Fintype ι] {m p : ι → Ω → ℝ} {𝒟 : ι → Set (Ω → ℝ)} (g : ι → ℝ)
    (hm : ∀ k, MemLp (m k) 2 P) (h𝒟 : ∀ k, ClosedUnderMixing (𝒟 k))
    (hL𝒟 : ∀ k, ∀ q ∈ 𝒟 k, MemLp q 2 P) (h : ∀ k, IsBest P (m k) (𝒟 k) (p k))
    (h𝒞 : ClosedUnderMixing 𝒞) (hL : ∀ q ∈ 𝒞, MemLp q 2 P) (hmem : ∑ k, g k • p k ∈ 𝒞)
    (hdiff : ∀ q ∈ 𝒞, ∀ k, p k + (q - ∑ j, g j • p j) ∈ 𝒟 k) :
    IsBest P (∑ k, g k • m k) 𝒞 (∑ k, g k • p k) := by
  have hmm : MemLp (∑ k, g k • m k) 2 P := memLp_finsetSum' _ fun k _ => (hm k).const_smul _
  rw [isBest_iff_orthogonal hmm h𝒞 hL hmem]
  intro q hq
  have hD : MemLp (q - ∑ j, g j • p j) 2 P := (hL q hq).sub (hL _ hmem)
  have hi : ∀ k, Integrable (fun ω => g k * ((p k ω - m k ω) * (q - ∑ j, g j • p j) ω)) P :=
    fun k => (((hL𝒟 k _ (h k).1).sub (hm k)).integrable_mul hD).const_mul _
  have e : ∀ ω, ((∑ k, g k • p k) ω - (∑ k, g k • m k) ω) * (q ω - (∑ k, g k • p k) ω)
      = ∑ k, g k * ((p k ω - m k ω) * (q - ∑ j, g j • p j) ω) := fun ω => by
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [integral_congr_ae (.of_forall e), integral_finsetSum _ fun k _ => hi k]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h0 := (isBest_iff_orthogonal (hm k) (h𝒟 k) (hL𝒟 k) (h k).1).1 (h k) _ (hdiff q hq k)
  simp only [Pi.add_apply, add_sub_cancel_left] at h0
  rw [integral_const_mul, h0, mul_zero]

/-- A term `ε` added to the target, orthogonal to the error `p - m`, adds `Eε²` to the error. -/
theorem sqErr_add_target {ε : Ω → ℝ} (hm : MemLp m 2 P) (hp : MemLp p 2 P) (hε : MemLp ε 2 P)
    (h : ∫ ω, (p ω - m ω) * ε ω ∂P = 0) :
    sqErr P (m + ε) p = sqErr P m p + ∫ ω, ε ω ^ 2 ∂P := by
  have h1 : Integrable (fun ω => (p ω - m ω) ^ 2) P := (hp.sub hm).integrable_sq
  have h2 : Integrable (fun ω => (p ω - m ω) * ε ω) P := (hp.sub hm).integrable_mul hε
  have e : ∀ ω, (p ω - (m + ε) ω) ^ 2
      = (p ω - m ω) ^ 2 - 2 * ((p ω - m ω) * ε ω) + ε ω ^ 2 := fun ω => by
    simp only [Pi.add_apply]; ring
  have h12 : Integrable (fun ω => (p ω - m ω) ^ 2 - 2 * ((p ω - m ω) * ε ω)) P :=
    h1.sub (h2.const_mul 2)
  rw [sqErr, sqErr, integral_congr_ae (.of_forall e), integral_add h12 hε.integrable_sq,
    integral_sub h1 (h2.const_mul 2), integral_const_mul, h, mul_zero, sub_zero]

/-- **A term that no premium of the class can follow** (book, `prop:targets` (b)): if `ε` is
orthogonal to every error `q - m`, the premiums best for `m + ε` are those best for `m`. -/
theorem isBest_add_target_iff {ε : Ω → ℝ} (hm : MemLp m 2 P) (hε : MemLp ε 2 P)
    (hL : ∀ q ∈ 𝒞, MemLp q 2 P) (h : ∀ q ∈ 𝒞, ∫ ω, (q ω - m ω) * ε ω ∂P = 0) :
    IsBest P (m + ε) 𝒞 p ↔ IsBest P m 𝒞 p := by
  refine and_congr_right fun hp => forall₂_congr fun q hq => ?_
  rw [sqErr_add_target hm (hL p hp) hε (h p hp), sqErr_add_target hm (hL q hq) hε (h q hq),
    add_le_add_iff_right]

section EqualMeans

variable [IsProbabilityMeasure P]

/-- With equal means the price `E(q - p)²` is the variance of the difference. -/
lemma sqErr_eq_variance (hp : MemLp p 2 P) (hq : MemLp q 2 P) (h : P[q] = P[p]) :
    sqErr P p q = Var[q - p; P] := by
  have h0 : P[q - p] = 0 := by
    rw [integral_sub' (hq.integrable (by norm_num)) (hp.integrable (by norm_num)), h, sub_self]
  rw [variance_of_integral_eq_zero (hq.sub hp).aestronglyMeasurable.aemeasurable h0]
  rfl

/-- With equal means the condition is that the error is **uncorrelated** with every difference between
two premiums of the class (book, `thm:price`). The mean of the target may be another one. -/
theorem isBest_iff_cov (hm : MemLp m 2 P) (h𝒞 : ClosedUnderMixing 𝒞)
    (hL : ∀ q ∈ 𝒞, MemLp q 2 P) (hp : p ∈ 𝒞) (hmean : ∀ q ∈ 𝒞, P[q] = P[p]) :
    IsBest P m 𝒞 p ↔ ∀ q ∈ 𝒞, cov[p - m, q - p; P] = 0 := by
  rw [isBest_iff_orthogonal hm h𝒞 hL hp]
  refine forall₂_congr fun q hq => ?_
  have h0 : P[q - p] = 0 := by
    rw [integral_sub' ((hL q hq).integrable (by norm_num)) ((hL p hp).integrable (by norm_num)),
      hmean q hq, sub_self]
  rw [covariance_eq_sub ((hL p hp).sub hm) ((hL q hq).sub (hL p hp)), h0, mul_zero, sub_zero]
  rfl

/-- **The price as a variance** (book, `eq:pricevar`): `E(q - m)² = E(p - m)² + Var(q - p)`. -/
theorem IsBest.sqErr_eq_var (h : IsBest P m 𝒞 p) (hm : MemLp m 2 P) (h𝒞 : ClosedUnderMixing 𝒞)
    (hL : ∀ q ∈ 𝒞, MemLp q 2 P) (hq : q ∈ 𝒞) (hmean : P[q] = P[p]) :
    sqErr P m q = sqErr P m p + Var[q - p; P] := by
  rw [h.sqErr_eq hm h𝒞 hL hq, sqErr_eq_variance (hL p h.1) (hL q hq) hmean]

end EqualMeans

end Core
end Credibility
