import Credibility.Core.Core
import Credibility.Core.CoreHenderson
import Credibility.Price.SafeFit
import Credibility.Price.StatedError
/-!
# A precision-weighted `τ̂²` is higher on estimated than on true noise variances (Finding 145) [D]

The precision-weighted estimate of the level variance (Fay & Herriot 1979; Paule & Mandel 1982 in
meta-analysis) takes the smallest `t ≥ 0` at which the weighted spread
`q(t) = yᵀR(t)y = min_β (y − Xβ)ᵀ(tL + N)⁻¹(y − Xβ)`, `R(t) = residK (tL + N) X`, has fallen to its mean
`n − q`. In practice the noise covariance `N` is replaced by an estimate `N̂`.

`yᵀRy` is a maximum of functions *linear* in `K` (`two_mul_sub_le_quad_residK`:
`yᵀRy = max_{Xᵀc = 0} 2cᵀy − cᵀKc`), hence convex in `(t, N)` jointly. So, for every data set `y`, design
and level pattern `L`, and any law of an unbiased `N̂`:

* `integral_quad_residK_sub`: `E yᵀR̂y − yᵀRy = E (R̂y − Ry)ᵀK̂(R̂y − Ry) ≥ 0`, exactly
  (`quad_residK_le_integral`);
* `le_integral_tau2`: **the estimate on `N̂` is on average at least the one on the true `N`**,
  truncation at zero included. No expansion, no approximation;
* `card_sub_le_integral_quad_residK`: with `y` random, independent of `K̂`, and `Cov y = K`: at the true
  `K` the mean spread is `n − q` (`integral_quad_residK_true`), and with an unbiased `K̂` it is at least that
  (the sign asked for in study S100).

**Needed**: `N̂` unbiased *for the given `y`*. That holds when the noise estimate is independent of the
cohort means (normal noise, or variances from other data). **For skewed or heavy-tailed claims whose
variances are estimated from the same cells the theorem does not apply, and the sign can reverse at a
small `τ²`** (Finding 145, simulated). `N̂ ≻ 0` also fails for a cohort with variance estimate `0`, e.g.
one without claims. An estimate linear in `N̂` (Bühlmann–Straub's own `τ̂²`) has no such bias before it
is truncated at zero. The comparison is with the *same* estimator on the true `N`, not with `τ²`.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  {K : Matrix n n ℝ} {X : Matrix n q ℝ}

/-- `yᵀRy − (2cᵀy − cᵀKc) = (c − Ry)ᵀK(c − Ry)` for every contrast `c` (`Xᵀc = 0`). -/
theorem quad_residK_eq (hK : K.PosDef) (hX : Function.Injective X.mulVec) (y : n → ℝ) {c : n → ℝ}
    (hc : Xᵀ *ᵥ c = 0) :
    y ⬝ᵥ (residK K X *ᵥ y) = 2 * (c ⬝ᵥ y) - c ⬝ᵥ (K *ᵥ c)
      + (c - residK K X *ᵥ y) ⬝ᵥ (K *ᵥ (c - residK K X *ᵥ y)) := by
  have h1 := residK_quad hK hX y
  have h2 : c ⬝ᵥ (K *ᵥ (residK K X *ᵥ y)) = c ⬝ᵥ y := by
    rw [mulVec_residK hK, dotProduct_sub, dotProduct_mulVec_eq_transpose_mulVec, hc,
      zero_dotProduct, sub_zero]
  have h3 := dotProduct_mulVec_comm_of_isHermitian hK.isHermitian c (residK K X *ᵥ y)
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, h1, h2]
  rw [h2] at h3
  rw [dotProduct_comm y]
  linarith

/-- **The weighted spread is a maximum over contrasts** of functions linear in `K`. -/
theorem two_mul_sub_le_quad_residK (hK : K.PosDef) (hX : Function.Injective X.mulVec) (y : n → ℝ)
    {c : n → ℝ} (hc : Xᵀ *ᵥ c = 0) :
    2 * (c ⬝ᵥ y) - c ⬝ᵥ (K *ᵥ c) ≤ y ⬝ᵥ (residK K X *ᵥ y) := by
  have := hK.posSemidef.dotProduct_mulVec_nonneg (c - residK K X *ᵥ y)
  rw [star_trivial] at this
  rw [quad_residK_eq hK hX y hc]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [DecidableEq n] in
/-- The mean of a quadratic form in a random matrix, fixed vector. -/
lemma integral_quad_const {Kh : Ω → Matrix n n ℝ} (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P)
    (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j) (c : n → ℝ) :
    Integrable (fun ω => c ⬝ᵥ (Kh ω *ᵥ c)) P ∧
      P[fun ω => c ⬝ᵥ (Kh ω *ᵥ c)] = c ⬝ᵥ (K *ᵥ c) := by
  have h := integrable_predMse_working (lh := fun _ => 0) (vh := fun _ => 0) iK
    (fun _ => integrable_zero _ _ _) (integrable_zero _ _ _) c
  have h' := integral_predMse_working (lh := fun _ => 0) (vh := fun _ => 0) (ℓ := 0) (v := 0) iK
    (fun _ => integrable_zero _ _ _) (integrable_zero _ _ _) mK (by simp) (by simp) c
  constructor
  · simpa [predMse] using h
  · simpa [predMse] using h'

/-- **The spread on estimated variances, exactly**: for every data set `y` and unbiased `K̂`,
`E yᵀR̂y − yᵀRy = E (Ry − R̂y)ᵀK̂(Ry − R̂y)`. -/
theorem integral_quad_residK_sub [IsProbabilityMeasure P] {Kh : Ω → Matrix n n ℝ} (hK : K.PosDef)
    (hKh : ∀ᵐ ω ∂P, (Kh ω).PosDef) (hX : Function.Injective X.mulVec) (y : n → ℝ)
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j)
    (iq : Integrable (fun ω => y ⬝ᵥ (residK (Kh ω) X *ᵥ y)) P) :
    P[fun ω => y ⬝ᵥ (residK (Kh ω) X *ᵥ y)] - y ⬝ᵥ (residK K X *ᵥ y)
      = P[fun ω => (residK K X *ᵥ y - residK (Kh ω) X *ᵥ y)
          ⬝ᵥ (Kh ω *ᵥ (residK K X *ᵥ y - residK (Kh ω) X *ᵥ y))] := by
  set c := residK K X *ᵥ y
  obtain ⟨ic, mc⟩ := integral_quad_const iK mK c
  have h : (fun ω => (c - residK (Kh ω) X *ᵥ y) ⬝ᵥ (Kh ω *ᵥ (c - residK (Kh ω) X *ᵥ y)))
      =ᵐ[P] fun ω => y ⬝ᵥ (residK (Kh ω) X *ᵥ y) - (2 * (c ⬝ᵥ y) - c ⬝ᵥ (Kh ω *ᵥ c)) := by
    filter_upwards [hKh] with ω hω
    have := quad_residK_eq hω hX y (transpose_mulVec_residK hK hX y)
    linarith
  have e1 := integral_sub iq ((integrable_const (2 * (c ⬝ᵥ y))).sub ic)
  have e2 := integral_sub (integrable_const (μ := P) (2 * (c ⬝ᵥ y))) ic
  simp only [Pi.sub_apply] at e1 e2
  rw [integral_congr_ae h, e1, e2, mc, residK_quad hK hX y, dotProduct_comm y]
  simp
  ring

/-- **Estimated noise variances inflate the weighted spread on average**, for every data set `y`. -/
theorem quad_residK_le_integral [IsProbabilityMeasure P] {Kh : Ω → Matrix n n ℝ} (hK : K.PosDef)
    (hKh : ∀ᵐ ω ∂P, (Kh ω).PosDef) (hX : Function.Injective X.mulVec) (y : n → ℝ)
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j)
    (iq : Integrable (fun ω => y ⬝ᵥ (residK (Kh ω) X *ᵥ y)) P) :
    y ⬝ᵥ (residK K X *ᵥ y) ≤ P[fun ω => y ⬝ᵥ (residK (Kh ω) X *ᵥ y)] := by
  have h := integral_quad_residK_sub hK hKh hX y iK mK iq
  have : 0 ≤ P[fun ω => (residK K X *ᵥ y - residK (Kh ω) X *ᵥ y)
          ⬝ᵥ (Kh ω *ᵥ (residK K X *ᵥ y - residK (Kh ω) X *ᵥ y))] :=
    integral_nonneg_of_ae (hKh.mono fun ω hω => by
      simpa using hω.posSemidef.dotProduct_mulVec_nonneg (residK K X *ᵥ y - residK (Kh ω) X *ᵥ y))
  linarith

/-- **The precision-weighted `τ̂²` on estimated noise is on average at least the one on the true
noise**, for every data set `y`. `t̂ ≥ 0` is any estimate at which the spread on `N̂` is at most `m`
(the root, or `0` when there is none), and `t₀` is the smallest such `t ≥ 0` on the true `N`.
`L ⪰ 0`; `N ≻ 0`, and `N̂ ≻ 0` for almost every data set. -/
theorem le_integral_tau2 [IsProbabilityMeasure P] {L N : Matrix n n ℝ} {Nh : Ω → Matrix n n ℝ}
    (hL : L.PosSemidef) (hN : N.PosDef) (hNh : ∀ᵐ ω ∂P, (Nh ω).PosDef)
    (hX : Function.Injective X.mulVec) (y : n → ℝ) {m : ℝ}
    (iN : ∀ i j, Integrable (fun ω => Nh ω i j) P) (mN : ∀ i j, P[fun ω => Nh ω i j] = N i j)
    {th : Ω → ℝ} (ith : Integrable th P) (hth : ∀ᵐ ω ∂P, 0 ≤ th ω)
    (hroot : ∀ᵐ ω ∂P, y ⬝ᵥ (residK (th ω • L + Nh ω) X *ᵥ y) ≤ m)
    {t₀ : ℝ} (ht₀ : ∀ t, 0 ≤ t → y ⬝ᵥ (residK (t • L + N) X *ᵥ y) ≤ m → t₀ ≤ t) :
    t₀ ≤ P[th] := by
  have hT : 0 ≤ P[th] := integral_nonneg_of_ae hth
  refine ht₀ _ hT ?_
  have hK : (P[th] • L + N).PosDef := PosDef.posSemidef_add (hL.smul hT) hN
  have iK : ∀ i j, Integrable (fun ω => (th ω • L + Nh ω) i j) P := fun i j => by
    simpa using (ith.mul_const (L i j)).fun_add (iN i j)
  have mK : ∀ i j, P[fun ω => (th ω • L + Nh ω) i j] = (P[th] • L + N) i j := fun i j => by
    have := integral_add (ith.mul_const (L i j)) (iN i j)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [this, integral_mul_const, mN]
  set c := residK (P[th] • L + N) X *ᵥ y with hc
  obtain ⟨ic, mc⟩ := integral_quad_const iK mK c
  have hle : ∀ᵐ ω ∂P, 2 * (c ⬝ᵥ y) - c ⬝ᵥ ((th ω • L + Nh ω) *ᵥ c) ≤ m := by
    filter_upwards [hNh, hth, hroot] with ω h1 h2 h3
    exact (two_mul_sub_le_quad_residK (PosDef.posSemidef_add (hL.smul h2) h1) hX y
      (transpose_mulVec_residK hK hX y)).trans h3
  have h := integral_mono_ae ((integrable_const (2 * (c ⬝ᵥ y))).sub ic) (integrable_const m) hle
  have e2 := integral_sub (integrable_const (μ := P) (2 * (c ⬝ᵥ y))) ic
  change P[fun ω => 2 * (c ⬝ᵥ y) - c ⬝ᵥ ((th ω • L + Nh ω) *ᵥ c)] ≤ _ at h
  rw [e2, mc, residK_quad hK hX y] at h
  rw [integral_const, integral_const, probReal_univ, one_smul, one_smul] at h
  rw [← hc] at h
  rw [dotProduct_comm y]
  linarith

/-! ### At the true level variance -/

/-- `tr(RK) = n − q`. -/
lemma sum_residK_mul (hK : K.PosDef) (hX : Function.Injective X.mulVec) :
    ∑ i, ∑ j, residK K X i j * K i j = (Fintype.card n : ℝ) - Fintype.card q := by
  have hKs : Kᵀ = K := hK.isHermitian.eq
  have h1 : K⁻¹ * K = 1 := nonsing_inv_mul K (isUnit_iff_ne_zero.2 hK.det_pos.ne')
  have hW := isUnit_iff_ne_zero.2 (info_posDef hK hX).det_pos.ne'
  have ht : ∑ i, ∑ j, residK K X i j * K i j = trace (residK K X * K) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [← congrFun (congrFun hKs i) j, Matrix.transpose_apply]
  have e : K⁻¹ * X * (Xᵀ * K⁻¹ * X)⁻¹ * Xᵀ * K⁻¹ * K = K⁻¹ * X * ((Xᵀ * K⁻¹ * X)⁻¹ * Xᵀ) := by
    rw [Matrix.mul_assoc _ K⁻¹, h1, Matrix.mul_one, Matrix.mul_assoc]
  rw [ht, residK, Matrix.sub_mul, h1, e, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_mul_comm,
    Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, nonsing_inv_mul _ hW, Matrix.trace_one]

/-- **At the true covariance the mean spread is `n − q`**, for any law with `E y = Xβ`, `Cov y = K`. -/
theorem integral_quad_residK_true [IsProbabilityMeasure P] (hK : K.PosDef)
    (hX : Function.Injective X.mulVec) {y : n → Ω → ℝ} {β : q → ℝ} (hy : ∀ i, MemLp (y i) 2 P)
    (my : ∀ i, P[y i] = (X *ᵥ β) i) (cy : ∀ i j, cov[y i, y j; P] = K i j) :
    P[fun ω => (fun i => y i ω) ⬝ᵥ (residK K X *ᵥ fun i => y i ω)]
      = (Fintype.card n : ℝ) - Fintype.card q := by
  have h := integral_quad_of_mean y K (X *ᵥ β) (residK K X) (fun _ => True)
    (fun _ _ _ => ⟨trivial, trivial⟩) (fun i _ => hy i) (fun i _ => my i) (fun i j _ _ => cy i j)
  simp only [quad_eq_dotProduct] at h
  have h0 : residK K X *ᵥ (X *ᵥ β) = 0 := by
    rw [mulVec_mulVec, residK_mul_X X (isUnit_iff_ne_zero.2 (info_posDef hK hX).det_pos.ne'),
      zero_mulVec]
  rw [h]
  refine (EcovMean_eq _ _ _).trans ?_
  rw [quad_eq_dotProduct, h0, dotProduct_zero, add_zero]
  exact sum_residK_mul hK hX

/-- **At the true level variance, an estimated noise table makes the spread too large on average**:
`E yᵀR̂y ≥ n − q`, for `K̂` unbiased and independent of `y`, `E y = Xβ`, `Cov y = K`, any law. -/
theorem card_sub_le_integral_quad_residK [IsProbabilityMeasure P] {Kh : Ω → Matrix n n ℝ}
    (hK : K.PosDef) (hKh : ∀ᵐ ω ∂P, (Kh ω).PosDef) (hX : Function.Injective X.mulVec)
    {y : n → Ω → ℝ} {β : q → ℝ} (hy : ∀ i, MemLp (y i) 2 P) (my : ∀ i, P[y i] = (X *ᵥ β) i)
    (cy : ∀ i j, cov[y i, y j; P] = K i j)
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j)
    (hind : ∀ i j, IndepFun (fun ω => fun k => y k ω) (fun ω => Kh ω i j) P)
    (iq : Integrable (fun ω => (fun i => y i ω) ⬝ᵥ (residK (Kh ω) X *ᵥ fun i => y i ω)) P) :
    (Fintype.card n : ℝ) - Fintype.card q
      ≤ P[fun ω => (fun i => y i ω) ⬝ᵥ (residK (Kh ω) X *ᵥ fun i => y i ω)] := by
  set c : Ω → n → ℝ := fun ω => residK K X *ᵥ fun i => y i ω with hc
  have hcL : ∀ i, MemLp (fun ω => c ω i) 2 P := fun i => by
    simp only [hc, mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (hy j).const_mul (residK K X i j)
  have hmeas : ∀ i j, Measurable fun u : n → ℝ => (residK K X *ᵥ u) i * (residK K X *ᵥ u) j :=
    fun i j => by simp only [mulVec, dotProduct]; fun_prop
  have icc : ∀ i j, Integrable (fun ω => c ω i * c ω j) P := fun i j =>
    (hcL i).integrable_mul (hcL j)
  have hin : ∀ i j, IndepFun (fun ω => c ω i * c ω j) (fun ω => Kh ω i j) P := fun i j =>
    (hind i j).comp (hmeas i j) measurable_id
  have iT : ∀ i j, Integrable (fun ω => c ω i * c ω j * Kh ω i j) P := fun i j =>
    (hin i j).integrable_mul (icc i j) (iK i j)
  have iS := integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => iT i j
  have iS' := integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ =>
    (icc i j).mul_const (K i j)
  have expand : ∀ (A : Matrix n n ℝ) (u : n → ℝ), u ⬝ᵥ (A *ᵥ u) = ∑ i, ∑ j, u i * u j * A i j :=
    fun A u => by
      simp only [dotProduct, mulVec, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have dbl : ∀ F : n → n → Ω → ℝ, (∀ i j, Integrable (F i j) P) →
      P[fun ω => ∑ i, ∑ j, F i j ω] = ∑ i, ∑ j, P[F i j] := fun F hF => by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j]
    exact sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hF i j
  -- the mean of `cᵀK̂c` is that of `cᵀKc`
  have hEq : P[fun ω => ∑ i, ∑ j, c ω i * c ω j * Kh ω i j]
      = P[fun ω => ∑ i, ∑ j, c ω i * c ω j * K i j] := by
    refine (dbl _ iT).trans (Eq.trans ?_ (dbl _ fun i j => (icc i j).mul_const (K i j)).symm)
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, ← mK i j]
    exact (hin i j).integral_fun_mul_eq_mul_integral (icc i j).aestronglyMeasurable
      (iK i j).aestronglyMeasurable
  have hq : ∀ ω, (fun i => y i ω) ⬝ᵥ (residK K X *ᵥ fun i => y i ω)
      = ∑ i, ∑ j, c ω i * c ω j * K i j := fun ω => by
    rw [← expand, dotProduct_comm]
    exact (residK_quad hK hX _).symm
  have hle : ∀ᵐ ω ∂P, 2 * (∑ i, ∑ j, c ω i * c ω j * K i j) - ∑ i, ∑ j, c ω i * c ω j * Kh ω i j
      ≤ (fun i => y i ω) ⬝ᵥ (residK (Kh ω) X *ᵥ fun i => y i ω) := by
    filter_upwards [hKh] with ω hω
    have := two_mul_sub_le_quad_residK hω hX (fun i => y i ω)
      (transpose_mulVec_residK hK hX fun i => y i ω)
    rw [← hq, ← expand, dotProduct_comm (fun i => y i ω)]
    exact this
  have h := integral_mono_ae ((iS'.const_mul 2).sub iS) iq hle
  have e := integral_sub (iS'.const_mul 2) iS
  change P[fun ω => 2 * (∑ i, ∑ j, c ω i * c ω j * K i j)
    - ∑ i, ∑ j, c ω i * c ω j * Kh ω i j] ≤ _ at h
  rw [e, integral_const_mul, hEq] at h
  have h3 := integral_quad_residK_true hK hX hy my cy
  rw [integral_congr_ae (.of_forall hq)] at h3
  linarith

end Core
end Credibility
