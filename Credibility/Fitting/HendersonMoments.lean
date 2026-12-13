import Credibility.HigherMoments.Cumulants
import Credibility.Core.CoreHenderson
/-!
# The covariance of Henderson III / MINQUE, from moments up to order four (parts D and G)

`Core.henderson_unbiased` gives the mean of `θ̂ = H⁻¹(yᵀQₖy)ₖ`; here is its covariance, for any
data in `L⁴` with given mean, covariance, third and fourth cumulant tables. Nothing is assumed
about the distribution.

* `invQuadCov Q C κ₄`, `Γₖₖ' = 2 tr(QₖCQₖ'C) + Σ (Qₖ)ᵢⱼ(Qₖ')ₐ_b κ₄ᵢⱼₐ_b`: the covariance table of
  the invariant forms;
* `covQuad_of_mulVec_eq_zero`: **invariance removes the mean and the third cumulants**: if
  `Am = Bm = 0`, `covQuad A B C m κ₃ κ₄ = 2 tr(ACBC) + Σ AᵢⱼB_ab κ₄ᵢⱼab`;
* `covariance_henderson`: **`Cov(θ̂) = H⁻¹ Γ H⁻ᵀ`** for invariant symmetric forms (`QₖX = 0`),
  whatever the fixed effects `β`, the third cumulants and the covariance `C` (with
  `C = Σₗ θₗVₗ`, `θ̂` is moreover unbiased: `Core.henderson_unbiased`);
* `invQuadCov_gaussian`: with `κ₄ = 0` it is the Gaussian `Γₖₖ' = 2 tr(QₖCQₖ'C)`
  (Rao 1971, MINQUE under normality); `invQuadCov_sources`: for cells built from independent
  sources (`Cumulants.varQuad_sources`) the excess is `Σₛ c₄ₛ (BᵀQₖB)ₛₛ(BᵀQₖ'B)ₛₛ`, one fourth
  cumulant per source.

The plug-in's cross term (U4a, `notes/unification.md`):

* `quadProdCov`, `covariance_quad_mul_of_cumulants`: the covariance of an invariant form
  `yᵀAy` (`Am = 0`) with a product `(uᵀy)(vᵀy)`,
  `2 (Cu)ᵀA(Cv) + (vᵀm) Σ Aᵢⱼuₖκ₃ᵢⱼₖ + (uᵀm) Σ Aᵢⱼvₖκ₃ᵢⱼₖ + Σ Aᵢⱼuₐv_bκ₄ᵢⱼₐ_b`; the product is
  not invariant, so its mean lets the third cumulants in;
* `covariance_henderson_mul`: `cov(θ̂ₗ, (uᵀy)(vᵀy)) = Σₖ (H⁻¹)ₗₖ quadProdCov Qₖ …`;
  `integral_henderson`: `E θ̂ = θ` when the moment equations hold at `θ`;
* `Core.hendersonKnown`: Henderson III when `K = D + Σₗ θₗVₗ` has a known part `D` (Prasad–Rao's
  Fay–Herriot `ψ̂`); `hendersonKnown_shift`: it is plain Henderson shifted by a constant;
  `hendersonKnown_recombine`: it depends only on the span of the forms;
* `crossTerm_henderson`: **the first-order cross term `2E[AB]` of a plug-in predictor whose
  parameters are fitted by Henderson III / MINQUE, for any `K` linear in them plus a known
  part**, `A = aᵀy` the error at the true parameters, `B = Σₗ (θ̂ₗ − θₗ) gₗᵀy`; the known part
  does not enter;
* `crossTerm_henderson_of_orth`: for an unbiased predictor whose error is uncorrelated with the
  invariant directions (`Qₖ(Ca) = 0`, the BLUP's case), only the fourth cumulants are left: zero
  for Gaussian cells (Kackar & Harville 1984), no skewness; `sum_kappa4_sources`: one number
  per independent source.

Findings 108 and 109 (`FINDINGS.md`).
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Credibility.Core

variable {n L : Type*} [Fintype n] [Fintype L] [DecidableEq L]

/-- **Henderson III with a known part of the covariance**: if `Cov y = D + Σₗ θₗVₗ` with `D`
known, equate the forms to their expectations less the known part and solve,
`θ̂ = H⁻¹(quad Qₖ y − Σₚq (Qₖ)ₚq Dₚq)ₖ`. With `D = 0` it is `henderson` (`hendersonKnown_zero`);
Prasad–Rao's Fay–Herriot estimator `ψ̂ = (yᵀQy − tr(QD))/tr(Q)` is the case of one parameter,
`V = 1`. -/
noncomputable def hendersonKnown (Q V : L → Matrix n n ℝ) (D : Matrix n n ℝ) (y : n → ℝ) :
    L → ℝ :=
  (hendersonMat Q V)⁻¹ *ᵥ fun k => quad (Q k) y - ∑ p, ∑ q, Q k p q * D p q

lemma hendersonKnown_eq (Q V : L → Matrix n n ℝ) (D : Matrix n n ℝ) (y : n → ℝ) :
    hendersonKnown Q V D y
      = henderson Q V y - (hendersonMat Q V)⁻¹ *ᵥ fun k => ∑ p, ∑ q, Q k p q * D p q := by
  rw [hendersonKnown, henderson, ← mulVec_sub]; rfl

@[simp] lemma hendersonKnown_zero (Q V : L → Matrix n n ℝ) :
    hendersonKnown Q V 0 = henderson Q V := by
  funext y; simp only [hendersonKnown_eq, Matrix.zero_apply, mul_zero, sum_const_zero]
  exact (congrArg _ (mulVec_zero _)).trans (sub_zero _)

/-- The known part moves the moment equations: if `Hθ = (Σ Qₖ ∘ (C − D))ₖ`, the plain
Henderson estimator's equations hold at `θ + H⁻¹(Σ Qₖ ∘ D)ₖ`, and `θ̂ − θ` is the same. -/
lemma hendersonKnown_shift {Q V : L → Matrix n n ℝ} (hH : IsUnit (hendersonMat Q V).det)
    {C D : Matrix n n ℝ} {θ : L → ℝ}
    (hθ : hendersonMat Q V *ᵥ θ = fun k => ∑ p, ∑ q, Q k p q * (C p q - D p q)) :
    hendersonMat Q V *ᵥ (θ + (hendersonMat Q V)⁻¹ *ᵥ fun k => ∑ p, ∑ q, Q k p q * D p q)
      = (fun k => ∑ p, ∑ q, Q k p q * C p q) := by
  rw [mulVec_add, hθ, mulVec_mulVec, mul_nonsing_inv _ hH, one_mulVec]
  funext k
  simp only [Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

/-- With a known part too, Henderson III depends only on the span of its forms: for invertible
`M`, `hendersonKnown (recombine M Q) V D = hendersonKnown Q V D` (`henderson_recombine`). -/
theorem hendersonKnown_recombine {M : Matrix L L ℝ} (hM : IsUnit M.det) (Q V : L → Matrix n n ℝ)
    (D : Matrix n n ℝ) : hendersonKnown (recombine M Q) V D = hendersonKnown Q V D := by
  funext y
  have hD : (fun k => ∑ p, ∑ q, recombine M Q k p q * D p q)
      = M *ᵥ fun k => ∑ p, ∑ q, Q k p q * D p q := by
    funext k
    have h := congrFun (congrFun (hendersonMat_recombine M Q (fun (_ : L) => D)) k) k
    simpa [hendersonMat, Matrix.mul_apply, mulVec, dotProduct] using h
  rw [hendersonKnown_eq, hendersonKnown_eq, henderson_recombine hM, hD, hendersonMat_recombine,
    Matrix.mul_inv_rev, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]

lemma hendersonKnown_sub (Q V : L → Matrix n n ℝ) (D : Matrix n n ℝ) (y : n → ℝ) (θ : L → ℝ)
    (l : L) :
    hendersonKnown Q V D y l - θ l
      = henderson Q V y l
        - (θ + (hendersonMat Q V)⁻¹ *ᵥ fun k => ∑ p, ∑ q, Q k p q * D p q) l := by
  rw [hendersonKnown_eq]; simp only [Pi.sub_apply, Pi.add_apply]; ring

end Credibility.Core

namespace Credibility.Cumulants

variable {n L : Type*} [Fintype n] [Fintype L]

/-- The covariance table of invariant quadratic forms `yᵀQₖy` from the covariance `C` and the
fourth cumulants `κ₄` of the cells: `Γₖₖ' = 2 tr(QₖCQₖ'C) + Σ (Qₖ)ᵢⱼ(Qₖ')ₐ_b κ₄ᵢⱼₐ_b`. -/
noncomputable def invQuadCov (Q : L → Matrix n n ℝ) (C : Matrix n n ℝ)
    (κ₄ : n → n → n → n → ℝ) : Matrix L L ℝ :=
  of fun k k' => 2 * trace (Q k * C * Q k' * C)
    + ∑ i, ∑ j, ∑ a, ∑ b, Q k i j * Q k' a b * κ₄ i j a b

/-- **Invariance removes the mean and the third cumulants** from the covariance of two
quadratic forms: if `Am = Bm = 0`, `covQuad A B C m κ₃ κ₄ = 2 tr(ACBC) + Σ AᵢⱼB_ab κ₄ᵢⱼab`. -/
lemma covQuad_of_mulVec_eq_zero {A B C : Matrix n n ℝ} {m : n → ℝ} (κ₃ : n → n → n → ℝ)
    (κ₄ : n → n → n → n → ℝ) (hA : A *ᵥ m = 0) (hB : B *ᵥ m = 0) :
    covQuad A B C m κ₃ κ₄ = 2 * trace (A * C * B * C)
      + ∑ i, ∑ j, ∑ a, ∑ b, A i j * B a b * κ₄ i j a b := by
  simp [covQuad, hA, hB]

omit [Fintype L] in
/-- With no fourth cumulants (Gaussian cells) the table is `Γₖₖ' = 2 tr(QₖCQₖ'C)`. -/
lemma invQuadCov_gaussian (Q : L → Matrix n n ℝ) (C : Matrix n n ℝ) (k k' : L) :
    invQuadCov Q C (fun _ _ _ _ => 0) k k' = 2 * trace (Q k * C * Q k' * C) := by
  simp [invQuadCov]

omit [Fintype L] in
/-- **Independent sources**: if `κ₄ᵢⱼₐ_b = Σₛ c₄ₛ BᵢₛBⱼₛBₐₛB_bₛ` (cells `m + Bξ`, independent
sources with fourth cumulants `c₄ₛ`, `Cumulants.variance_quad_of_sources`), the excess over the
Gaussian table is `Σₛ c₄ₛ (BᵀQₖB)ₛₛ(BᵀQₖ'B)ₛₛ`: one fourth cumulant per source. -/
lemma invQuadCov_sources {S : Type*} [Fintype S] (Q : L → Matrix n n ℝ) (C : Matrix n n ℝ)
    (Bm : Matrix n S ℝ) (c₄ : S → ℝ) (κ₄ : n → n → n → n → ℝ)
    (h₄ : ∀ i j a b, κ₄ i j a b = ∑ s, c₄ s * Bm i s * Bm j s * Bm a s * Bm b s) (k k' : L) :
    invQuadCov Q C κ₄ k k' = 2 * trace (Q k * C * Q k' * C)
      + ∑ s, c₄ s * (Bmᵀ * Q k * Bm) s s * (Bmᵀ * Q k' * Bm) s s := by
  simp only [invQuadCov, of_apply, h₄, mul_sum]
  congr 1
  rw [sum_comm_last4]
  refine sum_congr rfl fun s _ => ?_
  rw [diag_transpose_mul_mul, diag_transpose_mul_mul, mul_assoc,
    mul_comm (∑ i, ∑ j, Bm i s * Q k i j * Bm j s)]
  simp only [mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => by ring

variable {B : Type*} [Fintype B] [DecidableEq L]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The covariance of Henderson III / MINQUE, distribution-free.** Let the cells `Zᵢ` be in
`L⁴` with means `Xβ`, covariances `C`, third central moments `κ₃` and fourth cumulants `κ₄`, and
let the forms `Qₖ` be symmetric and invariant (`QₖX = 0`). Then
`Cov(θ̂ₗ, θ̂ₗ') = (H⁻¹ Γ H⁻ᵀ)ₗₗ'` with `Γ = invQuadCov Q C κ₄`,
`Γₖₖ' = 2 tr(QₖCQₖ'C) + Σ (Qₖ)ᵢⱼ(Qₖ')ₐ_b κ₄ᵢⱼₐ_b`. Neither `β` nor the third cumulants enter;
with `κ₄ = 0` it is the Gaussian `H⁻¹(2 tr(QₖCQₖ'C))H⁻ᵀ` (`invQuadCov_gaussian`). -/
theorem covariance_henderson (Z : n → Ω → ℝ) {Q V : L → Matrix n n ℝ} {X : Matrix n B ℝ}
    (hQ : ∀ k, Q k * X = 0) (hQs : ∀ k i j, Q k j i = Q k i j) (β : B → ℝ)
    (C : Matrix n n ℝ) (κ₃ : n → n → n → ℝ) (κ₄ : n → n → n → n → ℝ)
    (hZ : ∀ i, MemLp (Z i) 4 P) (hm : ∀ i, ∫ ω, Z i ω ∂P = (X *ᵥ β) i)
    (hc : ∀ i j, covariance (Z i) (Z j) P = C i j)
    (h3 : ∀ i j k, ∫ ω, (Z i ω - (X *ᵥ β) i) * (Z j ω - (X *ᵥ β) j) * (Z k ω - (X *ᵥ β) k) ∂P
      = κ₃ i j k)
    (h4 : HasFourthCumulant Z (X *ᵥ β) C κ₄ P) (l l' : L) :
    covariance (fun ω => Core.henderson Q V (fun i => Z i ω) l)
      (fun ω => Core.henderson Q V (fun i => Z i ω) l') P
      = ((Core.hendersonMat Q V)⁻¹ * invQuadCov Q C κ₄ * ((Core.hendersonMat Q V)⁻¹)ᵀ) l l' := by
  set Hi := (Core.hendersonMat Q V)⁻¹
  have hθ : ∀ l, (fun ω => Core.henderson Q V (fun i => Z i ω) l)
      = fun ω => ∑ k, Hi l k * ∑ i, ∑ j, Q k i j * Z i ω * Z j ω := fun l => by
    funext ω; simp [Core.henderson, mulVec, dotProduct, Core.quad, Hi]
  have hL : ∀ l k, MemLp (fun ω => Hi l k * ∑ i, ∑ j, Q k i j * Z i ω * Z j ω) 2 P :=
    fun l k => (memLp_quadForm hZ (Q k)).const_mul _
  have h0 : ∀ k, Q k *ᵥ (X *ᵥ β) = 0 := fun k => by rw [mulVec_mulVec, hQ, zero_mulVec]
  rw [hθ, hθ, covariance_fun_sum_fun_sum (hL l) (hL l')]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    covariance_quad_of_cumulants Z _ _ C _ κ₃ κ₄ (hQs _) (hQs _) hZ hm hc h3 h4,
    covQuad_of_mulVec_eq_zero κ₃ κ₄ (h0 _) (h0 _)]
  simp only [Matrix.mul_apply, transpose_apply, invQuadCov, of_apply, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun k' _ => by ring


/-! ### The plug-in's cross term: a fitted form against a product of linear forms (U4a) -/

noncomputable def symOuter (u v : n → ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (vecMulVec u v + vecMulVec v u)

lemma quad_symOuter (u v y : n → ℝ) :
    ∑ i, ∑ j, symOuter u v i j * y i * y j = (u ⬝ᵥ y) * (v ⬝ᵥ y) := by
  have h : ∑ i, ∑ j, v i * u j * y i * y j = ∑ i, ∑ j, u i * v j * y i * y j := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : (u ⬝ᵥ y) * (v ⬝ᵥ y) = ∑ i, ∑ j, u i * v j * y i * y j := by
    rw [dotProduct, dotProduct, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h3 : ∑ i, ∑ j, symOuter u v i j * y i * y j
      = (∑ i, ∑ j, u i * v j * y i * y j + ∑ i, ∑ j, v i * u j * y i * y j) / 2 := by
    simp only [symOuter, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul,
      ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h3, h, h2]; ring

lemma symOuter_mulVec (u v m : n → ℝ) :
    symOuter u v *ᵥ m = fun i => ((v ⬝ᵥ m) * u i + (u ⬝ᵥ m) * v i) / 2 := by
  funext i
  simp only [symOuter, smul_mulVec, add_mulVec, vecMulVec_mulVec, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

omit [Fintype n] in
lemma symOuter_symm (u v : n → ℝ) (i j : n) : symOuter u v j i = symOuter u v i j := by
  simp only [symOuter, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]; ring

lemma trace_mul_symOuter {A C : Matrix n n ℝ} (hA : Aᵀ = A) (hC : Cᵀ = C) (u v : n → ℝ) :
    trace (A * C * symOuter u v * C) = (C *ᵥ u) ⬝ᵥ (A *ᵥ (C *ᵥ v)) := by
  have key : ∀ x y : n → ℝ, trace (A * C * vecMulVec x y * C) = (C *ᵥ y) ⬝ᵥ (A *ᵥ (C *ᵥ x)) := by
    intro x y
    rw [mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, ← mulVec_mulVec, ← hC, vecMul_transpose,
      hC, dotProduct_comm]
  have hsym : (C *ᵥ u) ⬝ᵥ (A *ᵥ (C *ᵥ v)) = (C *ᵥ v) ⬝ᵥ (A *ᵥ (C *ᵥ u)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  simp only [symOuter, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    trace_smul, trace_add, key, smul_eq_mul, hsym]
  ring

/-- The covariance of an invariant quadratic form `yᵀAy` (`Am = 0`) with a product of two linear
forms `(uᵀy)(vᵀy)`: `2 (Cu)ᵀA(Cv) + (vᵀm) Σ Aᵢⱼuₖκ₃ᵢⱼₖ + (uᵀm) Σ Aᵢⱼvₖκ₃ᵢⱼₖ + Σ Aᵢⱼuₐv_bκ₄ᵢⱼₐ_b`. -/
noncomputable def quadProdCov (A C : Matrix n n ℝ) (m : n → ℝ) (κ₃ : n → n → n → ℝ)
    (κ₄ : n → n → n → n → ℝ) (u v : n → ℝ) : ℝ :=
  2 * ((C *ᵥ u) ⬝ᵥ (A *ᵥ (C *ᵥ v)))
    + (v ⬝ᵥ m) * ∑ i, ∑ j, ∑ k, A i j * u k * κ₃ i j k
    + (u ⬝ᵥ m) * ∑ i, ∑ j, ∑ k, A i j * v k * κ₃ i j k
    + ∑ i, ∑ j, ∑ a, ∑ b, A i j * u a * v b * κ₄ i j a b

lemma covQuad_symOuter {A C : Matrix n n ℝ} {m : n → ℝ} (κ₃ : n → n → n → ℝ)
    (κ₄ : n → n → n → n → ℝ) (hA : Aᵀ = A) (hC : Cᵀ = C) (hAm : A *ᵥ m = 0)
    (h4 : ∀ i j a b, κ₄ i j b a = κ₄ i j a b) (u v : n → ℝ) :
    covQuad A (symOuter u v) C m κ₃ κ₄ = quadProdCov A C m κ₃ κ₄ u v := by
  have h3 : ∑ i, ∑ j, ∑ k, A i j * (symOuter u v *ᵥ m) k * κ₃ i j k
      = ((v ⬝ᵥ m) * ∑ i, ∑ j, ∑ k, A i j * u k * κ₃ i j k
        + (u ⬝ᵥ m) * ∑ i, ∑ j, ∑ k, A i j * v k * κ₃ i j k) / 2 := by
    simp only [symOuter_mulVec, mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have h4' : ∑ i, ∑ j, ∑ a, ∑ b, A i j * symOuter u v a b * κ₄ i j a b
      = ∑ i, ∑ j, ∑ a, ∑ b, A i j * u a * v b * κ₄ i j a b := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hs : ∑ a, ∑ b, A i j * v a * u b * κ₄ i j a b
        = ∑ a, ∑ b, A i j * u a * v b * κ₄ i j a b := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h4]; ring
    have he : ∑ a, ∑ b, A i j * symOuter u v a b * κ₄ i j a b
        = (∑ a, ∑ b, A i j * u a * v b * κ₄ i j a b
          + ∑ a, ∑ b, A i j * v a * u b * κ₄ i j a b) / 2 := by
      simp only [symOuter, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul,
        ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [he, hs]; ring
  simp only [covQuad, hAm, trace_mul_symOuter hA hC, h3, h4', quadProdCov, zero_dotProduct,
    Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero]
  ring


omit [Fintype n] [IsProbabilityMeasure P] in
/-- The fourth-cumulant table of cells is symmetric in its last two indices. -/
lemma HasFourthCumulant.swap_last {Z : n → Ω → ℝ} {m : n → ℝ} {C : Matrix n n ℝ}
    {κ₄ : n → n → n → n → ℝ} (hc : ∀ i j, C j i = C i j) (h4 : HasFourthCumulant Z m C κ₄ P)
    (i j a b : n) : κ₄ i j b a = κ₄ i j a b := by
  have e1 := h4 i j a b
  have e2 := h4 i j b a
  have : ∫ ω, (Z i ω - m i) * (Z j ω - m j) * (Z b ω - m b) * (Z a ω - m a) ∂P
      = ∫ ω, (Z i ω - m i) * (Z j ω - m j) * (Z a ω - m a) * (Z b ω - m b) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
  rw [this, e1, hc b a] at e2
  linarith

/-- **The covariance of an invariant quadratic form with a product of two linear forms**,
from moments up to order four: for cells `Zᵢ` in `L⁴` with means `m`, covariances `C`, third
cumulants `κ₃`, fourth cumulants `κ₄`, and a symmetric `A` with `Am = 0`,
`cov(Σ AᵢⱼZᵢZⱼ, (uᵀZ)(vᵀZ)) = quadProdCov A C m κ₃ κ₄ u v`. The product is not invariant, so
its mean `(uvᵀ + vuᵀ)m/2` lets the third cumulants in. No distribution is assumed. -/
theorem covariance_quad_mul_of_cumulants (Z : n → Ω → ℝ) {A C : Matrix n n ℝ} {m : n → ℝ}
    (κ₃ : n → n → n → ℝ) (κ₄ : n → n → n → n → ℝ) (hA : ∀ i j, A j i = A i j)
    (hAm : A *ᵥ m = 0) (hZ : ∀ i, MemLp (Z i) 4 P) (hm : ∀ i, ∫ ω, Z i ω ∂P = m i)
    (hc : ∀ i j, covariance (Z i) (Z j) P = C i j)
    (h3 : ∀ i j k, ∫ ω, (Z i ω - m i) * (Z j ω - m j) * (Z k ω - m k) ∂P = κ₃ i j k)
    (h4 : HasFourthCumulant Z m C κ₄ P) (u v : n → ℝ) :
    covariance (fun ω => ∑ i, ∑ j, A i j * Z i ω * Z j ω)
      (fun ω => (u ⬝ᵥ fun i => Z i ω) * (v ⬝ᵥ fun i => Z i ω)) P
      = quadProdCov A C m κ₃ κ₄ u v := by
  have hCs : ∀ i j, C j i = C i j := fun i j => by rw [← hc, ← hc, covariance_comm]
  have hW : (fun ω => (u ⬝ᵥ fun i => Z i ω) * (v ⬝ᵥ fun i => Z i ω))
      = fun ω => ∑ i, ∑ j, symOuter u v i j * Z i ω * Z j ω :=
    funext fun ω => (quad_symOuter u v _).symm
  rw [hW, covariance_quad_of_cumulants Z A _ C m κ₃ κ₄ hA (fun i j => symOuter_symm u v i j)
      hZ hm hc h3 h4,
    covQuad_symOuter κ₃ κ₄ (by ext i j; exact hA i j) (by ext i j; exact hCs i j) hAm
      (h4.swap_last hCs) u v]



lemma henderson_eq_sum (Q V : L → Matrix n n ℝ) (y : n → ℝ) (l : L) :
    Core.henderson Q V y l
      = ∑ k, (Core.hendersonMat Q V)⁻¹ l k * ∑ i, ∑ j, Q k i j * y i * y j := by
  simp [Core.henderson, mulVec, dotProduct, Core.quad]

/-- **The covariance of Henderson III / MINQUE with a product of two linear forms**: for
invariant symmetric forms (`Qₖm = 0`) and cells in `L⁴` with means `m`, covariances `C` and
cumulant tables `κ₃`, `κ₄`, `cov(θ̂ₗ, (uᵀZ)(vᵀZ)) = Σₖ (H⁻¹)ₗₖ quadProdCov Qₖ C m κ₃ κ₄ u v`. -/
theorem covariance_henderson_mul (Z : n → Ω → ℝ) {Q V : L → Matrix n n ℝ} {m : n → ℝ}
    (hQs : ∀ k i j, Q k j i = Q k i j) (hQm : ∀ k, Q k *ᵥ m = 0)
    (C : Matrix n n ℝ) (κ₃ : n → n → n → ℝ) (κ₄ : n → n → n → n → ℝ)
    (hZ : ∀ i, MemLp (Z i) 4 P) (hm : ∀ i, ∫ ω, Z i ω ∂P = m i)
    (hc : ∀ i j, covariance (Z i) (Z j) P = C i j)
    (h3 : ∀ i j k, ∫ ω, (Z i ω - m i) * (Z j ω - m j) * (Z k ω - m k) ∂P = κ₃ i j k)
    (h4 : HasFourthCumulant Z m C κ₄ P) (u v : n → ℝ) (l : L) :
    covariance (fun ω => Core.henderson Q V (fun i => Z i ω) l)
      (fun ω => (u ⬝ᵥ fun i => Z i ω) * (v ⬝ᵥ fun i => Z i ω)) P
      = ∑ k, (Core.hendersonMat Q V)⁻¹ l k * quadProdCov (Q k) C m κ₃ κ₄ u v := by
  have hW : MemLp (fun ω => (u ⬝ᵥ fun i => Z i ω) * (v ⬝ᵥ fun i => Z i ω)) 2 P := by
    simpa only [← quad_symOuter] using memLp_quadForm hZ (symOuter u v)
  simp only [henderson_eq_sum]
  rw [covariance_fun_sum_left (fun k => (memLp_quadForm hZ (Q k)).const_mul _) hW]
  simp only [covariance_const_mul_left,
    covariance_quad_mul_of_cumulants Z κ₃ κ₄ (hQs _) (hQm _) hZ hm hc h3 h4]

/-- The mean of Henderson III when the moment equations hold at `θ` (`Hθ = (Σ Qₖ ∘ C)ₖ`, e.g.
`C = Σₗ θₗVₗ` on the forms' cells) and the forms annihilate the means. -/
theorem integral_henderson (Z : n → Ω → ℝ) {Q V : L → Matrix n n ℝ} {m : n → ℝ}
    (hQm : ∀ k, Q k *ᵥ m = 0) (C : Matrix n n ℝ) (hZ : ∀ i, MemLp (Z i) 2 P)
    (hm : ∀ i, ∫ ω, Z i ω ∂P = m i) (hc : ∀ i j, covariance (Z i) (Z j) P = C i j)
    (θ : L → ℝ) (hH : IsUnit (Core.hendersonMat Q V).det)
    (hθ : Core.hendersonMat Q V *ᵥ θ = fun k => ∑ p, ∑ q, Q k p q * C p q) (l : L) :
    ∫ ω, Core.henderson Q V (fun i => Z i ω) l ∂P = θ l := by
  have hmm : ∀ k, ∑ p, ∑ q, Q k p q * (m p * m q) = 0 := fun k => by
    rw [show (∑ p, ∑ q, Q k p q * (m p * m q)) = ∑ p, m p * (Q k *ᵥ m) p by
      refine sum_congr rfl fun p _ => ?_
      simp only [mulVec, dotProduct, mul_sum]
      exact sum_congr rfl fun q _ => by ring]
    simp [hQm k]
  have hq : ∀ k, ∫ ω, Core.quad (Q k) (fun p => Z p ω) ∂P = ∑ p, ∑ q, Q k p q * C p q := by
    intro k
    rw [Core.integral_quad_of_mean Z C m (Q k) (fun _ => True) (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun p _ => hZ p) (fun p _ => hm p) (fun p q _ _ => hc p q)]
    simp only [Core.EcovMean, mul_add, sum_add_distrib, hmm, add_zero]
  have hI : ∀ k, Integrable (fun ω => Core.quad (Q k) (fun p => Z p ω)) P := fun k =>
    integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => by
      simpa [mul_assoc] using ((hZ p).integrable_mul (hZ q)).const_mul (Q k p q)
  have hlin : (fun ω => Core.henderson Q V (fun i => Z i ω) l)
      = fun ω => ∑ k, (Core.hendersonMat Q V)⁻¹ l k * Core.quad (Q k) (fun p => Z p ω) := by
    funext ω; simp [Core.henderson, mulVec, dotProduct]
  rw [hlin, integral_finsetSum _ fun k _ => (hI k).const_mul _]
  simp only [integral_const_mul, hq]
  have := congrFun (congrArg ((Core.hendersonMat Q V)⁻¹ *ᵥ ·) hθ) l
  rw [mulVec_mulVec, nonsing_inv_mul _ hH, one_mulVec] at this
  rw [this]; rfl


omit [IsProbabilityMeasure P] in
lemma memLp_henderson {Z : n → Ω → ℝ} (hZ : ∀ i, MemLp (Z i) 4 P) (Q V : L → Matrix n n ℝ)
    (l : L) : MemLp (fun ω => Core.henderson Q V (fun i => Z i ω) l) 2 P := by
  simp only [henderson_eq_sum]
  exact memLp_finsetSum _ fun k _ => (memLp_quadForm hZ (Q k)).const_mul _

/-- **The plug-in's cross term at first order, for Henderson III / MINQUE with any `K` linear in
its parameters, plus a known part.** Let the predictor's error at the true parameters be
`A = aᵀZ` and the linearized effect of the fit `B = Σₗ (θ̂ₗ − θₗ)(gₗᵀZ)` (`gₗ` the derivative of
the weights in `θₗ`; the target may be one of the cells), with `θ̂ = hendersonKnown Q V D`, the
Henderson fit of `C = D + Σₗ θₗVₗ` with `D` known (`D = 0`: every component estimated,
`hendersonKnown_zero`). For invariant symmetric forms (`Qₖm = 0`), moment equations
`Hθ = (Σ Qₖ ∘ (C − D))ₖ` and cells in `L⁴`,
`2E[AB] = 2 Σₗ Σₖ (H⁻¹)ₗₖ quadProdCov Qₖ C m κ₃ κ₄ a gₗ`: the known part only shifts `θ̂` by a
constant, so it does not enter. No distribution is assumed. -/
theorem crossTerm_henderson (Z : n → Ω → ℝ) {Q V : L → Matrix n n ℝ} {m : n → ℝ}
    (hQs : ∀ k i j, Q k j i = Q k i j) (hQm : ∀ k, Q k *ᵥ m = 0)
    (C D : Matrix n n ℝ) (κ₃ : n → n → n → ℝ) (κ₄ : n → n → n → n → ℝ)
    (hZ : ∀ i, MemLp (Z i) 4 P) (hm : ∀ i, ∫ ω, Z i ω ∂P = m i)
    (hc : ∀ i j, covariance (Z i) (Z j) P = C i j)
    (h3 : ∀ i j k, ∫ ω, (Z i ω - m i) * (Z j ω - m j) * (Z k ω - m k) ∂P = κ₃ i j k)
    (h4 : HasFourthCumulant Z m C κ₄ P) (θ : L → ℝ) (hH : IsUnit (Core.hendersonMat Q V).det)
    (hθ : Core.hendersonMat Q V *ᵥ θ = fun k => ∑ p, ∑ q, Q k p q * (C p q - D p q))
    (a : n → ℝ) (g : L → n → ℝ) :
    2 * ∫ ω, (a ⬝ᵥ fun i => Z i ω)
        * ∑ l, (Core.hendersonKnown Q V D (fun i => Z i ω) l - θ l) * (g l ⬝ᵥ fun i => Z i ω) ∂P
      = 2 * ∑ l, ∑ k, (Core.hendersonMat Q V)⁻¹ l k * quadProdCov (Q k) C m κ₃ κ₄ a (g l) := by
  simp only [Core.hendersonKnown_sub]
  have hθ' := Core.hendersonKnown_shift hH hθ
  generalize θ + (Core.hendersonMat Q V)⁻¹ *ᵥ (fun k => ∑ p, ∑ q, Q k p q * D p q) = θ' at hθ' ⊢
  set W : L → Ω → ℝ := fun l ω => (a ⬝ᵥ fun i => Z i ω) * (g l ⬝ᵥ fun i => Z i ω)
  set T : L → Ω → ℝ := fun l ω => Core.henderson Q V (fun i => Z i ω) l
  have hW : ∀ l, MemLp (W l) 2 P := fun l => by
    simpa only [W, ← quad_symOuter] using memLp_quadForm hZ (symOuter a (g l))
  have hT : ∀ l, MemLp (T l) 2 P := memLp_henderson hZ Q V
  have hE : ∀ l, ∫ ω, T l ω ∂P = θ' l := integral_henderson Z hQm C
    (fun i => (hZ i).mono_exponent (by norm_num)) hm hc θ' hH hθ'
  have hsplit : (fun ω => (a ⬝ᵥ fun i => Z i ω)
      * ∑ l, (Core.henderson Q V (fun i => Z i ω) l - θ' l) * (g l ⬝ᵥ fun i => Z i ω))
      = fun ω => ∑ l, (T l ω * W l ω - θ' l * W l ω) := by
    funext ω; simp only [mul_sum, T, W]
    exact sum_congr rfl fun l _ => by ring
  have hTW : ∀ l, Integrable (fun ω => T l ω * W l ω) P := fun l => (hT l).integrable_mul (hW l)
  have hWi : ∀ l, Integrable (W l) P := fun l => (hW l).integrable (by norm_num)
  have hI : ∀ l, Integrable (fun ω => T l ω * W l ω - θ' l * W l ω) P :=
    fun l => (hTW l).sub ((hWi l).const_mul _)
  rw [hsplit, integral_finsetSum _ fun l _ => hI l]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [integral_sub (hTW l) ((hWi l).const_mul _), integral_const_mul,
    ← covariance_henderson_mul Z hQs hQm C κ₃ κ₄ hZ hm hc h3 h4 a (g l) l,
    covariance_eq_sub (hT l) (hW l), hE]
  simp only [T, W, Pi.mul_apply]

omit [Fintype L] [DecidableEq L] in
/-- For an unbiased predictor (`aᵀm = vᵀm = 0`) whose error is uncorrelated with the invariant
directions (`A(Ca) = 0`, as for the BLUP: `Ca` lies in the span of the design), only the fourth
cumulants are left: `quadProdCov A C m κ₃ κ₄ a v = Σ Aᵢⱼaₐv_bκ₄ᵢⱼₐ_b`. -/
lemma quadProdCov_of_orth {A C : Matrix n n ℝ} {m : n → ℝ} (κ₃ : n → n → n → ℝ)
    (κ₄ : n → n → n → n → ℝ) (hA : Aᵀ = A) {a v : n → ℝ} (ha : a ⬝ᵥ m = 0) (hv : v ⬝ᵥ m = 0)
    (hAa : A *ᵥ (C *ᵥ a) = 0) :
    quadProdCov A C m κ₃ κ₄ a v = ∑ i, ∑ j, ∑ x, ∑ b, A i j * a x * v b * κ₄ i j x b := by
  have h0 : (C *ᵥ a) ⬝ᵥ (A *ᵥ (C *ᵥ v)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, hAa, zero_dotProduct]
  simp only [quadProdCov, ha, hv, h0]
  ring


omit [Fintype n] [Fintype L] [DecidableEq L] in
/-- Swap two pairs of sums. -/
lemma sum_comm_pairs {α β : Type*} [Fintype α] [Fintype β] (f : α → α → β → β → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ a, ∑ b, ∑ i, ∑ j, f i j a b := by
  calc ∑ i, ∑ j, ∑ a, ∑ b, f i j a b = ∑ p : α × α, ∑ q : β × β, f p.1 p.2 q.1 q.2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : β × β, ∑ p : α × α, f p.1 p.2 q.1 q.2 := sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

omit [Fintype L] [DecidableEq L] in
/-- **Independent sources**: with `κ₄ᵢⱼₐ_b = Σₛ c₄ₛ BᵢₛBⱼₛBₐₛB_bₛ` the fourth-cumulant part is
`Σₛ c₄ₛ (BᵀAB)ₛₛ (Bᵀa)ₛ (Bᵀv)ₛ`: one number per source. -/
lemma sum_kappa4_sources {S : Type*} [Fintype S] (A : Matrix n n ℝ) (Bm : Matrix n S ℝ)
    (c₄ : S → ℝ) (κ₄ : n → n → n → n → ℝ)
    (h₄ : ∀ i j a b, κ₄ i j a b = ∑ s, c₄ s * Bm i s * Bm j s * Bm a s * Bm b s) (u v : n → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, A i j * u a * v b * κ₄ i j a b
      = ∑ s, c₄ s * (Bmᵀ * A * Bm) s s * (Bmᵀ *ᵥ u) s * (Bmᵀ *ᵥ v) s := by
  simp only [h₄, mul_sum]
  rw [sum_comm_last4]
  refine sum_congr rfl fun s _ => ?_
  rw [diag_transpose_mul_mul]
  simp only [mulVec, dotProduct, transpose_apply]
  rw [show ∀ c X Y W : ℝ, c * X * Y * W = c * (X * (Y * W)) from fun _ _ _ _ => by ring,
    sum_mul_sum]
  simp only [mul_sum, sum_mul]
  rw [sum_comm_pairs]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => by ring

/-- **The BLUP-type plug-in: only fourth cumulants enter its cross term.** In
`crossTerm_henderson`, if the predictor is unbiased at every `θ` (`aᵀm = 0`, `gₗᵀm = 0`) and its
error is uncorrelated with the invariant directions (`Qₖ(Ca) = 0`, as for the BLUP, whose
`Cov(data, A)` lies in the span of the design), then, with or without a known part `D`,
`2E[AB] = 2 Σₗ Σₖ (H⁻¹)ₗₖ Σ (Qₖ)ᵢⱼ aₓ (gₗ)_b κ₄ᵢⱼₓb`: no third cumulants and no Gaussian term,
so it vanishes for Gaussian cells (Kackar & Harville 1984). -/
theorem crossTerm_henderson_of_orth (Z : n → Ω → ℝ) {Q V : L → Matrix n n ℝ} {m : n → ℝ}
    (hQs : ∀ k i j, Q k j i = Q k i j) (hQm : ∀ k, Q k *ᵥ m = 0)
    (C D : Matrix n n ℝ) (κ₃ : n → n → n → ℝ) (κ₄ : n → n → n → n → ℝ)
    (hZ : ∀ i, MemLp (Z i) 4 P) (hm : ∀ i, ∫ ω, Z i ω ∂P = m i)
    (hc : ∀ i j, covariance (Z i) (Z j) P = C i j)
    (h3 : ∀ i j k, ∫ ω, (Z i ω - m i) * (Z j ω - m j) * (Z k ω - m k) ∂P = κ₃ i j k)
    (h4 : HasFourthCumulant Z m C κ₄ P) (θ : L → ℝ) (hH : IsUnit (Core.hendersonMat Q V).det)
    (hθ : Core.hendersonMat Q V *ᵥ θ = fun k => ∑ p, ∑ q, Q k p q * (C p q - D p q))
    {a : n → ℝ} {g : L → n → ℝ} (ha : a ⬝ᵥ m = 0) (hg : ∀ l, g l ⬝ᵥ m = 0)
    (hQa : ∀ k, Q k *ᵥ (C *ᵥ a) = 0) :
    2 * ∫ ω, (a ⬝ᵥ fun i => Z i ω)
        * ∑ l, (Core.hendersonKnown Q V D (fun i => Z i ω) l - θ l) * (g l ⬝ᵥ fun i => Z i ω) ∂P
      = 2 * ∑ l, ∑ k, (Core.hendersonMat Q V)⁻¹ l k
          * ∑ i, ∑ j, ∑ x, ∑ b, Q k i j * a x * g l b * κ₄ i j x b := by
  rw [crossTerm_henderson Z hQs hQm C D κ₃ κ₄ hZ hm hc h3 h4 θ hH hθ a g]
  congr 1
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [quadProdCov_of_orth κ₃ κ₄ (by ext i j; exact hQs k i j) ha (hg l) (hQa k)]

end Credibility.Cumulants
