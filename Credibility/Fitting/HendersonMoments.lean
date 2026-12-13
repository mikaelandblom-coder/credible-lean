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

Finding 108 (`FINDINGS.md`).
-/

open MeasureTheory ProbabilityTheory Finset Matrix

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

end Credibility.Cumulants
