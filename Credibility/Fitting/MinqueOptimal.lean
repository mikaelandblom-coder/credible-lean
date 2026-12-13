import Credibility.Fitting.CrossTermFit
import Mathlib.Analysis.Matrix.Order
/-!
# Which fit? With zero fourth cumulants, MINQUE at the true `K` is best (Finding 111)

The plug-in BLUP's first-order excess over the BLUP is `g₃ + 2E[AB]`, with
`g₃ = Σₗₘ Gₗₘ Cov(θ̂ₗ, θ̂ₘ)`, `Gₗₘ = gₗᵀKgₘ` (`gₗ = ∂d*/∂θₗ`; the Kackar–Harville variance term)
and the cross term `2E[AB]` (Finding 109, `Core.Target.crossTerm_blup_deriv`). Both depend on the
fit (Finding 110). Here: the fit that minimizes it when the cells' **fourth cumulants vanish**
(e.g. normal data). Then `2E[AB] = 0` (Finding 109) and `Cov(θ̂) = [2 tr(𝒬ₗK𝒬ₘK)]`
(`Cumulants.invQuadCov_gaussian`), so only `g₃` is left.

* `residK K X`: the residual maker `R = K⁻¹ − K⁻¹X(XᵀK⁻¹X)⁻¹XᵀK⁻¹`; MINQUE at the true `K` uses
  the forms `RVₖR`.
* `trace_mul_residK_eq`: for an invariant symmetric `Δ` (`ΔX = 0`),
  `tr(ΔK(RVR)K) = ⟨Δ, V⟩`: in the `K`-inner product `tr(AKBK)` the forms `RVR` see an invariant
  matrix only through its Henderson row.
* `invQuadCov_pythagoras`: for any invariant symmetric estimator matrices `𝒬` and MINQUE-type
  ones `𝓜` (each a combination of the `RVₖR`) with the same Henderson matrix,
  `Γ(𝒬) = Γ(𝓜) + Γ(𝒬 − 𝓜)` for the Gaussian table `Γ(𝒬)ₗₘ = 2 tr(𝒬ₗK𝒬ₘK)`.
* `posSemidef_invQuadCov_gaussian`: `Γ(Δ)` is positive semidefinite for `K` positive definite.
* `minque_loewner_min`: hence **`Cov(θ̂) − Cov(θ̂_MINQUE)` is positive semidefinite** for every
  invariant unbiased quadratic fit (Loewner order; LaMotte 1973, Rao 1971: MINQUE at the true
  values is BIQUE under normality); `minque_g3_min`: **`g₃` is smallest for MINQUE**, for every
  target and every positive semidefinite `G`.

With nonzero fourth cumulants neither holds in general: `g₃` gains `Σₛ c₄ₛ uₗₛuₘₛ`
(`Cumulants.invQuadCov_sources`), which is not orthogonal to the model-blind directions, and the
cross term `2 Σₗ ⟨𝒬ₗ, Fₗ⟩` is linear in them (Finding 110). Finding 111 / S166 give a portfolio
in which the ANOVA fit beats MINQUE for one cohort and loses for another.
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {n q L : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  [Fintype L] [DecidableEq L]

/-- The **residual maker at `K`**: `R = K⁻¹ − K⁻¹X(XᵀK⁻¹X)⁻¹XᵀK⁻¹` (MINQUE's forms are `RVₖR`). -/
noncomputable def residK (K : Matrix n n ℝ) (X : Matrix n q ℝ) : Matrix n n ℝ :=
  K⁻¹ - K⁻¹ * X * (Xᵀ * K⁻¹ * X)⁻¹ * Xᵀ * K⁻¹

/-- `RK` fixes every matrix with `XᵀΔ = 0`. -/
lemma residK_mul_mul_eq {K : Matrix n n ℝ} (hK : IsUnit K.det) (X : Matrix n q ℝ)
    {Δ : Matrix n n ℝ} (hΔ : Xᵀ * Δ = 0) : residK K X * K * Δ = Δ := by
  have h1 : K⁻¹ * K = 1 := nonsing_inv_mul K hK
  have : residK K X * K = 1 - K⁻¹ * X * (Xᵀ * K⁻¹ * X)⁻¹ * Xᵀ := by
    rw [residK, sub_mul, h1, Matrix.mul_assoc (K⁻¹ * X * (Xᵀ * K⁻¹ * X)⁻¹ * Xᵀ), h1,
      Matrix.mul_one]
  rw [this, sub_mul, Matrix.one_mul, Matrix.mul_assoc _ Xᵀ, hΔ, Matrix.mul_zero, sub_zero]

/-- `KR` is fixed from the left by every matrix with `ΔX = 0`. -/
lemma mul_mul_residK_eq {K : Matrix n n ℝ} (hK : IsUnit K.det) (X : Matrix n q ℝ)
    {Δ : Matrix n n ℝ} (hΔ : Δ * X = 0) : Δ * K * residK K X = Δ := by
  have h1 : K * K⁻¹ = 1 := mul_nonsing_inv K hK
  have : K * residK K X = 1 - X * (Xᵀ * K⁻¹ * X)⁻¹ * Xᵀ * K⁻¹ := by
    rw [residK, Matrix.mul_sub, h1]
    congr 1
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [Matrix.mul_assoc Δ K, this, Matrix.mul_sub, Matrix.mul_one]
  simp only [← Matrix.mul_assoc, hΔ, Matrix.zero_mul, sub_zero]

/-- **The `K`-inner product with a MINQUE form**: for symmetric `Δ` with `ΔX = 0`,
`tr(ΔK(RVR)K) = Σ Δᵢⱼ Vᵢⱼ` (its Henderson entry against `V`). -/
lemma trace_mul_residK_eq {K : Matrix n n ℝ} (hK : IsUnit K.det) (X : Matrix n q ℝ)
    {Δ : Matrix n n ℝ} (hΔs : Δᵀ = Δ) (hΔ : Δ * X = 0) (V : Matrix n n ℝ) :
    trace (Δ * K * (residK K X * V * residK K X) * K) = ∑ i, ∑ j, Δ i j * V i j := by
  have hΔ' : Xᵀ * Δ = 0 := by
    have := congrArg Matrix.transpose hΔ
    rwa [Matrix.transpose_mul, hΔs, Matrix.transpose_zero] at this
  have e : Δ * K * (residK K X * V * residK K X) * K = Δ * V * (residK K X * K) := by
    simp only [← Matrix.mul_assoc]
    rw [mul_mul_residK_eq hK X hΔ]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, residK_mul_mul_eq hK X hΔ']
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← congrFun (congrFun hΔs i) j, Matrix.transpose_apply]

omit [DecidableEq n] [DecidableEq q] in
/-- The trace of a product of two matrices in `K`-inner-product form is symmetric. -/
lemma trace_mul_mul_comm (A B K : Matrix n n ℝ) :
    trace (A * K * B * K) = trace (B * K * A * K) := by
  rw [Matrix.mul_assoc (A * K) B K, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

omit [DecidableEq L] in
/-- **Pythagoras for the Gaussian covariance of quadratic estimators.** Let `𝒬` be any symmetric
invariant estimator matrices and `𝓜` MINQUE-type ones at `K` (each a combination of the forms
`RVₖR`, symmetric, invariant), with the same Henderson matrix (e.g. both `1`: both unbiased).
Then `Γ(𝒬) = Γ(𝓜) + Γ(𝒬 − 𝓜)`, `Γ(𝒬)ₗₘ = 2 tr(𝒬ₗK𝒬ₘK)` (the covariance table with zero
fourth cumulants, `Cumulants.invQuadCov_gaussian`). -/
theorem invQuadCov_pythagoras {K : Matrix n n ℝ} (hK : IsUnit K.det) (X : Matrix n q ℝ)
    (V : L → Matrix n n ℝ) {E M : L → Matrix n n ℝ}
    (hEs : ∀ l, (E l)ᵀ = E l) (hEX : ∀ l, E l * X = 0)
    (hMs : ∀ l, (M l)ᵀ = M l) (hMX : ∀ l, M l * X = 0)
    (c : Matrix L L ℝ) (hM : ∀ l, M l = ∑ k, c l k • (residK K X * V k * residK K X))
    (hH : hendersonMat E V = hendersonMat M V) :
    Cumulants.invQuadCov E K (fun _ _ _ _ => 0)
      = Cumulants.invQuadCov M K (fun _ _ _ _ => 0)
        + Cumulants.invQuadCov (E - M) K (fun _ _ _ _ => 0) := by
  have hΔs : ∀ l, ((E - M) l)ᵀ = (E - M) l := fun l => by
    simp [Matrix.transpose_sub, hEs, hMs]
  have hΔX : ∀ l, (E - M) l * X = 0 := fun l => by
    simp [Matrix.sub_mul, hEX, hMX]
  have h0 : hendersonMat (E - M) V = 0 := by
    rw [hendersonMat_sub, hH, sub_self]
  -- the model-blind difference is `K`-orthogonal to every MINQUE-type matrix
  have horth : ∀ l m, trace ((E - M) l * K * M m * K) = 0 := fun l m => by
    rw [hM m, Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      trace_mul_residK_eq hK X (hΔs l) (hΔX l) (V k)]
    have := congrFun (congrFun h0 l) k
    simp only [hendersonMat, Matrix.of_apply, Matrix.zero_apply] at this
    rw [this, smul_zero]
  ext l m
  simp only [Cumulants.invQuadCov_gaussian, Matrix.add_apply]
  have e : E = M + (E - M) := by abel
  conv_lhs => rw [e]
  simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  rw [horth l m, trace_mul_mul_comm (M l) ((E - M) m), horth m l]
  ring

/-- **Frobenius product of positive semidefinite matrices is nonnegative**:
`0 ≤ Σᵢⱼ AᵢⱼBᵢⱼ` (Schur's product theorem, summed). -/
lemma sum_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ ∑ i, ∑ j, A i j * B i j := by
  have := (hA.hadamard hB).dotProduct_mulVec_nonneg (fun _ => 1)
  simpa [dotProduct, mulVec, Matrix.hadamard] using this

omit [DecidableEq n] [DecidableEq L] in
/-- **The Gaussian covariance table is positive semidefinite** (`K` positive definite,
symmetric `Δₗ`): `Σₗₘ xₗxₘ 2 tr(ΔₗKΔₘK) = 2 tr(DKDK) ≥ 0` with `D = Σ xₗΔₗ`. -/
theorem posSemidef_invQuadCov_gaussian {K : Matrix n n ℝ} (hK : K.PosDef) {Δ : L → Matrix n n ℝ}
    (hΔs : ∀ l, (Δ l)ᵀ = Δ l) :
    (Cumulants.invQuadCov Δ K (fun _ _ _ _ => 0)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext l m
    simp [Cumulants.invQuadCov_gaussian, trace_mul_mul_comm (Δ l) (Δ m)]
  set D : Matrix n n ℝ := ∑ l, x l • Δ l
  have hDs : Dᵀ = D := by simp [D, Matrix.transpose_sum, hΔs]
  have hKs : Kᵀ = K := hK.isHermitian.eq
  have expand : star x ⬝ᵥ (Cumulants.invQuadCov Δ K (fun _ _ _ _ => 0) *ᵥ x)
      = 2 * ∑ i, ∑ j, (D * K * D) i j * K i j := by
    have : trace (D * K * D * K) = ∑ i, ∑ j, (D * K * D) i j * K i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := D * K * D)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← congrFun (congrFun hKs i) j, Matrix.transpose_apply]
    rw [← this]
    simp only [D, dotProduct, mulVec, Cumulants.invQuadCov_gaussian, star_trivial,
      Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [expand]
  have hP : (D * K * D).PosSemidef := by
    have := hK.posSemidef.conjTranspose_mul_mul_same D
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hDs] at this
  have := sum_mul_nonneg_of_posSemidef hP hK.posSemidef
  linarith

omit [DecidableEq L] in
/-- **MINQUE at the true `K` is Loewner-minimal with zero fourth cumulants**: for any symmetric
invariant estimator matrices `𝒬` with the same Henderson matrix as MINQUE-type ones `𝓜`,
`Γ(𝒬) − Γ(𝓜)` is positive semidefinite (`Γ = Cov(θ̂)` when the fourth cumulants vanish).
Classical under normality (Rao 1971; LaMotte 1973: MINQUE at the true values is BIQUE). -/
theorem minque_loewner_min {K : Matrix n n ℝ} (hK : K.PosDef) (X : Matrix n q ℝ)
    (V : L → Matrix n n ℝ) {E M : L → Matrix n n ℝ}
    (hEs : ∀ l, (E l)ᵀ = E l) (hEX : ∀ l, E l * X = 0)
    (hMs : ∀ l, (M l)ᵀ = M l) (hMX : ∀ l, M l * X = 0)
    (c : Matrix L L ℝ) (hM : ∀ l, M l = ∑ k, c l k • (residK K X * V k * residK K X))
    (hH : hendersonMat E V = hendersonMat M V) :
    (Cumulants.invQuadCov E K (fun _ _ _ _ => 0)
      - Cumulants.invQuadCov M K (fun _ _ _ _ => 0)).PosSemidef := by
  rw [invQuadCov_pythagoras ((isUnit_iff_isUnit_det K).mp hK.isUnit) X V hEs hEX hMs hMX c hM hH, add_sub_cancel_left]
  exact posSemidef_invQuadCov_gaussian hK fun l => by
    simp [Matrix.transpose_sub, hEs, hMs]

omit [DecidableEq L] in
/-- **The plug-in's first-order variance term `g₃ = Σₗₘ Gₗₘ Cov(θ̂ₗ, θ̂ₘ)` is smallest for MINQUE
at the true `K`** when the fourth cumulants vanish, for every positive semidefinite `G` (e.g.
`Gₗₘ = gₗᵀKgₘ` for any target). With `κ₄ = 0` the cross term `2E[AB]` is 0 for every invariant
fit (Finding 109), so MINQUE minimizes the whole first-order excess. -/
theorem minque_g3_min {K : Matrix n n ℝ} (hK : K.PosDef) (X : Matrix n q ℝ)
    (V : L → Matrix n n ℝ) {E M : L → Matrix n n ℝ}
    (hEs : ∀ l, (E l)ᵀ = E l) (hEX : ∀ l, E l * X = 0)
    (hMs : ∀ l, (M l)ᵀ = M l) (hMX : ∀ l, M l * X = 0)
    (c : Matrix L L ℝ) (hM : ∀ l, M l = ∑ k, c l k • (residK K X * V k * residK K X))
    (hH : hendersonMat E V = hendersonMat M V) {G : Matrix L L ℝ} (hG : G.PosSemidef) :
    ∑ l, ∑ m, G l m * Cumulants.invQuadCov M K (fun _ _ _ _ => 0) l m
      ≤ ∑ l, ∑ m, G l m * Cumulants.invQuadCov E K (fun _ _ _ _ => 0) l m := by
  have := sum_mul_nonneg_of_posSemidef hG
    (minque_loewner_min hK X V hEs hEX hMs hMX c hM hH)
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib] at this
  linarith

/-- `RX = 0`. -/
lemma residK_mul_X {K : Matrix n n ℝ} (X : Matrix n q ℝ) (hW : IsUnit (Xᵀ * K⁻¹ * X).det) :
    residK K X * X = 0 := by
  rw [residK, Matrix.sub_mul]
  have : K⁻¹ * X * (Xᵀ * K⁻¹ * X)⁻¹ * Xᵀ * K⁻¹ * X
      = K⁻¹ * X * ((Xᵀ * K⁻¹ * X)⁻¹ * (Xᵀ * K⁻¹ * X)) := by simp only [Matrix.mul_assoc]
  rw [this, nonsing_inv_mul _ hW, Matrix.mul_one, sub_self]

/-- `R` is symmetric when `K` is. -/
lemma residK_transpose {K : Matrix n n ℝ} (hKs : Kᵀ = K) (X : Matrix n q ℝ) :
    (residK K X)ᵀ = residK K X := by
  have hKi : (K⁻¹)ᵀ = K⁻¹ := by rw [Matrix.transpose_nonsing_inv, hKs]
  have hW : ((Xᵀ * (K⁻¹ * X))⁻¹)ᵀ = (Xᵀ * (K⁻¹ * X))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_mul, hKi,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [residK, Matrix.transpose_sub, hKi]
  simp only [Matrix.transpose_mul, hKi, hW, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- **MINQUE at the true `K` minimizes the first-order variance term among all invariant
unbiased quadratic fits** (zero fourth cumulants): `𝓜 = hendersonEst (RVₖR)`, the estimator
matrices of MINQUE at `K`, against any symmetric invariant estimator matrices `𝒬` with
`⟨𝒬ₗ, Vₘ⟩ = [l = m]` (unbiased). -/
theorem minque_hendersonEst_g3_min {K : Matrix n n ℝ} (hK : K.PosDef) (X : Matrix n q ℝ)
    (hW : IsUnit (Xᵀ * K⁻¹ * X).det) (V : L → Matrix n n ℝ) (hVs : ∀ k, (V k)ᵀ = V k)
    (hH : IsUnit (hendersonMat (fun k => residK K X * V k * residK K X) V).det)
    {E : L → Matrix n n ℝ} (hEs : ∀ l, (E l)ᵀ = E l) (hEX : ∀ l, E l * X = 0)
    (hEV : hendersonMat E V = 1) {G : Matrix L L ℝ} (hG : G.PosSemidef) :
    ∑ l, ∑ m, G l m * Cumulants.invQuadCov
        (hendersonEst (fun k => residK K X * V k * residK K X) V) K (fun _ _ _ _ => 0) l m
      ≤ ∑ l, ∑ m, G l m * Cumulants.invQuadCov E K (fun _ _ _ _ => 0) l m := by
  have hKs : Kᵀ = K := hK.isHermitian.eq
  have hRs := residK_transpose hKs X
  refine minque_g3_min hK X V hEs hEX (fun l => ?_) (fun l => ?_)
    (hendersonMat (fun k => residK K X * V k * residK K X) V)⁻¹ (fun l => rfl)
    (by rw [hEV]; exact (hendersonMat_hendersonEst hH).symm) hG
  · simp only [Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.transpose_mul, hRs, hVs, Matrix.mul_assoc]
  · simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_assoc,
      residK_mul_X X hW, Matrix.mul_zero, smul_zero, Finset.sum_const_zero]

end Core
end Credibility
