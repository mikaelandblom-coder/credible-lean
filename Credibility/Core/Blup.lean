import Mathlib

/-!
# The best linear unbiased predictor for a general target, with fixed effects

Core level, extension (`notes/card-data.md`, Step 1). The data `x` are indexed by observed
cells `n`, with `K = Cov(x)`. The target is a random `Y` with `ℓ = Cov(x, Y)` and `v = Var Y`.
The means are fixed effects: `E x = Xβ` and `E Y = x₀ᵀβ` for an unknown `β` (one mean:
`X = 1`; a season: one `β` per calendar month). A linear predictor `dᵀx` is unbiased for every
`β` iff `Xᵀd = x₀`, and then its mean squared error is `dᵀKd - 2dᵀℓ + v`.

The best one has the universal-kriging (Goldberger 1962) weights
`d* = K⁻¹ℓ + K⁻¹X(XᵀK⁻¹X)⁻¹(x₀ - XᵀK⁻¹ℓ)`, and every other unbiased `d` loses exactly
`(d - d*)ᵀK(d - d*)`. Its own error is `v - ℓᵀK⁻¹ℓ + rᵀ(XᵀK⁻¹X)⁻¹r` with
`r = x₀ - XᵀK⁻¹ℓ`: the error with `β` known, plus the price of estimating `β`.

Second moments are given numbers here; the MSE of the level BLUP `Core.blupWeight` (`X = 1`, `ℓ = Lⱼ`, `v = Lⱼⱼ`) and
`CoreVector.linMse` (`X = U`, one mean per component) are special cases.
-/

open Matrix

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]

/-- The mean squared error `dᵀKd - 2dᵀℓ + v` of the linear predictor `dᵀx` of a target `Y`,
when `K = Cov(x)`, `ℓ = Cov(x, Y)`, `v = Var Y` and `dᵀx` is unbiased. -/
def predMse (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ) (d : n → ℝ) : ℝ :=
  d ⬝ᵥ (K *ᵥ d) - 2 * (d ⬝ᵥ ℓ) + v

omit [DecidableEq n] [DecidableEq q] in
/-- **Unbiasedness with fixed effects**: if `E x = Xβ` and `E Y = x₀ᵀβ`, then
`E(dᵀx) = E Y` for every `β` iff `Xᵀd = x₀`. -/
theorem unbiased_iff (X : Matrix n q ℝ) (x₀ : q → ℝ) (d : n → ℝ) :
    (∀ β : q → ℝ, d ⬝ᵥ (X *ᵥ β) = x₀ ⬝ᵥ β) ↔ Xᵀ *ᵥ d = x₀ := by
  classical
  simp only [dotProduct_mulVec, ← mulVec_transpose]
  refine ⟨fun h => funext fun i => ?_, fun h β => by rw [h]⟩
  simpa [dotProduct_single] using h (Pi.single i 1)

omit [DecidableEq n] in
/-- **Pythagoras for linear predictors**: if `d - e` is orthogonal to the gradient `Ke - ℓ`
at `e`, then `d` loses exactly `(d - e)ᵀK(d - e)` against `e`. Every optimum in this project,
restricted or not, is this identity at a solution of its normal equations. -/
theorem predMse_eq_add_of_orthogonal {K : Matrix n n ℝ} (hK : K.IsHermitian) (ℓ : n → ℝ)
    (v : ℝ) {d e : n → ℝ} (h : (d - e) ⬝ᵥ (K *ᵥ e - ℓ) = 0) :
    predMse K ℓ v d = predMse K ℓ v e + (d - e) ⬝ᵥ (K *ᵥ (d - e)) := by
  have hs : e ⬝ᵥ (K *ᵥ d) = d ⬝ᵥ (K *ᵥ e) := by
    have hsymm : Kᵀ = K := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hK
    rw [dotProduct_mulVec, ← hsymm, vecMul_transpose, hsymm, dotProduct_comm]
  simp only [predMse, mulVec_sub, dotProduct_sub, sub_dotProduct] at h ⊢
  linarith

omit [DecidableEq n] [DecidableEq q] in
/-- **Pythagoras with a design**: if `Ke - ℓ` lies in the column space of `X`
(the first-order condition), then any `d` with `Xᵀd = Xᵀe` loses exactly
`(d - e)ᵀK(d - e)` against `e`. -/
theorem predMse_eq_add_of_normal {K : Matrix n n ℝ} (hK : K.IsHermitian) (ℓ : n → ℝ) (v : ℝ)
    (X : Matrix n q ℝ) {e : n → ℝ} {c : q → ℝ} (he : K *ᵥ e - ℓ = X *ᵥ c) {d : n → ℝ}
    (hd : Xᵀ *ᵥ d = Xᵀ *ᵥ e) :
    predMse K ℓ v d = predMse K ℓ v e + (d - e) ⬝ᵥ (K *ᵥ (d - e)) :=
  -- `(d - e)ᵀ(Ke - ℓ) = (Xᵀ(d - e))ᵀc = 0`.
  predMse_eq_add_of_orthogonal hK ℓ v (by
    rw [he, dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, hd, sub_self, zero_dotProduct])

/-- The weights of the best linear unbiased predictor of `Y` (universal kriging):
`d* = K⁻¹ℓ + K⁻¹X(XᵀK⁻¹X)⁻¹(x₀ - XᵀK⁻¹ℓ)`. -/
noncomputable def blup (K : Matrix n n ℝ) (X : Matrix n q ℝ) (ℓ : n → ℝ) (x₀ : q → ℝ) :
    n → ℝ :=
  K⁻¹ *ᵥ (ℓ + X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))))

omit [DecidableEq q] in
/-- With `K ≻ 0` and `X` of full column rank, `XᵀK⁻¹X ≻ 0`. -/
theorem info_posDef {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) : (Xᵀ * K⁻¹ * X).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using hK.inv.conjTranspose_mul_mul_same hX

/-- The first-order condition from invertibility alone: `Kd* = ℓ + Xλ`,
`λ = (XᵀK⁻¹X)⁻¹(x₀ - XᵀK⁻¹ℓ)`. -/
theorem mulVec_blup_of_isUnit {K : Matrix n n ℝ} (hK : IsUnit K.det) (X : Matrix n q ℝ)
    (ℓ : n → ℝ) (x₀ : q → ℝ) :
    K *ᵥ blup K X ℓ x₀ = ℓ + X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))) := by
  rw [blup, mulVec_mulVec, mul_nonsing_inv _ hK, one_mulVec]

/-- The first-order condition: `Kd* - ℓ = X(XᵀK⁻¹X)⁻¹(x₀ - XᵀK⁻¹ℓ)`. -/
theorem mulVec_blup {K : Matrix n n ℝ} (hK : K.PosDef) (X : Matrix n q ℝ) (ℓ : n → ℝ)
    (x₀ : q → ℝ) :
    K *ᵥ blup K X ℓ x₀ - ℓ = X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))) := by
  rw [mulVec_blup_of_isUnit (isUnit_iff_ne_zero.2 hK.det_pos.ne'), add_sub_cancel_left]

/-- Unbiasedness from invertibility of `XᵀK⁻¹X` alone: `Xᵀd* = x₀`. -/
theorem transpose_mulVec_blup_of_isUnit {K : Matrix n n ℝ} {X : Matrix n q ℝ}
    (hM : IsUnit (Xᵀ * K⁻¹ * X).det) (ℓ : n → ℝ) (x₀ : q → ℝ) :
    Xᵀ *ᵥ blup K X ℓ x₀ = x₀ := by
  have h : Xᵀ *ᵥ (K⁻¹ *ᵥ (X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)))))
      = x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ) := by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  rw [blup, mulVec_add, mulVec_add, h, add_sub_cancel]

/-- The best predictor is unbiased: `Xᵀd* = x₀`. -/
theorem transpose_mulVec_blup {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (x₀ : q → ℝ) :
    Xᵀ *ᵥ blup K X ℓ x₀ = x₀ :=
  transpose_mulVec_blup_of_isUnit (isUnit_iff_ne_zero.2 (info_posDef hK hX).det_pos.ne') ℓ x₀

/-- **Uniqueness from invertibility alone**: weights with `Ke = ℓ + Xc` and `Xᵀe = x₀` are
the BLUP's, when `K` and `XᵀK⁻¹X` are invertible. -/
theorem eq_blup_of_isUnit {K : Matrix n n ℝ} (hK : IsUnit K.det) {X : Matrix n q ℝ}
    (hM : IsUnit (Xᵀ * K⁻¹ * X).det) {ℓ : n → ℝ} {x₀ : q → ℝ} {e : n → ℝ} {c : q → ℝ}
    (he : K *ᵥ e = ℓ + X *ᵥ c) (hex : Xᵀ *ᵥ e = x₀) : e = blup K X ℓ x₀ := by
  have he' : e = K⁻¹ *ᵥ (ℓ + X *ᵥ c) := by
    rw [← he, mulVec_mulVec, nonsing_inv_mul _ hK, one_mulVec]
  have hc : c = (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)) := by
    have h1 : (Xᵀ * K⁻¹ * X) *ᵥ c = x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ) := by
      rw [← hex, he', mulVec_add, mulVec_add, ← mulVec_mulVec, ← mulVec_mulVec]
      abel
    rw [← h1, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  rw [he', blup, hc]

/-- **MSE decomposition**: any unbiased weights `d` (`Xᵀd = x₀`) lose exactly
`(d - d*)ᵀK(d - d*)` against the best predictor. -/
theorem predMse_eq_blup_add {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) {d : n → ℝ}
    (hd : Xᵀ *ᵥ d = x₀) :
    predMse K ℓ v d = predMse K ℓ v (blup K X ℓ x₀)
      + (d - blup K X ℓ x₀) ⬝ᵥ (K *ᵥ (d - blup K X ℓ x₀)) :=
  predMse_eq_add_of_normal hK.isHermitian ℓ v X (mulVec_blup hK X ℓ x₀)
    (hd.trans (transpose_mulVec_blup hK hX ℓ x₀).symm)

/-- **The best linear unbiased predictor** of a general target with fixed effects:
`d*` has the smallest mean squared error among all weights with `Xᵀd = x₀`. -/
theorem blup_optimal {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) {d : n → ℝ}
    (hd : Xᵀ *ᵥ d = x₀) : predMse K ℓ v (blup K X ℓ x₀) ≤ predMse K ℓ v d := by
  rw [predMse_eq_blup_add hK hX ℓ v x₀ hd]
  have := hK.posSemidef.dotProduct_mulVec_nonneg (d - blup K X ℓ x₀)
  simp only [star_trivial] at this
  linarith

/-- …and it is the only one. -/
theorem blup_unique {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) {d : n → ℝ}
    (hd : Xᵀ *ᵥ d = x₀) (h : predMse K ℓ v d ≤ predMse K ℓ v (blup K X ℓ x₀)) :
    d = blup K X ℓ x₀ := by
  rw [predMse_eq_blup_add hK hX ℓ v x₀ hd] at h
  by_contra hne
  have := hK.dotProduct_mulVec_pos (x := d - blup K X ℓ x₀) (sub_ne_zero.mpr hne)
  simp only [star_trivial] at this
  linarith

/-- **The weights are linear in the target**: in `(ℓ, x₀)` jointly, for any `K` and `X`. A
target split as `rY₁ + Y₂` (covariances `rℓ₁ + ℓ₂`, means `rx₁ + x₂`) is predicted by
`r d*(ℓ₁, x₁) + d*(ℓ₂, x₂)`. -/
theorem blup_smul_add (K : Matrix n n ℝ) (X : Matrix n q ℝ) (r : ℝ) (ℓ₁ ℓ₂ : n → ℝ)
    (x₁ x₂ : q → ℝ) :
    blup K X (r • ℓ₁ + ℓ₂) (r • x₁ + x₂) = r • blup K X ℓ₁ x₁ + blup K X ℓ₂ x₂ := by
  simp only [blup, mulVec_add, mulVec_smul, mulVec_sub, smul_sub, smul_add]
  abel

/-- **The weights follow a change of units of the data**: for any invertible `A`, the data
`x' = Aᵀx` have `Cov(x') = AᵀKA`, design `AᵀX` and `Cov(x', Y) = Aᵀℓ`, and their best weights
are `A⁻¹d*`, so `d'ᵀx' = d*ᵀx`: the same predictor. No condition on `K` or `X` (the design is
rescaled with the data); `A` diagonal rescales each cell. -/
theorem blup_congr (K : Matrix n n ℝ) (X : Matrix n q ℝ) (ℓ : n → ℝ) (x₀ : q → ℝ)
    {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    blup (Aᵀ * K * A) (Aᵀ * X) (Aᵀ *ᵥ ℓ) x₀ = A⁻¹ *ᵥ blup K X ℓ x₀ := by
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hinv : (Aᵀ * K * A)⁻¹ = A⁻¹ * K⁻¹ * Aᵀ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hc : Aᵀ⁻¹ * Aᵀ = 1 := nonsing_inv_mul _ hAt
  have hc' : A * A⁻¹ = 1 := mul_nonsing_inv _ hA
  have h1 : (Aᵀ * K * A)⁻¹ *ᵥ (Aᵀ *ᵥ ℓ) = A⁻¹ *ᵥ (K⁻¹ *ᵥ ℓ) := by
    rw [hinv, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hc, Matrix.mul_one,
      ← mulVec_mulVec]
  have h2 : (Aᵀ * X)ᵀ * (Aᵀ * K * A)⁻¹ * (Aᵀ * X) = Xᵀ * K⁻¹ * X := by
    rw [hinv, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᵀ⁻¹ Aᵀ X, hc, Matrix.one_mul, ← Matrix.mul_assoc A A⁻¹, hc',
      Matrix.one_mul]
  have h3 : (Aᵀ * X)ᵀ *ᵥ (A⁻¹ *ᵥ (K⁻¹ *ᵥ ℓ)) = Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ) := by
    rw [transpose_mul, transpose_transpose, mulVec_mulVec, Matrix.mul_assoc, hc',
      Matrix.mul_one]
  have h4 : ∀ u : q → ℝ, (Aᵀ * X) *ᵥ u = Aᵀ *ᵥ (X *ᵥ u) := fun u => (mulVec_mulVec _ _ _).symm
  rw [blup, h1, h2, h3, blup, hinv, h4, ← mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
    Matrix.mul_assoc, hc, Matrix.mul_one, ← mulVec_mulVec]

omit [DecidableEq n] [DecidableEq q] in
/-- **The error follows the same change of units**: for any `A` (invertible or not), the weights
`d'` on `x' = Aᵀx` (`Cov(x') = AᵀKA`, `Cov(x', Y) = Aᵀℓ`) have the error of the weights `Ad'`
on `x`, since `d'ᵀx' = (Ad')ᵀx`. With `blup_congr`, the best predictor's error is unchanged. -/
theorem predMse_congr (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ) (A : Matrix n n ℝ) (d : n → ℝ) :
    predMse (Aᵀ * K * A) (Aᵀ *ᵥ ℓ) v d = predMse K ℓ v (A *ᵥ d) := by
  simp only [predMse, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Unbiased weights that satisfy the first-order condition (`Ke - ℓ` in the column space of
`X`) are the best predictor's weights. -/
theorem eq_blup_of_normal {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (x₀ : q → ℝ) {e : n → ℝ} {c : q → ℝ}
    (he : K *ᵥ e - ℓ = X *ᵥ c) (hex : Xᵀ *ᵥ e = x₀) : e = blup K X ℓ x₀ :=
  eq_blup_of_isUnit (isUnit_iff_ne_zero.2 hK.det_pos.ne')
    (isUnit_iff_ne_zero.2 (info_posDef hK hX).det_pos.ne') (by rw [← he, add_sub_cancel]) hex

/-- **Adding the design to the target does not move the weights**: `Cov(x, Y)` and
`Cov(x, Y) + Xw` give the same best weights, since the first-order condition `Kd - ℓ = Xγ`
absorbs `Xw` into `γ` (for `X = 1`, `blup_add_const_one`). -/
theorem blup_add_mulVec {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (w x₀ : q → ℝ) :
    blup K X (ℓ + X *ᵥ w) x₀ = blup K X ℓ x₀ := by
  refine (eq_blup_of_normal hK hX _ x₀ (c := (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)) - w)
    ?_ (transpose_mulVec_blup hK hX ℓ x₀)).symm
  rw [mulVec_sub, ← mulVec_blup hK X ℓ x₀]
  abel

/-- **A target confounded with the fixed effects gets zero weights**: with target mean `0`,
the predictor is `0` iff `ℓ = Xu` for some `u`, i.e. `Cov(x, Y)` lies in the column space of the
design (e.g. the same covariance with every cell when `X = 1`). -/
theorem blup_eq_zero_iff {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) :
    blup K X ℓ 0 = 0 ↔ ∃ u, ℓ = X *ᵥ u := by
  constructor
  · intro h
    refine ⟨-((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (0 - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))), ?_⟩
    have := mulVec_blup hK X ℓ 0
    rw [h, mulVec_zero, zero_sub] at this
    rw [mulVec_neg, ← this, neg_neg]
  · rintro ⟨u, rfl⟩
    refine (eq_blup_of_normal hK hX _ 0 (c := -u) ?_ ?_).symm
    · rw [mulVec_zero, zero_sub, mulVec_neg]
    · rw [mulVec_zero]

omit [DecidableEq n] [DecidableEq q] in
/-- Relabelling the cells by `σ` does not change the error when `K` and `ℓ` are unchanged
by it. -/
theorem predMse_comp_equiv {K : Matrix n n ℝ} {ℓ : n → ℝ} (v : ℝ) (σ : n ≃ n)
    (hKσ : ∀ i j, K (σ i) (σ j) = K i j) (hℓσ : ∀ i, ℓ (σ i) = ℓ i) (d : n → ℝ) :
    predMse K ℓ v (d ∘ σ) = predMse K ℓ v d := by
  have h1 : (d ∘ σ) ⬝ᵥ (K *ᵥ (d ∘ σ)) = d ⬝ᵥ (K *ᵥ d) := by
    simp only [dotProduct, mulVec, Function.comp]
    rw [← Equiv.sum_comp σ (fun i => d i * ∑ j, K i j * d j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ (fun j => K (σ i) j * d j)]
    simp only [hKσ]
  have h2 : (d ∘ σ) ⬝ᵥ ℓ = d ⬝ᵥ ℓ := by
    simp only [dotProduct, Function.comp]
    rw [← Equiv.sum_comp σ (fun i => d i * ℓ i)]
    simp only [hℓσ]
  rw [predMse, predMse, h1, h2]

/-- **Symmetry is inherited**: if relabelling the cells by `σ` leaves `K`, `ℓ` and the rows
of the design unchanged, it leaves the best weights unchanged: `d*(σ i) = d*(i)`. -/
theorem blup_comp_equiv {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (x₀ : q → ℝ) (σ : n ≃ n)
    (hKσ : ∀ i j, K (σ i) (σ j) = K i j) (hℓσ : ∀ i, ℓ (σ i) = ℓ i)
    (hXσ : ∀ i, X (σ i) = X i) :
    blup K X ℓ x₀ ∘ σ = blup K X ℓ x₀ := by
  have hu : Xᵀ *ᵥ (blup K X ℓ x₀ ∘ σ) = x₀ := by
    refine Eq.trans ?_ (transpose_mulVec_blup hK hX ℓ x₀)
    funext k
    simp only [mulVec, dotProduct, transpose_apply, Function.comp]
    rw [← Equiv.sum_comp σ (fun i => X i k * blup K X ℓ x₀ i)]
    simp only [hXσ]
  exact blup_unique hK hX ℓ 0 x₀ hu (predMse_comp_equiv 0 σ hKσ hℓσ _).le

/-- **Its error**: `MSE(d*) = v - ℓᵀK⁻¹ℓ + rᵀ(XᵀK⁻¹X)⁻¹r` with `r = x₀ - XᵀK⁻¹ℓ`. The first
two terms are the error of the best linear predictor when `β` is known; the last is the
price of estimating `β`. -/
theorem predMse_blup {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) :
    predMse K ℓ v (blup K X ℓ x₀)
      = v - ℓ ⬝ᵥ (K⁻¹ *ᵥ ℓ)
        + (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)) ⬝ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))) := by
  set r := x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)
  set g := (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ r
  set d := blup K X ℓ x₀ with hd
  have hKd : K *ᵥ d = ℓ + X *ᵥ g := by rw [← mulVec_blup hK X ℓ x₀]; abel
  -- `dᵀXg = (Xᵀd)ᵀg = x₀ᵀg`.
  have h1 : d ⬝ᵥ (X *ᵥ g) = x₀ ⬝ᵥ g := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mulVec_blup hK hX]
  -- `dᵀℓ = ℓᵀK⁻¹ℓ + gᵀXᵀK⁻¹ℓ`, by symmetry of `K⁻¹`.
  have hsymm : (K⁻¹)ᵀ = K⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hK.inv.isHermitian
  have h2 : d ⬝ᵥ ℓ = ℓ ⬝ᵥ (K⁻¹ *ᵥ ℓ) + g ⬝ᵥ (Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)) := by
    have hb : d = K⁻¹ *ᵥ ℓ + K⁻¹ *ᵥ (X *ᵥ g) := by rw [hd, blup, mulVec_add]
    have h3 : (K⁻¹ *ᵥ (X *ᵥ g)) ⬝ᵥ ℓ = g ⬝ᵥ (Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_mulVec,
        ← mulVec_transpose, dotProduct_comm]
    rw [hb, add_dotProduct, h3, dotProduct_comm (K⁻¹ *ᵥ ℓ)]
  have hr : g ⬝ᵥ r = r ⬝ᵥ g := dotProduct_comm _ _
  simp only [predMse, hKd, dotProduct_add, h1, h2] at hr ⊢
  simp only [r, sub_dotProduct, dotProduct_comm g] at hr ⊢
  linarith

/-- **The premium form** (book, `cor:formula`): `d*ᵀy = x₀ᵀβ̂ + ℓᵀK⁻¹(y - Xβ̂)` for every data
vector `y`, with `β̂ = (XᵀK⁻¹X)⁻¹XᵀK⁻¹y`. It needs only a symmetric `K`; the inverses are the
matrix inverses, so the statement means what it says when `K` and `XᵀK⁻¹X` are invertible. -/
theorem blup_dotProduct {K : Matrix n n ℝ} (hK : K.IsHermitian) (X : Matrix n q ℝ) (ℓ : n → ℝ)
    (x₀ : q → ℝ) (y : n → ℝ) :
    blup K X ℓ x₀ ⬝ᵥ y
      = x₀ ⬝ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (K⁻¹ *ᵥ y)))
        + ℓ ⬝ᵥ (K⁻¹ *ᵥ (y - X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (K⁻¹ *ᵥ y))))) := by
  have hKi : (K⁻¹)ᵀ = K⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hK.inv
  have hM : ((Xᵀ * K⁻¹ * X)⁻¹)ᵀ = (Xᵀ * K⁻¹ * X)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hKi,
      Matrix.mul_assoc]
  have hs : ∀ a b : n → ℝ, (K⁻¹ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (K⁻¹ *ᵥ b) := fun a b => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hKi, dotProduct_comm]
  set β := (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (K⁻¹ *ᵥ y)) with hβ
  set r := x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ) with hr
  -- `(K⁻¹XM⁻¹r)ᵀy = rᵀβ̂`
  have h1 : (K⁻¹ *ᵥ (X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ r))) ⬝ᵥ y = r ⬝ᵥ β := by
    have hX : ∀ (a : q → ℝ) (b : n → ℝ), (X *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Xᵀ *ᵥ b) := fun a b => by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have hMs : ∀ a b : q → ℝ, ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ b) :=
      fun a b => by rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
    rw [hs, hX, hMs, hβ]
  have h2 : r ⬝ᵥ β = x₀ ⬝ᵥ β - ℓ ⬝ᵥ (K⁻¹ *ᵥ (X *ᵥ β)) := by
    rw [hr, sub_dotProduct, ← hs ℓ, mulVec_transpose, ← dotProduct_mulVec]
  rw [blup, mulVec_add, add_dotProduct, ← hr, h1, h2, hs, mulVec_sub, dotProduct_sub]
  ring

/-! ### Misspecified weights: the loss is bounded by the misfit of the first-order condition

The best weights satisfy `Kd* - ℓ ∈ col(X)`. Any unbiased `d` misses this by
`g = Kd - ℓ - Xc` (any `c`), and loses at most `Σₚ gₚ²/Nₚ` for any positive diagonal `N ⪯ K`
(e.g. the process noise). For weights fitted under a wrong `(K', ℓ')`, `g` is the error in
`(K, ℓ)` applied to them: `g = (K - K')d' - (ℓ - ℓ')`. -/

/-- **The loss of any unbiased weights is at most the misfit of the first-order condition**:
if `Xᵀd = x₀`, then for any `c` and any positive diagonal `N` with `K - diag(N) ⪰ 0`,
`MSE(d) - MSE(d*) ≤ Σₚ gₚ²/Nₚ` with `g = Kd - ℓ - Xc`. With `N` the process noise
`s²/w`, each cell's misfit counts with its volume over its within variance. -/
theorem predMse_sub_blup_le {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) {d : n → ℝ}
    (hd : Xᵀ *ᵥ d = x₀) (c : q → ℝ) {N : n → ℝ} (hN : ∀ p, 0 < N p)
    (hKN : (K - diagonal N).PosSemidef) :
    predMse K ℓ v d - predMse K ℓ v (blup K X ℓ x₀)
      ≤ ∑ p, (K *ᵥ d - ℓ - X *ᵥ c) p ^ 2 / N p := by
  set e := blup K X ℓ x₀
  set g := K *ᵥ d - ℓ - X *ᵥ c
  set u := d - e
  rw [predMse_eq_blup_add hK hX ℓ v x₀ hd, add_sub_cancel_left]
  -- `uᵀKu = uᵀg`: `Ku = g + X(c - c*)` and `Xᵀu = 0`.
  have hXu : Xᵀ *ᵥ u = 0 := by
    rw [mulVec_sub, hd, transpose_mulVec_blup hK hX, sub_self]
  have hKu : K *ᵥ u = g + X *ᵥ (c - (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))) := by
    have h := mulVec_blup hK X ℓ x₀
    rw [mulVec_sub, mulVec_sub]
    simp only [g, e] at h ⊢
    rw [mulVec_sub] at h ⊢
    rw [← h]; abel
  have h1 : u ⬝ᵥ (K *ᵥ u) = u ⬝ᵥ g := by
    rw [hKu, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, hXu, zero_dotProduct,
      add_zero]
  -- `uᵀKu ≥ Σ Nₚuₚ²`.
  have h2 : ∑ p, N p * u p ^ 2 ≤ u ⬝ᵥ (K *ᵥ u) := by
    have := hKN.dotProduct_mulVec_nonneg u
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at this
    have e2 : u ⬝ᵥ (diagonal N *ᵥ u) = ∑ p, N p * u p ^ 2 := by
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith
  -- `2uᵀg ≤ Σ Nₚuₚ² + Σ gₚ²/Nₚ`.
  have h3 : 2 * (u ⬝ᵥ g) ≤ ∑ p, N p * u p ^ 2 + ∑ p, g p ^ 2 / N p := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have h : 0 ≤ (N p * u p - g p) ^ 2 / N p := div_nonneg (sq_nonneg _) (hN p).le
    have e : (N p * u p - g p) ^ 2 / N p = N p * u p ^ 2 + g p ^ 2 / N p - 2 * (u p * g p) := by
      field_simp [(hN p).ne']; ring
    linarith
  linarith

/-- **Weights fitted under a wrong model**: the best weights `d'` for `(K', ℓ')`, used where the
truth is `(K, ℓ)`, lose at most `Σₚ gₚ²/Nₚ` with `g = (K - K')d' - (ℓ - ℓ')`: the error in
the second moments applied to the weights used (`predMse_sub_blup_le` with the first-order
condition of `d'`). -/
theorem predMse_sub_blup_le_of_misspec {K K' : Matrix n n ℝ} (hK : K.PosDef) (hK' : K'.PosDef)
    {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec) (ℓ ℓ' : n → ℝ) (v : ℝ)
    (x₀ : q → ℝ) {N : n → ℝ} (hN : ∀ p, 0 < N p) (hKN : (K - diagonal N).PosSemidef) :
    predMse K ℓ v (blup K' X ℓ' x₀) - predMse K ℓ v (blup K X ℓ x₀)
      ≤ ∑ p, ((K - K') *ᵥ blup K' X ℓ' x₀ - (ℓ - ℓ')) p ^ 2 / N p := by
  have h := predMse_sub_blup_le hK hX ℓ v x₀ (transpose_mulVec_blup hK' hX ℓ' x₀)
    ((Xᵀ * K'⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K'⁻¹ *ᵥ ℓ'))) hN hKN
  have hg : K *ᵥ blup K' X ℓ' x₀ - ℓ - X *ᵥ ((Xᵀ * K'⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K'⁻¹ *ᵥ ℓ')))
      = (K - K') *ᵥ blup K' X ℓ' x₀ - (ℓ - ℓ') := by
    rw [← mulVec_blup hK' X ℓ' x₀, sub_mulVec]; abel
  rwa [hg] at h

/-! ### Restricted predictors: nested designs and aggregated data

A finer design (`X₂`, e.g. one mean per calendar month) has more unbiasedness constraints
than a coarser one (`X₁ = X₂M`, e.g. one common mean). The fine predictor is the coarse one
iff the coarse `d*` already meets the fine constraints; otherwise it costs more when the
coarse model holds. A predictor from aggregated data `Aᵀx` (e.g. annual totals) is the
predictor with weights `Ac` on `x`: it is never better than `d*`, and as good only when
`d*` has that form. -/

omit [DecidableEq n] [DecidableEq q] in
/-- **Aggregated data**: the predictor `cᵀ(Aᵀx)` from aggregated data has the mean squared
error of the weights `Ac` on `x`: `mse_{AᵀKA, Aᵀℓ}(c) = mse_{K, ℓ}(Ac)`. It is unbiased for
the aggregated design `AᵀX` iff `Ac` is unbiased for `X`. -/
theorem predMse_mulVec {m : Type*} [Fintype m] (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ)
    (A : Matrix n m ℝ) (c : m → ℝ) :
    predMse (Aᵀ * K * A) (Aᵀ *ᵥ ℓ) v c = predMse K ℓ v (A *ᵥ c) := by
  have hT : ∀ w : n → ℝ, c ⬝ᵥ (Aᵀ *ᵥ w) = (A *ᵥ c) ⬝ᵥ w := fun w => by
    rw [dotProduct_mulVec, vecMul_transpose]
  simp only [predMse, ← mulVec_mulVec, hT]

omit [Fintype q] [DecidableEq n] [DecidableEq q] in
/-- `(AᵀX)ᵀc = Xᵀ(Ac)`: the aggregated predictor is unbiased iff its weights on `x` are. -/
theorem transpose_mul_mulVec {m : Type*} [Fintype m] (X : Matrix n q ℝ) (A : Matrix n m ℝ)
    (c : m → ℝ) : (Aᵀ * X)ᵀ *ᵥ c = Xᵀ *ᵥ (A *ᵥ c) := by
  rw [transpose_mul, transpose_transpose, mulVec_mulVec]

/-- **Aggregation never helps with known covariances**: any unbiased predictor from
aggregated data `Aᵀx` has at least the mean squared error of the best predictor from `x`. -/
theorem predMse_blup_le_aggregate {m : Type*} [Fintype m] {K : Matrix n n ℝ} (hK : K.PosDef)
    {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ)
    (A : Matrix n m ℝ) {c : m → ℝ} (hc : (Aᵀ * X)ᵀ *ᵥ c = x₀) :
    predMse K ℓ v (blup K X ℓ x₀) ≤ predMse (Aᵀ * K * A) (Aᵀ *ᵥ ℓ) v c := by
  rw [predMse_mulVec]
  exact blup_optimal hK hX ℓ v x₀ (by rw [← transpose_mul_mulVec]; exact hc)

/-- …and it is as good only when `d* = Ac`: the aggregated predictor loses exactly
`(Ac - d*)ᵀK(Ac - d*)`. -/
theorem predMse_aggregate_eq_blup_add {m : Type*} [Fintype m] {K : Matrix n n ℝ}
    (hK : K.PosDef) {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ)
    (x₀ : q → ℝ) (A : Matrix n m ℝ) {c : m → ℝ} (hc : (Aᵀ * X)ᵀ *ᵥ c = x₀) :
    predMse (Aᵀ * K * A) (Aᵀ *ᵥ ℓ) v c = predMse K ℓ v (blup K X ℓ x₀)
      + (A *ᵥ c - blup K X ℓ x₀) ⬝ᵥ (K *ᵥ (A *ᵥ c - blup K X ℓ x₀)) := by
  rw [predMse_mulVec]
  exact predMse_eq_blup_add hK hX ℓ v x₀ (by rw [← transpose_mul_mulVec]; exact hc)

/-- **An exact test for lossless aggregation** (article 3, Theorem 3.1(iii)): if the target and
the design lie in the range of `B` (`ℓ = Bl`, `X = BN`) and `AᵀB` is invertible, the best
predictor from the aggregated data `Aᵀx`, lifted to `x` as `Ac*`, is the best predictor from `x`
iff `K(Ac*)` lies in the range of `B` too. For cohort means (`B` the cohort indicator) this says:
`K(Ac*)` is constant over each cohort's periods. -/
theorem blup_eq_mulVec_blup_aggregate_iff {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec)
    (ℓ : n → ℝ) (x₀ : q → ℝ) {A B : Matrix n m ℝ} {l : m → ℝ} {N : Matrix m q ℝ}
    (hℓ : ℓ = B *ᵥ l) (hXB : X = B * N) (hAB : IsUnit (Aᵀ * B)) :
    blup K X ℓ x₀ = A *ᵥ blup (Aᵀ * K * A) (Aᵀ * X) (Aᵀ *ᵥ ℓ) x₀
      ↔ ∃ g, K *ᵥ (A *ᵥ blup (Aᵀ * K * A) (Aᵀ * X) (Aᵀ *ᵥ ℓ) x₀) = B *ᵥ g := by
  set c := blup (Aᵀ * K * A) (Aᵀ * X) (Aᵀ *ᵥ ℓ) x₀
  constructor
  · -- the cell first-order condition: `Kd* = ℓ + Xλ = B(l + Nλ)`
    intro h
    refine ⟨l + N *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))), ?_⟩
    rw [← h, mulVec_add, mulVec_mulVec, ← hXB, ← hℓ, ← sub_eq_iff_eq_add']
    exact mulVec_blup hK X ℓ x₀
  rintro ⟨g, hg⟩
  have hABinj : Function.Injective (Aᵀ * B).mulVec :=
    (Matrix.mulVec_injective_iff_isUnit).2 hAB
  -- `A` has full column rank, so `AᵀKA ≻ 0`
  have hA : Function.Injective A.mulVec := by
    intro u w h
    have hT : IsUnit (Aᵀ * B)ᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).1 hAB
    apply Matrix.mulVec_injective_iff_isUnit.2 hT
    simp only [transpose_mul, transpose_transpose, ← mulVec_mulVec, h]
  have hK' : (Aᵀ * K * A).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same hA
  -- `AᵀX = (AᵀB)N` has full column rank
  have hN : Function.Injective N.mulVec := by
    intro u w h
    apply hX
    simp only [hXB, ← mulVec_mulVec, h]
  have hX' : Function.Injective (Aᵀ * X).mulVec := by
    intro u w h
    apply hN; apply hABinj
    simpa only [hXB, ← Matrix.mul_assoc, ← mulVec_mulVec] using h
  set γ := ((Aᵀ * X)ᵀ * (Aᵀ * K * A)⁻¹ * (Aᵀ * X))⁻¹ *ᵥ
    (x₀ - (Aᵀ * X)ᵀ *ᵥ ((Aᵀ * K * A)⁻¹ *ᵥ (Aᵀ *ᵥ ℓ)))
  have hfoc : (Aᵀ * K * A) *ᵥ c - Aᵀ *ᵥ ℓ = (Aᵀ * X) *ᵥ γ :=
    mulVec_blup hK' (Aᵀ * X) (Aᵀ *ᵥ ℓ) x₀
  clear_value γ
  -- the aggregated first-order condition is `AᵀB(g - l - Nγ) = 0`
  have hgl : g - l = N *ᵥ γ := by
    have e1 : (Aᵀ * K * A) *ᵥ c = (Aᵀ * B) *ᵥ g := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hg, mulVec_mulVec]
    have e2 : Aᵀ *ᵥ ℓ = (Aᵀ * B) *ᵥ l := by rw [hℓ, mulVec_mulVec]
    have e3 : (Aᵀ * X) *ᵥ γ = (Aᵀ * B) *ᵥ (N *ᵥ γ) := by
      rw [hXB, mulVec_mulVec, Matrix.mul_assoc]
    rw [e1, e2, e3, ← mulVec_sub] at hfoc
    exact hABinj hfoc
  refine (eq_blup_of_normal hK hX ℓ x₀ (c := γ) ?_ ?_).symm
  · rw [hg, hℓ, ← mulVec_sub, hgl, hXB, mulVec_mulVec]
  · rw [← transpose_mul_mulVec]; exact transpose_mulVec_blup hK' hX' _ x₀

/-- **Lossless aggregation**: if `KA = BM`, `ℓ = Bl` and `X = BN` (covariances, target and
design lie in the range of `B`) and `AᵀB` is invertible, the best predictor from the aggregated
data `Aᵀx` lifts to the best predictor from `x`: `d* = A c*`. E.g. development-triangle cells
with variance proportional to the pattern reduce to the years' chain-ladder ultimates
(`notes/ultimates-pricing.md` §3). The case `K(Ac*) = B(Mc*)` of
`blup_eq_mulVec_blup_aggregate_iff`. -/
theorem blup_eq_mulVec_blup_aggregate {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec)
    (ℓ : n → ℝ) (x₀ : q → ℝ) {A B : Matrix n m ℝ} {M : Matrix m m ℝ} {l : m → ℝ}
    {N : Matrix m q ℝ} (hKA : K * A = B * M) (hℓ : ℓ = B *ᵥ l) (hXB : X = B * N)
    (hAB : IsUnit (Aᵀ * B)) :
    blup K X ℓ x₀ = A *ᵥ blup (Aᵀ * K * A) (Aᵀ * X) (Aᵀ *ᵥ ℓ) x₀ :=
  (blup_eq_mulVec_blup_aggregate_iff hK hX ℓ x₀ hℓ hXB hAB).2
    ⟨M *ᵥ _, by rw [mulVec_mulVec, hKA, ← mulVec_mulVec]⟩

/-- …so under the same conditions the aggregated best predictor loses nothing: the excess
`(Ac* - d*)ᵀK(Ac* - d*)` of `predMse_aggregate_eq_blup_add` is `0`. -/
theorem predMse_blup_aggregate_eq {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec)
    (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) {A B : Matrix n m ℝ} {M : Matrix m m ℝ} {l : m → ℝ}
    {N : Matrix m q ℝ} (hKA : K * A = B * M) (hℓ : ℓ = B *ᵥ l) (hXB : X = B * N)
    (hAB : IsUnit (Aᵀ * B)) :
    predMse (Aᵀ * K * A) (Aᵀ *ᵥ ℓ) v (blup (Aᵀ * K * A) (Aᵀ * X) (Aᵀ *ᵥ ℓ) x₀)
      = predMse K ℓ v (blup K X ℓ x₀) := by
  have h := blup_eq_mulVec_blup_aggregate hK hX ℓ x₀ hKA hℓ hXB hAB
  rw [predMse_mulVec, ← h]

/-- **When a compression keeps the best predictor of every target** (article 3, Theorem 3.1(iv)):
let the design lie in the range of `B` (`X = BN`) and `AᵀB` be invertible. The best predictor
from the compressed data `Aᵀx`, lifted to `x` as `Ac*`, is the best predictor from `x` for every
target whose covariances with `x` lie in the range of `B` (`ℓ = Bl`), and every target mean
`x₀`, iff `KA` lies in the range of `B` (`KA = BM`). Equivalently `K⁻¹B = AC`: `K⁻¹` maps the
targets' span into the compression's columns, the column-space form of linear prediction
sufficiency (Isotalo and Puntanen 2006), here for a whole family at once. Instances: cohort
means (`B` the cohort indicator: `KA` constant over each cohort's periods,
`blup_cells_eq_cohortAgg_mulVec_forall_iff`) and chain-ladder ultimates (`B` the year
indicator scaled by volume and pattern, `UltimatesPricing.blup_cells_eq_clMat_mulVec_blup`).
The "if" part is `blup_eq_mulVec_blup_aggregate`; for "only if", the target `ℓ = Bl` with mean
`XᵀK⁻¹ℓ` has best weights `K⁻¹ℓ`, which must lie in the range of `A`. -/
theorem blup_eq_mulVec_blup_aggregate_forall_iff {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec)
    {A B : Matrix n m ℝ} {N : Matrix m q ℝ} (hXB : X = B * N) (hAB : IsUnit (Aᵀ * B)) :
    (∀ (l : m → ℝ) (x₀ : q → ℝ), blup K X (B *ᵥ l) x₀
        = A *ᵥ blup (Aᵀ * K * A) (Aᵀ * X) (Aᵀ *ᵥ (B *ᵥ l)) x₀)
      ↔ ∃ M : Matrix m m ℝ, K * A = B * M := by
  refine ⟨fun h => ?_, fun ⟨M, hKA⟩ l x₀ =>
    blup_eq_mulVec_blup_aggregate hK hX (B *ᵥ l) x₀ hKA rfl hXB hAB⟩
  have hKu : IsUnit K.det := isUnit_iff_ne_zero.2 hK.det_pos.ne'
  -- the target `Beⱼ` with mean `XᵀK⁻¹Beⱼ` has best weights `K⁻¹Beⱼ`; they lie in the range of `A`
  set c : m → m → ℝ := fun j => blup (Aᵀ * K * A) (Aᵀ * X) (Aᵀ *ᵥ (B *ᵥ Pi.single j 1))
    (Xᵀ *ᵥ (K⁻¹ *ᵥ (B *ᵥ Pi.single j 1))) with hc
  have hcol : ∀ j, K⁻¹ *ᵥ (B *ᵥ Pi.single j 1) = A *ᵥ c j := by
    intro j
    rw [hc, ← h, blup, sub_self, mulVec_zero, mulVec_zero, add_zero]
  set C : Matrix m m ℝ := Matrix.of fun i j => c j i with hC
  have hKB : K⁻¹ * B = A * C := by
    ext i j
    have := congrFun (hcol j) i
    rw [mulVec_mulVec, mulVec_single_one, Matrix.col_apply] at this
    rw [this]
    simp [hC, Matrix.mul_apply, mulVec, dotProduct]
  -- so `B = KAC`, and `AᵀB = (AᵀKA)C` invertible makes `C` invertible
  have hB : B = K * A * C := by
    rw [Matrix.mul_assoc, ← hKB, ← Matrix.mul_assoc, mul_nonsing_inv _ hKu, Matrix.one_mul]
  have hCu : IsUnit C := by
    have : Aᵀ * B = (Aᵀ * K * A) * C := by rw [hB]; simp only [Matrix.mul_assoc]
    rw [this] at hAB
    exact isUnit_of_mul_isUnit_right hAB
  refine ⟨C⁻¹, ?_⟩
  rw [hB, Matrix.mul_assoc, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det C).1 hCu),
    Matrix.mul_one]

/-- **Nested designs** (a Kruskal-type condition): if the coarse design is `X₁ = X₂M` with
`x₀₁ = Mᵀx₀₂`, the fine predictor equals the coarse one iff the coarse `d*` meets the fine
constraints `X₂ᵀd = x₀₂`. -/
theorem blup_eq_blup_iff_of_nested {r : Type*} [Fintype r] [DecidableEq r] {K : Matrix n n ℝ}
    (hK : K.PosDef) {X₂ : Matrix n q ℝ} (hX₂ : Function.Injective X₂.mulVec)
    (M : Matrix q r ℝ) (ℓ : n → ℝ) (x₀₂ : q → ℝ) :
    blup K X₂ ℓ x₀₂ = blup K (X₂ * M) ℓ (Mᵀ *ᵥ x₀₂)
      ↔ X₂ᵀ *ᵥ blup K (X₂ * M) ℓ (Mᵀ *ᵥ x₀₂) = x₀₂ := by
  refine ⟨fun h => h ▸ transpose_mulVec_blup hK hX₂ ℓ x₀₂, fun h => ?_⟩
  refine (eq_blup_of_normal hK hX₂ ℓ x₀₂ (c := M *ᵥ
    (((X₂ * M)ᵀ * K⁻¹ * (X₂ * M))⁻¹ *ᵥ (Mᵀ *ᵥ x₀₂ - (X₂ * M)ᵀ *ᵥ (K⁻¹ *ᵥ ℓ)))) ?_ h).symm
  rw [mulVec_blup hK, ← mulVec_mulVec]

/-- **The price of a finer design**: when the coarse design `X₁ = X₂M` is right, the fine
predictor (e.g. with an estimated season that is not there) has at least the coarse one's
error; the excess is `(d₂* - d₁*)ᵀK(d₂* - d₁*)`. -/
theorem predMse_blup_nested {r : Type*} [Fintype r] [DecidableEq r] {K : Matrix n n ℝ}
    (hK : K.PosDef) {X₂ : Matrix n q ℝ} (hX₂ : Function.Injective X₂.mulVec)
    {M : Matrix q r ℝ} (hM : Function.Injective (X₂ * M).mulVec) (ℓ : n → ℝ) (v : ℝ)
    (x₀₂ : q → ℝ) :
    predMse K ℓ v (blup K X₂ ℓ x₀₂) = predMse K ℓ v (blup K (X₂ * M) ℓ (Mᵀ *ᵥ x₀₂))
      + (blup K X₂ ℓ x₀₂ - blup K (X₂ * M) ℓ (Mᵀ *ᵥ x₀₂))
        ⬝ᵥ (K *ᵥ (blup K X₂ ℓ x₀₂ - blup K (X₂ * M) ℓ (Mᵀ *ᵥ x₀₂))) := by
  refine predMse_eq_add_of_normal hK.isHermitian ℓ v (X₂ * M) (mulVec_blup hK _ ℓ _) ?_
  rw [transpose_mulVec_blup hK hM, transpose_mul, ← mulVec_mulVec,
    transpose_mulVec_blup hK hX₂]

/-! ### Restricted classes: affine families of weights

Most rules in practice search only part of the unbiased weights: the blend `b + z(eⱼ - b)` (one
factor), the balanced blends (one shift), chain ladder against Bornhuetter–Ferguson (one factor),
a correction along an imbalance. Each is an affine family `d₀ + Aθ`. Its best member solves the
normal equations `Aᵀ(K(d₀ + Aθ*) - ℓ) = 0`, and every member costs the best one's error plus
`‖A(θ - θ*)‖²_K` (`predMse_affine_eq_add`); with `K ⪰ 0` that is the optimum
(`predMse_affine_le`), and `θ* = (AᵀKA)⁻¹Aᵀ(ℓ - Kd₀)` when `AᵀKA` is invertible
(`affineBest`). When the family lies in the unbiased weights (`Xᵀd₀ = x₀`, `XᵀA = 0`), its best
member in turn costs the BLUP's error plus `‖d₀ + Aθ* - d*‖²_K`, the price of the restriction
(`predMse_affine_eq_blup_add`). One direction (`p = Unit`, `d₀ + t a`) is
`predMse_add_smul_eq_add`. -/

section Affine

variable {p : Type*} [Fintype p]

omit [DecidableEq n] [DecidableEq q] in
/-- **The best member of an affine family**: if `θ*` solves the normal equations
`Aᵀ(K(d₀ + Aθ*) - ℓ) = 0`, every `θ` costs `predMse(d₀ + Aθ*) + ‖A(θ - θ*)‖²_K`. -/
theorem predMse_affine_eq_add {K : Matrix n n ℝ} (hK : K.IsHermitian) (ℓ : n → ℝ) (v : ℝ)
    (d₀ : n → ℝ) (A : Matrix n p ℝ) {θs : p → ℝ} (hθ : Aᵀ *ᵥ (K *ᵥ (d₀ + A *ᵥ θs) - ℓ) = 0)
    (θ : p → ℝ) :
    predMse K ℓ v (d₀ + A *ᵥ θ) = predMse K ℓ v (d₀ + A *ᵥ θs)
      + (A *ᵥ (θ - θs)) ⬝ᵥ (K *ᵥ (A *ᵥ (θ - θs))) := by
  have hd : d₀ + A *ᵥ θ - (d₀ + A *ᵥ θs) = A *ᵥ (θ - θs) := by rw [mulVec_sub]; abel
  rw [predMse_eq_add_of_orthogonal hK ℓ v (e := d₀ + A *ᵥ θs) (d := d₀ + A *ᵥ θ), hd]
  rw [hd, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hθ, zero_dotProduct]

omit [DecidableEq n] [DecidableEq q] in
/-- …so with `K ⪰ 0` the solution of the normal equations is best in the family. -/
theorem predMse_affine_le {K : Matrix n n ℝ} (hK : K.PosSemidef) (ℓ : n → ℝ) (v : ℝ)
    (d₀ : n → ℝ) (A : Matrix n p ℝ) {θs : p → ℝ} (hθ : Aᵀ *ᵥ (K *ᵥ (d₀ + A *ᵥ θs) - ℓ) = 0)
    (θ : p → ℝ) : predMse K ℓ v (d₀ + A *ᵥ θs) ≤ predMse K ℓ v (d₀ + A *ᵥ θ) := by
  rw [predMse_affine_eq_add hK.isHermitian ℓ v d₀ A hθ θ]
  have := hK.dotProduct_mulVec_nonneg (A *ᵥ (θ - θs))
  simp only [star_trivial] at this
  linarith

/-- The best member of the family `d₀ + Aθ`: `θ* = (AᵀKA)⁻¹Aᵀ(ℓ - Kd₀)`. -/
noncomputable def affineBest [DecidableEq p] (K : Matrix n n ℝ) (A : Matrix n p ℝ)
    (ℓ d₀ : n → ℝ) : p → ℝ :=
  (Aᵀ * K * A)⁻¹ *ᵥ (Aᵀ *ᵥ (ℓ - K *ᵥ d₀))

omit [DecidableEq n] [DecidableEq q] in
/-- With `AᵀKA` invertible, `affineBest` solves the normal equations. -/
theorem affineBest_normal [DecidableEq p] {K : Matrix n n ℝ} {A : Matrix n p ℝ}
    (hA : IsUnit (Aᵀ * K * A).det) (ℓ d₀ : n → ℝ) :
    Aᵀ *ᵥ (K *ᵥ (d₀ + A *ᵥ affineBest K A ℓ d₀) - ℓ) = 0 := by
  have h : Aᵀ *ᵥ (K *ᵥ (A *ᵥ affineBest K A ℓ d₀)) = Aᵀ *ᵥ (ℓ - K *ᵥ d₀) := by
    rw [affineBest, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hA,
      one_mulVec]
  rw [mulVec_add, mulVec_sub, mulVec_add, h, mulVec_sub]
  abel

/-- **The price of a restricted class**: if the family lies in the unbiased weights
(`Xᵀd₀ = x₀`, `XᵀA = 0`), each member costs the BLUP's error, plus the price of the class
`‖d₀ + Aθ* - d*‖²_K`, plus its distance from the class's best `‖A(θ - θ*)‖²_K`. -/
theorem predMse_affine_eq_blup_add {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) {d₀ : n → ℝ}
    (hd₀ : Xᵀ *ᵥ d₀ = x₀) {A : Matrix n p ℝ} (hXA : Xᵀ * A = 0) {θs : p → ℝ}
    (hθ : Aᵀ *ᵥ (K *ᵥ (d₀ + A *ᵥ θs) - ℓ) = 0) (θ : p → ℝ) :
    predMse K ℓ v (d₀ + A *ᵥ θ) = predMse K ℓ v (blup K X ℓ x₀)
      + (d₀ + A *ᵥ θs - blup K X ℓ x₀) ⬝ᵥ (K *ᵥ (d₀ + A *ᵥ θs - blup K X ℓ x₀))
      + (A *ᵥ (θ - θs)) ⬝ᵥ (K *ᵥ (A *ᵥ (θ - θs))) := by
  rw [predMse_affine_eq_add hK.isHermitian ℓ v d₀ A hθ θ, predMse_eq_blup_add hK hX ℓ v x₀]
  rw [mulVec_add, mulVec_mulVec, hXA, zero_mulVec, add_zero, hd₀]

omit [DecidableEq n] [DecidableEq q] in
/-- **One direction** (`p = Unit`): if `aᵀ(K(d₀ + t*a) - ℓ) = 0`, then
`predMse(d₀ + ta) = predMse(d₀ + t*a) + (t - t*)²·aᵀKa`, a parabola in `t`. -/
theorem predMse_add_smul_eq_add {K : Matrix n n ℝ} (hK : K.IsHermitian) (ℓ : n → ℝ) (v : ℝ)
    (d₀ a : n → ℝ) {ts : ℝ} (ht : a ⬝ᵥ (K *ᵥ (d₀ + ts • a) - ℓ) = 0) (t : ℝ) :
    predMse K ℓ v (d₀ + t • a) = predMse K ℓ v (d₀ + ts • a)
      + (t - ts) ^ 2 * (a ⬝ᵥ (K *ᵥ a)) := by
  have hA : ∀ s : ℝ, replicateCol Unit a *ᵥ (fun _ => s) = s • a := fun s => by
    funext i; simp [mulVec, dotProduct, replicateCol, mul_comm]
  have h := predMse_affine_eq_add hK ℓ v d₀ (replicateCol Unit a) (θs := fun _ => ts)
    (by rw [hA]; funext u; rw [Pi.zero_apply, ← ht]; simp [mulVec, dotProduct, replicateCol])
    (fun _ => t)
  rw [hA, hA, show (fun _ : Unit => t) - (fun _ => ts) = fun _ => t - ts from rfl, hA] at h
  rw [h, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

end Affine

/-! ### A shared term `AGAᵀ`: when it moves the weights, and what keeping them costs

A term `AGAᵀ` added to the covariance (`A` an aggregation of the cells, e.g. cell → period, and
`G` the covariance of a shared error, e.g. a pooled development pattern's) is seen by a rule `d`
only through its totals `Aᵀd`. In the range of the design it moves nothing; otherwise the
weights fitted without it lose an explicit, finite-dimensional amount (Finding 91 (vii)). -/

section Shared

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq n] [Fintype q] [DecidableEq q] [DecidableEq m] in
/-- `eᵀ(Aw) = (Aᵀe)ᵀw`. -/
theorem dotProduct_mulVec_eq_transpose_mulVec (A : Matrix n m ℝ) (e : n → ℝ) (w : m → ℝ) :
    e ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ e) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

omit [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [DecidableEq m] in
/-- **A step away from any weights**: `MSE(d) - MSE(d - e) = 2eᵀ(Kd - ℓ) - eᵀKe`. -/
theorem predMse_sub_predMse_sub {K : Matrix n n ℝ} (hK : K.IsHermitian) (ℓ : n → ℝ) (v : ℝ)
    (d e : n → ℝ) :
    predMse K ℓ v d - predMse K ℓ v (d - e) = 2 * (e ⬝ᵥ (K *ᵥ d - ℓ)) - e ⬝ᵥ (K *ᵥ e) := by
  have hs : d ⬝ᵥ (K *ᵥ e) = e ⬝ᵥ (K *ᵥ d) := by
    have hsymm : Kᵀ = K := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hK
    rw [dotProduct_mulVec, ← hsymm, vecMul_transpose, hsymm, dotProduct_comm]
  simp only [predMse, mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [hs, dotProduct_comm d ℓ, dotProduct_comm e ℓ]
  ring

omit [DecidableEq n] [Fintype q] [DecidableEq q] [DecidableEq m] in
/-- **The shared term is seen only through the totals**: `MSE_{K + AGAᵀ}(d) = MSE_K(d) + aᵀGa`,
`a = Aᵀd`, for any weights `d`. -/
theorem predMse_add_sandwich (K : Matrix n n ℝ) (A : Matrix n m ℝ) (G : Matrix m m ℝ)
    (ℓ : n → ℝ) (v : ℝ) (d : n → ℝ) :
    predMse (K + A * G * Aᵀ) ℓ v d = predMse K ℓ v d + (Aᵀ *ᵥ d) ⬝ᵥ (G *ᵥ (Aᵀ *ᵥ d)) := by
  simp only [predMse, add_mulVec, dotProduct_add, ← mulVec_mulVec,
    dotProduct_mulVec_eq_transpose_mulVec A d]
  ring

end Shared

/-- **A shared term in the range of the design leaves the best predictor unchanged**: for any
`G₀` (no sign condition) with `K + XG₀Xᵀ ≻ 0`, the best weights are those of `K`, since
`(K + XG₀Xᵀ)d* - ℓ = X(λ + G₀x₀)` is still in the column space of `X`. -/
theorem blup_add_of_mem_range {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) {G₀ : Matrix q q ℝ} (hK' : (K + X * G₀ * Xᵀ).PosDef)
    (ℓ : n → ℝ) (x₀ : q → ℝ) :
    blup (K + X * G₀ * Xᵀ) X ℓ x₀ = blup K X ℓ x₀ := by
  refine (eq_blup_of_normal hK' hX ℓ x₀
    (c := (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)) + G₀ *ᵥ x₀) ?_
    (transpose_mulVec_blup hK hX ℓ x₀)).symm
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, transpose_mulVec_blup hK hX,
    mulVec_add, ← mulVec_blup hK X ℓ x₀]
  abel

/-- **…and raises its error by `x₀ᵀG₀x₀`**, the target's own exposure to the term, which no
unbiased weighting removes (`Xᵀd = x₀` fixes the totals). -/
theorem predMse_blup_add_of_mem_range {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) {G₀ : Matrix q q ℝ} (hK' : (K + X * G₀ * Xᵀ).PosDef)
    (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) :
    predMse (K + X * G₀ * Xᵀ) ℓ v (blup (K + X * G₀ * Xᵀ) X ℓ x₀)
      = predMse K ℓ v (blup K X ℓ x₀) + x₀ ⬝ᵥ (G₀ *ᵥ x₀) := by
  rw [blup_add_of_mem_range hK hX hK', predMse_add_sandwich, transpose_mulVec_blup hK hX]

omit [Fintype n] [DecidableEq n] [DecidableEq q] in
/-- `c·(Xγ)(Xγ)ᵀ = X(c·γγᵀ)Xᵀ`. -/
theorem smul_vecMulVec_mulVec_eq (X : Matrix n q ℝ) (γ : q → ℝ) (c : ℝ) :
    c • vecMulVec (X *ᵥ γ) (X *ᵥ γ) = X * (c • vecMulVec γ γ) * Xᵀ := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, vecMulVec_apply, Matrix.mul_apply, transpose_apply, mulVec,
    dotProduct, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-! ### A rank-one term in the range of the design -/

section RankOne

/-- `K + c·uuᵀ` with `c ≥ 0` stays positive definite. -/
theorem posDef_add_rankOne {K : Matrix n n ℝ} (hK : K.PosDef) (u : n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (K + c • vecMulVec u u).PosDef :=
  hK.add_posSemidef ((posSemidef_vecMulVec_self_star u).smul hc)

omit [DecidableEq q] in
/-- The error of any weights under `K + c·uuᵀ` is their error under `K` plus `c(uᵀd)²`. -/
theorem predMse_add_rankOne (K : Matrix n n ℝ) (ℓ : n → ℝ) (v : ℝ) (u d : n → ℝ) (c : ℝ) :
    predMse (K + c • vecMulVec u u) ℓ v d = predMse K ℓ v d + c * (u ⬝ᵥ d) ^ 2 := by
  simp only [predMse, add_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_add,
    dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, dotProduct_comm d u]
  ring

/-- **A rank-one term in the range of the design leaves the best predictor unchanged**: if
`u = Xγ` (e.g. a loading common to all cells when `X = 1`) and `c ≥ 0`, then `K + c·uuᵀ` has the
same universal-kriging weights `d*` (`blup_add_of_mem_range` with `G₀ = c·γγᵀ`). The target
`(ℓ, v, x₀)` is unchanged. -/
theorem blup_add_rankOne_of_mem_range {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (x₀ γ : q → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    blup (K + c • vecMulVec (X *ᵥ γ) (X *ᵥ γ)) X ℓ x₀ = blup K X ℓ x₀ := by
  have hK' := posDef_add_rankOne hK (X *ᵥ γ) hc
  rw [smul_vecMulVec_mulVec_eq] at hK' ⊢
  exact blup_add_of_mem_range hK hX hK' ℓ x₀

/-- **…and raises its error by `c(uᵀd*)² = c(γᵀx₀)²`**: the pattern error does not average out
(Finding 91 (iii)). -/
theorem predMse_blup_add_rankOne_of_mem_range {K : Matrix n n ℝ} (hK : K.PosDef)
    {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ γ : q → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    predMse (K + c • vecMulVec (X *ᵥ γ) (X *ᵥ γ)) ℓ v
        (blup (K + c • vecMulVec (X *ᵥ γ) (X *ᵥ γ)) X ℓ x₀)
      = predMse K ℓ v (blup K X ℓ x₀) + c * ((X *ᵥ γ) ⬝ᵥ blup K X ℓ x₀) ^ 2 := by
  rw [blup_add_rankOne_of_mem_range hK hX ℓ x₀ γ hc, predMse_add_rankOne]

/-- The shift `uᵀd*` is `γᵀx₀`, so it does not depend on `K` or `ℓ`. -/
theorem dotProduct_blup_mem_range {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (x₀ γ : q → ℝ) :
    (X *ᵥ γ) ⬝ᵥ blup K X ℓ x₀ = γ ⬝ᵥ x₀ := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_mulVec_blup hK hX,
    dotProduct_comm]

/-- **One common mean, a loading common to all cells** (`X = 1`, `x₀ = 1`): `K + c·11ᵀ` has the
same best weights and every cell's error rises by exactly `c` (Finding 91 (iii); Finding 5's
mechanism: the weights see only differences). -/
theorem blup_add_rankOne_one [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef) (ℓ : n → ℝ)
    (v x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    blup (K + c • vecMulVec 1 1) (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) ℓ (fun _ => x₀)
        = blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) ℓ (fun _ => x₀) ∧
      predMse (K + c • vecMulVec 1 1) ℓ v
          (blup (K + c • vecMulVec 1 1) (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) ℓ
            (fun _ => x₀))
        = predMse K ℓ v (blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) ℓ (fun _ => x₀))
          + c * x₀ ^ 2 := by
  have hX : Function.Injective (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)).mulVec := by
    intro a b h
    obtain ⟨i⟩ := ‹Nonempty n›
    funext t
    have := congrFun h i
    simpa [mulVec, dotProduct, Subsingleton.elim t ()] using this
  have hu : (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) *ᵥ (fun _ => (1 : ℝ)) = 1 := by
    funext i; simp [mulVec, dotProduct]
  have h1 := blup_add_rankOne_of_mem_range hK hX ℓ (fun _ => x₀) (fun _ => (1 : ℝ)) hc
  have h2 := predMse_blup_add_rankOne_of_mem_range hK hX ℓ v (fun _ => x₀) (fun _ => (1 : ℝ)) hc
  rw [hu] at h1 h2
  have h3 := dotProduct_blup_mem_range hK hX ℓ (fun _ => x₀) (fun _ => (1 : ℝ))
  rw [hu] at h3
  rw [h3] at h2
  refine ⟨h1, h2.trans ?_⟩
  simp [dotProduct]

/-- **Pattern error with unequal loadings** (`X = 1`, `x₀` the common-mean coefficient): if the
covariance gains `u1ᵀ + 1uᵀ + c11ᵀ` (a factor with loadings `1 + ` a cell-specific tilt `u`, as
in Finding 91 (vi)) and stays positive definite, the best weights are those of `K` for the
shifted target `ℓ - x₀u`: the unbiasedness `1ᵀd = x₀` turns the extra terms into a multiple of
`1`, which the constraint absorbs. -/
theorem blup_add_rankTwo_one [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef) (u ℓ : n → ℝ) (v : ℝ)
    (x₀ c : ℝ)
    (hK' : (K + vecMulVec u 1 + vecMulVec 1 u + c • vecMulVec 1 1).PosDef) :
    blup (K + vecMulVec u 1 + vecMulVec 1 u + c • vecMulVec 1 1)
        (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) ℓ (fun _ => x₀)
      = blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) (ℓ - x₀ • u) (fun _ => x₀) ∧
    predMse (K + vecMulVec u 1 + vecMulVec 1 u + c • vecMulVec 1 1) ℓ v
        (blup (K + vecMulVec u 1 + vecMulVec 1 u + c • vecMulVec 1 1)
          (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) ℓ (fun _ => x₀))
      = predMse K ℓ v (blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) (ℓ - x₀ • u)
          (fun _ => x₀)) + c * x₀ ^ 2
        + 2 * x₀ * (u ⬝ᵥ blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) (ℓ - x₀ • u)
          (fun _ => x₀)) := by
  have hX : Function.Injective (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)).mulVec := by
    intro a b h
    obtain ⟨i⟩ := ‹Nonempty n›
    funext t
    have := congrFun h i
    simpa [mulVec, dotProduct, Subsingleton.elim t ()] using this
  set X : Matrix n Unit ℝ := Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ) with hXdef
  set d := blup K X (ℓ - x₀ • u) (fun _ => x₀) with hd
  have hsum : (1 : n → ℝ) ⬝ᵥ d = x₀ := by
    have := congrFun (transpose_mulVec_blup hK hX (ℓ - x₀ • u) (fun _ => x₀)) ()
    simpa [hXdef, mulVec, dotProduct] using this
  have key := mulVec_blup hK X (ℓ - x₀ • u) (fun _ => x₀)
  set b := ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ ((fun _ => x₀) - Xᵀ *ᵥ (K⁻¹ *ᵥ (ℓ - x₀ • u)))) with hb
  have hone : X *ᵥ b = (b ()) • (1 : n → ℝ) := by
    funext i; simp [hXdef, mulVec, dotProduct]
  have heq : d = blup (K + vecMulVec u 1 + vecMulVec 1 u + c • vecMulVec 1 1) X ℓ
      (fun _ => x₀) := by
    refine eq_blup_of_normal hK' hX ℓ (fun _ => x₀)
      (c := fun _ => b () + (u ⬝ᵥ d) + c * x₀) ?_ ?_
    · have h1 : K *ᵥ d = ℓ - x₀ • u + (b ()) • (1 : n → ℝ) := by
        rw [← hone]; rw [← key]; abel
      have hs : X *ᵥ (fun _ : Unit => b () + (u ⬝ᵥ d) + c * x₀)
          = (b () + (u ⬝ᵥ d) + c * x₀) • (1 : n → ℝ) := by
        funext i; simp [hXdef, mulVec, dotProduct]
      have hv : ∀ a w : n → ℝ, vecMulVec a w *ᵥ d = (w ⬝ᵥ d) • a := by
        intro a w; rw [vecMulVec_mulVec]; simp
      rw [hs, add_mulVec, add_mulVec, add_mulVec, smul_mulVec, hv, hv, hv, h1, hsum]
      module
    · exact transpose_mulVec_blup hK hX _ _
  refine ⟨heq.symm, ?_⟩
  rw [← heq]
  have hv : ∀ a w : n → ℝ, vecMulVec a w *ᵥ d = (w ⬝ᵥ d) • a := by
    intro a w; rw [vecMulVec_mulVec]; simp
  have hs1 : d ⬝ᵥ (1 : n → ℝ) = x₀ := by rw [dotProduct_comm]; exact hsum
  simp only [predMse, add_mulVec, smul_mulVec, hv, dotProduct_add, dotProduct_smul, hsum,
    smul_eq_mul, hs1]
  rw [dotProduct_comm d u]
  ring

/-- **A constant shift of the target does not move the weights** (`X = 1`): `Cov(x, Y)` and
`Cov(x, Y) + t·1` give the same best weights, since the first-order condition `Kd - ℓ = 1γ`
absorbs `t·1` into `γ`. -/
theorem blup_add_const_one [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef) (ℓ : n → ℝ)
    (x₀ t : ℝ) :
    blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) (ℓ + t • (1 : n → ℝ)) (fun _ => x₀)
      = blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) ℓ (fun _ => x₀) := by
  have hX : Function.Injective (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)).mulVec := by
    intro a b h
    obtain ⟨i⟩ := ‹Nonempty n›
    funext s
    have := congrFun h i
    simpa [mulVec, dotProduct, Subsingleton.elim s ()] using this
  have e : t • (1 : n → ℝ) = (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) *ᵥ fun _ => t := by
    funext i; simp [mulVec, dotProduct]
  rw [e, blup_add_mulVec hK hX]

/-- **Only the deviation of the tilt moves the weights** (Finding 91 (vi): "only `φ - φ̄1`
moves the weights"): in `blup_add_rankTwo_one` the shifted target `ℓ - x₀u` can be replaced by
`ℓ - x₀(u + t1)` for any `t`, so `u` matters only through `u - ū1`, `ū` its mean. -/
theorem blup_sub_smul_add_const_one [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (u ℓ : n → ℝ) (x₀ t : ℝ) :
    blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) (ℓ - x₀ • (u + t • (1 : n → ℝ)))
        (fun _ => x₀)
      = blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) (ℓ - x₀ • u) (fun _ => x₀) := by
  have := blup_add_const_one hK (ℓ - x₀ • u) x₀ (-(x₀ * t))
  rw [← this]
  congr 1
  funext i
  simp
  ring

/-- The same, phrased with the mean `ū = (∑ uᵢ)/N`: the weights see `u` only through its
deviation `u - ū1`. -/
theorem blup_sub_smul_eq_centered_one [Nonempty n] {K : Matrix n n ℝ} (hK : K.PosDef)
    (u ℓ : n → ℝ) (x₀ : ℝ) :
    blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ))
        (ℓ - x₀ • (u - ((∑ i, u i) / Fintype.card n) • (1 : n → ℝ))) (fun _ => x₀)
      = blup K (Matrix.of fun (_ : n) (_ : Unit) => (1 : ℝ)) (ℓ - x₀ • u) (fun _ => x₀) := by
  have := blup_sub_smul_add_const_one hK u ℓ x₀ (-((∑ i, u i) / Fintype.card n))
  simpa [sub_eq_add_neg] using this

end RankOne

section SharedPrice

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The **residual maker at `K`**: `R = K⁻¹ − K⁻¹X(XᵀK⁻¹X)⁻¹XᵀK⁻¹`. The price of a shared term
sees the cells through `AᵀRA`; MINQUE's forms are `RVₖR`. -/
noncomputable def residK (K : Matrix n n ℝ) (X : Matrix n q ℝ) : Matrix n n ℝ :=
  K⁻¹ - K⁻¹ * X * (Xᵀ * K⁻¹ * X)⁻¹ * Xᵀ * K⁻¹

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

/-- `R` maps every `y` to a step the design does not see: `XᵀRy = 0`. -/
theorem transpose_mulVec_residK {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (y : n → ℝ) : Xᵀ *ᵥ (residK K X *ᵥ y) = 0 := by
  have hKs : Kᵀ = K := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hK.isHermitian
  rw [mulVec_mulVec, ← residK_transpose hKs, ← transpose_mul,
    residK_mul_X X (isUnit_iff_ne_zero.2 (info_posDef hK hX).det_pos.ne'), transpose_zero,
    zero_mulVec]

/-- `KRy = y - Xc`: `R` solves `Ke = y` up to the design. -/
theorem mulVec_residK {K : Matrix n n ℝ} (hK : K.PosDef) (X : Matrix n q ℝ) (y : n → ℝ) :
    K *ᵥ (residK K X *ᵥ y) = y - X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (K⁻¹ *ᵥ y))) := by
  have hKi := mul_nonsing_inv K (isUnit_iff_ne_zero.2 hK.det_pos.ne')
  rw [mulVec_mulVec, residK, Matrix.mul_sub, sub_mulVec]
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, hKi, Matrix.one_mul, one_mulVec]

/-- **The steps the design does not see**: if `Xᵀh = 0` and `Kh = y + Xc`, then `h = Ry`. -/
theorem eq_residK_mulVec {K : Matrix n n ℝ} (hK : K.PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) {h y : n → ℝ} {c : q → ℝ} (hh : Xᵀ *ᵥ h = 0)
    (hKh : K *ᵥ h = y + X *ᵥ c) : h = residK K X *ᵥ y := by
  -- the difference `f` has `Xᵀf = 0` and `Kf` in the range of `X`, so `fᵀKf = 0`
  set f := h - residK K X *ᵥ y with hf
  have hXf : Xᵀ *ᵥ f = 0 := by rw [hf, mulVec_sub, hh, transpose_mulVec_residK hK hX, sub_zero]
  have hKf : K *ᵥ f = X *ᵥ (c + (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (K⁻¹ *ᵥ y))) := by
    rw [hf, mulVec_sub, hKh, mulVec_residK hK, mulVec_add]; abel
  have h0 : f ⬝ᵥ (K *ᵥ f) = 0 := by
    rw [hKf, dotProduct_mulVec_eq_transpose_mulVec, hXf, zero_dotProduct]
  by_contra hne
  have := hK.dotProduct_mulVec_pos (x := f) (sub_ne_zero.2 hne)
  rw [star_trivial, h0] at this
  exact lt_irrefl _ this

omit [DecidableEq m] in
/-- **The price of ignoring a shared term: any design, any columns, a target that may load the
term** (Findings 91 (vii), 124). The cells and the target share a term: `K' = K + AGAᵀ`,
`Cov(x, Y) = ℓ + AGg` with `g` the target's own loading (`g = 0`: the target does not load it), and
any `Var Y`, e.g. `v + gᵀGg` (it cancels). `K, K' ≻ 0`, `X` of full column rank; **no condition on
`A` or `G`** (a column without cells is allowed, and `A` may overlap with the design). The best
weights `d*` for `(K, ℓ)`, used where `(K', ℓ + AGg)` holds, lose against the best weights there
exactly

  `max over β of 2αᵀG(Aᵀd* - g) - αᵀGα - βᵀα`,   `α = (AᵀRA)β`,

`R = residK K X`: a problem in the number of columns of `A`. When `AᵀRA` is invertible `β` is
`(AᵀRA)⁻¹α` and `α` is free (`isGreatest_predMse_sub_blup_add_sandwich_fromCols`); when the design
lies in the range of `A` it is `(AᵀK⁻¹A)⁻¹α` on `Bᵀα = 0`
(`isGreatest_predMse_sub_blup_add_sandwich`). -/
theorem isGreatest_predMse_sub_blup_add_sandwich_residK {K : Matrix n n ℝ} (hK : K.PosDef)
    (A : Matrix n m ℝ) {G : Matrix m m ℝ} (hK' : (K + A * G * Aᵀ).PosDef) {X : Matrix n q ℝ}
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) (g : m → ℝ) :
    IsGreatest {y | ∃ α β : m → ℝ, α = (Aᵀ * residK K X * A) *ᵥ β ∧
        y = 2 * (α ⬝ᵥ (G *ᵥ (Aᵀ *ᵥ blup K X ℓ x₀ - g))) - α ⬝ᵥ (G *ᵥ α) - β ⬝ᵥ α}
      (predMse (K + A * G * Aᵀ) (ℓ + A *ᵥ (G *ᵥ g)) v (blup K X ℓ x₀)
        - predMse (K + A * G * Aᵀ) (ℓ + A *ᵥ (G *ᵥ g)) v
            (blup (K + A * G * Aᵀ) X (ℓ + A *ᵥ (G *ᵥ g)) x₀)) := by
  set K' := K + A * G * Aᵀ with hK'def
  set ℓ' := ℓ + A *ᵥ (G *ᵥ g) with hℓ'
  set d := blup K X ℓ x₀
  have hK'v : ∀ e, K' *ᵥ e = K *ᵥ e + A *ᵥ (G *ᵥ (Aᵀ *ᵥ e)) := fun e => by
    rw [hK'def, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  -- the gain of the step `e = RAβ` away from `d`, whose totals are `α = (AᵀRA)β`
  have step : ∀ β : m → ℝ, predMse K' ℓ' v d - predMse K' ℓ' v (d - residK K X *ᵥ (A *ᵥ β))
      = 2 * (((Aᵀ * residK K X * A) *ᵥ β) ⬝ᵥ (G *ᵥ (Aᵀ *ᵥ d - g)))
        - ((Aᵀ * residK K X * A) *ᵥ β) ⬝ᵥ (G *ᵥ ((Aᵀ * residK K X * A) *ᵥ β))
        - β ⬝ᵥ ((Aᵀ * residK K X * A) *ᵥ β) := by
    intro β
    set e := residK K X *ᵥ (A *ᵥ β) with he
    have hXe : Xᵀ *ᵥ e = 0 := transpose_mulVec_residK hK hX _
    have hAe : (Aᵀ * residK K X * A) *ᵥ β = Aᵀ *ᵥ e := by
      rw [he, ← mulVec_mulVec, ← mulVec_mulVec]
    have h1 : K' *ᵥ d - ℓ' = X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ)))
        + A *ᵥ (G *ᵥ (Aᵀ *ᵥ d - g)) := by
      rw [← mulVec_blup hK X ℓ x₀, hK'v, hℓ', mulVec_sub G, mulVec_sub A]
      abel
    have h2 : e ⬝ᵥ (K *ᵥ e) = β ⬝ᵥ (Aᵀ *ᵥ e) := by
      rw [he, mulVec_residK hK, ← he, dotProduct_sub, dotProduct_mulVec_eq_transpose_mulVec X e,
        hXe, zero_dotProduct, sub_zero, dotProduct_mulVec_eq_transpose_mulVec A e, dotProduct_comm]
    rw [predMse_sub_predMse_sub hK'.isHermitian, h1, hK'v, dotProduct_add, dotProduct_add, h2,
      dotProduct_mulVec_eq_transpose_mulVec X e, hXe, zero_dotProduct,
      dotProduct_mulVec_eq_transpose_mulVec A e, dotProduct_mulVec_eq_transpose_mulVec A e, hAe]
    ring
  constructor
  · -- attained at `β = G(Aᵀd' - g)`: the two first-order conditions give `d - d' = RAβ`
    set d' := blup K' X ℓ' x₀
    have hh : Xᵀ *ᵥ (d - d') = 0 := by
      rw [mulVec_sub, transpose_mulVec_blup hK hX, transpose_mulVec_blup hK' hX, sub_self]
    have hKh : K *ᵥ (d - d') = A *ᵥ (G *ᵥ (Aᵀ *ᵥ d' - g))
        + X *ᵥ ((Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K⁻¹ *ᵥ ℓ))
          - (Xᵀ * K'⁻¹ * X)⁻¹ *ᵥ (x₀ - Xᵀ *ᵥ (K'⁻¹ *ᵥ ℓ'))) := by
      have e2 := mulVec_blup hK' X ℓ' x₀
      rw [hK'v] at e2
      rw [mulVec_sub X, ← mulVec_blup hK X ℓ x₀, ← e2, hℓ', mulVec_sub K, mulVec_sub G,
        mulVec_sub A]
      abel
    have hs := step (G *ᵥ (Aᵀ *ᵥ d' - g))
    rw [← eq_residK_mulVec hK hX hh hKh, sub_sub_cancel] at hs
    exact ⟨_, _, rfl, hs⟩
  · rintro y ⟨α, β, rfl, rfl⟩
    have hopt := blup_optimal hK' hX ℓ' v x₀ (d := d - residK K X *ᵥ (A *ᵥ β))
      (by rw [mulVec_sub, transpose_mulVec_residK hK hX, sub_zero, transpose_mulVec_blup hK hX])
    have hs := step β
    linarith

/-- **…with a design in the range of `A`** (Findings 91 (vii), 124): for `A` of full column rank
and `X = AB`, the price of `isGreatest_predMse_sub_blup_add_sandwich_residK` is

  `max over Bᵀα = 0 of 2αᵀG(a* - g) - αᵀ(G + (AᵀK⁻¹A)⁻¹)α`,   `a* = Aᵀd*`:

with `g = 0` (the target does not load the term) only the contrasts of the totals `a*` count. The
maximum is attained at the totals `Aᵀ(d* - d'*)` of the change of weights. With `G = BG₀Bᵀ` (the
range of the design) `Gα = 0` on the constraint and the price is `0` (`blup_add_of_mem_range`). -/
theorem isGreatest_predMse_sub_blup_add_sandwich {K : Matrix n n ℝ} (hK : K.PosDef)
    {A : Matrix n m ℝ} (hA : Function.Injective A.mulVec) {G : Matrix m m ℝ}
    (hK' : (K + A * G * Aᵀ).PosDef) {X : Matrix n q ℝ} {B : Matrix m q ℝ} (hXB : X = A * B)
    (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ) (g : m → ℝ) :
    IsGreatest {y | ∃ α : m → ℝ, Bᵀ *ᵥ α = 0 ∧
        y = 2 * (α ⬝ᵥ (G *ᵥ (Aᵀ *ᵥ blup K X ℓ x₀ - g)))
          - α ⬝ᵥ ((G + (Aᵀ * K⁻¹ * A)⁻¹) *ᵥ α)}
      (predMse (K + A * G * Aᵀ) (ℓ + A *ᵥ (G *ᵥ g)) v (blup K X ℓ x₀)
        - predMse (K + A * G * Aᵀ) (ℓ + A *ᵥ (G *ᵥ g)) v
            (blup (K + A * G * Aᵀ) X (ℓ + A *ᵥ (G *ᵥ g)) x₀)) := by
  convert isGreatest_predMse_sub_blup_add_sandwich_residK hK A hK' hX ℓ v x₀ g using 1
  set M := Aᵀ * K⁻¹ * A with hM
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.2 (info_posDef hK hA).det_pos.ne'
  -- `AᵀRA` inverts `M⁻¹` on the constraint, and maps into it
  have hQ : ∀ α : m → ℝ, Bᵀ *ᵥ α = 0 → (Aᵀ * residK K X * A) *ᵥ (M⁻¹ *ᵥ α) = α := by
    intro α hα
    have h1 : M *ᵥ (M⁻¹ *ᵥ α) = α := by rw [mulVec_mulVec, mul_nonsing_inv _ hMu, one_mulVec]
    have h2 : Aᵀ * residK K X * A = M - Aᵀ * K⁻¹ * X * (Xᵀ * K⁻¹ * X)⁻¹ * (Bᵀ * M) := by
      rw [residK, Matrix.mul_sub, Matrix.sub_mul, hM, hXB, transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [h2, sub_mulVec, h1, ← mulVec_mulVec, ← mulVec_mulVec (M := Bᵀ), h1, hα, mulVec_zero,
      sub_zero]
  have hB : ∀ β : m → ℝ, Bᵀ *ᵥ ((Aᵀ * residK K X * A) *ᵥ β) = 0 := by
    intro β
    rw [← transpose_mulVec_residK hK hX (A *ᵥ β), hXB, transpose_mul]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hKs : Kᵀ = K := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hK.isHermitian
  have hsymm : (Aᵀ * residK K X * A)ᵀ = Aᵀ * residK K X * A := by
    simp only [transpose_mul, transpose_transpose, residK_transpose hKs, Matrix.mul_assoc]
  ext y
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨α, M⁻¹ *ᵥ α, (hQ α hα).symm, ?_⟩
    rw [add_mulVec, dotProduct_add, dotProduct_comm (M⁻¹ *ᵥ α)]
    ring
  · rintro ⟨α, β, rfl, rfl⟩
    refine ⟨_, hB β, ?_⟩
    have h := hQ _ (hB β)
    set α := (Aᵀ * residK K X * A) *ᵥ β with hα
    have h3 : α ⬝ᵥ (M⁻¹ *ᵥ α) = β ⬝ᵥ α := by
      conv_rhs => rw [← h, dotProduct_mulVec_eq_transpose_mulVec, hsymm, ← hα]
    rw [add_mulVec, dotProduct_add, h3]
    ring

/-- `[A X]` of full column rank makes `AᵀRA` invertible (positive definite, in fact). -/
theorem isUnit_det_transpose_mul_residK_mul {K : Matrix n n ℝ} (hK : K.PosDef)
    {A : Matrix n m ℝ} {X : Matrix n q ℝ} (hAX : Function.Injective (fromCols A X).mulVec)
    (hX : Function.Injective X.mulVec) : IsUnit (Aᵀ * residK K X * A).det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Aᵀ * residK K X * A).mulVecLin).2 fun β hβ => ?_
  rw [mulVecLin_apply] at hβ
  -- `e = RAβ` has `Aᵀe = 0`, `Xᵀe = 0` and `Ke` in the range of `[A X]`, so `e = 0`, `Aβ ∈ range X`
  set e := residK K X *ᵥ (A *ᵥ β) with he
  have hAe : Aᵀ *ᵥ e = 0 := by rw [← hβ, he, ← mulVec_mulVec, ← mulVec_mulVec]
  have hKe := mulVec_residK hK X (A *ᵥ β)
  rw [← he] at hKe
  have h0 : e ⬝ᵥ (K *ᵥ e) = 0 := by
    rw [hKe, dotProduct_sub, dotProduct_mulVec_eq_transpose_mulVec, hAe,
      dotProduct_mulVec_eq_transpose_mulVec, transpose_mulVec_residK hK hX, zero_dotProduct,
      zero_dotProduct, sub_zero]
  have hez : e = 0 := by
    by_contra hne
    have := hK.dotProduct_mulVec_pos hne
    rw [star_trivial, h0] at this
    exact lt_irrefl _ this
  rw [hez, mulVec_zero] at hKe
  set c := (Xᵀ * K⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ (K⁻¹ *ᵥ (A *ᵥ β)))
  have h1 : fromCols A X *ᵥ Sum.elim β (-c) = fromCols A X *ᵥ 0 := by
    rw [fromCols_mulVec_sumElim, mulVec_neg, ← sub_eq_add_neg, ← hKe, mulVec_zero]
  funext t
  simpa using congrFun (hAX h1) (Sum.inl t)

/-- **…with any design that does not overlap with the shared columns** (Finding 124): if `[A X]`
has full column rank, the price of `isGreatest_predMse_sub_blup_add_sandwich_residK` is, without
any constraint,

  `max over α of 2αᵀG(a* - g) - αᵀ(G + (AᵀRA)⁻¹)α`,   `a* = Aᵀd*`,  `R = residK K X`:

unequal loadings on a shock, say, with one common mean. The totals count themselves, not only
their contrasts. -/
theorem isGreatest_predMse_sub_blup_add_sandwich_fromCols {K : Matrix n n ℝ} (hK : K.PosDef)
    {A : Matrix n m ℝ} {G : Matrix m m ℝ} (hK' : (K + A * G * Aᵀ).PosDef) {X : Matrix n q ℝ}
    (hAX : Function.Injective (fromCols A X).mulVec) (ℓ : n → ℝ) (v : ℝ) (x₀ : q → ℝ)
    (g : m → ℝ) :
    IsGreatest {y | ∃ α : m → ℝ, y = 2 * (α ⬝ᵥ (G *ᵥ (Aᵀ *ᵥ blup K X ℓ x₀ - g)))
          - α ⬝ᵥ ((G + (Aᵀ * residK K X * A)⁻¹) *ᵥ α)}
      (predMse (K + A * G * Aᵀ) (ℓ + A *ᵥ (G *ᵥ g)) v (blup K X ℓ x₀)
        - predMse (K + A * G * Aᵀ) (ℓ + A *ᵥ (G *ᵥ g)) v
            (blup (K + A * G * Aᵀ) X (ℓ + A *ᵥ (G *ᵥ g)) x₀)) := by
  have hX : Function.Injective X.mulVec := fun a b h => by
    have h1 : fromCols A X *ᵥ Sum.elim 0 a = fromCols A X *ᵥ Sum.elim 0 b := by
      simp only [fromCols_mulVec_sumElim, h]
    funext i
    simpa using congrFun (hAX h1) (Sum.inr i)
  have hQ := isUnit_det_transpose_mul_residK_mul hK hAX hX
  convert isGreatest_predMse_sub_blup_add_sandwich_residK hK A hK' hX ℓ v x₀ g using 1
  ext y
  constructor
  · rintro ⟨α, rfl⟩
    refine ⟨α, (Aᵀ * residK K X * A)⁻¹ *ᵥ α, ?_, ?_⟩
    · rw [mulVec_mulVec, mul_nonsing_inv _ hQ, one_mulVec]
    · rw [add_mulVec, dotProduct_add, dotProduct_comm (_ *ᵥ α) α]
      ring
  · rintro ⟨α, β, hα, rfl⟩
    refine ⟨α, ?_⟩
    have : (Aᵀ * residK K X * A)⁻¹ *ᵥ α = β := by
      rw [hα, mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec]
    rw [add_mulVec, dotProduct_add, this, dotProduct_comm α β]
    ring

end SharedPrice

end Core
end Credibility
