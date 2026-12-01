import Mathlib

/-!
# Spectral bounds for real symmetric matrices

Field-neutral facts used by the credibility files, stated as they would be in
Mathlib: nothing here mentions credibility.

* `Matrix.IsHermitian.mul_dotProduct_le_dotProduct_mulVec`: the Rayleigh-quotient
  lower bound `m‖x‖² ≤ xᵀAx` when every eigenvalue is at least `m`.
* `Matrix.PosSemidef.exists_eq_transpose_mul_self`: a positive semidefinite real
  matrix is `BᵀB`.
-/

open Finset Matrix

/-- Rayleigh-quotient bound for a real symmetric matrix: if every eigenvalue is at
least `m`, then `m‖x‖² ≤ xᵀAx`. With `A = U diag(λ) Uᵀ` and `y = Uᵀx`,
`xᵀAx = Σ λᵢ yᵢ²` and `‖y‖ = ‖x‖`. -/
theorem Matrix.IsHermitian.mul_dotProduct_le_dotProduct_mulVec {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {m : ℝ}
    (hm : ∀ i, m ≤ hA.eigenvalues i) (x : n → ℝ) : m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hA' : A = U * diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp [U, star_eq_conjTranspose]
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, star_eq_conjTranspose] using this
  set y := Uᵀ *ᵥ x
  have hq : x ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ (diagonal hA.eigenvalues *ᵥ y) := by
    conv_lhs => rw [hA']
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hn : x ⬝ᵥ x = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hUU,
      one_mulVec]
  rw [hq, hn]
  simp only [dotProduct, mulVec_diagonal, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [hm i, mul_self_nonneg (y i)]

/-- A positive semidefinite real matrix is `BᵀB` (from the spectral theorem). -/
theorem Matrix.PosSemidef.exists_eq_transpose_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.PosSemidef) : ∃ B : Matrix n n ℝ, W = Bᵀ * B := by
  set U : Matrix n n ℝ := (hW.1.eigenvectorUnitary : Matrix n n ℝ)
  refine ⟨diagonal (fun i => Real.sqrt (hW.1.eigenvalues i)) * Uᵀ, ?_⟩
  have h := hW.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  rw [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  have he : (fun i => Real.sqrt (hW.1.eigenvalues i) * Real.sqrt (hW.1.eigenvalues i))
      = RCLike.ofReal ∘ hW.1.eigenvalues := by
    funext i; simp [Real.mul_self_sqrt (hW.eigenvalues_nonneg i)]
  rw [he, ← Matrix.mul_assoc]
  convert h using 2
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
