import Mathlib
import Credibility.ForMathlib.Matrix.Spectrum

/-!
# Hadamard products of positive definite matrices

Field-neutral, stated as it would be in Mathlib: nothing here mentions credibility.

* `Matrix.PosDef.hadamard_of_diag_pos`: an Oppenheim-type Schur product theorem.
  If `A ≻ 0` and `B ⪰ 0` has a positive diagonal, then `A ⊙ B ≻ 0`; Mathlib's
  `Matrix.PosDef.hadamard` asks for `B ≻ 0`.
-/

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Oppenheim-type Schur product theorem**: if `A ≻ 0` and `B ⪰ 0` has a
positive diagonal, then `A ⊙ B ≻ 0`. Write `A = (A - c·1) + c·1` with
`A - c·1 ⪰ 0`; then `A ⊙ B = (A - c·1) ⊙ B + c·diag(B)`, a positive
semidefinite plus a positive definite diagonal matrix. -/
theorem PosDef.hadamard_of_diag_pos {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef)
    (hd : ∀ i, 0 < B i i) : (A ⊙ B).PosDef := by
  obtain ⟨c, hc, hAc⟩ := hA.exists_posSemidef_sub_smul_one
  have h : A ⊙ B = (A - c • 1) ⊙ B + c • diagonal B.diag := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hadamard]; ring
    · simp [hadamard, h, Matrix.one_apply_ne h]
  rw [h]
  exact PosDef.posSemidef_add (hAc.hadamard hB) ((PosDef.diagonal hd).smul hc)

end Matrix
