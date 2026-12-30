import Credibility.Core.JointCov
/-!
# The best unbiased linear rule when `K` may be singular [B]

`Blup.lean` gives the best weights for `K ≻ 0` and `X` of full column rank. Here `K ⪰ 0` only and any
design `X` (book, `book/chapters/ch02.tex`, Theorem `thm:linear`, Remark `rem:compatible`):

* `forall_predMse_le_iff_normal`: `d` is best among the weights with the same `Xᵀd` iff
  `Kd - ℓ = Xλ` for some `λ`;
* `exists_normal_iff`: the bordered system `Kd - Xλ = ℓ`, `Xᵀd = x₀` has a solution iff some weights
  are unbiased and `hᵀℓ = 0` for every `h` with `Xᵀh = 0`, `Kh = 0`;
* `dotProduct_eq_zero_of_jointCov`: that last condition holds when the table of data **and** target,
  `[K ℓ; ℓᵀ v]`, is positive semidefinite, as it is for actual moments;
* `predMse_le_iff_of_normal`: the best weights are `d* + h` with `Xᵀh = 0`, `Kh = 0`;
* `predMse_of_normal`: `mse(d*) = v - ℓᵀd* + x₀ᵀλ`;
* `not_exists_normal_example`, `no_minimum_example` (Finding 210): `K = 0`, `ℓ = (1, 0)`, one mean:
  no solution and no best rule; `normal_not_minimum_example`: with a `K` that is not positive
  semidefinite the system can have a solution that is not a minimum.

Known results; the credit, with what has been read, is in the book's chapter 2, "Sources and credit".
-/

open Matrix

namespace Credibility
namespace Core

variable {n q : Type*} [Fintype n] [Fintype q]

/-- **Solvability of a linear system**: `Ax = b` has a solution iff `b` is orthogonal to every `h`
with `Aᵀh = 0`. -/
theorem exists_mulVec_eq_iff (A : Matrix n q ℝ) (b : n → ℝ) :
    (∃ x, A *ᵥ x = b) ↔ ∀ h, Aᵀ *ᵥ h = 0 → h ⬝ᵥ b = 0 := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ h hh
    rw [dotProduct_mulVec, ← mulVec_transpose, hh, zero_dotProduct]
  · intro H
    by_contra hb
    have hb' : b ∉ LinearMap.range A.mulVecLin := fun ⟨x, hx⟩ => hb ⟨x, by simpa using hx⟩
    obtain ⟨f, hfb, hf⟩ := Submodule.exists_le_ker_of_notMem hb'
    have hfd : ∀ w : n → ℝ, f w = (fun i => f (Pi.single i 1)) ⬝ᵥ w := fun w => by
      conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Pi.single i (w i) = w i • (Pi.single i (1 : ℝ) : n → ℝ) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    refine hfb (by
      rw [hfd]
      refine H _ (dotProduct_eq_zero _ fun x => ?_)
      rw [mulVec_transpose, ← dotProduct_mulVec, ← hfd]
      exact hf ⟨x, by simp⟩)

variable {K : Matrix n n ℝ} {X : Matrix n q ℝ} {ℓ : n → ℝ} {v : ℝ} {x₀ : q → ℝ}

/-- **The condition for the best weights** (book, `thm:linear` (b)), `K ⪰ 0`: `d` has the smallest error
among the weights with the same `Xᵀd` iff `Kd - ℓ = Xλ` for some `λ`. -/
theorem forall_predMse_le_iff_normal (hK : K.PosSemidef) (X : Matrix n q ℝ) (ℓ : n → ℝ) (v : ℝ)
    (d : n → ℝ) :
    (∀ e, Xᵀ *ᵥ e = Xᵀ *ᵥ d → predMse K ℓ v d ≤ predMse K ℓ v e)
      ↔ ∃ c, K *ᵥ d - ℓ = X *ᵥ c := by
  constructor
  · intro H
    obtain ⟨c, hc⟩ := (exists_mulVec_eq_iff X (K *ᵥ d - ℓ)).2 fun h hh => by
      -- along `d + th` the error is `mse(d) + 2t hᵀ(Kd - ℓ) + t²hᵀKh`
      have hs : d ⬝ᵥ (K *ᵥ h) = h ⬝ᵥ (K *ᵥ d) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial,
          hK.isHermitian.eq, dotProduct_comm]
      have hpar : ∀ t : ℝ,
          0 ≤ h ⬝ᵥ (K *ᵥ h) * (t * t) + 2 * (h ⬝ᵥ (K *ᵥ d - ℓ)) * t + 0 := fun t => by
        have := H (d + t • h) (by rw [mulVec_add, mulVec_smul, hh, smul_zero, add_zero])
        simp only [predMse, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at this
        rw [dotProduct_sub]
        linarith
      have := discrim_le_zero hpar
      rw [discrim] at this
      nlinarith [sq_nonneg (h ⬝ᵥ (K *ᵥ d - ℓ))]
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩ e he
    rw [predMse_eq_add_of_normal hK.isHermitian ℓ v X hc he]
    have := hK.dotProduct_mulVec_nonneg (e - d)
    simp only [star_trivial] at this
    linarith

/-- For `K ⪰ 0`, `hᵀKh = 0` iff `Kh = 0`. -/
lemma mulVec_eq_zero_iff_quad (hK : K.PosSemidef) (h : n → ℝ) :
    K *ᵥ h = 0 ↔ h ⬝ᵥ (K *ᵥ h) = 0 := by
  simpa using (hK.dotProduct_mulVec_zero_iff (x := h)).symm

/-- **When the bordered system can be solved**, `K ⪰ 0`: `Kd - ℓ = Xλ`, `Xᵀd = x₀` has a solution iff
some weights are unbiased and `ℓ` is orthogonal to every `h` with `Xᵀh = 0` and `Kh = 0`. -/
theorem exists_normal_iff (hK : K.PosSemidef) (X : Matrix n q ℝ) (ℓ : n → ℝ) (x₀ : q → ℝ) :
    (∃ d c, K *ᵥ d - ℓ = X *ᵥ c ∧ Xᵀ *ᵥ d = x₀)
      ↔ (∃ d, Xᵀ *ᵥ d = x₀) ∧ ∀ h, Xᵀ *ᵥ h = 0 → K *ᵥ h = 0 → h ⬝ᵥ ℓ = 0 := by
  have hKt : Kᵀ = K := by rw [← conjTranspose_eq_transpose_of_trivial, hK.isHermitian.eq]
  constructor
  · rintro ⟨d, c, hc, hd⟩
    refine ⟨⟨d, hd⟩, fun h hX hh => ?_⟩
    have h1 : h ⬝ᵥ (K *ᵥ d - ℓ) = 0 := by
      rw [hc, dotProduct_mulVec, ← mulVec_transpose, hX, zero_dotProduct]
    rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, hKt, hh, zero_dotProduct] at h1
    linarith
  · rintro ⟨⟨d₀, hd₀⟩, H⟩
    -- The symmetric system `[K X; Xᵀ 0](d, -c) = (ℓ, x₀)`.
    obtain ⟨y, hy⟩ := (exists_mulVec_eq_iff (fromBlocks K X Xᵀ 0) (Sum.elim ℓ x₀)).2 fun w hw => by
      obtain ⟨h, g, rfl⟩ : ∃ h g, w = Sum.elim h g := ⟨_, _, (Sum.elim_comp_inl_inr w).symm⟩
      rw [fromBlocks_transpose, fromBlocks_mulVec, hKt, transpose_transpose, transpose_zero,
        zero_mulVec, add_zero, ← Sum.elim_zero_zero, Sum.elim_eq_iff] at hw
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at hw
      obtain ⟨h1, h2⟩ := hw
      have hXg : h ⬝ᵥ (X *ᵥ g) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, h2, zero_dotProduct]
      have hKh : K *ᵥ h = 0 := (mulVec_eq_zero_iff_quad hK h).2 (by
        have := congrArg (h ⬝ᵥ ·) h1
        simpa [dotProduct_add, hXg] using this)
      rw [hKh, zero_add] at h1
      rw [sumElim_dotProduct_sumElim, H h h2 hKh, ← hd₀, mulVec_transpose, dotProduct_comm g,
        ← dotProduct_mulVec, h1, dotProduct_zero, add_zero]
    refine ⟨y ∘ Sum.inl, -(y ∘ Sum.inr), ?_, ?_⟩ <;>
      rw [fromBlocks_mulVec, Sum.elim_eq_iff] at hy
    · rw [← hy.1, mulVec_neg]; abel
    · simpa using hy.2

/-- **Moments that belong together**: if the table `[K ℓ; ℓᵀ v]` of data and target is positive
semidefinite, a combination `hᵀx` without variance has covariance zero with the target. -/
theorem dotProduct_eq_zero_of_jointCov (hJ : (jointCov K ℓ v).PosSemidef) {h : n → ℝ}
    (hh : K *ᵥ h = 0) : h ⬝ᵥ ℓ = 0 := by
  have hpar : ∀ t : ℝ, 0 ≤ 0 * (t * t) + (-2 * (h ⬝ᵥ ℓ)) * t + v := fun t => by
    have := hJ.dotProduct_mulVec_nonneg (padVec (t • h) (-1))
    rw [star_trivial, padVec_dotProduct_jointCov, predMse, mulVec_smul, hh, smul_zero,
      dotProduct_zero, smul_dotProduct, smul_eq_mul] at this
    linarith
  have := discrim_le_zero hpar
  rw [discrim] at this
  nlinarith [sq_nonneg (h ⬝ᵥ ℓ)]

omit [Fintype n] in
/-- `K` itself is positive semidefinite when the whole table is. -/
lemma posSemidef_of_jointCov (hJ : (jointCov K ℓ v).PosSemidef) : K.PosSemidef :=
  hJ.submatrix (some : n → Option n)

/-- **A best rule exists** (book, `thm:linear` (c)) for a table that is positive semidefinite, target
included, as soon as some weights are unbiased. -/
theorem exists_normal_of_jointCov (hJ : (jointCov K ℓ v).PosSemidef)
    (hU : ∃ d, Xᵀ *ᵥ d = x₀) : ∃ d c, K *ᵥ d - ℓ = X *ᵥ c ∧ Xᵀ *ᵥ d = x₀ :=
  (exists_normal_iff (posSemidef_of_jointCov hJ) X ℓ x₀).2
    ⟨hU, fun _ _ hh => dotProduct_eq_zero_of_jointCov hJ hh⟩

/-- **All best weights**: if `d` satisfies the condition, the weights `e` with the same `Xᵀe` that do
no worse are exactly those with `K(e - d) = 0`. -/
theorem predMse_le_iff_of_normal (hK : K.PosSemidef) {d e : n → ℝ} {c : q → ℝ}
    (hd : K *ᵥ d - ℓ = X *ᵥ c) (he : Xᵀ *ᵥ e = Xᵀ *ᵥ d) :
    predMse K ℓ v e ≤ predMse K ℓ v d ↔ K *ᵥ (e - d) = 0 := by
  rw [predMse_eq_add_of_normal hK.isHermitian ℓ v X hd he, mulVec_eq_zero_iff_quad hK]
  have := hK.dotProduct_mulVec_nonneg (e - d)
  simp only [star_trivial] at this
  constructor <;> intro h <;> linarith

/-- **The error of the best rule** (book, `eq:msebest`): `mse(d) = v - ℓᵀd + x₀ᵀλ` for weights with
`Kd - ℓ = Xλ` and `Xᵀd = x₀`. Any `K`. -/
theorem predMse_of_normal (v : ℝ) {d : n → ℝ} {c : q → ℝ} (hd : K *ᵥ d - ℓ = X *ᵥ c)
    (hx : Xᵀ *ᵥ d = x₀) : predMse K ℓ v d = v - ℓ ⬝ᵥ d + x₀ ⬝ᵥ c := by
  have h1 : d ⬝ᵥ (K *ᵥ d) = d ⬝ᵥ ℓ + x₀ ⬝ᵥ c := by
    rw [sub_eq_iff_eq_add.1 hd, dotProduct_add, dotProduct_mulVec d X, ← mulVec_transpose, hx,
      add_comm]
  rw [predMse, h1, dotProduct_comm ℓ]
  ring

/-! ### Numbers that do not belong together (Finding 210) -/

/-- `K = 0`, `ℓ = (1, 0)`, one unknown mean: the bordered system has no solution. -/
theorem not_exists_normal_example :
    ¬ ∃ (d : Fin 2 → ℝ) (c : Fin 1 → ℝ),
      (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ d - ![1, 0] = (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ c
        ∧ (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *ᵥ d = 1 := by
  rintro ⟨d, c, h, -⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [mulVec, dotProduct] at h0 h1
  linarith

/-- …and there is no best rule: for all weights with sum one, others with sum one have a smaller
"mean squared error", whatever `v` is. -/
theorem no_minimum_example (v : ℝ) (d : Fin 2 → ℝ) (_ : d 0 + d 1 = 1) :
    ∃ e : Fin 2 → ℝ, e 0 + e 1 = 1 ∧ predMse 0 ![1, 0] v e < predMse 0 ![1, 0] v d :=
  ⟨![d 0 + 1, -d 0], by simp, by
    simp [predMse, dotProduct, Fin.sum_univ_two]; linarith⟩

/-- With a `K` that is not positive semidefinite (`K = -I`, `ℓ = 0`) the system can have a solution,
`d = (1/2, 1/2)`, that is not a minimum. -/
theorem normal_not_minimum_example (v : ℝ) :
    (∃ c : Fin 1 → ℝ, (-1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1 / 2, 1 / 2] - 0
        = (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ c)
      ∧ predMse (-1) 0 v ![1, 0] < predMse (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 v ![1 / 2, 1 / 2] := by
  refine ⟨⟨![-1 / 2], ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [neg_mulVec, mulVec, dotProduct] <;> norm_num
  · simp [predMse, neg_mulVec, dotProduct, Fin.sum_univ_two]; norm_num

end Core
end Credibility
