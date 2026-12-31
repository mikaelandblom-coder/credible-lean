import Credibility.Core.BlupSingular
import Credibility.Core.Core
/-!
# Error and total for any level covariances [B]

Book, `book/chapters/ch05.tex`, Theorem `thm:levels`. The means are `Ȳⱼ = μⱼ + εⱼ` with one unknown
mean, levels with **any** covariance matrix `L ⪰ 0`, and errors that are uncorrelated with each
other and with the levels, `Var εⱼ = vⱼ > 0`: `K = L + diag(v)`. With `dⱼ = blupWeight K L j`, the
weights of the best premium for `μⱼ`:

* `predMse_blupWeight_eq_own`: its mean squared error is `d_jj vⱼ`, the own weight times the own
  error variance; `blupWeight_self_pos`, `blupWeight_self_le_one`: `0 < d_jj ≤ 1`;
* `sum_mul_blupWeight_eq_iff`: `Σⱼ uⱼPⱼ = Σⱼ uⱼȲⱼ` for all data iff `uⱼvⱼ` is the same for all `j`;
  `sum_volume_mul_blupWeight`: so the volumes keep the total when `vⱼ = σ²/wⱼ`.

The total generalizes `bs_balance` (uncorrelated levels of equal variance). It is known for the
hierarchical model (Gisler 1987, without proof).
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J] {L : Matrix J J ℝ} {v : J → ℝ}

omit [Fintype J] in
/-- `L + diag(v) ≻ 0` when `L ⪰ 0` and every `vⱼ > 0`. -/
lemma posDef_add_diagonal [Finite J] (hL : L.PosSemidef) (hv : ∀ j, 0 < v j) :
    (L + diagonal v).PosDef :=
  PosDef.posSemidef_add hL (posDef_diagonal_iff.2 hv)

/-- **The error is the own weight times the own error variance** (book, `thm:levels` (a)):
`MSE(Pⱼ*) = d_jj vⱼ`. -/
theorem predMse_blupWeight_eq_own (hL : L.PosSemidef) (hv : ∀ j, 0 < v j) (j : J) :
    predMse (L + diagonal v) (L j) (L j j) (blupWeight (L + diagonal v) L j)
      = blupWeight (L + diagonal v) L j j * v j := by
  have hK := posDef_add_diagonal hL hv
  have : Nonempty J := ⟨j⟩
  set d := blupWeight (L + diagonal v) L j
  set c := (1 - 1 ⬝ᵥ ((L + diagonal v)⁻¹ *ᵥ L j)) * (invTotal (L + diagonal v))⁻¹
  have hn : ∀ i, ((L + diagonal v) *ᵥ d) i - L j i = c := mulVec_blupWeight hK L j
  -- row `j` of the normal equations: `Lⱼᵀd + vⱼd_jj - L_jj = c`
  have hj := hn j
  rw [add_mulVec, Pi.add_apply, mulVec_diagonal] at hj
  change L j ⬝ᵥ d + v j * d j - L j j = c at hj
  rw [predMse_of_normal (X := replicateCol Unit (1 : J → ℝ)) (x₀ := 1) (c := fun _ => c) (L j j)
    (by funext i; simpa [mulVec, dotProduct] using hn i)
    (by rw [replicateCol_one_transpose_mulVec, sum_blupWeight hK]; rfl)]
  simp only [one_dotProduct, univ_unique, sum_singleton] at hj ⊢
  linarith

/-- The error of weights `d` with the levels and the errors apart:
`(d - eⱼ)ᵀL(d - eⱼ) + Σᵢ dᵢ²vᵢ`. -/
lemma predMse_add_diagonal (hL : L.IsHermitian) (j : J) (d : J → ℝ) :
    predMse (L + diagonal v) (L j) (L j j) d
      = (d - Pi.single j 1) ⬝ᵥ (L *ᵥ (d - Pi.single j 1)) + ∑ i, d i ^ 2 * v i := by
  have h1 : L *ᵥ Pi.single j 1 = L j := by
    funext i
    simpa using hL.apply j i
  have h2 : Pi.single j 1 ⬝ᵥ (L *ᵥ d) = d ⬝ᵥ L j := by
    rw [single_dotProduct, one_mul, dotProduct_comm]; rfl
  have h3 : d ⬝ᵥ (diagonal v *ᵥ d) = ∑ i, d i ^ 2 * v i := by
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  rw [predMse, add_mulVec, dotProduct_add, h3, mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, h1, h2, single_dotProduct, one_mul]
  ring

/-- **The own weight is positive** (book, `thm:levels` (a)). -/
theorem blupWeight_self_pos (hL : L.PosSemidef) (hv : ∀ j, 0 < v j) (j : J) :
    0 < blupWeight (L + diagonal v) L j j := by
  have : Nonempty J := ⟨j⟩
  have hsum := sum_blupWeight (posDef_add_diagonal hL hv) L j
  refine pos_of_mul_pos_left ?_ (hv j).le
  rw [← predMse_blupWeight_eq_own hL hv, predMse_add_diagonal hL.isHermitian]
  set d := blupWeight (L + diagonal v) L j
  have h0 := hL.dotProduct_mulVec_nonneg (d - Pi.single j 1)
  simp only [star_trivial] at h0
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  exact add_pos_of_nonneg_of_pos h0 (sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hv i).le)
    ⟨i, mem_univ i, mul_pos (by positivity) (hv i)⟩)

/-- **The own weight is at most one** (book, `thm:levels` (a)): the own mean, with error `vⱼ`, is
one of the premiums allowed. -/
theorem blupWeight_self_le_one (hL : L.PosSemidef) (hv : ∀ j, 0 < v j) (j : J) :
    blupWeight (L + diagonal v) L j j ≤ 1 := by
  have h := blupWeight_optimal (posDef_add_diagonal hL hv) L j (Pi.single j 1) (by simp)
  have hown : predMse (L + diagonal v) (L j) (L j j) (Pi.single j 1) = v j := by
    rw [predMse_add_diagonal hL.isHermitian, sub_self, zero_dotProduct, zero_add,
      sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [predMse_blupWeight_eq_own hL hv] at h
  exact le_of_mul_le_mul_right (by linarith) (hv j)

/-- **The total comes out right for any level covariances** (book, `thm:levels` (b)):
`Σⱼ uⱼPⱼ* = Σⱼ uⱼȲⱼ` for all data iff `uⱼvⱼ` is the same for all `j`. -/
theorem sum_mul_blupWeight_eq_iff (hL : L.PosSemidef) (hv : ∀ j, 0 < v j) (u : J → ℝ) :
    (∀ y : J → ℝ, ∑ j, u j * (blupWeight (L + diagonal v) L j ⬝ᵥ y) = ∑ j, u j * y j)
      ↔ ∃ c, ∀ j, u j * v j = c := by
  have hK := posDef_add_diagonal hL hv
  set d := blupWeight (L + diagonal v) L
  set nu : J → ℝ := fun j =>
    (1 - 1 ⬝ᵥ ((L + diagonal v)⁻¹ *ᵥ L j)) * (invTotal (L + diagonal v))⁻¹
  -- the weights of `Q = Σⱼ uⱼ(Ȳⱼ - Pⱼ*)`
  set h : J → ℝ := u - ∑ j, u j • d j with hh
  have hQ : ∀ y : J → ℝ, h ⬝ᵥ y = ∑ j, u j * y j - ∑ j, u j * (d j ⬝ᵥ y) := fun y => by
    rw [hh, sub_dotProduct, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    rfl
  have hiff : (∀ y : J → ℝ, ∑ j, u j * (d j ⬝ᵥ y) = ∑ j, u j * y j) ↔ h = 0 := by
    constructor
    · intro H
      exact dotProduct_eq_zero_iff.1 fun y => by rw [hQ, H, sub_self]
    · intro H y
      have := hQ y
      rw [H, zero_dotProduct] at this
      linarith
  -- `Cov(Q, Ȳᵢ) = uᵢvᵢ - Σⱼ uⱼνⱼ`
  have hcov : ∀ i, ((L + diagonal v) *ᵥ h) i = u i * v i - ∑ j, u j * nu j := fun i => by
    have h1 : ((L + diagonal v) *ᵥ ∑ j, u j • d j) i = ∑ j, u j * (L j i + nu j) := by
      rw [mulVec_sum, Finset.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      have hn : ((L + diagonal v) *ᵥ d j) i - L j i = nu j := mulVec_blupWeight hK L j i
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, ← hn, add_sub_cancel]
    have h2 : (L *ᵥ u) i = ∑ j, u j * L j i :=
      sum_congr rfl fun j _ => by
        have hs : L i j = L j i := by simpa using hL.isHermitian.apply j i
        change L i j * u j = _
        rw [hs, mul_comm]
    rw [hh, mulVec_sub, Pi.sub_apply, h1, add_mulVec, Pi.add_apply, h2, mulVec_diagonal]
    simp only [mul_add, sum_add_distrib]
    ring
  rw [hiff]
  constructor
  · intro H
    refine ⟨∑ j, u j * nu j, fun i => ?_⟩
    have := hcov i
    rw [H, mulVec_zero, Pi.zero_apply] at this
    linarith
  · rintro ⟨c, hc⟩
    -- `Q` is a contrast with the same covariance with every mean, so `Var Q = 0`
    have hsum : ∑ i, h i = 0 := by
      have := hQ 1
      simp only [dotProduct_one, Pi.one_apply, mul_one] at this
      rw [this, sub_eq_zero]
      refine sum_congr rfl fun j _ => ?_
      have : Nonempty J := ⟨j⟩
      rw [sum_blupWeight hK, mul_one]
    by_contra hne
    have hpos := hK.dotProduct_mulVec_pos hne
    have : (L + diagonal v) *ᵥ h = fun _ => c - ∑ j, u j * nu j := by
      funext i; rw [hcov, hc]
    rw [star_trivial, this, dotProduct, ← sum_mul, hsum, zero_mul] at hpos
    exact hpos.false

/-- **The volumes keep the total** (book, `thm:levels` (b)): with `vⱼ = σ²/wⱼ`, for all data and any
level covariances, `Σⱼ wⱼPⱼ* = Σⱼ wⱼȲⱼ`. -/
theorem sum_volume_mul_blupWeight (hL : L.PosSemidef) {σ2 : ℝ} (hσ : 0 < σ2) {w : J → ℝ}
    (hw : ∀ j, 0 < w j) (y : J → ℝ) :
    ∑ j, w j * (blupWeight (L + diagonal fun i => σ2 / w i) L j ⬝ᵥ y) = ∑ j, w j * y j :=
  (sum_mul_blupWeight_eq_iff hL (fun j => div_pos hσ (hw j)) w).2
    ⟨σ2, fun j => mul_div_cancel₀ σ2 (hw j).ne'⟩ y

end Core
end Credibility
