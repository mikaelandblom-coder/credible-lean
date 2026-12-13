import Credibility.Core.Blup
/-!
# Estimated ultimates as pricing data: the volume rule `w·p` (Finding 89, T8)

A pricing step that credibility-weights accident years whose ultimates are still developing.
Cells `i` (increments of any development triangle, annual or monthly, paid or incurred; the
current year's earned months are cells too) belong to accident years `yr i` and carry the pattern
increment `y i > 0`; `p s = Σ_{yr i = s} y i` is the share of year `s` developed so far
(`devShare`). In the additive model with a random level and variance proportional to the pattern
(`notes/ultimates-pricing.md` §1, §3),

  `cov(X_i, X_j) = w_{yr i} y_i · G_{yr i, yr j} · w_{yr j} y_j + [i = j] w_{yr i} s²_{yr i} y_i`

(`cellCov`: `G` the covariance of the years' levels, any `G ⪰ 0`: AR(1), a market level,
anything; `s²` the process noise, per year), and the target `Y` has
`cov(X_i, Y) = w_{yr i} y_i · lL_{yr i}` (`cellTarget`) and design rows `w_{yr i} y_i · N_{yr i}`
(`cellDesign`). Two targets of this form:

* next year's level (or any combination of levels): `lL_s = Cov(level_s, Y)`;
* a year's **true** loss ratio, past or current (weight `b_s` in `Y`):
  `lL_s = Cov(level_s, Y) + b_s s²_s / w_s`, since the year's not-yet-seen noise is part of its
  true ultimate, the own noise enters at the full volume `w` (`notes/current-year-ultimate.md` §3).

**Result** (`blup_cells_eq_clMat_mulVec_blup`, `predMse_blup_clRatios_eq_cells`): the best linear
unbiased predictor from all the cells is the Core best predictor from the chain-ladder loss ratios
`L̂_s = x_s/(w_s p_s)` (`clMat`, `x_s` the year's latest cumulative) with

  `K = G + diag(s²/(w p))`, `ℓ = lL`, design `N` (`ratioCov`),

lifted (weight `c_s/(w_s p_s)` on each cell of year `s`), and both have the same error. In words:
a chain-ladder loss ratio is a credibility observation with volume `w·p`, and reducing each year
to it loses nothing, for every covariance between the years' levels. The proof is the Core
lifting lemma `Core.blup_eq_mulVec_blup_aggregate` with `B = loadMat` ("proportional to the pattern within
a year"). Without proportional variance, or with a calendar (diagonal) effect, `KA` leaves the
range of `B` and the reduction has a price (`Core.predMse_aggregate_eq_blup_add`).
Second moments are given numbers; nothing distributional.
-/

open Finset Matrix

namespace Credibility.UltimatesPricing

variable {n m q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype q] [DecidableEq q]
variable (yr : n → m) (y : n → ℝ) (w s2 : m → ℝ)

/-- The developed share `p_s = Σ_{yr i = s} y_i` of accident year `s`. -/
def devShare (s : m) : ℝ := ∑ i, if yr i = s then y i else 0

/-- "Proportional to the pattern within a year": column `s` is `w_s y_i` on year `s`'s cells. -/
def loadMat : Matrix n m ℝ := fun i s => if yr i = s then w s * y i else 0

/-- The chain-ladder loss ratios `L̂_s = x_s/(w_s p_s) = (clMatᵀ x)_s`. -/
noncomputable def clMat : Matrix n m ℝ := fun i s => if yr i = s then (w s * devShare yr y s)⁻¹ else 0

/-- The covariance of the cells: the levels' covariance `G` through the pattern, plus process noise
with variance proportional to the pattern, `w s² y` (`cellCov_apply`). -/
def cellCov (G : Matrix m m ℝ) : Matrix n n ℝ :=
  loadMat yr y w * G * (loadMat yr y w)ᵀ + diagonal fun i => w (yr i) * s2 (yr i) * y i

/-- The covariances of the cells with the target: `w_{yr i} y_i lL_{yr i}`. -/
def cellTarget (lL : m → ℝ) : n → ℝ := fun i => w (yr i) * y i * lL (yr i)

/-- The design of the cells: mean `w_{yr i} y_i · (Nβ)_{yr i}`. -/
def cellDesign (N : Matrix m q ℝ) : Matrix n q ℝ := fun i k => w (yr i) * y i * N (yr i) k

/-- The covariance of the chain-ladder loss ratios: the levels' `G` plus noise `s²/(w p)`, i.e.
volume `w·p`. -/
noncomputable def ratioCov (G : Matrix m m ℝ) : Matrix m m ℝ :=
  G + diagonal fun s => s2 s / (w s * devShare yr y s)

omit [Fintype n] in
lemma cellCov_apply (G : Matrix m m ℝ) (i j : n) :
    cellCov yr y w s2 G i j = w (yr i) * y i * G (yr i) (yr j) * (w (yr j) * y j)
      + if i = j then w (yr i) * s2 (yr i) * y i else 0 := by
  rw [cellCov, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, loadMat, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {yr y w s2}

omit [Fintype m] in
lemma devShare_pos (hy : ∀ i, 0 < y i) (hcell : ∀ s, ∃ i, yr i = s) (s : m) :
    0 < devShare yr y s := by
  obtain ⟨i₀, hi₀⟩ := hcell s
  unfold devShare
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀), ite_eq_left_of_eq_true _ _ (eq_true hi₀)]
  have : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, (if yr i = s then y i else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> [exact (hy i).le; exact le_refl 0]
  linarith [hy i₀]

omit [DecidableEq n] [Fintype m] in
/-- `AᵀB = 1`: summing a year's cells with weight `1/(w p)` undoes "`w y` on the year's cells". -/
lemma clMat_transpose_mul_loadMat (hwp : ∀ s, w s * devShare yr y s ≠ 0) :
    (clMat yr y w)ᵀ * loadMat yr y w = 1 := by
  refine Matrix.ext fun s t => ?_
  simp only [Matrix.mul_apply, transpose_apply, clMat, loadMat, ite_mul, zero_mul, mul_ite,
    mul_zero]
  by_cases hst : s = t
  · subst hst
    rw [Matrix.one_apply_eq]
    have e : (∑ j, if yr j = s then (if yr j = s then (w s * devShare yr y s)⁻¹ * (w s * y j)
        else 0) else 0) = (w s * devShare yr y s)⁻¹ * (w s * devShare yr y s) := by
      rw [devShare, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [e]
    exact inv_mul_cancel₀ (hwp s)
  · rw [Matrix.one_apply_ne hst]
    exact Finset.sum_eq_zero fun i _ => by
      by_cases h : yr i = t
      · simp [h, Ne.symm hst]
      · simp [h]

omit [DecidableEq n] [Fintype m] in
lemma loadMat_transpose_mul_clMat (hwp : ∀ s, w s * devShare yr y s ≠ 0) :
    (loadMat yr y w)ᵀ * clMat yr y w = 1 := by
  have h := congrArg Matrix.transpose (clMat_transpose_mul_loadMat (yr := yr) (y := y) hwp)
  rwa [transpose_mul, transpose_transpose, transpose_one] at h

/-- The noise moves into the range of `B` after aggregation: `D A = B diag(s²/(w p))`. -/
lemma diagonal_mul_clMat :
    (diagonal fun i => w (yr i) * s2 (yr i) * y i) * clMat yr y w
      = loadMat yr y w * diagonal fun s => s2 s / (w s * devShare yr y s) := by
  refine Matrix.ext fun i t => ?_
  rw [diagonal_mul, mul_diagonal]
  simp only [clMat, loadMat]
  split_ifs with h
  · subst h; rw [div_eq_mul_inv]; ring
  · simp

/-- **`KA = BM`**: the cells' covariance with the loss ratios is proportional to the pattern
within each year, `M = ratioCov`. -/
lemma cellCov_mul_clMat (G : Matrix m m ℝ) (hwp : ∀ s, w s * devShare yr y s ≠ 0) :
    cellCov yr y w s2 G * clMat yr y w = loadMat yr y w * ratioCov yr y w s2 G := by
  rw [cellCov, Matrix.add_mul, diagonal_mul_clMat, Matrix.mul_assoc _ (loadMat yr y w)ᵀ,
    loadMat_transpose_mul_clMat hwp, Matrix.mul_one, ratioCov, Matrix.mul_add]

omit [Fintype n] [DecidableEq n] in
lemma cellTarget_eq (lL : m → ℝ) : cellTarget yr y w lL = loadMat yr y w *ᵥ lL := by
  funext i
  rw [mulVec, dotProduct, Finset.sum_eq_single (yr i) (fun b _ hb => by simp [loadMat, Ne.symm hb])
    (by simp)]
  simp [loadMat, cellTarget]

omit [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] in
lemma cellDesign_eq (N : Matrix m q ℝ) : cellDesign yr y w N = loadMat yr y w * N := by
  refine Matrix.ext fun i k => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single (yr i)
    (fun b _ hb => by simp [loadMat, Ne.symm hb]) (by simp)]
  simp [loadMat, cellDesign]

/-- The loss ratios' covariance is `AᵀKA = G + diag(s²/(w p))`: volume `w·p`. -/
lemma clMat_transpose_mul_cellCov_mul_clMat (G : Matrix m m ℝ)
    (hwp : ∀ s, w s * devShare yr y s ≠ 0) :
    (clMat yr y w)ᵀ * cellCov yr y w s2 G * clMat yr y w = ratioCov yr y w s2 G := by
  rw [Matrix.mul_assoc, cellCov_mul_clMat G hwp, ← Matrix.mul_assoc,
    clMat_transpose_mul_loadMat hwp, Matrix.one_mul]

omit [DecidableEq n] in
lemma clMat_transpose_mulVec_cellTarget (lL : m → ℝ) (hwp : ∀ s, w s * devShare yr y s ≠ 0) :
    (clMat yr y w)ᵀ *ᵥ cellTarget yr y w lL = lL := by
  rw [cellTarget_eq, mulVec_mulVec, clMat_transpose_mul_loadMat hwp, one_mulVec]

omit [DecidableEq n] [Fintype q] [DecidableEq q] in
lemma clMat_transpose_mul_cellDesign (N : Matrix m q ℝ) (hwp : ∀ s, w s * devShare yr y s ≠ 0) :
    (clMat yr y w)ᵀ * cellDesign yr y w N = N := by
  rw [cellDesign_eq, ← Matrix.mul_assoc, clMat_transpose_mul_loadMat hwp, Matrix.one_mul]

omit [Fintype n] in
/-- `K_D ≻ 0`: positive noise on every cell plus the levels' `BGBᵀ ⪰ 0`. -/
theorem cellCov_posDef {G : Matrix m m ℝ} (hG : G.PosSemidef) (hw : ∀ s, 0 < w s)
    (hs : ∀ s, 0 < s2 s) (hy : ∀ i, 0 < y i) : (cellCov yr y w s2 G).PosDef := by
  have hD : (diagonal fun i => w (yr i) * s2 (yr i) * y i).PosDef :=
    posDef_diagonal_iff.2 fun i => mul_pos (mul_pos (hw _) (hs _)) (hy i)
  have hB : (loadMat yr y w * G * (loadMat yr y w)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hG.mul_mul_conjTranspose_same (loadMat yr y w)
  exact Matrix.PosDef.posSemidef_add hB hD

omit [DecidableEq n] [DecidableEq q] in
lemma cellDesign_injective {N : Matrix m q ℝ} (hN : Function.Injective N.mulVec)
    (hwp : ∀ s, w s * devShare yr y s ≠ 0) :
    Function.Injective (cellDesign yr y w N).mulVec := by
  intro u v h
  apply hN
  have := congrArg ((clMat yr y w)ᵀ *ᵥ ·) h
  simpa only [mulVec_mulVec, clMat_transpose_mul_cellDesign N hwp] using this

/-- **The volume rule `w·p` is exact (Finding 89 (i)–(ii))**: under variance proportional to the
pattern, the best linear unbiased predictor from all the cells is the Core best predictor from the
chain-ladder loss ratios `x_s/(w_s p_s)` with `K = G + diag(s²/(w p))`, `ℓ = lL`, design `N`,
lifted: `d* = A c*`. Holds for every covariance `G ⪰ 0` of the years' levels and for every target
whose covariance with the cells is `w y · lL` (next year's level; a past or current year's true
loss ratio, with `b s²/w` in `lL`). -/
theorem blup_cells_eq_clMat_mulVec_blup {G : Matrix m m ℝ} (hG : G.PosSemidef)
    (hw : ∀ s, 0 < w s) (hs : ∀ s, 0 < s2 s) (hy : ∀ i, 0 < y i)
    (hcell : ∀ s, ∃ i, yr i = s) {N : Matrix m q ℝ} (hN : Function.Injective N.mulVec)
    (lL : m → ℝ) (x₀ : q → ℝ) :
    Core.blup (cellCov yr y w s2 G) (cellDesign yr y w N) (cellTarget yr y w lL) x₀
      = clMat yr y w *ᵥ Core.blup (ratioCov yr y w s2 G) N lL x₀ := by
  have hwp : ∀ s, w s * devShare yr y s ≠ 0 :=
    fun s => (mul_pos (hw s) (devShare_pos hy hcell s)).ne'
  have hAB : IsUnit ((clMat yr y w)ᵀ * loadMat yr y w) := by
    rw [clMat_transpose_mul_loadMat hwp]; exact isUnit_one
  rw [Core.blup_eq_mulVec_blup_aggregate (cellCov_posDef hG hw hs hy)
    (cellDesign_injective hN hwp) _ _ (cellCov_mul_clMat G hwp) (cellTarget_eq lL)
    (cellDesign_eq N) hAB, clMat_transpose_mul_cellCov_mul_clMat G hwp,
    clMat_transpose_mul_cellDesign N hwp, clMat_transpose_mulVec_cellTarget lL hwp]

/-- …and the price from the chain-ladder loss ratios (volume `w·p`) has exactly the error of the
best predictor from all the cells: reducing each year to its ultimate loses nothing. -/
theorem predMse_blup_clRatios_eq_cells {G : Matrix m m ℝ} (hG : G.PosSemidef)
    (hw : ∀ s, 0 < w s) (hs : ∀ s, 0 < s2 s) (hy : ∀ i, 0 < y i)
    (hcell : ∀ s, ∃ i, yr i = s) {N : Matrix m q ℝ} (hN : Function.Injective N.mulVec)
    (lL : m → ℝ) (v : ℝ) (x₀ : q → ℝ) :
    Core.predMse (ratioCov yr y w s2 G) lL v (Core.blup (ratioCov yr y w s2 G) N lL x₀)
      = Core.predMse (cellCov yr y w s2 G) (cellTarget yr y w lL) v
          (Core.blup (cellCov yr y w s2 G) (cellDesign yr y w N) (cellTarget yr y w lL) x₀) := by
  have hwp : ∀ s, w s * devShare yr y s ≠ 0 :=
    fun s => (mul_pos (hw s) (devShare_pos hy hcell s)).ne'
  rw [blup_cells_eq_clMat_mulVec_blup hG hw hs hy hcell hN, ← Core.predMse_mulVec,
    clMat_transpose_mul_cellCov_mul_clMat G hwp, clMat_transpose_mulVec_cellTarget lL hwp]

end Credibility.UltimatesPricing
