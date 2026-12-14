import Credibility.Reserving.UltimatesPricing
import Credibility.Core.BlupUpdate

/-!
# A year's ultimate: Bornhuetter–Ferguson with the credibility rate as prior (Finding 113)

Pricing setting of `UltimatesPricing` (cells of accident years, variance proportional to the
pattern, any covariance `G ⪰ 0` of the years' levels, design `N`). The target is year `s`'s
**true** loss ratio `Y_s` (ultimate claims over volume), past or running. Its seen part is a
known combination of the data, `reportedᵀx = (claims so far)/w_s = p_s L̂_s` (`reported`), and
the rest is `(1 - p_s) · level_s` plus the unseen cells' own noise, which is uncorrelated with
all the data. Hence (`blup_trueRatio_eq_bf`, from `Core.blup_known_add`)

  `Ŷ_s = p_s L̂_s + (1 - p_s) · (BLUP of level_s)`:

**Bornhuetter–Ferguson with the credibility estimate of the year's level as prior**, the prior
computed from all the cells, the year's own included (at volume `w p`, `UltimatesPricing`).
Every predictor of the form `reported + (1 - p_s) d` errs by `(1 - p_s)² MSE_level(d)` plus the
unseen noise `(1 - p_s) s²/w` (`predMse_trueRatio_bf`): what a prior loses on the level, BF loses
scaled by `(1 - p_s)²`.

The level's BLUP is itself a credibility update (`blup_level_eq_update`, from
`Core.blup_eq_update`, on the chain-ladder ratios with `K = G + diag(s²/(w p))`): with `a` the best
predictor of `level_s` from the **other** years (any `G`), of error `V`,

  `BLUP(level_s) = m + Z (L̂_s - m)`, `m = aᵀL̂`, `Z = V / (V + s²/(w_s p_s))`.

So the BLUP of the year's ultimate is Mack's (2000) credible claims reserve exactly, the blend
`Z · CL + (1 - Z) · BF` with BF's prior `m`, for every `G` (`blup_trueRatio_eq_mack`).
Plain BF with the prior `m` (`Z = 0`) loses exactly `(1 - p_s)² V²/(V + s²/(w_s p_s))`
(`predMse_bf_sub_blup`), small for `p` near `0` (the noise `s²/(wp)` is large) and near `1`.
A prior from a subset of the other years (e.g. developed years only, leaving out the same
year's other cohorts when a year effect is shared) loses in addition its own distance to `a`
(`Core.predMse_eq_blup_add`). Second moments are given numbers; nothing distributional.
-/

open Finset Matrix

namespace Credibility.UltimatesPricing

variable {n m q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype q] [DecidableEq q]
variable {yr : n → m} {y : n → ℝ} {w s2 : m → ℝ}

variable (yr w) in
/-- The weights of year `s`'s claims so far over its volume, `(Σ_{yr i = s} x_i)/w_s = p_s L̂_s`:
the known part of the year's true loss ratio. -/
noncomputable def reported (s : m) : n → ℝ := fun i => if yr i = s then (w s)⁻¹ else 0

/-- The level of year `s` as a target: `Cov(level_t, level_s) = G t s`. -/
def levelTarget (G : Matrix m m ℝ) (s : m) : m → ℝ := fun t => G t s

variable (w s2) in
/-- Year `s`'s true loss ratio as a target: the level plus the year's own noise `s²/w`. -/
noncomputable def trueTarget (G : Matrix m m ℝ) (s : m) : m → ℝ :=
  fun t => G t s + if t = s then s2 s / w s else 0

omit [DecidableEq n] [Fintype m] in
lemma loadMat_transpose_mulVec_reported {s : m} (hws : w s ≠ 0) :
    (loadMat yr y w)ᵀ *ᵥ reported yr w s = devShare yr y s • Pi.single s 1 := by
  funext t
  simp only [mulVec, dotProduct, transpose_apply, loadMat, reported, Pi.smul_apply,
    smul_eq_mul, devShare]
  by_cases hts : t = s
  · subst hts
    simp only [Pi.single_eq_same, mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · field_simp
    · ring
  · rw [Pi.single_eq_of_ne hts, mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h1 h2 <;> simp_all

omit [DecidableEq n] in
lemma reported_dotProduct_cellTarget {s : m} (hws : w s ≠ 0) (lL : m → ℝ) :
    reported yr w s ⬝ᵥ cellTarget yr y w lL = devShare yr y s * lL s := by
  rw [cellTarget_eq, dotProduct_mulVec, ← mulVec_transpose,
    loadMat_transpose_mulVec_reported hws, smul_dotProduct, single_one_dotProduct, smul_eq_mul]

/-- **The covariances of the true loss ratio split**: `Kc + (1 - p)ℓ_level = ℓ_true`. -/
lemma cellCov_mulVec_reported (G : Matrix m m ℝ) {s : m} (hws : w s ≠ 0) :
    cellCov yr y w s2 G *ᵥ reported yr w s
        + (1 - devShare yr y s) • cellTarget yr y w (levelTarget G s)
      = cellTarget yr y w (trueTarget w s2 G s) := by
  have hB : (loadMat yr y w * G * (loadMat yr y w)ᵀ) *ᵥ reported yr w s
      = devShare yr y s • cellTarget yr y w (levelTarget G s) := by
    rw [← mulVec_mulVec, loadMat_transpose_mulVec_reported hws, mulVec_smul, ← mulVec_mulVec,
      mulVec_single_one, cellTarget_eq]
    rfl
  rw [cellCov, add_mulVec, hB]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, reported, cellTarget,
    trueTarget, levelTarget]
  by_cases h : yr i = s
  · simp only [h, ↓reduceIte]; field_simp; ring
  · simp only [h, ↓reduceIte]; ring

omit [DecidableEq n] [Fintype q] [DecidableEq q] in
lemma cellDesign_transpose_mulVec_reported (N : Matrix m q ℝ) {s : m} (hws : w s ≠ 0) :
    (cellDesign yr y w N)ᵀ *ᵥ reported yr w s + (1 - devShare yr y s) • N s = N s := by
  rw [cellDesign_eq, transpose_mul, ← mulVec_mulVec, loadMat_transpose_mulVec_reported hws,
    mulVec_smul, mulVec_single_one]
  have hc : Nᵀ.col s = N s := rfl
  rw [hc, ← add_smul]; simp


section Main

variable {G : Matrix m m ℝ} {N : Matrix m q ℝ}

/-- **Bornhuetter–Ferguson with the credibility rate as prior (Finding 113 (i))**: the best
linear unbiased predictor of year `s`'s true loss ratio is its claims so far over its volume
(`p_s L̂_s`) plus `(1 - p_s)` times the best predictor of the year's level, for every `G ⪰ 0`. -/
theorem blup_trueRatio_eq_bf (hG : G.PosSemidef) (hw : ∀ s, 0 < w s) (hs : ∀ s, 0 < s2 s)
    (hy : ∀ i, 0 < y i) (s : m) :
    Core.blup (cellCov yr y w s2 G) (cellDesign yr y w N)
        (cellTarget yr y w (trueTarget w s2 G s)) (N s)
      = reported yr w s + (1 - devShare yr y s) •
          Core.blup (cellCov yr y w s2 G) (cellDesign yr y w N)
            (cellTarget yr y w (levelTarget G s)) (N s) := by
  have hK := isUnit_iff_ne_zero.2 (cellCov_posDef (yr := yr) hG hw hs hy).det_pos.ne'
  have h := Core.blup_known_add hK (cellDesign yr y w N) (reported yr w s) (1 - devShare yr y s)
    (cellTarget yr y w (levelTarget G s)) (N s)
  rwa [cellCov_mulVec_reported G (hw s).ne', cellDesign_transpose_mulVec_reported N (hw s).ne']
    at h

/-- **…and the error of every BF-type predictor** `reported + (1 - p_s) d`: `(1 - p_s)²` times
`d`'s error for the level, plus the unseen cells' noise `(1 - p_s) s²/w`. -/
theorem predMse_trueRatio_bf (hG : G.PosSemidef) (hw : ∀ s, 0 < w s) (hs : ∀ s, 0 < s2 s)
    (hy : ∀ i, 0 < y i) (s : m) (d : n → ℝ) :
    Core.predMse (cellCov yr y w s2 G) (cellTarget yr y w (trueTarget w s2 G s))
        (G s s + s2 s / w s) (reported yr w s + (1 - devShare yr y s) • d)
      = (1 - devShare yr y s) ^ 2
          * Core.predMse (cellCov yr y w s2 G) (cellTarget yr y w (levelTarget G s)) (G s s) d
        + (1 - devShare yr y s) * s2 s / w s := by
  have hws := (hw s).ne'
  have hK := (cellCov_posDef (yr := yr) hG hw hs hy).isHermitian
  have h := Core.predMse_known_add hK (reported yr w s) (1 - devShare yr y s)
    (cellTarget yr y w (levelTarget G s)) (G s s) ((1 - devShare yr y s) * s2 s / w s) d
  rw [cellCov_mulVec_reported G hws] at h
  have hc := cellCov_mulVec_reported (yr := yr) (y := y) (s2 := s2) G hws
  have hKc : cellCov yr y w s2 G *ᵥ reported yr w s = cellTarget yr y w (trueTarget w s2 G s)
      - (1 - devShare yr y s) • cellTarget yr y w (levelTarget G s) := by
    rw [← hc]; abel
  have hv : reported yr w s ⬝ᵥ (cellCov yr y w s2 G *ᵥ reported yr w s)
      + 2 * (1 - devShare yr y s) * (reported yr w s ⬝ᵥ cellTarget yr y w (levelTarget G s))
      + (1 - devShare yr y s) ^ 2 * G s s + (1 - devShare yr y s) * s2 s / w s
      = G s s + s2 s / w s := by
    rw [hKc, dotProduct_sub, dotProduct_smul, reported_dotProduct_cellTarget hws,
      reported_dotProduct_cellTarget hws, smul_eq_mul]
    simp only [trueTarget, levelTarget, ↓reduceIte]
    ring
  rwa [hv] at h

omit [Fintype m] in
/-- The chain-ladder ratios' covariance `G + diag(s²/(w p))` is positive definite. -/
theorem ratioCov_posDef (hG : G.PosSemidef) (hw : ∀ s, 0 < w s) (hs : ∀ s, 0 < s2 s)
    (hy : ∀ i, 0 < y i) (hcell : ∀ s, ∃ i, yr i = s) : (ratioCov yr y w s2 G).PosDef := by
  have hD : (diagonal fun s => s2 s / (w s * devShare yr y s)).PosDef :=
    posDef_diagonal_iff.2 fun s => div_pos (hs s) (mul_pos (hw s) (devShare_pos hy hcell s))
  exact Matrix.PosDef.posSemidef_add hG hD

omit [DecidableEq n] in
/-- A year's chain-ladder ratio is its level plus own noise `s²/(w p)`: `Ke_s = ℓ + δe_s`. -/
lemma ratioCov_mulVec_single (G : Matrix m m ℝ) (s : m) :
    ratioCov yr y w s2 G *ᵥ Pi.single s 1
      = levelTarget G s + (s2 s / (w s * devShare yr y s)) • Pi.single s 1 := by
  funext t
  simp only [ratioCov, mulVec_single_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    levelTarget, Matrix.col_apply, Pi.single_apply]
  rw [Matrix.add_apply, diagonal_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- **The level's best predictor is a credibility update (Finding 113 (ii))**: if `a` is the
best predictor of year `s`'s level from the other years' chain-ladder ratios (no weight on `s`,
unbiased, first-order condition off `s`), with error `V`, then the best predictor from all the
years is `a + Z(e_s - a)`, `Z = V/(V + s²/(w_s p_s))`. Any `G ⪰ 0`. -/
theorem blup_level_eq_update (hG : G.PosSemidef) (hw : ∀ s, 0 < w s) (hs : ∀ s, 0 < s2 s)
    (hy : ∀ i, 0 < y i) (hcell : ∀ s, ∃ i, yr i = s) (hN : Function.Injective N.mulVec)
    {s : m} {a : m → ℝ} {c : q → ℝ} {α : ℝ} (ha0 : a s = 0) (hax : Nᵀ *ᵥ a = N s)
    (hnorm : ratioCov yr y w s2 G *ᵥ a - levelTarget G s = N *ᵥ c + α • Pi.single s 1) :
    Core.blup (ratioCov yr y w s2 G) N (levelTarget G s) (N s)
      = a + (Core.predMse (ratioCov yr y w s2 G) (levelTarget G s) (G s s) a
          / (Core.predMse (ratioCov yr y w s2 G) (levelTarget G s) (G s s) a
            + s2 s / (w s * devShare yr y s))) • (Pi.single s 1 - a) :=
  Core.blup_eq_update (ratioCov_posDef hG hw hs hy hcell) hN (ratioCov_mulVec_single G s)
    (by rw [mulVec_single_one]; rfl) rfl ha0 hax hnorm

/-- **Mack's credible claims reserve, exactly (Finding 113 (iii))**: the best predictor of year
`s`'s true loss ratio is `p_s L̂_s + (1 - p_s)(m + Z(L̂_s - m))`, with `m = aᵀL̂` the best prior
from the other years and `Z = V/(V + s²/(w_s p_s))`: the blend `Z · CL + (1 - Z) · BF`. -/
theorem blup_trueRatio_eq_mack (hG : G.PosSemidef) (hw : ∀ s, 0 < w s) (hs : ∀ s, 0 < s2 s)
    (hy : ∀ i, 0 < y i) (hcell : ∀ s, ∃ i, yr i = s) (hN : Function.Injective N.mulVec)
    {s : m} {a : m → ℝ} {c : q → ℝ} {α : ℝ} (ha0 : a s = 0) (hax : Nᵀ *ᵥ a = N s)
    (hnorm : ratioCov yr y w s2 G *ᵥ a - levelTarget G s = N *ᵥ c + α • Pi.single s 1) :
    Core.blup (cellCov yr y w s2 G) (cellDesign yr y w N)
        (cellTarget yr y w (trueTarget w s2 G s)) (N s)
      = reported yr w s + (1 - devShare yr y s) • (clMat yr y w *ᵥ
          (a + (Core.predMse (ratioCov yr y w s2 G) (levelTarget G s) (G s s) a
            / (Core.predMse (ratioCov yr y w s2 G) (levelTarget G s) (G s s) a
              + s2 s / (w s * devShare yr y s))) • (Pi.single s 1 - a))) := by
  rw [blup_trueRatio_eq_bf hG hw hs hy, blup_cells_eq_clMat_mulVec_blup hG hw hs hy hcell hN,
    blup_level_eq_update hG hw hs hy hcell hN ha0 hax hnorm]

/-- The level error of lifted chain-ladder weights is their error on the ratios. -/
lemma predMse_level_clMat (hw : ∀ s, 0 < w s) (hy : ∀ i, 0 < y i)
    (hcell : ∀ s, ∃ i, yr i = s) (s : m) (b : m → ℝ) :
    Core.predMse (cellCov yr y w s2 G) (cellTarget yr y w (levelTarget G s)) (G s s)
        (clMat yr y w *ᵥ b)
      = Core.predMse (ratioCov yr y w s2 G) (levelTarget G s) (G s s) b := by
  have hwp : ∀ s, w s * devShare yr y s ≠ 0 :=
    fun s => (mul_pos (hw s) (devShare_pos hy hcell s)).ne'
  rw [← Core.predMse_mulVec, clMat_transpose_mul_cellCov_mul_clMat G hwp,
    clMat_transpose_mulVec_cellTarget _ hwp]

/-- **What plain Bornhuetter–Ferguson loses (Finding 113 (iv))**: BF with the prior `m = aᵀL̂`
from the other years (error `V`) has exactly `(1 - p_s)² V²/(V + s²/(w_s p_s))` more error than
the best predictor of the year's true loss ratio. -/
theorem predMse_bf_sub_blup (hG : G.PosSemidef) (hw : ∀ s, 0 < w s) (hs : ∀ s, 0 < s2 s)
    (hy : ∀ i, 0 < y i) (hcell : ∀ s, ∃ i, yr i = s) (hN : Function.Injective N.mulVec)
    {s : m} {a : m → ℝ} {c : q → ℝ} {α : ℝ} (ha0 : a s = 0) (hax : Nᵀ *ᵥ a = N s)
    (hnorm : ratioCov yr y w s2 G *ᵥ a - levelTarget G s = N *ᵥ c + α • Pi.single s 1) :
    Core.predMse (cellCov yr y w s2 G) (cellTarget yr y w (trueTarget w s2 G s))
        (G s s + s2 s / w s) (reported yr w s + (1 - devShare yr y s) • (clMat yr y w *ᵥ a))
      - Core.predMse (cellCov yr y w s2 G) (cellTarget yr y w (trueTarget w s2 G s))
        (G s s + s2 s / w s) (Core.blup (cellCov yr y w s2 G) (cellDesign yr y w N)
          (cellTarget yr y w (trueTarget w s2 G s)) (N s))
      = (1 - devShare yr y s) ^ 2
          * (Core.predMse (ratioCov yr y w s2 G) (levelTarget G s) (G s s) a ^ 2
            / (Core.predMse (ratioCov yr y w s2 G) (levelTarget G s) (G s s) a
              + s2 s / (w s * devShare yr y s))) := by
  rw [blup_trueRatio_eq_bf hG hw hs hy, blup_cells_eq_clMat_mulVec_blup hG hw hs hy hcell hN,
    predMse_trueRatio_bf hG hw hs hy, predMse_trueRatio_bf hG hw hs hy,
    predMse_level_clMat hw hy hcell, predMse_level_clMat hw hy hcell]
  have h := Core.predMse_sub_blup_update (v := G s s) (ratioCov_posDef hG hw hs hy hcell) hN
    (ratioCov_mulVec_single G s) (by rw [mulVec_single_one]; rfl) rfl ha0 hax hnorm
  rw [← h]; ring

end Main

end Credibility.UltimatesPricing
