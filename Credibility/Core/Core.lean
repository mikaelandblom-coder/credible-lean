import Mathlib
import Credibility.Core.Blend
import Credibility.Core.Weights
import Credibility.Fitting.OffDiagonal
import Credibility.Core.Blup
import Credibility.ForMathlib.Matrix.Spectrum

/-!
# The credibility factor at the level of `K` (thesis §2.5, eqs. (24)–(26))

Everything here only needs the covariance matrix `K` of the cohort estimates,
the heterogeneity `τ²` and the cohort variances `vⱼ = σ²ⱼⱼ`, so that
`Var(μ̂ⱼ) = τ² + vⱼ` and `Kⱼⱼ = τ² + vⱼ`. The models (`Unequal`, and `Model` as
its case `Tⱼ = T`) build their own `K` and take these results as corollaries.
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {K : Matrix J J ℝ} {τ2 : ℝ} {v : J → ℝ}

/-- The moments entering the blend for cohort `j` (§2.4), with the GLS weights
`b` of `K` and `s² = 1/K⁻¹ₓₓ`. -/
noncomputable def moments (K : Matrix J J ℝ) (τ2 : ℝ) (v : J → ℝ) (j : J) : BlendMoments where
  varCohort := τ2 + v j
  varPortfolio := (invTotal K)⁻¹
  varTarget := τ2
  covEst := (K *ᵥ glsWeight K) j
  covCohortTarget := τ2
  covPortfolioTarget := glsWeight K j * τ2

/-! ### A general level covariance

The cohort levels may be correlated: `cov(μᵢ, μⱼ) = Lᵢⱼ` for a level covariance
matrix `L`. The thesis has `L = τ²I`; a shared level within groups
(`Hierarchical.lean`) has other `L`. Only `cov(μ̂ⱼ, μⱼ) = Lⱼⱼ` and
`cov(μ̂, μⱼ) = (L b)ⱼ` depend on it. -/

/-- The moments entering the blend for cohort `j` (§2.4) when the cohort
estimates have covariance `K`, the levels have covariance `L` and
`Var(μ̂ⱼ) = d` (`= Kⱼⱼ` in every model): the GLS weights `b` of `K`,
`s² = 1/K⁻¹ₓₓ`, `Var(μⱼ) = cov(μ̂ⱼ, μⱼ) = Lⱼⱼ` and `cov(μ̂, μⱼ) = (L b)ⱼ`. -/
noncomputable def levelMoments (K L : Matrix J J ℝ) (d : ℝ) (j : J) : BlendMoments where
  varCohort := d
  varPortfolio := (invTotal K)⁻¹
  varTarget := L j j
  covEst := (K *ᵥ glsWeight K) j
  covCohortTarget := L j j
  covPortfolioTarget := (L *ᵥ glsWeight K) j

/-- `Var(μ̂ⱼ - μ̂) = Var(μ̂ⱼ) - s²`, using `K b = s² u`. -/
theorem levelMoments_gap_eq (hK : K.PosDef) (L : Matrix J J ℝ) (d : ℝ) (j : J) :
    (levelMoments K L d j).gap = d - (invTotal K)⁻¹ := by
  simp only [BlendMoments.gap, levelMoments, mulVec_glsWeight hK]
  ring

/-- Eq. (26) for a general level covariance:
`zⱼ = (Lⱼⱼ - (L b)ⱼ) / (Var(μ̂ⱼ) - s²)`. -/
theorem levelMoments_bestZ_eq (hK : K.PosDef) (L : Matrix J J ℝ) (d : ℝ) (j : J) :
    (levelMoments K L d j).bestZ = (L j j - (L *ᵥ glsWeight K) j) / (d - (invTotal K)⁻¹) := by
  rw [BlendMoments.bestZ, levelMoments_gap_eq hK]
  simp only [levelMoments, mulVec_glsWeight hK]
  ring

/-- The thesis moments are the case `L = τ²I`, `d = τ² + vⱼ`. -/
theorem moments_eq_levelMoments (j : J) :
    moments K τ2 v j = levelMoments K (τ2 • (1 : Matrix J J ℝ)) (τ2 + v j) j := by
  simp only [moments, levelMoments, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.one_apply_eq, mul_one]
  rw [mul_comm]

/-- `Var(μ̂ⱼ - μ̂) = τ² + vⱼ - s²`, using `K b = s² u`. -/
theorem gap_eq (hK : K.PosDef) (j : J) :
    (moments K τ2 v j).gap = τ2 + v j - (invTotal K)⁻¹ := by
  rw [moments_eq_levelMoments, levelMoments_gap_eq hK]

/-- Eq. (26): `zⱼ = (1 - bⱼ) τ² / (τ² + vⱼ - s²)`. -/
theorem bestZ_eq (hK : K.PosDef) (j : J) :
    (moments K τ2 v j).bestZ = (1 - glsWeight K j) * τ2 / (τ2 + v j - (invTotal K)⁻¹) := by
  rw [moments_eq_levelMoments, levelMoments_bestZ_eq hK]
  simp only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Matrix.one_apply_eq, mul_one]
  ring

/-- Scaling `K`, `τ²` and `v` by `c ≠ 0` scales all blend moments by `c`. -/
theorem moments_smul {c : ℝ} (hc : c ≠ 0) (j : J) :
    moments (c • K) (c * τ2) (c • v) j = (moments K τ2 v j).smul c := by
  simp only [moments, BlendMoments.smul, glsWeight_smul K hc, invTotal_smul K hc, smul_mulVec,
    Pi.smul_apply, smul_eq_mul, mul_inv, inv_inv]
  congr 1 <;> ring

/-- …so the best credibility factor does not change (it is unit-free). -/
theorem bestZ_smul {c : ℝ} (hc : c ≠ 0) (j : J) :
    (moments (c • K) (c * τ2) (c • v) j).bestZ = (moments K τ2 v j).bestZ := by
  rw [moments_smul hc, BlendMoments.bestZ_smul _ hc]

/-- `Var(μ̂ⱼ - μ̂) = (eⱼ - b)ᵀ K (eⱼ - b)`: the gap variance as a quadratic form
in the weights of `μ̂ⱼ - μ̂`. -/
theorem quadForm_single_sub_glsWeight [Nonempty J] (hK : K.PosDef) (j : J) :
    (Pi.single j 1 - glsWeight K) ⬝ᵥ (K *ᵥ (Pi.single j 1 - glsWeight K))
      = K j j - (invTotal K)⁻¹ := by
  -- `K(eⱼ - b) = Kₓⱼ - s²·1`; `eⱼ ⬝ Kₓⱼ = Kⱼⱼ`, `b ⬝ Kₓⱼ = (Kb)ⱼ = s²`, `(eⱼ - b) ⬝ 1 = 0`.
  have hs : ∑ i, glsWeight K i * K i j = (invTotal K)⁻¹ := by
    have h := congrFun (mulVec_glsWeight hK) j
    simp only [mulVec, dotProduct] at h
    rw [← h]; refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← hK.isHermitian.apply i j]; simp
  rw [mulVec_sub, mulVec_glsWeight hK]
  simp only [dotProduct, Pi.sub_apply, mulVec_single, sub_mul, mul_sub, sum_sub_distrib,
    Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ← sum_mul,
    sum_glsWeight hK]
  simp [Matrix.col]
  exact hs

/-- Thm 4.2(i) of the article: `Var(μ̂ⱼ - μ̂) = τ² + vⱼ - s² ≥ 0` when `Kⱼⱼ = τ² + vⱼ`,
since it is the quadratic form `(eⱼ - b)ᵀK(eⱼ - b)`. -/
theorem gap_nonneg (hK : K.PosDef) (j : J) (hKjj : K j j = τ2 + v j) :
    0 ≤ (moments K τ2 v j).gap := by
  have : Nonempty J := ⟨j⟩
  rw [gap_eq hK, ← hKjj, ← quadForm_single_sub_glsWeight hK]
  simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg (Pi.single j 1 - glsWeight K)

/-- …and it vanishes exactly when the GLS weights put everything on cohort `j` (`b = eⱼ`),
because `K` is positive definite. -/
theorem gap_eq_zero_iff (hK : K.PosDef) (j : J) (hKjj : K j j = τ2 + v j) :
    (moments K τ2 v j).gap = 0 ↔ glsWeight K = Pi.single j 1 := by
  have : Nonempty J := ⟨j⟩
  rw [gap_eq hK, ← hKjj, ← quadForm_single_sub_glsWeight hK]
  constructor
  · intro h0
    by_contra hb
    have := hK.dotProduct_mulVec_pos (x := Pi.single j 1 - glsWeight K)
      (sub_ne_zero.mpr (Ne.symm hb))
    simp only [star_trivial] at this
    exact this.ne' h0
  · intro hb
    simp [hb]

/-- Thm 4.2(ii) of the article: the error at the best factor,
`E(zⱼ) = s² + τ² - 2bⱼτ² - (1 - bⱼ)²τ⁴/(τ² + vⱼ - s²)`. Lean's `x/0 = 0` makes it hold
also when the gap vanishes (`zⱼ = 0` there). -/
theorem errVar_bestZ_eq (hK : K.PosDef) (j : J) :
    (moments K τ2 v j).errVar (moments K τ2 v j).bestZ
      = (invTotal K)⁻¹ + τ2 - 2 * glsWeight K j * τ2
        - (1 - glsWeight K j) ^ 2 * τ2 ^ 2 / (τ2 + v j - (invTotal K)⁻¹) := by
  rw [BlendMoments.errVar_bestZ, bestZ_eq hK, gap_eq hK]
  simp only [BlendMoments.errVar, moments]
  by_cases hg : τ2 + v j - (invTotal K)⁻¹ = 0
  · simp [hg]; ring
  · field_simp
    ring

/-- Finding 17: the own-data weight is bounded. If `xᵀKx ≥ m‖x‖²` for all `x`
(e.g. `m = λ_min(K)`), then `|zⱼ| ‖eⱼ - b‖ ≤ τ²/m`. The blend
`zⱼμ̂ⱼ + (1 - zⱼ)μ̂ = μ̂ + zⱼ(eⱼ - b)·μ̂` therefore has bounded coefficients, in
particular `cⱼ = bⱼ + zⱼ(1 - bⱼ)`, even where `zⱼ` is large. The proof:
`zⱼ = (1 - bⱼ)τ²/Var(gap)`, `|1 - bⱼ| ≤ ‖eⱼ - b‖` and
`Var(gap) = (eⱼ - b)ᵀK(eⱼ - b) ≥ m‖eⱼ - b‖²`. -/
theorem abs_bestZ_mul_norm_le [Nonempty J] (hK : K.PosDef) (hτ : 0 ≤ τ2) {m : ℝ} (hm : 0 < m)
    (hRay : ∀ x : J → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (K *ᵥ x)) (j : J) (hKjj : K j j = τ2 + v j) :
    |(moments K τ2 v j).bestZ| * √((Pi.single j 1 - glsWeight K) ⬝ᵥ (Pi.single j 1 - glsWeight K))
      ≤ τ2 / m := by
  set x := Pi.single j 1 - glsWeight K with hx
  have hxj : x j = 1 - glsWeight K j := by simp [hx]
  set n := x ⬝ᵥ x
  have hn : 0 ≤ n := by simp only [n, dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg _
  -- `(1 - bⱼ)² ≤ ‖x‖²`
  have hxj2 : x j ^ 2 ≤ n := by
    simp only [n, dotProduct, ← sq]
    exact single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  have hg : τ2 + v j - (invTotal K)⁻¹ = x ⬝ᵥ (K *ᵥ x) := by
    rw [hx, quadForm_single_sub_glsWeight hK, hKjj]
  rw [bestZ_eq hK, hg, ← hxj]
  rcases hn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero]; positivity
  have hq : m * n ≤ x ⬝ᵥ (K *ᵥ x) := hRay x
  have hqpos : 0 < x ⬝ᵥ (K *ᵥ x) := lt_of_lt_of_le (mul_pos hm hpos) hq
  -- `|x j| τ² √n / q ≤ τ² n / (m n)` since `|x j| ≤ √n` and `q ≥ m n`.
  have hab : |x j| ≤ √n := Real.abs_le_sqrt hxj2
  rw [abs_div, abs_mul, abs_of_nonneg hτ, abs_of_pos hqpos, div_mul_eq_mul_div,
    div_le_div_iff₀ hqpos hm]
  calc |x j| * τ2 * √n * m ≤ √n * τ2 * √n * m := by gcongr
    _ = τ2 * (m * n) := by rw [mul_comm √n τ2, mul_assoc τ2, Real.mul_self_sqrt hn]; ring
    _ ≤ τ2 * x ⬝ᵥ (K *ᵥ x) := by gcongr

/-- Finding 17: the own-data weight `cⱼ = bⱼ + zⱼ(1 - bⱼ)`, the coefficient of
`μ̂ⱼ` in the blend, stays within `τ²/m` of `bⱼ`: `|zⱼ(1 - bⱼ)| ≤ τ²/m` whenever
`xᵀKx ≥ m‖x‖²`, since `|1 - bⱼ| ≤ ‖eⱼ - b‖`. -/
theorem abs_bestZ_mul_one_sub_le [Nonempty J] (hK : K.PosDef) (hτ : 0 ≤ τ2) {m : ℝ} (hm : 0 < m)
    (hRay : ∀ x : J → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (K *ᵥ x)) (j : J) (hKjj : K j j = τ2 + v j) :
    |(moments K τ2 v j).bestZ * (1 - glsWeight K j)| ≤ τ2 / m := by
  set x := Pi.single j 1 - glsWeight K with hx
  have hxj : x j = 1 - glsWeight K j := by simp [hx]
  have hxj2 : x j ^ 2 ≤ x ⬝ᵥ x := by
    simp only [dotProduct, ← sq]
    exact single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  rw [abs_mul, ← hxj]
  exact (mul_le_mul_of_nonneg_left (Real.abs_le_sqrt hxj2) (abs_nonneg _)).trans
    (abs_bestZ_mul_norm_le hK hτ hm hRay j hKjj)

/-- Finding 17 with the smallest eigenvalue: `|zⱼ| ‖eⱼ - b‖ ≤ τ²/λ_min(K)`. -/
theorem abs_bestZ_mul_norm_le_eigenvalues [Nonempty J] (hK : K.PosDef) (hτ : 0 ≤ τ2) (j : J)
    (hKjj : K j j = τ2 + v j) :
    |(moments K τ2 v j).bestZ| * √((Pi.single j 1 - glsWeight K) ⬝ᵥ (Pi.single j 1 - glsWeight K))
      ≤ τ2 / univ.inf' univ_nonempty hK.isHermitian.eigenvalues :=
  abs_bestZ_mul_norm_le hK hτ ((lt_inf'_iff _).2 fun i _ => hK.eigenvalues_pos i)
    (hK.isHermitian.mul_dotProduct_le_dotProduct_mulVec fun i => inf'_le _ (mem_univ i)) j hKjj

/-- Finding 17 with the smallest eigenvalue: the own-data weight
`cⱼ = bⱼ + zⱼ(1 - bⱼ)` satisfies `|cⱼ - bⱼ| ≤ τ²/λ_min(K)`. -/
theorem abs_bestZ_mul_one_sub_le_eigenvalues [Nonempty J] (hK : K.PosDef) (hτ : 0 ≤ τ2) (j : J)
    (hKjj : K j j = τ2 + v j) :
    |(moments K τ2 v j).bestZ * (1 - glsWeight K j)|
      ≤ τ2 / univ.inf' univ_nonempty hK.isHermitian.eigenvalues :=
  abs_bestZ_mul_one_sub_le hK hτ ((lt_inf'_iff _).2 fun i _ => hK.eigenvalues_pos i)
    (hK.isHermitian.mul_dotProduct_le_dotProduct_mulVec fun i => inf'_le _ (mem_univ i)) j hKjj

/-- Thm 5.5 of the article, lower bound: the own-data weight `cⱼ = bⱼ + zⱼ(1 - bⱼ)` is at least
the GLS weight `bⱼ`. By `bestZ_eq`, `zⱼ(1 - bⱼ) = (1 - bⱼ)²τ²/gⱼ`, and `gⱼ ≥ 0`
(`gap_nonneg`). -/
theorem bestZ_mul_one_sub_nonneg (hK : K.PosDef) (hτ : 0 ≤ τ2) (j : J)
    (hKjj : K j j = τ2 + v j) :
    0 ≤ (moments K τ2 v j).bestZ * (1 - glsWeight K j) := by
  have hg := gap_nonneg hK j hKjj
  rw [gap_eq hK] at hg
  rw [bestZ_eq hK, div_mul_eq_mul_div]
  exact div_nonneg (by nlinarith [mul_nonneg hτ (sq_nonneg (1 - glsWeight K j))]) hg

/-! ### Solving `K x = 1` -/

/-- If `K` is invertible and `K w = c·1` with `c ≠ 0`, then `K⁻¹1 = c⁻¹ w`. Every
closed form for the GLS weights below comes from guessing such a `w`. -/
theorem Kinv_one_eq_of_mulVec (hK : IsUnit K.det) {w : J → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hw : K *ᵥ w = c • 1) : K⁻¹ *ᵥ 1 = c⁻¹ • w := by
  rw [eq_inv_smul_iff₀ hc, ← mulVec_smul, ← hw, mulVec_mulVec, nonsing_inv_mul _ hK, one_mulVec]

/-! ### Diagonal `K = diag(τ² + vⱼ)` -/

/-- For diagonal `K`, `K⁻¹u = (τ² + vⱼ)⁻¹`. -/
theorem Kinv_one_of_diag (hK : K = diagonal fun j => τ2 + v j) (hd : ∀ j, τ2 + v j ≠ 0) :
    K⁻¹ *ᵥ 1 = fun j => (τ2 + v j)⁻¹ := by
  have hdet : IsUnit K.det := by
    rw [hK, det_diagonal]; exact (Finset.prod_ne_zero_iff.mpr fun j _ => hd j).isUnit
  rw [Kinv_one_eq_of_mulVec hdet one_ne_zero (w := fun j => (τ2 + v j)⁻¹), inv_one, one_smul]
  ext j
  simp [hK, mulVec_diagonal, hd j]

/-- For diagonal `K`, `bⱼ = (τ² + vⱼ)⁻¹ / Σᵢ (τ² + vᵢ)⁻¹`. -/
theorem b_of_diag (hK : K = diagonal fun j => τ2 + v j) (hd : ∀ j, τ2 + v j ≠ 0) (j : J) :
    glsWeight K j = (τ2 + v j)⁻¹ / ∑ i, (τ2 + v i)⁻¹ := by
  rw [glsWeight, invTotal, Kinv_one_of_diag hK hd, one_dotProduct]

/-- For diagonal `K` with positive entries and `J ≥ 2`, `zⱼ = τ²/(τ² + vⱼ)`. -/
theorem bestZ_of_diag (hK : K = diagonal fun j => τ2 + v j) (hd : ∀ j, 0 < τ2 + v j)
    (hJ : 1 < Fintype.card J) (j : J) :
    (moments K τ2 v j).bestZ = τ2 / (τ2 + v j) := by
  have hpd : K.PosDef := by rw [hK, posDef_diagonal_iff]; exact hd
  set V := ∑ i, (τ2 + v i)⁻¹
  have hs2 : (invTotal K)⁻¹ = V⁻¹ := by
    rw [invTotal, Kinv_one_of_diag hK fun j => (hd j).ne', one_dotProduct]
  -- `J ≥ 2`: `V > (τ² + vⱼ)⁻¹`, so there is no `0/0`.
  have hV : (τ2 + v j)⁻¹ < V := by
    obtain ⟨i, hij⟩ := Fintype.exists_ne_of_one_lt_card hJ j
    change _ < ∑ i, _
    rw [← add_sum_erase _ _ (mem_univ j)]
    exact lt_add_of_pos_right _
      (sum_pos (fun k _ => inv_pos.mpr (hd k)) ⟨i, mem_erase.mpr ⟨hij, mem_univ i⟩⟩)
  rw [bestZ_eq hpd, b_of_diag hK (fun j => (hd j).ne'), hs2,
    show ∑ x, (τ2 + v x)⁻¹ = V from rfl]
  have hdj := (hd j).ne'
  have hV0 : 0 < V := (inv_pos.mpr (hd j)).trans hV
  have hne : V - (τ2 + v j)⁻¹ ≠ 0 := (sub_pos.mpr hV).ne'
  have hne' : τ2 + v j - V⁻¹ ≠ 0 := by
    rw [show τ2 + v j - V⁻¹ = (τ2 + v j) * (V - (τ2 + v j)⁻¹) / V by field_simp]
    exact div_ne_zero (mul_ne_zero hdj hne) hV0.ne'
  rw [div_eq_div_iff hne' hdj]
  field_simp

/-! ### Equal covariances `K = diag(dⱼ) + c·11ᵀ`

If every pair of cohorts has the same covariance `Kᵢⱼ = c`, then
`K = diag(dⱼ) + c·11ᵀ` with `dⱼ = τ² + vⱼ - c`. The rank-one part lies along
`u`, so `K⁻¹u ∝ (1/dⱼ)` and the Bühlmann–Straub form `bⱼ = zⱼ/z*` survives for
any number of cohorts. -/

/-- Under equal covariances, `K⁻¹u ∝ (1/dⱼ)` with `dⱼ = τ² + vⱼ - c`. -/
theorem Kinv_one_of_equalCov (hK : K.PosDef) (c : ℝ) (hc : ∀ i j, i ≠ j → K i j = c)
    (hdiag : ∀ j, K j j = τ2 + v j) (hd : ∀ j, τ2 + v j ≠ c) :
    let w := fun j => (τ2 + v j - c)⁻¹
    1 + c * ∑ i, w i ≠ 0 ∧ K⁻¹ *ᵥ 1 = (1 + c * ∑ i, w i)⁻¹ • w := by
  intro w
  have hd' : ∀ j, τ2 + v j - c ≠ 0 := fun j => sub_ne_zero.mpr (hd j)
  -- `K = diag(d) + c·11ᵀ`, so `K w = (1 + c Σ w) u`.
  have hKw : K *ᵥ w = (1 + c * ∑ i, w i) • (1 : J → ℝ) := by
    ext i
    simp only [mulVec, dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), mul_add]
    have : ∀ k ∈ univ.erase i, K i k * w k = c * w k := fun k hk => by
      rw [hc i k (Ne.symm (mem_erase.mp hk).1)]
    rw [sum_congr rfl this, ← mul_sum, hdiag]
    simp only [w]
    field_simp [hd' i]
    ring
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
  -- `1 + c Σ w = 0` would give `K w = 0`, so `w = 0`, but `wⱼ ≠ 0`.
  have hne : 1 + c * ∑ i, w i ≠ 0 := by
    intro h0
    obtain ⟨j⟩ : Nonempty J := by
      by_contra hJ
      rw [not_nonempty_iff] at hJ
      simp at h0
    have h := congrArg (K⁻¹ *ᵥ ·) hKw
    simp only [h0, zero_smul, mulVec_zero, mulVec_mulVec, nonsing_inv_mul _ hdet,
      one_mulVec] at h
    exact inv_ne_zero (hd' j) (congrFun h j)
  exact ⟨hne, Kinv_one_eq_of_mulVec hdet hne hKw⟩

/-- Weights from credibility factors under equal covariances: `bⱼ = zⱼ/z*` with
`zⱼ = τ²/(τ² + vⱼ - c)`, for any number of cohorts. -/
theorem b_eq_of_equalCov (hK : K.PosDef) (hτ : τ2 ≠ 0) (c : ℝ)
    (hc : ∀ i j, i ≠ j → K i j = c) (hdiag : ∀ j, K j j = τ2 + v j)
    (hd : ∀ j, τ2 + v j ≠ c) (j : J) :
    glsWeight K j = τ2 / (τ2 + v j - c) / ∑ i, τ2 / (τ2 + v i - c) := by
  obtain ⟨hne, hinv⟩ := Kinv_one_of_equalCov hK c hc hdiag hd
  simp only [div_eq_mul_inv τ2, ← mul_sum]
  rw [mul_div_mul_left _ _ hτ, glsWeight, invTotal, hinv, dotProduct_smul,
    one_dotProduct, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hne)]

/-- …and the portfolio variance is `s² = c + (Σᵢ 1/dᵢ)⁻¹` with `dᵢ = τ² + vᵢ - c`
(Cor 4.3 of the article): the common covariance plus the variance of an
inverse-variance mean of independent parts. -/
theorem invTotal_inv_of_equalCov [Nonempty J] (hK : K.PosDef) (c : ℝ)
    (hc : ∀ i j, i ≠ j → K i j = c) (hdiag : ∀ j, K j j = τ2 + v j)
    (hd : ∀ j, τ2 + v j ≠ c) :
    (invTotal K)⁻¹ = c + (∑ i, (τ2 + v i - c)⁻¹)⁻¹ := by
  obtain ⟨hne, hinv⟩ := Kinv_one_of_equalCov hK c hc hdiag hd
  set V := ∑ i, (τ2 + v i - c)⁻¹
  have htot : invTotal K = (1 + c * V)⁻¹ * V := by
    rw [invTotal, hinv, dotProduct_smul, one_dotProduct, smul_eq_mul]
  have hV : V ≠ 0 := by
    intro h0; have := invTotal_pos hK; rw [htot, h0, mul_zero] at this; exact lt_irrefl _ this
  rw [htot, mul_inv, inv_inv]
  field_simp
  ring

/-- With at least two cohorts (`J ≥ 2`, Cor 4.3 of the article), equal covariances never put all
the weight on one cohort: `b ≠ eⱼ`, since every `bᵢ = (1/dᵢ)/Σ1/dₖ` is nonzero; and then also
`bⱼ ≠ 1`, because Thm 4.2(i) makes the gap `dⱼ - (Σ1/dₖ)⁻¹` nonzero. -/
theorem glsWeight_ne_single_of_equalCov [Nontrivial J] (hK : K.PosDef) (c : ℝ)
    (hc : ∀ i j, i ≠ j → K i j = c) (hdiag : ∀ j, K j j = τ2 + v j)
    (hd : ∀ j, τ2 + v j ≠ c) (j : J) :
    glsWeight K ≠ Pi.single j 1 ∧ glsWeight K j ≠ 1 := by
  obtain ⟨hne, hinv⟩ := Kinv_one_of_equalCov hK c hc hdiag hd
  set V := ∑ i, (τ2 + v i - c)⁻¹
  have htot : invTotal K = (1 + c * V)⁻¹ * V := by
    rw [invTotal, hinv, dotProduct_smul, one_dotProduct, smul_eq_mul]
  have hb : ∀ i, glsWeight K i = (τ2 + v i - c)⁻¹ / V := fun i => by
    rw [glsWeight, htot, hinv, Pi.smul_apply, smul_eq_mul,
      mul_div_mul_left _ _ (inv_ne_zero hne)]
  have hV : V ≠ 0 := by
    intro h0; have := invTotal_pos hK; rw [htot, h0, mul_zero] at this; exact lt_irrefl _ this
  -- `J ≥ 2`: some other cohort `i` has weight `wᵢ/V ≠ 0`, so `b ≠ eⱼ`.
  have hsingle : glsWeight K ≠ Pi.single j 1 := by
    obtain ⟨i, hij⟩ := exists_ne j
    intro h
    have := congrFun h i
    rw [hb i, Pi.single_eq_of_ne hij] at this
    exact div_ne_zero (inv_ne_zero (sub_ne_zero.mpr (hd i))) hV this
  refine ⟨hsingle, fun h1 => ?_⟩
  -- Thm 4.2(i): `b ≠ eⱼ` makes the gap `dⱼ - 1/V` nonzero, so `V ≠ wⱼ` and `bⱼ = wⱼ/V ≠ 1`.
  have hgap : (moments K τ2 v j).gap ≠ 0 := fun h0 =>
    hsingle ((gap_eq_zero_iff hK j (hdiag j)).mp h0)
  have : Nonempty J := ⟨j⟩
  rw [gap_eq hK, invTotal_inv_of_equalCov hK c hc hdiag hd] at hgap
  rw [hb j, div_eq_one_iff_eq hV] at h1
  apply hgap
  change τ2 + v j - (c + V⁻¹) = 0
  rw [← h1, inv_inv]
  ring

/-- …and then `zⱼ = τ²/(τ² + vⱼ - c)`, eq. (32) with `σ₁σ₂ρ` replaced by `c`.
`J ≥ 2` rules out the `0/0` case (`glsWeight_ne_single_of_equalCov`). -/
theorem bestZ_of_equalCov [Nontrivial J] (hK : K.PosDef) (hτ : τ2 ≠ 0) (c : ℝ)
    (hc : ∀ i j, i ≠ j → K i j = c) (hdiag : ∀ j, K j j = τ2 + v j)
    (hd : ∀ j, τ2 + v j ≠ c) (j : J) :
    (moments K τ2 v j).bestZ = τ2 / (τ2 + v j - c) := by
  have hb := (glsWeight_ne_single_of_equalCov hK c hc hdiag hd j).2
  obtain ⟨hne, hinv⟩ := Kinv_one_of_equalCov hK c hc hdiag hd
  have : Nonempty J := ⟨j⟩
  set V := ∑ i, (τ2 + v i - c)⁻¹
  have htot : invTotal K = (1 + c * V)⁻¹ * V := by
    rw [invTotal, hinv, dotProduct_smul, one_dotProduct, smul_eq_mul]
  have hV : V ≠ 0 := by
    intro h0; have := invTotal_pos hK; rw [htot, h0, mul_zero] at this; exact lt_irrefl _ this
  have hbj : glsWeight K j = (τ2 + v j - c)⁻¹ / V := by
    rw [glsWeight, htot, hinv, Pi.smul_apply, smul_eq_mul,
      mul_div_mul_left _ _ (inv_ne_zero hne)]
  have hdj : τ2 + v j - c ≠ 0 := sub_ne_zero.mpr (hd j)
  -- `1 - bⱼ = (V - wⱼ)/V` and `τ² + vⱼ - s² = dⱼ - 1/V = (V - wⱼ)/(wⱼV)`.
  have hVv : V - (τ2 + v j - c)⁻¹ ≠ 0 := by
    intro h; apply hb; have := sub_eq_zero.mp h; rw [hbj, ← this, div_self hV]
  rw [bestZ_eq hK, htot, hbj]
  set d := τ2 + v j - c
  rw [show τ2 + v j = d + c by simp [d]]
  rw [show d + c - ((1 + c * V)⁻¹ * V)⁻¹ = (V - d⁻¹) * d / V by
      rw [mul_inv, inv_inv]; field_simp; ring,
    show 1 - d⁻¹ / V = (V - d⁻¹) / V by field_simp]
  have : V * d - 1 ≠ 0 := by
    intro h; apply hVv; field_simp; linarith
  field_simp

/-- Finding 5, the converse direction: if the weights are the credibility factors
rescaled, `bⱼ = zⱼ/z*` for all `j` (with `z* ≠ 0` and every gap
`τ² + vⱼ - s² ≠ 0`), then one shift `λ = τ²/z* - s²` makes every row's
off-diagonal sum vanish: `Σ_{i≠j} (Kⱼᵢ + λ) bᵢ = 0`. Reason: `z = z*·b` turns
eq. (26) into `(1 - bⱼ)τ² = z* bⱼ (Kⱼⱼ - s²)`, and `K b = s² u` gives
`Σ_{i≠j} Kⱼᵢ bᵢ = s² - Kⱼⱼ bⱼ`. -/
theorem exists_shift_of_b_eq_z (hK : K.PosDef) (hdiag : ∀ j, K j j = τ2 + v j)
    (hgap : ∀ j, τ2 + v j - (invTotal K)⁻¹ ≠ 0)
    (hZ : ∑ i, (moments K τ2 v i).bestZ ≠ 0)
    (hz : ∀ j, glsWeight K j = (moments K τ2 v j).bestZ / ∑ i, (moments K τ2 v i).bestZ) :
    ∃ l : ℝ, ∀ j, ∑ i ∈ univ.erase j, (K j i + l) * glsWeight K i = 0 := by
  refine ⟨τ2 / ∑ i, (moments K τ2 v i).bestZ - (invTotal K)⁻¹, fun j => ?_⟩
  have hj := hz j
  rw [eq_div_iff hZ, bestZ_eq hK, eq_div_iff (hgap j)] at hj
  have hKb : ∑ i, K j i * glsWeight K i = (invTotal K)⁻¹ :=
    congrFun (mulVec_glsWeight hK) j
  have : Nonempty J := ⟨j⟩
  have hsum := sum_glsWeight hK
  simp only [add_mul, sum_add_distrib, ← mul_sum,
    sum_erase_eq_sub (mem_univ j), hKb, hsum, hdiag]
  field_simp
  linear_combination -hj

/-- Finding 5, the converse for three cohorts: if `bⱼ = zⱼ/z*` for every `j` and no
weight is zero, then all cohort pairs have the same covariance. With
`xᵢⱼ = Kᵢⱼ + λ` the three conditions of `exists_shift_of_b_eq_z` are a linear
system in `(x₁₂, x₁₃, x₂₃)` with determinant `2 b₁b₂b₃ ≠ 0`, so every `xᵢⱼ = 0`. -/
theorem equalCov_of_b_eq_z {K : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 3 → ℝ} (hK : K.PosDef)
    (hdiag : ∀ j, K j j = τ2 + v j) (hb : ∀ j, glsWeight K j ≠ 0)
    (hz : ∀ j, glsWeight K j = (moments K τ2 v j).bestZ / ∑ i, (moments K τ2 v i).bestZ) :
    ∃ c, ∀ i j, i ≠ j → K i j = c := by
  have hZ : ∑ i, (moments K τ2 v i).bestZ ≠ 0 := by
    intro h; apply hb 0; rw [hz 0, h, div_zero]
  have hgap : ∀ j, τ2 + v j - (invTotal K)⁻¹ ≠ 0 := by
    intro j
    rw [← hdiag, ← quadForm_single_sub_glsWeight hK]
    refine (hK.dotProduct_mulVec_pos ?_).ne'
    intro h0
    obtain ⟨i, hij⟩ : ∃ i, i ≠ j := ⟨j + 1, by fin_cases j <;> decide⟩
    have := congrFun h0 i
    simp [hij] at this
    exact hb i this
  obtain ⟨l, hl⟩ := exists_shift_of_b_eq_z hK hdiag hgap hZ hz
  have hs : ∀ i j, K i j = K j i := fun i j => by simpa using hK.isHermitian.apply j i
  have e0 := hl 0
  have e1 := hl 1
  have e2 := hl 2
  simp [sum_erase_eq_sub, Fin.sum_univ_three] at e0 e1 e2
  set b0 := glsWeight K 0
  set b1 := glsWeight K 1
  set b2 := glsWeight K 2
  rw [hs 1 0] at e1
  rw [hs 2 0, hs 2 1] at e2
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have hw : K 0 1 + l = 0 := by
    have : (2 * b0 * b1 * b2) * (K 0 1 + l) = 0 := by
      linear_combination b0 * b2 * e0 + b1 * b2 * e1 - b2 ^ 2 * e2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h0) h1) h2)
  have hy : K 0 2 + l = 0 := by
    have : (2 * b0 * b1 * b2) * (K 0 2 + l) = 0 := by
      linear_combination b0 * b1 * e0 - b1 ^ 2 * e1 + b1 * b2 * e2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h0) h1) h2)
  have hx : K 1 2 + l = 0 := by
    have : (2 * b0 * b1 * b2) * (K 1 2 + l) = 0 := by
      linear_combination - b0 ^ 2 * e0 + b0 * b1 * e1 + b0 * b2 * e2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h0) h1) h2)
  refine ⟨-l, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals first | linarith | (rw [hs]; linarith)

/-- `K⁻¹u = x` from `Kx = u`, so `bⱼ = xⱼ/x*`: to compute the weights, solve `Kx = u`. -/
lemma glsWeight_of_mulVec {K : Matrix J J ℝ} (hK : K.PosDef) {x : J → ℝ} (hx : K *ᵥ x = 1)
    (j : J) : glsWeight K j = x j / ∑ i, x i := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have : K⁻¹ *ᵥ 1 = x := by rw [← hx, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  simp [glsWeight, invTotal, this, one_dotProduct]

/-! ### A rank-one term along `1` -/

section RankOne

/-- If `K` and `K + c·11ᵀ` are positive definite, then
`(K + c·11ᵀ)⁻¹1 = K⁻¹1 / (1 + c·1ᵀK⁻¹1)`, with `1 + c·1ᵀK⁻¹1 > 0`:
`(K + c·11ᵀ) K⁻¹1 = (1 + c·1ᵀK⁻¹1)·1`. -/
theorem Kinv_one_add_rankOne {K : Matrix J J ℝ} (hK : K.PosDef) (c : ℝ)
    (hK' : (K + c • vecMulVec 1 1).PosDef) :
    0 < 1 + c * invTotal K ∧
      (K + c • vecMulVec 1 1)⁻¹ *ᵥ 1 = (1 + c * invTotal K)⁻¹ • (K⁻¹ *ᵥ 1) := by
  set w := K⁻¹ *ᵥ 1
  set S := invTotal K
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hdet' := (Matrix.isUnit_iff_isUnit_det _).mp hK'.isUnit
  have hKw : (K + c • vecMulVec 1 1) *ᵥ w = (1 + c * S) • (1 : J → ℝ) := by
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, mulVec_mulVec, mul_nonsing_inv K hdet,
      one_mulVec]
    ext i; simp [S, invTotal, w]
  -- `wᵀ(K + c·11ᵀ)w = (1 + cS)·S > 0` with `S > 0`.
  have hpos : 0 < 1 + c * S := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · simp [S, invTotal]
    have hS : 0 < S := invTotal_pos hK
    have hw0 : w ≠ 0 := by
      intro h0
      have : S = 0 := by
        simp only [S, invTotal]; rw [show K⁻¹ *ᵥ 1 = w from rfl, h0, dotProduct_zero]
      linarith
    have := hK'.dotProduct_mulVec_pos hw0
    rw [star_trivial, hKw, dotProduct_smul, dotProduct_one, smul_eq_mul] at this
    have hS' : ∑ i, w i = S := by simp [S, invTotal, w, one_dotProduct]
    rw [hS'] at this
    exact pos_of_mul_pos_left this hS.le
  exact ⟨hpos, Kinv_one_eq_of_mulVec hdet' hpos.ne' hKw⟩

/-- A rank-one term along `1` does not change the GLS weights:
`b(K + c·11ᵀ) = b(K)`, since `(K + c·11ᵀ)⁻¹1 ∝ K⁻¹1`. -/
theorem glsWeight_add_rankOne {K : Matrix J J ℝ} (hK : K.PosDef) (c : ℝ)
    (hK' : (K + c • vecMulVec 1 1).PosDef) :
    glsWeight (K + c • vecMulVec 1 1) = glsWeight K := by
  obtain ⟨hpos, hinv⟩ := Kinv_one_add_rankOne hK c hK'
  ext j
  rw [glsWeight, glsWeight, invTotal, hinv, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_div_mul_left _ _ (inv_ne_zero hpos.ne'), invTotal]

/-- …and it adds `c` to the portfolio variance: `s²(K + c·11ᵀ) = s²(K) + c`. -/
theorem invTotal_inv_add_rankOne [Nonempty J] {K : Matrix J J ℝ} (hK : K.PosDef) (c : ℝ)
    (hK' : (K + c • vecMulVec 1 1).PosDef) :
    (invTotal (K + c • vecMulVec 1 1))⁻¹ = (invTotal K)⁻¹ + c := by
  obtain ⟨hpos, hinv⟩ := Kinv_one_add_rankOne hK c hK'
  have hS := (invTotal_pos hK).ne'
  rw [invTotal, hinv, dotProduct_smul, smul_eq_mul, ← invTotal]
  field_simp

end RankOne

/-! ### Balance (§2.9) for any blend

The blend `μ̂ⱼᵇ = zⱼμ̂ⱼ + (1 - zⱼ)Σᵢbᵢμ̂ᵢ` is balanced for weights `u` if
`Σⱼ uⱼ(μ̂ⱼ - μ̂ⱼᵇ) = 0` for all data. Pure algebra: it holds exactly when
`uⱼ(1 - zⱼ) ∝ bⱼ`. -/

section Balance

/-- The blend `μ̂ⱼᵇ = zⱼμ̂ⱼ + (1 - zⱼ)Σᵢbᵢμ̂ᵢ` is balanced for the weights `u`:
`Σⱼ uⱼ(μ̂ⱼ - μ̂ⱼᵇ) = 0` for every data vector `μ̂`. -/
def Balanced (u z b : J → ℝ) : Prop :=
  ∀ m : J → ℝ, ∑ j, u j * (m j - (z j * m j + (1 - z j) * ∑ i, b i * m i)) = 0

omit [DecidableEq J] in
/-- `μ̂ⱼ - μ̂ⱼᵇ = (1 - zⱼ)(μ̂ⱼ - μ̂)` with `μ̂ = Σᵢbᵢμ̂ᵢ`. -/
theorem sum_mul_sub_blend (u z b m : J → ℝ) :
    ∑ j, u j * (m j - (z j * m j + (1 - z j) * ∑ i, b i * m i))
      = ∑ j, u j * (1 - z j) * (m j - ∑ i, b i * m i) :=
  sum_congr rfl fun j _ => by ring

omit [DecidableEq J] in
/-- Balance for any blend: with `Σbⱼ = 1`, the blend is balanced for the weights `u`
iff `uⱼ(1 - zⱼ) = c·bⱼ` for some `c`. -/
theorem balanced_iff (u z b : J → ℝ) (hb : ∑ j, b j = 1) :
    Balanced u z b ↔ ∃ c, ∀ j, u j * (1 - z j) = c * b j := by
  set a := fun j => u j * (1 - z j)
  -- `Σⱼ aⱼ(μ̂ⱼ - Σᵢbᵢμ̂ᵢ) = Σⱼ (aⱼ - (Σa) bⱼ) μ̂ⱼ`: zero for all `μ̂` iff each coefficient is.
  have key : ∀ m : J → ℝ, ∑ j, u j * (m j - (z j * m j + (1 - z j) * ∑ i, b i * m i))
      = ∑ j, (a j - (∑ i, a i) * b j) * m j := by
    intro m
    rw [sum_mul_sub_blend]
    simp only [a, mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, mul_assoc, ← mul_sum]
    rw [sum_mul univ (fun x => u x * z x)]; simp only [mul_assoc]
  simp only [Balanced, key]
  constructor
  · classical
    intro h
    refine ⟨∑ i, a i, fun j => ?_⟩
    have := h (Pi.single j 1)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ite_true] at this
    exact sub_eq_zero.mp this
  · rintro ⟨c, hc⟩ m
    have hA : ∑ i, a i = c := by
      simp only [a, hc, ← mul_sum, hb, mul_one]
    refine sum_eq_zero fun j _ => ?_
    rw [hA]; simp only [a, hc, sub_self, zero_mul]

/-- With a diagonal `K = diag(τ² + vⱼ)`, `vⱼ ≠ 0` and the optimal `z` and `b`, the blend
is balanced exactly for weights `uⱼ ∝ 1/(Kⱼⱼ - τ²) = 1/vⱼ`, the precisions of the noise. -/
theorem balanced_iff_of_diag (hK : K = diagonal fun j => τ2 + v j) (hd : ∀ j, 0 < τ2 + v j)
    (hv : ∀ j, v j ≠ 0) (hJ : 1 < Fintype.card J) (u : J → ℝ) :
    Balanced u (fun j => (moments K τ2 v j).bestZ) (glsWeight K) ↔
      ∃ c, ∀ j, u j = c / (K j j - τ2) := by
  have hpd : K.PosDef := by rw [hK, posDef_diagonal_iff]; exact hd
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  set V := ∑ i, (τ2 + v i)⁻¹
  have hV : 0 < V := sum_pos (fun i _ => inv_pos.mpr (hd i)) univ_nonempty
  rw [balanced_iff _ _ _ (sum_glsWeight hpd)]
  have hKjj : ∀ j, K j j - τ2 = v j := fun j => by rw [hK]; simp
  simp only [bestZ_of_diag hK hd hJ, b_of_diag hK (fun j => (hd j).ne'), hKjj]
  -- `uⱼ(1 - zⱼ) = uⱼvⱼ/(τ² + vⱼ)` and `bⱼ = (τ² + vⱼ)⁻¹/V`: both sides say `uⱼvⱼ` is constant.
  have h : ∀ j (c : ℝ), u j * (1 - τ2 / (τ2 + v j)) = c * ((τ2 + v j)⁻¹ / V) ↔
      u j = c / V / v j := fun j c => by
    have := (hd j).ne'; have := hv j
    rw [eq_div_iff (hv j)]
    constructor <;> intro h
    · field_simp at h ⊢; linarith
    · field_simp; field_simp at h; linarith
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c / V, fun j => (h j c).mp (hc j)⟩
  · rintro ⟨c, hc⟩
    exact ⟨c * V, fun j => (h j _).mpr (by rw [hc j, mul_div_cancel_right₀ _ hV.ne'])⟩

/-! ### The best balanced blend (PLAN G7)

With `uⱼ ≠ 0`, `balanced_iff` says the balanced blends form a line: `zⱼ = 1 - c·bⱼ/uⱼ`.
Each cohort's error variance is a parabola `gapⱼ(zⱼ - zⱼ*)²` above its optimum
(`errVar_eq`), so the best balanced blend for the loss `Σⱼ φⱼ MSEⱼ` is a weighted least
squares fit in the one number `c`. -/

/-- The balanced credibility factors `zⱼ = 1 - c·bⱼ/uⱼ`. -/
noncomputable def balancedZ (u b : J → ℝ) (c : ℝ) (j : J) : ℝ := 1 - c * b j / u j

omit [DecidableEq J] in
/-- With `Σbⱼ = 1` and `uⱼ ≠ 0`, the balanced blends are exactly `zⱼ = 1 - c·bⱼ/uⱼ`. -/
theorem balanced_iff_balancedZ (u z b : J → ℝ) (hb : ∑ j, b j = 1) (hu : ∀ j, u j ≠ 0) :
    Balanced u z b ↔ ∃ c, z = balancedZ u b c := by
  rw [balanced_iff u z b hb]
  refine exists_congr fun c => ⟨fun h => funext fun j => ?_, fun h j => ?_⟩
  · rw [balancedZ, ← h j]; field_simp [hu j]; ring
  · rw [h, balancedZ]; field_simp [hu j]; ring

/-- The best `c` for the loss weights `φ`: with `aⱼ = bⱼ/uⱼ` and `gⱼ = Var(μ̂ⱼ - μ̂)`,
`c* = Σφⱼgⱼ(1 - zⱼ*)aⱼ / Σφⱼgⱼaⱼ²`. -/
noncomputable def bestBalancedC (φ u b : J → ℝ) (m : J → BlendMoments) : ℝ :=
  (∑ j, φ j * (m j).gap * (1 - (m j).bestZ) * (b j / u j)) /
    ∑ j, φ j * (m j).gap * (b j / u j) ^ 2

omit [DecidableEq J] in
/-- The total loss along the balanced line: `Σφⱼ MSEⱼ(z*) + S₀ - 2cS₁ + c²S₂`. -/
theorem sum_errVar_balancedZ (φ u b : J → ℝ) (m : J → BlendMoments)
    (hg : ∀ j, (m j).gap ≠ 0) (c : ℝ) :
    ∑ j, φ j * (m j).errVar (balancedZ u b c j)
      = ∑ j, φ j * (m j).errVar (m j).bestZ
        + ∑ j, φ j * (m j).gap * (1 - (m j).bestZ) ^ 2
        - 2 * c * ∑ j, φ j * (m j).gap * (1 - (m j).bestZ) * (b j / u j)
        + c ^ 2 * ∑ j, φ j * (m j).gap * (b j / u j) ^ 2 := by
  calc ∑ j, φ j * (m j).errVar (balancedZ u b c j)
      = ∑ j, (φ j * (m j).errVar (m j).bestZ + φ j * (m j).gap * (1 - (m j).bestZ) ^ 2
          - 2 * c * (φ j * (m j).gap * (1 - (m j).bestZ) * (b j / u j))
          + c ^ 2 * (φ j * (m j).gap * (b j / u j) ^ 2)) :=
        sum_congr rfl fun j _ => by rw [(m j).errVar_eq (hg j), balancedZ]; ring
    _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, mul_sum]

omit [DecidableEq J] in
/-- `S₂c* = S₁`, also when `S₂ = 0` (then every term of `S₁` vanishes). -/
theorem mul_bestBalancedC (φ u b : J → ℝ) (m : J → BlendMoments) (hφ : ∀ j, 0 ≤ φ j)
    (hg : ∀ j, 0 < (m j).gap) :
    (∑ j, φ j * (m j).gap * (b j / u j) ^ 2) * bestBalancedC φ u b m
      = ∑ j, φ j * (m j).gap * (1 - (m j).bestZ) * (b j / u j) := by
  by_cases h : ∑ j, φ j * (m j).gap * (b j / u j) ^ 2 = 0
  · have hj := (sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hφ j) (hg j).le) (sq_nonneg (b j / u j))).mp h
    rw [h, zero_mul]
    refine (sum_eq_zero fun j _ => ?_).symm
    rcases mul_eq_zero.mp (hj j (mem_univ j)) with h0 | h0
    · rw [show φ j * (m j).gap * (1 - (m j).bestZ) * (b j / u j)
          = φ j * (m j).gap * ((1 - (m j).bestZ) * (b j / u j)) by ring, h0, zero_mul]
    · rw [pow_eq_zero_iff two_ne_zero |>.mp h0, mul_zero]
  · rw [bestBalancedC, mul_div_cancel₀ _ h]

/-- The weighted loss `Σⱼ φⱼ MSEⱼ(zⱼ)` is a mean squared error (`predMse`) in the factors `z`:
metric `diag(φⱼ Var(μ̂ⱼ - μ̂))`, vertex `zⱼ*`. So a restriction on the `z`s is a restricted class. -/
theorem sum_errVar_eq_predMse (φ : J → ℝ) (m : J → BlendMoments) (hg : ∀ j, (m j).gap ≠ 0)
    (z : J → ℝ) :
    ∑ j, φ j * (m j).errVar (z j)
      = predMse (diagonal fun j => φ j * (m j).gap) (fun j => φ j * (m j).gap * (m j).bestZ)
          (∑ j, φ j * ((m j).errVar (m j).bestZ + (m j).gap * (m j).bestZ ^ 2)) z := by
  have h : ∀ j, φ j * (m j).errVar (z j) = z j * (φ j * (m j).gap * z j)
      - 2 * (z j * (φ j * (m j).gap * (m j).bestZ))
      + φ j * ((m j).errVar (m j).bestZ + (m j).gap * (m j).bestZ ^ 2) := fun j => by
    rw [(m j).errVar_eq (hg j)]; ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, predMse, dotProduct, mulVec_diagonal]

omit [DecidableEq J] in
/-- **The best balanced blend** (PLAN G7). Among all blends `zⱼμ̂ⱼ + (1 - zⱼ)Σᵢbᵢμ̂ᵢ`
with `Σbⱼ = 1` that are balanced for the weights `uⱼ ≠ 0`, the factors
`zⱼ = 1 - c*·bⱼ/uⱼ` with `c* = bestBalancedC` are balanced and minimise the weighted
loss `Σⱼ φⱼ MSEⱼ(zⱼ)` (`φⱼ ≥ 0`, each `Var(μ̂ⱼ - μ̂) > 0`). The moments `m j` are
arbitrary, so correlated cohorts are covered. The balanced factors are the one-direction family
`1 - c·(b/u)` of `sum_errVar_eq_predMse`, and `c*` solves its normal equation
(`Core.predMse_add_smul_eq_add`). -/
theorem bestBalanced_optimal (φ u b : J → ℝ) (m : J → BlendMoments) (hb : ∑ j, b j = 1)
    (hu : ∀ j, u j ≠ 0) (hφ : ∀ j, 0 ≤ φ j) (hg : ∀ j, 0 < (m j).gap) :
    Balanced u (balancedZ u b (bestBalancedC φ u b m)) b ∧
      ∀ z, Balanced u z b →
        ∑ j, φ j * (m j).errVar (balancedZ u b (bestBalancedC φ u b m) j)
          ≤ ∑ j, φ j * (m j).errVar (z j) := by
  classical
  refine ⟨(balanced_iff_balancedZ _ _ _ hb hu).mpr ⟨_, rfl⟩, fun z hz => ?_⟩
  obtain ⟨c, rfl⟩ := (balanced_iff_balancedZ _ _ _ hb hu).mp hz
  have hz : ∀ c, balancedZ u b c = (fun _ => 1) + c • fun j => -(b j / u j) := fun c => by
    funext j; simp only [balancedZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [sum_errVar_eq_predMse φ m fun j => (hg j).ne', sum_errVar_eq_predMse φ m fun j => (hg j).ne',
    hz, hz, predMse_add_smul_eq_add (isHermitian_diagonal _) _ _ _ _ ?_ c]
  · have : 0 ≤ (fun j => -(b j / u j)) ⬝ᵥ ((diagonal fun j => φ j * (m j).gap) *ᵥ
        fun j => -(b j / u j)) := by
      simp only [dotProduct, mulVec_diagonal]
      refine sum_nonneg fun j _ => ?_
      have h := mul_nonneg (mul_nonneg (hφ j) (hg j).le) (sq_nonneg (b j / u j))
      convert h using 1; ring
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) this)
  · have hS := mul_bestBalancedC φ u b m hφ hg
    simp only [dotProduct, mulVec_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hS ⊢
    rw [← sub_eq_zero] at hS
    rw [← hS, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring

omit [DecidableEq J] in
/-- **The cost of balance**: when `S₂ = Σφⱼgⱼ(bⱼ/uⱼ)² ≠ 0`, the best balanced blend loses
`S₀ - S₁²/S₂` against the unconstrained optimum, with `S₀ = Σφⱼgⱼ(1 - zⱼ*)²` and
`S₁ = Σφⱼgⱼ(1 - zⱼ*)bⱼ/uⱼ`. By Cauchy–Schwarz this is `≥ 0`, and it is `0` exactly
when the optimal blend is itself balanced. -/
theorem bestBalanced_cost (φ u b : J → ℝ) (m : J → BlendMoments) (hg : ∀ j, (m j).gap ≠ 0)
    (hS2 : ∑ j, φ j * (m j).gap * (b j / u j) ^ 2 ≠ 0) :
    ∑ j, φ j * (m j).errVar (balancedZ u b (bestBalancedC φ u b m) j)
      = ∑ j, φ j * (m j).errVar (m j).bestZ
        + (∑ j, φ j * (m j).gap * (1 - (m j).bestZ) ^ 2
          - (∑ j, φ j * (m j).gap * (1 - (m j).bestZ) * (b j / u j)) ^ 2
            / ∑ j, φ j * (m j).gap * (b j / u j) ^ 2) := by
  rw [sum_errVar_balancedZ φ u b m hg, bestBalancedC]
  have := hS2
  field_simp
  ring

/-! ### The best balanced correction (PLAN G7b, Wang–Fuller–Qu)

Keep any blend `μ̂ⱼᵇ` and correct it by a multiple of its imbalance
`D = Σᵢ uᵢ(μ̂ᵢ - μ̂ᵢᵇ)`: `θ̂ⱼ = μ̂ⱼᵇ + cⱼD`. Then `Σⱼ uⱼ(μ̂ⱼ - θ̂ⱼ) = (1 - Σⱼ uⱼcⱼ)D`, so the
corrections are balanced exactly when `Σⱼ uⱼcⱼ = 1`. With `κⱼ = cov(μ̂ⱼᵇ - μⱼ, D)` and
`V = Var D`, the error of `θ̂ⱼ` is the parabola `MSEⱼ + 2cⱼκⱼ + cⱼ²V` in `cⱼ`
(`Estimates.mse_correct`), so the best `c` for the loss `Σⱼ φⱼ MSE(θ̂ⱼ)` is a least squares
problem under one linear constraint (Wang, Fuller and Qu 2008). The common shift
`cⱼ = 1/Σᵢuᵢ` is its solution for `φ = u` exactly when `κⱼ` is the same for all `j`; this
holds for independent cohorts (`imbalanceCov_of_diag`) but not under correlation
(Finding 16). -/

/-- The imbalance `D = Σⱼ uⱼ(μ̂ⱼ - μ̂ⱼᵇ)` as a linear combination `Σᵢ wᵢμ̂ᵢ`:
`wᵢ = uᵢ(1 - zᵢ) - (Σⱼ uⱼ(1 - zⱼ)) bᵢ`. -/
def imbalanceWeight (u z b : J → ℝ) (i : J) : ℝ :=
  u i * (1 - z i) - (∑ j, u j * (1 - z j)) * b i

omit [DecidableEq J] in
/-- `Σⱼ uⱼ(μ̂ⱼ - μ̂ⱼᵇ) = Σᵢ wᵢμ̂ᵢ` for every data vector `μ̂`. -/
theorem sum_mul_sub_blend_eq (u z b m : J → ℝ) :
    ∑ j, u j * (m j - (z j * m j + (1 - z j) * ∑ i, b i * m i))
      = ∑ i, imbalanceWeight u z b i * m i := by
  rw [sum_mul_sub_blend]
  calc _ = ∑ j, (u j * (1 - z j) * m j - u j * (1 - z j) * ∑ i, b i * m i) :=
        sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul]
      simp only [imbalanceWeight, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]

omit [DecidableEq J] in
/-- With `Σbⱼ = 1` the imbalance weights sum to zero, so `E D = 0`. -/
theorem sum_imbalanceWeight (u z b : J → ℝ) (hb : ∑ j, b j = 1) :
    ∑ i, imbalanceWeight u z b i = 0 := by
  simp only [imbalanceWeight, sum_sub_distrib, ← mul_sum, hb, mul_one, sub_self]

/-- `κⱼ = cov(μ̂ⱼᵇ - μⱼ, D)` for `D = Σᵢ wᵢμ̂ᵢ`: `zⱼ(Kw)ⱼ - (Lw)ⱼ`. The portfolio estimate
does not appear: with GLS weights `cov(μ̂, D) = s²Σᵢwᵢ = 0`. -/
def imbalanceCov (K L : Matrix J J ℝ) (z w : J → ℝ) (j : J) : ℝ :=
  z j * (K *ᵥ w) j - (L *ᵥ w) j

/-- Independent cohorts (`K = diag(τ² + vⱼ)`, `L = τ²I`, `J ≥ 2`): with the optimal
factors the blend error is uncorrelated with every imbalance, `κⱼ = 0`. -/
theorem imbalanceCov_of_diag (hK : K = diagonal fun j => τ2 + v j) (hd : ∀ j, 0 < τ2 + v j)
    (hJ : 1 < Fintype.card J) (w : J → ℝ) (j : J) :
    imbalanceCov K (τ2 • (1 : Matrix J J ℝ)) (fun j => (moments K τ2 v j).bestZ) w j = 0 := by
  have h := (hd j).ne'
  simp only [imbalanceCov]
  rw [bestZ_of_diag hK hd hJ]
  simp only [hK, mulVec_diagonal, smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The loss `Σⱼ φⱼ(MSEⱼ + 2cⱼκⱼ + cⱼ²V)` of the corrections `μ̂ⱼᵇ + cⱼD`. -/
def correctionLoss (φ mse κ : J → ℝ) (V : ℝ) (c : J → ℝ) : ℝ :=
  ∑ j, φ j * (mse j + 2 * c j * κ j + c j ^ 2 * V)

/-- The best correction factors (Wang–Fuller–Qu): `cⱼ* = (λuⱼ/φⱼ - κⱼ)/V` with
`λ = (V + Σᵢuᵢκᵢ)/Σᵢ(uᵢ²/φᵢ)`. -/
noncomputable def bestCorrectionC (φ u κ : J → ℝ) (V : ℝ) (j : J) : ℝ :=
  ((V + ∑ i, u i * κ i) / (∑ i, u i ^ 2 / φ i) * (u j / φ j) - κ j) / V

omit [DecidableEq J] in
/-- The best correction factors satisfy the balance constraint `Σⱼ uⱼcⱼ = 1`. -/
theorem sum_mul_bestCorrectionC (φ u κ : J → ℝ) {V : ℝ} (hV : V ≠ 0)
    (hS : ∑ i, u i ^ 2 / φ i ≠ 0) : ∑ j, u j * bestCorrectionC φ u κ V j = 1 := by
  have h : ∀ j, u j * bestCorrectionC φ u κ V j
      = ((V + ∑ i, u i * κ i) / (∑ i, u i ^ 2 / φ i) * (u j ^ 2 / φ j) - u j * κ j) / V :=
    fun j => by rw [bestCorrectionC]; ring
  simp only [h, ← sum_div, sum_sub_distrib, ← mul_sum]
  rw [div_mul_cancel₀ _ hS, add_sub_cancel_right, div_self hV]

omit [DecidableEq J] in
/-- **The exact excess of a balanced correction** (journal article, Thm 7.3). For `V ≠ 0`,
`Σᵢuᵢ²/φᵢ ≠ 0` and every balanced `c` (`Σⱼ uⱼcⱼ = 1`),
`L(c) = L(c*) + VΣⱼφⱼ(cⱼ - cⱼ*)²`, `c* = bestCorrectionC`: the first-order condition
`φⱼ(κⱼ + cⱼ*V) = λuⱼ` kills the cross term on the constraint. -/
theorem correctionLoss_eq_bestCorrection_add (φ u mse κ : J → ℝ) {V : ℝ} (hφ : ∀ j, φ j ≠ 0)
    (hV : V ≠ 0) (hS : ∑ i, u i ^ 2 / φ i ≠ 0) (c : J → ℝ) (hc : ∑ j, u j * c j = 1) :
    correctionLoss φ mse κ V c = correctionLoss φ mse κ V (bestCorrectionC φ u κ V)
      + V * ∑ j, φ j * (c j - bestCorrectionC φ u κ V j) ^ 2 := by
  set cs := bestCorrectionC φ u κ V
  set l := (V + ∑ i, u i * κ i) / (∑ i, u i ^ 2 / φ i)
  have hfoc : ∀ j, φ j * (κ j + cs j * V) = l * u j := fun j => by
    have := hφ j
    simp only [cs, l, bestCorrectionC]; field_simp; ring
  have hδ : ∑ j, u j * (c j - cs j) = 0 := by
    simp only [mul_sub, sum_sub_distrib, hc, cs, sum_mul_bestCorrectionC φ u κ hV hS, sub_self]
  have hterm : ∀ j, φ j * (mse j + 2 * c j * κ j + c j ^ 2 * V)
      = φ j * (mse j + 2 * cs j * κ j + cs j ^ 2 * V) + V * (φ j * (c j - cs j) ^ 2)
        + 2 * l * (u j * (c j - cs j)) := fun j => by
    have := hfoc j
    linear_combination (2 * (c j - cs j)) * this
  simp only [correctionLoss, hterm, sum_add_distrib, ← mul_sum, hδ, mul_zero, add_zero]

omit [DecidableEq J] in
/-- **The best balanced correction** (PLAN G7b, Wang–Fuller–Qu). Among the corrections
`μ̂ⱼᵇ + cⱼD` of a blend by a multiple of its imbalance that are balanced (`Σⱼ uⱼcⱼ = 1`,
some `uⱼ ≠ 0`), `c* = bestCorrectionC` minimises the loss `Σⱼ φⱼ(MSEⱼ + 2cⱼκⱼ + cⱼ²V)`
(`φⱼ > 0`, `V > 0`). The excess loss of any other balanced `c` is `VΣⱼφⱼ(cⱼ - cⱼ*)²`
(`correctionLoss_eq_bestCorrection_add`). -/
theorem bestCorrection_optimal (φ u mse κ : J → ℝ) (V : ℝ) (hφ : ∀ j, 0 < φ j) (hV : 0 < V)
    (hu : ∃ j, u j ≠ 0) :
    ∑ j, u j * bestCorrectionC φ u κ V j = 1 ∧
      ∀ c, ∑ j, u j * c j = 1 →
        correctionLoss φ mse κ V (bestCorrectionC φ u κ V) ≤ correctionLoss φ mse κ V c := by
  have hS : 0 < ∑ i, u i ^ 2 / φ i := by
    obtain ⟨j, hj⟩ := hu
    exact sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (hφ i).le)
      ⟨j, mem_univ j, div_pos (by positivity) (hφ j)⟩
  refine ⟨sum_mul_bestCorrectionC φ u κ hV.ne' hS.ne', fun c hc => ?_⟩
  rw [correctionLoss_eq_bestCorrection_add φ u mse κ (fun j => (hφ j).ne') hV.ne' hS.ne' c hc]
  have : 0 ≤ ∑ j, φ j * (c j - bestCorrectionC φ u κ V j) ^ 2 :=
    sum_nonneg fun j _ => mul_nonneg (hφ j).le (sq_nonneg _)
  nlinarith

omit [DecidableEq J] in
/-- **The best balanced correction is unique** (journal article, Thm 7.3): under the hypotheses
of `bestCorrection_optimal`, a balanced `c` with `L(c) ≤ L(c*)` is `c*`. -/
theorem bestCorrection_unique (φ u mse κ : J → ℝ) (V : ℝ) (hφ : ∀ j, 0 < φ j) (hV : 0 < V)
    (hu : ∃ j, u j ≠ 0) (c : J → ℝ) (hc : ∑ j, u j * c j = 1)
    (hle : correctionLoss φ mse κ V c ≤ correctionLoss φ mse κ V (bestCorrectionC φ u κ V)) :
    c = bestCorrectionC φ u κ V := by
  have hS : 0 < ∑ i, u i ^ 2 / φ i := by
    obtain ⟨j, hj⟩ := hu
    exact sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (hφ i).le)
      ⟨j, mem_univ j, div_pos (by positivity) (hφ j)⟩
  rw [correctionLoss_eq_bestCorrection_add φ u mse κ (fun j => (hφ j).ne') hV.ne' hS.ne' c hc]
    at hle
  have hsum : ∑ j, φ j * (c j - bestCorrectionC φ u κ V j) ^ 2 = 0 := by
    have : 0 ≤ ∑ j, φ j * (c j - bestCorrectionC φ u κ V j) ^ 2 :=
      sum_nonneg fun j _ => mul_nonneg (hφ j).le (sq_nonneg _)
    nlinarith
  funext j
  have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hφ j).le (sq_nonneg _)).1 hsum j
    (mem_univ j)
  have := (mul_eq_zero.1 this).resolve_left (hφ j).ne'
  linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 this]

omit [DecidableEq J] in
/-- **The common shift is the best balanced correction** when the loss weights are the
balance weights (`φ = u > 0`) and `κⱼ = cov(μ̂ⱼᵇ - μⱼ, D)` is the same for every cohort:
`θ̂ⱼ = μ̂ⱼᵇ + D/Σᵢuᵢ`, i.e. every rate is shifted by the same amount. -/
theorem commonShift_optimal (u mse κ : J → ℝ) (V k : ℝ) (hu : ∀ j, 0 < u j) (hV : 0 < V)
    (hκ : ∀ j, κ j = k) (c : J → ℝ) (hc : ∑ j, u j * c j = 1) :
    correctionLoss u mse κ V (fun _ => (∑ i, u i)⁻¹) ≤ correctionLoss u mse κ V c := by
  obtain ⟨j, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hc.trans_ne one_ne_zero)
  have hU : 0 < ∑ i, u i := sum_pos (fun i _ => hu i) ⟨j, mem_univ j⟩
  have hshift : bestCorrectionC u u κ V = fun _ => (∑ i, u i)⁻¹ := by
    have hsq : ∑ i, u i ^ 2 / u i = ∑ i, u i :=
      sum_congr rfl fun i _ => by rw [sq, mul_div_assoc, div_self (hu i).ne', mul_one]
    funext l
    simp only [bestCorrectionC, hκ, hsq, div_self (hu l).ne', ← sum_mul]
    field_simp
    ring
  rw [← hshift]
  exact (bestCorrection_optimal u u mse κ V hu hV ⟨j, (hu j).ne'⟩).2 c hc

omit [DecidableEq J] in
/-- **The exact excess of the common shift** (journal article, Cor 7.4). With `φ = u > 0`,
`V ≠ 0` and `J` nonempty, the shift `cⱼ = 1/U` (`U = Σᵢuᵢ`) loses against the best balanced
correction exactly `Σⱼ uⱼ(κⱼ - κ̄)²/V`, `κ̄ = Σᵢuᵢκᵢ/U`: the best correction is the shift moved
by `(κ̄ - κⱼ)/V`. -/
theorem commonShift_excess [Nonempty J] (u mse κ : J → ℝ) {V : ℝ} (hu : ∀ j, 0 < u j)
    (hV : V ≠ 0) :
    correctionLoss u mse κ V (fun _ => (∑ i, u i)⁻¹)
      = correctionLoss u mse κ V (bestCorrectionC u u κ V)
        + (∑ j, u j * (κ j - (∑ i, u i * κ i) / ∑ i, u i) ^ 2) / V := by
  have hU : 0 < ∑ i, u i := sum_pos (fun i _ => hu i) univ_nonempty
  have hsq : ∑ i, u i ^ 2 / u i = ∑ i, u i :=
    sum_congr rfl fun i _ => by rw [sq, mul_div_assoc, div_self (hu i).ne', mul_one]
  have hc : ∑ j, u j * (∑ i, u i)⁻¹ = 1 := by rw [← sum_mul, mul_inv_cancel₀ hU.ne']
  rw [correctionLoss_eq_bestCorrection_add u u mse κ (fun j => (hu j).ne') hV
    (by rw [hsq]; exact hU.ne') _ hc]
  congr 1
  rw [mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp only [bestCorrectionC, hsq, div_self (hu j).ne', mul_one]
  field_simp
  ring

omit [DecidableEq J] in
/-- **The common shift is best if and only if `κⱼ` is constant** (journal article, Cor 7.4). With
`φ = u > 0`, `V > 0` and `J` nonempty, the shift `cⱼ = 1/Σᵢuᵢ` is a best balanced correction
exactly when `κⱼ = cov(μ̂ⱼᵇ - μⱼ, D)` is the same for every cohort. The "if" half is
`commonShift_optimal`; the "only if" half is the exact excess `commonShift_excess`. -/
theorem commonShift_optimal_iff [Nonempty J] (u mse κ : J → ℝ) {V : ℝ} (hu : ∀ j, 0 < u j)
    (hV : 0 < V) :
    (∀ c, ∑ j, u j * c j = 1 →
        correctionLoss u mse κ V (fun _ => (∑ i, u i)⁻¹) ≤ correctionLoss u mse κ V c)
      ↔ ∃ k, ∀ j, κ j = k := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ c hc => commonShift_optimal u mse κ V k hu hV hk c hc⟩
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hb := (bestCorrection_optimal u u mse κ V hu hV ⟨j₀, (hu j₀).ne'⟩).1
  have hle := h _ hb
  rw [commonShift_excess u mse κ hu hV.ne'] at hle
  set m := (∑ i, u i * κ i) / ∑ i, u i
  have hnn : ∀ j ∈ univ, 0 ≤ u j * (κ j - m) ^ 2 := fun j _ => mul_nonneg (hu j).le (sq_nonneg _)
  have h0 : ∑ j, u j * (κ j - m) ^ 2 = 0 := by
    have : (∑ j, u j * (κ j - m) ^ 2) / V ≤ 0 := by linarith
    rw [div_le_iff₀ hV, zero_mul] at this
    exact le_antisymm this (sum_nonneg hnn)
  refine ⟨m, fun j => ?_⟩
  have := (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 h0 j (mem_univ j))).resolve_left
    (hu j).ne'
  linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this]

end Balance

/-! ### Block-diagonal `K`: two-stage GLS -/

section Blocks

variable {G : Type*} [Fintype G] [DecidableEq G] (grp : J → G)

/-- The block of `K` on group `g`. -/
def groupBlock (K : Matrix J J ℝ) (g : G) : Matrix {j // grp j = g} {j // grp j = g} ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- `K` is block diagonal with respect to `grp`. -/
def IsBlockDiag (K : Matrix J J ℝ) : Prop := ∀ i j, grp i ≠ grp j → K i j = 0

variable {grp}

omit [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq G] in
lemma groupBlock_posDef {K : Matrix J J ℝ} (hK : K.PosDef) (g : G) : (groupBlock grp K g).PosDef :=
  hK.submatrix Subtype.val_injective

omit [DecidableEq J] [Fintype G] in
/-- A sum over `J` of a function vanishing outside group `g` is a sum over the group. -/
lemma sum_eq_sum_groupBlock (g : G) (f : J → ℝ) (hf : ∀ j, grp j ≠ g → f j = 0) :
    ∑ j, f j = ∑ j : {j // grp j = g}, f j := by
  rw [← Finset.sum_subtype (Finset.univ.filter (grp · = g)) (by simp), Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by split_ifs with h <;> simp [hf j, h]

omit [Fintype G] in
/-- For block-diagonal `K`, `K⁻¹1` is assembled from the blocks: `(K⁻¹1)ⱼ = (K_g⁻¹1)ⱼ`
with `g` the group of `j`. -/
theorem Kinv_one_blockDiag {K : Matrix J J ℝ} (hK : K.PosDef) (hb : IsBlockDiag grp K)
    (j : J) : (K⁻¹ *ᵥ 1) j = ((groupBlock grp K (grp j))⁻¹ *ᵥ 1) ⟨j, rfl⟩ := by
  set x : J → ℝ := fun j => ((groupBlock grp K (grp j))⁻¹ *ᵥ 1) ⟨j, rfl⟩
  have hx : ∀ g (j : J) (h : grp j = g), x j = ((groupBlock grp K g)⁻¹ *ᵥ 1) ⟨j, h⟩ := by
    intro g j h; subst h; rfl
  have hKx : K *ᵥ x = 1 := by
    ext i
    simp only [mulVec, dotProduct, Pi.one_apply]
    rw [sum_eq_sum_groupBlock (grp := grp) (grp i) _ fun j hj => by rw [hb i j (Ne.symm hj), zero_mul]]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (groupBlock_posDef (grp := grp) hK (grp i)).isUnit
    have := congrFun (mul_nonsing_inv _ hdet) ⟨i, rfl⟩
    have h1 : ((groupBlock grp K (grp i)) *ᵥ ((groupBlock grp K (grp i))⁻¹ *ᵥ 1)) ⟨i, rfl⟩ = 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]; rfl
    rw [← h1]
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [hx _ _ j.2]; rfl
  rw [Kinv_one_eq_of_mulVec ((Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit) one_ne_zero
    (by rw [hKx, one_smul]), inv_one, one_smul]

/-- The precision `1ᵀK⁻¹1` of a block-diagonal `K` is the sum of the block precisions. -/
theorem invTotal_blockDiag {K : Matrix J J ℝ} (hK : K.PosDef) (hb : IsBlockDiag grp K) :
    invTotal K = ∑ g, invTotal (groupBlock grp K g) := by
  rw [invTotal, one_dotProduct, ← Finset.sum_fiberwise Finset.univ grp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [invTotal, one_dotProduct, Finset.sum_subtype _ (p := (grp · = g)) (by simp)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Kinv_one_blockDiag hK hb]
  obtain ⟨j, h⟩ := a
  subst h; rfl

/-- Two-stage GLS: for block-diagonal `K`, the GLS weight of `j` is its GLS weight
within its group `g`, times the inverse-variance weight (eq. (23)) of the group,
whose variance is the group's `s²_g = 1/1ᵀK_g⁻¹1`. -/
theorem glsWeight_blockDiag {K : Matrix J J ℝ} (hK : K.PosDef) (hb : IsBlockDiag grp K)
    (j : J) : glsWeight K j = glsWeight (groupBlock grp K (grp j)) ⟨j, rfl⟩
      * invVarWeight (fun g => (invTotal (groupBlock grp K g))⁻¹) (grp j) := by
  have : Nonempty {i // grp i = grp j} := ⟨⟨j, rfl⟩⟩
  have hg := (invTotal_pos (groupBlock_posDef (grp := grp) hK (grp j))).ne'
  simp only [glsWeight, invVarWeight, inv_inv, ← invTotal_blockDiag hK hb,
    Kinv_one_blockDiag hK hb]
  field_simp

end Blocks

/-! ### The best linear unbiased predictor (Finding 18)

The blend `z μ̂ⱼ + (1 - z) μ̂` is one linear combination `Σᵢ dᵢ μ̂ᵢ` with `Σᵢ dᵢ = 1`
(unbiased whatever the common mean). Among all of them the best one for `μⱼ` is the
classical best linear unbiased predictor (Goldberger 1962; the homogeneous credibility
estimator). Its weights, the exact loss of any other weights against it, and when the
blend is the best one. Row `j` of `L` is `cov(μⱼ, μ̂ᵢ)`. -/

section Blup

/-- The weights of the best linear unbiased predictor of `μⱼ`:
`d* = K⁻¹Lⱼ + (1 - 1ᵀK⁻¹Lⱼ) b`, with the GLS weights `b`. -/
noncomputable def blupWeight (K L : Matrix J J ℝ) (j : J) : J → ℝ :=
  K⁻¹ *ᵥ L j + (1 - 1 ⬝ᵥ (K⁻¹ *ᵥ L j)) • glsWeight K

/-- The weights `z eⱼ + (1 - z) b` of the blend `z μ̂ⱼ + (1 - z) μ̂` on the cohort
estimates. -/
noncomputable def blendWeight (K : Matrix J J ℝ) (j : J) (z : ℝ) : J → ℝ :=
  z • Pi.single j 1 + (1 - z) • glsWeight K

/-- Article §5.2: the blend of cohort `j` is a classical blend against the rest of the
portfolio. With the own-data weight `cⱼ = bⱼ + z(1 - bⱼ)` and `bⱼ ≠ 1`,
`Σᵢ dᵢ μ̂ᵢ = cⱼ μ̂ⱼ + (1 - cⱼ) Σ_{i≠j} bᵢ μ̂ᵢ/(1 - bⱼ)`, `d = blendWeight K j z`. It holds for
every `z`, in particular for the best factor `z = zⱼ`. -/
theorem blend_eq_ownWeight (K : Matrix J J ℝ) (j : J) (z : ℝ) (hb : glsWeight K j ≠ 1)
    (x : J → ℝ) :
    ∑ i, blendWeight K j z i * x i
      = (glsWeight K j + z * (1 - glsWeight K j)) * x j
        + (1 - (glsWeight K j + z * (1 - glsWeight K j)))
          * ((∑ i ∈ univ.erase j, glsWeight K i * x i) / (1 - glsWeight K j)) := by
  have h1 : 1 - glsWeight K j ≠ 0 := sub_ne_zero.mpr hb.symm
  have key : ∀ i, blendWeight K j z i * x i
      = (if i = j then z * x i else 0) + (1 - z) * (glsWeight K i * x i) := by
    intro i
    by_cases h : i = j <;> simp [blendWeight, h] <;> ring
  simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
  rw [← add_sum_erase _ _ (mem_univ j)]
  have : 1 - (glsWeight K j + z * (1 - glsWeight K j)) = (1 - z) * (1 - glsWeight K j) := by ring
  rw [this]
  field_simp
  ring

omit [DecidableEq J] in
/-- For symmetric `K`, `xᵀKy = yᵀKx`. -/
lemma dotProduct_mulVec_comm_of_isHermitian (hK : K.IsHermitian) (x y : J → ℝ) :
    x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := by
  have hsymm : Kᵀ = K := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hK
  rw [dotProduct_mulVec, ← hsymm, vecMul_transpose, hsymm, dotProduct_comm]

/-- The best predictor is unbiased: `Σᵢ d*ᵢ = 1`. -/
theorem sum_blupWeight [Nonempty J] (hK : K.PosDef) (L : Matrix J J ℝ) (j : J) :
    ∑ i, blupWeight K L j i = 1 := by
  simp only [blupWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_glsWeight hK, one_dotProduct]
  ring

/-- The first-order condition: `K d* - Lⱼ` is a constant vector. -/
theorem mulVec_blupWeight (hK : K.PosDef) (L : Matrix J J ℝ) (j : J) (i : J) :
    (K *ᵥ blupWeight K L j) i - L j i = (1 - 1 ⬝ᵥ (K⁻¹ *ᵥ L j)) * (invTotal K)⁻¹ := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  rw [blupWeight, mulVec_add, mulVec_mulVec, mul_nonsing_inv K hdet, one_mulVec, mulVec_smul,
    mulVec_glsWeight hK]
  simp

omit [Fintype J] [DecidableEq J] in
/-- The column of ones has full column rank (when there is a cohort). -/
lemma replicateCol_one_mulVec_injective [Nonempty J] :
    Function.Injective (replicateCol Unit (1 : J → ℝ)).mulVec := by
  intro x y h
  funext u
  simpa [mulVec, dotProduct, replicateCol] using congrFun h (Classical.arbitrary J)

omit [DecidableEq J] in
/-- `1ᵀd = Σᵢ dᵢ`. -/
lemma replicateCol_one_transpose_mulVec (d : J → ℝ) :
    (replicateCol Unit (1 : J → ℝ))ᵀ *ᵥ d = fun _ => ∑ i, d i := by
  funext u
  simp [mulVec, dotProduct, replicateCol]

/-- The best predictor of the level `μⱼ` is the general one (`Core.blup`) with one common
mean: `X = 1`, `x₀ = 1`, target covariances `ℓ = Lⱼ`. -/
theorem blupWeight_eq_blup (hK : K.PosDef) (L : Matrix J J ℝ) (j : J) :
    blupWeight K L j = blup K (replicateCol Unit (1 : J → ℝ)) (L j) 1 := by
  have : Nonempty J := ⟨j⟩
  refine eq_blup_of_normal hK replicateCol_one_mulVec_injective (L j) 1
    (c := fun _ => (1 - 1 ⬝ᵥ (K⁻¹ *ᵥ L j)) * (invTotal K)⁻¹) ?_ ?_
  · funext i
    simpa [mulVec, dotProduct, replicateCol] using mulVec_blupWeight hK L j i
  · rw [replicateCol_one_transpose_mulVec, sum_blupWeight hK]
    rfl

/-- **The best linear unbiased predictor**: `d*` has the smallest mean squared error
among all weights with `Σᵢ dᵢ = 1`. A corollary of `blup_optimal` (`X = 1`). -/
theorem blupWeight_optimal (hK : K.PosDef) (L : Matrix J J ℝ) (j : J) (d : J → ℝ)
    (hd : ∑ i, d i = 1) : predMse K (L j) (L j j) (blupWeight K L j) ≤ predMse K (L j) (L j j) d := by
  have : Nonempty J := ⟨j⟩
  rw [blupWeight_eq_blup hK]
  exact blup_optimal hK replicateCol_one_mulVec_injective (L j) (L j j) 1
    (by rw [replicateCol_one_transpose_mulVec, hd]; rfl)

/-- The loss of any unbiased weights `d` against the best predictor is
`(d - d*)ᵀK(d - d*)` (`predMse_eq_blup_add` at `X = 1`). -/
theorem predMse_eq_blupWeight_add [Nonempty J] (hK : K.PosDef) (L : Matrix J J ℝ) (j : J)
    (d : J → ℝ) (hd : ∑ i, d i = 1) :
    predMse K (L j) (L j j) d = predMse K (L j) (L j j) (blupWeight K L j)
      + (d - blupWeight K L j) ⬝ᵥ (K *ᵥ (d - blupWeight K L j)) := by
  rw [blupWeight_eq_blup hK]
  exact predMse_eq_blup_add hK replicateCol_one_mulVec_injective _ _ _
    (by rw [replicateCol_one_transpose_mulVec, hd]; rfl)

/-- Unbiased weights `e` that satisfy the first-order condition (`K e - Lⱼ` constant) are the
best predictor's weights (`eq_blup_of_normal` at `X = 1`). -/
lemma eq_blupWeight_of_mulVec (hK : K.PosDef) (L : Matrix J J ℝ) (j : J) {e : J → ℝ} {c : ℝ}
    (he : ∀ i, (K *ᵥ e) i - L j i = c) (hs : ∑ i, e i = 1) : e = blupWeight K L j := by
  have : Nonempty J := ⟨j⟩
  rw [blupWeight_eq_blup hK]
  exact eq_blup_of_normal hK replicateCol_one_mulVec_injective (L j) 1 (c := fun _ => c)
    (funext fun i => by simpa [mulVec, dotProduct, replicateCol] using he i)
    (by rw [replicateCol_one_transpose_mulVec, hs]; rfl)

/-- …and it is the only one. -/
theorem blupWeight_unique (hK : K.PosDef) (L : Matrix J J ℝ) (j : J) {d : J → ℝ}
    (hd : ∑ i, d i = 1) (h : predMse K (L j) (L j j) d ≤ predMse K (L j) (L j j) (blupWeight K L j)) :
    d = blupWeight K L j := by
  have : Nonempty J := ⟨j⟩
  rw [predMse_eq_blupWeight_add hK L j d hd] at h
  by_contra hne
  have := hK.dotProduct_mulVec_pos (x := d - blupWeight K L j) (sub_ne_zero.mpr hne)
  simp only [star_trivial] at this
  linarith

/-- The blend is unbiased: its weights sum to one. -/
theorem sum_blendWeight [Nonempty J] (hK : K.PosDef) (j : J) (z : ℝ) :
    ∑ i, blendWeight K j z i = 1 := by
  simp only [blendWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_glsWeight hK, Finset.sum_pi_single', mem_univ, ite_true]
  ring

/-- `K(z eⱼ + (1 - z) b) = z Kₓⱼ + (1 - z) s² 1`. -/
theorem mulVec_blendWeight (hK : K.PosDef) (j : J) (z : ℝ) (i : J) :
    (K *ᵥ blendWeight K j z) i = z * K i j + (1 - z) * (invTotal K)⁻¹ := by
  rw [blendWeight, mulVec_add, mulVec_smul, mulVec_smul, mulVec_glsWeight hK, mulVec_single_one]
  simp

/-- The mean squared error of the blend's weights is `errVar`, eq. (6). -/
theorem linMse_blendWeight [Nonempty J] (hK : K.PosDef) (L : Matrix J J ℝ) (j : J) (z : ℝ) :
    predMse K (L j) (L j j) (blendWeight K j z) = (levelMoments K L (K j j) j).errVar z := by
  have h1 : blendWeight K j z ⬝ᵥ (K *ᵥ blendWeight K j z)
      = z * (z * K j j + (1 - z) * (invTotal K)⁻¹) + (1 - z) * (invTotal K)⁻¹ := by
    have hb : glsWeight K ⬝ᵥ (K *ᵥ blendWeight K j z) = (invTotal K)⁻¹ := by
      rw [dotProduct_mulVec_comm_of_isHermitian hK.isHermitian, mulVec_glsWeight hK]
      simp only [dotProduct, ← sum_mul, sum_blendWeight hK, one_mul]
    rw [show blendWeight K j z ⬝ᵥ (K *ᵥ blendWeight K j z)
      = (z • Pi.single j 1 + (1 - z) • glsWeight K) ⬝ᵥ (K *ᵥ blendWeight K j z) from rfl,
      add_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct, hb,
      mulVec_blendWeight hK]
    simp only [smul_eq_mul]
  have h2 : blendWeight K j z ⬝ᵥ L j = z * L j j + (1 - z) * (L *ᵥ glsWeight K) j := by
    rw [blendWeight, add_dotProduct, smul_dotProduct, smul_dotProduct, single_one_dotProduct]
    simp only [smul_eq_mul, mulVec, dotProduct_comm]
  rw [predMse, h1, h2]
  simp only [BlendMoments.errVar, levelMoments, mulVec_glsWeight hK]
  ring

/-- **The price of the blend**: the blend with factor `z` loses exactly
`(w - d*)ᵀK(w - d*)` against the best linear unbiased predictor, `w = z eⱼ + (1 - z) b`. -/
theorem errVar_eq_blupWeight_add [Nonempty J] (hK : K.PosDef) (L : Matrix J J ℝ) (j : J)
    (z : ℝ) :
    (levelMoments K L (K j j) j).errVar z = predMse K (L j) (L j j) (blupWeight K L j)
      + (blendWeight K j z - blupWeight K L j) ⬝ᵥ
          (K *ᵥ (blendWeight K j z - blupWeight K L j)) := by
  rw [← linMse_blendWeight hK]
  exact predMse_eq_blupWeight_add hK L j _ (sum_blendWeight hK j z)

/-- **When the blend is the best linear unbiased predictor**: exactly when
`cov(μⱼ, μ̂ᵢ) - z cov(μ̂ᵢ, μ̂ⱼ)` is the same for every cohort `i`. -/
theorem blendWeight_eq_blupWeight_iff (hK : K.PosDef) (L : Matrix J J ℝ) (j : J) (z : ℝ) :
    blendWeight K j z = blupWeight K L j ↔ ∃ c, ∀ i, L j i - z * K i j = c := by
  have : Nonempty J := ⟨j⟩
  constructor
  · intro h
    refine ⟨(1 - z) * (invTotal K)⁻¹ - (1 - 1 ⬝ᵥ (K⁻¹ *ᵥ L j)) * (invTotal K)⁻¹, fun i => ?_⟩
    have h1 := mulVec_blupWeight hK L j i
    rw [← h, mulVec_blendWeight hK] at h1
    linarith
  · rintro ⟨c, hc⟩
    have he : ∀ i, (K *ᵥ blendWeight K j z) i - L j i = (1 - z) * (invTotal K)⁻¹ - c :=
      fun i => by rw [mulVec_blendWeight hK]; linarith [hc i]
    exact eq_blupWeight_of_mulVec hK L j he (sum_blendWeight hK j z)

/-- **Uncorrelated levels** (`L = τ²I`, the thesis): if cohort `j` has the same covariance
`c ≠ Kⱼⱼ` with every other cohort estimate, the blend with `z = τ²/(Kⱼⱼ - c)` is the best
linear unbiased predictor of `μⱼ`. Two cohorts, equal covariances and independent cohorts
are cases. -/
theorem blendWeight_eq_blupWeight_of_equalCol (hK : K.PosDef) (j : J) {c : ℝ}
    (hc : ∀ i, i ≠ j → K i j = c) (hne : c ≠ K j j) :
    blendWeight K j (τ2 / (K j j - c)) = blupWeight K (τ2 • (1 : Matrix J J ℝ)) j := by
  have hd : K j j - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  refine (blendWeight_eq_blupWeight_iff hK _ j _).mpr ⟨-(τ2 / (K j j - c) * c), fun i => ?_⟩
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    field_simp
    ring
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hij), smul_eq_mul, mul_zero,
      hc i hij]
    ring

/-- **Uncorrelated levels: the blend is the best linear unbiased predictor only then.**
For `L = τ²I`, `τ² ≠ 0`, some blend of cohort `j` is the best linear unbiased predictor of
`μⱼ` exactly when `j` has the same covariance `c ≠ Kⱼⱼ` with every other cohort estimate. -/
theorem exists_blendWeight_eq_blupWeight_iff (hK : K.PosDef) (hτ : τ2 ≠ 0) (j : J) :
    (∃ z, blendWeight K j z = blupWeight K (τ2 • (1 : Matrix J J ℝ)) j)
      ↔ ∃ c, c ≠ K j j ∧ ∀ i, i ≠ j → K i j = c := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨c, hc⟩ := (blendWeight_eq_blupWeight_iff hK _ j z).mp hz
    have hj := hc j
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hj
    have hi : ∀ i, i ≠ j → -(z * K i j) = c := fun i hij => by
      have := hc i
      simpa [Matrix.one_apply_ne (Ne.symm hij)] using this
    by_cases hz0 : z = 0
    · -- Then `c = τ² ≠ 0` and `c = 0` at any other cohort, so there is none.
      refine ⟨K j j + 1, by linarith, fun i hij => absurd ?_ hτ⟩
      have := hi i hij
      rw [hz0] at this hj
      linarith
    · refine ⟨-c / z, fun h => hτ ?_, fun i hij => ?_⟩
      · rw [← h] at hj
        field_simp at hj
        linarith
      · rw [← hi i hij]
        field_simp
  · rintro ⟨c, hne, hc⟩
    exact ⟨_, blendWeight_eq_blupWeight_of_equalCol hK j hc hne⟩

/-- **The price is positive when the portfolio estimate is cohort `j`'s own** (`b = eⱼ`).
For `L = τ²I`, `τ² ≠ 0` and at least two cohorts, if `glsWeight K = eⱼ` then no blend of
cohort `j` is the best linear unbiased predictor: every blend is `eⱼ`, and `eⱼ` is the BLUP
only when `τ² = 0`. (With one cohort `eⱼ` is the BLUP, so `J ≥ 2` is needed.) -/
theorem blendWeight_ne_blupWeight_of_glsWeight_eq_single [Nontrivial J] (hK : K.PosDef)
    (hτ : τ2 ≠ 0) (j : J) (hb : glsWeight K = Pi.single j 1) (z : ℝ) :
    blendWeight K j z ≠ blupWeight K (τ2 • (1 : Matrix J J ℝ)) j := by
  intro h
  obtain ⟨i, hij⟩ := exists_ne j
  obtain ⟨c, hc⟩ := (blendWeight_eq_blupWeight_iff hK _ j z).mp h
  have hKij : K i j = K j j := by
    have h1 := congrFun (mulVec_glsWeight hK) i
    have h2 := congrFun (mulVec_glsWeight hK) j
    rw [hb] at h1 h2
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h1 h2
    rw [h1, h2]
  have hj := hc j
  have hi := hc i
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.one_apply_ne (Ne.symm hij), mul_zero, zero_sub] at hj hi
  rw [hKij] at hi
  exact hτ (by linarith)

/-! #### The mean squared error under equal covariances (book, `thm:bs`, `thm:equal`) -/

/-- **Equal covariances** (book, `thm:equal`): with `zᵢ = τ²/(τ² + vᵢ - c)`, the sum `z•` is not
zero, the blend `zⱼμ̂ⱼ + (1 - zⱼ)μ̂` has the smallest error for `μⱼ` among all weights with sum one,
and that error is `c + τ²(1 - zⱼ) + τ²(1 - zⱼ)²/z•`. Here `μ̂ = Σᵢ zᵢμ̂ᵢ/z•`
(`b_eq_of_equalCov`), `ℓ = τ²eⱼ` and `Var μⱼ = τ²`. -/
theorem predMse_blend_of_equalCov (hK : K.PosDef) (hτ : τ2 ≠ 0) (c : ℝ)
    (hc : ∀ i j, i ≠ j → K i j = c) (hdiag : ∀ j, K j j = τ2 + v j)
    (hd : ∀ j, τ2 + v j ≠ c) (j : J) :
    let z := fun i => τ2 / (τ2 + v i - c)
    ∑ i, z i ≠ 0 ∧ ∑ i, blendWeight K j (z j) i = 1
      ∧ (∀ e : J → ℝ, ∑ i, e i = 1 →
          predMse K (τ2 • Pi.single j 1) τ2 (blendWeight K j (z j))
            ≤ predMse K (τ2 • Pi.single j 1) τ2 e)
      ∧ predMse K (τ2 • Pi.single j 1) τ2 (blendWeight K j (z j))
          = c + τ2 * (1 - z j) + τ2 * (1 - z j) ^ 2 / ∑ i, z i := by
  intro z
  have : Nonempty J := ⟨j⟩
  have hs := invTotal_inv_of_equalCov hK c hc hdiag hd
  set V := ∑ i, (τ2 + v i - c)⁻¹ with hVd
  have hV : V ≠ 0 := by
    obtain ⟨hne, hinv⟩ := Kinv_one_of_equalCov hK c hc hdiag hd
    have htot : invTotal K = (1 + c * V)⁻¹ * V := by
      rw [invTotal, hinv, dotProduct_smul, one_dotProduct, smul_eq_mul]
    intro h0; have := invTotal_pos hK; rw [htot, h0, mul_zero] at this; exact lt_irrefl _ this
  have hZ : ∑ i, z i = τ2 * V := by
    rw [hVd, mul_sum]; exact sum_congr rfl fun i _ => div_eq_mul_inv _ _
  have hsum := sum_blendWeight hK j (z j)
  set d := blendWeight K j (z j) with hdd
  set lam := c + τ2 * (1 - z j) / ∑ i, z i with hlam
  have hzj : z j * (τ2 + v j - c) = τ2 := div_mul_cancel₀ _ (sub_ne_zero.mpr (hd j))
  -- `Kd - τ²eⱼ` is the constant `c + (1 - zⱼ)τ²/z•`
  have hKd : K *ᵥ d = τ2 • (Pi.single j 1 : J → ℝ) + lam • 1 := by
    funext i
    have h1 : lam = z j * c + (1 - z j) * (invTotal K)⁻¹ := by
      rw [hs, hlam, hZ]; field_simp; ring
    rw [hdd, mulVec_blendWeight hK, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, smul_eq_mul, mul_one]
    by_cases h : i = j
    · subst h
      rw [Pi.single_eq_same, hdiag, h1]
      linear_combination hzj
    · rw [Pi.single_eq_of_ne h, hc i j h, h1]; ring
  have hsymm : Kᵀ = K := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hK.isHermitian
  refine ⟨by rw [hZ]; exact mul_ne_zero hτ hV, hsum, fun e he => ?_, ?_⟩
  · have horth : (e - d) ⬝ᵥ (K *ᵥ d - τ2 • (Pi.single j 1 : J → ℝ)) = 0 := by
      rw [hKd, add_sub_cancel_left, dotProduct_smul, dotProduct_one]
      simp only [Pi.sub_apply, sum_sub_distrib, he, hsum, sub_self, smul_zero]
    rw [predMse_eq_add_of_orthogonal hK.isHermitian _ _ horth]
    have := hK.posSemidef.dotProduct_mulVec_nonneg (e - d)
    simp only [star_trivial] at this
    linarith
  · have hdj : d j = z j + (1 - z j) * (z j / ∑ i, z i) := by
      rw [hdd, blendWeight, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same,
        b_eq_of_equalCov hK hτ c hc hdiag hd, smul_eq_mul, smul_eq_mul, mul_one]
    have hZ0 : ∑ i, z i ≠ 0 := by rw [hZ]; exact mul_ne_zero hτ hV
    rw [predMse, hKd, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_one, hsum,
      dotProduct_single, mul_one, hdj]
    simp only [smul_eq_mul, mul_one, hlam]
    field_simp
    ring

/-- **The error of the collective estimate** (book, `thm:bs` (a)): `b = glsWeight K` has the
smallest error for the target `μ` (`ℓ = 0`, `Var = 0`) among all weights with sum one, and that
error is `(uᵀK⁻¹u)⁻¹`: `c + τ²/z•` under equal covariances (`invTotal_inv_of_equalCov`). -/
theorem predMse_glsWeight [Nonempty J] (hK : K.PosDef) :
    (∀ e : J → ℝ, ∑ i, e i = 1 → predMse K 0 0 (glsWeight K) ≤ predMse K 0 0 e)
      ∧ predMse K 0 0 (glsWeight K) = (invTotal K)⁻¹ := by
  have hsum : ∑ i, glsWeight K i = 1 := sum_glsWeight hK
  have hKb : K *ᵥ glsWeight K = (invTotal K)⁻¹ • (1 : J → ℝ) := by
    rw [mulVec_glsWeight hK]; funext i; simp
  refine ⟨fun e he => ?_, ?_⟩
  · have horth : (e - glsWeight K) ⬝ᵥ (K *ᵥ glsWeight K - 0) = 0 := by
      rw [sub_zero, hKb, dotProduct_smul, dotProduct_one]
      simp only [Pi.sub_apply, sum_sub_distrib, he, hsum, sub_self, smul_zero]
    rw [predMse_eq_add_of_orthogonal hK.isHermitian _ _ horth]
    have := hK.posSemidef.dotProduct_mulVec_nonneg (e - glsWeight K)
    simp only [star_trivial] at this
    linarith
  · rw [predMse, hKb, dotProduct_smul, dotProduct_one, hsum, dotProduct_zero]
    simp

/-- **Bühlmann and Straub** (book, `thm:bs` (b)), uncorrelated errors, `Kⱼⱼ = τ² + vⱼ > 0`: the
blend with `zⱼ = τ²/(τ² + vⱼ)` is best for `μⱼ` among all weights with sum one, with error
`τ²(1 - zⱼ) + τ²(1 - zⱼ)²/z•`. -/
theorem predMse_blend_diag (hτ : τ2 ≠ 0) (hpos : ∀ i, 0 < τ2 + v i) (j : J) :
    let K : Matrix J J ℝ := diagonal fun i => τ2 + v i
    let z := fun i => τ2 / (τ2 + v i)
    (∀ e : J → ℝ, ∑ i, e i = 1 →
        predMse K (τ2 • Pi.single j 1) τ2 (blendWeight K j (z j))
          ≤ predMse K (τ2 • Pi.single j 1) τ2 e)
      ∧ predMse K (τ2 • Pi.single j 1) τ2 (blendWeight K j (z j))
          = τ2 * (1 - z j) + τ2 * (1 - z j) ^ 2 / ∑ i, z i := by
  intro K z
  have hK : K.PosDef := by
    rw [posDef_diagonal_iff]; exact hpos
  have h := predMse_blend_of_equalCov (τ2 := τ2) (v := v) hK hτ 0
    (fun i j hij => diagonal_apply_ne _ hij) (fun j => diagonal_apply_eq _ j)
    (fun i => (hpos i).ne') j
  simp only [sub_zero, zero_add] at h
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! #### The best predictor as GLS mean plus predicted residuals

`d*ᵀμ̂ = μ̂ + (L K⁻¹)ⱼ (μ̂ - μ̂ 1)`: the portfolio mean plus the regression of `μⱼ` on the
residuals (the universal-kriging split). Any row `c` in place of `(L K⁻¹)ⱼ` gives
unbiased weights `c + (1 - 1ᵀc) b`; the row `z eⱼ` gives the blend, and the best `z` there
is `bestZ`. -/

/-- The weights of `μ̂ + cᵀ(μ̂ - μ̂ 1)`, the GLS mean plus `c` applied to the residuals. -/
noncomputable def residualWeight (K : Matrix J J ℝ) (c : J → ℝ) : J → ℝ :=
  c + (1 - 1 ⬝ᵥ c) • glsWeight K

/-- `(c + (1 - 1ᵀc) b)ᵀx = bᵀx + cᵀ(x - (bᵀx) 1)`. -/
theorem residualWeight_dotProduct (K : Matrix J J ℝ) (c x : J → ℝ) :
    residualWeight K c ⬝ᵥ x = glsWeight K ⬝ᵥ x + c ⬝ᵥ (x - (glsWeight K ⬝ᵥ x) • 1) := by
  simp only [residualWeight, add_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_one, one_dotProduct]
  ring

/-- `d* = residualWeight (K⁻¹Lⱼ)`. -/
theorem blupWeight_eq_residualWeight (K L : Matrix J J ℝ) (j : J) :
    blupWeight K L j = residualWeight K (K⁻¹ *ᵥ L j) := rfl

/-- For symmetric `K`, row `j` of `L K⁻¹` is `K⁻¹Lⱼ`. -/
theorem mul_inv_row_eq (hK : K.IsHermitian) (L : Matrix J J ℝ) (j : J) :
    (L * K⁻¹) j = K⁻¹ *ᵥ L j := by
  have hsymm : (K⁻¹)ᵀ = K⁻¹ := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hK.inv
  funext i
  rw [← vecMul_transpose, hsymm]
  rfl

/-- **The best predictor is the GLS mean plus predicted residuals**:
`d*ᵀμ̂ = bᵀμ̂ + (L K⁻¹)ⱼ (μ̂ - (bᵀμ̂) 1)`. -/
theorem blupWeight_dotProduct (hK : K.IsHermitian) (L : Matrix J J ℝ) (j : J) (x : J → ℝ) :
    blupWeight K L j ⬝ᵥ x
      = glsWeight K ⬝ᵥ x + (L * K⁻¹) j ⬝ᵥ (x - (glsWeight K ⬝ᵥ x) • 1) := by
  rw [mul_inv_row_eq hK, blupWeight_eq_residualWeight, residualWeight_dotProduct]

/-- Restricting the row to `z eⱼ` gives the blend:
`z μ̂ⱼ + (1 - z) μ̂ = μ̂ + z eⱼᵀ(μ̂ - μ̂ 1)`. -/
theorem blendWeight_eq_residualWeight (K : Matrix J J ℝ) (j : J) (z : ℝ) :
    blendWeight K j z = residualWeight K (z • Pi.single j 1) := by
  simp only [blendWeight, residualWeight, dotProduct_smul, one_dotProduct, smul_eq_mul,
    Finset.sum_pi_single', mem_univ, ite_true, mul_one]

/-! #### The gauge of the residual row

The residuals have `bᵀ(x - (bᵀx)1) = 0`, so a row `c` is fixed only up to adding `a·b`
(`residualWeight_eq_iff`). Each class has exactly one row with zero sum, `d - b` for the
weights `d`; it is the row of least `K`-norm, and `dᵀKd = s² + (d - b)ᵀK(d - b)`. For the blend
it is `z(eⱼ - b)`: the weight on cohort `j` beyond its GLS share. -/

/-- With `Σc = 0` the weights are `b + c`. -/
theorem residualWeight_of_sum_eq_zero (K : Matrix J J ℝ) {c : J → ℝ} (hc : ∑ i, c i = 0) :
    residualWeight K c = glsWeight K + c := by
  rw [residualWeight, one_dotProduct, hc, sub_zero, one_smul, add_comm]

/-- **The gauge**: two rows give the same weights iff they differ by a multiple of `b`. -/
theorem residualWeight_eq_iff [Nonempty J] (hK : K.PosDef) (c c' : J → ℝ) :
    residualWeight K c = residualWeight K c' ↔ ∃ a : ℝ, c - c' = a • glsWeight K := by
  constructor
  · intro h
    refine ⟨∑ i, c i - ∑ i, c' i, funext fun i => ?_⟩
    have := congrFun h i
    simp only [residualWeight, one_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · rintro ⟨a, ha⟩
    have hc : c = c' + a • glsWeight K := by rw [← ha]; abel
    have hs : ∑ i, c i = ∑ i, c' i + a := by
      simp only [hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        sum_glsWeight hK, mul_one]
    funext i
    simp only [residualWeight, one_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs]
    rw [hc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- For unbiased weights `d` (`Σd = 1`), the zero-sum row `d - b` gives back `d`. -/
theorem residualWeight_sub_glsWeight [Nonempty J] (hK : K.PosDef) {d : J → ℝ}
    (hd : ∑ i, d i = 1) : residualWeight K (d - glsWeight K) = d := by
  rw [residualWeight_of_sum_eq_zero K (by simp [sum_sub_distrib, hd, sum_glsWeight hK])]
  abel

/-- **Each class has exactly one zero-sum row.** -/
theorem existsUnique_sum_eq_zero_row [Nonempty J] (hK : K.PosDef) (c : J → ℝ) :
    ∃! c₀ : J → ℝ, ∑ i, c₀ i = 0 ∧ residualWeight K c₀ = residualWeight K c := by
  have hs : ∑ i, residualWeight K c i = 1 := by
    simp only [residualWeight, one_dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum, sum_glsWeight hK]
    ring
  refine ⟨residualWeight K c - glsWeight K, ⟨by simp [sum_sub_distrib, hs, sum_glsWeight hK],
    residualWeight_sub_glsWeight hK hs⟩, ?_⟩
  rintro c₀ ⟨h0, h⟩
  rw [← h, residualWeight_of_sum_eq_zero K h0]
  abel

/-- Adding `a·b` to a zero-sum row adds `a²s²` to its `K`-norm (`bᵀKc₀ = s²Σc₀ = 0`). -/
theorem quadForm_add_smul_glsWeight [Nonempty J] (hK : K.PosDef) {c₀ : J → ℝ}
    (h0 : ∑ i, c₀ i = 0) (a : ℝ) :
    (c₀ + a • glsWeight K) ⬝ᵥ (K *ᵥ (c₀ + a • glsWeight K))
      = c₀ ⬝ᵥ (K *ᵥ c₀) + a ^ 2 * (invTotal K)⁻¹ := by
  have hKb : ∀ x : J → ℝ, x ⬝ᵥ (K *ᵥ glsWeight K) = (∑ i, x i) * (invTotal K)⁻¹ := fun x => by
    rw [mulVec_glsWeight hK]; simp [dotProduct, ← sum_mul]
  have hsym := dotProduct_mulVec_comm_of_isHermitian hK.isHermitian (glsWeight K) c₀
  rw [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, add_dotProduct, add_dotProduct,
    smul_dotProduct, smul_dotProduct, hKb (glsWeight K), hsym, hKb c₀, h0, sum_glsWeight hK]
  simp only [smul_eq_mul]
  ring

/-- **The zero-sum row has the least `K`-norm** among all rows giving the same weights. -/
theorem quadForm_le_of_residualWeight_eq [Nonempty J] (hK : K.PosDef) {c₀ c : J → ℝ}
    (h0 : ∑ i, c₀ i = 0) (h : residualWeight K c = residualWeight K c₀) :
    c₀ ⬝ᵥ (K *ᵥ c₀) ≤ c ⬝ᵥ (K *ᵥ c) := by
  obtain ⟨a, ha⟩ := (residualWeight_eq_iff hK c c₀).mp h
  have hc : c = c₀ + a • glsWeight K := by rw [← ha]; abel
  rw [hc, quadForm_add_smul_glsWeight hK h0]
  have := (inv_pos.mpr (invTotal_pos hK)).le
  nlinarith [sq_nonneg a]

/-- **Pythagoras for unbiased weights**: `dᵀKd = s² + (d - b)ᵀK(d - b)`, the variance of the
GLS mean plus that of the zero-sum correction. -/
theorem quadForm_eq_invTotal_add [Nonempty J] (hK : K.PosDef) {d : J → ℝ}
    (hd : ∑ i, d i = 1) :
    d ⬝ᵥ (K *ᵥ d) = (invTotal K)⁻¹ + (d - glsWeight K) ⬝ᵥ (K *ᵥ (d - glsWeight K)) := by
  have h0 : ∑ i, (d - glsWeight K) i = 0 := by
    simp [sum_sub_distrib, hd, sum_glsWeight hK]
  have := quadForm_add_smul_glsWeight hK h0 1
  rw [one_smul, sub_add_cancel] at this
  rw [this]; ring

/-- The best predictor's zero-sum row is `d* - b`. -/
theorem residualWeight_blupWeight_sub (hK : K.PosDef) (L : Matrix J J ℝ) (j : J) :
    residualWeight K (blupWeight K L j - glsWeight K) = blupWeight K L j := by
  have : Nonempty J := ⟨j⟩
  exact residualWeight_sub_glsWeight hK (sum_blupWeight hK L j)

/-- The blend's zero-sum row is `z(eⱼ - b)`: its diagonal is `z(1 - bⱼ)`, the weight on cohort
`j` beyond its GLS share. -/
theorem blendWeight_sub_glsWeight (K : Matrix J J ℝ) (j : J) (z : ℝ) :
    blendWeight K j z - glsWeight K = z • (Pi.single j 1 - glsWeight K) := by
  funext i
  simp only [blendWeight, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- …and the best predictor in that restricted family is the blend with `bestZ`
(eq. (26)), whenever cohort `j` is not the whole portfolio (`b ≠ eⱼ`). -/
theorem blendWeight_bestZ_optimal (hK : K.PosDef) (L : Matrix J J ℝ) (j : J)
    (hb : glsWeight K ≠ Pi.single j 1) (z : ℝ) :
    predMse K (L j) (L j j) (blendWeight K j (levelMoments K L (K j j) j).bestZ)
      ≤ predMse K (L j) (L j j) (blendWeight K j z) := by
  have : Nonempty J := ⟨j⟩
  rw [linMse_blendWeight hK, linMse_blendWeight hK]
  refine BlendMoments.bestZ_optimal _ ?_ z
  rw [levelMoments_gap_eq hK, ← quadForm_single_sub_glsWeight hK]
  have := hK.dotProduct_mulVec_pos (x := Pi.single j 1 - glsWeight K)
    (sub_ne_zero.mpr (Ne.symm hb))
  simpa only [star_trivial] using this

/-- **Shrinking towards the best predictor**: for any unbiased weights `w`, moving the
fraction `θ` of the way to `d*` leaves the excess `(1 - θ)²(w - d*)ᵀK(w - d*)`. -/
theorem linMse_add_smul_blupWeight_sub (hK : K.PosDef) (L : Matrix J J ℝ) (j : J)
    {w : J → ℝ} (hw : ∑ i, w i = 1) (θ : ℝ) :
    predMse K (L j) (L j j) (w + θ • (blupWeight K L j - w)) = predMse K (L j) (L j j) (blupWeight K L j)
      + (1 - θ) ^ 2 * ((w - blupWeight K L j) ⬝ᵥ (K *ᵥ (w - blupWeight K L j))) := by
  have : Nonempty J := ⟨j⟩
  have hs : ∑ i, (w + θ • (blupWeight K L j - w)) i = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, sum_sub_distrib, hw, sum_blupWeight hK, sub_self, mul_zero, add_zero]
  have hd : w + θ • (blupWeight K L j - w) - blupWeight K L j
      = (1 - θ) • (w - blupWeight K L j) := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [predMse_eq_blupWeight_add hK L j _ hs, hd, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]

end Blup

/-! ### A wrong covariance model (Finding 19)

A fitted model computes its weights from a working `K̃`, `L̃` (e.g. ignoring the
correlation between cohorts). If the working model's error variances are within factors
`a ≤ A` of the true ones, the working best predictor loses at most the factor
`(a + A)²/(4aA)` of Kantorovich (Wielandt's inequality). The variances compared are those of
`Σᵢ dᵢμ̂ᵢ - tμⱼ` for all `d` and `t`. -/

section Misspec

/-- `Var(Σᵢ dᵢμ̂ᵢ - tμⱼ) = dᵀKd - 2t dᵀLⱼ + t²Lⱼⱼ`; `predMse K (Lⱼ) Lⱼⱼ` is the case `t = 1`. -/
def predForm (K L : Matrix J J ℝ) (j : J) (d : J → ℝ) (t : ℝ) : ℝ :=
  d ⬝ᵥ (K *ᵥ d) - 2 * t * (d ⬝ᵥ L j) + t ^ 2 * L j j

omit [DecidableEq J] in
lemma predForm_one (K L : Matrix J J ℝ) (j : J) (d : J → ℝ) :
    predForm K L j d 1 = predMse K (L j) (L j j) d := by
  simp [predForm, predMse]

omit [DecidableEq J] in
/-- Expanding `Var(Σᵢ (s xᵢ + u yᵢ)μ̂ᵢ - sμⱼ)` around `x`, for symmetric `K`. -/
lemma predForm_smul_add (hK : K.IsHermitian) (L : Matrix J J ℝ) (j : J) (x y : J → ℝ)
    (s u : ℝ) :
    predForm K L j (s • x + u • y) s = s ^ 2 * predForm K L j x 1
      + 2 * s * u * (y ⬝ᵥ (K *ᵥ x) - y ⬝ᵥ L j) + u ^ 2 * (y ⬝ᵥ (K *ᵥ y)) := by
  have hc := dotProduct_mulVec_comm_of_isHermitian hK x y
  simp only [predForm, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hc]
  ring

omit [DecidableEq J] in
/-- If `K x - Lⱼ` is a constant vector and `Σᵢ yᵢ = 0` then `yᵀ(K x - Lⱼ) = 0`. -/
lemma dotProduct_sub_eq_zero_of_const (L : Matrix J J ℝ) (j : J) {x : J → ℝ} {c : ℝ}
    (hx : ∀ i, (K *ᵥ x) i - L j i = c) {y : J → ℝ} (hy : ∑ i, y i = 0) :
    y ⬝ᵥ (K *ᵥ x) - y ⬝ᵥ L j = 0 := by
  have : ∑ i, y i * ((K *ᵥ x) i - L j i) = 0 := by simp only [hx, ← sum_mul, hy, zero_mul]
  rw [← this]
  simp only [dotProduct, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Wielandt's inequality for two directions, in the form needed here: if
`a Q̃ ≤ Q ≤ A Q̃` for `Q(s, u) = s²r + 2sup + u²p` and `Q̃(s, u) = s²R + u²P` (the
directions are orthogonal for `Q̃`, and the cross term of `Q` equals its `u²` term), then
`(A + a)² p ≤ (A - a)² r`. -/
lemma wielandt_aux {a A p r P R : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hlo : ∀ s u : ℝ, a * (s ^ 2 * R + u ^ 2 * P) ≤ s ^ 2 * r + 2 * s * u * p + u ^ 2 * p)
    (hhi : ∀ s u : ℝ, s ^ 2 * r + 2 * s * u * p + u ^ 2 * p ≤ A * (s ^ 2 * R + u ^ 2 * P)) :
    (A + a) ^ 2 * p ≤ (A - a) ^ 2 * r := by
  -- `a(S + X) ≤ aAQ̃ ≤ A(S - X)` with `X = 2sup`, `S = s²r + u²p`, so `(A + a)X ≤ (A - a)S`.
  have key : ∀ s u : ℝ, (A + a) * (2 * s * u * p) ≤ (A - a) * (s ^ 2 * r + u ^ 2 * p) :=
    fun s u => by nlinarith [mul_le_mul_of_nonneg_left (hhi s u) ha,
      mul_le_mul_of_nonneg_left (hlo s (-u)) hA]
  rcases lt_or_ge a A with h | h
  · -- `s = A - a`, `u = A + a`, then divide by `A - a > 0`.
    have := key (A - a) (A + a)
    nlinarith
  · -- `A ≤ a`: then `(A + a)X ≤ (A - a)S ≤ 0` for both signs of `u`, so `p = 0` or `A + a = 0`.
    have h1 := key 1 1
    nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg hA ha),
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg hr hp), mul_nonneg (add_nonneg hA ha) hp,
      mul_nonneg (sq_nonneg (A - a)) hr]

/-- **The best predictor of a wrong model** (Kantorovich bound): let the working `K̃`, `L̃`
satisfy `a·Var̃ ≤ Var ≤ A·Var̃` for every `Σᵢ dᵢμ̂ᵢ - tμⱼ` (`predForm`), and its variances
be nonnegative. Then the best linear unbiased predictor of the working model has mean
squared error at most `(a + A)²/(4aA)` times the smallest. -/
theorem linMse_blupWeight_working_le (hK : K.PosDef) {K' L' : Matrix J J ℝ} (hK' : K'.PosDef)
    (L : Matrix J J ℝ) (j : J) {a A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hlo : ∀ d t, a * predForm K' L' j d t ≤ predForm K L j d t)
    (hhi : ∀ d t, predForm K L j d t ≤ A * predForm K' L' j d t)
    (hQ : ∀ d t, 0 ≤ predForm K' L' j d t) :
    4 * a * A * predMse K (L j) (L j j) (blupWeight K' L' j)
      ≤ (A + a) ^ 2 * predMse K (L j) (L j j) (blupWeight K L j) := by
  have : Nonempty J := ⟨j⟩
  set e := blupWeight K' L' j
  set h := e - blupWeight K L j
  have he1 : ∑ i, e i = 1 := sum_blupWeight hK' L' j
  have hsum : ∑ i, h i = 0 := by
    simp [h, sum_sub_distrib, he1, sum_blupWeight hK]
  -- Pythagoras: `MSE(e) = MSE(d*) + hᵀKh`.
  have hpy := predMse_eq_blupWeight_add hK L j e (sum_blupWeight hK' L' j)
  -- The cross term of the true form is `hᵀKh`, that of the working form `0`.
  have hB : h ⬝ᵥ (K *ᵥ e) - h ⬝ᵥ L j = h ⬝ᵥ (K *ᵥ h) := by
    have h0 := dotProduct_sub_eq_zero_of_const L j (mulVec_blupWeight hK L j) hsum
    have he : e = blupWeight K L j + h := by simp [h]
    rw [he, mulVec_add, dotProduct_add] at *
    linarith
  have hB' : h ⬝ᵥ (K' *ᵥ e) - h ⬝ᵥ L' j = 0 :=
    dotProduct_sub_eq_zero_of_const L' j (mulVec_blupWeight hK' L' j) hsum
  have hp : 0 ≤ h ⬝ᵥ (K *ᵥ h) := by
    simpa using hK.posSemidef.dotProduct_mulVec_nonneg h
  have hr : 0 ≤ predMse K (L j) (L j j) e := by
    rw [← predForm_one]
    exact le_trans (mul_nonneg ha (hQ e 1)) (hlo e 1)
  have hW := wielandt_aux (p := h ⬝ᵥ (K *ᵥ h)) (r := predMse K (L j) (L j j) e)
    (P := h ⬝ᵥ (K' *ᵥ h)) (R := predMse K' (L' j) (L' j j) e) ha hA hp hr
    (fun s u => by
      have := hlo (s • e + u • h) s
      rw [predForm_smul_add hK.isHermitian, predForm_smul_add hK'.isHermitian, hB, hB'] at this
      simp only [predForm_one] at this
      linarith)
    (fun s u => by
      have := hhi (s • e + u • h) s
      rw [predForm_smul_add hK.isHermitian, predForm_smul_add hK'.isHermitian, hB, hB'] at this
      simp only [predForm_one] at this
      linarith)
  rw [hpy] at hW ⊢
  nlinarith

/-- With the true `L`, the working best predictor of a diagonal `K̃ = diag(τ² + vᵢ)` is the
blend with `z = τ²/(τ² + vⱼ)` and inverse-variance weights: the Bühlmann–Straub estimate
that ignores correlation. -/
theorem blupWeight_diag_eq_blendWeight {τ2 : ℝ} {v : J → ℝ} (hd : ∀ i, 0 < τ2 + v i) (j : J) :
    blupWeight (diagonal fun i => τ2 + v i) (τ2 • (1 : Matrix J J ℝ)) j
      = blendWeight (diagonal fun i => τ2 + v i) j (τ2 / (τ2 + v j)) := by
  have hK : (diagonal fun i => τ2 + v i).PosDef := by
    rw [posDef_diagonal_iff]; exact hd
  have := blendWeight_eq_blupWeight_of_equalCol (τ2 := τ2) hK j (c := 0)
    (fun i hij => by simp [diagonal_apply_ne _ hij]) (by simpa using (hd j).ne)
  simpa using this.symm

/-- `K = τ²I + V` is positive definite when `τ² > 0` and the noise correlation is at most
`δ < 1` (`|yᵀVy - Σᵢ vᵢyᵢ²| ≤ δ Σᵢ vᵢyᵢ²`): then `yᵀVy ≥ (1 - δ) Σᵢ vᵢyᵢ² ≥ 0`. -/
lemma posDef_smul_one_add_of_corr {τ2 δ : ℝ} {V : Matrix J J ℝ} (hτ : 0 < τ2)
    (hV : V.IsHermitian) (hv : ∀ i, 0 ≤ V i i) (hδ1 : δ < 1)
    (hδ : ∀ y : J → ℝ, |y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2| ≤ δ * ∑ i, V i i * y i ^ 2) :
    (τ2 • (1 : Matrix J J ℝ) + V).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · exact (isHermitian_one.smul (IsSelfAdjoint.all τ2)).add hV
  · have hxx : 0 < x ⬝ᵥ x := by
      simpa [dotProduct, ← sq] using
        (sum_pos_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mpr
          (by obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
              exact ⟨i, mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩)
    have hW0 : 0 ≤ ∑ i, V i i * x i ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _)
    have := hδ x
    have h2 := neg_abs_le (x ⬝ᵥ (V *ᵥ x) - ∑ i, V i i * x i ^ 2)
    simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    nlinarith

/-- For `K = τ²I + X` and `L = τ²I`: `Var(Σᵢ dᵢμ̂ᵢ - tμⱼ) = τ²(‖d‖² - 2t dⱼ + t²) + dᵀXd`. -/
lemma predForm_smul_one_add (τ2 : ℝ) (X : Matrix J J ℝ) (j : J) (d : J → ℝ) (t : ℝ) :
    predForm (τ2 • 1 + X) (τ2 • 1) j d t
      = τ2 * (d ⬝ᵥ d - 2 * t * d j + t ^ 2) + d ⬝ᵥ (X *ᵥ d) := by
  have hLj : d ⬝ᵥ (τ2 • (1 : Matrix J J ℝ)) j = τ2 * d j := by
    simp [dotProduct, Matrix.one_apply, mul_comm]
  simp only [predForm, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hLj, Matrix.smul_apply, Matrix.one_apply_eq, mul_one]
  ring

omit [DecidableEq J] in
lemma dotProduct_sub_two_mul_add_sq_nonneg (d : J → ℝ) (j : J) (t : ℝ) :
    0 ≤ d ⬝ᵥ d - 2 * t * d j + t ^ 2 := by
  have hdd : d j ^ 2 ≤ d ⬝ᵥ d := by
    simp only [dotProduct, ← sq]
    exact single_le_sum (f := fun i => d i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)
  nlinarith [sq_nonneg (d j - t)]

/-- **A working noise covariance within factors `a ≤ 1 ≤ A`**: let the true and working
covariances be `K = τ²I + V` and `K̃ = τ²I + Ṽ` with `L = τ²I`, and
`a·yᵀṼy ≤ yᵀVy ≤ A·yᵀṼy` for all `y`. Then the best predictor of the working model has
mean squared error at most `(A + a)²/(4aA)` times the smallest. -/
theorem linMse_noiseWorking_le {τ2 a A : ℝ} {V W : Matrix J J ℝ} (hτ : 0 < τ2)
    (hV : V.IsHermitian) (hW : W.PosSemidef) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hA1 : 1 ≤ A)
    (hlo : ∀ y : J → ℝ, a * (y ⬝ᵥ (W *ᵥ y)) ≤ y ⬝ᵥ (V *ᵥ y))
    (hhi : ∀ y : J → ℝ, y ⬝ᵥ (V *ᵥ y) ≤ A * (y ⬝ᵥ (W *ᵥ y))) (j : J) :
    4 * a * A * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + W) (τ2 • 1) j)
      ≤ (A + a) ^ 2 * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
          (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  have hW0 : ∀ y : J → ℝ, 0 ≤ y ⬝ᵥ (W *ᵥ y) := fun y => by
    simpa using hW.dotProduct_mulVec_nonneg y
  have hVpsd : V.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hV fun y => by
    simpa using (mul_nonneg ha (hW0 y)).trans (hlo y)
  have hI : (τ2 • (1 : Matrix J J ℝ)).PosDef := PosDef.one.smul hτ
  refine linMse_blupWeight_working_le (hI.add_posSemidef hVpsd) (hI.add_posSemidef hW) _ j ha
    (by linarith) (fun d t => ?_) (fun d t => ?_) (fun d t => ?_)
  · rw [predForm_smul_one_add, predForm_smul_one_add]
    have hT := dotProduct_sub_two_mul_add_sq_nonneg d j t
    nlinarith [hlo d, mul_le_mul_of_nonneg_right ha1 (mul_nonneg hτ.le hT)]
  · rw [predForm_smul_one_add, predForm_smul_one_add]
    have hT := dotProduct_sub_two_mul_add_sq_nonneg d j t
    nlinarith [hhi d, mul_le_mul_of_nonneg_right hA1 (mul_nonneg hτ.le hT)]
  · rw [predForm_smul_one_add]
    exact add_nonneg (mul_nonneg hτ.le (dotProduct_sub_two_mul_add_sq_nonneg d j t)) (hW0 d)

omit [DecidableEq J] in
/-- `yᵀ(shrinkOffDiag θ V)y = Σᵢ vᵢyᵢ² + θ(yᵀVy - Σᵢ vᵢyᵢ²)`. -/
lemma dotProduct_shrinkOffDiag_mulVec [DecidableEq J] (θ : ℝ) (V : Matrix J J ℝ) (y : J → ℝ) :
    y ⬝ᵥ (shrinkOffDiag θ V *ᵥ y)
      = ∑ i, V i i * y i ^ 2 + θ * (y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2) := by
  have hd : y ⬝ᵥ (diagonal V.diag *ᵥ y) = ∑ i, V i i * y i ^ 2 := by
    simp only [mulVec_diagonal, dotProduct, Matrix.diag_apply]
    exact sum_congr rfl fun i _ => by ring
  rw [shrinkOffDiag_eq, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, hd, smul_eq_mul, smul_eq_mul]
  ring

/-- **The price of damping correlation**: let the noise correlation lie between `-δ₋` and
`δ₊` (`-δ₋ Σᵢ vᵢyᵢ² ≤ yᵀVy - Σᵢ vᵢyᵢ² ≤ δ₊ Σᵢ vᵢyᵢ²`, `δ₋ < 1`), and the working model
multiply the noise covariances off the diagonal by `θ ∈ [0, 1]` (`shrinkOffDiag`). Its best
predictor has mean squared error at most `(A + a)²/(4aA)` times the smallest, with
`a = (1 - δ₋)/(1 - θδ₋)` and `A = (1 + δ₊)/(1 + θδ₊)`. `θ = 0` ignores the correlation,
`θ = 1` is the true model. -/
theorem linMse_damped_le {τ2 θ δm δp : ℝ} {V : Matrix J J ℝ} (hτ : 0 < τ2)
    (hV : V.IsHermitian) (hv : ∀ i, 0 ≤ V i i) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hm0 : 0 ≤ δm)
    (hm1 : δm < 1) (hp0 : 0 ≤ δp)
    (hδ : ∀ y : J → ℝ, -δm * ∑ i, V i i * y i ^ 2 ≤ y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ∧
      y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ≤ δp * ∑ i, V i i * y i ^ 2) (j : J) :
    4 * ((1 - δm) * (1 + δp) * (1 - θ * δm) * (1 + θ * δp))
        * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + shrinkOffDiag θ V) (τ2 • 1) j)
      ≤ ((1 + δp) * (1 - θ * δm) + (1 - δm) * (1 + θ * δp)) ^ 2
        * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  have hS0 : ∀ y : J → ℝ, 0 ≤ ∑ i, V i i * y i ^ 2 :=
    fun y => sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _)
  have hm : 0 < 1 - θ * δm := by nlinarith
  have hp : 0 < 1 + θ * δp := by positivity
  have hm' : 0 < 1 - δm := by linarith
  have hVt : (shrinkOffDiag θ V).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
    · rw [shrinkOffDiag_eq]
      exact (hV.smul (IsSelfAdjoint.all θ)).add
        (isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _) |>.smul
          (IsSelfAdjoint.all _))
    · simp only [star_trivial]
      rw [dotProduct_shrinkOffDiag_mulVec]
      nlinarith [(hδ y).1, hS0 y]
  have key := linMse_noiseWorking_le (a := (1 - δm) / (1 - θ * δm))
    (A := (1 + δp) / (1 + θ * δp)) hτ hV hVt (by positivity)
    (by rw [div_le_one hm]; nlinarith) (by rw [le_div_iff₀ hp]; nlinarith)
    (fun y => by
      rw [dotProduct_shrinkOffDiag_mulVec, div_mul_eq_mul_div, div_le_iff₀ hm]
      nlinarith [(hδ y).1, hS0 y, mul_nonneg (sub_nonneg.mpr hθ1)
        (show 0 ≤ y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 + δm * ∑ i, V i i * y i ^ 2 by
          linarith [(hδ y).1])])
    (fun y => by
      rw [dotProduct_shrinkOffDiag_mulVec, div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith [(hδ y).2, hS0 y, mul_nonneg (sub_nonneg.mpr hθ1)
        (show 0 ≤ δp * ∑ i, V i i * y i ^ 2 - (y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2) by
          linarith [(hδ y).2])]) j
  have e1 : 4 * ((1 - δm) * (1 + δp) * (1 - θ * δm) * (1 + θ * δp))
      = (4 * ((1 - δm) / (1 - θ * δm)) * ((1 + δp) / (1 + θ * δp)))
        * ((1 - θ * δm) * (1 + θ * δp)) ^ 2 := by
    field_simp
  have e2 : ((1 + δp) * (1 - θ * δm) + (1 - δm) * (1 + θ * δp)) ^ 2
      = ((1 + δp) / (1 + θ * δp) + (1 - δm) / (1 - θ * δm)) ^ 2
        * ((1 - θ * δm) * (1 + θ * δp)) ^ 2 := by
    field_simp
  rw [e1, e2, mul_right_comm, mul_right_comm _ (((1 - θ * δm) * (1 + θ * δp)) ^ 2)]
  exact mul_le_mul_of_nonneg_right key (sq_nonneg _)

omit [Fintype J] [DecidableEq J] in
/-- Damping all noise covariances to zero leaves the diagonal working covariance
`τ²I + shrinkOffDiag 0 V = diag(τ² + vᵢ)`. -/
lemma smul_one_add_shrinkOffDiag_zero [DecidableEq J] (τ2 : ℝ) (V : Matrix J J ℝ) :
    τ2 • (1 : Matrix J J ℝ) + shrinkOffDiag 0 V = diagonal fun i => τ2 + V i i := by
  ext i k
  by_cases h : i = k
  · subst h; simp [shrinkOffDiag]
  · simp [shrinkOffDiag, h, Matrix.one_apply_ne h]

/-- **The price of ignoring correlation, two-sided**: if the noise correlation lies between
`-δ₋` and `δ₊` (`δ₋ < 1`), the estimate that ignores it (`K̃ = diag(τ² + vᵢ)`) has mean
squared error at most `(2 + δ₊ - δ₋)²/(4(1 - δ₋)(1 + δ₊))` times the smallest: `δ₋` and
`δ₊` are `1` minus the smallest and the largest eigenvalue minus `1` of the noise
correlation matrix. -/
theorem linMse_ignoreCorr_le_two_sided {τ2 δm δp : ℝ} {V : Matrix J J ℝ} (hτ : 0 < τ2)
    (hV : V.IsHermitian) (hv : ∀ i, 0 ≤ V i i) (hm0 : 0 ≤ δm) (hm1 : δm < 1) (hp0 : 0 ≤ δp)
    (hδ : ∀ y : J → ℝ, -δm * ∑ i, V i i * y i ^ 2 ≤ y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ∧
      y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ≤ δp * ∑ i, V i i * y i ^ 2) (j : J) :
    4 * ((1 - δm) * (1 + δp)) * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
        (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j)
      ≤ (2 + δp - δm) ^ 2
        * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  have := linMse_damped_le hτ hV hv le_rfl zero_le_one hm0 hm1 hp0 hδ j
  rw [smul_one_add_shrinkOffDiag_zero] at this
  convert this using 2 <;> ring


/-- **The price of ignoring correlation**: let the cohort estimates have covariance
`K = τ²I + V` and the levels `L = τ²I`, with noise variances `vᵢ = Vᵢᵢ`. If the noise
correlation is at most `δ < 1` in the sense `|yᵀVy - Σᵢ vᵢyᵢ²| ≤ δ Σᵢ vᵢyᵢ²` (`δ` is the
spectral norm of the noise correlation matrix minus `I`), then the estimate that ignores the
correlation (`K̃ = diag(τ² + vᵢ)`, `blupWeight_diag_eq_blendWeight`) has mean squared error
at most `1/(1 - δ²)` times the smallest. -/
theorem linMse_ignoreCorr_le {τ2 δ : ℝ} {V : Matrix J J ℝ} (hτ : 0 < τ2) (hV : V.IsHermitian)
    (hv : ∀ i, 0 ≤ V i i) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hδ : ∀ y : J → ℝ, |y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2| ≤ δ * ∑ i, V i i * y i ^ 2)
    (j : J) :
    (1 - δ ^ 2) * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
        (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j)
      ≤ predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  have := linMse_ignoreCorr_le_two_sided hτ hV hv hδ0 hδ1 hδ0
    (fun y => (abs_le.mp (hδ y)).imp (fun h => by linarith) id) j
  nlinarith

/-- **The stated mean squared error under a working noise covariance** (Stein 1999, §3.2,
eq. (4)): with `K = τ²I + V`, `K̃ = τ²I + Ṽ`, `L = τ²I` and `a·yᵀṼy ≤ yᵀVy ≤ A·yᵀṼy`
(`a ≤ 1 ≤ A`), any weights `d` have true mean squared error between `a` and `A` times the
one the working model states. -/
theorem linMse_noiseWorking_stated {τ2 a A : ℝ} {V W : Matrix J J ℝ} (hτ : 0 ≤ τ2)
    (ha1 : a ≤ 1) (hA1 : 1 ≤ A) (hW : ∀ y : J → ℝ, 0 ≤ y ⬝ᵥ (W *ᵥ y))
    (hlo : ∀ y : J → ℝ, a * (y ⬝ᵥ (W *ᵥ y)) ≤ y ⬝ᵥ (V *ᵥ y))
    (hhi : ∀ y : J → ℝ, y ⬝ᵥ (V *ᵥ y) ≤ A * (y ⬝ᵥ (W *ᵥ y))) (j : J) (d : J → ℝ) :
    a * predMse (τ2 • 1 + W) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) d ≤ predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) d ∧
      predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) d ≤ A * predMse (τ2 • 1 + W) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) d := by
  simp only [← predForm_one, predForm_smul_one_add]
  have hT := mul_nonneg hτ (dotProduct_sub_two_mul_add_sq_nonneg d j 1)
  constructor
  · nlinarith [hlo d, mul_le_mul_of_nonneg_right ha1 hT]
  · nlinarith [hhi d, mul_le_mul_of_nonneg_right hA1 hT]

/-- **Bühlmann–Straub misstates its own mean squared error to first order**: if the noise
correlation lies between `-δ₋` and `δ₊`, the estimate that ignores it
(`K̃ = diag(τ² + vᵢ)`) has true mean squared error between `1 - δ₋` and `1 + δ₊` times the
one it states, while its efficiency loss is only second order
(`linMse_ignoreCorr_le_two_sided`). -/
theorem linMse_ignoreCorr_stated_two_sided {τ2 δm δp : ℝ} {V : Matrix J J ℝ} (hτ : 0 ≤ τ2)
    (hv : ∀ i, 0 ≤ V i i) (hm0 : 0 ≤ δm) (hp0 : 0 ≤ δp)
    (hδ : ∀ y : J → ℝ, -δm * ∑ i, V i i * y i ^ 2 ≤ y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ∧
      y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ≤ δp * ∑ i, V i i * y i ^ 2) (j : J) :
    (1 - δm) * predMse (diagonal fun i => τ2 + V i i) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
        (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j)
      ≤ predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j) ∧
    predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j)
      ≤ (1 + δp) * predMse (diagonal fun i => τ2 + V i i) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
        (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j) := by
  have hS := dotProduct_shrinkOffDiag_mulVec 0 V
  simp only [zero_mul, add_zero] at hS
  rw [← smul_one_add_shrinkOffDiag_zero]
  exact linMse_noiseWorking_stated hτ (by linarith) (by linarith)
    (fun y => by rw [hS]; exact sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg _))
    (fun y => by rw [hS]; linarith [(hδ y).1]) (fun y => by rw [hS]; linarith [(hδ y).2]) j _

/-- **Bühlmann–Straub misstates its own mean squared error by up to `1 ± δ`** (Stein 1999,
§3.2, eq. (4)): under the hypotheses of `linMse_ignoreCorr_le`, the true mean squared error of
the estimate that ignores correlation differs from the one it states by at most `δ` times the
stated one: first order in `δ`, while the efficiency loss `1/(1 - δ²)` is second order. -/
theorem linMse_ignoreCorr_stated {τ2 δ : ℝ} {V : Matrix J J ℝ} (hτ : 0 ≤ τ2)
    (hv : ∀ i, 0 ≤ V i i) (hδ0 : 0 ≤ δ)
    (hδ : ∀ y : J → ℝ, |y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2| ≤ δ * ∑ i, V i i * y i ^ 2)
    (j : J) :
    |predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j)
        - predMse (diagonal fun i => τ2 + V i i) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
          (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j)|
      ≤ δ * predMse (diagonal fun i => τ2 + V i i) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
          (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j) := by
  have h := linMse_ignoreCorr_stated_two_sided hτ hv hδ0 hδ0
    (fun y => (abs_le.mp (hδ y)).imp (fun h => by linarith) id) j
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

omit [DecidableEq J] in
/-- If every off-diagonal noise correlation is at most `r` (`Vᵢₖ² ≤ r² vᵢvₖ`), the bound of
`linMse_ignoreCorr_le` holds with `δ = (J - 1)r`: by AM–GM,
`2|yᵢVᵢₖyₖ| ≤ r(vᵢyᵢ² + vₖyₖ²)` for each pair. -/
lemma corrBound_of_offDiag {V : Matrix J J ℝ} (hv : ∀ i, 0 ≤ V i i) {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ i k, i ≠ k → V i k ^ 2 ≤ r ^ 2 * V i i * V k k) (y : J → ℝ) :
    |y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2|
      ≤ ((Fintype.card J : ℝ) - 1) * r * ∑ i, V i i * y i ^ 2 := by
  classical
  set f : J → ℝ := fun i => V i i * y i ^ 2
  -- The off-diagonal part of `yᵀVy`.
  have hoff : y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2
      = ∑ i, ∑ k, if i = k then 0 else y i * V i k * y k := by
    have h0 : ∀ i k, (if i = k then (0 : ℝ) else y i * V i k * y k)
        = y i * V i k * y k - if i = k then y i * V i k * y k else 0 := fun i k => by
      split_ifs <;> ring
    simp_rw [h0]
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, dotProduct, mulVec, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
    · exact sum_congr rfl fun i _ => by ring
  -- Each pair: `|yᵢVᵢₖyₖ| ≤ (r/2)(fᵢ + fₖ)`.
  have hpair : ∀ i k, |if i = k then 0 else y i * V i k * y k|
      ≤ if i = k then 0 else r / 2 * (f i + f k) := fun i k => by
    split_ifs with h
    · simp
    · have h1 := hV i k h
      have hfi : 0 ≤ f i := mul_nonneg (hv i) (sq_nonneg _)
      have hfk : 0 ≤ f k := mul_nonneg (hv k) (sq_nonneg _)
      have hsq : (y i * V i k * y k) ^ 2 ≤ (r / 2 * (f i + f k)) ^ 2 := by
        have : (y i * V i k * y k) ^ 2 ≤ r ^ 2 * f i * f k := by
          simp only [f]
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (y i)) (sq_nonneg (y k)))
          nlinarith
        nlinarith [sq_nonneg (f i - f k), mul_nonneg hr hr]
      have hB : 0 ≤ r / 2 * (f i + f k) := by positivity
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  -- Summing: `Σᵢ Σₖ≠ᵢ (r/2)(fᵢ + fₖ) = r(J - 1) Σ f`.
  have hsum : ∑ i, ∑ k, (if i = k then 0 else r / 2 * (f i + f k))
      = ((Fintype.card J : ℝ) - 1) * r * ∑ i, f i := by
    have : ∀ i k, (if i = k then 0 else r / 2 * (f i + f k))
        = r / 2 * (f i + f k) - if i = k then r / 2 * (f i + f k) else 0 := fun i k => by
      split_ifs <;> ring
    simp_rw [this]
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, mul_add, sum_add_distrib,
      sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    ring
  rw [hoff]
  calc |∑ i, ∑ k, if i = k then 0 else y i * V i k * y k|
      ≤ ∑ i, |∑ k, if i = k then 0 else y i * V i k * y k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ k, |if i = k then 0 else y i * V i k * y k| :=
        sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ k, (if i = k then 0 else r / 2 * (f i + f k)) :=
        sum_le_sum fun i _ => sum_le_sum fun k _ => hpair i k
    _ = ((Fintype.card J : ℝ) - 1) * r * ∑ i, V i i * y i ^ 2 := hsum

/-- **The price of ignoring correlations of at most `r`**: if every noise correlation is at
most `r` in absolute value (`Vᵢₖ² ≤ r² vᵢvₖ`) and `(J - 1)r < 1`, the estimate that ignores
correlation has mean squared error at most `1/(1 - (J - 1)²r²)` times the smallest. For two
cohorts: at most `1/(1 - ρ²)`. -/
theorem linMse_ignoreCorr_le_of_offDiag {τ2 r : ℝ} {V : Matrix J J ℝ} (hτ : 0 < τ2)
    (hV : V.IsHermitian) (hv : ∀ i, 0 ≤ V i i) (hr : 0 ≤ r)
    (hρ : ∀ i k, i ≠ k → V i k ^ 2 ≤ r ^ 2 * V i i * V k k)
    (hJ : ((Fintype.card J : ℝ) - 1) * r < 1) (j : J) :
    (1 - (((Fintype.card J : ℝ) - 1) * r) ^ 2) * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
        (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j)
      ≤ predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  have hJ1 : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  exact linMse_ignoreCorr_le hτ hV hv (mul_nonneg (by linarith) hr) hJ
    (corrBound_of_offDiag hv hr hρ) j

/-- Thm 4.8(c) of the article: **for two cohorts** with noise correlation at most `r < 1` in
absolute value (`V₀₁² ≤ r² v₀ v₁`), the estimate that ignores the correlation has mean squared
error at most `1/(1 - r²)` times the smallest (`(J - 1)r = r` for `J = 2`). -/
theorem linMse_ignoreCorr_le_two_cohorts (hJ : Fintype.card J = 2) {τ2 r : ℝ} {V : Matrix J J ℝ}
    (hτ : 0 < τ2) (hV : V.IsHermitian) (hv : ∀ i, 0 ≤ V i i) (hr : 0 ≤ r) (hr1 : r < 1)
    (hρ : ∀ i k, i ≠ k → V i k ^ 2 ≤ r ^ 2 * V i i * V k k) (j : J) :
    (1 - r ^ 2) * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
        (blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j)
      ≤ predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  have h := linMse_ignoreCorr_le_of_offDiag hτ hV hv hr hρ (by rw [hJ]; norm_num; exact hr1) j
  rw [hJ, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at h
  exact h

/-- An equicorrelated noise covariance, `Vᵢᵢ = vᵢ` and `Vᵢₖ = r√(vᵢvₖ)` (`i ≠ k`), has
`yᵀVy - Σᵢ vᵢyᵢ² = r((Σᵢ √vᵢ yᵢ)² - Σᵢ vᵢyᵢ²)`: correlation between `-r` and `(J - 1)r`. -/
lemma equicorr_bounds {v : J → ℝ} (hv : ∀ i, 0 ≤ v i) {r : ℝ} (hr : 0 ≤ r) (y : J → ℝ) :
    -r * ∑ i, (of fun i k => if i = k then v i else r * √(v i * v k) : Matrix J J ℝ) i i
        * y i ^ 2
      ≤ y ⬝ᵥ ((of fun i k => if i = k then v i else r * √(v i * v k)) *ᵥ y)
        - ∑ i, (of fun i k => if i = k then v i else r * √(v i * v k) : Matrix J J ℝ) i i
          * y i ^ 2 ∧
    y ⬝ᵥ ((of fun i k => if i = k then v i else r * √(v i * v k)) *ᵥ y)
        - ∑ i, (of fun i k => if i = k then v i else r * √(v i * v k) : Matrix J J ℝ) i i
          * y i ^ 2
      ≤ ((Fintype.card J : ℝ) - 1) * r
        * ∑ i, (of fun i k => if i = k then v i else r * √(v i * v k) : Matrix J J ℝ) i i
          * y i ^ 2 := by
  set s : J → ℝ := fun i => √(v i)
  have hs : ∀ i, s i ^ 2 = v i := fun i => Real.sq_sqrt (hv i)
  have hdiag : ∀ i, (of fun i k => if i = k then v i else r * √(v i * v k) : Matrix J J ℝ) i i
      = v i := fun i => by simp
  simp only [hdiag]
  set S := ∑ i, v i * y i ^ 2
  have hentry : ∀ i k, (if i = k then v i else r * √(v i * v k))
      = r * (s i * s k) + if i = k then (1 - r) * v i else 0 := fun i k => by
    by_cases h : i = k
    · subst h; simp only [ite_true, s]; rw [← sq, hs]; ring
    · simp only [h, ite_false, s, Real.sqrt_mul (hv i)]; ring
  have hq : y ⬝ᵥ ((of fun i k => if i = k then v i else r * √(v i * v k)) *ᵥ y)
      = r * (∑ i, s i * y i) ^ 2 + (1 - r) * S := by
    simp only [dotProduct, mulVec, of_apply, hentry]
    calc ∑ x, y x * ∑ i, (r * (s x * s i) + if x = i then (1 - r) * v x else 0) * y i
        = ∑ x, (r * (s x * y x) * ∑ i, s i * y i + (1 - r) * (v x * y x ^ 2)) :=
          sum_congr rfl fun x _ => by
            simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ,
              ite_true, mul_add, mul_sum]
            congr 1
            · exact sum_congr rfl fun i _ => by ring
            · ring
      _ = r * (∑ i, s i * y i) ^ 2 + (1 - r) * S := by
          simp only [sum_add_distrib, ← sum_mul, ← mul_sum, S, sq]; ring
  have hS : ∑ i, (s i * y i) ^ 2 = S := sum_congr rfl fun i _ => by rw [mul_pow, hs]
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => s i * y i)
  rw [hS, card_univ] at hcs
  rw [hq]
  constructor
  · nlinarith [mul_nonneg hr (sq_nonneg (∑ i, s i * y i))]
  · nlinarith [mul_le_mul_of_nonneg_left hcs hr]

/-- **The price of damping equal correlations**: if all noise correlations equal `r ∈ [0, 1)`
(`Vᵢₖ = r√(vᵢvₖ)`) and the working model multiplies them by `θ ∈ [0, 1]`, its best predictor
has mean squared error at most `(A + a)²/(4aA)` times the smallest, with
`a = (1 - r)/(1 - θr)` and `A = (1 + (J - 1)r)/(1 + θ(J - 1)r)`. -/
theorem linMse_damped_equicorr_le {τ2 θ r : ℝ} {v : J → ℝ} (hτ : 0 < τ2) (hv : ∀ i, 0 ≤ v i)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (j : J) :
    let V : Matrix J J ℝ := of fun i k => if i = k then v i else r * √(v i * v k)
    let ρ := ((Fintype.card J : ℝ) - 1) * r
    4 * ((1 - r) * (1 + ρ) * (1 - θ * r) * (1 + θ * ρ))
        * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + shrinkOffDiag θ V) (τ2 • 1) j)
      ≤ ((1 + ρ) * (1 - θ * r) + (1 - r) * (1 + θ * ρ)) ^ 2
        * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  intro V ρ
  have hJ1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have hV : V.IsHermitian := by
    ext i k
    simp only [V, conjTranspose_apply, of_apply, star_trivial]
    by_cases h : i = k
    · subst h; rfl
    · simp [h, Ne.symm h, mul_comm (v i)]
  exact linMse_damped_le hτ hV (fun i => by simpa [V] using hv i) hθ0 hθ1 hr0 hr1
    (mul_nonneg (by linarith) hr0) (equicorr_bounds hv hr0) j

/-- **The price of ignoring equal correlations**: if all noise correlations equal
`r ∈ [0, 1)`, the estimate that ignores them has mean squared error at most
`(2 + (J - 2)r)²/(4(1 - r)(1 + (J - 1)r))` times the smallest, and this is sharp (as
`τ² → 0`). Two cohorts: `1/(1 - r²)`; three cohorts and `r = 0.5`: `1.5625`. -/
theorem linMse_ignoreCorr_equicorr_le {τ2 r : ℝ} {v : J → ℝ} (hτ : 0 < τ2)
    (hv : ∀ i, 0 ≤ v i) (hr0 : 0 ≤ r) (hr1 : r < 1) (j : J) :
    let V : Matrix J J ℝ := of fun i k => if i = k then v i else r * √(v i * v k)
    4 * ((1 - r) * (1 + ((Fintype.card J : ℝ) - 1) * r))
        * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (diagonal fun i => τ2 + v i) (τ2 • 1) j)
      ≤ (2 + ((Fintype.card J : ℝ) - 2) * r) ^ 2
        * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  intro V
  have h := linMse_damped_equicorr_le hτ hv le_rfl zero_le_one hr0 hr1 j
  have h0 : τ2 • (1 : Matrix J J ℝ) + shrinkOffDiag 0 V = diagonal fun i => τ2 + v i := by
    ext i k
    by_cases h : i = k
    · subst h; simp [V, shrinkOffDiag]
    · simp [V, shrinkOffDiag, h, Matrix.one_apply_ne h]
  simp only at h
  rw [h0] at h
  convert h using 2 <;> ring

/-- **A bound for the best blend** (book, open question on the price of the blend): let the noise
covariance `V` lie between `a ≤ 1` and `A ≥ 1` times its diagonal (`a`, `A`: the smallest and the
largest eigenvalue of the noise correlation matrix). Then the blend of cohort `j`'s mean with the best
estimate of `μ` (GLS weights under the true `K = τ²I + V`), with the factor `zⱼ = τ²/(τ² + vⱼ)`, has
`a·MSE ≤ (1 + A)·MSE(best rule)`. The best factor (`blendWeight_bestZ_optimal`) does no worse, so the
best blend has at most `(1 + A)/a` times the smallest error. Not sharp. -/
theorem linMse_blend_gls_le {τ2 a A : ℝ} {V : Matrix J J ℝ} (hτ : 0 < τ2) (hV : V.IsHermitian)
    (hv : ∀ i, 0 ≤ V i i) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hA1 : 1 ≤ A)
    (hlo : ∀ y : J → ℝ, a * ∑ i, V i i * y i ^ 2 ≤ y ⬝ᵥ (V *ᵥ y))
    (hhi : ∀ y : J → ℝ, y ⬝ᵥ (V *ᵥ y) ≤ A * ∑ i, V i i * y i ^ 2) (j : J) :
    a * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
        (blendWeight (τ2 • 1 + V) j (τ2 / (τ2 + V j j)))
      ≤ (1 + A) * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
          (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  have : Nonempty J := ⟨j⟩
  have hA0 : 0 < A := one_pos.trans_le hA1
  have hd : ∀ i, 0 < τ2 + V i i := fun i => add_pos_of_pos_of_nonneg hτ (hv i)
  have hVpsd : V.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hV fun y => by
    simpa using (mul_nonneg ha (sum_nonneg fun i _ => mul_nonneg (hv i) (sq_nonneg (y i)))).trans
      (hlo y)
  set K := τ2 • (1 : Matrix J J ℝ) + V with hKdef
  have hK : K.PosDef := (PosDef.one.smul hτ).add_posSemidef hVpsd
  set z := fun i => τ2 / (τ2 + V i i) with hz
  set S := ∑ i, z i with hS
  have hz0 : ∀ i, 0 < z i := fun i => div_pos hτ (hd i)
  have hS0 : 0 < S := sum_pos (fun i _ => hz0 i) univ_nonempty
  -- The two parts of the error: own data and level, and the collective estimate.
  set x : J → ℝ := z j • Pi.single j 1 with hx
  set y : J → ℝ := (1 - z j) • glsWeight K with hy
  have hw : blendWeight K j (z j) = (1 : ℝ) • x + (1 : ℝ) • y := by
    rw [one_smul, one_smul, blendWeight]
  -- `Var(A x - y) ≥ 0`.
  have hpos : 0 ≤ predForm K (τ2 • 1) j (A • x + (-1 : ℝ) • y) A := by
    rw [hKdef, predForm_smul_one_add]
    exact add_nonneg (mul_nonneg hτ.le (dotProduct_sub_two_mul_add_sq_nonneg _ j A))
      (by simpa using hVpsd.dotProduct_mulVec_nonneg (A • x + (-1 : ℝ) • y))
  have h1 := predForm_smul_add hK.isHermitian (τ2 • 1) j x y 1 1
  rw [← hw, predForm_one] at h1
  rw [predForm_smul_add hK.isHermitian] at hpos
  -- The first part has mean square `τ²(1 - zⱼ)`.
  have hX : predForm K (τ2 • 1) j x 1 = τ2 * (1 - z j) := by
    have hxx : x ⬝ᵥ x = z j ^ 2 := by
      simp [hx, dotProduct_smul, sq]
    have hxj : x j = z j := by simp [hx]
    have hxV : x ⬝ᵥ (V *ᵥ x) = z j ^ 2 * V j j := by
      simp [hx, mulVec_smul, smul_dotProduct, dotProduct_smul, sq, mul_assoc]
    rw [hKdef, predForm_smul_one_add, hxx, hxj, hxV]
    have := (hd j).ne'
    simp only [hz]
    field_simp
    ring
  -- The collective estimate is at least as good as the one of Bühlmann and Straub.
  have hY : y ⬝ᵥ (K *ᵥ y) ≤ (1 - z j) ^ 2 * (A * (τ2 / S)) := by
    set c : J → ℝ := fun i => z i / S with hc
    have hc1 : ∑ i, c i = 1 := by
      simp only [hc, ← sum_div]
      exact div_self hS0.ne'
    have hq : ∀ w : J → ℝ, predMse K 0 0 w = w ⬝ᵥ (K *ᵥ w) := fun w => by simp [predMse]
    have hbc := (predMse_glsWeight hK).1 c hc1
    rw [hq, hq] at hbc
    have hcc : τ2 * (c ⬝ᵥ c) + ∑ i, V i i * c i ^ 2 = τ2 / S := by
      have e : ∀ i, τ2 * (c i * c i) + V i i * c i ^ 2 = τ2 / S ^ 2 * z i := fun i => by
        have := (hd i).ne'
        simp only [hc, hz]
        field_simp
      rw [dotProduct, mul_sum, ← sum_add_distrib]
      simp only [e, ← mul_sum, ← hS]
      field_simp
    have hcK : c ⬝ᵥ (K *ᵥ c) ≤ A * (τ2 / S) := by
      have h0 : 0 ≤ τ2 * (c ⬝ᵥ c) :=
        mul_nonneg hτ.le (sum_nonneg fun i _ => mul_self_nonneg (c i))
      have e : c ⬝ᵥ (K *ᵥ c) = τ2 * (c ⬝ᵥ c) + c ⬝ᵥ (V *ᵥ c) := by
        simp [hKdef, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
      rw [e, ← hcc]
      nlinarith [hhi c, mul_le_mul_of_nonneg_right hA1 h0]
    have e : y ⬝ᵥ (K *ᵥ y) = (1 - z j) ^ 2 * (glsWeight K ⬝ᵥ (K *ᵥ glsWeight K)) := by
      simp only [hy, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hbc.trans hcK) (sq_nonneg _)
  -- So the blend is at most `1 + A` times the error Bühlmann and Straub state.
  set B := τ2 * (1 - z j) + τ2 * (1 - z j) ^ 2 / S with hB
  have hw_le : predMse K ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j)
      (blendWeight K j (z j)) ≤ (1 + A) * B := by
    have hz1 : z j ≤ 1 := (div_le_one (hd j)).2 (le_add_of_nonneg_right (hv j))
    have hX0 : 0 ≤ τ2 * (1 - z j) := mul_nonneg hτ.le (sub_nonneg.2 hz1)
    have hC : 2 * (y ⬝ᵥ (K *ᵥ x) - y ⬝ᵥ (τ2 • (1 : Matrix J J ℝ)) j)
        ≤ A * (τ2 * (1 - z j)) + (y ⬝ᵥ (K *ᵥ y)) / A := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hA0]
      rw [hX] at hpos
      nlinarith
    have hYA : (y ⬝ᵥ (K *ᵥ y)) / A ≤ τ2 * (1 - z j) ^ 2 / S := by
      rw [div_le_iff₀ hA0]
      refine hY.trans_eq ?_
      ring
    have hY' : y ⬝ᵥ (K *ᵥ y) ≤ A * (τ2 * (1 - z j) ^ 2 / S) := hY.trans_eq (by ring)
    rw [h1, hX, hB]
    nlinarith
  -- The best rule has at least `a` times that error.
  have haB : a * B ≤ predMse K ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j)
      (blupWeight K (τ2 • 1) j) := by
    set d := blupWeight K (τ2 • (1 : Matrix J J ℝ)) j
    have hBS := (predMse_blend_diag (v := fun i => V i i) hτ.ne' hd j).1 d (sum_blupWeight hK _ j)
    rw [(predMse_blend_diag (v := fun i => V i i) hτ.ne' hd j).2] at hBS
    have hL : (τ2 • (1 : Matrix J J ℝ)) j = τ2 • Pi.single j 1 := by
      funext i
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    have hLj : (τ2 • (1 : Matrix J J ℝ)) j j = τ2 := by simp
    rw [← hL] at hBS
    refine (mul_le_mul_of_nonneg_left hBS ha).trans ?_
    have hD : (diagonal fun i => τ2 + V i i) = τ2 • (1 : Matrix J J ℝ) + diagonal V.diag := by
      ext i k
      by_cases h : i = k
      · subst h; simp
      · simp [h]
    have hdd : d ⬝ᵥ (diagonal V.diag *ᵥ d) = ∑ i, V i i * d i ^ 2 := by
      simp only [dotProduct, mulVec_diagonal, diag_apply]
      exact sum_congr rfl fun i _ => by ring
    conv_lhs => arg 2; arg 3; rw [← hLj]
    rw [← predForm_one, ← predForm_one, hD, hKdef, predForm_smul_one_add, predForm_smul_one_add,
      hdd]
    have hT := mul_nonneg hτ.le (dotProduct_sub_two_mul_add_sq_nonneg d j 1)
    nlinarith [hlo d, mul_le_mul_of_nonneg_right ha1 hT]
  calc a * _ ≤ a * ((1 + A) * B) := mul_le_mul_of_nonneg_left hw_le ha
    _ = (1 + A) * (a * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left haB (by linarith)

/-- **A working model off by a common covariance**: if the working covariances are
`K̃ = K - c·11ᵀ` (every entry lowered by `c`) and `L̃ = L - cI`, the best predictor `e` of
the working model loses `(e - d*)ᵀK(e - d*) = -c(eⱼ - d*ⱼ)` against the true one
(`predMse_eq_blupWeight_add`). This is Bühlmann–Straub fitted on correlated cohorts with
equal noise covariances `c` (two cohorts always): its `τ̂²` estimates `τ² - c`, and the
diagonal working `K̃ = diag(τ² - c + vᵢ)` is `K - c·11ᵀ` (Finding 49). -/
theorem quad_blupWeight_shift (hK : K.PosDef) {K' : Matrix J J ℝ} (hK' : K'.PosDef)
    (L : Matrix J J ℝ) (j : J) (c : ℝ) (hc : ∀ i k, K' i k = K i k - c) :
    (blupWeight K' (L - c • 1) j - blupWeight K L j) ⬝ᵥ
        (K *ᵥ (blupWeight K' (L - c • 1) j - blupWeight K L j))
      = -c * (blupWeight K' (L - c • 1) j j - blupWeight K L j j) := by
  have : Nonempty J := ⟨j⟩
  set e := blupWeight K' (L - c • 1) j
  set h := e - blupWeight K L j
  have he1 : ∑ i, e i = 1 := sum_blupWeight hK' _ j
  have hsum : ∑ i, h i = 0 := by
    simp [h, sum_sub_distrib, he1, sum_blupWeight hK]
  -- As in `linMse_blupWeight_working_le`: the cross term of the true form is `hᵀKh`.
  have hB : h ⬝ᵥ (K *ᵥ e) - h ⬝ᵥ L j = h ⬝ᵥ (K *ᵥ h) := by
    have h0 := dotProduct_sub_eq_zero_of_const L j (mulVec_blupWeight hK L j) hsum
    have he : e = blupWeight K L j + h := by simp [h]
    rw [he, mulVec_add, dotProduct_add] at *
    linarith
  -- `K e - Lⱼ = (K̃ e - L̃ⱼ) + c·1 - c·eⱼ-basis`, and `K̃ e - L̃ⱼ` is constant.
  have hKe : ∀ i, (K *ᵥ e) i - L j i
      = (1 - 1 ⬝ᵥ (K'⁻¹ *ᵥ (L - c • 1) j)) * (invTotal K')⁻¹ + c
        - c * (1 : Matrix J J ℝ) j i := by
    intro i
    have h1 := mulVec_blupWeight hK' (L - c • 1) j i
    have h2 : (K *ᵥ e) i = (K' *ᵥ e) i + c := by
      simp only [mulVec, dotProduct, hc, sub_mul, sum_sub_distrib, ← mul_sum, he1]
      ring
    rw [h2]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1
    linarith
  rw [← hB]
  have : h ⬝ᵥ (K *ᵥ e) - h ⬝ᵥ L j = ∑ i, h i * ((K *ᵥ e) i - L j i) := by
    simp only [dotProduct, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  simp only [hKe, mul_sub, sum_sub_distrib, ← sum_mul, hsum, zero_mul, zero_sub]
  simp [h, Matrix.one_apply, mul_comm]
  ring

/-- **The shifted working model gives less weight to the own data** (`c > 0`): the best
predictor `e` of `K̃ = K - c·11ᵀ`, `L̃ = L - cI` has `eⱼ ≤ d*ⱼ`, since
`0 ≤ hᵀKh = -c(eⱼ - d*ⱼ)` (`quad_blupWeight_shift`). For Bühlmann–Straub fitted on cohorts
with equal noise covariances (two cohorts always), the fit under-weights each cohort's own
experience (Finding 50). -/
theorem blupWeight_shift_self_le (hK : K.PosDef) {K' : Matrix J J ℝ} (hK' : K'.PosDef)
    (L : Matrix J J ℝ) (j : J) {c : ℝ} (hc0 : 0 < c) (hc : ∀ i k, K' i k = K i k - c) :
    blupWeight K' (L - c • 1) j j ≤ blupWeight K L j j := by
  have hq := quad_blupWeight_shift hK hK' L j c hc
  set h := blupWeight K' (L - c • 1) j - blupWeight K L j
  have hp : 0 ≤ h ⬝ᵥ (K *ᵥ h) := by
    simpa using hK.posSemidef.dotProduct_mulVec_nonneg h
  nlinarith

/-- **Bühlmann–Straub fitted on equal noise covariances** (Finding 50): let
`K = diag(kᵢ) + c·11ᵀ` (`K i l = kᵢδᵢₗ + c`), `L = τ²I`, so that the noise variances are
`vᵢ = kᵢ - τ² + c` and every noise covariance is `c ≥ 0`. Bühlmann–Straub's `τ̂²` estimates
`τ̃² = τ² - c`, and its blend is the best predictor of `K̃ = diag(kᵢ) = diag(τ̃² + vᵢ)`,
`L̃ = τ̃²I`. Its mean squared error is at most `vⱼ/(vⱼ - c)` times the smallest, for any
number of cohorts (needs `vⱼ ≥ c`). Exactly it is `1 + c²/(vⱼ(τ² + c + H) - c²)` with
`H = (Σᵢ≠ⱼ 1/kᵢ)⁻¹` (derivation). Proof: `hᵀKh = -c hⱼ ≥ kⱼhⱼ²` and
`kⱼ·mse(d*) ≥ kⱼ(c + τ²) - τ⁴`. -/
theorem linMse_shift_diagonal_le {k : J → ℝ} (hk : ∀ i, 0 < k i) {c τ2 : ℝ} (hc0 : 0 ≤ c)
    (hτ : 0 ≤ τ2) (hK : K.PosDef) (hKk : ∀ i l, K i l = diagonal k i l + c) (j : J)
    (hkj : τ2 ≤ k j) :
    (k j - τ2) * predMse K ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight (diagonal k) ((τ2 - c) • 1) j)
      ≤ (k j - τ2 + c) * predMse K ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) (blupWeight K (τ2 • 1) j) := by
  have : Nonempty J := ⟨j⟩
  have hK' : (diagonal k).PosDef := posDef_diagonal_iff.2 hk
  have hc : ∀ i l, diagonal k i l = K i l - c := fun i l => by rw [hKk]; ring
  have hL : (τ2 • (1 : Matrix J J ℝ) - c • 1) = (τ2 - c) • 1 := (sub_smul _ _ _).symm
  have hq := quad_blupWeight_shift hK hK' (τ2 • 1) j c hc
  rw [hL] at hq
  have hpy := predMse_eq_blupWeight_add hK (τ2 • 1) j
    (blupWeight (diagonal k) ((τ2 - c) • 1) j) (sum_blupWeight hK' _ j)
  have hd1 := sum_blupWeight hK (τ2 • 1) j
  have he1 := sum_blupWeight hK' ((τ2 - c) • 1) j
  generalize blupWeight (diagonal k) ((τ2 - c) • 1) j = e at *
  generalize blupWeight K (τ2 • 1) j = d at *
  -- `xᵀKx = Σᵢ kᵢxᵢ² + c(Σᵢ xᵢ)²`, and `Σᵢ kᵢxᵢ² ≥ kⱼxⱼ²`.
  have hform : ∀ x : J → ℝ, x ⬝ᵥ (K *ᵥ x) = ∑ i, k i * x i ^ 2 + c * (∑ i, x i) ^ 2 := by
    intro x
    simp only [dotProduct, mulVec, hKk, add_mul, sum_add_distrib, diagonal_apply,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ← mul_sum, mul_add]
    rw [← sum_mul]
    simp only [sq]
    rw [sum_congr rfl fun i _ => (by ring : x i * (k i * x i) = k i * (x i * x i))]
    ring
  have hsingle : ∀ x : J → ℝ, k j * x j ^ 2 ≤ ∑ i, k i * x i ^ 2 := fun x =>
    single_le_sum (f := fun i => k i * x i ^ 2) (fun i _ => mul_nonneg (hk i).le (sq_nonneg _))
      (mem_univ j)
  set h := e - d
  have hh0 : ∑ i, h i = 0 := by simp [h, sum_sub_distrib, he1, hd1]
  have hq' : h ⬝ᵥ (K *ᵥ h) = -c * h j := hq
  have hqk : k j * h j ^ 2 ≤ -c * h j := by
    rw [← hq', hform, hh0]; simpa using hsingle h
  -- `mse(d*) = Σᵢ kᵢdᵢ² + c - 2τ²dⱼ + τ²`.
  have hm : predMse K ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) d = ∑ i, k i * d i ^ 2 + c - 2 * τ2 * d j + τ2 := by
    rw [predMse, hform, hd1]
    simp only [dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, ite_true]
    ring
  have hmk := hsingle d
  rw [hpy, hq']
  have hkj0 := hk j
  -- `-hⱼ ≤ c/kⱼ` and `kⱼ·mse(d*) ≥ kⱼ(c + τ²) - τ⁴`, then `(kⱼ - τ²)c ≤ kⱼc + kⱼτ² - τ⁴`.
  have hx : k j * (-h j) ≤ c := by
    rcases eq_or_lt_of_le (sq_nonneg (h j)) with h0 | h0
    · have : h j = 0 := by simpa using h0.symm
      rw [this]; simpa using hc0
    · nlinarith
  have hxn : 0 ≤ -h j := by
    by_contra hneg
    have hpos : 0 < h j := by linarith
    nlinarith [mul_pos hkj0 (pow_pos hpos 2), mul_nonneg hc0 hpos.le]
  have hmd : k j * (k j * d j ^ 2 + c - 2 * τ2 * d j + τ2) ≥ k j * (c + τ2) - τ2 ^ 2 := by
    nlinarith [sq_nonneg (k j * d j - τ2)]
  rw [hm]
  have key : k j * ((k j - τ2) * (-h j)) ≤ k j * (∑ i, k i * d i ^ 2 + c - 2 * τ2 * d j + τ2) := by
    nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hkj), mul_nonneg hτ hc0,
      mul_nonneg hτ (sub_nonneg.2 hkj)]
  have key' := le_of_mul_le_mul_left key hkj0
  nlinarith [mul_le_mul_of_nonneg_left key' hc0]

end Misspec

end Core
end Credibility
