import Credibility.Core.Blup
/-!
# The best credibility factor (thesis §2.1.1, eqs. (6)–(7))

All second moments are taken as given real numbers here. A later
probabilistic layer can show they are the actual variances and covariances
of the estimators.
-/

namespace Credibility

/-- The second moments that determine the error variance of the blend
`z μ̂ⱼ + (1 - z) μ̂` as an estimator of `μⱼ`. -/
structure BlendMoments where
  /-- `Var(μ̂ⱼ)` -/
  varCohort : ℝ
  /-- `Var(μ̂)` -/
  varPortfolio : ℝ
  /-- `Var(μⱼ)` -/
  varTarget : ℝ
  /-- `cov(μ̂ⱼ, μ̂)` -/
  covEst : ℝ
  /-- `cov(μ̂ⱼ, μⱼ)` -/
  covCohortTarget : ℝ
  /-- `cov(μ̂, μⱼ)` -/
  covPortfolioTarget : ℝ

namespace BlendMoments

variable (m : BlendMoments)

/-- `Var(z μ̂ⱼ + (1 - z) μ̂ - μⱼ)`, eq. (6). -/
def errVar (z : ℝ) : ℝ :=
  z ^ 2 * m.varCohort + (1 - z) ^ 2 * m.varPortfolio + m.varTarget
    + 2 * z * (1 - z) * m.covEst - 2 * z * m.covCohortTarget
    - 2 * (1 - z) * m.covPortfolioTarget

/-- `Var(μ̂ⱼ - μ̂)`, the curvature of `errVar`. -/
def gap : ℝ := m.varPortfolio - 2 * m.covEst + m.varCohort

/-- The general credibility factor, eq. (7). -/
noncomputable def bestZ : ℝ :=
  (m.varPortfolio - m.covEst + m.covCohortTarget - m.covPortfolioTarget) / m.gap

/-- `Var` of the two estimates `(μ̂ⱼ, μ̂)`. -/
def covMat : Matrix (Fin 2) (Fin 2) ℝ := !![m.varCohort, m.covEst; m.covEst, m.varPortfolio]

/-- Their covariances with the target `μⱼ`. -/
def covTarget : Fin 2 → ℝ := ![m.covCohortTarget, m.covPortfolioTarget]

/-- Eq. (6) is the mean squared error (`Core.predMse`) of the weights
`(z, 1 - z) = (0, 1) + z(1, -1)` on `(μ̂ⱼ, μ̂)`: the blends are a one-direction family. -/
theorem errVar_eq_predMse (z : ℝ) :
    m.errVar z = Core.predMse m.covMat m.covTarget m.varTarget (![0, 1] + z • ![1, -1]) := by
  simp [errVar, Core.predMse, covMat, covTarget, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- `errVar` is a parabola with its vertex at `bestZ`: eq. (7) solves the normal equation of the
family of blends (`Core.predMse_add_smul_eq_add`), and its curvature is `Var(μ̂ⱼ - μ̂)`. -/
theorem errVar_eq (h : m.gap ≠ 0) (z : ℝ) :
    m.errVar z = m.errVar m.bestZ + m.gap * (z - m.bestZ) ^ 2 := by
  have hb : m.gap * m.bestZ =
      m.varPortfolio - m.covEst + m.covCohortTarget - m.covPortfolioTarget := by
    unfold bestZ; field_simp
  have hK : m.covMat.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [covMat]
  rw [m.errVar_eq_predMse, m.errVar_eq_predMse,
    Core.predMse_add_smul_eq_add hK _ _ _ _ (ts := m.bestZ) ?_ z]
  · simp [gap, covMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  · simp [covMat, covTarget, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    unfold gap at hb; linear_combination hb

/-- Eq. (7) is optimal whenever `Var(μ̂ⱼ - μ̂) > 0`. -/
theorem bestZ_optimal (h : 0 < m.gap) (z : ℝ) : m.errVar m.bestZ ≤ m.errVar z := by
  rw [m.errVar_eq h.ne' z]
  have := mul_nonneg h.le (sq_nonneg (z - m.bestZ))
  linarith

/-- …and it is the unique optimum. -/
theorem bestZ_unique (h : 0 < m.gap) {z : ℝ} (hz : m.errVar z ≤ m.errVar m.bestZ) :
    z = m.bestZ := by
  rw [m.errVar_eq h.ne' z] at hz
  have hsq : (z - m.bestZ) ^ 2 = 0 := by
    have h0 : m.gap * (z - m.bestZ) ^ 2 ≤ 0 := by linarith
    have := mul_nonneg h.le (sq_nonneg (z - m.bestZ))
    have h1 : m.gap * (z - m.bestZ) ^ 2 = 0 := le_antisymm h0 this
    exact (mul_eq_zero.mp h1).resolve_left h.ne'
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)

/-- **Never worse than the portfolio estimate iff `z ≤ 2z*`** (`z > 0`), whatever that estimate is
(Finding 133). -/
theorem errVar_le_zero_iff (h : 0 < m.gap) {z : ℝ} (hz : 0 < z) :
    m.errVar z ≤ m.errVar 0 ↔ z ≤ 2 * m.bestZ := by
  rw [m.errVar_eq h.ne' z, m.errVar_eq h.ne' 0, add_le_add_iff_left, mul_le_mul_iff_right₀ h]
  constructor <;> intro H <;> nlinarith

/-- **Never worse than the cohort's own estimate iff `z ≥ 2z* - 1`** (`z < 1`). -/
theorem errVar_le_one_iff (h : 0 < m.gap) {z : ℝ} (hz : z < 1) :
    m.errVar z ≤ m.errVar 1 ↔ 2 * m.bestZ - 1 ≤ z := by
  rw [m.errVar_eq h.ne' z, m.errVar_eq h.ne' 1, add_le_add_iff_left, mul_le_mul_iff_right₀ h]
  constructor <;> intro H <;> nlinarith

/-- **`k` within a factor two, one blend**: if the best factor is `w/(w + k)`, the factor
`w/(w + k̂)` is never worse than the portfolio estimate if `k ≤ 2k̂`, nor than the cohort's own if
`k̂ ≤ 2k`. -/
theorem errVar_factorTwo (h : 0 < m.gap) {w k k' : ℝ} (hw : 0 < w) (hk : 0 < k) (hk' : 0 < k')
    (hz : m.bestZ = w / (w + k)) :
    (k ≤ 2 * k' → m.errVar (w / (w + k')) ≤ m.errVar 0) ∧
      (k' ≤ 2 * k → m.errVar (w / (w + k')) ≤ m.errVar 1) := by
  constructor <;> intro H
  · rw [m.errVar_le_zero_iff h (by positivity), hz, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left H hw.le, mul_pos hw hw]
  · rw [m.errVar_le_one_iff h ((div_lt_one (by positivity)).2 (by linarith)), hz,
      show 2 * (w / (w + k)) - 1 = (w - k) / (w + k) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left H hw.le, mul_pos hk hk']

/-- The error at the vertex: `E(z*) = E(0) - g z*²`. With `g = 0` both sides are `E(0)`
(Lean's `x/0 = 0` makes `bestZ = 0`), so no hypothesis is needed. -/
theorem errVar_bestZ : m.errVar m.bestZ = m.errVar 0 - m.gap * m.bestZ ^ 2 := by
  by_cases h : m.gap = 0
  · simp [bestZ, h]
  · have := m.errVar_eq h 0
    linarith

/-! ### Clipping `z` to `[0, 1]` (thesis eq. (34), PLAN G3) -/

/-- `z` clipped to `[0, 1]`, as in eq. (34). -/
def clipZ (z : ℝ) : ℝ := max 0 (min z 1)

lemma clipZ_mem (z : ℝ) : 0 ≤ clipZ z ∧ clipZ z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clipZ_of_mem {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : clipZ z = z := by
  simp [clipZ, min_eq_left h1, max_eq_right h0]

/-- Clipping moves `z` towards every point of `[0, 1]`. -/
lemma sq_clipZ_sub_le {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) (z : ℝ) :
    (clipZ z - b) ^ 2 ≤ (z - b) ^ 2 := by
  unfold clipZ
  rcases le_total z 1 with hz | hz
  · rw [min_eq_left hz]
    rcases le_total 0 z with hz0 | hz0
    · rw [max_eq_right hz0]
    · rw [max_eq_left hz0]; nlinarith
  · rw [min_eq_right hz, max_eq_right zero_le_one]; nlinarith

/-- PLAN G3: if the best factor lies in `[0, 1]`, clipping any `z` to `[0, 1]` never increases
the error variance. -/
theorem errVar_clipZ_le (h : 0 < m.gap) (h0 : 0 ≤ m.bestZ) (h1 : m.bestZ ≤ 1) (z : ℝ) :
    m.errVar (clipZ z) ≤ m.errVar z := by
  rw [m.errVar_eq h.ne' z, m.errVar_eq h.ne' (clipZ z)]
  have := mul_le_mul_of_nonneg_left (sq_clipZ_sub_le h0 h1 z) h.le
  linarith

/-- The price of clipping the best factor: `Var(μ̂ⱼ - μ̂)` times its squared distance to
`[0, 1]`. -/
theorem errVar_clipZ_bestZ (h : m.gap ≠ 0) :
    m.errVar (clipZ m.bestZ) = m.errVar m.bestZ + m.gap * (clipZ m.bestZ - m.bestZ) ^ 2 :=
  m.errVar_eq h _

/-- PLAN G3: clipping is harmless for every `z` exactly when the best factor lies in `[0, 1]`.
Otherwise it already hurts at `z = bestZ` (Finding 36). -/
theorem errVar_clipZ_le_iff (h : 0 < m.gap) :
    (∀ z, m.errVar (clipZ z) ≤ m.errVar z) ↔ 0 ≤ m.bestZ ∧ m.bestZ ≤ 1 := by
  refine ⟨fun hc => ?_, fun hb z => m.errVar_clipZ_le h hb.1 hb.2 z⟩
  have e := m.bestZ_unique h (hc m.bestZ)
  rw [← e]
  exact clipZ_mem _

/-- Finding 36 (journal article, Prop 5.7, last sentence): for `z⋆ > 1`, clipping any factor
`z ∈ (1, 2z⋆ - 1)` raises the error: `z` is closer to the best factor than its clip `1`. -/
theorem errVar_lt_errVar_clipZ_of_one_lt (h : 0 < m.gap) {z : ℝ} (h1 : 1 < z)
    (h2 : z < 2 * m.bestZ - 1) : m.errVar z < m.errVar (clipZ z) := by
  have hc : clipZ z = 1 := by simp [clipZ, min_eq_right h1.le]
  rw [m.errVar_eq h.ne' z, m.errVar_eq h.ne' (clipZ z), hc]
  have h3 : (z - m.bestZ) ^ 2 < (1 - m.bestZ) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  have := mul_lt_mul_of_pos_left h3 h
  linarith

/-- …and symmetrically for `z⋆ < 0` and `z ∈ (2z⋆, 0)`. -/
theorem errVar_lt_errVar_clipZ_of_lt_zero (h : 0 < m.gap) {z : ℝ} (h1 : z < 0)
    (h2 : 2 * m.bestZ < z) : m.errVar z < m.errVar (clipZ z) := by
  have hc : clipZ z = 0 := by simp [clipZ, min_eq_left (by linarith : z ≤ 1), max_eq_left h1.le]
  rw [m.errVar_eq h.ne' z, m.errVar_eq h.ne' (clipZ z), hc]
  have h3 : (z - m.bestZ) ^ 2 < (0 - m.bestZ) ^ 2 := by
    nlinarith [mul_pos (neg_pos.2 h1) (sub_pos.2 h2)]
  have := mul_lt_mul_of_pos_left h3 h
  linarith

/-! ### When the best factor leaves `[0, 1]` (Finding 130) -/

/-- `1 - z* = (cov(ε, μ̂ⱼ) - cov(ε, μ̂))/Var(μ̂ⱼ - μ̂)`, with the cohort's own error
`ε = μ̂ⱼ - μⱼ`: `cov(ε, μ̂ⱼ) = Var μ̂ⱼ - cov(μ̂ⱼ, μⱼ)`, `cov(ε, μ̂) = cov(μ̂ⱼ, μ̂) - cov(μ̂, μⱼ)`. -/
theorem one_sub_bestZ (h : m.gap ≠ 0) :
    1 - m.bestZ = ((m.varCohort - m.covCohortTarget) - (m.covEst - m.covPortfolioTarget))
      / m.gap := by
  rw [bestZ, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h, gap]
  ring

/-- **The best factor exceeds one iff the cohort's error has a larger covariance with the other
estimate than with its own**: `z* > 1` iff `cov(ε, μ̂ⱼ) < cov(ε, μ̂)`, `ε = μ̂ⱼ - μⱼ`. -/
theorem one_lt_bestZ_iff (h : 0 < m.gap) :
    1 < m.bestZ ↔ m.varCohort - m.covCohortTarget < m.covEst - m.covPortfolioTarget := by
  rw [← sub_neg, m.one_sub_bestZ h.ne', div_lt_iff₀ h, zero_mul, sub_neg]

/-- …and `z* < 1` iff `cov(ε, μ̂) < cov(ε, μ̂ⱼ)`. -/
theorem bestZ_lt_one_iff (h : 0 < m.gap) :
    m.bestZ < 1 ↔ m.covEst - m.covPortfolioTarget < m.varCohort - m.covCohortTarget := by
  rw [← sub_pos, m.one_sub_bestZ h.ne', div_pos_iff_of_pos_right h, sub_pos]

/-- **The best factor is negative iff `E(μ̂ - μⱼ)² < cov(ε, μ̂ - μⱼ)`**, `ε = μ̂ⱼ - μⱼ`
(`errVar 0 = E(μ̂ - μⱼ)²`). In the usual case `cov(ε, μⱼ) = 0` the right side is `cov(ε, μ̂)`. -/
theorem bestZ_neg_iff (h : 0 < m.gap) :
    m.bestZ < 0 ↔ m.errVar 0
      < (m.covEst - m.covPortfolioTarget) - (m.covCohortTarget - m.varTarget) := by
  rw [bestZ, div_lt_iff₀ h, zero_mul, errVar]
  constructor <;> intro h <;> linarith

/-! ### Shifting all moments of the blend by a constant -/

/-- Add `c` to all six second moments of the blend: what a common component of
variance `c` in the cohort estimates, the portfolio estimate and the target does. -/
def shift (m : BlendMoments) (c : ℝ) : BlendMoments where
  varCohort := m.varCohort + c
  varPortfolio := m.varPortfolio + c
  varTarget := m.varTarget + c
  covEst := m.covEst + c
  covCohortTarget := m.covCohortTarget + c
  covPortfolioTarget := m.covPortfolioTarget + c

/-- A common component cancels in the error of the blend:
`z + (1 - z) - 1 = 0`, so the error variance is unchanged. -/
theorem errVar_shift (m : BlendMoments) (c z : ℝ) : (m.shift c).errVar z = m.errVar z := by
  simp only [errVar, shift]; ring

/-- …and so is `Var(μ̂ⱼ - μ̂)`. -/
theorem gap_shift (m : BlendMoments) (c : ℝ) : (m.shift c).gap = m.gap := by
  simp only [gap, shift]; ring

/-- …and so is the best credibility factor. -/
theorem bestZ_shift (m : BlendMoments) (c : ℝ) : (m.shift c).bestZ = m.bestZ := by
  rw [bestZ, gap_shift, bestZ]; simp only [shift]; ring_nf

/-! ### Scaling all moments by a constant -/

/-- Multiply all six second moments of the blend by `c`: what measuring every
quantity in a unit `√c` times smaller does (e.g. restating the data to a later year). -/
def smul (m : BlendMoments) (c : ℝ) : BlendMoments where
  varCohort := c * m.varCohort
  varPortfolio := c * m.varPortfolio
  varTarget := c * m.varTarget
  covEst := c * m.covEst
  covCohortTarget := c * m.covCohortTarget
  covPortfolioTarget := c * m.covPortfolioTarget

/-- The error variance scales by `c`. -/
theorem errVar_smul (m : BlendMoments) (c z : ℝ) : (m.smul c).errVar z = c * m.errVar z := by
  simp only [errVar, smul]; ring

/-- `Var(μ̂ⱼ - μ̂)` scales by `c`. -/
theorem gap_smul (m : BlendMoments) (c : ℝ) : (m.smul c).gap = c * m.gap := by
  simp only [gap, smul]; ring

/-- The best credibility factor is unit-free: scaling all moments by `c ≠ 0` leaves it unchanged. -/
theorem bestZ_smul (m : BlendMoments) {c : ℝ} (hc : c ≠ 0) : (m.smul c).bestZ = m.bestZ := by
  rw [bestZ, gap_smul, bestZ]
  simp only [smul]
  rw [show c * m.varPortfolio - c * m.covEst + c * m.covCohortTarget - c * m.covPortfolioTarget
      = c * (m.varPortfolio - m.covEst + m.covCohortTarget - m.covPortfolioTarget) by ring,
    mul_div_mul_left _ _ hc]

/-! ### Re-anchoring the portfolio estimate (Finding 118) -/

/-- The moments of the pair `(μ̂ⱼ, μ̂')` with `μ̂' = (μ̂ - s μ̂ⱼ)/(1 - s)`: when the portfolio
estimate is `μ̂ = s μ̂ⱼ + (1 - s) μ̂'` (e.g. a market average in which the cohort has exposure
share `s`), `μ̂'` is the portfolio without the cohort. -/
noncomputable def reanchor (m : BlendMoments) (s : ℝ) : BlendMoments where
  varCohort := m.varCohort
  varPortfolio := (m.varPortfolio - 2 * s * m.covEst + s ^ 2 * m.varCohort) / (1 - s) ^ 2
  varTarget := m.varTarget
  covEst := (m.covEst - s * m.varCohort) / (1 - s)
  covCohortTarget := m.covCohortTarget
  covPortfolioTarget := (m.covPortfolioTarget - s * m.covCohortTarget) / (1 - s)

/-- The blends against `μ̂'` are the blends against `μ̂`: weight `s + (1 - s) z` on `μ̂ⱼ`
against `μ̂'` is weight `z` against `μ̂`. -/
theorem errVar_reanchor (m : BlendMoments) {s : ℝ} (hs : s ≠ 1) (z : ℝ) :
    (m.reanchor s).errVar (s + (1 - s) * z) = m.errVar z := by
  have h : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  simp only [errVar, reanchor]
  field_simp
  ring

/-- `Var(μ̂ⱼ - μ̂') = Var(μ̂ⱼ - μ̂)/(1 - s)²`. -/
theorem gap_reanchor (m : BlendMoments) {s : ℝ} (hs : s ≠ 1) :
    (m.reanchor s).gap = m.gap / (1 - s) ^ 2 := by
  have h : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  simp only [gap, reanchor]
  field_simp
  ring

/-- **The optimal blend does not depend on the anchor.** The best factor against `μ̂'` is
`s + (1 - s) z*`, with `z*` the best factor against `μ̂ = s μ̂ⱼ + (1 - s) μ̂'`; so
`z* = (z*' - s)/(1 - s)`, and `z* < 0` iff `z*' < s`. -/
theorem bestZ_reanchor (m : BlendMoments) {s : ℝ} (hs : s ≠ 1) (hg : m.gap ≠ 0) :
    (m.reanchor s).bestZ = s + (1 - s) * m.bestZ := by
  have h : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  rw [bestZ, gap_reanchor m hs, bestZ]
  simp only [reanchor]
  field_simp
  unfold gap
  ring

end BlendMoments
end Credibility
