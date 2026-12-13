import Credibility.Fitting.Estimation
import Credibility.Fitting.OffDiagonal
import Credibility.Fitting.GroupWeights
import Credibility.Core.Henderson
/-!
# Bridge to hierarchical credibility: a shared group level

Not in the thesis; first step towards two-level credibility (FINDINGS item 6,
`notes/merging-cohorts.md`). In the thesis the cohort levels `μⱼ` are
uncorrelated with variance `τ²`. Here they share a fraction `φ` of that
variance: `cov(μᵢ, μⱼ) = τ²` if `i = j` and `φτ²` otherwise, i.e. the level
covariance is `τ²·(11ᵀ)^φ` with `(·)^φ` the damping of `OffDiagonal.lean`.
The cohort estimates then have covariance `K_φ = τ²·(11ᵀ)^φ + Σ`, where
`Σᵢⱼ = σ²ᵢⱼρᵢⱼ` is the error covariance.

* `φ = 0` is the thesis: `K_0 = K` (`Kφ_zero`);
* `φ ∈ [0,1)` keeps `K_φ` positive definite (`Kφ_posDef`);
* `φ = 1` (one common level) gives `Σ + τ²·11ᵀ`: the error covariance plus
  a rank-one term along `1`, the structure behind Finding 5 (`Kφ_one`).

Bridge 2: `K_φ` is the thesis `K` with `τ²` replaced by `(1-φ)τ²` (the model
`M.withLevel φ`), plus `φτ²·11ᵀ` (`Kφ_eq`). A rank-one term along `1` does not
move the GLS weights and adds its size to `s²` (`glsWeight_add_rankOne`,
`invTotal_inv_add_rankOne`). The shared level then adds `φτ²` to all six
moments of the blend, which changes neither its error variance nor `bestZ`
(`BlendMoments.shift`): credibility only sees the non-shared part `(1-φ)τ²`.

Bridge 3: the §2.8 estimators see the same part. With observation covariance
`σᵢₜσⱼₛρᵢⱼδₜₛ + τ²(11ᵀ)^φᵢⱼ`, `τ̂²` has expectation `(1-φ)τ²` and `K̂` estimates
`K_φ - φτ²·11ᵀ` (`tauHat_unbiasedφ`, `KHat_unbiasedφ`), for every `φ`: no
inverse is involved, so `φ = 1` needs no separate case. The shared level acts
like the unknown mean `μ`, which the estimators are built to ignore. Proved
at the end, as the case of one group in Bridge 5 (`unbiasedG_iff_unbiasedφ`,
`π = 1`).

Bridge 4: several groups `g = grp j`, each with its own shared level:
`cov(μᵢ, μⱼ) = τ²` if `i = j`, `φτ²` within a group, `0` across groups. Then
`L_G = (1-φ)τ²·I + φτ²·Σ_g 1_g1_gᵀ` and `K_G = K(M_φ) + φτ²·Σ_g 1_g1_gᵀ`
(`KG_eq`): one rank-one term per group, no longer along `1`, so it does not
drop out. With errors uncorrelated across groups, `K_G` is block diagonal with
blocks `K(M_φ)_g + φτ²·11ᵀ` (`block_KG`), and the Core fact for block-diagonal
`K` (`glsWeight_blockDiag`: GLS within each group, then inverse-variance
weights (23) across groups) plus Bridge 2 per block give: within a group the
thesis weights for `(1-φ)τ²`; across groups, inverse-variance weights with
group variance `s'²_g + φτ²` (`glsWeight_KG`, `s2_KG`). The between-group
variance flattens the group weights, and `zⱼ` gains `φτ²(1 - B_g)`, with
`B_g` the weight of `j`'s group (`bestZ_G_eq`).

Bridge 5: the §2.8 estimators with group levels. A thesis-unbiased estimator
`f` gets expectation `θ - φτ²(Σⱼ f(1_{j}) - Σ_g f(1_g))`, with `1_g` the
noise-free data equal to `1` on group `g` (`unbiasedG_of`). So `E τ̂² = τ² - φτ²π`,
`π` the weighted share of same-group pairs (`tauHat_unbiasedG`), and `K̂`
estimates `K_G - φτ²·[g(i) = g(j)]` only with one group (`KHat_unbiasedG_iff`).
Pairs separate the parts: `(μ̂ᵢ - μ̂ⱼ)²` minus its noise estimates `2τ²` across
groups and `2(1-φ)τ²` within one (`pairHat_unbiasedG`), so `φτ²` is identified
(`phiTauHat_unbiasedG`).

The Core facts used here live at the `K` level: rank-one and block-diagonal
`K` in `Core.lean`, `BlendMoments.shift` in `Blend.lean`; the group weights
`B_g` and the share `π` are in `GroupWeights.lean`.
-/

open Matrix

namespace Credibility

namespace Model

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Model J T)

/-- Covariance of the cohort levels when they share a fraction `φ` of the
level variance: `τ²` on the diagonal, `φτ²` off it. -/
noncomputable def levelCov (τ2 φ : ℝ) : Matrix J J ℝ :=
  τ2 • shrinkOffDiag φ (of fun _ _ => (1 : ℝ))

/-- The error covariance `Σᵢⱼ = σ²ᵢⱼρᵢⱼ` of the cohort estimates. -/
noncomputable def errCov : Matrix J J ℝ := of fun i j => M.σ2 i j * M.ρ i j

/-- `K_φ = τ²·(11ᵀ)^φ + Σ`, the covariance of the cohort estimates when the
levels share a fraction `φ` of their variance. -/
noncomputable def Kφ (φ : ℝ) : Matrix J J ℝ := levelCov M.τ2 φ + M.errCov

omit [Fintype J] [Fintype T] [DecidableEq T] in
lemma levelCov_apply (τ2 φ : ℝ) (i j : J) :
    levelCov τ2 φ i j = if i = j then τ2 else φ * τ2 := by
  by_cases h : i = j <;> simp [levelCov, shrinkOffDiag, h, mul_comm]

omit [Fintype J] in
/-- `φ = 0` is the thesis model: `K_0 = K`. -/
theorem Kφ_zero [Nonempty T] : M.Kφ 0 = M.K := by
  ext i j
  rw [Kφ, Matrix.add_apply, levelCov_apply, M.K_apply]
  by_cases h : i = j <;> simp [errCov, h, add_comm]

omit [Fintype J] [DecidableEq T] in
/-- `φ = 1` (one common level): `K_1 = Σ + τ²·11ᵀ`, the error covariance plus
a rank-one term along `1`. -/
theorem Kφ_one : M.Kφ 1 = M.errCov + M.τ2 • vecMulVec 1 1 := by
  ext i j
  rw [Kφ, Matrix.add_apply, levelCov_apply, add_comm]
  by_cases h : i = j <;> simp [h]

omit [Fintype J] in
/-- The error covariance is `K - τ²·I`, so `K_1 = K - τ²·I + τ²·11ᵀ`. -/
theorem errCov_eq [Nonempty T] : M.errCov = M.K - M.τ2 • (1 : Matrix J J ℝ) := by
  ext i j
  rw [Matrix.sub_apply, M.K_apply]
  by_cases h : i = j <;> simp [errCov, h]

omit [Fintype J] [DecidableEq J] in
/-- The error covariance is that of `Unequal` with `Tⱼ = T`. -/
lemma errCov_eq_toUnequal [Nonempty T] : M.errCov = M.toUnequal.errCov := by
  ext i j
  simp only [errCov, Unequal.errCov, of_apply, toUnequal_σ2]
  rfl

/-- The error covariance is positive semidefinite when `ρ` is
(`Unequal.errCov_posSemidef` with `Tⱼ = T`). -/
theorem errCov_posSemidef [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) :
    M.errCov.PosSemidef := by
  rw [errCov_eq_toUnequal]
  exact M.toUnequal.errCov_posSemidef fun _ => hρ.submatrix _

/-- For `φ ∈ [0,1)`, `K_φ` is positive definite: `τ²·(11ᵀ)^φ ≻ 0` by
`posDef_shrinkOffDiag` (`11ᵀ ⪰ 0` with unit diagonal), and `Σ ⪰ 0`. -/
theorem Kφ_posDef [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) : (M.Kφ φ).PosDef := by
  have h11 : (of fun _ _ => (1 : ℝ) : Matrix J J ℝ).PosSemidef := by
    simpa [vecMulVec] using posSemidef_vecMulVec_self_star (1 : J → ℝ)
  exact PosDef.add_posSemidef
    ((posDef_shrinkOffDiag h11 h0 h1 fun _ => one_pos).smul M.τ2_pos)
    (M.errCov_posSemidef hρ)

/-! ### Bridge 2: `K_φ` is a thesis `K` plus a rank-one term -/

/-- The thesis model with the non-shared level variance `(1-φ)τ²`. -/
def withLevel (φ : ℝ) (h1 : φ < 1) : Model J T :=
  { M with τ2 := (1 - φ) * M.τ2, τ2_pos := mul_pos (sub_pos.mpr h1) M.τ2_pos }

omit [Fintype J] [Fintype T] [DecidableEq T] in
/-- `τ²(11ᵀ)^φ = (1-φ)τ²·I + φτ²·11ᵀ`. -/
lemma levelCov_eq (τ2 φ : ℝ) :
    levelCov τ2 φ = ((1 - φ) * τ2) • (1 : Matrix J J ℝ) + (φ * τ2) • vecMulVec 1 1 := by
  ext i j
  rw [levelCov_apply]
  by_cases h : i = j <;> simp [h]; ring

omit [Fintype J] in
/-- `K_φ` is the thesis `K` with `τ²` replaced by `(1-φ)τ²`, plus `φτ²·11ᵀ`. -/
theorem Kφ_eq [Nonempty T] {φ : ℝ} (h1 : φ < 1) :
    M.Kφ φ = (M.withLevel φ h1).K + (φ * M.τ2) • vecMulVec 1 1 := by
  have he : M.errCov = (M.withLevel φ h1).errCov := rfl
  have hτ : (M.withLevel φ h1).τ2 = (1 - φ) * M.τ2 := rfl
  rw [Kφ, levelCov_eq, he, errCov_eq, hτ]
  abel

/-- For `φ ∈ [0,1)`, the GLS weights of `K_φ` are the thesis weights with
`τ²` replaced by `(1-φ)τ²`. -/
theorem glsWeight_Kφ [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) : glsWeight (M.Kφ φ) = (M.withLevel φ h1).b := by
  have hK' := M.Kφ_posDef hρ h0 h1
  rw [M.Kφ_eq h1] at hK' ⊢
  exact Core.glsWeight_add_rankOne ((M.withLevel φ h1).K_posDef hρ) _ hK'

/-- …and the portfolio variance is that model's `s²` plus the shared `φτ²`. -/
theorem s2_Kφ [Nonempty T] [Nonempty J] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) : (invTotal (M.Kφ φ))⁻¹ = (M.withLevel φ h1).s2 + φ * M.τ2 := by
  have hK' := M.Kφ_posDef hρ h0 h1
  rw [M.Kφ_eq h1] at hK' ⊢
  exact Core.invTotal_inv_add_rankOne ((M.withLevel φ h1).K_posDef hρ) _ hK'

/-! ### The blend with a shared level -/

/-- The moments entering the blend for cohort `j` when the levels share `φτ²`
(§2.4 with `cov(μᵢ, μⱼ) = φτ²`): the GLS weights `b` of `K_φ`, and
`cov(μ̂, μⱼ) = Σᵢ bᵢ cov(μᵢ, μⱼ)`. -/
noncomputable def momentsφ (φ : ℝ) (j : J) : BlendMoments where
  varCohort := M.τ2 + M.σ2 j j
  varPortfolio := (invTotal (M.Kφ φ))⁻¹
  varTarget := M.τ2
  covEst := (M.Kφ φ *ᵥ glsWeight (M.Kφ φ)) j
  covCohortTarget := M.τ2
  covPortfolioTarget := (levelCov M.τ2 φ *ᵥ glsWeight (M.Kφ φ)) j

omit [DecidableEq T] in
/-- `momentsφ` is the Core blend for the level covariance `τ²(11ᵀ)^φ`. -/
theorem momentsφ_eq_levelMoments (φ : ℝ) (j : J) :
    M.momentsφ φ j = Core.levelMoments (M.Kφ φ) (levelCov M.τ2 φ) (M.τ2 + M.σ2 j j) j := by
  simp [momentsφ, Core.levelMoments, levelCov_apply]

/-- The shared level adds `φτ²` to every moment of the thesis blend with
non-shared level variance `(1-φ)τ²`. -/
theorem momentsφ_eq [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) (j : J) :
    M.momentsφ φ j = ((M.withLevel φ h1).moments j).shift (φ * M.τ2) := by
  have : Nonempty J := ⟨j⟩
  set M' := M.withLevel φ h1
  have hb := M.glsWeight_Kφ hρ h0 h1
  have hs := M.s2_Kφ hρ h0 h1
  have hcov : (M.Kφ φ *ᵥ glsWeight (M.Kφ φ)) j = (invTotal (M.Kφ φ))⁻¹ := by
    rw [mulVec_glsWeight (M.Kφ_posDef hρ h0 h1)]
  have hcov' : (M'.K *ᵥ M'.b) j = M'.s2 := by
    rw [Model.b, mulVec_glsWeight (M'.K_posDef hρ)]; rfl
  -- `cov(μ̂, μⱼ) = φτ² + (1-φ)τ² bⱼ`, using `Σ b = 1`.
  have hlev : (levelCov M.τ2 φ *ᵥ glsWeight (M.Kφ φ)) j
      = φ * M.τ2 + (1 - φ) * M.τ2 * M'.b j := by
    rw [levelCov_eq, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, hb]
    have hsum : 1 ⬝ᵥ M'.b = 1 := by rw [one_dotProduct, Model.b, sum_glsWeight (M'.K_posDef hρ)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    erw [hsum]; simp; ring
  have hτ : M'.τ2 = (1 - φ) * M.τ2 := rfl
  have hσ : M'.σ2 = M.σ2 := rfl
  simp only [momentsφ, Model.moments_eq_mk, BlendMoments.shift, hcov, hcov', hlev, hs, hτ, hσ,
    BlendMoments.mk.injEq]
  exact ⟨by ring, rfl, by ring, rfl, by ring, by ring⟩

/-- The error variance of the blend with a shared level is that of the thesis
model with `τ²` replaced by `(1-φ)τ²`, for every `z`. -/
theorem errVar_momentsφ [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) (j : J) (z : ℝ) :
    (M.momentsφ φ j).errVar z = ((M.withLevel φ h1).moments j).errVar z := by
  rw [M.momentsφ_eq hρ h0 h1, BlendMoments.errVar_shift]

/-- …so the best credibility factor is too. -/
theorem bestZ_momentsφ [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) (j : J) :
    (M.momentsφ φ j).bestZ = ((M.withLevel φ h1).moments j).bestZ := by
  rw [M.momentsφ_eq hρ h0 h1, BlendMoments.bestZ_shift]

/-- Eq. (26) with a shared level: `zⱼ = (1 - bⱼ)(1-φ)τ² / ((1-φ)τ² + vⱼ - (s² - φτ²))`,
with `b` and `s²` the GLS weights and portfolio variance of `K_φ`. -/
theorem bestZ_φ_eq [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) (j : J) :
    (M.momentsφ φ j).bestZ = (1 - glsWeight (M.Kφ φ) j) * ((1 - φ) * M.τ2)
      / ((1 - φ) * M.τ2 + M.σ2 j j - ((invTotal (M.Kφ φ))⁻¹ - φ * M.τ2)) := by
  have : Nonempty J := ⟨j⟩
  rw [M.bestZ_momentsφ hρ h0 h1, Model.bestZ_eq _ ((M.withLevel φ h1).K_posDef hρ) j,
    M.glsWeight_Kφ hρ h0 h1, M.s2_Kφ hρ h0 h1, add_sub_cancel_right]
  rfl

/-! ### Bridge 3: the §2.8 estimators with a shared level -/

/-- `cov(μᵢₜ, μⱼₛ)` when the levels share `φτ²`: eq. (16) with the level
covariance `τ²(11ᵀ)^φ` in place of `τ²δᵢⱼ`. -/
noncomputable def obsCovφ (φ : ℝ) (i j : J) (t s : T) : ℝ :=
  M.σ i t * M.σ j s * M.ρ i j * (if t = s then 1 else 0) + levelCov M.τ2 φ i j

/-- Expectation of the quadratic form `quad Q` when the levels share `φτ²`
(`Ecov` with `obsCovφ` in place of `obsCov`). -/
noncomputable def Eφ (φ μ : ℝ) (Q : J × T → J × T → ℝ) : ℝ :=
  Ecov (fun p q => M.obsCovφ φ p.1 q.1 p.2 q.2) μ Q

/-- `f` is unbiased for `θ` when the levels share `φτ²`: a quadratic form in the
data with expectation `θ` for every mean `μ`. -/
def Unbiasedφ (φ : ℝ) (f : (J × T → ℝ) → ℝ) (θ : ℝ) : Prop :=
  Core.UnbiasedMean (fun p q => M.obsCovφ φ p.1 q.1 p.2 q.2) (oneMean J T) f θ

end Model

/-! ### Bridge 4: several groups, each with its own shared level -/

namespace Model

variable {J T G : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
  [Fintype G] [DecidableEq G]
variable (M : Model J T) (grp : J → G)

/-- The same-group indicator matrix: `1` if `i` and `j` are in the same group,
`0` otherwise. -/
def sameGroup : Matrix J J ℝ := of fun i j => if grp i = grp j then 1 else 0

omit [Fintype J] [DecidableEq J] [Fintype G] in
/-- One group: the all-ones matrix `11ᵀ`. -/
lemma sameGroup_const (h : ∀ i j, grp i = grp j) : sameGroup grp = of fun _ _ => (1 : ℝ) := by
  ext i j; simp [sameGroup, h i j]

omit [Fintype J] [DecidableEq J] in
/-- `Σ_g 1_g1_gᵀ`: one rank-one term per group. -/
lemma sameGroup_eq_sum : sameGroup grp = ∑ g, vecMulVec (grpOne grp g) (grpOne grp g) := by
  ext i j
  simp [sameGroup, Matrix.sum_apply, vecMulVec, grpOne, eq_comm]

omit [DecidableEq J] in
/-- …hence positive semidefinite. -/
lemma sameGroup_posSemidef : (sameGroup grp).PosSemidef := by
  rw [sameGroup_eq_sum]
  exact posSemidef_sum _ fun g _ => by simpa using posSemidef_vecMulVec_self_star (grpOne grp g)

/-- Level covariance with several groups, each with its own shared level:
`τ²` on the diagonal, `φτ²` within a group, `0` across groups. It is the
damping of `OffDiagonal.lean` applied to `τ²` times the same-group matrix. -/
noncomputable def levelCovG (τ2 φ : ℝ) : Matrix J J ℝ := τ2 • shrinkOffDiag φ (sameGroup grp)

omit [Fintype J] [Fintype G] in
lemma levelCovG_apply (τ2 φ : ℝ) (i j : J) :
    levelCovG grp τ2 φ i j = if i = j then τ2 else if grp i = grp j then φ * τ2 else 0 := by
  by_cases h : i = j
  · subst h; simp [levelCovG, shrinkOffDiag, sameGroup]
  · by_cases hg : grp i = grp j <;> simp [levelCovG, shrinkOffDiag, sameGroup, h, hg, mul_comm]

/-- The covariance of the cohort estimates with group levels: `K_G = L_G + Σ`. -/
noncomputable def KG (φ : ℝ) : Matrix J J ℝ := levelCovG grp M.τ2 φ + M.errCov

omit [Fintype J] [Fintype G] in
lemma levelCovG_apply' (τ2 φ : ℝ) (i j : J) :
    levelCovG grp τ2 φ i j
      = (1 - φ) * τ2 * (if i = j then 1 else 0) + φ * τ2 * (if grp i = grp j then 1 else 0) := by
  rw [levelCovG_apply]
  by_cases h : i = j
  · subst h; simp; ring
  · by_cases hg : grp i = grp j <;> simp [h, hg]

omit [Fintype J] [Fintype G] in
/-- `L_G = (1-φ)τ²·I + φτ²·[g(i) = g(j)]`. -/
lemma levelCovG_eq_add_sameGroup (τ2 φ : ℝ) :
    levelCovG grp τ2 φ = ((1 - φ) * τ2) • (1 : Matrix J J ℝ) + (φ * τ2) • sameGroup grp := by
  ext i j
  rw [levelCovG_apply']
  simp [sameGroup, Matrix.one_apply]

omit [Fintype J] in
/-- `L_G = (1-φ)τ²·I + φτ²·Σ_g 1_g1_gᵀ`: one rank-one term per group. -/
lemma levelCovG_eq (τ2 φ : ℝ) :
    levelCovG grp τ2 φ = ((1 - φ) * τ2) • (1 : Matrix J J ℝ)
      + (φ * τ2) • ∑ g, vecMulVec (grpOne grp g) (grpOne grp g) := by
  rw [levelCovG_eq_add_sameGroup, sameGroup_eq_sum]

omit [Fintype J] [Fintype G] in
/-- One group is Bridge 2: `L_G = τ²(11ᵀ)^φ`. -/
lemma levelCovG_const (h : ∀ i j, grp i = grp j) (τ2 φ : ℝ) :
    levelCovG grp τ2 φ = levelCov τ2 φ := by
  rw [levelCovG, levelCov, sameGroup_const grp h]

end Model

/-! ### Group levels with unequal lengths

The `K`-level objects of Bridge 4 for `Unequal`: only the error covariance
changes (`Unequal.errCov`, on the shared periods), so `K_G = L_G + Σ` is
positive definite as soon as every block `ρ_t` is (`Unequal.KG_posDef`). The
level covariance `L_G` and the observation covariance `obsCovG` are those of
the underlying `Model` (`M.toModel`). -/

namespace Unequal

variable {J T G : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
  [DecidableEq G]
variable (M : Unequal J T) (grp : J → G)

/-- The unequal-lengths model with the non-shared level variance `(1-φ)τ²`. -/
def withLevel (φ : ℝ) (h1 : φ < 1) : Unequal J T :=
  { M with toModel := M.toModel.withLevel φ h1 }

/-- `K_G = L_G + Σ` with unequal lengths: `Σᵢⱼ = σ²ᵢⱼρᵢⱼ` over the shared periods. -/
noncomputable def KG (φ : ℝ) : Matrix J J ℝ := Model.levelCovG grp M.τ2 φ + M.errCov

omit [Fintype J] [Fintype T] in
/-- `K_G` is `K` for `(1-φ)τ²` plus the covariance `φτ²·[g(i) = g(j)]` of the
group effects. -/
lemma KG_eq_add_sameGroup {φ : ℝ} (h1 : φ < 1) :
    M.KG grp φ = (M.withLevel φ h1).K + (φ * M.τ2) • Model.sameGroup grp := by
  have he : M.errCov = (M.withLevel φ h1).errCov := rfl
  have hτ : (M.withLevel φ h1).τ2 = (1 - φ) * M.τ2 := rfl
  rw [KG, Model.levelCovG_eq_add_sameGroup, he, Unequal.K_eq_errCov, hτ]
  abel

/-- For `φ ∈ [0,1)`, `K_G` is positive definite when every block `ρ_t` is
positive semidefinite (the hypothesis of `Unequal.K_posDef`). -/
theorem KG_posDef [Fintype G] (hρ : ∀ t, (M.block t).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < 1) :
    (M.KG grp φ).PosDef :=
  PosDef.add_posSemidef
    ((posDef_shrinkOffDiag (Model.sameGroup_posSemidef grp) h0 h1
      fun _ => by simp [Model.sameGroup]).smul M.τ2_pos)
    (M.errCov_posSemidef hρ)

/-- The group design `Z`: `Z_jg = 1` if cohort `j` is in group `g`, `0` otherwise. -/
def grpDesign : Matrix J G ℝ := of fun j g => if grp j = g then 1 else 0

omit [Fintype J] [DecidableEq J] in
/-- `[g(i) = g(j)] = Z Zᵀ`. -/
lemma sameGroup_eq_grpDesign [Fintype G] :
    Model.sameGroup grp = grpDesign grp * (grpDesign grp)ᵀ := by
  ext i j
  simp [Model.sameGroup, grpDesign, Matrix.mul_apply, eq_comm]

omit [Fintype J] [Fintype T] in
/-- `K_G` as a mixed-model covariance: `K_G = Z(φτ²·I)Zᵀ + A`, with `Z` the group design and
`A = K` for `(1-φ)τ²`. -/
lemma KG_eq_mixed [Fintype G] {φ : ℝ} (h1 : φ < 1) :
    M.KG grp φ
      = grpDesign grp * ((φ * M.τ2) • (1 : Matrix G G ℝ)) * (grpDesign grp)ᵀ
        + (M.withLevel φ h1).K := by
  rw [M.KG_eq_add_sameGroup grp h1, sameGroup_eq_grpDesign, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, add_comm]

/-- **The small form of `K_G⁻¹`** (Woodbury, via `Matrix.inv_mul_mul_transpose_add`): with
`A = K` for `(1-φ)τ²` and `Z` the group design, `K_G = A + Z(φτ²·I)Zᵀ`, so
`K_G⁻¹ = A⁻¹ - A⁻¹Z(ZᵀA⁻¹Z + (φτ²)⁻¹·I)⁻¹ZᵀA⁻¹`: one inverse of size `J` (that of `A`, cheap
when errors are uncorrelated) and one of size the number of groups. No block-diagonal
errors needed; `φ > 0` so that the group covariance is invertible. -/
theorem KG_inv_eq [Fintype G] (hρ : ∀ t, (M.block t).PosSemidef) {φ : ℝ} (h0 : 0 < φ)
    (h1 : φ < 1) :
    (M.KG grp φ)⁻¹ = (M.withLevel φ h1).K⁻¹
      - (M.withLevel φ h1).K⁻¹ * grpDesign grp
        * ((grpDesign grp)ᵀ * (M.withLevel φ h1).K⁻¹ * grpDesign grp
          + (φ * M.τ2)⁻¹ • (1 : Matrix G G ℝ))⁻¹
        * (grpDesign grp)ᵀ * (M.withLevel φ h1).K⁻¹ := by
  have hc : 0 < φ * M.τ2 := mul_pos h0 M.τ2_pos
  have hinv : ((φ * M.τ2) • (1 : Matrix G G ℝ))⁻¹ = (φ * M.τ2)⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul, Matrix.one_mul, inv_mul_cancel₀ hc.ne', one_smul])
  rw [M.KG_eq_mixed grp h1, Matrix.inv_mul_mul_transpose_add _ (PosDef.one.smul hc)
    ((M.withLevel φ h1).K_posDef hρ), hinv]

/-- The column of ones: the design of one unknown collective mean. -/
def onesCol (J : Type*) : Matrix J Unit ℝ := of fun _ _ => 1

omit [Fintype J] [DecidableEq J] in
lemma onesCol_injective [Fintype J] [Nonempty J] : Function.Injective (onesCol J).mulVec := by
  intro a b h
  funext u
  simpa [onesCol, mulVec, dotProduct] using congrFun h (Classical.arbitrary J)

/-- **Hierarchical credibility by Henderson's equations.** Solve the mixed-model equations
with the collective mean as fixed effect (`X = 1`), the group effects as random effects
(`Z` the group design, `Cov = φτ²·I`) and `R = A`, the covariance for the non-shared part
`(1-φ)τ²`. Then each `b̂_g` is the best linear unbiased predictor (`Core.blup`) of the group
effect from the cohort estimates `x`, with `K = K_G` and `Cov(x, b_g) = φτ²·1_g`. -/
theorem groupEffect_eq_blup [Fintype G] [Nonempty J] (hρ : ∀ t, (M.block t).PosSemidef)
    {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) {m : Unit → ℝ} {b : G → ℝ} {x : J → ℝ}
    (h : Core.MMESolution (onesCol J) (grpDesign grp) ((φ * M.τ2) • 1) (M.withLevel φ h1).K
      m b x) (g : G) :
    b g = Core.blup (M.KG grp φ) (onesCol J) ((φ * M.τ2) • grpOne grp g) 0 ⬝ᵥ x := by
  have hℓ : (φ * M.τ2) • grpOne grp g
      = grpDesign grp *ᵥ (((φ * M.τ2) • (1 : Matrix G G ℝ)) *ᵥ Pi.single g 1) := by
    ext j
    simp [grpDesign, grpOne, mulVec, dotProduct, Pi.single_apply, Matrix.one_apply]
  rw [hℓ, M.KG_eq_mixed grp h1]
  exact Core.hendersonMME_eq_blup _ onesCol_injective _
    (PosDef.one.smul (mul_pos h0 M.τ2_pos)) ((M.withLevel φ h1).K_posDef hρ) h g

/-- …and the fixed effect `m̂` is the GLS portfolio mean `Σⱼ bⱼ xⱼ` with the weights of
`K_G` (`glsWeight_KG` when errors are uncorrelated across groups). -/
theorem groupMean_eq_gls [Fintype G] [Nonempty J] (hρ : ∀ t, (M.block t).PosSemidef)
    {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 1) {m : Unit → ℝ} {b : G → ℝ} {x : J → ℝ}
    (h : Core.MMESolution (onesCol J) (grpDesign grp) ((φ * M.τ2) • 1) (M.withLevel φ h1).K
      m b x) :
    m () = ∑ j, glsWeight (M.KG grp φ) j * x j := by
  obtain ⟨-, hβ⟩ := (Matrix.hendersonMME _ _ (PosDef.one.smul (mul_pos h0 M.τ2_pos))
    ((M.withLevel φ h1).K_posDef hρ) m b x).mp h
  rw [← M.KG_eq_mixed grp h1] at hβ
  set V := M.KG grp φ
  have hV : V.PosDef := M.KG_posDef grp hρ h0.le h1
  have hS := (invTotal_pos hV).ne'
  have key : invTotal V * m () = 1 ⬝ᵥ (V⁻¹ *ᵥ x) := by
    have := congrFun hβ ()
    simp only [onesCol, mulVec, dotProduct, Matrix.mul_apply, transpose_apply, of_apply,
      one_mul, mul_one, Finset.univ_unique, Finset.sum_singleton, invTotal, Pi.one_apply] at this ⊢
    calc (∑ i, ∑ j, V⁻¹ i j) * m () = (∑ j, ∑ i, V⁻¹ i j) * m () := by rw [Finset.sum_comm]
      _ = ∑ j, (∑ i, V⁻¹ i j) * x j := this
      _ = ∑ i, ∑ j, V⁻¹ i j * x j := by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hsum : ∑ j, glsWeight V j * x j = (1 ⬝ᵥ (V⁻¹ *ᵥ x)) / invTotal V := by
    rw [Core.dotProduct_mulVec_of_symm (Core.transpose_eq_of_posDef hV.inv), dotProduct,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [glsWeight]; ring
  rw [hsum, ← key]
  field_simp

/-- The moments entering the blend for cohort `j` with group levels and unequal
lengths: the Core blend for `K_G`, the level covariance `L_G` and
`Var(μ̂ⱼ) = τ² + σ²ⱼⱼ`. -/
noncomputable def momentsG (φ : ℝ) (j : J) : BlendMoments :=
  Core.levelMoments (M.KG grp φ) (Model.levelCovG grp M.τ2 φ) (M.τ2 + M.σ2 j j) j

omit [Fintype T] in
/-- `momentsG` is the Core blend with `Var(μ̂ⱼ) = (K_G)ⱼⱼ`. -/
lemma momentsG_eq_levelMoments' (φ : ℝ) (j : J) :
    M.momentsG grp φ j
      = Core.levelMoments (M.KG grp φ) (Model.levelCovG grp M.τ2 φ) (M.KG grp φ j j) j := by
  simp [momentsG, KG, Model.levelCovG_apply, errCov, M.ρ_self]

variable {grp}

/-- Eq. (26) with group levels and unequal lengths: as `Model.bestZ_G_eq`,
`zⱼ = ((1-φ)τ²(1 - bⱼ) + φτ²(1 - B_g)) / (τ² + σ²ⱼⱼ - s²)` with `b`, `s²` the
GLS weights and portfolio variance of `K_G`. -/
theorem bestZ_G_eq [Fintype G] (hρ : ∀ t, (M.block t).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) (j : J) :
    (M.momentsG grp φ j).bestZ
      = ((1 - φ) * M.τ2 * (1 - glsWeight (M.KG grp φ) j)
          + φ * M.τ2 * (1 - groupWeight grp (glsWeight (M.KG grp φ)) (grp j)))
        / (M.τ2 + M.σ2 j j - (invTotal (M.KG grp φ))⁻¹) := by
  have hK := M.KG_posDef grp hρ h0 h1
  set b := glsWeight (M.KG grp φ)
  have hL : (Model.levelCovG grp M.τ2 φ *ᵥ b) j
      = (1 - φ) * M.τ2 * b j + φ * M.τ2 * groupWeight grp b (grp j) := by
    have hx : ∀ x, Model.levelCovG grp M.τ2 φ j x * b x
        = (1 - φ) * M.τ2 * (if j = x then b x else 0)
          + φ * M.τ2 * (if grp x = grp j then b x else 0) := by
      intro x
      rw [Model.levelCovG_apply']
      by_cases h : j = x
      · subst h; simp; ring
      · by_cases hg : grp x = grp j
        · simp only [h, hg, ite_true, ite_false]; ring
        · have hg' : ¬grp j = grp x := fun e => hg e.symm
          simp only [h, hg, hg', ite_false]; ring
    simp only [mulVec, dotProduct, hx, Finset.sum_add_distrib, ← Finset.mul_sum, groupWeight,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [momentsG, Core.levelMoments_bestZ_eq hK, hL]
  simp only [Model.levelCovG_apply, ite_true]
  ring_nf

end Unequal

namespace Model

variable {J T G : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
  [Fintype G] [DecidableEq G]
variable (M : Model J T) (grp : J → G)

omit [Fintype J] [Fintype G] in
/-- `K_G` is that of `Unequal` with `Tⱼ = T`. -/
lemma KG_eq_toUnequal [Nonempty T] (φ : ℝ) : M.KG grp φ = M.toUnequal.KG grp φ := by
  rw [KG, Unequal.KG, errCov_eq_toUnequal]
  rfl

omit [Fintype J] [Fintype G] in
/-- `K_G` is the thesis `K` for `(1-φ)τ²` plus the covariance `φτ²·[g(i) = g(j)]`
of the group effects (`Unequal.KG_eq_add_sameGroup` with `Tⱼ = T`). -/
lemma KG_eq_add_sameGroup [Nonempty T] {φ : ℝ} (h1 : φ < 1) :
    M.KG grp φ = (M.withLevel φ h1).K + (φ * M.τ2) • sameGroup grp := by
  rw [KG_eq_toUnequal, M.toUnequal.KG_eq_add_sameGroup grp h1, ← (M.withLevel φ h1).toUnequal_K]
  rfl

omit [Fintype J] in
/-- `K_G` is the thesis `K` with `τ²` replaced by `(1-φ)τ²`, plus `φτ²·1_g1_gᵀ` per group. -/
theorem KG_eq [Nonempty T] {φ : ℝ} (h1 : φ < 1) :
    M.KG grp φ = (M.withLevel φ h1).K + (φ * M.τ2) • ∑ g, vecMulVec (grpOne grp g) (grpOne grp g) := by
  rw [KG_eq_add_sameGroup, sameGroup_eq_sum]

/-- For `φ ∈ [0,1)`, `K_G` is positive definite (`Unequal.KG_posDef` with `Tⱼ = T`). -/
theorem KG_posDef [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) : (M.KG grp φ).PosDef := by
  rw [KG_eq_toUnequal]
  exact M.toUnequal.KG_posDef grp (fun _ => hρ.submatrix _) h0 h1

omit [Fintype J] [DecidableEq T] [Fintype G] in
/-- Errors uncorrelated across groups make `K_G` block diagonal. -/
theorem KG_isBlockDiag (hρ0 : ∀ i j, grp i ≠ grp j → M.ρ i j = 0) (φ : ℝ) :
    Core.IsBlockDiag grp (M.KG grp φ) := by
  intro i j h
  have hij : i ≠ j := fun e => h (e ▸ rfl)
  simp [KG, levelCovG_apply, errCov, hij, h, hρ0 i j h]

omit [Fintype J] [Fintype G] in
/-- …and each block is a thesis `K` plus a rank-one term: `(K_G)_g = K'_g + φτ²·11ᵀ`,
with `K'` the thesis `K` for `(1-φ)τ²`. -/
theorem block_KG [Nonempty T] {φ : ℝ} (h1 : φ < 1) (g : G) :
    Core.groupBlock grp (M.KG grp φ) g = Core.groupBlock grp (M.withLevel φ h1).K g + (φ * M.τ2) • vecMulVec 1 1 := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  have hτ : (M.withLevel φ h1).τ2 = (1 - φ) * M.τ2 := rfl
  have hσ : (M.withLevel φ h1).σ2 = M.σ2 := rfl
  have hρ : (M.withLevel φ h1).ρ = M.ρ := rfl
  simp only [Core.groupBlock, submatrix_apply, Matrix.add_apply, KG, levelCovG_apply', K_apply, hτ, hσ, hρ,
    errCov, of_apply]
  simp [ha, hb]
  split_ifs <;> ring

variable {grp}

/-- GLS weights with group levels (errors uncorrelated across groups, every group
non-empty): two-stage GLS. Within group `g`, the thesis weights for `(1-φ)τ²`;
across groups, inverse-variance weights with group variance `s'²_g + φτ²`. -/
theorem glsWeight_KG [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) (hρ0 : ∀ i j, grp i ≠ grp j → M.ρ i j = 0) (hgrp : Function.Surjective grp)
    (j : J) :
    glsWeight (M.KG grp φ) j = glsWeight (Core.groupBlock grp (M.withLevel φ h1).K (grp j)) ⟨j, rfl⟩
      * invVarWeight (fun g => (invTotal (Core.groupBlock grp (M.withLevel φ h1).K g))⁻¹ + φ * M.τ2)
        (grp j) := by
  have hK := M.KG_posDef grp hρ h0 h1
  have hK' := (M.withLevel φ h1).K_posDef hρ
  have hblk : ∀ g, (Core.groupBlock grp (M.withLevel φ h1).K g + (φ * M.τ2) • vecMulVec 1 1).PosDef :=
    fun g => M.block_KG grp h1 g ▸ Core.groupBlock_posDef hK g
  have hs : (fun g => (invTotal (Core.groupBlock grp (M.KG grp φ) g))⁻¹)
      = fun g => (invTotal (Core.groupBlock grp (M.withLevel φ h1).K g))⁻¹ + φ * M.τ2 := by
    funext g
    obtain ⟨i, hi⟩ := hgrp g
    have : Nonempty {i // grp i = g} := ⟨⟨i, hi⟩⟩
    rw [M.block_KG grp h1]
    exact Core.invTotal_inv_add_rankOne (Core.groupBlock_posDef hK' g) _ (hblk g)
  rw [Core.glsWeight_blockDiag hK (M.KG_isBlockDiag grp hρ0 φ), hs, M.block_KG grp h1,
    Core.glsWeight_add_rankOne (Core.groupBlock_posDef hK' _) _ (hblk _)]

/-- …and the portfolio variance is the harmonic combination of the group
variances `s'²_g + φτ²`: the between-group variance no longer just adds. -/
theorem s2_KG [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) (hρ0 : ∀ i j, grp i ≠ grp j → M.ρ i j = 0) (hgrp : Function.Surjective grp) :
    (invTotal (M.KG grp φ))⁻¹
      = (∑ g, ((invTotal (Core.groupBlock grp (M.withLevel φ h1).K g))⁻¹ + φ * M.τ2)⁻¹)⁻¹ := by
  have hK := M.KG_posDef grp hρ h0 h1
  have hK' := (M.withLevel φ h1).K_posDef hρ
  rw [Core.invTotal_blockDiag hK (M.KG_isBlockDiag grp hρ0 φ)]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨i, hi⟩ := hgrp g
  have : Nonempty {i // grp i = g} := ⟨⟨i, hi⟩⟩
  have hb := M.block_KG grp h1 g
  rw [← Core.invTotal_inv_add_rankOne (Core.groupBlock_posDef hK' g) _ (hb ▸ Core.groupBlock_posDef hK g), ← hb, inv_inv]

/-- The moments entering the blend for cohort `j` with group levels: as
`momentsφ`, with the level covariance `L_G`. -/
noncomputable def momentsG (grp : J → G) (φ : ℝ) (j : J) : BlendMoments where
  varCohort := M.τ2 + M.σ2 j j
  varPortfolio := (invTotal (M.KG grp φ))⁻¹
  varTarget := M.τ2
  covEst := (M.KG grp φ *ᵥ glsWeight (M.KG grp φ)) j
  covCohortTarget := M.τ2
  covPortfolioTarget := (levelCovG grp M.τ2 φ *ᵥ glsWeight (M.KG grp φ)) j

omit [DecidableEq T] [Fintype G] in
/-- `momentsG` is the Core blend for the level covariance `L_G`. -/
theorem momentsG_eq_levelMoments (φ : ℝ) (j : J) :
    M.momentsG grp φ j = Core.levelMoments (M.KG grp φ) (levelCovG grp M.τ2 φ) (M.τ2 + M.σ2 j j) j := by
  simp [momentsG, Core.levelMoments, levelCovG_apply]

omit [Fintype G] in
/-- `momentsG` is that of `Unequal` with `Tⱼ = T`. -/
lemma momentsG_eq_toUnequal [Nonempty T] (φ : ℝ) (j : J) :
    M.momentsG grp φ j = M.toUnequal.momentsG grp φ j := by
  rw [momentsG_eq_levelMoments, Unequal.momentsG, KG_eq_toUnequal, toUnequal_σ2]
  rfl

/-- Eq. (26) with group levels: with `b`, `s²` the GLS weights and portfolio
variance of `K_G` and `B_g` the total weight of the group `g` of `j`,
`zⱼ = ((1-φ)τ²(1 - bⱼ) + φτ²(1 - B_g)) / (τ² + vⱼ - s²)`. Each part of the
level variance counts with the weight the portfolio puts outside what it
shares with `j`. Proved as `Unequal.bestZ_G_eq` with `Tⱼ = T`. -/
theorem bestZ_G_eq [Nonempty T] (hρ : (Matrix.of M.ρ).PosSemidef) {φ : ℝ} (h0 : 0 ≤ φ)
    (h1 : φ < 1) (j : J) :
    (M.momentsG grp φ j).bestZ
      = ((1 - φ) * M.τ2 * (1 - glsWeight (M.KG grp φ) j)
          + φ * M.τ2 * (1 - groupWeight grp (glsWeight (M.KG grp φ)) (grp j)))
        / (M.τ2 + M.σ2 j j - (invTotal (M.KG grp φ))⁻¹) := by
  rw [momentsG_eq_toUnequal, KG_eq_toUnequal, ← toUnequal_σ2]
  exact M.toUnequal.bestZ_G_eq (fun _ => hρ.submatrix _) h0 h1 j

/-! ### Bridge 5: the §2.8 estimators with group levels -/

variable (grp)

/-- `cov(μᵢₜ, μⱼₛ)` with group levels: eq. (16) with `L_G` in place of `τ²δᵢⱼ`. -/
noncomputable def obsCovG (φ : ℝ) (i j : J) (t s : T) : ℝ :=
  M.σ i t * M.σ j s * M.ρ i j * (if t = s then 1 else 0) + levelCovG grp M.τ2 φ i j

/-- Expectation of `quad Q` with group levels (`Ecov` with `obsCovG` in place of `obsCov`). -/
noncomputable def EG (φ μ : ℝ) (Q : J × T → J × T → ℝ) : ℝ :=
  Ecov (fun p q => M.obsCovG grp φ p.1 q.1 p.2 q.2) μ Q

/-- `f` is unbiased for `θ` with group levels, whatever the mean `μ`. -/
def UnbiasedG (φ : ℝ) (f : (J × T → ℝ) → ℝ) (θ : ℝ) : Prop :=
  Core.UnbiasedMean (fun p q => M.obsCovG grp φ p.1 q.1 p.2 q.2) (oneMean J T) f θ

omit [Fintype J] [Fintype T] [Fintype G] in
/-- The table `obsCovG` is symmetric, so `UnbiasedG` fixes the value (`Core.UnbiasedMean.unique`). -/
lemma obsCovG_symm (φ : ℝ) (p q : J × T) :
    M.obsCovG grp φ q.1 p.1 q.2 p.2 = M.obsCovG grp φ p.1 q.1 p.2 q.2 := by
  simp only [obsCovG, levelCovG_apply, M.ρ_symm q.1 p.1, eq_comm (a := q.2),
    eq_comm (a := q.1), eq_comm (a := grp q.1)]
  ring

omit [Fintype J] [Fintype T] [Fintype G] in
/-- One group is a shared level: `obsCovG = obsCovφ` (`levelCovG_const`). -/
lemma obsCovG_const (h : ∀ i j, grp i = grp j) (φ : ℝ) : M.obsCovG grp φ = M.obsCovφ φ := by
  funext i j t s
  rw [obsCovG, obsCovφ, levelCovG_const grp h]

omit [Fintype G] in
/-- …so with one group, `UnbiasedG` is `Unbiasedφ`. -/
lemma unbiasedG_iff_unbiasedφ (h : ∀ i j, grp i = grp j) {φ : ℝ} {f : (J × T → ℝ) → ℝ}
    {θ : ℝ} : M.UnbiasedG grp φ f θ ↔ M.Unbiasedφ φ f θ := by
  rw [UnbiasedG, Unbiasedφ, M.obsCovG_const grp h]

/-- The noise-free data `1_g`: `1` on every cell of a cohort in group `g`, `0` elsewhere. -/
def grpData (g : G) : J × T → ℝ := fun p => grpOne grp g p.1

omit [DecidableEq J] [DecidableEq T] in
/-- Summing a quadratic form over the group patterns picks the same-group pairs. -/
lemma sum_quad_grpData (Q : J × T → J × T → ℝ) :
    ∑ g, quad Q (grpData grp g) = ∑ p, ∑ q, Q p q * (if grp p.1 = grp q.1 then 1 else 0) := by
  simp only [quad, grpData, grpOne]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : grp p.1 = grp q.1
  · simp [h, eq_comm]
  · simp only [h, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun g _ => ?_
    by_cases hp : grp p.1 = g
    · have : ¬grp q.1 = g := fun e => h (hp.trans e.symm)
      simp [this]
    · simp [hp]

/-- The group level moves an expectation by `φτ²` times the estimator at the
group patterns minus at the cohort patterns: within a group the shared part
`φτ²` acts like a common mean. -/
lemma EG_eq (φ μ : ℝ) (Q : J × T → J × T → ℝ) :
    M.EG grp φ μ Q = M.E μ Q - φ * M.τ2 * ∑ j, quad Q (grpData id j)
      + φ * M.τ2 * ∑ g, quad Q (grpData grp g) := by
  rw [sum_quad_grpData, sum_quad_grpData]
  simp only [EG, E, Ecov, cov, obsCovG, obsCov, levelCovG_apply', Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, id]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- Bridge 5: an estimator unbiased for `θ` in the thesis model has, with group
levels, expectation `θ - φτ²(Σⱼ f(1_{j}) - Σ_g f(1_g))`: evaluate it on the
noise-free cohort and group patterns. -/
theorem unbiasedG_of {f : (J × T → ℝ) → ℝ} {θ : ℝ} (hf : Core.UnbiasedMean M.cov (oneMean J T) f θ) (φ : ℝ) :
    M.UnbiasedG grp φ f
      (θ - φ * M.τ2 * ∑ j, f (grpData id j) + φ * M.τ2 * ∑ g, f (grpData grp g)) := by
  obtain ⟨Q, hQ, hE⟩ := hf
  refine ⟨Q, hQ, fun β => ?_⟩
  obtain ⟨μ, rfl⟩ : ∃ μ, β = fun _ => μ := ⟨β (), funext fun _ => rfl⟩
  rw [← Ecov_eq_EcovMean]
  change M.EG grp φ μ Q = _
  rw [EG_eq, show M.E μ Q = θ from by rw [E, Ecov_eq_EcovMean]; exact hE _]
  have hQ' : ∀ X, quad Q X = f X := hQ
  simp only [hQ']

/-! #### The estimators on the noise-free patterns -/

omit [Fintype J] [DecidableEq J] [Fintype G] in
lemma muHat_grpData [Nonempty T] {w : J → T → ℝ} (hw : ∀ j t, 0 < w j t) (g : G) (j : J) :
    muHat w (grpData grp g) j = grpOne grp g j := by
  simp only [Core.muHat, Core.wtot, Finset.mem_univ, grpData]
  have : (∑ t, w j t) / wtot w j = 1 := div_self (wtot_pos hw j).ne'
  simp only [Core.wtot] at this
  rw [← Finset.sum_mul, ← Finset.sum_div, this, one_mul]

omit [Fintype J] [DecidableEq J] [Fintype G] in
lemma sigRhoHat_grpData [Nonempty T] {w : J → T → ℝ} (hw : ∀ j t, 0 < w j t) (g : G) (i j : J) :
    sigRhoHat w (grpData grp g) i j = 0 := by
  simp [Core.sigRhoHat, Core.qHat, muHat_grpData grp hw, grpData]

omit [Fintype G] in
lemma tauHat_grpData [Nonempty T] [Nonempty J] {w : J → T → ℝ} (hw : ∀ j t, 0 < w j t) (g : G) :
    tauHat w (grpData grp g)
      = (groupWeight grp (wtot w) g - groupWeight grp (wtot w) g ^ 2 / wall w)
        / (wall w - ∑ i, wtot w i ^ 2 / wall w) := by
  have hS : 0 < wall w := Finset.sum_pos (fun j _ => wtot_pos hw j) Finset.univ_nonempty
  have hc : ∀ j, cHat w (grpData grp g) j = 0 := fun j => by
    simp [Core.cHat, sigRhoHat_grpData grp hw]
  simp only [tauHat, Core.tauHat, hc, muHat_grpData grp hw, sub_zero]
  congr 1
  set Wg := groupWeight grp (wtot w) g
  have h1 : ∑ i, wtot w i / wall w * grpOne grp g i = Wg / wall w := by
    rw [show Wg = ∑ i, if grp i = g then wtot w i else 0 from rfl, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [grpOne]; split_ifs <;> ring
  have h2 : ∀ j, wtot w j * (grpOne grp g j - Wg / wall w) ^ 2
      = (if grp j = g then wtot w j else 0) * (1 - 2 * (Wg / wall w))
        + wtot w j * (Wg / wall w) ^ 2 := fun j => by
    simp only [grpOne]; split_ifs <;> ring
  rw [h1]
  simp only [h2, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (∑ j, if grp j = g then wtot w j else 0) = Wg from rfl,
    show (∑ j, wtot w j) = wall w from rfl]
  field_simp
  ring

/-- The estimator `τ̂²` at the group patterns minus at the cohort patterns is `-π`. -/
lemma sum_tauHat_grpData (hJ : 2 ≤ Fintype.card J) [Nonempty T] {w : J → T → ℝ}
    (hw : ∀ j t, 0 < w j t) :
    ∑ j, tauHat w (grpData id j) - ∑ g, tauHat w (grpData grp g) = withinShare grp (wtot w) := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hS : 0 < wall w := Finset.sum_pos (fun j _ => wtot_pos hw j) Finset.univ_nonempty
  have hD := sq_sum_sub_sum_sq_pos (wtot_pos hw) hJ
  rw [show (∑ j, wtot w j) = wall w from rfl] at hD
  simp only [tauHat_grpData grp hw, tauHat_grpData (id : J → J) hw, groupWeight_id, ← Finset.sum_div,
    Finset.sum_sub_distrib, sum_groupWeight]
  rw [withinShare, show (∑ j, wtot w j) = wall w from rfl]
  have hden : wall w - (∑ i, wtot w i ^ 2) / wall w = (wall w ^ 2 - ∑ i, wtot w i ^ 2) / wall w := by
    field_simp
  rw [hden]
  field_simp
  ring

/-- The pair estimator `(μ̂ᵢ - μ̂ⱼ)² - (σ²ᵢᵢρᵢᵢ^ + σ²ⱼⱼρⱼⱼ^ - 2σ²ᵢⱼρᵢⱼ^)`: the
squared difference of two cohort estimates, minus its estimated noise. -/
noncomputable def pairHat (w : J → T → ℝ) (X : J × T → ℝ) (i j : J) : ℝ :=
  (muHat w X i - muHat w X j) ^ 2 - (sigRhoHat w X i i + sigRhoHat w X j j - 2 * sigRhoHat w X i j)

/-! #### Expectations with group levels -/

variable {w : J → T → ℝ} (sig : J → ℝ) (hw : ∀ j t, 0 < w j t)
  (hσ : ∀ j t, M.σ j t = sig j / √(w j t))
include hw hσ

/-- With group levels, `σ²ᵢⱼρᵢⱼ^` is still unbiased: it uses only deviations
within a cohort. -/
theorem sigRhoHat_unbiasedG (hT : 2 ≤ Fintype.card T) (φ : ℝ) (i j : J) :
    M.UnbiasedG grp φ (fun X => sigRhoHat w X i j) (M.σ2 i j * M.ρ i j) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hcov : M.cov = Unequal.unequalCov w (Matrix.of fun i j => sig i * sig j * M.ρ i j) M.τ2 :=
    funext fun p => funext fun q => M.toUnequal.cov_eq_unequalCov sig hw hσ p q
  have h0 : Core.UnbiasedMean M.cov (oneMean J T) (fun X => sigRhoHat w X i j)
      (M.σ2 i j * M.ρ i j) := by
    rw [hcov]
    exact (M.toUnequal.sigRhoHat_unbiasedMean w hw _ _ i j (M.toUnequal_den_ne hw hT i j)).congr
      (fun _ => rfl) (M.toUnequal_muCov sig hw hσ i j)
  have h := M.unbiasedG_of grp h0 φ
  simpa [sigRhoHat_grpData _ hw] using h

/-- Bridge 5: with group levels, `E τ̂² = τ² - φτ²·π`, with `π` the weighted
share of same-group pairs (`withinShare`, weights `wⱼ*`). `τ̂²` averages
`½E(μ̂ᵢ - μ̂ⱼ)²` over pairs, and a pair in one group shares `φτ²`. One group:
`π = 1`, Bridge 3; singleton groups: `π = 0`, the thesis. -/
theorem tauHat_unbiasedG (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J) (φ : ℝ) :
    M.UnbiasedG grp φ (tauHat w) (M.τ2 - φ * M.τ2 * withinShare grp (wtot w)) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hcov : M.cov = Unequal.unequalCov w (Matrix.of fun i j => sig i * sig j * M.ρ i j) M.τ2 :=
    funext fun p => funext fun q => M.toUnequal.cov_eq_unequalCov sig hw hσ p q
  have h0 : Core.UnbiasedMean M.cov (oneMean J T) (tauHat w) M.τ2 := by
    rw [hcov]
    exact M.toUnequal.tauHat_unbiasedMean w hw _ _ (M.toUnequal_den_ne hw hT)
      (M.toUnequal.wall_sub_ne_zero w hw hJ)
  have h := M.unbiasedG_of grp h0 φ
  convert h using 1
  rw [← sum_tauHat_grpData grp hJ hw]
  ring

/-- With group levels, `E K̂ᵢⱼ = σ²ᵢⱼρᵢⱼ + (τ² - φτ²π)δᵢⱼ`. -/
theorem KHat_unbiasedG (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J) (φ : ℝ) (i j : J) :
    M.UnbiasedG grp φ (fun X => KHat w X i j)
      (M.σ2 i j * M.ρ i j
        + (M.τ2 - φ * M.τ2 * withinShare grp (wtot w)) * (if i = j then 1 else 0)) :=
  ((M.sigRhoHat_unbiasedG grp sig hw hσ hT φ i j).add
    ((M.tauHat_unbiasedG grp sig hw hσ hT hJ φ).const_mul (if i = j then 1 else 0))).congr
    (fun X => by simp only [KHat, Core.KHat]; ring) (by ring)

/-- `K̂` estimates `K_G - φτ²·[g(i) = g(j)]`, the thesis `K` for the non-shared
part `(1-φ)τ²` (all the within-group weights need, by Bridge 4), exactly when
there is one group, as in Bridge 3. With two or more groups `τ̂²` picks up
`φτ²(1-π)` from the pairs across groups. -/
theorem KHat_unbiasedG_iff (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J) {φ : ℝ}
    (hφ : φ ≠ 0) :
    (∀ i j, M.UnbiasedG grp φ (fun X => KHat w X i j)
        (M.KG grp φ i j - φ * M.τ2 * (if grp i = grp j then 1 else 0)))
      ↔ ∀ i j, grp i = grp j := by
  have hK : ∀ i j, M.KG grp φ i j - φ * M.τ2 * (if grp i = grp j then 1 else 0)
      = M.σ2 i j * M.ρ i j + (1 - φ) * M.τ2 * (if i = j then 1 else 0) := fun i j => by
    rw [KG, Matrix.add_apply, levelCovG_apply']; simp only [errCov, of_apply]; ring
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hπ := withinShare_eq_one_iff grp (wtot_pos (T := T) hw) hJ
  constructor
  · intro h
    rw [← hπ]
    obtain ⟨j⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    have e := (h j j).unique (M.obsCovG_symm grp φ) (M.KHat_unbiasedG grp sig hw hσ hT hJ φ j j)
    rw [hK] at e
    simp only [ite_true, mul_one] at e
    have : φ * M.τ2 * (withinShare grp (wtot w) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (mul_ne_zero hφ M.τ2_pos.ne')
    · linarith
  · intro h i j
    rw [hK]
    exact (M.KHat_unbiasedG grp sig hw hσ hT hJ φ i j).congr (fun _ => rfl)
      (by rw [hπ.mpr h]; ring)

/-! #### Identifying `φτ²`: pairs within and across groups -/

/-- In the thesis model the pair estimator is unbiased for `2τ²` (`i ≠ j`):
`E(μ̂ᵢ - μ̂ⱼ)² = Kᵢᵢ + Kⱼⱼ - 2Kᵢⱼ`. -/
theorem pairHat_unbiased (hT : 2 ≤ Fintype.card T) {i j : J} (hij : i ≠ j) :
    Core.UnbiasedMean M.cov (oneMean J T) (fun X => pairHat w X i j) (2 * M.τ2) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have ha := M.a_special sig hw hσ
  have hW : ∀ k, (∑ t, w k t) / wtot w k = 1 := fun k => div_self (wtot_pos hw k).ne'
  let ℓ : J × T → ℝ := fun p =>
    (if p.1 = i then M.a i p.2 else 0) - (if p.1 = j then M.a j p.2 else 0)
  have pull : ∀ (k : J) (g : J → T → ℝ),
      ∑ x, ∑ s, (if x = k then g x s else 0) = ∑ s, g k s := fun k g => by
    rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
  have hlin : ∀ X : J × T → ℝ, ∑ p, ℓ p * X p = muHat w X i - muHat w X j := fun X => by
    simp only [ℓ, Fintype.sum_prod_type, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      pull, Core.muHat, Core.wtot, ha]
  have hsum : ∑ p, ℓ p = 0 := by
    simp only [ℓ, Fintype.sum_prod_type, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ha, ← Finset.sum_div, hW, sub_self]
  have hcov : ∑ p, ∑ q, ℓ p * ℓ q * M.obsCov p.1 q.1 p.2 q.2
      = M.K i i + M.K j j - M.K i j - M.K j i := by
    simp only [ℓ, Fintype.sum_prod_type, sub_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, K]
    ring
  have hsq : Core.UnbiasedMean M.cov (oneMean J T) (fun X => (muHat w X i - muHat w X j) ^ 2)
      (M.K i i + M.K j j - M.K i j - M.K j i) :=
    (M.unbiased_mul ℓ ℓ hsum).congr (fun X => by rw [hlin, sq]) hcov
  have hcov : M.cov = Unequal.unequalCov w (Matrix.of fun i j => sig i * sig j * M.ρ i j) M.τ2 :=
    funext fun p => funext fun q => M.toUnequal.cov_eq_unequalCov sig hw hσ p q
  have hs : ∀ k l, Core.UnbiasedMean M.cov (oneMean J T) (fun X => sigRhoHat w X k l)
      (M.σ2 k l * M.ρ k l) := fun k l => by
    rw [hcov]
    exact (M.toUnequal.sigRhoHat_unbiasedMean w hw _ _ k l (M.toUnequal_den_ne hw hT k l)).congr
        (fun _ => rfl) (M.toUnequal_muCov sig hw hσ k l)
  refine (hsq.add ((((hs i i).add (hs j j)).add ((hs i j).const_mul (-2))).const_mul (-1))).congr
    (fun X => by simp only [pairHat]; ring) ?_
  have hσ2 : M.σ2 j i = M.σ2 i j := by
    simp only [Model.σ2]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [M.K_apply, M.K_apply, M.K_apply, M.K_apply, hσ2, M.ρ_symm j i]
  simp [hij, Ne.symm hij]
  ring

omit [Fintype J] [DecidableEq J] hσ in
lemma sum_pairHat_grpData [Nonempty T] (i j : J) :
    ∑ g, pairHat w (grpData grp g) i j = if grp i = grp j then 0 else 2 := by
  simp only [pairHat, muHat_grpData grp hw, sigRhoHat_grpData grp hw, grpOne]
  by_cases h : grp i = grp j
  · simp [h]
  · simp only [h, ite_false, add_zero, mul_zero, sub_zero]
    have : ∀ g : G, ((if grp i = g then (1 : ℝ) else 0) - if grp j = g then 1 else 0) ^ 2
        = (if grp i = g then 1 else 0) + (if grp j = g then 1 else 0) := fun g => by
      by_cases hi : grp i = g <;> by_cases hj : grp j = g
      · exact absurd (hi.trans hj.symm) h
      all_goals simp [hi, hj]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    norm_num

/-- Bridge 5: with group levels the pair estimator is unbiased for
`2τ² - 2φτ²·[g(i) = g(j)]`: a pair across groups sees the whole level variance,
a pair within a group only the non-shared part. -/
theorem pairHat_unbiasedG (hT : 2 ≤ Fintype.card T) (φ : ℝ) {i j : J} (hij : i ≠ j) :
    M.UnbiasedG grp φ (fun X => pairHat w X i j)
      (2 * M.τ2 - 2 * (φ * M.τ2) * (if grp i = grp j then 1 else 0)) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have h := M.unbiasedG_of grp (M.pairHat_unbiased sig hw hσ hT hij) φ
  rw [sum_pairHat_grpData grp hw, sum_pairHat_grpData (id : J → J) hw] at h
  convert h using 1
  simp only [id, hij, ite_false]
  split_ifs <;> ring

/-- `φτ²` is identifiable from one pair within a group (`i`, `j`) and one pair
across groups (`i`, `k`): half the difference of the two pair estimators is
unbiased for `φτ²`. -/
theorem phiTauHat_unbiasedG (hT : 2 ≤ Fintype.card T) (φ : ℝ) {i j k : J} (hij : i ≠ j)
    (hg : grp i = grp j) (hk : grp i ≠ grp k) :
    M.UnbiasedG grp φ (fun X => (pairHat w X i k - pairHat w X i j) / 2) (φ * M.τ2) := by
  have hik : i ≠ k := fun e => hk (congrArg grp e)
  refine (((M.pairHat_unbiasedG grp sig hw hσ hT φ hik).add
    ((M.pairHat_unbiasedG grp sig hw hσ hT φ hij).const_mul (-1))).const_mul (1 / 2)).congr
    (fun X => by ring) ?_
  have hk' : grp j ≠ grp k := hg ▸ hk
  simp only [hg, hk', ite_true, ite_false]
  ring

/-- PLAN G4: weights `a` on the pairs across groups and `b` on the pairs within a group, each
summing to one, pool the pair estimators: `(Σ_across aᵢₖ P̂ᵢₖ - Σ_within bᵢⱼ P̂ᵢⱼ)/2` is unbiased
for `φτ²`, whatever the weights (they may depend on the volumes). Ordered pairs `i ≠ j`. -/
theorem phiTauPooled_unbiasedG (hT : 2 ≤ Fintype.card T) (φ : ℝ) (a b : J × J → ℝ)
    (ha : ∑ p ∈ (Finset.univ : Finset J).offDiag with grp p.1 ≠ grp p.2, a p = 1)
    (hb : ∑ p ∈ (Finset.univ : Finset J).offDiag with grp p.1 = grp p.2, b p = 1) :
    M.UnbiasedG grp φ
      (fun X => ((∑ p ∈ (Finset.univ : Finset J).offDiag with grp p.1 ≠ grp p.2,
          a p * pairHat w X p.1 p.2)
        - ∑ p ∈ (Finset.univ : Finset J).offDiag with grp p.1 = grp p.2, b p * pairHat w X p.1 p.2) / 2)
      (φ * M.τ2) := by
  have hP : ∀ p ∈ (Finset.univ : Finset J).offDiag, M.UnbiasedG grp φ (fun X => pairHat w X p.1 p.2)
      (2 * M.τ2 - 2 * (φ * M.τ2) * (if grp p.1 = grp p.2 then 1 else 0)) := fun p hp =>
    M.pairHat_unbiasedG grp sig hw hσ hT φ (Finset.mem_offDiag.mp hp).2.2
  refine (((Core.UnbiasedMean.sum _ fun p hp => (hP p (Finset.mem_filter.mp hp).1).const_mul (a p)).add
    ((Core.UnbiasedMean.sum _ fun p hp =>
      (hP p (Finset.mem_filter.mp hp).1).const_mul (b p)).const_mul (-1))).const_mul (1 / 2)).congr
    (fun X => by ring) ?_
  have h1 : ∑ p ∈ (Finset.univ : Finset J).offDiag with grp p.1 ≠ grp p.2,
      a p * (2 * M.τ2 - 2 * (φ * M.τ2) * (if grp p.1 = grp p.2 then 1 else 0)) = 2 * M.τ2 := by
    rw [Finset.sum_congr rfl fun p hp => by rw [ite_eq_right (Finset.mem_filter.mp hp).2]]
    simp only [mul_zero, sub_zero, ← Finset.sum_mul, ha, one_mul]
  have h2 : ∑ p ∈ (Finset.univ : Finset J).offDiag with grp p.1 = grp p.2,
      b p * (2 * M.τ2 - 2 * (φ * M.τ2) * (if grp p.1 = grp p.2 then 1 else 0))
        = 2 * M.τ2 - 2 * (φ * M.τ2) := by
    rw [Finset.sum_congr rfl fun p hp => by rw [ite_eq_left (Finset.mem_filter.mp hp).2]]
    simp only [mul_one, ← Finset.sum_mul, hb, one_mul]
  rw [h1, h2]
  ring

/-! #### Bridge 3 as the case of one group -/

omit [DecidableEq T] hσ in
lemma withinShare_const [Nonempty T] (hJ : 2 ≤ Fintype.card J) :
    withinShare (fun _ : J => ()) (wtot w) = 1 :=
  (withinShare_eq_one_iff _ (wtot_pos hw) hJ).mpr fun _ _ => rfl

/-- With a shared level, `σ²ᵢⱼρᵢⱼ^` is still unbiased for `σ²ᵢⱼρᵢⱼ`: it uses
only deviations within a cohort, where the level cancels. -/
theorem sigRhoHat_unbiasedφ (hT : 2 ≤ Fintype.card T) (φ : ℝ) (i j : J) :
    M.Unbiasedφ φ (fun X => sigRhoHat w X i j) (M.σ2 i j * M.ρ i j) :=
  (M.unbiasedG_iff_unbiasedφ _ fun _ _ => rfl).mp
    (M.sigRhoHat_unbiasedG (fun _ : J => ()) sig hw hσ hT φ i j)

/-- Bridge 3: with a shared level, `τ̂²` (eq. (39)) is unbiased for the non-shared
part `(1-φ)τ²`, for every `φ`. At `φ = 1` its expectation is `0`: a common
level is invisible to the data, like the mean `μ`. -/
theorem tauHat_unbiasedφ (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J) (φ : ℝ) :
    M.Unbiasedφ φ (tauHat w) ((1 - φ) * M.τ2) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  refine (M.unbiasedG_iff_unbiasedφ _ fun _ _ => rfl).mp
    ((M.tauHat_unbiasedG (fun _ : J => ()) sig hw hσ hT hJ φ).congr (fun _ => rfl) ?_)
  rw [withinShare_const hw hJ]; ring

/-- With a shared level, `K̂ᵢⱼ` is unbiased for `(K_φ - φτ²·11ᵀ)ᵢⱼ`, the thesis
`K` with `τ²` replaced by `(1-φ)τ²`: by Bridge 2, all that credibility needs. -/
theorem KHat_unbiasedφ (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J) (φ : ℝ)
    (i j : J) : M.Unbiasedφ φ (fun X => KHat w X i j) (M.Kφ φ i j - φ * M.τ2) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  refine (M.unbiasedG_iff_unbiasedφ _ fun _ _ => rfl).mp
    ((M.KHat_unbiasedG (fun _ : J => ()) sig hw hσ hT hJ φ i j).congr (fun _ => rfl) ?_)
  rw [withinShare_const hw hJ, Kφ, Matrix.add_apply, levelCov_apply]
  by_cases hij : i = j <;> simp [hij, errCov]; ring

end Model

end Credibility
