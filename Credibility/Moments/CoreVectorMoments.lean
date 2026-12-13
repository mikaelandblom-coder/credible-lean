import Credibility.Core.CoreVector
import Credibility.Moments.CoreMoments
/-!
# The moment layer for the matrix Blend (extension, distribution-free)

`CoreVector.lean` takes the joint covariance `K` of the stacked cohort estimates
`x = (μ̂ⱼₚ)` over cohorts × components and the covariance `L` of the stacked levels
`(μⱼₚ)` as given matrices. Here they become actual covariances: **any** square-integrable
random variables `μ̂ⱼₚ` (`est`) and `μⱼₚ` (`level`) whose component `p` has mean `mₚ` (the
same for all cohorts), with `cov(μ̂ᵢ, μ̂ₖ) = K`, `cov(μᵢ, μ̂ₖ) = cov(μᵢ, μₖ) = L` entrywise
(`CoreVector.VecEstimates`). Then for every unbiased linear predictor `Aᵀx` (`UᵀA = I`)
the error `Aᵀx - μⱼ` has mean `0` and true error covariance `E[(Aᵀx - μⱼ)(Aᵀx - μⱼ)ᵀ]`
equal to `linMse K L j A`; for the matrix blend `μ̂ + Z(μ̂ⱼ - μ̂)` it is
`(moments K L j).errVar Z`. So the BLUP and `bestZ` results of `CoreVector` are statements
about real random vectors. `integral_spread_eq` gives the expected weighted spread of vector
estimates with their own means and any covariance (`integral_spread`: a common mean, any noise
covariance between cohorts), and `integral_correctedLambda` that the
moment `Λ̂` corrected by an unbiased `N̂` is unbiased (S67). `forecast_mse_optimal`: for any fixed
combination `c` of the components (a cohort line's next level, `c = (1, T + 1)`), the BLUP's
forecast `cᵀ(A*ᵀx)` beats every linear predictor unbiased for `cᵀμⱼ`, with error
`cᵀ linMse(A*) c` (`mse_forecast_blup`), through the general target (`toTarget`).

Nothing is re-proved: centring each component by its mean gives a `Core.Estimates K L 0`
over the index set `J × P` (`VecEstimates.centred`), and each entry of the error covariance
is a covariance of two linear combinations there (`Core.Estimates.cov_portLin_sub_level`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Core.Estimates

variable {J : Type*} [Fintype J] {K L : Matrix J J ℝ} {μ : ℝ} {Pr : Measure Ω}
  (E : Estimates K L μ Pr)

omit [Fintype J] in
include E in
/-- The level covariance is symmetric: `L = cov(μᵢ, μₖ)`. -/
lemma transpose_L : Lᵀ = L := by
  ext i k
  rw [transpose_apply, ← E.cov_level, ← E.cov_level, covariance_comm]

variable [IsProbabilityMeasure Pr]

/-- The covariance of the errors of two linear predictors `Σ dₓ μ̂ₓ - μᵢ` and
`Σ d'ₓ μ̂ₓ - μₖ`: `dᵀK d' - (L d)ₖ - (L d')ᵢ + Lᵢₖ`. -/
lemma cov_portLin_sub_level (d d' : J → ℝ) (i k : J) :
    cov[fun ω => E.portLin d ω - E.level i ω, fun ω => E.portLin d' ω - E.level k ω; Pr]
      = d ⬝ᵥ (K *ᵥ d') - (L *ᵥ d) k - (L *ᵥ d') i + L i k := by
  rw [show (fun ω => E.portLin d ω - E.level i ω) = E.portLin d - E.level i from rfl,
    show (fun ω => E.portLin d' ω - E.level k ω) = E.portLin d' - E.level k from rfl,
    covariance_sub_left (E.memLp_portLin d) (E.level_memLp i)
      ((E.memLp_portLin d').sub (E.level_memLp k)),
    covariance_sub_right (E.memLp_portLin d) (E.memLp_portLin d') (E.level_memLp k),
    covariance_sub_right (E.level_memLp i) (E.memLp_portLin d') (E.level_memLp k),
    cov_portLin, covariance_comm (E.portLin d), cov_level_portLin, cov_level_portLin, E.cov_level]
  ring

end Core.Estimates

namespace CoreVector

variable {J P : Type*} [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

/-- `(MEⱼ)ₓᵣ = M_{x,(j,r)}`. -/
theorem mul_sel_apply {n : Type*} (M : Matrix n (J × P) ℝ) (j : J) (x : n) (r : P) :
    (M * sel P j) x r = M x (j, r) := by
  simp [Matrix.mul_apply, sel, Fintype.sum_prod_type, ite_and]

/-- `(EⱼᵀM)ₚᵧ = M_{(j,p),y}`. -/
theorem sel_transpose_mul_apply {n : Type*} (M : Matrix (J × P) n ℝ) (j : J) (p : P) (y : n) :
    ((sel P j)ᵀ * M) p y = M (j, p) y := by
  simp [Matrix.mul_apply, sel, Fintype.sum_prod_type, ite_and]

/-- `Eⱼᵀx = xⱼ`. -/
theorem sel_transpose_mulVec (j : J) (v : J × P → ℝ) :
    (sel P j)ᵀ *ᵥ v = fun q => v (j, q) := by
  ext q
  simp [mulVec, dotProduct, sel, Fintype.sum_prod_type, ite_and]

/-- Stacked cohort estimates `μ̂ⱼₚ` (`est`) and levels `μⱼₚ` (`level`) under `Pr`: square
integrable, component `p` with mean `mₚ` in every cohort, `cov(μ̂ₓ, μ̂_y) = K_xy` and
`cov(μₓ, μ̂_y) = cov(μₓ, μ_y) = L_xy` (an estimate differs from its level by noise
uncorrelated with all levels). Only moments are assumed, no distribution. -/
structure VecEstimates (K L : Matrix (J × P) (J × P) ℝ) (m : P → ℝ) (Pr : Measure Ω) where
  /-- The estimate `μ̂ⱼₚ` of component `p` of cohort `j`. -/
  est : J × P → Ω → ℝ
  /-- The level `μⱼₚ`. -/
  level : J × P → Ω → ℝ
  est_memLp : ∀ x, MemLp (est x) 2 Pr
  level_memLp : ∀ x, MemLp (level x) 2 Pr
  est_mean : ∀ x, Pr[est x] = m x.2
  level_mean : ∀ x, Pr[level x] = m x.2
  cov_est : ∀ x y, cov[est x, est y; Pr] = K x y
  cov_level_est : ∀ x y, cov[level x, est y; Pr] = L x y
  cov_level : ∀ x y, cov[level x, level y; Pr] = L x y

namespace VecEstimates

variable {K L : Matrix (J × P) (J × P) ℝ} {m : P → ℝ} {Pr : Measure Ω}
  (E : VecEstimates K L m Pr)

/-- The stacked estimate vector `x(ω)`. -/
def vec (ω : Ω) : J × P → ℝ := fun x => E.est x ω

/-- The error `Aᵀx - μⱼ` of the linear predictor with weights `A`, as a random vector. -/
def err (A : Matrix (J × P) P ℝ) (j : J) (ω : Ω) : P → ℝ :=
  Aᵀ *ᵥ E.vec ω - fun p => E.level (j, p) ω

/-- The error covariance `E[(Y - μⱼ)(Y - μⱼ)ᵀ]` (matrix MSE) of a random vector `Y`
predicting `μⱼ`. -/
noncomputable def mse (j : J) (Y : Ω → P → ℝ) : Matrix P P ℝ :=
  fun p r => Pr[fun ω => (Y ω p - E.level (j, p) ω) * (Y ω r - E.level (j, r) ω)]

/-- The matrix GLS portfolio estimate `μ̂ = Wᵀx = Σⱼ Bⱼ μ̂ⱼ`. -/
noncomputable def portEst (ω : Ω) : P → ℝ := (glsW K)ᵀ *ᵥ E.vec ω

/-- The matrix blend `μ̂ + Z(μ̂ⱼ - μ̂)`. -/
noncomputable def blend (j : J) (Z : Matrix P P ℝ) (ω : Ω) : P → ℝ :=
  E.portEst ω + Z *ᵥ ((fun q => E.est (j, q) ω) - E.portEst ω)

/-- The blend is the linear predictor with weights `blendW K j Z = W + (Eⱼ - W)Zᵀ`. -/
theorem blend_eq (j : J) (Z : Matrix P P ℝ) (ω : Ω) :
    E.blend j Z ω = (blendW K j Z)ᵀ *ᵥ E.vec ω := by
  rw [blend, portEst, blendW, transpose_add, transpose_mul, transpose_transpose, add_mulVec,
    ← mulVec_mulVec, transpose_sub, sub_mulVec, sel_transpose_mulVec]
  rfl

variable [IsProbabilityMeasure Pr]

/-- Centring each component at its mean gives cohort estimates over `J × P` with common
mean `0` and the same covariances `K`, `L`. -/
noncomputable def centred : Core.Estimates K L 0 Pr where
  est x ω := E.est x ω - m x.2
  level x ω := E.level x ω - m x.2
  est_memLp x := (E.est_memLp x).sub (memLp_const _)
  level_memLp x := (E.level_memLp x).sub (memLp_const _)
  est_mean x := by
    rw [integral_sub ((E.est_memLp x).integrable (by norm_num)) (integrable_const _),
      E.est_mean]
    simp
  level_mean x := by
    rw [integral_sub ((E.level_memLp x).integrable (by norm_num)) (integrable_const _),
      E.level_mean]
    simp
  cov_est x y := by
    rw [covariance_sub_const_left ((E.est_memLp x).integrable (by norm_num)),
      covariance_sub_const_right ((E.est_memLp y).integrable (by norm_num)), E.cov_est]
  cov_level_est x y := by
    rw [covariance_sub_const_left ((E.level_memLp x).integrable (by norm_num)),
      covariance_sub_const_right ((E.est_memLp y).integrable (by norm_num)), E.cov_level_est]
  cov_level x y := by
    rw [covariance_sub_const_left ((E.level_memLp x).integrable (by norm_num)),
      covariance_sub_const_right ((E.level_memLp y).integrable (by norm_num)), E.cov_level]

omit [IsProbabilityMeasure Pr] [DecidableEq J] in
/-- Unbiased weights reproduce the means: `UᵀA = I` gives `Σₓ Aₓₚ m_{x₂} = mₚ`. -/
theorem sum_mul_mean {A : Matrix (J × P) P ℝ} (hA : (stack J P)ᵀ * A = 1) (p : P) :
    ∑ x, A x p * m x.2 = m p := by
  have h : ∀ q, ∑ x : J × P, (if x.2 = q then A x p else 0) = if q = p then 1 else 0 := by
    intro q
    have := congrFun (congrFun hA q) p
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [stack] using this
  calc ∑ x, A x p * m x.2 = ∑ q, ∑ x : J × P, (if x.2 = q then A x p else 0) * m q := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => ?_
        simp [ite_mul]
    _ = m p := by simp only [← sum_mul, h]; simp

omit [DecidableEq J] in
/-- An unbiased linear predictor's error is the centred one's. -/
theorem err_eq {A : Matrix (J × P) P ℝ} (hA : (stack J P)ᵀ * A = 1) (j : J) (ω : Ω) (p : P) :
    E.err A j ω p = E.centred.portLin (fun x => A x p) ω - E.centred.level (j, p) ω := by
  have h := sum_mul_mean (m := m) hA p
  simp only [err, vec, Pi.sub_apply, mulVec, dotProduct, transpose_apply, centred,
    Core.Estimates.portLin, Core.portLin, mul_sub, sum_sub_distrib] at h ⊢
  rw [h]
  ring

omit [DecidableEq J] in
/-- **The moment layer for linear predictors**: an unbiased linear predictor `Aᵀx`
(`UᵀA = I`) of `μⱼ` has error of mean `0`… -/
theorem integral_err {A : Matrix (J × P) P ℝ} (hA : (stack J P)ᵀ * A = 1) (j : J) (p : P) :
    Pr[fun ω => E.err A j ω p] = 0 := by
  simp_rw [E.err_eq hA]
  rw [integral_sub ((E.centred.memLp_portLin _).integrable (by norm_num))
    ((E.centred.level_memLp _).integrable (by norm_num)), E.centred.integral_portLin,
    E.centred.level_mean]
  simp

/-- …and true error covariance `E[(Aᵀx - μⱼ)(Aᵀx - μⱼ)ᵀ] = linMse K L j A`, for every
distribution with these moments. -/
theorem mse_linear {A : Matrix (J × P) P ℝ} (hA : (stack J P)ᵀ * A = 1) (j : J) :
    E.mse j (fun ω => Aᵀ *ᵥ E.vec ω) = linMse K L j A := by
  ext p r
  have hL := E.centred.transpose_L
  have hX : ∀ p, MemLp (fun ω => E.err A j ω p) 2 Pr := fun p => by
    simp_rw [E.err_eq hA]
    exact (E.centred.memLp_portLin _).sub (E.centred.level_memLp _)
  have key : Pr[fun ω => E.err A j ω p * E.err A j ω r]
      = cov[fun ω => E.err A j ω p, fun ω => E.err A j ω r; Pr] := by
    rw [covariance_eq_sub (hX p) (hX r), E.integral_err hA, E.integral_err hA]
    simp
  have hcov := E.centred.cov_portLin_sub_level (fun x => A x p) (fun x => A x r) (j, p) (j, r)
  simp_rw [← E.err_eq hA] at hcov
  change Pr[fun ω => E.err A j ω p * E.err A j ω r] = _
  rw [key, hcov, linMse, Matrix.mul_assoc (sel P j)ᵀ L A]
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_sel_apply, sel_transpose_mul_apply]
  congr 1
  congr 1
  · congr 1
    · simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    · simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec]
      exact sum_congr rfl fun x _ => by rw [← transpose_apply L x (j, r), hL]; ring

/-- **The true MSE of the matrix blend**: `E[(blend - μⱼ)(blend - μⱼ)ᵀ] = errVar Z` for the
moments `moments K L j`, for every distribution with these moments. -/
theorem mse_blend [Nonempty J] (hK : K.PosDef) (j : J) (Z : Matrix P P ℝ) :
    E.mse j (E.blend j Z) = (moments K L j).errVar Z := by
  rw [show E.blend j Z = fun ω => (blendW K j Z)ᵀ *ᵥ E.vec ω from funext (E.blend_eq j Z),
    E.mse_linear (stack_transpose_mul_blendW hK j Z), linMse_blendW hK E.centred.transpose_L]

/-- **The BLUP in true MSE**: among all unbiased linear predictors `Aᵀx` (`UᵀA = I`), the
weights `blupW` minimise the true error covariance in the Loewner order. -/
theorem blup_mse_optimal [Nonempty J] (hK : K.PosDef) (j : J) {A : Matrix (J × P) P ℝ}
    (hA : (stack J P)ᵀ * A = 1) :
    (E.mse j (fun ω => Aᵀ *ᵥ E.vec ω)
      - E.mse j (fun ω => (blupW K L j)ᵀ *ᵥ E.vec ω)).PosSemidef := by
  rw [E.mse_linear hA, E.mse_linear (stack_transpose_mul_blupW hK L j)]
  exact blupW_optimal hK E.centred.transpose_L j hA

/-- **The price of the matrix blend in true MSE**: the blend loses exactly
`(A - A*)ᵀK(A - A*)` against the BLUP, `A = W + (Eⱼ - W)Zᵀ`. -/
theorem mse_blend_eq_blup_add [Nonempty J] (hK : K.PosDef) (j : J) (Z : Matrix P P ℝ) :
    E.mse j (E.blend j Z) = E.mse j (fun ω => (blupW K L j)ᵀ *ᵥ E.vec ω)
      + (blendW K j Z - blupW K L j)ᵀ * K * (blendW K j Z - blupW K L j) := by
  rw [E.mse_blend hK, E.mse_linear (stack_transpose_mul_blupW hK L j)]
  exact errVar_eq_blupW_add hK E.centred.transpose_L j Z

/-- **Matrix eq. (26) in true MSE**: when `Var(μ̂ⱼ - μ̂)` is positive definite
(`moments_gap_posDef_iff`), the best credibility matrix `bestZ` (`moments_bestZ`) minimises
the true error covariance of the blend in the Loewner order. -/
theorem bestZ_mse_optimal [Nonempty J] (hK : K.PosDef) (j : J)
    (hg : (moments K L j).gap.PosDef) (Z : Matrix P P ℝ) :
    (E.mse j (E.blend j Z) - E.mse j (E.blend j (moments K L j).bestZ)).PosSemidef := by
  have hKt : Kᵀ = K := by simpa [conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  have hS : ((info K)⁻¹)ᵀ = (info K)⁻¹ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using (info_posDef hK).inv.isHermitian.eq
  rw [E.mse_blend hK, E.mse_blend hK]
  exact (moments K L j).bestZ_optimal
    (by simp [moments, transpose_mul, hKt, Matrix.mul_assoc]) hS hg.posSemidef
    (isUnit_iff_ne_zero.2 hg.det_pos.ne') Z


omit [DecidableEq J] in
/-- **The bias of a product of predictions is exact** (e.g. frequency × severity: the pure
premium). For unbiased weights `A` (`UᵀA = I`) and components `p`, `r`,
`E[(Aᵀx)ₚ(Aᵀx)ᵣ] - E[μⱼₚμⱼᵣ] = (AᵀKA)ₚᵣ - L₍ⱼₚ₎₍ⱼᵣ₎`: the covariance of the two predictions
minus that of the two levels. No delta method and no distribution: only `E[XY] = EX·EY +
cov(X, Y)`. -/
theorem integral_mul_pred_sub {A : Matrix (J × P) P ℝ} (hA : (stack J P)ᵀ * A = 1) (j : J)
    (p r : P) :
    Pr[fun ω => (Aᵀ *ᵥ E.vec ω) p * (Aᵀ *ᵥ E.vec ω) r]
        - Pr[fun ω => E.level (j, p) ω * E.level (j, r) ω]
      = (Aᵀ * K * A) p r - L (j, p) (j, r) := by
  have hpred : ∀ q, (fun ω => (Aᵀ *ᵥ E.vec ω) q)
      = fun ω => E.centred.portLin (fun x => A x q) ω + m q := by
    intro q; funext ω
    have h := sum_mul_mean (m := m) hA q
    simp only [vec, mulVec, dotProduct, transpose_apply, centred, Core.Estimates.portLin,
      Core.portLin, mul_sub, sum_sub_distrib] at h ⊢
    rw [h]; ring
  have hm : ∀ q, MemLp (fun ω => (Aᵀ *ᵥ E.vec ω) q) 2 Pr := fun q => by
    rw [hpred]; exact (E.centred.memLp_portLin _).add (memLp_const _)
  have hi : ∀ q, Pr[fun ω => (Aᵀ *ᵥ E.vec ω) q] = m q := fun q => by
    rw [hpred, integral_add ((E.centred.memLp_portLin _).integrable (by norm_num))
      (integrable_const _), E.centred.integral_portLin]
    simp
  have hc : cov[fun ω => (Aᵀ *ᵥ E.vec ω) p, fun ω => (Aᵀ *ᵥ E.vec ω) r; Pr]
      = (fun x => A x p) ⬝ᵥ (K *ᵥ fun x => A x r) := by
    rw [hpred, hpred, covariance_add_const_left
      ((E.centred.memLp_portLin _).integrable (by norm_num)),
      covariance_add_const_right ((E.centred.memLp_portLin _).integrable (by norm_num)),
      E.centred.cov_portLin]
  have e1 := covariance_eq_sub (hm p) (hm r)
  have e2 := covariance_eq_sub (E.level_memLp (j, p)) (E.level_memLp (j, r))
  rw [hc, hi, hi] at e1
  rw [E.cov_level, E.level_mean, E.level_mean] at e2
  change _ = Pr[fun ω => (Aᵀ *ᵥ E.vec ω) p * (Aᵀ *ᵥ E.vec ω) r] - _ at e1
  change _ = Pr[fun ω => E.level (j, p) ω * E.level (j, r) ω] - _ at e2
  have hq : (fun x => A x p) ⬝ᵥ (K *ᵥ fun x => A x r) = (Aᵀ * K * A) p r := by
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only at e2
  linarith [hq]

/-! ### Forecasting a combination of the components (the cohort line's next level) -/

omit [Fintype J] [Fintype P] [DecidableEq P] in
/-- `Eⱼc` (`sel P j *ᵥ c`) puts `c` on cohort `j` and `0` elsewhere. -/
theorem sel_mulVec_apply [Fintype P] [DecidableEq P] (j : J) (c : P → ℝ) (i : J) (q : P) :
    (sel P j *ᵥ c) (i, q) = if i = j then c q else 0 := by
  simp only [sel, mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  by_cases h : i = j <;> simp [h]

omit [DecidableEq J] in
/-- A sum against `Eⱼc` reads cohort `j` only: `Σₓ (Eⱼc)ₓ fₓ = Σₚ cₚ f₍ⱼ,ₚ₎`. -/
theorem sum_sel_mulVec_mul [DecidableEq J] (j : J) (c : P → ℝ) (f : J × P → ℝ) :
    ∑ x, (sel P j *ᵥ c) x * f x = ∑ p, c p * f (j, p) := by
  rw [Fintype.sum_prod_type]
  simp only [sel_mulVec_apply, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The stacked estimates and a combination `cᵀμⱼ` of cohort `j`'s levels (e.g. a cohort line's
level at the next period, `c = (1, T + 1)`) as data and target: `X = U`, `x₀ = c`, `β = m`,
`ℓ = LEⱼc`, `v = (Eⱼc)ᵀLEⱼc`. -/
noncomputable def toTarget (j : J) (c : P → ℝ) :
    Core.Target K (L *ᵥ (sel P j *ᵥ c)) ((sel P j *ᵥ c) ⬝ᵥ (L *ᵥ (sel P j *ᵥ c)))
      (stack J P) c m Pr where
  x := E.est
  Y ω := ∑ x, (sel P j *ᵥ c) x * E.level x ω
  x_memLp := E.est_memLp
  Y_memLp := memLp_finsetSum _ fun x _ => (E.level_memLp x).const_mul _
  x_mean x := by
    rw [E.est_mean]
    simp [stack, mulVec, dotProduct]
  Y_mean := by
    rw [integral_finsetSum _ fun x _ => ((E.level_memLp x).const_mul _).integrable (by norm_num)]
    simp only [integral_const_mul, E.level_mean]
    rw [sum_sel_mulVec_mul j c (fun x => m x.2)]
    rfl
  cov_x x y := E.cov_est x y
  cov_x_Y x := by
    rw [covariance_fun_sum_right (fun y => (E.level_memLp y).const_mul _) (E.est_memLp x)]
    simp only [covariance_const_mul_right]
    rw [mulVec, dotProduct]
    refine sum_congr rfl fun y _ => ?_
    rw [covariance_comm, E.cov_level_est, ← transpose_apply L x y, E.centred.transpose_L]
    ring
  var_Y := by
    generalize sel P j *ᵥ c = s
    rw [← covariance_self (memLp_finsetSum _ fun x _ =>
      (E.level_memLp x).const_mul (s x)).aestronglyMeasurable.aemeasurable,
      covariance_fun_sum_fun_sum (fun x => (E.level_memLp x).const_mul _)
        (fun y => (E.level_memLp y).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, E.cov_level, dotProduct,
      mulVec, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- **The forecast in true MSE**: for any combination `c` of the components (the line's level at
the next period, `c = (1, T + 1)`), the BLUP's forecast `cᵀ(A*ᵀx)` has the smallest actual mean
squared error for `cᵀμⱼ` among all linear predictors `dᵀx` unbiased for it (`Uᵀd = c`), for
every distribution with these moments. Not only among `cᵀ(Aᵀx)` with `UᵀA = I`: every
unbiased `d` competes. A corollary of `Core.Target.blup_mse_optimal`. -/
theorem forecast_mse_optimal [Nonempty J] (hK : K.PosDef) (j : J) (c : P → ℝ)
    {d : J × P → ℝ} (hd : (stack J P)ᵀ *ᵥ d = c) :
    Pr[fun ω => (c ⬝ᵥ ((blupW K L j)ᵀ *ᵥ E.vec ω) - c ⬝ᵥ fun p => E.level (j, p) ω) ^ 2]
      ≤ Pr[fun ω => (d ⬝ᵥ E.vec ω - c ⬝ᵥ fun p => E.level (j, p) ω) ^ 2] := by
  have hY : ∀ ω, (c ⬝ᵥ fun p => E.level (j, p) ω) = (E.toTarget j c).Y ω := fun ω => by
    simp only [toTarget]
    rw [sum_sel_mulVec_mul]
    rfl
  have hB : ∀ ω, c ⬝ᵥ ((blupW K L j)ᵀ *ᵥ E.vec ω)
      = Core.portLin (E.toTarget j c).x
          (Core.blup K (stack J P) (L *ᵥ (sel P j *ᵥ c)) c) ω := fun ω => by
    rw [← blupW_mulVec_eq_blup hK, dotProduct_mulVec, vecMul_transpose, Core.portLin]
    rfl
  simp_rw [hY, hB]
  exact (E.toTarget j c).blup_mse_optimal hK stack_mulVec_injective hd

/-- …and its error is `cᵀ linMse(A*) c`, the BLUP's error covariance read in the direction `c`. -/
theorem mse_forecast_blup [Nonempty J] (hK : K.PosDef) (j : J) (c : P → ℝ) :
    Pr[fun ω => (c ⬝ᵥ ((blupW K L j)ᵀ *ᵥ E.vec ω) - c ⬝ᵥ fun p => E.level (j, p) ω) ^ 2]
      = c ⬝ᵥ (linMse K L j (blupW K L j) *ᵥ c) := by
  have hY : ∀ ω, (c ⬝ᵥ fun p => E.level (j, p) ω) = (E.toTarget j c).Y ω := fun ω => by
    simp only [toTarget]
    rw [sum_sel_mulVec_mul]
    rfl
  have hB : ∀ ω, c ⬝ᵥ ((blupW K L j)ᵀ *ᵥ E.vec ω)
      = Core.portLin (E.toTarget j c).x (blupW K L j *ᵥ c) ω := fun ω => by
    rw [dotProduct_mulVec, vecMul_transpose, Core.portLin]
    rfl
  simp_rw [hY, hB]
  rw [(E.toTarget j c).mse_portLin
      (by rw [mulVec_mulVec, stack_transpose_mul_blupW hK, one_mulVec]),
    dotProduct_linMse_mulVec E.centred.transpose_L]

end VecEstimates

/-- The weighted spread `Σⱼ ωⱼ(β̂ⱼ - β̄)(β̂ⱼ - β̄)ᵀ`, `β̄ = Σⱼ ωⱼβ̂ⱼ`, of vector estimates. -/
noncomputable def spread (w : J → ℝ) (est : J × P → Ω → ℝ) (ω : Ω) : Matrix P P ℝ :=
  Matrix.of fun p r => ∑ j, w j * ((est (j, p) ω - ∑ k, w k * est (k, p) ω)
    * (est (j, r) ω - ∑ k, w k * est (k, r) ω))

/-- The corrected moment estimate
`Λ̂ = (Σⱼ ωⱼ(β̂ⱼ - β̄)(β̂ⱼ - β̄)ᵀ - Σⱼ ωⱼN̂ⱼⱼ + Σᵢ Σₖ ωᵢωₖN̂ᵢₖ) / (1 - Σⱼ ωⱼ²)`, with an
estimate `N̂` of the noise covariance within and between cohorts. -/
noncomputable def correctedLambda (w : J → ℝ) (est : J × P → Ω → ℝ)
    (Nh : Ω → J → J → Matrix P P ℝ) (ω : Ω) : Matrix P P ℝ :=
  (1 - ∑ j, w j ^ 2)⁻¹ • (spread w est ω - ∑ j, w j • Nh ω j j
    + ∑ i, ∑ k, (w i * w k) • Nh ω i k)

omit [DecidableEq J] [Fintype P] [DecidableEq P] in
/-- Each entry of the spread is integrable. -/
theorem integrable_spread {Pr : Measure Ω} (w : J → ℝ) {est : J × P → Ω → ℝ}
    (hL2 : ∀ x, MemLp (est x) 2 Pr) (p r : P) :
    Integrable (fun ω => spread w est ω p r) Pr := by
  have hm : ∀ j q, MemLp (fun ω => est (j, q) ω - ∑ k, w k * est (k, q) ω) 2 Pr := fun j q =>
    (hL2 _).sub (memLp_finsetSum _ fun k _ => (hL2 (k, q)).const_mul (w k))
  simp only [spread, Matrix.of_apply]
  exact integrable_finsetSum _ fun j _ => ((hm j p).integrable_mul (hm j r)).const_mul (w j)

omit [Fintype P] [DecidableEq P] in
/-- **The expected weighted spread when the cohorts' means and covariances differ.** Random
vectors `β̂ⱼ` (`est (j, p)`), square integrable, with means `bⱼ` and any covariance
`cov(β̂ⱼₚ, β̂ᵢᵣ) = (Nⱼᵢ)ₚᵣ`. For weights with `Σⱼ ωⱼ = 1` and `b̄ = Σⱼ ωⱼbⱼ`,
`E Σⱼ ωⱼ(β̂ⱼ - β̄)(β̂ⱼ - β̄)ᵀ = Σⱼ ωⱼNⱼⱼ - Σᵢ Σₖ ωᵢωₖNᵢₖ + Σⱼ ωⱼ(bⱼ - b̄)(bⱼ - b̄)ᵀ`:
the spread of the means adds to the spread of the noise. Only moments. -/
theorem integral_spread_eq {Pr : Measure Ω} [IsProbabilityMeasure Pr] (est : J × P → Ω → ℝ)
    (b : J → P → ℝ) (N : J → J → Matrix P P ℝ)
    (hL2 : ∀ x, MemLp (est x) 2 Pr) (hmean : ∀ j p, Pr[est (j, p)] = b j p)
    (hcov : ∀ j i p r, cov[est (j, p), est (i, r); Pr] = N j i p r)
    (w : J → ℝ) (hw : ∑ j, w j = 1) :
    Matrix.of (fun p r => Pr[fun ω => spread w est ω p r])
      = ∑ j, w j • N j j - ∑ i, ∑ k, (w i * w k) • N i k
        + ∑ j, w j • vecMulVec (b j - ∑ k, w k • b k) (b j - ∑ k, w k • b k) := by
  ext p r
  set a : J → J → ℝ := fun j k => (if k = j then 1 else 0) - w k with ha
  have hD : ∀ j q ω, est (j, q) ω - ∑ k, w k * est (k, q) ω = ∑ k, a j k * est (k, q) ω := by
    intro j q ω; simp [ha, sub_mul, sum_sub_distrib, ite_mul]
  have hm : ∀ j q, MemLp (fun ω => ∑ k, a j k * est (k, q) ω) 2 Pr := fun j q =>
    memLp_finsetSum _ fun k _ => (hL2 (k, q)).const_mul (a j k)
  have hE : ∀ j q, Pr[fun ω => ∑ k, a j k * est (k, q) ω] = b j q - ∑ k, w k * b k q := by
    intro j q
    rw [integral_finsetSum _ fun k _ => ((hL2 (k, q)).integrable (by norm_num)).const_mul _]
    simp only [integral_const_mul, hmean]
    simp [ha, sub_mul, sum_sub_distrib, ite_mul]
  have hc : ∀ j, Pr[fun ω => (∑ k, a j k * est (k, p) ω) * ∑ k, a j k * est (k, r) ω]
      = ∑ k, ∑ l, a j k * a j l * N k l p r
        + (b j p - ∑ k, w k * b k p) * (b j r - ∑ k, w k * b k r) := by
    intro j
    have e := covariance_eq_sub (hm j p) (hm j r)
    rw [covariance_fun_sum_fun_sum' (fun k _ => (hL2 (k, p)).const_mul (a j k))
      (fun l _ => (hL2 (l, r)).const_mul (a j l)), hE, hE] at e
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov] at e
    rw [eq_sub_iff_add_eq] at e
    simp only [Pi.mul_apply] at e
    rw [← e]
    congr 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [spread, Matrix.of_apply]
  simp_rw [hD]
  rw [integral_finsetSum (μ := Pr) univ
    (f := fun j ω => w j * ((∑ k, a j k * est (k, p) ω) * ∑ k, a j k * est (k, r) ω))
    fun j _ => ((hm j p).integrable_mul (hm j r)).const_mul (w j)]
  simp only [integral_const_mul, hc]
  have hcoef : ∀ k l, ∑ j, w j * a j k * a j l = (if k = l then w k else 0) - w k * w l := by
    intro k l
    simp only [ha, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, one_mul, mul_one,
      zero_mul, mul_zero, ← sum_mul, hw]
    by_cases h : k = l
    · subst h; simp
    · simp [h]; ring
  have hN : ∑ j, w j * ∑ k, ∑ l, a j k * a j l * N k l p r
      = ∑ j, w j * N j j p r - ∑ i, ∑ k, w i * w k * N i k p r := by
    simp only [mul_sum]
    rw [sum_comm]
    rw [sum_congr rfl fun k _ => sum_comm]
    simp only [← mul_assoc, ← sum_mul, hcoef, sub_mul, sum_sub_distrib, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
  simp only [mul_add, sum_add_distrib, hN, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]

omit [Fintype P] [DecidableEq P] in
/-- **The expected weighted spread of vector estimates** (S67's corrected moment identity for
`Λ̂`). Random vectors `β̂ⱼ` (`est (j, p)`), square integrable with a common mean `b`, and
`cov(β̂ⱼₚ, β̂ᵢᵣ) = δⱼᵢΛₚᵣ + (Nⱼᵢ)ₚᵣ`: the cohorts' own variation `Λ` plus any noise covariance
`N`, within and between cohorts. For weights `ω` with `Σⱼ ωⱼ = 1` and `β̄ = Σⱼ ωⱼβ̂ⱼ`,
`E Σⱼ ωⱼ(β̂ⱼ - β̄)(β̂ⱼ - β̄)ᵀ = (1 - Σⱼ ωⱼ²)Λ + Σⱼ ωⱼNⱼⱼ - Σᵢ Σₖ ωᵢωₖNᵢₖ`. So the corrected
`Λ̂ = (S - Σⱼ ωⱼN̂ⱼⱼ + Σᵢ Σₖ ωᵢωₖN̂ᵢₖ) / (1 - Σⱼ ωⱼ²)` is unbiased for every noise covariance
`N` it is given unbiased estimates of. Only moments, no distribution. -/
theorem integral_spread {Pr : Measure Ω} [IsProbabilityMeasure Pr] (est : J × P → Ω → ℝ)
    (b : P → ℝ) (Λ : Matrix P P ℝ) (N : J → J → Matrix P P ℝ)
    (hL2 : ∀ x, MemLp (est x) 2 Pr) (hmean : ∀ x, Pr[est x] = b x.2)
    (hcov : ∀ j i p r, cov[est (j, p), est (i, r); Pr] = (if j = i then Λ p r else 0) + N j i p r)
    (w : J → ℝ) (hw : ∑ j, w j = 1) :
    Matrix.of (fun p r => Pr[fun ω => ∑ j, w j * ((est (j, p) ω - ∑ k, w k * est (k, p) ω)
        * (est (j, r) ω - ∑ k, w k * est (k, r) ω))])
      = (1 - ∑ j, w j ^ 2) • Λ + ∑ j, w j • N j j - ∑ i, ∑ k, (w i * w k) • N i k := by
  have h := integral_spread_eq est (fun _ => b) (fun j i => (if j = i then Λ else 0) + N j i) hL2
    (fun j p => hmean (j, p)) (fun j i p r => by rw [hcov]; split_ifs <;> simp) w hw
  simp only [spread, Matrix.of_apply] at h
  rw [h]
  have hb : b - ∑ k, w k • b = 0 := by rw [← sum_smul, hw, one_smul, sub_self]
  simp only [hb, vecMulVec_zero, smul_zero, sum_const_zero, add_zero]
  simp only [ite_true, smul_add,
    sum_add_distrib, smul_ite, smul_zero, sum_ite_eq, mem_univ, sq, ← sum_smul, sub_smul, one_smul]
  rw [hw, one_smul]
  abel

omit [DecidableEq J] [Fintype P] [DecidableEq P] in
/-- The mean of the corrected moment `Λ̂` for any estimates: with integrable `N̂ᵢₖ` of mean `Nᵢₖ`,
`E Λ̂ = (E Σⱼ ωⱼ(β̂ⱼ - β̄)(β̂ⱼ - β̄)ᵀ - Σⱼ ωⱼNⱼⱼ + Σᵢ Σₖ ωᵢωₖNᵢₖ) / (1 - Σⱼ ωⱼ²)`. -/
theorem integral_correctedLambda_eq {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {est : J × P → Ω → ℝ} (hL2 : ∀ x, MemLp (est x) 2 Pr) (w : J → ℝ)
    (Nh : Ω → J → J → Matrix P P ℝ) (N : J → J → Matrix P P ℝ)
    (hNi : ∀ i k p r, Integrable (fun ω => Nh ω i k p r) Pr)
    (hN : ∀ i k p r, Pr[fun ω => Nh ω i k p r] = N i k p r) :
    Matrix.of (fun p r => Pr[fun ω => correctedLambda w est Nh ω p r])
      = (1 - ∑ j, w j ^ 2)⁻¹ • (Matrix.of (fun p r => Pr[fun ω => spread w est ω p r])
          - ∑ j, w j • N j j + ∑ i, ∑ k, (w i * w k) • N i k) := by
  ext p r
  have iB : Integrable (fun ω => ∑ j, w j * Nh ω j j p r) Pr :=
    integrable_finsetSum _ fun j _ => (hNi j j p r).const_mul _
  have iC : Integrable (fun ω => ∑ i, ∑ k, w i * w k * Nh ω i k p r) Pr :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hNi i k p r).const_mul _
  have hB : Pr[fun ω => ∑ j, w j * Nh ω j j p r] = ∑ j, w j * N j j p r := by
    rw [integral_finsetSum _ fun j _ => (hNi j j p r).const_mul _]
    simp only [integral_const_mul, hN]
  have hC : Pr[fun ω => ∑ i, ∑ k, w i * w k * Nh ω i k p r] = ∑ i, ∑ k, w i * w k * N i k p r := by
    rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun k _ => (hNi i k p r).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => (hNi i k p r).const_mul _]
    simp only [integral_const_mul, hN]
  simp only [Matrix.of_apply, correctedLambda, Matrix.smul_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.sum_apply, smul_eq_mul]
  have iAB : Integrable (fun ω => spread w est ω p r - ∑ j, w j * Nh ω j j p r) Pr :=
    (integrable_spread w hL2 p r).sub iB
  rw [integral_const_mul, integral_add iAB iC,
    integral_sub (integrable_spread w hL2 p r) iB, hB, hC]

omit [Fintype P] [DecidableEq P] in
/-- **The corrected moment `Λ̂` is unbiased** for any noise covariance between cohorts:
with estimates `β̂ⱼ` as in `integral_spread`, weights `Σⱼ ωⱼ = 1` with `Σⱼ ωⱼ² ≠ 1`, and any
integrable estimates `N̂ᵢₖ` with `E N̂ᵢₖ = Nᵢₖ`, `E Λ̂ = Λ`. No distribution, and nothing on how
`N̂` is built beyond its mean. -/
theorem integral_correctedLambda {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    (est : J × P → Ω → ℝ) (b : P → ℝ) (Λ : Matrix P P ℝ) (N : J → J → Matrix P P ℝ)
    (hL2 : ∀ x, MemLp (est x) 2 Pr) (hmean : ∀ x, Pr[est x] = b x.2)
    (hcov : ∀ j i p r, cov[est (j, p), est (i, r); Pr] = (if j = i then Λ p r else 0) + N j i p r)
    (w : J → ℝ) (hw : ∑ j, w j = 1) (hw2 : ∑ j, w j ^ 2 ≠ 1)
    (Nh : Ω → J → J → Matrix P P ℝ) (hNi : ∀ i k p r, Integrable (fun ω => Nh ω i k p r) Pr)
    (hN : ∀ i k p r, Pr[fun ω => Nh ω i k p r] = N i k p r) :
    Matrix.of (fun p r => Pr[fun ω => correctedLambda w est Nh ω p r]) = Λ := by
  have hS := integral_spread est b Λ N hL2 hmean hcov w hw
  rw [integral_correctedLambda_eq hL2 w Nh N hNi hN]
  simp only [spread, Matrix.of_apply]
  rw [hS, show ∀ A B C : Matrix P P ℝ, A + B - C - B + C = A from fun A B C => by abel, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hw2)), one_smul]

end CoreVector

end Credibility
