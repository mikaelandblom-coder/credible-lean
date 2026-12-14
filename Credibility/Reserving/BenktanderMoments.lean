import Credibility.Reserving.Benktander
import Credibility.Moments.CoreMoments
/-!
# The moment layer for the Benktander blend (Finding 76, distribution-free)

`Benktander.lean` takes the six second moments of chain ladder `CL = R / p`,
Bornhuetter–Ferguson `BF = R + (1 - p) μ` and the ultimate `U = R + V` as given numbers
(`Benktander.moments p r c v`). Here they become actual moments: for **any**
square-integrable `R`, `V` with `Var R = r`, `Cov(R, V) = c`, `Var V = v` they are the
variances and covariances of `CL`, `BF`, `U` (`var_cl`, …, `cov_bf_ult`), each from one
generic lemma for affine combinations (`ProbabilityTheory.covariance_affine_affine`). With
`E R = p μ`, `E V = (1 - p) μ` the blend's mean squared error is `errVar` (`mse_blend`, via
`BlendMoments.integral_sq_blend_sub`), so `Z*` minimises the true error among blends
(`bestZ_mse_optimal`) and among all affine predictors `μ + β (R - p μ)`
(`bestZ_mse_le_affine`). With the noise adding to the ultimate (`R = pU + ε`,
`V = (1 - p)U + η`, all uncorrelated), CL's error is uncorrelated with the level and, under
proportional variance, with the ultimate, while BF's is not (`cov_clErr_level`, `cov_clErr_ult`,
`cov_bfErr_level`; Finding 89, T6). No distribution is assumed.
-/

open MeasureTheory ProbabilityTheory

namespace Credibility
namespace Benktander

section Affine
variable {Ω : Type*}

/-- Chain ladder `R / p`. -/
noncomputable def cl (p : ℝ) (R : Ω → ℝ) : Ω → ℝ := fun ω => R ω / p

/-- Bornhuetter–Ferguson `R + (1 - p) μ`. -/
noncomputable def bf (p μ : ℝ) (R : Ω → ℝ) : Ω → ℝ := fun ω => R ω + (1 - p) * μ

/-- The ultimate `U = R + V`. -/
def ult (R V : Ω → ℝ) : Ω → ℝ := fun ω => R ω + V ω

variable (R V : Ω → ℝ)

/-- CL, BF and `U` as affine combinations `a R + b V + k`. -/
lemma cl_eq (p : ℝ) : cl p R = fun ω => p⁻¹ * R ω + 0 * V ω + 0 := by
  funext ω; simp [cl, div_eq_inv_mul]

lemma bf_eq (p μ : ℝ) : bf p μ R = fun ω => 1 * R ω + 0 * V ω + (1 - p) * μ := by
  funext ω; simp [bf]

lemma ult_eq : ult R V = fun ω => 1 * R ω + 1 * V ω + 0 := by
  funext ω; simp [ult]

end Affine

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R V : Ω → ℝ}

lemma memLp_affine (hR : MemLp R 2 P) (hV : MemLp V 2 P) (a b k : ℝ) :
    MemLp (fun ω => a * R ω + b * V ω + k) 2 P :=
  ((hR.const_mul a).add (hV.const_mul b)).add (memLp_const k)

section Moments
variable {p r c v : ℝ} (μ : ℝ) (hR : MemLp R 2 P) (hV : MemLp V 2 P)
  (hr : Var[R; P] = r) (hc : cov[R, V; P] = c) (hv : Var[V; P] = v)
include hR hV hr hc hv

/-- The variance of an affine combination, from `Var R`, `cov(R, V)`, `Var V`. -/
lemma var_affine (a b k : ℝ) :
    Var[fun ω => a * R ω + b * V ω + k; P] = a * a * r + (a * b + b * a) * c + b * b * v := by
  rw [← covariance_self (memLp_affine hR hV a b k).aestronglyMeasurable.aemeasurable,
    covariance_affine_affine hR hV, hr, hc, hv]

theorem var_cl : Var[cl p R; P] = (moments p r c v).varCohort := by
  rw [cl_eq R V, var_affine hR hV hr hc hv, moments]; field_simp; ring

theorem var_bf : Var[bf p μ R; P] = (moments p r c v).varPortfolio := by
  rw [bf_eq R V, var_affine hR hV hr hc hv, moments]; ring

theorem var_ult : Var[ult R V; P] = (moments p r c v).varTarget := by
  rw [ult_eq R V, var_affine hR hV hr hc hv, moments]; ring

theorem cov_cl_bf : cov[cl p R, bf p μ R; P] = (moments p r c v).covEst := by
  rw [cl_eq R V, bf_eq R V, covariance_affine_affine hR hV, hr, hc, hv, moments]
  field_simp; ring

theorem cov_cl_ult : cov[cl p R, ult R V; P] = (moments p r c v).covCohortTarget := by
  rw [cl_eq R V, ult_eq R V, covariance_affine_affine hR hV, hr, hc, hv, moments]
  field_simp; ring

theorem cov_bf_ult : cov[bf p μ R, ult R V; P] = (moments p r c v).covPortfolioTarget := by
  rw [bf_eq R V, ult_eq R V, covariance_affine_affine hR hV, hr, hc, hv, moments]; ring

variable (hp : p ≠ 0) (hRm : P[R] = p * μ) (hVm : P[V] = (1 - p) * μ)
include hp hRm hVm

/-- **The blend's mean squared error is `errVar`**: for any square-integrable `R`, `V` with
`E R = p μ`, `E V = (1 - p) μ` and second moments `r`, `c`, `v`,
`E[(Z · CL + (1 - Z) · BF - U)²] = (moments p r c v).errVar Z`. -/
theorem mse_blend (z : ℝ) :
    P[fun ω => (z * cl p R ω + (1 - z) * bf p μ R ω - ult R V ω) ^ 2]
      = (moments p r c v).errVar z := by
  have hRi : Integrable R P := hR.integrable (by norm_num)
  have hVi : Integrable V P := hV.integrable (by norm_num)
  refine (moments p r c v).integral_sq_blend_sub (μ := μ) ?_ ?_ ?_ ?_ ?_ ?_
    (var_cl hR hV hr hc hv) (var_bf μ hR hV hr hc hv) (var_ult hR hV hr hc hv)
    (cov_cl_bf μ hR hV hr hc hv) (cov_cl_ult hR hV hr hc hv) (cov_bf_ult μ hR hV hr hc hv) z
  · rw [cl_eq R V]; exact memLp_affine hR hV _ _ _
  · rw [bf_eq R V]; exact memLp_affine hR hV _ _ _
  · rw [ult_eq R V]; exact memLp_affine hR hV _ _ _
  · simp only [cl]; rw [integral_div, hRm]; field_simp
  · simp only [bf]; rw [integral_add hRi (integrable_const _), hRm]; simp; ring
  · simp only [ult]; rw [integral_add hRi hVi, hRm, hVm]; ring

/-- **`Z*` minimises the true mean squared error** among blends of CL and BF. -/
theorem bestZ_mse_optimal (hp1 : p ≠ 1) (hr0 : 0 < r) (z : ℝ) :
    P[fun ω => ((moments p r c v).bestZ * cl p R ω + (1 - (moments p r c v).bestZ) * bf p μ R ω
        - ult R V ω) ^ 2]
      ≤ P[fun ω => (z * cl p R ω + (1 - z) * bf p μ R ω - ult R V ω) ^ 2] := by
  rw [mse_blend μ hR hV hr hc hv hp hRm hVm, mse_blend μ hR hV hr hc hv hp hRm hVm]
  exact bestZ_optimal hp hp1 hr0 c v z

/-- **…and among all affine predictors `μ + β (R - p μ)` with mean `μ`**: the blend at `Z*` is
the BLUP of the ultimate given the reported amount (prior mean known). -/
theorem bestZ_mse_le_affine (hp1 : p ≠ 1) (hr0 : 0 < r) (β : ℝ) :
    P[fun ω => ((moments p r c v).bestZ * cl p R ω + (1 - (moments p r c v).bestZ) * bf p μ R ω
        - ult R V ω) ^ 2]
      ≤ P[fun ω => (μ + β * (R ω - p * μ) - ult R V ω) ^ 2] := by
  have h : (fun ω => (μ + β * (R ω - p * μ) - ult R V ω) ^ 2)
      = fun ω => ((p * (β - 1) / (1 - p)) * cl p R ω
          + (1 - p * (β - 1) / (1 - p)) * bf p μ R ω - ult R V ω) ^ 2 := by
    funext ω; simp only [cl, bf]; rw [affine_eq_blend hp hp1]
  rw [h]
  exact bestZ_mse_optimal μ hR hV hr hc hv hp hRm hVm hp1 hr0 _

end Moments

section NoiseAdd
variable {U ε η : Ω → ℝ} {p τ2 σ2 σV2 : ℝ} (μ : ℝ)
  (hU : MemLp U 2 P) (hε : MemLp ε 2 P) (hη : MemLp η 2 P)
  (hτ : Var[U; P] = τ2) (hσ : Var[ε; P] = σ2) (hσV : Var[η; P] = σV2)
  (hUε : cov[U, ε; P] = 0) (hUη : cov[U, η; P] = 0) (hεη : cov[ε, η; P] = 0)
  (hRe : R = fun ω => p * U ω + ε ω) (hVe : V = fun ω => (1 - p) * U ω + η ω)
include hU hε hη hτ hσ hσV hUε hUη hεη hRe hVe

omit hRe hVe in
/-- Three-variable form of the errors and the target (`U`, `ε`, `η`). -/
lemma cov_affine_noise (a b c k a' b' c' k' : ℝ) :
    cov[fun ω => a * U ω + b * ε ω + c * η ω + k,
        fun ω => a' * U ω + b' * ε ω + c' * η ω + k'; P]
      = a * a' * τ2 + b * b' * σ2 + c * c' * σV2 := by
  rw [covariance_affine_affine₃ hU hε hη, hτ, hσ, hσV, hUε, hUη, hεη]; ring

/-- **The chain-ladder error is uncorrelated with the level** when the noise adds to the
ultimate (`R = pU + ε`, `V = (1 - p)U + η`, all uncorrelated): `Cov(CL - (R + V), U) = 0`
(`notes/ultimates-pricing.md` §3, Finding 89, target T6). -/
theorem cov_clErr_level (hp : p ≠ 0) :
    cov[fun ω => cl p R ω - ult R V ω, U; P] = 0 := by
  have e1 : (fun ω => cl p R ω - ult R V ω)
      = fun ω => 0 * U ω + ((1 - p) / p) * ε ω + (-1) * η ω + 0 := by
    funext ω; subst hRe hVe; simp only [cl, ult]; field_simp; ring
  rw [e1]
  convert cov_affine_noise hU hε hη hτ hσ hσV hUε hUη hεη _ _ _ _ 1 0 0 0 using 2
  · funext ω; ring
  · ring

/-- **…and with the ultimate**: `Cov(CL - (R + V), R + V) = ((1 - p)/p) σ² - σV²`, which is `0`
under proportional variance `σV² = ((1 - p)/p) σ²`; then CL's error is pure noise and adding
its squared standard error to the process variance is exact (T6). -/
theorem cov_clErr_ult (hp : p ≠ 0) :
    cov[fun ω => cl p R ω - ult R V ω, ult R V; P] = (1 - p) / p * σ2 - σV2 := by
  have e1 : (fun ω => cl p R ω - ult R V ω)
      = fun ω => 0 * U ω + ((1 - p) / p) * ε ω + (-1) * η ω + 0 := by
    funext ω; subst hRe hVe; simp only [cl, ult]; field_simp; ring
  have e2 : ult R V = fun ω => 1 * U ω + 1 * ε ω + 1 * η ω + 0 := by
    funext ω; subst hRe hVe; simp only [ult]; ring
  rw [e1, e2, cov_affine_noise hU hε hη hτ hσ hσV hUε hUη hεη]; ring

/-- **The BF error (known prior `μ`) is correlated with the level**:
`Cov(BF - (R + V), U) = -(1 - p) τ²`, so treating BF as an unbiased observation of the
level pulls towards the prior twice (T6). -/
theorem cov_bfErr_level :
    cov[fun ω => bf p μ R ω - ult R V ω, U; P] = -(1 - p) * τ2 := by
  have e1 : (fun ω => bf p μ R ω - ult R V ω)
      = fun ω => (-(1 - p)) * U ω + 0 * ε ω + (-1) * η ω + (1 - p) * μ := by
    funext ω; subst hRe hVe; simp only [bf, ult]; ring
  rw [e1]
  convert cov_affine_noise hU hε hη hτ hσ hσV hUε hUη hεη _ _ _ _ 1 0 0 0 using 2
  · funext ω; ring
  · ring

end NoiseAdd

section Level
/-! ### Bornhuetter–Ferguson against the level (journal article, Prop 9.2)

A chain-ladder ultimate `Û` of one row with level `μⱼ`, error `Û - μⱼ` of variance `v` and
uncorrelated with `μⱼ`, `Var μⱼ = τ²`, prior `μ` known: `Û^BF = pÛ + (1 - p)μ`. -/
variable {Uh L : Ω → ℝ} {p v τ2 : ℝ} (μ : ℝ) (hU : MemLp Uh 2 P) (hL : MemLp L 2 P)
  (hv : Var[fun ω => Uh ω - L ω; P] = v) (hτ : Var[L; P] = τ2)
  (hc : cov[fun ω => Uh ω - L ω, L; P] = 0)
include hU hL hv hτ hc

/-- The BF error as an affine combination of the chain-ladder error `Û - μⱼ` and the level. -/
lemma bf_sub_level_eq :
    (fun ω => p * Uh ω + (1 - p) * μ - L ω)
      = fun ω => p * (Uh ω - L ω) + (-(1 - p)) * L ω + (1 - p) * μ := by
  funext ω; ring

/-- **The BF error is correlated with the level** (journal article, Prop 9.2(i)):
`cov(Û^BF - μⱼ, μⱼ) = -(1 - p)τ²`. -/
theorem cov_bf_sub_level :
    cov[fun ω => p * Uh ω + (1 - p) * μ - L ω, L; P] = -(1 - p) * τ2 := by
  have hE : MemLp (fun ω => Uh ω - L ω) 2 P := hU.sub hL
  rw [bf_sub_level_eq μ hU hL hv hτ hc]
  have key := covariance_affine_affine (P := P) hE hL p (-(1 - p)) ((1 - p) * μ) 0 1 0
  beta_reduce at key
  rw [show (fun ω => 0 * (Uh ω - L ω) + 1 * L ω + 0) = L by funext ω; ring] at key
  rw [key, hc, hτ]; ring

/-- **The variance of the BF error** (journal article, Prop 9.2(i)):
`V_BF = Var(Û^BF - μⱼ) = p²v + (1 - p)²τ²`. -/
theorem var_bf_sub_level :
    Var[fun ω => p * Uh ω + (1 - p) * μ - L ω; P] = p ^ 2 * v + (1 - p) ^ 2 * τ2 := by
  have hE : MemLp (fun ω => Uh ω - L ω) 2 P := hU.sub hL
  rw [bf_sub_level_eq μ hU hL hv hτ hc]
  have key := covariance_affine_affine (P := P) hE hL p (-(1 - p)) ((1 - p) * μ) p (-(1 - p))
    ((1 - p) * μ)
  beta_reduce at key
  rw [← covariance_self (memLp_affine hE hL _ _ _).aestronglyMeasurable.aemeasurable]
  beta_reduce
  rw [key, hv, hc, hτ]
  ring

end Level

end Benktander
end Credibility
