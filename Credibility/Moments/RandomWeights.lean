import Credibility.Moments.CoreMoments
import Credibility.HigherMoments.Cumulants
import Credibility.ForMathlib.Probability.CondExp
import Credibility.ForMathlib.BigOperators.Chebyshev
/-!
# Random weights: where the bias of a fitted blend comes from (extension, distribution-free)

A fitted blend uses weights `d̂` estimated from the same data as the estimates `μ̂ᵢ` they weight.
For the moments of `Core.Estimates` (any random `μ̂ᵢ`, `μⱼ` with common mean `μ`), two exact facts,
with no distribution assumed (Finding 35):

* (a) If `d̂ᵀ1 = 1` in every draw, the bias for cohort `j` is
  `E(d̂ᵀμ̂ - μⱼ) = Σᵢ cov(d̂ᵢ, μ̂ᵢ)` (`Estimates.integral_randomLin_sub`). So a fit is biased exactly
  when its weights covary with the estimates they weight; fixed weights never are.
* (b) If a fit is exposure balanced, `Σⱼ uⱼ θ̂ⱼ = Σⱼ uⱼ μ̂ⱼ` in every draw (as Bühlmann–Straub
  is, `bs_balance`, and the balanced corrections `Estimates.correct`), its portfolio bias
  `E Σⱼ uⱼ(θ̂ⱼ - μⱼ)` is `0`, however `θ̂` is built (`Estimates.integral_portfolio_sub_of_balanced`).

How large the covariances in (a) are is a third-moment question (Finding 35 (c), first order):
`0` under symmetric noise (`PlugInSymmetric.lean`), negative under right skew. Its ingredient, the
exact `cov(σ̂², μ̂)` under skew, is `Cumulants.covariance_resVar_mean`.

Finding 117 (weights that see the level): if each weight is known to a σ-algebra given which its
cohort's noise is centred (not independent: the noise scale may depend on the level), the bias is
`Σᵢ cov(d̂ᵢ, μᵢ)` (`Estimates.integral_randomLin_sub_of_condExp`). For weights that tilt fixed ones
by factors `gᵢ`, it is the expected weighted Chebyshev pair sum of `g` against the levels, `≤ 0`
when they are oppositely ordered (`Estimates.integral_randomLin_tilt_sub_nonpos`) and `0` iff the
tilt is a.s. flat on cohorts of different level (`Estimates.integral_randomLin_tilt_sub_eq_zero_iff`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core
namespace Estimates

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J] {K L : Matrix J J ℝ} {μ : ℝ}
  {P : Measure Ω} (E : Estimates K L μ P)

/-- The estimate `d̂ᵀμ̂ = Σᵢ d̂ᵢ μ̂ᵢ` with random weights `d̂ : Ω → J → ℝ`. -/
def randomLin (dh : Ω → J → ℝ) (ω : Ω) : ℝ := ∑ i, dh ω i * E.est i ω

variable [IsProbabilityMeasure P]

/-- **Finding 35 (a): the bias of random weights.** If the weights `d̂` are square integrable
and sum to one in every draw, then `E(d̂ᵀμ̂ - μⱼ) = Σᵢ cov(d̂ᵢ, μ̂ᵢ)`, for every distribution
with the moments of `Core.Estimates`. -/
theorem integral_randomLin_sub (dh : Ω → J → ℝ) (hdh : ∀ i, MemLp (fun ω => dh ω i) 2 P)
    (hsum : ∀ ω, ∑ i, dh ω i = 1) (j : J) :
    P[fun ω => E.randomLin dh ω - E.level j ω] = ∑ i, cov[fun ω => dh ω i, E.est i; P] := by
  have hint : ∀ i, Integrable (fun ω => dh ω i * E.est i ω) P := fun i =>
    (hdh i).integrable_mul (E.est_memLp i)
  -- `Σᵢ E d̂ᵢ = E Σᵢ d̂ᵢ = 1`.
  have hone : ∑ i, P[fun ω => dh ω i] = 1 := by
    rw [← integral_finsetSum _ fun i _ => (hdh i).integrable (by norm_num)]
    simp [hsum]
  have hcov : ∀ i, cov[fun ω => dh ω i, E.est i; P]
      = P[fun ω => dh ω i * E.est i ω] - P[fun ω => dh ω i] * μ := fun i => by
    rw [covariance_eq_sub (hdh i) (E.est_memLp i), E.est_mean]; rfl
  unfold randomLin
  rw [integral_sub (integrable_finsetSum _ fun i _ => hint i)
      ((E.level_memLp j).integrable (by norm_num)),
    integral_finsetSum _ fun i _ => hint i, E.level_mean]
  simp only [hcov, sum_sub_distrib, ← sum_mul, hone, one_mul]

/-- **Finding 35 (b): an exposure-balanced fit is unbiased at the portfolio level.** If the
fitted levels `θ̂` satisfy `Σⱼ uⱼ θ̂ⱼ = Σⱼ uⱼ μ̂ⱼ` in every draw, then
`E Σⱼ uⱼ(θ̂ⱼ - μⱼ) = 0`, however `θ̂` is built from the data and for every distribution with the
moments of `Core.Estimates`. -/
theorem integral_portfolio_sub_of_balanced (u : J → ℝ) (θh : J → Ω → ℝ)
    (hbal : ∀ ω, ∑ j, u j * θh j ω = ∑ j, u j * E.est j ω) :
    P[fun ω => ∑ j, u j * (θh j ω - E.level j ω)] = 0 := by
  have hpt : (fun ω => ∑ j, u j * (θh j ω - E.level j ω))
      = fun ω => ∑ j, (u j * E.est j ω - u j * E.level j ω) := by
    funext ω
    rw [sum_sub_distrib, ← hbal ω, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hint : ∀ j, Integrable (fun ω => u j * E.est j ω - u j * E.level j ω) P := fun j =>
    (((E.est_memLp j).const_mul (u j)).integrable (by norm_num)).sub
      (((E.level_memLp j).const_mul (u j)).integrable (by norm_num))
  rw [hpt, integral_finsetSum _ fun j _ => hint j]
  refine sum_eq_zero fun j _ => ?_
  rw [integral_sub (((E.est_memLp j).const_mul (u j)).integrable (by norm_num))
      (((E.level_memLp j).const_mul (u j)).integrable (by norm_num)),
    integral_const_mul, integral_const_mul, E.est_mean, E.level_mean, sub_self]

/-- **Weights driven by fitted variances.** If the weights are affine in random statistics,
`d̂ᵢ = aᵢ + bᵢσ̂ᵢ²` (a fitted variance, say), with `Σᵢ d̂ᵢ = 1` in every draw, the bias of
Finding 35 (a) is `E(d̂ᵀμ̂ - μⱼ) = Σᵢ bᵢ cov(σ̂ᵢ², μ̂ᵢ)`. -/
theorem integral_randomLin_affine_sub (σh : J → Ω → ℝ) (a b : J → ℝ)
    (hσ : ∀ i, MemLp (σh i) 2 P) (hsum : ∀ ω, ∑ i, (a i + b i * σh i ω) = 1) (j : J) :
    P[fun ω => E.randomLin (fun ω i => a i + b i * σh i ω) ω - E.level j ω]
      = ∑ i, b i * cov[σh i, E.est i; P] := by
  have hdh : ∀ i, MemLp (fun ω => a i + b i * σh i ω) 2 P := fun i =>
    (memLp_const (a i)).add ((hσ i).const_mul (b i))
  rw [E.integral_randomLin_sub (fun ω i => a i + b i * σh i ω) hdh hsum]
  refine sum_congr rfl fun i _ => ?_
  rw [covariance_const_add_left (((hσ i).const_mul _).integrable one_le_two),
    covariance_const_mul_left]

/-- **Finding 35 (c), the bias of variance-driven weights, exactly.** Let each cohort's estimate be
a weighted mean `μ̂ᵢ = Σₛ wᵢₛXᵢₛ` (`Σₛ wᵢₛ = 1`) of cells `Xᵢₜ = Lᵢ + eᵢₜ` as in
`Cumulants.covariance_resVar_mean` (centred noise in `L³`, third moments `kᵢₜ` on the diagonal
only, squares uncorrelated with the level), and `σ̂ᵢ² = Σₜ cᵢₜ rᵢₜ²` from the residuals
`rᵢₜ = Xᵢₜ - μ̂ᵢ`. Then weights `d̂ᵢ = aᵢ + bᵢσ̂ᵢ²` summing to one have bias
`E(d̂ᵀμ̂ - μⱼ) = Σᵢ bᵢ Σₛ wᵢₛ kᵢₛ Σₜ cᵢₜ(δₜₛ - wᵢₛ)²`: zero under symmetric noise, of the sign of
`bᵢ` under right skew. -/
theorem integral_randomLin_resVar_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : J → ι → Ω → ℝ) (Lv : J → Ω → ℝ) (k w c : J → ι → ℝ) (a b : J → ℝ)
    (hL : ∀ i t, MemLp (e i t) 3 P) (hLv : ∀ i, MemLp (Lv i) 3 P)
    (h0 : ∀ i t, ∫ ω, e i t ω ∂P = 0)
    (h3 : ∀ i t u v, ∫ ω, e i t ω * e i u ω * e i v ω ∂P = if t = u ∧ u = v then k i t else 0)
    (hlev : ∀ i t u, ∫ ω, e i t ω * e i u ω * (Lv i ω - ∫ ω', Lv i ω' ∂P) ∂P = 0)
    (hw : ∀ i, ∑ t, w i t = 1)
    (hest : ∀ i, E.est i = fun ω => ∑ s, w i s * (Lv i ω + e i s ω))
    (σh : J → Ω → ℝ)
    (hσh : ∀ i, σh i = fun ω => ∑ t, c i t * (Lv i ω + e i t ω - ∑ s, w i s * (Lv i ω + e i s ω)) ^ 2)
    (hσ : ∀ i, MemLp (σh i) 2 P) (hsum : ∀ ω, ∑ i, (a i + b i * σh i ω) = 1) (j : J) :
    P[fun ω => E.randomLin (fun ω i => a i + b i * σh i ω) ω - E.level j ω]
      = ∑ i, b i * ∑ s, w i s * k i s * ∑ t, c i t * ((if t = s then 1 else 0) - w i s) ^ 2 := by
  rw [E.integral_randomLin_affine_sub σh a b hσ hsum j]
  refine sum_congr rfl fun i _ => ?_
  rw [hσh i, hest i]
  exact congrArg (b i * ·) (Cumulants.covariance_resVar_mean (e i) (Lv i) (hL i) (hLv i) (h0 i)
    (k i) (h3 i) (hlev i) (w i) (c i) (hw i))

/-- **Finding 117: the bias when the weights see only the levels.** Let each weight `d̂ᵢ` be known
to a σ-algebra `mᵢ` given which cohort `i`'s noise `μ̂ᵢ - μᵢ` is centred, `E[μ̂ᵢ - μᵢ | mᵢ] = 0`
(e.g. `mᵢ` generated by the levels and by data other than `μ̂ᵢ`'s: other years, other cohorts).
If the weights are square integrable and sum to one in every draw, the bias is

  `E(d̂ᵀμ̂ - μⱼ) = Σᵢ cov(d̂ᵢ, μᵢ)`,

for every distribution with the moments of `Core.Estimates`: only the levels enter. The noise may
depend on the level (`Var(μ̂ᵢ - μᵢ | μᵢ) = φμᵢᵖ/wᵢ`), so it need not be independent of the
weights; conditional centring is all that is used. -/
theorem integral_randomLin_sub_of_condExp (dh : Ω → J → ℝ)
    (hdh : ∀ i, MemLp (fun ω => dh ω i) 2 P) (hsum : ∀ ω, ∑ i, dh ω i = 1)
    (m : J → MeasurableSpace Ω) (hm : ∀ i, m i ≤ ‹MeasurableSpace Ω›)
    (hdm : ∀ i, StronglyMeasurable[m i] (fun ω => dh ω i))
    (hcent : ∀ i, P[fun ω => E.est i ω - E.level i ω | m i] =ᵐ[P] 0) (j : J) :
    P[fun ω => E.randomLin dh ω - E.level j ω] = ∑ i, cov[fun ω => dh ω i, E.level i; P] := by
  rw [E.integral_randomLin_sub dh hdh hsum j]
  refine sum_congr rfl fun i _ => ?_
  have hN : MemLp (fun ω => E.est i ω - E.level i ω) 2 P := (E.est_memLp i).sub (E.level_memLp i)
  have hsplit : E.est i = E.level i + fun ω => E.est i ω - E.level i ω := by funext ω; simp
  have h0 : P[fun ω => E.est i ω - E.level i ω] = 0 := by
    rw [← integral_condExp (hm i), integral_congr_ae (hcent i)]
    simp
  have h1 := integral_mul_eq_zero_of_condExp (hm i) (hdm i) ((hdh i).integrable_mul hN)
    (hN.integrable one_le_two) (hcent i)
  have hcov : cov[fun ω => dh ω i, fun ω => E.est i ω - E.level i ω; P] = 0 := by
    rw [covariance_eq_sub (hdh i) hN, h0, mul_zero, sub_zero]
    exact h1
  rw [hsplit, covariance_add_right (hdh i) (E.level_memLp i) hN, hcov, add_zero]

/-- **Finding 117, the size: the level the weights put on the true levels.** In the setting of
`integral_randomLin_sub_of_condExp`, for any fixed weights `a` summing to one, the bias is the
expected gap between the level the random weights compute from the *true* levels and the one `a`
computes: `E(d̂ᵀμ̂ - μⱼ) = E(Σᵢ d̂ᵢμᵢ - Σᵢ aᵢμᵢ)`. The noise drops out; what is left is how the
weights move with the levels. -/
theorem integral_randomLin_sub_of_condExp_eq (dh : Ω → J → ℝ)
    (hdh : ∀ i, MemLp (fun ω => dh ω i) 2 P) (hsum : ∀ ω, ∑ i, dh ω i = 1)
    (m : J → MeasurableSpace Ω) (hm : ∀ i, m i ≤ ‹MeasurableSpace Ω›)
    (hdm : ∀ i, StronglyMeasurable[m i] (fun ω => dh ω i))
    (hcent : ∀ i, P[fun ω => E.est i ω - E.level i ω | m i] =ᵐ[P] 0)
    (a : J → ℝ) (ha : ∑ i, a i = 1) (j : J) :
    P[fun ω => E.randomLin dh ω - E.level j ω]
      = P[fun ω => ∑ i, dh ω i * E.level i ω - ∑ i, a i * E.level i ω] := by
  rw [E.integral_randomLin_sub_of_condExp dh hdh hsum m hm hdm hcent j]
  have hint : ∀ i, Integrable (fun ω => dh ω i * E.level i ω) P := fun i =>
    (hdh i).integrable_mul (E.level_memLp i)
  have hintA : ∀ i, Integrable (fun ω => a i * E.level i ω) P := fun i =>
    ((E.level_memLp i).integrable one_le_two).const_mul (a i)
  have hone : ∑ i, P[fun ω => dh ω i] = 1 := by
    rw [← integral_finsetSum _ fun i _ => (hdh i).integrable one_le_two]
    simp [hsum]
  rw [integral_sub (integrable_finsetSum _ fun i _ => hint i)
      (integrable_finsetSum _ fun i _ => hintA i),
    integral_finsetSum _ fun i _ => hint i, integral_finsetSum _ fun i _ => hintA i]
  simp only [integral_const_mul, E.level_mean, ← sum_mul, ha, one_mul]
  have hcov : ∀ i, cov[fun ω => dh ω i, E.level i; P]
      = P[fun ω => dh ω i * E.level i ω] - P[fun ω => dh ω i] * μ := fun i => by
    rw [covariance_eq_sub (hdh i) (E.level_memLp i), E.level_mean]; rfl
  simp only [hcov, sum_sub_distrib, ← sum_mul, hone, one_mul]

omit [Fintype J] [IsProbabilityMeasure P] in
/-- Tilting fixed weights `a` (`Σ a = 1`) by factors `gᵢ` moves the level by a pair sum:
`Σᵢ (aᵢgᵢ/G)xᵢ - Σᵢ aᵢxᵢ = Σᵢ Σₗ aᵢaₗ(gᵢ - gₗ)(xᵢ - xₗ) / (2G)`, `G = Σ a g ≠ 0`. -/
theorem sum_tilt_sub {ι : Type*} [Fintype ι] (a g x : ι → ℝ) (ha : ∑ i, a i = 1)
    (hG : ∑ l, a l * g l ≠ 0) :
    ∑ i, a i * g i / (∑ l, a l * g l) * x i - ∑ i, a i * x i
      = (∑ i, ∑ l, a i * a l * ((g i - g l) * (x i - x l))) / (2 * ∑ l, a l * g l) := by
  rw [Finset.sum_sum_mul_mul_sub_mul_sub, ha, one_mul]
  have e : ∑ i, a i * g i / (∑ l, a l * g l) * x i
      = (∑ i, a i * g i * x i) / (∑ l, a l * g l) := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  field_simp

/-- **Finding 117, the sign: weights tilted against the level put it low.** Tilt fixed weights
`a ≥ 0` (`Σ a = 1`; volumes, or the pooled-variance weights of Finding 69) by positive random
factors `gᵢ` (e.g. `gᵢ = 1/σ̂ᵢ²` relative to the pooled one), `d̂ᵢ = aᵢgᵢ/Σₗ aₗgₗ`, with the noise
centred given what `d̂ᵢ` is built from (`integral_randomLin_sub_of_condExp`). Then

  `E(d̂ᵀμ̂ - μⱼ) = E[Σᵢ Σₗ aᵢaₗ(gᵢ - gₗ)(μᵢ - μₗ) / (2Σₗ aₗgₗ)]`,

and if in every draw the tilt is oppositely ordered to the levels, `(gᵢ - gₗ)(μᵢ - μₗ) ≤ 0` (a
larger level, a larger variance, a smaller factor), the bias is `≤ 0`, for every distribution.
A constant tilt (one pooled variance, Finding 69) gives `0`. -/
theorem integral_randomLin_tilt_sub_nonpos (a : J → ℝ) (ha0 : ∀ i, 0 ≤ a i)
    (ha : ∑ i, a i = 1) (g : Ω → J → ℝ) (hg : ∀ ω i, 0 < g ω i)
    (hdh : ∀ i, MemLp (fun ω => a i * g ω i / ∑ l, a l * g ω l) 2 P)
    (m : J → MeasurableSpace Ω) (hm : ∀ i, m i ≤ ‹MeasurableSpace Ω›)
    (hdm : ∀ i, StronglyMeasurable[m i] (fun ω => a i * g ω i / ∑ l, a l * g ω l))
    (hcent : ∀ i, P[fun ω => E.est i ω - E.level i ω | m i] =ᵐ[P] 0)
    (hanti : ∀ ω i l, (g ω i - g ω l) * (E.level i ω - E.level l ω) ≤ 0) (j : J) :
    P[fun ω => E.randomLin (fun ω i => a i * g ω i / ∑ l, a l * g ω l) ω - E.level j ω]
        = P[fun ω => (∑ i, ∑ l, a i * a l * ((g ω i - g ω l) * (E.level i ω - E.level l ω)))
            / (2 * ∑ l, a l * g ω l)]
      ∧ P[fun ω => E.randomLin (fun ω i => a i * g ω i / ∑ l, a l * g ω l) ω - E.level j ω]
        ≤ 0 := by
  have hG : ∀ ω, 0 < ∑ l, a l * g ω l := fun ω => by
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at ha
    exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (ha0 i) (Ne.symm hi)) (hg ω i))
      (single_le_sum (fun l _ => mul_nonneg (ha0 l) (hg ω l).le) (mem_univ i))
  have hsum : ∀ ω, ∑ i, a i * g ω i / ∑ l, a l * g ω l = 1 := fun ω => by
    rw [← sum_div, div_self (hG ω).ne']
  have heq := E.integral_randomLin_sub_of_condExp_eq _ hdh hsum m hm hdm hcent a ha j
  have hpt : (fun ω => ∑ i, a i * g ω i / (∑ l, a l * g ω l) * E.level i ω
        - ∑ i, a i * E.level i ω)
      = fun ω => (∑ i, ∑ l, a i * a l * ((g ω i - g ω l) * (E.level i ω - E.level l ω)))
          / (2 * ∑ l, a l * g ω l) := by
    funext ω
    exact sum_tilt_sub a (g ω) (fun i => E.level i ω) ha (hG ω).ne'
  rw [hpt] at heq
  refine ⟨heq, ?_⟩
  rw [heq]
  refine integral_nonpos fun ω => div_nonpos_of_nonpos_of_nonneg ?_ (by linarith [hG ω])
  exact sum_nonpos fun i _ => sum_nonpos fun l _ =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha0 i) (ha0 l)) (hanti ω i l)

/-- **Finding 117, when the bias vanishes.** In `integral_randomLin_tilt_sub_nonpos` with all
`aᵢ > 0`, the bias is `0` exactly when, almost surely, the tilt does not separate any two cohorts
whose levels differ: `(gᵢ - gₗ)(μᵢ - μₗ) = 0` for all `i, l`. So a per-cohort variance that
tracks the level (`σᵢ² = φμᵢᵖ`, `p > 0`, levels not all equal) always biases the level down; only
a tilt that is flat on cohorts of different level, such as one pooled variance, does not. -/
theorem integral_randomLin_tilt_sub_eq_zero_iff (a : J → ℝ) (ha0 : ∀ i, 0 < a i)
    (ha : ∑ i, a i = 1) (g : Ω → J → ℝ) (hg : ∀ ω i, 0 < g ω i)
    (hdh : ∀ i, MemLp (fun ω => a i * g ω i / ∑ l, a l * g ω l) 2 P)
    (m : J → MeasurableSpace Ω) (hm : ∀ i, m i ≤ ‹MeasurableSpace Ω›)
    (hdm : ∀ i, StronglyMeasurable[m i] (fun ω => a i * g ω i / ∑ l, a l * g ω l))
    (hcent : ∀ i, P[fun ω => E.est i ω - E.level i ω | m i] =ᵐ[P] 0)
    (hanti : ∀ ω i l, (g ω i - g ω l) * (E.level i ω - E.level l ω) ≤ 0) (j : J) :
    P[fun ω => E.randomLin (fun ω i => a i * g ω i / ∑ l, a l * g ω l) ω - E.level j ω] = 0
      ↔ ∀ᵐ ω ∂P, ∀ i l, (g ω i - g ω l) * (E.level i ω - E.level l ω) = 0 := by
  have hG : ∀ ω, 0 < ∑ l, a l * g ω l := fun ω => by
    obtain ⟨i⟩ : Nonempty J := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at ha
    exact lt_of_lt_of_le (mul_pos (ha0 i) (hg ω i))
      (single_le_sum (fun l _ => mul_nonneg (ha0 l).le (hg ω l).le) (mem_univ i))
  obtain ⟨heq, -⟩ := E.integral_randomLin_tilt_sub_nonpos a (fun i => (ha0 i).le) ha g hg hdh m hm
    hdm hcent hanti j
  set f : Ω → ℝ := fun ω => (∑ i, ∑ l, a i * a l * ((g ω i - g ω l) * (E.level i ω - E.level l ω)))
    / (2 * ∑ l, a l * g ω l) with hf
  have hpt : f = fun ω => ∑ i, a i * g ω i / (∑ l, a l * g ω l) * E.level i ω
      - ∑ i, a i * E.level i ω := by
    funext ω
    exact (sum_tilt_sub a (g ω) (fun i => E.level i ω) ha (hG ω).ne').symm
  have hfi : Integrable f P := by
    rw [hpt]
    exact (integrable_finsetSum _ fun i _ => (hdh i).integrable_mul (E.level_memLp i)).sub
      (integrable_finsetSum _ fun i _ => ((E.level_memLp i).integrable one_le_two).const_mul (a i))
  have hterm : ∀ ω i l, a i * a l * ((g ω i - g ω l) * (E.level i ω - E.level l ω)) ≤ 0 :=
    fun ω i l => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (ha0 i).le (ha0 l).le) (hanti ω i l)
  have hnum : ∀ ω, ∑ i, ∑ l, a i * a l * ((g ω i - g ω l) * (E.level i ω - E.level l ω)) ≤ 0 :=
    fun ω => sum_nonpos fun i _ => sum_nonpos fun l _ => hterm ω i l
  have hfle : ∀ ω, f ω ≤ 0 := fun ω =>
    div_nonpos_of_nonpos_of_nonneg (hnum ω) (by linarith [hG ω])
  have hzero : ∀ ω, f ω = 0 ↔ ∀ i l, (g ω i - g ω l) * (E.level i ω - E.level l ω) = 0 := by
    intro ω
    rw [hf]
    simp only
    rw [div_eq_zero_iff, or_iff_left (by linarith [hG ω]),
      sum_eq_zero_iff_of_nonpos fun i _ => sum_nonpos fun l _ => hterm ω i l]
    simp only [mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    rw [sum_eq_zero_iff_of_nonpos fun l _ => hterm ω i l]
    simp only [mem_univ, true_implies]
    refine forall_congr' fun l => ?_
    rw [mul_eq_zero, or_iff_right (mul_pos (ha0 i) (ha0 l)).ne']
  have key : P[f] = 0 ↔ (fun ω => -f ω) =ᵐ[P] 0 := by
    rw [← neg_eq_zero, ← integral_neg]
    exact integral_eq_zero_iff_of_nonneg (fun ω => neg_nonneg.2 (hfle ω)) hfi.neg
  rw [heq, key]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    exact (hzero ω).1 (neg_eq_zero.1 hω)
  · intro h
    filter_upwards [h] with ω hω
    exact neg_eq_zero.2 ((hzero ω).2 hω)

/-- **The cross-fitted rate's bias** (S63, `studies/LOG.md`; Finding 117). Each year `s` gives
estimates `Xᵢₛ` (`E s`, any covariances `K s`) of the same levels `μᵢ`; the weights `d̂⁽ˢ⁾` for
year `s` sum to one and are known to a σ-algebra `mₛᵢ` given which year `s`'s noise `Xᵢₛ - μᵢ` is
centred (fitted without year `s`: `mₛᵢ` generated by the levels and the other years, with the
noise centred given the levels and independent across years). With year weights `πₛ` common to
all regions and summing to one, the cross-fitted rate `Σₛ πₛ d̂⁽ˢ⁾ᵀXₛ` has bias

  `E(Σₛ πₛ d̂⁽ˢ⁾ᵀXₛ - μⱼ) = Σₛ πₛ Σᵢ cov(d̂ᵢ⁽ˢ⁾, μᵢ)`,

for every distribution with these moments: only the levels enter, so the bias is `0` for fixed
levels. Conditional centring, not independence, is what is needed: when the noise variance
depends on the level (`σᵢ² = φμᵢᵖ`) the held-out noise is not independent of weights that see
the level, yet it is still centred given them. A corollary of
`integral_randomLin_sub_of_condExp`, year by year. With region-specific year weights `aᵢₛ` the
identity is not exact: `Σₛ Σᵢ aᵢₛd̂ᵢ⁽ˢ⁾ ≠ 1` in general, so the rate is not translation
equivariant and `μ` itself enters the bias. -/
theorem integral_crossFit_sub {S : Type*} [Fintype S] {K : S → Matrix J J ℝ}
    (E : ∀ s, Estimates (K s) L μ P) (lev : J → Ω → ℝ) (hlev : ∀ s, (E s).level = lev)
    (π : S → ℝ) (hπ : ∑ s, π s = 1) (dh : S → Ω → J → ℝ)
    (hdh : ∀ s i, MemLp (fun ω => dh s ω i) 2 P) (hsum : ∀ s ω, ∑ i, dh s ω i = 1)
    (m : S → J → MeasurableSpace Ω) (hm : ∀ s i, m s i ≤ ‹MeasurableSpace Ω›)
    (hdm : ∀ s i, StronglyMeasurable[m s i] (fun ω => dh s ω i))
    (hcent : ∀ s i, P[fun ω => (E s).est i ω - lev i ω | m s i] =ᵐ[P] 0) (j : J) :
    P[fun ω => ∑ s, π s * (E s).randomLin (dh s) ω - lev j ω]
      = ∑ s, π s * ∑ i, cov[fun ω => dh s ω i, lev i; P] := by
  have hint : ∀ s, Integrable (fun ω => (E s).randomLin (dh s) ω - lev j ω) P := by
    intro s
    have hl : MemLp (lev j) 2 P := by rw [← hlev s]; exact (E s).level_memLp j
    exact (integrable_finsetSum _ fun i _ => (hdh s i).integrable_mul ((E s).est_memLp i)).sub
      (hl.integrable (by norm_num))
  have hpt : (fun ω => ∑ s, π s * (E s).randomLin (dh s) ω - lev j ω)
      = fun ω => ∑ s, π s * ((E s).randomLin (dh s) ω - lev j ω) := by
    funext ω
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ, one_mul]
  rw [hpt, integral_finsetSum _ fun s _ => (hint s).const_mul (π s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul]
  have h := (E s).integral_randomLin_sub_of_condExp (dh s) (hdh s) (hsum s) (m s) (hm s) (hdm s)
    (fun i => by rw [hlev s]; exact hcent s i) j
  rw [hlev s] at h
  rw [h]

/-- **Cross-fitting with weights blind to the levels is unbiased.** In the setting of
`integral_crossFit_sub`, if moreover each year's weights are uncorrelated with the levels
(e.g. built from within-region residuals only, `residual_eq_noise`, with noise independent of the
levels), the cross-fitted rate is unbiased: `E(Σₛ πₛ d̂⁽ˢ⁾ᵀμ̂⁽ˢ⁾ - μⱼ) = 0`, for every
distribution. Only a fit whose weights see the levels keeps a bias: `τ̂²`, from the between-region
spread, or per-cohort variances when the variance grows with the level (Finding 117,
`integral_randomLin_tilt_sub_nonpos`). -/
theorem integral_crossFit_sub_eq_zero {S : Type*} [Fintype S] {K : S → Matrix J J ℝ}
    (E : ∀ s, Estimates (K s) L μ P) (lev : J → Ω → ℝ) (hlev : ∀ s, (E s).level = lev)
    (π : S → ℝ) (hπ : ∑ s, π s = 1) (dh : S → Ω → J → ℝ)
    (hdh : ∀ s i, MemLp (fun ω => dh s ω i) 2 P) (hsum : ∀ s ω, ∑ i, dh s ω i = 1)
    (m : S → J → MeasurableSpace Ω) (hm : ∀ s i, m s i ≤ ‹MeasurableSpace Ω›)
    (hdm : ∀ s i, StronglyMeasurable[m s i] (fun ω => dh s ω i))
    (hcent : ∀ s i, P[fun ω => (E s).est i ω - lev i ω | m s i] =ᵐ[P] 0)
    (hblind : ∀ s i, cov[fun ω => dh s ω i, lev i; P] = 0) (j : J) :
    P[fun ω => ∑ s, π s * (E s).randomLin (dh s) ω - lev j ω] = 0 := by
  rw [integral_crossFit_sub E lev hlev π hπ dh hdh hsum m hm hdm hcent j]
  simp [hblind]

omit [Fintype J] [IsProbabilityMeasure P] in
/-- **Residuals do not see the level**: for cells `Lᵢ + eᵢₜ` and year weights summing to one,
`(Lᵢ + eᵢₜ) - Σₛ wᵢₛ(Lᵢ + eᵢₛ) = eᵢₜ - Σₛ wᵢₛeᵢₛ`. So `ρ̂`, `σ̂²` and any weights built from
within-region residuals are functions of the noise alone. -/
theorem residual_eq_noise {ι : Type*} [Fintype ι] (Lv : ℝ) (e w : ι → ℝ) (hw : ∑ s, w s = 1)
    (t : ι) : (Lv + e t) - ∑ s, w s * (Lv + e s) = e t - ∑ s, w s * e s := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, hw, one_mul]
  ring

omit [IsProbabilityMeasure P] in
/-- The balanced corrections `θ̂ⱼ = μ̂ⱼᵇ + cⱼD` with `Σⱼ uⱼcⱼ = 1` (G7) are exposure balanced. -/
theorem correct_balanced [DecidableEq J] (u z c : J → ℝ) (hc : ∑ j, u j * c j = 1) (ω : Ω) :
    ∑ j, u j * E.correct u z j (c j) ω = ∑ j, u j * E.est j ω := by
  have h := E.balanced_correct u z c hc ω
  simp only [mul_sub, sum_sub_distrib] at h
  linarith

end Estimates
end Core
end Credibility
