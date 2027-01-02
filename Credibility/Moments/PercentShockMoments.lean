import Credibility.Models.YearTotals
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
/-!
# A shock in per cent: `Y = μⱼ(1 + sₜ) + eⱼₜ` (moment layer) [B]

Book, `book/chapters/ch06.tex`, Proposition `prop:multiply`. For **any** probability space and **any**
square-integrable levels `μⱼ`, shocks `sₜ` and noise `eⱼₜ` with the stated means and covariances,
where the family of shocks is independent of the family of levels (`PercentShock`):

* `integral_obs`: `E Yⱼₜ = μ`.
* `cov_obs_level`: `cov(Yⱼₜ, μᵢ) = τ²δᵢⱼ`.
* `cov_obs`: the four cases of `cov(Yᵢₛ, Yⱼₜ)`. In them `μ²ω²` is shared by all cohorts of a year, like
  an equal shock, and `τ²ω²` is noise of a cohort's own that volume does not remove.
* `cov_obs_eq_shockCov`: as matrices, the covariances are those of an equal shock with variance `μ²ω²`
  (`EqualShock.shockCov`), with `τ²ω²` added to the noise; so the results for any `K₀` apply, with
  `μ²ω²` taken as a given number.

The noise need not be independent of anything; it is only uncorrelated with the levels and with the
products `μᵢsₜ`. No distribution is assumed.
-/

open MeasureTheory ProbabilityTheory

namespace Credibility

variable {J T Ω : Type*} [DecidableEq J] [DecidableEq T] [MeasurableSpace Ω]

/-- Levels, shocks and noise of a shock that works in per cent, under `P`: levels of mean `μ` and
variance `τ²`, uncorrelated; shocks of mean zero and variance `ω²`, uncorrelated, and independent of
the levels (jointly); noise of mean zero and variance `σ²/wⱼₜ`, uncorrelated with each other, with
the levels and with the products `μᵢsₜ`. -/
structure PercentShock (J T : Type*) [DecidableEq J] [DecidableEq T] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ τ2 ω2 σ2 : ℝ) (w : J → T → ℝ) where
  /-- The level `μⱼ`. -/
  level : J → Ω → ℝ
  /-- The shock `sₜ`. -/
  shock : T → Ω → ℝ
  /-- The noise `eⱼₜ`. -/
  noise : J → T → Ω → ℝ
  level_memLp : ∀ j, MemLp (level j) 2 P
  shock_memLp : ∀ t, MemLp (shock t) 2 P
  noise_memLp : ∀ j t, MemLp (noise j t) 2 P
  level_mean : ∀ j, P[level j] = μ
  shock_mean : ∀ t, P[shock t] = 0
  noise_mean : ∀ j t, P[noise j t] = 0
  cov_level : ∀ i j, cov[level i, level j; P] = if i = j then τ2 else 0
  cov_shock : ∀ s t, cov[shock s, shock t; P] = if s = t then ω2 else 0
  indep : IndepFun (fun ω j => level j ω) (fun ω t => shock t ω) P
  cov_noise : ∀ i j s t,
    cov[noise i s, noise j t; P] = if i = j ∧ s = t then σ2 / w j t else 0
  cov_noise_level : ∀ i j t, cov[noise j t, level i; P] = 0
  cov_noise_prod : ∀ i s j t, cov[noise j t, fun ω => level i ω * shock s ω; P] = 0

namespace PercentShock

variable {P : Measure Ω} [IsProbabilityMeasure P] {μ τ2 ω2 σ2 : ℝ} {w : J → T → ℝ}
  (N : PercentShock J T P μ τ2 ω2 σ2 w)

/-- The observation `Yⱼₜ = μⱼ(1 + sₜ) + eⱼₜ`. -/
def obs (j : J) (t : T) : Ω → ℝ := fun ω => N.level j ω * (1 + N.shock t ω) + N.noise j t ω

/-- The product `μⱼsₜ`, the shock in euros. -/
def prod (j : J) (t : T) : Ω → ℝ := fun ω => N.level j ω * N.shock t ω

omit [IsProbabilityMeasure P] in
lemma obs_eq (j : J) (t : T) : N.obs j t = N.level j + N.prod j t + N.noise j t := by
  funext ω
  simp only [obs, prod, Pi.add_apply]
  ring

omit [IsProbabilityMeasure P] in
lemma indep_level_shock (j : J) (t : T) : IndepFun (N.level j) (N.shock t) P :=
  N.indep.comp (measurable_pi_apply j) (measurable_pi_apply t)

omit [IsProbabilityMeasure P] in
/-- The shock in euros is square-integrable, as the level and the shock are independent. -/
lemma memLp_prod (j : J) (t : T) : MemLp (N.prod j t) 2 P := by
  refine (memLp_two_iff_integrable_sq
    ((N.level_memLp j).aestronglyMeasurable.mul (N.shock_memLp t).aestronglyMeasurable)).2 ?_
  have h : IndepFun (fun ω => N.level j ω ^ 2) (fun ω => N.shock t ω ^ 2) P :=
    (N.indep_level_shock j t).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  refine (h.integrable_mul (N.level_memLp j).integrable_sq (N.shock_memLp t).integrable_sq).congr
    (ae_of_all _ fun ω => ?_)
  simp only [Pi.mul_apply, mul_pow]

omit [IsProbabilityMeasure P] in
lemma integral_prod (j : J) (t : T) : P[N.prod j t] = 0 := by
  have h := (N.indep_level_shock j t).integral_fun_mul_eq_mul_integral
    (N.level_memLp j).aestronglyMeasurable (N.shock_memLp t).aestronglyMeasurable
  rw [show P[N.prod j t] = ∫ ω, N.level j ω * N.shock t ω ∂P from rfl, h, N.shock_mean, mul_zero]

/-- `E Yⱼₜ = μ`. -/
theorem integral_obs (j : J) (t : T) : P[N.obs j t] = μ := by
  have h1 := (N.level_memLp j).integrable one_le_two
  have h2 := (N.memLp_prod j t).integrable one_le_two
  have h3 := (N.noise_memLp j t).integrable one_le_two
  rw [obs_eq, integral_add' (h1.add h2) h3, integral_add' h1 h2, N.level_mean, integral_prod,
    N.noise_mean, add_zero, add_zero]

/-- `E[μᵢμⱼ] = μ² + τ²δᵢⱼ`. -/
lemma integral_level_mul (i j : J) :
    ∫ ω, N.level i ω * N.level j ω ∂P = μ ^ 2 + if i = j then τ2 else 0 := by
  have h := covariance_eq_sub (N.level_memLp i) (N.level_memLp j)
  rw [N.cov_level, N.level_mean, N.level_mean] at h
  simp only [Pi.mul_apply] at h
  rw [sq]
  linarith

/-- `E[sₛsₜ] = ω²δₛₜ`. -/
lemma integral_shock_mul (s t : T) :
    ∫ ω, N.shock s ω * N.shock t ω ∂P = if s = t then ω2 else 0 := by
  have h := covariance_eq_sub (N.shock_memLp s) (N.shock_memLp t)
  rw [N.cov_shock, N.shock_mean, N.shock_mean, mul_zero, sub_zero] at h
  exact h.symm

/-- The shocks in euros: `cov(μᵢsₛ, μⱼsₜ) = (μ² + τ²δᵢⱼ) ω²δₛₜ`. -/
lemma cov_prod_prod (i j : J) (s t : T) :
    cov[N.prod i s, N.prod j t; P]
      = (μ ^ 2 + if i = j then τ2 else 0) * if s = t then ω2 else 0 := by
  have h : IndepFun (fun ω => N.level i ω * N.level j ω) (fun ω => N.shock s ω * N.shock t ω) P :=
    N.indep.comp (φ := fun v : J → ℝ => v i * v j) (ψ := fun u : T → ℝ => u s * u t)
      ((measurable_pi_apply i).mul (measurable_pi_apply j))
      ((measurable_pi_apply s).mul (measurable_pi_apply t))
  have h' := h.integral_fun_mul_eq_mul_integral
    ((N.level_memLp i).aestronglyMeasurable.mul (N.level_memLp j).aestronglyMeasurable)
    ((N.shock_memLp s).aestronglyMeasurable.mul (N.shock_memLp t).aestronglyMeasurable)
  rw [covariance_eq_sub (N.memLp_prod i s) (N.memLp_prod j t), integral_prod, integral_prod,
    mul_zero, sub_zero, ← integral_level_mul N, ← integral_shock_mul N, ← h']
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [prod, Pi.mul_apply]; ring)

/-- A level is uncorrelated with every shock in euros. -/
lemma cov_level_prod (i j : J) (t : T) : cov[N.level i, N.prod j t; P] = 0 := by
  have h : IndepFun (fun ω => N.level i ω * N.level j ω) (N.shock t) P :=
    N.indep.comp (φ := fun v : J → ℝ => v i * v j) (ψ := fun u : T → ℝ => u t)
      ((measurable_pi_apply i).mul (measurable_pi_apply j)) (measurable_pi_apply t)
  have h' := h.integral_fun_mul_eq_mul_integral
    ((N.level_memLp i).aestronglyMeasurable.mul (N.level_memLp j).aestronglyMeasurable)
    (N.shock_memLp t).aestronglyMeasurable
  rw [N.shock_mean, mul_zero] at h'
  rw [covariance_eq_sub (N.level_memLp i) (N.memLp_prod j t), integral_prod, mul_zero, sub_zero,
    ← h']
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [prod, Pi.mul_apply]; ring)

/-- `cov(Yⱼₜ, μᵢ) = τ²δᵢⱼ` (book, `prop:multiply`). -/
theorem cov_obs_level (i j : J) (t : T) :
    cov[N.obs j t, N.level i; P] = if i = j then τ2 else 0 := by
  rw [obs_eq, covariance_add_left ((N.level_memLp j).add (N.memLp_prod j t)) (N.noise_memLp j t)
    (N.level_memLp i), covariance_add_left (N.level_memLp j) (N.memLp_prod j t) (N.level_memLp i),
    covariance_comm (N.prod j t), cov_level_prod, N.cov_noise_level, N.cov_level, add_zero,
    add_zero]
  simp only [eq_comm]

/-- **A shock in per cent** (book, `prop:multiply`): the covariances of the observations. -/
theorem cov_obs (i j : J) (s t : T) :
    cov[N.obs i s, N.obs j t; P]
      = if i = j then
          if s = t then τ2 + μ ^ 2 * ω2 + τ2 * ω2 + σ2 / w j t else τ2
        else if s = t then μ ^ 2 * ω2 else 0 := by
  have L := N.level_memLp
  have R := N.memLp_prod
  have E := N.noise_memLp
  have hne : cov[N.level i, N.noise j t; P] = 0 := by rw [covariance_comm, N.cov_noise_level]
  have hpe : cov[N.prod i s, N.noise j t; P] = 0 := by
    rw [covariance_comm]; exact N.cov_noise_prod i s j t
  have hep : cov[N.noise i s, N.prod j t; P] = 0 := N.cov_noise_prod j t i s
  have hpl : cov[N.prod i s, N.level j; P] = 0 := by rw [covariance_comm, cov_level_prod]
  rw [obs_eq, obs_eq, covariance_add_left ((L i).add (R i s)) (E i s) (((L j).add (R j t)).add
      (E j t)),
    covariance_add_left (L i) (R i s) (((L j).add (R j t)).add (E j t)),
    covariance_add_right (L i) ((L j).add (R j t)) (E j t),
    covariance_add_right (L i) (L j) (R j t),
    covariance_add_right (R i s) ((L j).add (R j t)) (E j t),
    covariance_add_right (R i s) (L j) (R j t),
    covariance_add_right (E i s) ((L j).add (R j t)) (E j t),
    covariance_add_right (E i s) (L j) (R j t),
    N.cov_level, cov_level_prod, hne, hpl, cov_prod_prod, hpe, N.cov_noise_level, hep,
    N.cov_noise]
  by_cases hij : i = j <;> by_cases hst : s = t <;> simp [hij, hst]; ring

/-- **In the covariances this is an equal shock** with variance `μ²ω²` (book, ch. 6, after
`prop:multiply`): the rest is the classical covariance with `τ²ω²` added to each observation's noise. -/
theorem cov_obs_eq_shockCov [Fintype J] [Fintype T] :
    (Matrix.of fun p q : J × T => cov[N.obs p.1 p.2, N.obs q.1 q.2; P])
      = EqualShock.shockCov Prod.snd
          (τ2 • Model.sameGroup (Prod.fst : J × T → J)
            + Matrix.diagonal fun p => τ2 * ω2 + σ2 / w p.1 p.2) (μ ^ 2 * ω2) := by
  ext ⟨i, s⟩ ⟨j, t⟩
  by_cases hij : i = j <;> by_cases hst : s = t <;>
    simp [cov_obs, EqualShock.shockCov, Model.sameGroup, hij, hst]
  ring

end PercentShock

end Credibility
