import Mathlib

/-!
# The covariance of the errors of linear ultimates (handbook Result `res:ultSE`, Finding 88)

Every estimator of an accident year's ultimate is a function `g_s(D)` of the observed increments
`D`; the delta method replaces it by its linearization at the observed triangle,
`g_s(D₀) + ∇g_s(D₀)ᵀ(D − D₀)`, an affine function `a_s + g_sᵀD`. For affine estimators the
covariance of the errors `e_s = a_s + g_sᵀD − T_s` against the targets `T_s` is exact, from the
moments alone (`Σ = cov(D)`, `c_t = cov(D, T_t)`):

* `cov_err_affine`: `cov(e_s, e_t) = g_sᵀΣg_t − g_sᵀc_t − g_tᵀc_s + cov(T_s, T_t)`.
* `cov_err_affine_of_uncorr`: the handbook's form with `[s = t] Var T_s` in the last term, which
  needs the targets of different years to be uncorrelated (Finding 97: a factor common to
  accident years, as on CAS paid in Finding 88, breaks it and adds `cov(T_s, T_t)`).

So the delta-method formula is the exact covariance of the linearized errors; how close those are
to the errors of the nonlinear estimators (the "first order") is not a statement proved here.
Distribution-free: only first and second moments.
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Credibility.UltimateSE

variable {Ω I S : Type*} [MeasurableSpace Ω] [Fintype I] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- The error `e_s = a_s + g_sᵀD − T_s` of an affine estimator of the target `T_s`. -/
def err (D : I → Ω → ℝ) (T : S → Ω → ℝ) (a : S → ℝ) (g : S → I → ℝ) (s : S) (ω : Ω) : ℝ :=
  a s + ∑ i, g s i * D i ω - T s ω

/-- **The delta-method covariance, exact for affine estimators.** Increments `D` and targets `T`
square integrable, `cov(Dᵢ, Dₖ) = Σᵢₖ`, `cov(Dᵢ, T_t) = (c_t)ᵢ`. Then the errors of affine
estimators `a_s + g_sᵀD` have
`cov(e_s, e_t) = g_sᵀΣg_t − g_sᵀc_t − g_tᵀc_s + cov(T_s, T_t)`. Only moments. -/
theorem cov_err_affine (D : I → Ω → ℝ) (hD : ∀ i, MemLp (D i) 2 Pr) (T : S → Ω → ℝ)
    (hT : ∀ s, MemLp (T s) 2 Pr) (Sig : Matrix I I ℝ) (hSig : ∀ i k, cov[D i, D k; Pr] = Sig i k)
    (c : S → I → ℝ) (hc : ∀ i t, cov[D i, T t; Pr] = c t i) (a : S → ℝ) (g : S → I → ℝ)
    (s t : S) :
    cov[err D T a g s, err D T a g t; Pr]
      = g s ⬝ᵥ (Sig *ᵥ g t) - g s ⬝ᵥ c t - g t ⬝ᵥ c s + cov[T s, T t; Pr] := by
  have hL : ∀ u, MemLp (fun ω => ∑ i, g u i * D i ω) 2 Pr := fun u =>
    memLp_finsetSum _ fun i _ => (hD i).const_mul (g u i)
  have he : ∀ u, err D T a g u = fun ω => (∑ i, g u i * D i ω - T u ω) + a u := fun u => by
    funext ω; simp only [err]; ring
  have hE : ∀ u, MemLp (fun ω => ∑ i, g u i * D i ω - T u ω) 2 Pr := fun u => (hL u).sub (hT u)
  rw [he s, he t, covariance_add_const_left ((hE s).integrable (by norm_num)),
    covariance_add_const_right ((hE t).integrable (by norm_num)),
    covariance_fun_sub_fun_sub (hL s) (hT s) (hL t) (hT t),
    covariance_fun_sum_fun_sum (fun i => (hD i).const_mul (g s i))
      (fun k => (hD k).const_mul (g t k)),
    covariance_fun_sum_left (fun i => (hD i).const_mul (g s i)) (hT t),
    covariance_comm (T s), covariance_fun_sum_left (fun i => (hD i).const_mul (g t i)) (hT s)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hSig, hc, dotProduct, mulVec,
    mul_sum]
  congr 3
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-- **Result `res:ultSE` as written in the handbook**: when the targets of different accident years
are uncorrelated (`cov(T_s, T_t) = 0` for `s ≠ t`),
`cov(e_s, e_t) = g_sᵀΣg_t − g_sᵀc_t − g_tᵀc_s + [s = t] Var T_s`. -/
theorem cov_err_affine_of_uncorr [DecidableEq S] (D : I → Ω → ℝ) (hD : ∀ i, MemLp (D i) 2 Pr)
    (T : S → Ω → ℝ) (hT : ∀ s, MemLp (T s) 2 Pr)
    (hTT : ∀ s t, s ≠ t → cov[T s, T t; Pr] = 0) (Sig : Matrix I I ℝ)
    (hSig : ∀ i k, cov[D i, D k; Pr] = Sig i k) (c : S → I → ℝ)
    (hc : ∀ i t, cov[D i, T t; Pr] = c t i) (a : S → ℝ) (g : S → I → ℝ) (s t : S) :
    cov[err D T a g s, err D T a g t; Pr]
      = g s ⬝ᵥ (Sig *ᵥ g t) - g s ⬝ᵥ c t - g t ⬝ᵥ c s + (if s = t then Var[T s; Pr] else 0) := by
  rw [cov_err_affine D hD T hT Sig hSig c hc a g s t]
  split_ifs with h
  · subst h; rw [covariance_self (hT s).aestronglyMeasurable.aemeasurable]
  · rw [hTT s t h]

end Credibility.UltimateSE
