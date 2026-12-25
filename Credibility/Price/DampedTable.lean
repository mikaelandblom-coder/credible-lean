import Credibility.Core.Core
import Credibility.Price.SafeFit
/-!
# When a fitted covariance table beats the average (Finding 132; extension, distribution-free)

`y` are the cohort estimates, `Cov y = K`, and the levels have variance `τ²` and are uncorrelated
(`Cov(y, μ) = τ²I`). A rate is fitted on a *working* covariance `K̂` and a working `τ̂²`: it moves
some average `aᵀy` towards the cohorts' own estimates, `f = (aᵀy)1 + τ̂² P̂y`, with the contrast
matrix `P̂ = K̂⁻¹ - K̂⁻¹11ᵀK̂⁻¹/(1ᵀK̂⁻¹1)` (`contrastMat`, the case `X = 1` of `residK`). With the GLS weights of `K̂` for `a` it
is the plug-in BLUP (`blupWeight_eq_contrastFit`). Is it better than not fitting, i.e. than `aᵀy`
for every cohort?

* **Exact** (`sumMse_contrastFit_sub`): summed over the cohorts,
  `MSE(f) - MSE(aᵀy) = τ̂⁴ tr(P̂KP̂) - 2τ̂²τ² tr P̂`, for every `a`; noise shared equally by all
  cohorts drops out (`sumMse_contrastFit_sub_add_const`).
* **The condition** (`sumMse_contrastFit_le`): the fit is no worse if no contrast `c`
  (`Σcⱼ = 0`) has more than `2τ²/τ̂²` times its working variance, `cᵀKc ≤ 2(τ²/τ̂²) cᵀK̂c`; it is
  worse if every contrast `c ≠ 0` has more (`lt_sumMse_contrastFit`). Each cohort's own-data part is
  the factor two of `SafeFit` (`quad_residK_le`); what is special to the sum is that the average drops
  out, so any average will do.
* **Damping** (`dampedCov`, `K̂ = θΣ̂ + (1 - θ)diag Σ + τ²I`, `Σ̂ ⪰ 0` arbitrary, `τ²` and the
  variances known): `sumMse_damped_le` for any `Σ`; independent cohorts,
  `sumMse_damped_indep_le_of_half` (`θ ≤ 1/2`: never worse) and
  `sumMse_damped_indep_le` (`zⱼ ≥ 1 - 1/(2θ)` for every cohort); equal variances and
  correlation `ρ`, `sumMse_damped_equicorr_le_of_half` (`θ ≤ (1 + ρ)/2`) and
  `sumMse_damped_equicorr_le` (`z ≥ 1 - 1/(2θ - ρ)`).
* **The border cannot be moved** (`lt_sumMse_damped_equicorr`): below it, the table that has
  the right variances and all correlations `1` makes the fit worse than the average.

`K̂` is a given matrix here. If it is estimated from data independent of `y`, the statements hold
given `K̂`, hence on average. Second moments only. `sumMse` is the actual mean
squared error (`Target.mse_portLin` in `BlupMoments`) when the weights sum to one, `Σaⱼ = 1`; the
proofs do not use that.
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J]

/-! ### The contrast matrix -/

/-- The contrast matrix `P = K⁻¹ - K⁻¹1(1ᵀK⁻¹1)⁻¹1ᵀK⁻¹` of `K`: the residual maker `residK` for one
common mean. Row `j` is the zero-sum vector `p` with `Kp - eⱼ` constant. -/
noncomputable def contrastMat (K : Matrix J J ℝ) : Matrix J J ℝ :=
  residK K (replicateCol Unit (1 : J → ℝ))

variable {K K' : Matrix J J ℝ}

/-- `P` is symmetric. -/
theorem contrastMat_transpose (hK : K.IsHermitian) : (contrastMat K)ᵀ = contrastMat K :=
  residK_transpose (by rw [← conjTranspose_eq_transpose_of_trivial]; exact hK) _

/-- Row `j` of `P` is `Peⱼ`, the own-data part of cohort `j`'s level. -/
theorem contrastMat_row (hK : K.IsHermitian) (j : J) :
    contrastMat K j = residK K (replicateCol Unit (1 : J → ℝ)) *ᵥ Pi.single j 1 := by
  rw [mulVec_single_one]
  exact (congrFun (contrastMat_transpose hK) j).symm

/-- The rows of `P` are contrasts: `P1 = 0`. -/
theorem sum_contrastMat_row (hK : K.PosDef) (j : J) : ∑ i, contrastMat K j i = 0 := by
  have : Nonempty J := ⟨j⟩
  have h := transpose_mulVec_residK hK replicateCol_one_mulVec_injective (Pi.single j 1)
  rw [← contrastMat_row hK.isHermitian, replicateCol_one_transpose_mulVec] at h
  exact congrFun h ()

/-- The columns of `P` sum to zero: `1ᵀP = 0`. -/
theorem sum_contrastMat_col (hK : K.PosDef) (i : J) : ∑ j, contrastMat K j i = 0 := by
  rw [← sum_contrastMat_row hK i]
  exact sum_congr rfl fun j _ => congrFun₂ (contrastMat_transpose hK.isHermitian) i j

/-- `tr(PMP) = Σⱼ pⱼᵀMpⱼ` over the rows `pⱼ` of `P`. -/
theorem trace_contrastMat_mul_mul (hK : K.IsHermitian) (M : Matrix J J ℝ) :
    (contrastMat K * M * contrastMat K).trace
      = ∑ j, contrastMat K j ⬝ᵥ (M *ᵥ contrastMat K j) := by
  refine sum_congr rfl fun j _ => ?_
  have h : (fun i => contrastMat K i j) = contrastMat K j :=
    funext fun i => congrFun₂ (contrastMat_transpose hK) j i
  rw [diag_apply, mul_apply_eq_vecMul, dotProduct_mulVec]
  change (contrastMat K * M) j ⬝ᵥ (fun i => contrastMat K i j) = _
  rw [h, mul_apply_eq_vecMul]

/-! ### The fitted rate against the average -/

/-- The mean squared error summed over the cohorts (equal weight), when cohort `j` is given the
rate `d jᵀy`: `Cov y = K`, levels with variance `τ²`, `Cov(y, μ) = τ²I`. -/
def sumMse (K : Matrix J J ℝ) (τ2 : ℝ) (d : J → J → ℝ) : ℝ :=
  ∑ j, predMse K ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j) (d j)

/-- The weights of the fitted rate of cohort `j`: the average `a` plus `t` times row `j` of the
contrast matrix of the working covariance, `f = (aᵀy)1 + tPy`. -/
noncomputable def contrastFit (K : Matrix J J ℝ) (t : ℝ) (a : J → ℝ) (j : J) : J → ℝ :=
  a + t • contrastMat K j

/-- The plug-in BLUP is the fitted rate around the GLS mean. -/
theorem blupWeight_eq_contrastFit (hK : K.PosDef) (t : ℝ) (j : J) :
    blupWeight K (t • 1) j = contrastFit K t (glsWeight K) j := by
  have h : (t • (1 : Matrix J J ℝ)) j = t • Pi.single j 1 := by
    ext i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have h0 : glsWeight K = blup K (replicateCol Unit (1 : J → ℝ)) 0 1 := by
    have := blupWeight_eq_blup hK 0 j
    have h00 : (0 : Matrix J J ℝ) j = 0 := rfl
    rw [h00] at this
    rw [← this]
    ext i; simp [blupWeight, h00]
  rw [blupWeight_eq_blup hK, blup_eq_add_residK, h, mulVec_smul, ← contrastMat_row hK.isHermitian,
    ← h0, contrastFit]

/-- **Finding 132(a), Theorem 1(a).** `Cov y = K`, levels with variance `τ²`; `K̂ ≻ 0` any working
covariance, `t̂` any working `τ²`, `a` any average. Summed over the cohorts,
`MSE((aᵀy)1 + t̂P̂y) - MSE((aᵀy)1) = t̂² tr(P̂KP̂) - 2t̂τ² tr P̂`: the average does not matter. -/
theorem sumMse_contrastFit_sub (hK' : K'.PosDef) (K : Matrix J J ℝ) (τ2 t : ℝ) (a : J → ℝ) :
    sumMse K τ2 (contrastFit K' t a) - sumMse K τ2 (fun _ => a)
      = t ^ 2 * (contrastMat K' * K * contrastMat K').trace
        - 2 * t * τ2 * (contrastMat K').trace := by
  -- The cross terms with the average vanish in the sum.
  have cross : ∀ p : J → J → ℝ, (∀ i, ∑ j, p j i = 0) →
      ∑ j, a ⬝ᵥ (K *ᵥ p j) = 0 ∧ ∑ j, p j ⬝ᵥ (K *ᵥ a) = 0 := by
    intro p hp
    have h0 : ∑ j, p j = 0 := by ext i; simpa using hp i
    constructor
    · rw [← dotProduct_sum, ← mulVec_sum, h0, mulVec_zero, dotProduct_zero]
    · rw [← sum_dotProduct, h0, zero_dotProduct]
  obtain ⟨h1, h2⟩ := cross (fun j => contrastMat K' j) (sum_contrastMat_col hK')
  have h3 : ∀ j, contrastMat K' j ⬝ᵥ (τ2 • 1 : Matrix J J ℝ) j = τ2 * contrastMat K' j j := by
    intro j
    simp [dotProduct, Matrix.one_apply, mul_comm]
  rw [sumMse, sumMse, trace_contrastMat_mul_mul hK'.isHermitian, ← sum_sub_distrib, trace,
    mul_sum, mul_sum, ← sum_sub_distrib]
  have key : ∀ j, predMse K ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j)
        (contrastFit K' t a j)
      - predMse K ((τ2 • 1 : Matrix _ _ ℝ) j) ((τ2 • 1 : Matrix _ _ ℝ) j j) a
      = (t ^ 2 * (contrastMat K' j ⬝ᵥ (K *ᵥ contrastMat K' j))
          - 2 * t * τ2 * (contrastMat K').diag j)
        + (t * (a ⬝ᵥ (K *ᵥ contrastMat K' j)) + t * (contrastMat K' j ⬝ᵥ (K *ᵥ a))) := by
    intro j
    simp only [predMse, contrastFit, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, h3, diag_apply]
    ring
  rw [sum_congr rfl fun j _ => key j, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    h1, h2]
  ring

/-- Noise shared equally by all cohorts drops out: `K + c11ᵀ` in place of `K` leaves the difference
between the fitted rate and the average unchanged. -/
theorem sumMse_contrastFit_sub_add_const (hK' : K'.PosDef) (K : Matrix J J ℝ) (τ2 t c : ℝ)
    (a : J → ℝ) :
    sumMse (K + of fun _ _ => c) τ2 (contrastFit K' t a)
        - sumMse (K + of fun _ _ => c) τ2 (fun _ => a)
      = sumMse K τ2 (contrastFit K' t a) - sumMse K τ2 (fun _ => a) := by
  have h : contrastMat K' * (of fun _ _ => c) = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [of_apply, ← sum_mul, sum_contrastMat_row hK' i, zero_mul, Matrix.zero_apply]
  rw [sumMse_contrastFit_sub hK', sumMse_contrastFit_sub hK', mul_add, h, add_zero]

/-- The same, cohort by cohort: the sum of `cⱼᵀKcⱼ - 2cⱼᵀℓⱼ` over the own-data parts
`cⱼ = P̂(t̂eⱼ)`, `ℓⱼ = τ²eⱼ`, as in `predMse_add_sub_of_range`. -/
theorem sumMse_contrastFit_sub_eq_sum (hK' : K'.PosDef) (K : Matrix J J ℝ) (τ2 t : ℝ)
    (a : J → ℝ) :
    sumMse K τ2 (contrastFit K' t a) - sumMse K τ2 (fun _ => a)
      = ∑ j, ((contrastMat K' *ᵥ (t • Pi.single j 1)) ⬝ᵥ
            (K *ᵥ (contrastMat K' *ᵥ (t • Pi.single j 1)))
          - 2 * ((contrastMat K' *ᵥ (t • Pi.single j 1)) ⬝ᵥ (τ2 • Pi.single j 1))) := by
  rw [sumMse_contrastFit_sub hK', trace_contrastMat_mul_mul hK'.isHermitian, trace, mul_sum,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : contrastMat K' *ᵥ Pi.single j 1 = contrastMat K' j :=
    (contrastMat_row hK'.isHermitian j).symm
  simp only [mulVec_smul, h, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_single,
    Pi.smul_apply, diag_apply]
  ring

/-- **Finding 132(a), Theorem 1(b).** If no contrast has more than `2τ²/t̂` times the variance the
working covariance gives it, the fitted rate is no worse than the average (MSE summed over the
cohorts). With `t̂ = τ²`: no difference may have more than twice its working variance. -/
theorem sumMse_contrastFit_le (hK' : K'.PosDef) {τ2 t : ℝ} (ht : 0 < t)
    (h : ∀ c : J → ℝ, ∑ i, c i = 0 → c ⬝ᵥ (K *ᵥ c) ≤ 2 * (τ2 / t) * (c ⬝ᵥ (K' *ᵥ c)))
    (a : J → ℝ) :
    sumMse K τ2 (contrastFit K' t a) ≤ sumMse K τ2 (fun _ => a) := by
  rw [← sub_nonpos, sumMse_contrastFit_sub_eq_sum hK']
  refine sum_nonpos fun j _ => sub_nonpos.2 ?_
  have : Nonempty J := ⟨j⟩
  refine quad_residK_le hK' replicateCol_one_mulVec_injective _ ht fun c hc => h c ?_
  rw [replicateCol_one_transpose_mulVec] at hc
  exact congrFun hc ()

/-- **Theorem 1(b), the other side.** With at least two cohorts, if every contrast `c ≠ 0` has
more than `2τ²/t̂` times its working variance, the fitted rate is worse than the average. -/
theorem lt_sumMse_contrastFit [Nontrivial J] (hK' : K'.PosDef) {τ2 t : ℝ} (ht : 0 < t)
    (h : ∀ c : J → ℝ, ∑ i, c i = 0 → c ≠ 0 →
      2 * (τ2 / t) * (c ⬝ᵥ (K' *ᵥ c)) < c ⬝ᵥ (K *ᵥ c)) (a : J → ℝ) :
    sumMse K τ2 (fun _ => a) < sumMse K τ2 (contrastFit K' t a) := by
  rw [← sub_pos, sumMse_contrastFit_sub_eq_sum hK']
  refine sum_pos (fun j _ => sub_pos.2 (lt_quad_residK hK' replicateCol_one_mulVec_injective _ ht
    (fun c hc => h c ?_) fun h0 => ?_)) univ_nonempty
  · rw [replicateCol_one_transpose_mulVec] at hc
    exact congrFun hc ()
  · -- `P̂(t̂eⱼ) = 0` would make `eⱼ` constant.
    obtain ⟨i, hi⟩ := exists_ne j
    have h1 := mulVec_residK hK' (replicateCol Unit (1 : J → ℝ)) (t • Pi.single j 1)
    rw [h0, mulVec_zero] at h1
    have hj := congrFun h1 j
    have hi' := congrFun h1 i
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hi, mulVec, dotProduct, replicateCol_apply, Pi.one_apply, smul_eq_mul]
      at hj hi'
    linarith

/-! ### Damping an estimated table, variances and `τ²` known -/

/-- The working covariance of a damped table: `θΣ̂ + (1 - θ)diag Σ + τ²I`, with an estimate `Σ̂`
of the noise covariance `Σ` and the true variances on the diagonal part. If `Σ̂` has the right
variances it is `shrinkOffDiag θ Σ̂ + τ²I` (`shrinkOffDiag_eq`). -/
noncomputable def dampedCov (τ2 θ : ℝ) (S V : Matrix J J ℝ) : Matrix J J ℝ :=
  θ • S + (1 - θ) • diagonal V.diag + τ2 • 1

variable {τ2 θ : ℝ} {S V : Matrix J J ℝ}

/-- `cᵀK̂c = θcᵀΣ̂c + (1 - θ)Σᵢvᵢcᵢ² + τ²|c|²`. -/
lemma dotProduct_dampedCov_mulVec (τ2 θ : ℝ) (S V : Matrix J J ℝ) (c : J → ℝ) :
    c ⬝ᵥ (dampedCov τ2 θ S V *ᵥ c)
      = θ * (c ⬝ᵥ (S *ᵥ c)) + (1 - θ) * ∑ i, V i i * c i ^ 2 + τ2 * ∑ i, c i ^ 2 := by
  have hd : c ⬝ᵥ (diagonal V.diag *ᵥ c) = ∑ i, V i i * c i ^ 2 := by
    simp only [mulVec_diagonal, dotProduct, diag_apply]
    exact sum_congr rfl fun i _ => by ring
  have h1 : c ⬝ᵥ c = ∑ i, c i ^ 2 := by simp only [dotProduct, sq]
  simp only [dampedCov, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hd, h1]

omit [Fintype J] in
/-- A damped table plus `τ²I` is positive definite. -/
theorem posDef_dampedCov (hτ : 0 < τ2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hS : S.PosSemidef)
    (hv : ∀ i, 0 ≤ V i i) : (dampedCov τ2 θ S V).PosDef :=
  PosDef.posSemidef_add
    ((hS.smul hθ0).add ((PosSemidef.diagonal hv).smul (sub_nonneg.mpr hθ1)))
    (PosDef.one.smul hτ)

/-- The factor-two condition on a damped table: it holds if
`cᵀΣc ≤ 2(1 - θ)Σᵢvᵢcᵢ² + τ²|c|²` for every contrast `c`, whatever `Σ̂ ⪰ 0` is. -/
lemma dampedCov_contrast_le (hτ : 0 < τ2) (hθ0 : 0 ≤ θ) (hS : S.PosSemidef)
    (h : ∀ c : J → ℝ, ∑ i, c i = 0 →
      c ⬝ᵥ (V *ᵥ c) ≤ 2 * (1 - θ) * ∑ i, V i i * c i ^ 2 + τ2 * ∑ i, c i ^ 2)
    (c : J → ℝ) (hc : ∑ i, c i = 0) :
    c ⬝ᵥ ((V + τ2 • 1) *ᵥ c) ≤ 2 * (τ2 / τ2) * (c ⬝ᵥ (dampedCov τ2 θ S V *ᵥ c)) := by
  have h1 : c ⬝ᵥ c = ∑ i, c i ^ 2 := by simp only [dotProduct, sq]
  have hSc : 0 ≤ c ⬝ᵥ (S *ᵥ c) := by simpa using hS.dotProduct_mulVec_nonneg c
  rw [dotProduct_dampedCov_mulVec, div_self hτ.ne', add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, h1]
  nlinarith [h c hc, mul_nonneg hθ0 hSc]

/-- Independent cohorts and `θ ≤ 1/2` meet the condition of `dampedCov_contrast_le`. -/
lemma damped_indep_bound_of_half {v : J → ℝ} (hτ : 0 < τ2) (hθ : θ ≤ 1 / 2) (hv : ∀ i, 0 ≤ v i)
    (c : J → ℝ) (_ : ∑ i, c i = 0) :
    c ⬝ᵥ (diagonal v *ᵥ c)
      ≤ 2 * (1 - θ) * ∑ i, diagonal v i i * c i ^ 2 + τ2 * ∑ i, c i ^ 2 := by
  simp only [mulVec_diagonal, dotProduct, diagonal_apply_eq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  nlinarith [mul_nonneg (hv i) (sq_nonneg (c i)), mul_nonneg hτ.le (sq_nonneg (c i)),
    mul_nonneg (sub_nonneg.mpr hθ) (mul_nonneg (hv i) (sq_nonneg (c i)))]

/-- **Finding 132(b), Corollary 2, any noise covariance `Σ`.** Damp any estimate `Σ̂ ⪰ 0` by
`θ ∈ [0, 1]`, with `τ²` and the variances `vᵢ = Σᵢᵢ` known. If
`cᵀΣc ≤ 2(1 - θ)Σᵢvᵢcᵢ² + τ²|c|²` for every contrast `c`, the fitted rate is no worse than the
average, whatever `Σ̂` is. -/
theorem sumMse_damped_le (hτ : 0 < τ2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hS : S.PosSemidef)
    (hv : ∀ i, 0 ≤ V i i)
    (h : ∀ c : J → ℝ, ∑ i, c i = 0 →
      c ⬝ᵥ (V *ᵥ c) ≤ 2 * (1 - θ) * ∑ i, V i i * c i ^ 2 + τ2 * ∑ i, c i ^ 2) (a : J → ℝ) :
    sumMse (V + τ2 • 1) τ2 (contrastFit (dampedCov τ2 θ S V) τ2 a)
      ≤ sumMse (V + τ2 • 1) τ2 (fun _ => a) := by
  exact sumMse_contrastFit_le (posDef_dampedCov hτ hθ0 hθ1 hS hv) hτ
    (dampedCov_contrast_le hτ hθ0 hS h) a

/-- `z ≥ 1 - 1/s` for `z = τ²/(τ² + v)` says `(s - 1)v ≤ τ²`. -/
lemma one_sub_inv_le_z_iff {v s : ℝ} (hτ : 0 < τ2) (hv : 0 ≤ v) (hs : 0 < s) :
    1 - 1 / s ≤ τ2 / (τ2 + v) ↔ (s - 1) * v ≤ τ2 := by
  have h : 0 < τ2 + v := by linarith
  rw [one_sub_div hs.ne', div_le_div_iff₀ hs h]
  constructor <;> intro <;> nlinarith

/-- **Finding 132(b), independent cohorts.** Variances `vⱼ ≥ 0` of any sizes, `θ ∈ (0, 1]`: the fit
on the damped table is no worse than the average if every cohort has `zⱼ ≥ 1 - 1/(2θ)`,
`zⱼ = τ²/(τ² + vⱼ)`. -/
theorem sumMse_damped_indep_le {v : J → ℝ} (hτ : 0 < τ2) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : S.PosSemidef) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, 1 - 1 / (2 * θ) ≤ τ2 / (τ2 + v i))
    (a : J → ℝ) :
    sumMse (diagonal v + τ2 • 1) τ2 (contrastFit (dampedCov τ2 θ S (diagonal v)) τ2 a)
      ≤ sumMse (diagonal v + τ2 • 1) τ2 (fun _ => a) := by
  refine sumMse_damped_le hτ hθ0.le hθ1 hS (fun i => by simpa using hv i) (fun c _ => ?_) a
  simp only [mulVec_diagonal, dotProduct, diagonal_apply_eq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := (one_sub_inv_le_z_iff hτ (hv i) (by linarith)).mp (hz i)
  nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (c i))]

/-- **Finding 132(b): damping at least halfway never loses** for independent cohorts. `θ ≤ 1/2`, any
variances `vⱼ ≥ 0`, any `τ² > 0`, any estimate `Σ̂ ⪰ 0`, any average `a`. -/
theorem sumMse_damped_indep_le_of_half {v : J → ℝ} (hτ : 0 < τ2) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1 / 2) (hS : S.PosSemidef) (hv : ∀ i, 0 ≤ v i) (a : J → ℝ) :
    sumMse (diagonal v + τ2 • 1) τ2 (contrastFit (dampedCov τ2 θ S (diagonal v)) τ2 a)
      ≤ sumMse (diagonal v + τ2 • 1) τ2 (fun _ => a) := by
  exact sumMse_damped_le hτ hθ0 (by linarith) hS (fun i => by simpa using hv i)
    (damped_indep_bound_of_half hτ hθ hv) a

/-! ### Equal variances and correlation `ρ` -/

/-- On contrasts, equal variances `v` and correlation `ρ` act as `(1 - ρ)vI`. -/
lemma dotProduct_equicorr_mulVec (ρ v : ℝ) {c : J → ℝ} (hc : ∑ i, c i = 0) :
    c ⬝ᵥ (shrinkOffDiag ρ (of fun _ _ => v) *ᵥ c) = (1 - ρ) * v * ∑ i, c i ^ 2 := by
  have h : (of fun _ _ => v : Matrix J J ℝ) *ᵥ c = 0 := by
    ext i; simp [mulVec, dotProduct, ← mul_sum, hc]
  rw [dotProduct_shrinkOffDiag_mulVec, h, dotProduct_zero]
  simp only [of_apply, ← mul_sum]
  ring

/-- **Finding 132(b), equal variances `v` and correlation `ρ`**: the fit on the damped table is no
worse than the average if `z ≥ 1 - 1/(2θ - ρ)`, `z = τ²/(τ² + v)` (`2θ > ρ`). -/
theorem sumMse_damped_equicorr_le {v ρ : ℝ} (hτ : 0 < τ2) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hS : S.PosSemidef) (hv : 0 ≤ v) (hρ : ρ < 2 * θ)
    (hz : 1 - 1 / (2 * θ - ρ) ≤ τ2 / (τ2 + v)) (a : J → ℝ) :
    sumMse (shrinkOffDiag ρ (of fun _ _ => v) + τ2 • 1) τ2
        (contrastFit (dampedCov τ2 θ S (shrinkOffDiag ρ (of fun _ _ => v))) τ2 a)
      ≤ sumMse (shrinkOffDiag ρ (of fun _ _ => v) + τ2 • 1) τ2 (fun _ => a) := by
  refine sumMse_damped_le hτ hθ0 hθ1 hS (fun i => by simpa [shrinkOffDiag] using hv)
    (fun c hc => ?_) a
  have := (one_sub_inv_le_z_iff hτ hv (by linarith)).mp hz
  have hc2 : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [dotProduct_equicorr_mulVec ρ v hc]
  simp only [shrinkOffDiag, of_apply, ite_true, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_right this hc2]

/-- Equal variances and correlation `ρ`, `θ ≤ (1 + ρ)/2`: the fit on the damped table is never
worse than the average, whatever `z`. -/
theorem sumMse_damped_equicorr_le_of_half {v ρ : ℝ} (hτ : 0 < τ2) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hS : S.PosSemidef) (hv : 0 ≤ v) (hθ : θ ≤ (1 + ρ) / 2) (a : J → ℝ) :
    sumMse (shrinkOffDiag ρ (of fun _ _ => v) + τ2 • 1) τ2
        (contrastFit (dampedCov τ2 θ S (shrinkOffDiag ρ (of fun _ _ => v))) τ2 a)
      ≤ sumMse (shrinkOffDiag ρ (of fun _ _ => v) + τ2 • 1) τ2 (fun _ => a) := by
  refine sumMse_damped_le hτ hθ0 hθ1 hS (fun i => by simpa [shrinkOffDiag] using hv)
    (fun c hc => ?_) a
  have hc2 : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [dotProduct_equicorr_mulVec ρ v hc]
  simp only [shrinkOffDiag, of_apply, ite_true, ← mul_sum]
  nlinarith [mul_nonneg hτ.le hc2,
    mul_nonneg (by linarith : 0 ≤ 1 + ρ - 2 * θ) (mul_nonneg hv hc2)]

/-- **The border cannot be moved.** Equal variances `v` and correlation `ρ` (`ρ = 0`: independent),
at least two cohorts, `z < 1 - 1/(2θ - ρ)`. The estimate `Σ̂ = v11ᵀ`, which has the right variances
and every correlation equal to `1`, makes the fit on the damped table worse than the average. So
the bound of `sumMse_damped_equicorr_le` is the best one that holds for every `Σ̂ ⪰ 0`. -/
theorem lt_sumMse_damped_equicorr [Nontrivial J] {v ρ : ℝ} (hτ : 0 < τ2) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hv : 0 ≤ v) (hρ : ρ < 2 * θ)
    (hz : τ2 / (τ2 + v) < 1 - 1 / (2 * θ - ρ)) (a : J → ℝ) :
    sumMse (shrinkOffDiag ρ (of fun _ _ => v) + τ2 • 1) τ2 (fun _ => a)
      < sumMse (shrinkOffDiag ρ (of fun _ _ => v) + τ2 • 1) τ2
          (contrastFit (dampedCov τ2 θ (of fun _ _ => v) (shrinkOffDiag ρ (of fun _ _ => v)))
            τ2 a) := by
  have hS : (of fun _ _ => v : Matrix J J ℝ).PosSemidef := by
    convert (posSemidef_ones (n := J)).smul hv using 1
    ext i j; simp
  refine lt_sumMse_contrastFit
    (posDef_dampedCov hτ hθ0 hθ1 hS fun i => by simpa [shrinkOffDiag] using hv) hτ
    (fun c hc hc0 => ?_) a
  have hlt : τ2 < (2 * θ - ρ - 1) * v :=
    not_le.mp fun h => hz.not_ge ((one_sub_inv_le_z_iff hτ hv (by linarith)).mpr h)
  have hc2 : 0 < ∑ i, c i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc0
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  have h1 : c ⬝ᵥ c = ∑ i, c i ^ 2 := by simp only [dotProduct, sq]
  have hS0 : (of fun _ _ => v : Matrix J J ℝ) *ᵥ c = 0 := by
    ext i; simp [mulVec, dotProduct, ← mul_sum, hc]
  rw [dotProduct_dampedCov_mulVec, div_self hτ.ne', add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, h1, dotProduct_equicorr_mulVec ρ v hc, hS0,
    dotProduct_zero]
  simp only [shrinkOffDiag, of_apply, ite_true, ← mul_sum]
  nlinarith [mul_lt_mul_of_pos_right hlt hc2]

end Core
end Credibility
