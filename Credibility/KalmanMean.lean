import Credibility.Kalman

/-!
# The Kalman form with an unknown mean

Core level, extension of `Credibility/Kalman.lean` (review lead L3, step 2; Finding 104).
Same series `x_t = μ + θ_t + ε_t` as in `Kalman`, but the mean `μ` is now unknown: the target
is next year's `μ + θ_N`, and the predictor must be unbiased for every `μ` (`Core.blup` with
`X = 1`, `x₀ = 1`, the universal-kriging form). Distribution-free: only second moments.

* **Innovations** (`innovMat`, `innovVar`): the known-mean filter turns any series `y` into
  its one-step prediction errors `e_t(y) = y_t - Σ_{s<t} g_t(s) y_s`. For the data these are
  uncorrelated with variances `F_t = P_t + r_t` (`innovMat_mul_K_mul_transpose`), so
  `K⁻¹ = AᵀF⁻¹A` (`K_inv_eq`): every quadratic form in `K⁻¹` is a running sum over years.
* **The theorem** (`blup_one`, `blup_one_dotProduct`): run the same filter on the data and on
  the constant series `1`. The unknown-mean predictor is the known-mean Kalman predictor plus
  the leftover weight `1 - Σ_s g_N(s)` on the GLS mean, and the GLS mean is the regression of
  the data's innovations on the constant's: `μ̂ = Σ_t e_t(1)e_t(x)/F_t / Σ_t e_t(1)²/F_t`.
  No extra hypothesis: this is `d* = K⁻¹ℓ + K⁻¹1(1ᵀK⁻¹1)⁻¹(1 - 1ᵀK⁻¹ℓ)` with each piece
  computed by the recursion (de Jong's augmented filter for a diffuse constant).
-/

open Finset Matrix

namespace Credibility
namespace Kalman

variable (M : Kalman) (N : ℕ)

/-- The innovation map: `(A y)_t = y_t - Σ_{s<t} g_t(s) y_s`, year `t`'s one-step prediction
error of the series `y` under the known-mean filter. Unit lower triangular. -/
noncomputable def innovMat : Matrix (Fin N) (Fin N) ℝ :=
  of fun t s => (if t = s then 1 else 0) - M.weight t s

/-- `F_t = P_t + r_t`: the variance of year `t`'s innovation. -/
noncomputable def innovVar (t : ℕ) : ℝ := M.predVar t + M.r t

theorem innovVar_pos (t : ℕ) : 0 < M.innovVar t := M.predVar_add_r_pos t

/-- `Σ_{s<N} f(s) g_u(s) = Σ_{s<u} f(s) g_u(s)` for `u ≤ N`. -/
theorem sum_range_weight {u : ℕ} (hu : u ≤ N) (f : ℕ → ℝ) :
    ∑ s ∈ range N, f s * M.weight u s = ∑ s ∈ range u, f s * M.weight u s := by
  refine (sum_subset (range_subset_range.2 hu) fun s _ hs => ?_).symm
  rw [M.weight_eq_zero (not_lt.1 (mem_range.not.1 hs)), mul_zero]

/-- The data are uncorrelated with later innovations: `cov(x_t, e_u) = δ_{tu} F_u` for
`t ≤ u`. -/
theorem K_mul_innovMat_transpose {t u : Fin N} (h : t ≤ u) :
    (M.K N * (M.innovMat N)ᵀ) t u = if t = u then M.innovVar u else 0 := by
  have hsum : (M.K N * (M.innovMat N)ᵀ) t u
      = M.covObs t u - ∑ s ∈ range u, M.covObs t s * M.weight u s := by
    rw [Matrix.mul_apply]
    simp only [K, innovMat, transpose_apply, of_apply, mul_sub, sum_sub_distrib,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun s => M.covObs t s * M.weight u s) N,
      M.sum_range_weight N u.isLt.le]
  rw [hsum]
  rcases (Fin.le_iff_val_le_val.1 h).lt_or_eq with h' | h'
  · rw [(M.normal_eq u).1 t h']
    simp [covObs, h'.ne, Fin.ne_of_lt h']
  · have htu : t = u := Fin.ext h'
    subst htu
    have hs : ∑ s ∈ range t, M.covObs t s * M.weight t s
        = ∑ s ∈ range t, M.stateCov s t * M.weight t s :=
      sum_congr rfl fun s hs => by
        simp [covObs, (mem_range.1 hs).ne', M.stateCov_comm t s]
    rw [hs, (M.normal_eq t).2]
    simp only [covObs, innovVar, ite_true]
    ring

theorem innovMat_apply_of_le {t s : Fin N} (h : t ≤ s) :
    M.innovMat N t s = if t = s then 1 else 0 := by
  simp [innovMat, M.weight_eq_zero (Fin.le_iff_val_le_val.1 h)]

theorem K_transpose : (M.K N)ᵀ = M.K N := by
  ext t s
  simp only [transpose_apply, K, of_apply, covObs, M.stateCov_comm t s]
  by_cases h : t = s
  · subst h; rfl
  · simp [Ne.symm (Fin.val_ne_of_ne h), Fin.val_ne_of_ne h]

/-- **The innovations are uncorrelated**, with variances `F_t = P_t + r_t`: `AKAᵀ = diag F`. -/
theorem innovMat_mul_K_mul_transpose :
    M.innovMat N * M.K N * (M.innovMat N)ᵀ = diagonal fun t : Fin N => M.innovVar t := by
  have hle : ∀ t u : Fin N, t ≤ u →
      (M.innovMat N * M.K N * (M.innovMat N)ᵀ) t u = if t = u then M.innovVar u else 0 := by
    intro t u h
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rw [Finset.sum_eq_single t]
    · rw [M.innovMat_apply_of_le N le_rfl, M.K_mul_innovMat_transpose N h]
      simp
    · intro s _ hs
      rcases lt_or_gt_of_ne hs with hs' | hs'
      · rw [M.K_mul_innovMat_transpose N (hs'.le.trans h), ite_eq_right (Fin.ne_of_lt (hs'.trans_le h)),
          mul_zero]
      · rw [M.innovMat_apply_of_le N hs'.le, ite_eq_right (Fin.ne_of_lt hs'), zero_mul]
    · simp
  ext t u
  rcases le_or_gt t u with h | h
  · rw [hle t u h, diagonal_apply]
    split_ifs with htu
    · rw [htu]
    · rfl
  · have hs : (M.innovMat N * M.K N * (M.innovMat N)ᵀ)ᵀ = M.innovMat N * M.K N * (M.innovMat N)ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, M.K_transpose, Matrix.mul_assoc]
    rw [← hs, transpose_apply, hle u t h.le, diagonal_apply, ite_eq_right (Fin.ne_of_lt h),
      ite_eq_right (Fin.ne_of_gt h)]

/-- **`K⁻¹ = AᵀF⁻¹A`**: the inverse covariance is a sum over years of squared innovations. -/
theorem K_inv_eq :
    (M.K N)⁻¹ = (M.innovMat N)ᵀ * diagonal (fun t : Fin N => (M.innovVar t)⁻¹) * M.innovMat N := by
  apply inv_eq_left_inv
  have hD : diagonal (fun t : Fin N => (M.innovVar t)⁻¹) * diagonal (fun t : Fin N => M.innovVar t)
      = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun t => inv_mul_cancel₀ (M.innovVar_pos t).ne')
  have h1 : (diagonal (fun t : Fin N => (M.innovVar t)⁻¹) * M.innovMat N * M.K N)
      * (M.innovMat N)ᵀ = 1 := by
    rw [← hD, ← M.innovMat_mul_K_mul_transpose N]
    simp only [Matrix.mul_assoc]
  rw [mul_eq_one_comm] at h1
  simpa only [Matrix.mul_assoc] using h1

/-- The constant series' innovations `e_t(1) = 1 - Σ_{s<t} g_t(s)`: the weight the known-mean
filter leaves on the collective mean in year `t`. -/
noncomputable def oneInnov : Fin N → ℝ := M.innovMat N *ᵥ 1

/-- The GLS weights of the mean, unnormalized: `K⁻¹1 = AᵀF⁻¹e(1)`. -/
noncomputable def glsWeight : Fin N → ℝ :=
  (M.innovMat N)ᵀ *ᵥ fun t => M.oneInnov N t / M.innovVar t

/-- `1ᵀK⁻¹1 = Σ_t e_t(1)²/F_t`: the information on the mean, accumulated by the filter. -/
noncomputable def meanInfo : ℝ := ∑ t, M.oneInnov N t ^ 2 / M.innovVar t

theorem oneInnov_apply (t : Fin N) :
    M.oneInnov N t = 1 - ∑ s ∈ range t, M.weight t s := by
  have h := M.sum_range_weight N t.isLt.le (fun _ => 1)
  simp only [one_mul] at h
  simp only [oneInnov, innovMat, mulVec, dotProduct, of_apply, Pi.one_apply, mul_one,
    sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun s => M.weight t s) N, h]

/-- **The unknown-mean predictor from the known-mean filter**: the best unbiased predictor of
`μ + θ_N` (`Core.blup` with `X = 1`, `x₀ = 1`) is the Kalman weights plus the leftover weight
`1 - Σ g_N` spread by the GLS weights of the mean. -/
theorem blup_one :
    Core.blup (M.K N) (replicateCol Unit (1 : Fin N → ℝ)) (M.ell N) 1
      = M.kalmanWeight N
        + ((1 - ∑ s, M.kalmanWeight N s) / M.meanInfo N) • M.glsWeight N := by
  have hK := M.K_posDef N
  have hKu := (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
  have hg : (M.K N)⁻¹ *ᵥ M.ell N = M.kalmanWeight N := by
    rw [← M.K_mulVec_weight N, mulVec_mulVec, nonsing_inv_mul _ hKu, one_mulVec]
  have hgls : (M.K N)⁻¹ *ᵥ 1 = M.glsWeight N := by
    rw [K_inv_eq, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [glsWeight, oneInnov]
    congr 1
    funext t
    rw [mulVec_diagonal]
    ring
  have hinfo : (1 : Fin N → ℝ) ⬝ᵥ M.glsWeight N = M.meanInfo N := by
    rw [glsWeight, dotProduct_mulVec, vecMul_transpose, ← oneInnov, meanInfo, dotProduct]
    exact sum_congr rfl fun t _ => by ring
  set X := replicateCol Unit (1 : Fin N → ℝ) with hX
  have hXv : ∀ c : Unit → ℝ, X *ᵥ c = c () • (1 : Fin N → ℝ) := by
    intro c; funext i; simp [hX, mulVec, dotProduct, mul_comm]
  have hXt : ∀ v : Fin N → ℝ, Xᵀ *ᵥ v = fun _ => ∑ i, v i := by
    intro v; funext u; simp [hX, mulVec, dotProduct]
  have hXKX : (Xᵀ * (M.K N)⁻¹ * X) () () = M.meanInfo N := by
    rw [← hinfo, ← hgls]
    simp [hX, Matrix.mul_apply, mulVec, dotProduct, sum_comm (γ := Fin N)]
  have hinv : ∀ a : ℝ, (Xᵀ * (M.K N)⁻¹ * X)⁻¹ *ᵥ (fun _ => a) = fun _ => a / M.meanInfo N := by
    intro a
    rw [inv_subsingleton]
    funext u
    rw [mulVec_diagonal, hXKX, Ring.inverse_eq_inv', div_eq_inv_mul]
  have h1 : (1 : Unit → ℝ) - Xᵀ *ᵥ ((M.K N)⁻¹ *ᵥ M.ell N)
      = fun _ => 1 - ∑ s, M.kalmanWeight N s := by
    rw [hg, hXt]; rfl
  simp only [Core.blup]
  rw [h1, hinv, hXv, mulVec_add, mulVec_smul, hg, hgls]

/-- **The augmented recursion, applied to data `x`**: predict with the known-mean filter, then
add the leftover weight times the GLS mean `Σ_t e_t(1)e_t(x)/F_t / Σ_t e_t(1)²/F_t`, the
regression of the data's innovations on the constant's. -/
theorem blup_one_dotProduct (x : Fin N → ℝ) :
    Core.blup (M.K N) (replicateCol Unit (1 : Fin N → ℝ)) (M.ell N) 1 ⬝ᵥ x
      = M.kalmanWeight N ⬝ᵥ x + (1 - ∑ s, M.kalmanWeight N s)
          * ((∑ t, M.oneInnov N t * (M.innovMat N *ᵥ x) t / M.innovVar t) / M.meanInfo N) := by
  have h : M.glsWeight N ⬝ᵥ x = ∑ t, M.oneInnov N t * (M.innovMat N *ᵥ x) t / M.innovVar t := by
    rw [glsWeight, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct]
    exact sum_congr rfl fun t _ => by ring
  rw [M.blup_one N, add_dotProduct, smul_dotProduct, h, smul_eq_mul]
  ring

end Kalman
end Credibility
