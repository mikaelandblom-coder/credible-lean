import Credibility.Core.Blup
import Credibility.Models.Factor
/-!
# The Kalman (recursive) form of the predictor for a persistent common shock

Core level, extension (review lead L3; `notes/time-trends.md`, `notes/card-data.md`). One
series of yearly observations `x_t = θ_t + ε_t`, `t = 0, 1, …`: a common shock (state) `θ_t`
that persists from year to year, plus noise `ε_t` with variance `r_t` (`= s²/w_t` with volume
`w_t`), uncorrelated with the shock and across years. The shock evolves as

`θ_{t+1} = φ_t θ_t + η_{t+1}`,  `Var θ₀ = p₀`, `Var η_{t+1} = q_t`,

with the innovations `η` uncorrelated with each other and with `θ₀`. Distribution-free: only
these second moments are assumed; the means are known (centred at the collective premium).

* **Instances**: AR(1) started in its stationary law (`φ_t = φ`, `q_t = p₀(1 - φ²)`) is the
  `Factor` model's `Γ = ar1 N p₀ φ` (`stateCov_eq_ar1`); the random walk (Gerber–Jones
  evolutionary credibility) is `φ_t = 1`; a constant level with known collective mean
  (Bühlmann–Straub) is `φ_t = 1`, `q_t = 0`, `p₀ = τ²`.
* **The covariance** `cov(θ_t, θ_s) = Σ_{u ≤ min(t,s)} σ²_u Φ(u,t)Φ(u,s)` (`stateCov`), with
  `Φ(u,t) = φ_u⋯φ_{t-1}` (`trans`) and `σ²₀ = p₀`, `σ²_{u+1} = q_u` (`innov`). The data's
  covariance is `K = L + N`, the shock part `L ⪰ 0` (`stateCovMat_posSemidef`) plus the noise
  `N = diag(r)`, so `K ≻ 0` (`K_posDef`).
* **The Kalman recursion** (`predVar`, `gain`, `weight`): the prediction-error variance
  `P₀ = p₀`, the gain `k_T = P_T/(P_T + r_T)` (a Bühlmann–Straub credibility factor
  `w_T/(w_T + s²/P_T)` with `P_T` in the place of `τ²`), and
  `P_{T+1} = φ_T²(1 - k_T)P_T + q_T`. The predictor of `θ_T` from `x_0, …, x_{T-1}` has the
  weights `g_{T+1} = φ_T((1 - k_T)g_T + k_T e_T)`: blend last year's prediction with the new
  observation by credibility `k_T`, then roll forward by `φ_T`.
* **The theorem** (`weight_eq_blup`, `predMse_weight`, `weight_optimal`): the Kalman weights
  are the closed-form best linear predictor `K⁻¹ℓ` of next year's shock `θ_N` from all `N` years
  (`Core.blup` with no fixed effect), and its error is `P_N`. The proof is one induction: the
  weights solve the normal equations `K g = ℓ` (`normal_eq`).
* **Weights are nonnegative** when every `φ_t ≥ 0` (`weight_nonneg`): with a one-dimensional
  state, negative per-period weights need `φ < 0`, a second state dimension or several cohorts
  (Finding 25). Pinquet (2020) gives sufficient conditions (nonnegative generalized partial
  autocorrelations) for nonnegative weights, for one stationary scalar effect with unequal
  exposures; he does not treat several cohorts or a vector state (Finding 103,
  `studies/literature.md` §10bs). The weight on year `s` is
  `k_s Φ(s,T) Π_{s<u<T}(1 - k_u)` (`weight_eq_prod`): geometric discounting.
-/

open Finset Matrix

namespace Credibility

/-- A persistent common shock in one dimension: `θ_{t+1} = φ_t θ_t + η_{t+1}`, `Var θ₀ = p₀`,
`Var η_{t+1} = q_t`, observed as `x_t = θ_t + ε_t` with noise variance `r_t`. Only second
moments are assumed. -/
structure Kalman where
  /-- Persistence of the shock from year `t` to `t + 1` (`1`: random walk). -/
  φ : ℕ → ℝ
  /-- Variance of the innovation entering in year `t + 1`. -/
  q : ℕ → ℝ
  /-- Variance of the shock in year `0`. -/
  p0 : ℝ
  /-- Noise variance in year `t` (`s²/w_t`). -/
  r : ℕ → ℝ
  q_nonneg : ∀ t, 0 ≤ q t
  p0_nonneg : 0 ≤ p0
  r_pos : ∀ t, 0 < r t

namespace Kalman

variable (M : Kalman)

/-- `Φ(u, t) = φ_u ⋯ φ_{t-1}`: the part of year `u`'s shock still present in year `t`. -/
noncomputable def trans (u t : ℕ) : ℝ := ∏ k ∈ Ico u t, M.φ k

/-- Variance of the innovation entering in year `u`: `p₀` in year `0`, `q_{u-1}` after. -/
def innov : ℕ → ℝ
  | 0 => M.p0
  | u + 1 => M.q u

/-- `cov(θ_t, θ_s) = Σ_{u ≤ min(t,s)} σ²_u Φ(u,t)Φ(u,s)`. -/
noncomputable def stateCov (t s : ℕ) : ℝ :=
  ∑ u ∈ range (min t s + 1), M.innov u * M.trans u t * M.trans u s

/-- `cov(x_t, x_s) = cov(θ_t, θ_s) + δ_{ts} r_t`. -/
noncomputable def covObs (t s : ℕ) : ℝ := M.stateCov t s + if t = s then M.r t else 0

theorem innov_nonneg (u : ℕ) : 0 ≤ M.innov u := by
  cases u with
  | zero => exact M.p0_nonneg
  | succ u => exact M.q_nonneg u

theorem trans_self (t : ℕ) : M.trans t t = 1 := by simp [trans]

theorem trans_succ {u t : ℕ} (h : u ≤ t) : M.trans u (t + 1) = M.trans u t * M.φ t := by
  simp only [trans]
  exact prod_Ico_succ_top h _

theorem stateCov_comm (t s : ℕ) : M.stateCov t s = M.stateCov s t := by
  simp only [stateCov, min_comm t s]
  exact sum_congr rfl fun _ _ => by ring

/-- One step forward in the second year: `cov(θ_t, θ_{T+1}) = φ_T cov(θ_t, θ_T)`, `t ≤ T`. -/
theorem stateCov_succ_right {t T : ℕ} (h : t ≤ T) :
    M.stateCov t (T + 1) = M.φ T * M.stateCov t T := by
  simp only [stateCov, min_eq_left h, min_eq_left (h.trans (Nat.le_succ T)), mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [M.trans_succ ((Nat.lt_succ_iff.1 (mem_range.1 hu)).trans h)]
  ring

/-- `Var θ_{T+1} = φ_T² Var θ_T + q_T`. -/
theorem stateCov_succ_succ (T : ℕ) :
    M.stateCov (T + 1) (T + 1) = M.φ T ^ 2 * M.stateCov T T + M.q T := by
  simp only [stateCov, min_self]
  rw [sum_range_succ, mul_sum, M.trans_self]
  congr 1
  · refine sum_congr rfl fun u hu => ?_
    rw [M.trans_succ (Nat.lt_succ_iff.1 (mem_range.1 hu))]
    ring
  · simp [innov]

/-! ### The Kalman recursion -/

/-- The prediction-error variance `P_T` of `θ_T` from `x_0, …, x_{T-1}`:
`P₀ = p₀`, `P_{T+1} = φ_T² P_T r_T/(P_T + r_T) + q_T`. -/
noncomputable def predVar : ℕ → ℝ
  | 0 => M.p0
  | T + 1 => M.φ T ^ 2 * (predVar T * M.r T / (predVar T + M.r T)) + M.q T

/-- The Kalman gain `k_T = P_T/(P_T + r_T)`: the credibility of year `T`'s observation. -/
noncomputable def gain (T : ℕ) : ℝ := M.predVar T / (M.predVar T + M.r T)

/-- The weight `g_T(s)` of `x_s` in the prediction of `θ_T`:
`g₀ = 0`, `g_{T+1} = φ_T((1 - k_T)g_T + k_T e_T)`. -/
noncomputable def weight : ℕ → ℕ → ℝ
  | 0, _ => 0
  | T + 1, s => M.φ T * ((1 - M.gain T) * weight T s + M.gain T * if s = T then 1 else 0)

theorem predVar_nonneg (T : ℕ) : 0 ≤ M.predVar T := by
  induction T with
  | zero => exact M.p0_nonneg
  | succ T ih =>
    have hr := M.r_pos T
    simp only [predVar]
    have : 0 ≤ M.predVar T * M.r T / (M.predVar T + M.r T) :=
      div_nonneg (mul_nonneg ih hr.le) (by linarith)
    have := M.q_nonneg T
    positivity

theorem predVar_add_r_pos (T : ℕ) : 0 < M.predVar T + M.r T := by
  linarith [M.predVar_nonneg T, M.r_pos T]

/-- `P_{T+1} = φ_T²(1 - k_T)P_T + q_T`. -/
theorem predVar_succ (T : ℕ) :
    M.predVar (T + 1) = M.φ T ^ 2 * ((1 - M.gain T) * M.predVar T) + M.q T := by
  have h := (M.predVar_add_r_pos T).ne'
  simp only [predVar, gain]
  congr 2
  field_simp
  ring

/-- The gain is a credibility factor: `0 ≤ k_T ≤ 1`. -/
theorem gain_mem (T : ℕ) : 0 ≤ M.gain T ∧ M.gain T ≤ 1 := by
  have h := M.predVar_add_r_pos T
  refine ⟨div_nonneg (M.predVar_nonneg T) h.le, (div_le_one h).2 ?_⟩
  linarith [M.r_pos T]

/-- The prediction of `θ_T` uses only years before `T`. -/
theorem weight_eq_zero {T s : ℕ} (h : T ≤ s) : M.weight T s = 0 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp [weight, ih (Nat.le_of_succ_le h), (Nat.lt_of_succ_le h).ne']

/-- A weighted sum against `g_{T+1}` in terms of one against `g_T`. -/
theorem sum_weight_succ (f : ℕ → ℝ) (T : ℕ) :
    ∑ s ∈ range (T + 1), f s * M.weight (T + 1) s
      = M.φ T * ((1 - M.gain T) * ∑ s ∈ range T, f s * M.weight T s + M.gain T * f T) := by
  rw [sum_range_succ]
  have h1 : ∀ s ∈ range T,
      f s * M.weight (T + 1) s = M.φ T * (1 - M.gain T) * (f s * M.weight T s) := by
    intro s hs
    simp only [weight, (mem_range.1 hs).ne, ite_false]
    ring
  rw [sum_congr rfl h1, ← mul_sum]
  simp only [weight, M.weight_eq_zero le_rfl, ite_true]
  ring

/-- **The normal equations**: the Kalman weights solve `Σ_{s<T} cov(x_t, x_s) g_T(s) =
cov(x_t, θ_T)` for every `t < T`, and the error identity `Σ_{s<T} cov(θ_s, θ_T) g_T(s) =
Var θ_T - P_T`. -/
theorem normal_eq (T : ℕ) :
    (∀ t < T, ∑ s ∈ range T, M.covObs t s * M.weight T s = M.stateCov t T) ∧
      ∑ s ∈ range T, M.stateCov s T * M.weight T s = M.stateCov T T - M.predVar T := by
  induction T with
  | zero =>
    refine ⟨fun t ht => absurd ht (Nat.not_lt_zero t), ?_⟩
    simp [stateCov, innov, trans, predVar]
  | succ T ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hP := (M.predVar_add_r_pos T).ne'
    have hk : M.gain T * (M.predVar T + M.r T) = M.predVar T := by
      simp only [gain]; field_simp
    refine ⟨fun t ht => ?_, ?_⟩
    · rw [sum_weight_succ, M.stateCov_succ_right (Nat.lt_succ_iff.1 ht)]
      rcases (Nat.lt_succ_iff.1 ht).lt_or_eq with ht' | rfl
      · rw [ih1 t ht']
        simp only [covObs, ht'.ne, ite_false, add_zero]
        ring
      · have hs : ∑ s ∈ range t, M.covObs t s * M.weight t s
            = ∑ s ∈ range t, M.stateCov s t * M.weight t s :=
          sum_congr rfl fun s hs => by
            simp [covObs, (mem_range.1 hs).ne', M.stateCov_comm t s]
        rw [hs, ih2]
        simp only [covObs, ite_true]
        linear_combination M.φ t * hk
    · rw [sum_weight_succ]
      have hs : ∑ s ∈ range T, M.stateCov s (T + 1) * M.weight T s
          = M.φ T * ∑ s ∈ range T, M.stateCov s T * M.weight T s := by
        rw [mul_sum]
        exact sum_congr rfl fun s hs => by
          rw [M.stateCov_succ_right (mem_range.1 hs).le]; ring
      rw [hs, ih2, M.stateCov_succ_right le_rfl, M.stateCov_succ_succ, M.predVar_succ]
      ring

/-! ### The closed form over `N` years -/

variable (N : ℕ)

/-- The covariance of the shocks `θ_0, …, θ_{N-1}`: the level part `L` of `K = L + N`. -/
noncomputable def stateCovMat : Matrix (Fin N) (Fin N) ℝ := of fun t s => M.stateCov t s

/-- The covariance `K` of the observations `x_0, …, x_{N-1}`. -/
noncomputable def K : Matrix (Fin N) (Fin N) ℝ := of fun t s => M.covObs t s

/-- `ℓ = cov(x, θ_N)`: the target is next year's shock. -/
noncomputable def ell : Fin N → ℝ := fun t => M.stateCov t N

/-- `Var θ_N`. -/
noncomputable def var : ℝ := M.stateCov N N

/-- The Kalman weights on the `N` observed years. -/
noncomputable def kalmanWeight : Fin N → ℝ := fun s => M.weight N s

theorem K_eq : M.K N = M.stateCovMat N + diagonal fun t : Fin N => M.r t := by
  ext t s
  simp only [K, stateCovMat, covObs, of_apply, Matrix.add_apply, diagonal_apply, Fin.val_inj]

/-- The shock part as a Gram matrix: `L = BDBᵀ`, `B_{tu} = Φ(u,t)` for `u ≤ t`,
`D = diag(σ²)`. -/
theorem stateCovMat_posSemidef : (M.stateCovMat N).PosSemidef := by
  let B : Matrix (Fin N) (Fin N) ℝ := of fun t u => if (u : ℕ) ≤ t then M.trans u t else 0
  have hD : (diagonal fun u : Fin N => M.innov u).PosSemidef :=
    PosSemidef.diagonal fun u => M.innov_nonneg u
  have hE : M.stateCovMat N = B * diagonal (fun u : Fin N => M.innov u) * Bᴴ := by
    ext t s
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, star_trivial, B, of_apply, stateCovMat]
    symm
    rw [Fin.sum_univ_eq_sum_range
      (fun u => (if u ≤ (t : ℕ) then M.trans u t else 0) * M.innov u *
        (if u ≤ (s : ℕ) then M.trans u s else 0)) N]
    simp only [stateCov]
    rw [← sum_subset (s₁ := range (min (t : ℕ) s + 1)) (s₂ := range N)]
    · refine sum_congr rfl fun u hu => ?_
      have hu := Nat.lt_succ_iff.1 (mem_range.1 hu)
      simp only [hu.trans (min_le_left _ _), hu.trans (min_le_right _ _), ite_true]
      ring
    · intro u hu
      simp only [mem_range] at hu ⊢
      omega
    · intro u _ hu
      simp only [mem_range, Nat.lt_succ_iff, le_min_iff, not_and_or, not_le] at hu
      rcases hu with hu | hu
      · simp [hu.not_ge]
      · simp [hu.not_ge]
  rw [hE]
  exact hD.mul_mul_conjTranspose_same B

/-- **`K ≻ 0`**: a shock part `⪰ 0` plus positive noise. -/
theorem K_posDef : (M.K N).PosDef := by
  rw [K_eq]
  exact PosDef.posSemidef_add (M.stateCovMat_posSemidef N) (PosDef.diagonal fun t => M.r_pos t)

/-- The Kalman weights solve `K g = ℓ`. -/
theorem K_mulVec_weight : M.K N *ᵥ M.kalmanWeight N = M.ell N := by
  ext t
  simp only [mulVec, dotProduct, K, of_apply, kalmanWeight, ell]
  rw [Fin.sum_univ_eq_sum_range (fun s => M.covObs t s * M.weight N s) N]
  exact (M.normal_eq N).1 t t.isLt

/-- **The Kalman recursion gives the closed-form predictor**: its weights are the best linear
predictor `K⁻¹ℓ` of next year's shock from all `N` years (`Core.blup` with no fixed effect). -/
theorem weight_eq_blup :
    M.kalmanWeight N = Core.blup (M.K N) (0 : Matrix (Fin N) (Fin 0) ℝ) (M.ell N) 0 := by
  have hK := M.K_posDef N
  simp only [Core.blup, zero_mulVec, add_zero]
  rw [← M.K_mulVec_weight N, mulVec_mulVec, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit), one_mulVec]

/-- **Its error is Kalman's `P_N`**. -/
theorem predMse_weight :
    Core.predMse (M.K N) (M.ell N) (M.var N) (M.kalmanWeight N) = M.predVar N := by
  have h2 := (M.normal_eq N).2
  have hd : M.kalmanWeight N ⬝ᵥ M.ell N = ∑ s ∈ range N, M.stateCov s N * M.weight N s := by
    simp only [dotProduct, kalmanWeight, ell]
    rw [Fin.sum_univ_eq_sum_range (fun s => M.weight N s * M.stateCov s N) N]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Core.predMse, K_mulVec_weight, hd, h2, var]
  ring

/-- **The Kalman predictor is optimal**: no linear predictor of `θ_N` from `x_0, …, x_{N-1}`
has a smaller error than `P_N`. -/
theorem weight_optimal (d : Fin N → ℝ) :
    M.predVar N ≤ Core.predMse (M.K N) (M.ell N) (M.var N) d := by
  rw [← M.predMse_weight N, M.weight_eq_blup N]
  exact Core.blup_optimal (M.K_posDef N) (fun _ _ _ => Subsingleton.elim _ _) _ _ 0
    (Subsingleton.elim _ _)

/-! ### Reading off the weights -/

/-- **Nonnegative weights** when the shock never flips sign (`φ_t ≥ 0`): with one state
dimension the per-period weights are a discounted credibility sequence. -/
theorem weight_nonneg (hφ : ∀ t, 0 ≤ M.φ t) (T s : ℕ) : 0 ≤ M.weight T s := by
  induction T with
  | zero => exact le_rfl
  | succ T ih =>
    obtain ⟨h0, h1⟩ := M.gain_mem T
    simp only [weight]
    have : 0 ≤ (1 - M.gain T) * M.weight T s := mul_nonneg (by linarith) ih
    have : 0 ≤ M.gain T * if s = T then (1 : ℝ) else 0 := mul_nonneg h0 (by split_ifs <;> norm_num)
    exact mul_nonneg (hφ T) (by linarith)

/-- **The weight on year `s`**: `g_T(s) = k_s Φ(s,T) Π_{s<u<T}(1 - k_u)` for `s < T`. -/
theorem weight_eq_prod {T s : ℕ} (h : s < T) :
    M.weight T s = M.gain s * M.trans s T * ∏ u ∈ Ico (s + 1) T, (1 - M.gain u) := by
  induction T with
  | zero => exact absurd h (Nat.not_lt_zero s)
  | succ T ih =>
    rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | rfl
    · simp only [weight, h'.ne, ite_false, mul_zero, add_zero, ih h',
        M.trans_succ h'.le]
      rw [prod_Ico_succ_top (Nat.succ_le_of_lt h')]
      ring
    · simp [weight, M.weight_eq_zero le_rfl, trans_succ, trans_self]
      ring

/-! ### AR(1) in its stationary law is `Factor`'s `ar1` -/

/-- With `φ_t = φ` and `q_t = p₀(1 - φ²)` the shock has constant variance `p₀` and
`cov(θ_t, θ_s) = p₀φ^|t-s|`: the `Factor` model's AR(1) autocovariance. -/
theorem stateCovMat_eq_ar1 {φ : ℝ} (hφ : ∀ t, M.φ t = φ) (hq : ∀ t, M.q t = M.p0 * (1 - φ ^ 2)) :
    M.stateCovMat N = Factor.ar1 N M.p0 φ := by
  have hv : ∀ t, M.stateCov t t = M.p0 := by
    intro t
    induction t with
    | zero => simp [stateCov, innov, trans]
    | succ t ih => rw [stateCov_succ_succ, ih, hφ, hq]; ring
  have hts : ∀ t k, M.stateCov t (t + k) = M.p0 * φ ^ k := by
    intro t k
    induction k with
    | zero => simp [hv]
    | succ k ih =>
      rw [← add_assoc, M.stateCov_succ_right (Nat.le_add_right t k), ih, hφ]
      ring
  ext t s
  simp only [stateCovMat, Factor.ar1, of_apply]
  split_ifs with h
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, hts]; congr 2; omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [M.stateCov_comm, hk, hts]; congr 2; omega

end Kalman

end Credibility
