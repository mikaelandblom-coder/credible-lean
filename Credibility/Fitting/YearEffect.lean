import Credibility.Fitting.Estimation
import Credibility.Fitting.OffDiagonal
/-!
# Removing a year effect forces the mean residual covariance (Finding 64, S106 (a))

A common year effect is often removed before the cross-cohort correlation is read off:
each year's observations minus that year's (volume-weighted) index, estimated from the
same cohorts. This is a linear map `P = I − 1aᵀ` on each year's vector of cohort
observations, with index weights `aₖ` summing to one. Whatever the covariance `Σ` of a
year's noise, the residuals have covariance `PΣPᵀ`, and `aᵀP = 0`, so
`aᵀ(PΣPᵀ)a = 0`: the `a`-weighted off-diagonal covariances add up to minus the weighted
variances. With equal weights, `1ᵀ(PΣP)1 = 0` for `P = I − 11ᵀ/J`, and the mean
off-diagonal residual covariance is `−1/(J − 1)` times the mean variance, for every `Σ`.

The same holds for data, not only for moments: for the thesis's pair estimator
`Qᵢⱼ = Σₜ √(wᵢₜwⱼₜ)(Xᵢₜ − μ̂ᵢ)(Xⱼₜ − μ̂ⱼ)` (`Model.qHat`), with volumes proportional
across years (`wⱼₜ = vⱼuₜ`) and residuals whose `v`-weighted sum over cohorts is the
same in every year, `Σᵢⱼ √(vᵢvⱼ) Qᵢⱼ = 0` exactly. With equal volumes the pooled
correlation `ρ̂` (`Model.rhoPooled`, with the cohorts' own `σ̂ⱼ`) is then
`−Σσ̂ⱼ² / Σ_{i≠j} σ̂ᵢσ̂ⱼ ≤ −1/(J − 1)`, equal to it when the `σ̂ⱼ` agree.

So a pooled `ρ̂` near `−1/(J − 1)` after removing a year effect says nothing about the
cross-cohort correlation: it is forced (S86's `−0.01` with `J = 121`).

Main results: `vecMul_removeMap`, `removed_cov_weighted`, `removed_offDiag_weighted`,
`removed_cov_equal`, `removed_offDiag_mean`, `pair_sum_removed`, `pair_offDiag_removed`,
`rhoPooled_removed`, `rhoPooled_removed_le`.
-/

open Finset Matrix

namespace Credibility.YearEffect

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

/-! ### Moments: the residual covariance `PΣPᵀ` -/

/-- Removing a year index with weights `a`: `P = I − 1aᵀ`, so `(PX)ⱼ = Xⱼ − Σₖ aₖXₖ`. -/
def removeMap (a : J → ℝ) : Matrix J J ℝ := 1 - Matrix.of fun _ k => a k

/-- `aᵀP = 0` when the index weights sum to one. -/
lemma vecMul_removeMap (a : J → ℝ) (ha : ∑ j, a j = 1) : a ᵥ* removeMap a = 0 := by
  ext k
  simp only [removeMap, Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.sub_apply, Matrix.of_apply,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha, one_mul]
  simp [Matrix.one_apply]

/-- **The weighted identity.** For index weights summing to one and any `Σ`,
`aᵀ(PΣPᵀ)a = 0`. -/
theorem removed_cov_weighted (a : J → ℝ) (ha : ∑ j, a j = 1) (S : Matrix J J ℝ) :
    a ⬝ᵥ ((removeMap a * S * (removeMap a)ᵀ) *ᵥ a) = 0 := by
  rw [dotProduct_mulVec, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_removeMap a ha,
    zero_vecMul, zero_vecMul, zero_dotProduct]

omit [DecidableEq J] in
lemma sum_sum_eq_dotProduct (a : J → ℝ) (M : Matrix J J ℝ) :
    ∑ i, ∑ j, a i * a j * M i j = a ⬝ᵥ (M *ᵥ a) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The weighted off-diagonal residual covariances add up to minus the weighted variances:
`Σ_{i≠j} aᵢaⱼ(PΣPᵀ)ᵢⱼ = −Σⱼ aⱼ²(PΣPᵀ)ⱼⱼ`, for any `Σ`. -/
theorem removed_offDiag_weighted (a : J → ℝ) (ha : ∑ j, a j = 1) (S : Matrix J J ℝ) :
    ∑ p ∈ (univ : Finset J).offDiag,
        a p.1 * a p.2 * (removeMap a * S * (removeMap a)ᵀ) p.1 p.2
      = -∑ j, a j ^ 2 * (removeMap a * S * (removeMap a)ᵀ) j j := by
  set M := removeMap a * S * (removeMap a)ᵀ
  refine (Finset.sum_offDiag_eq (univ : Finset J) (fun i j => a i * a j * M i j)).trans ?_
  rw [sum_sum_eq_dotProduct, removed_cov_weighted a ha]
  simp [sq]

/-- Equal weights: `P = I − 11ᵀ/J`. -/
noncomputable def centering (J : Type*) [Fintype J] [DecidableEq J] : Matrix J J ℝ :=
  removeMap fun _ => 1 / (Fintype.card J : ℝ)

lemma centering_transpose : (centering J)ᵀ = centering J := by
  ext i j; simp [centering, removeMap, Matrix.one_apply, eq_comm]

/-- **The equal-volume identity** `1ᵀ(PΣP)1 = 0`, `P = I − 11ᵀ/J`, for any `Σ`. -/
theorem removed_cov_equal [Nonempty J] (S : Matrix J J ℝ) :
    (fun _ => (1 : ℝ)) ⬝ᵥ ((centering J * S * centering J) *ᵥ fun _ => 1) = 0 := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by positivity
  have h := removed_cov_weighted (fun _ : J => 1 / (Fintype.card J : ℝ))
    (by simp [hJ]) S
  rw [← centering, centering_transpose] at h
  have hc : (fun _ : J => 1 / (Fintype.card J : ℝ)) = (1 / (Fintype.card J : ℝ)) • fun _ => 1 := by
    ext; simp
  rw [hc, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by simp [hJ])

/-- **The forced mean.** With equal weights, the mean off-diagonal residual covariance is
`−1/(J − 1)` times the mean residual variance, for any `Σ`. -/
theorem removed_offDiag_mean (hJ : 2 ≤ Fintype.card J) (S : Matrix J J ℝ) :
    (∑ p ∈ (univ : Finset J).offDiag, (centering J * S * centering J) p.1 p.2)
        / #(univ : Finset J).offDiag
      = -(1 / ((Fintype.card J : ℝ) - 1))
          * ((∑ j, (centering J * S * centering J) j j) / Fintype.card J) := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have h := removed_cov_equal S
  have hsum : ∑ p ∈ (univ : Finset J).offDiag, (centering J * S * centering J) p.1 p.2
      = -∑ j, (centering J * S * centering J) j j := by
    set M := centering J * S * centering J
    refine (Finset.sum_offDiag_eq (univ : Finset J) (fun i j => M i j)).trans ?_
    have := sum_sum_eq_dotProduct (fun _ => (1 : ℝ)) M
    simp only [one_mul] at this
    rw [this, h]; ring
  have hcard : (#(univ : Finset J).offDiag : ℝ) = Fintype.card J * (Fintype.card J - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ]
    have : 1 ≤ Fintype.card J := by omega
    rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring
  have h1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  have h0 : (Fintype.card J : ℝ) ≠ 0 := by positivity
  rw [hsum, hcard]; field_simp

/-! ### Data: the thesis's pair estimator after removing a year effect -/

variable (w : J → T → ℝ)

omit [DecidableEq J] in
/-- **The weighted identity for the pair estimator.** Volumes proportional across years,
`wⱼₜ = vⱼuₜ`, and data whose `v`-weighted sum over cohorts is the same `c` in every year
(as after subtracting the `v`-weighted year index and adding back any constant):
`Σᵢⱼ √(vᵢvⱼ) Qᵢⱼ = 0`, exactly, for every outcome. -/
theorem pair_sum_removed [Nonempty T] {v : J → ℝ} {u : T → ℝ} (hv : ∀ j, 0 < v j)
    (hu : ∀ t, 0 < u t) (hw : ∀ j t, w j t = v j * u t) {c : ℝ} (X : J × T → ℝ)
    (hX : ∀ t, ∑ j, v j * X (j, t) = c) :
    ∑ i, ∑ j, √(v i * v j) * Model.qHat w X i j = 0 := by
  set U : ℝ := ∑ t, u t
  have hU : 0 < U := sum_pos (fun t _ => hu t) univ_nonempty
  have hmu : ∀ j, Model.muHat w X j = ∑ t, u t / U * X (j, t) := by
    intro j
    simp only [Core.muHat, Core.wtot, Finset.mem_univ, hw, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_div_mul_left _ _ (hv j).ne']
  have hvmu : ∑ j, v j * Model.muHat w X j = c := by
    simp only [hmu, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ t, ∑ j, v j * (u t / U * X (j, t)) = u t / U * c := fun t => by
      rw [← hX t, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [this, ← Finset.sum_mul, ← Finset.sum_div]
    rw [div_self hU.ne', one_mul]
  have hdev : ∀ t, ∑ j, v j * (X (j, t) - Model.muHat w X j) = 0 := by
    intro t; simp only [mul_sub, Finset.sum_sub_distrib, hX t, hvmu, sub_self]
  have hsq : ∀ i j t, √(v i * v j) * √(w i t * w j t) = v i * v j * u t := by
    intro i j t
    rw [← Real.sqrt_mul (mul_pos (hv i) (hv j)).le, hw, hw,
      show v i * v j * (v i * u t * (v j * u t)) = (v i * v j * u t) ^ 2 by ring,
      Real.sqrt_sq (mul_pos (mul_pos (hv i) (hv j)) (hu t)).le]
  calc ∑ i, ∑ j, √(v i * v j) * Model.qHat w X i j
      = ∑ t, u t * ((∑ i, v i * (X (i, t) - Model.muHat w X i))
          * ∑ j, v j * (X (j, t) - Model.muHat w X j)) := by
        have key : ∀ i j, √(v i * v j) * Model.qHat w X i j = ∑ t, u t *
            ((v i * (X (i, t) - Model.muHat w X i)) * (v j * (X (j, t) - Model.muHat w X j))) := by
          intro i j
          simp only [Core.qHat_univ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← mul_assoc, ← mul_assoc, hsq]; ring
        simp only [key, Finset.mul_sum, Finset.sum_mul]
        refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
        refine Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = 0 := by simp [hdev]

/-- The same, split into pairs and cohorts: `Σ_{i≠j} √(vᵢvⱼ)Qᵢⱼ = −Σⱼ vⱼQⱼⱼ`. -/
theorem pair_offDiag_removed [Nonempty T] {v : J → ℝ} {u : T → ℝ} (hv : ∀ j, 0 < v j)
    (hu : ∀ t, 0 < u t) (hw : ∀ j t, w j t = v j * u t) {c : ℝ} (X : J × T → ℝ)
    (hX : ∀ t, ∑ j, v j * X (j, t) = c) :
    ∑ p ∈ (univ : Finset J).offDiag, √(v p.1 * v p.2) * Model.qHat w X p.1 p.2
      = -∑ j, v j * Model.qHat w X j j := by
  refine (Finset.sum_offDiag_eq univ (fun i j => √(v i * v j) * Model.qHat w X i j)).trans ?_
  rw [pair_sum_removed w hv hu hw X hX, zero_sub]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Real.sqrt_mul_self (hv j).le]

/-- The cohort's own `σ̂ⱼ = √(Qⱼⱼ/(T − 1))`, the Bühlmann–Straub within estimator (eq. 41). -/
noncomputable def sigHat (X : J × T → ℝ) (j : J) : ℝ :=
  √(Model.qHat w X j j / ((Fintype.card T : ℝ) - 1))

/-- **The pooled `ρ̂` after removing an equal-weight year index.** Equal volumes across
cohorts (`wⱼₜ = uₜ`) and a common cohort sum in every year: the pooled correlation with
the cohorts' own `σ̂ⱼ` is exactly `−Σⱼσ̂ⱼ² / Σ_{i≠j} σ̂ᵢσ̂ⱼ`. -/
theorem rhoPooled_removed (hT : 2 ≤ Fintype.card T) {u : T → ℝ} (hu : ∀ t, 0 < u t)
    (hw : ∀ j t, w j t = u t) {c : ℝ} (X : J × T → ℝ) (hX : ∀ t, ∑ j, X (j, t) = c) :
    Model.rhoPooled w (sigHat w X) X
      = -(∑ j, sigHat w X j ^ 2)
          / ∑ p ∈ (univ : Finset J).offDiag, sigHat w X p.1 * sigHat w X p.2 := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hw' : ∀ j t, w j t = (fun _ => (1 : ℝ)) j * u t := fun j t => by simp [hw]
  have hoff := pair_offDiag_removed w (v := fun _ => 1) (fun _ => one_pos) hu hw' X
    (c := c) (by simpa using hX)
  simp only [mul_one, Real.sqrt_one, one_mul] at hoff
  have hT1 : (0 : ℝ) < (Fintype.card T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
    linarith
  have hU : 0 < ∑ t, u t := sum_pos (fun t _ => hu t) univ_nonempty
  have hden : ∀ i j : J, Core.count (fun _ => univ) w i j
      + Model.sqrtSum w i j ^ 2 / (Model.wtot w i * Model.wtot w j) = (Fintype.card T : ℝ) - 1 := by
    intro i j
    have hs : Model.sqrtSum w i j = ∑ t, u t := by
      simp only [Core.sqrtSum_univ, hw]
      exact Finset.sum_congr rfl fun t _ => Real.sqrt_mul_self (hu t).le
    have ht : ∀ k, Model.wtot w k = ∑ t, u t := fun k => by simp [Core.wtot, hw]
    rw [Core.count_univ w ((ht i).trans_ne hU.ne') ((ht j).trans_ne hU.ne'), hs, ht, ht, sq,
      div_self (mul_pos hU hU).ne']; ring
  have hqjj : ∀ j, 0 ≤ Model.qHat w X j j := fun j => by
    simp only [Core.qHat_univ]
    exact Finset.sum_nonneg fun t _ => by
      rw [mul_assoc]; exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  have hsig : ∀ j, sigHat w X j ^ 2 = Model.qHat w X j j / ((Fintype.card T : ℝ) - 1) :=
    fun j => Real.sq_sqrt (div_nonneg (hqjj j) hT1.le)
  simp only [Model.rhoPooled, Core.rhoPooled, hden, hoff]
  rw [← Finset.sum_mul]
  simp only [hsig, ← Finset.sum_div]
  rw [neg_div, neg_div, div_div, mul_comm]

/-- **At most `−1/(J − 1)`.** Under `rhoPooled_removed`'s assumptions, with `J ≥ 2` and no
constant cohort (`Qⱼⱼ > 0`), the pooled `ρ̂` is at most `−1/(J − 1)` (Cauchy–Schwarz;
equality when the `σ̂ⱼ` agree), whatever the true covariance. -/
theorem rhoPooled_removed_le (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J)
    {u : T → ℝ} (hu : ∀ t, 0 < u t) (hw : ∀ j t, w j t = u t) {c : ℝ} (X : J × T → ℝ)
    (hX : ∀ t, ∑ j, X (j, t) = c) (hq : ∀ j, 0 < Model.qHat w X j j) :
    Model.rhoPooled w (sigHat w X) X ≤ -(1 / ((Fintype.card J : ℝ) - 1)) := by
  rw [rhoPooled_removed w hT hu hw X hX]
  set s := sigHat w X
  have hT1 : (0 : ℝ) < (Fintype.card T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
    linarith
  have hs : ∀ j, 0 < s j := fun j => Real.sqrt_pos.mpr (div_pos (hq j) hT1)
  have hJ1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  have hB : ∑ p ∈ (univ : Finset J).offDiag, s p.1 * s p.2
      = (∑ j, s j) ^ 2 - ∑ j, s j ^ 2 := by
    refine (Finset.sum_offDiag_eq univ (fun i j => s i * s j)).trans ?_
    rw [sq, Finset.sum_mul_sum]; simp [sq]
  have hBpos : 0 < ∑ p ∈ (univ : Finset J).offDiag, s p.1 * s p.2 := by
    have hne : (univ : Finset J).offDiag.Nonempty := by
      rw [← Finset.card_pos, Finset.offDiag_card, Finset.card_univ]
      exact Nat.sub_pos_of_lt (by nlinarith)
    exact sum_pos (fun p _ => mul_pos (hs _) (hs _)) hne
  have hCS : (∑ j, s j) ^ 2 ≤ Fintype.card J * ∑ j, s j ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset J)) (f := s)
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hJ1 hBpos, one_mul, hB]
  nlinarith

end Credibility.YearEffect
