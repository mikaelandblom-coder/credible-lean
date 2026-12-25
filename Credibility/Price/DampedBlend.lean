import Credibility.Core.BalanceShift
import Credibility.Price.DampedTable
/-!
# When the blend beats the average on a wrong covariance table (Finding 196; extension, distribution-free)

`y` are the cohort estimates, `Cov y = K`, levels uncorrelated with variance `τ²`
(`Cov(y, μ) = τ²I`). The blend moves an average `aᵀy` towards each cohort's own estimate by one
factor per cohort, `fⱼ = aᵀy + zⱼ(yⱼ - aᵀy)` (`blendAround`; with GLS weights for `a` it is
`blendWeight`, the app's rate). `a` and `z` are given numbers, made from some working table. Is it
better than `aᵀy` for every cohort? The error is added over the cohorts with weights `uⱼ`
(`weightedMse`; `u = 1` is `sumMse`, `u` the volumes gives the volume-weighted error).

* **Exact** (`weightedMse_blendAround_sub`): `MSE(f) - MSE(aᵀy)` is
  `Σ uⱼ(zⱼ² Var(yⱼ - aᵀy) - 2τ²zⱼ(1 - aⱼ)) + 2 wᵀKa`, `w = u∘z - (Σuᵢzᵢ)a` (`tilt`). For the fitted
  rate of `DampedTable` the last term is absent for every `a`; here it is not.
* **The condition** (`weightedMse_blendAround_le`): if the average is weighted by credibility,
  `aⱼ ∝ uⱼzⱼ`, the last term is zero for every `K`, and the factor-two condition of Finding 132
  is enough, for factors no larger than the working table supports.
* **No other average will do** (`exists_lt_weightedMse_blendAround`): if `a` is not
  proportional to `u∘z`, then for every noise covariance there is another one with the same variance
  for *every* difference between cohorts under which the blend is worse than the average.
* **How much can be lost** (`weightedMse_blendAround_le_add`): for any average, at most
  `2√((2τ²/t)·V̂ar(wᵀy)·Var(aᵀy))`.
* **The app's blend** has GLS weights, which are not `∝ z` for a correlated table:
  `lt_sumMse_blend_exact_differences` (the working table gives every difference its true
  variance, the fitted rate wins, the blend loses) and `lt_sumMse_blend_damped_half` (independent
  cohorts, true variances, table damped halfway: the blend can lose, here by little).

`K̂` is a given matrix, as in `DampedTable`. Second moments only. `weightedMse` is the actual mean
squared error when `Σaⱼ = 1`.
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The mean squared error added over the cohorts with weights `uⱼ`, when cohort `j` is given the
rate `d jᵀy`; `sumMse` is the case `u = 1`. -/
def weightedMse (u : J → ℝ) (K : Matrix J J ℝ) (τ2 : ℝ) (d : J → J → ℝ) : ℝ :=
  ∑ j, u j * predMse K ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j) (d j)

lemma weightedMse_one (K : Matrix J J ℝ) (τ2 : ℝ) (d : J → J → ℝ) :
    weightedMse 1 K τ2 d = sumMse K τ2 d := by
  simp [weightedMse, sumMse]

/-- The weights of `yⱼ - aᵀy`. -/
def ownMinusAvg (a : J → ℝ) (j : J) : J → ℝ := Pi.single j 1 - a

/-- The weights of the blend of cohort `j` around the average `a`: `aᵀy + zⱼ(yⱼ - aᵀy)`. -/
def blendAround (a z : J → ℝ) (j : J) : J → ℝ := a + z j • ownMinusAvg a j

/-- What the average's weights lack to be proportional to the credibilities:
`w = u∘z - (Σuᵢzᵢ)a`. -/
def tilt (u z a : J → ℝ) : J → ℝ := fun i => u i * z i - (∑ j, u j * z j) * a i

/-- The thesis blend is the blend around the GLS average. -/
theorem blendWeight_eq_blendAround (K : Matrix J J ℝ) (z : J → ℝ) (j : J) :
    blendWeight K j (z j) = blendAround (glsWeight K) z j := by
  ext i
  simp only [blendWeight, blendAround, ownMinusAvg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  ring

variable {K K' V : Matrix J J ℝ} {τ2 t : ℝ} {u a z : J → ℝ}

lemma sum_ownMinusAvg (ha : ∑ i, a i = 1) (j : J) : ∑ i, ownMinusAvg a j i = 0 := by
  simp [ownMinusAvg, sum_sub_distrib, ha]

omit [DecidableEq J] in
lemma sum_tilt (ha : ∑ i, a i = 1) : ∑ i, tilt u z a i = 0 := by
  simp [tilt, sum_sub_distrib, ← mul_sum, ha]

/-- `Σⱼ uⱼzⱼ(eⱼ - a) = w`. -/
lemma sum_smul_ownMinusAvg (u z a : J → ℝ) :
    ∑ j, (u j * z j) • ownMinusAvg a j = tilt u z a := by
  ext i
  simp [ownMinusAvg, tilt, Finset.sum_apply, mul_sub, sum_sub_distrib, sum_mul, Pi.single_apply]

/-- **Finding 196, exact.** `Cov y = K`, levels with variance `τ²`; any average `a`, any factors
`z`, any weights `u`. -/
theorem weightedMse_blendAround_sub (hK : K.IsHermitian) (τ2 : ℝ) (u a z : J → ℝ) :
    weightedMse u K τ2 (blendAround a z) - weightedMse u K τ2 (fun _ => a)
      = ∑ j, u j * (z j ^ 2 * (ownMinusAvg a j ⬝ᵥ (K *ᵥ ownMinusAvg a j))
          - 2 * τ2 * (z j * (1 - a j)))
        + 2 * (tilt u z a ⬝ᵥ (K *ᵥ a)) := by
  rw [weightedMse, weightedMse, ← sum_smul_ownMinusAvg, sum_dotProduct, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h3 : ownMinusAvg a j ⬝ᵥ (τ2 • 1 : Matrix J J ℝ) j = τ2 * (1 - a j) := by
    simp [ownMinusAvg, dotProduct, Matrix.one_apply, mul_comm]
  simp only [predMse, blendAround, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, h3,
    dotProduct_mulVec_comm_of_isHermitian hK a (ownMinusAvg a j)]
  ring

/-- The part of the difference made of contrasts is not positive under the factor-two condition, for
any average `a`: the factors are not too large in total on the working table `K̂` (with working
`τ²` `t`), and no contrast has more than `2τ²/t` times its working variance. -/
lemma sum_contrast_part_nonpos (ha : ∑ i, a i = 1) (hu : ∀ j, 0 ≤ u j) (hτ : 0 ≤ τ2) (ht : 0 < t)
    (hz : ∑ j, u j * (z j ^ 2 * (ownMinusAvg a j ⬝ᵥ (K' *ᵥ ownMinusAvg a j)))
      ≤ t * ∑ j, u j * (z j * (1 - a j)))
    (h : ∀ c : J → ℝ, ∑ i, c i = 0 → c ⬝ᵥ (K *ᵥ c) ≤ 2 * (τ2 / t) * (c ⬝ᵥ (K' *ᵥ c))) :
    ∑ j, u j * (z j ^ 2 * (ownMinusAvg a j ⬝ᵥ (K *ᵥ ownMinusAvg a j))
      - 2 * τ2 * (z j * (1 - a j))) ≤ 0 := by
  have h1 : ∑ j, u j * (z j ^ 2 * (ownMinusAvg a j ⬝ᵥ (K *ᵥ ownMinusAvg a j)))
      ≤ 2 * (τ2 / t) * ∑ j, u j * (z j ^ 2 * (ownMinusAvg a j ⬝ᵥ (K' *ᵥ ownMinusAvg a j))) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (h _ (sum_ownMinusAvg ha j))
      (mul_nonneg (hu j) (sq_nonneg (z j)))
    linarith
  have h2 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2 * (τ2 / t))
  have h3 : 2 * (τ2 / t) * (t * ∑ j, u j * (z j * (1 - a j)))
      = ∑ j, u j * (2 * τ2 * (z j * (1 - a j))) := by
    have e : 2 * (τ2 / t) * (t * ∑ j, u j * (z j * (1 - a j)))
        = 2 * τ2 * ∑ j, u j * (z j * (1 - a j)) := by field_simp
    rw [e, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [mul_sub, sum_sub_distrib] at h1 h2 h3 ⊢
  linarith

/-- **Finding 196, the condition.** The average is weighted by credibility, `uⱼzⱼ = s·aⱼ`.
On the working table `K̂` (with working `τ²` `t`) the factors are not too large in total,
`Σuⱼzⱼ²V̂ar(yⱼ - aᵀy) ≤ t Σuⱼzⱼ(1 - aⱼ)`: this holds if every `zⱼ` lies between `0` and the
working best factor `t(1 - aⱼ)/V̂ar(yⱼ - aᵀy)` (`sum_sq_mul_le_of_le`). If no contrast has more than
`2τ²/t` times its working variance, the blend is no worse than the average, in the error weighted
by `u`. -/
theorem weightedMse_blendAround_le (hK : K.IsHermitian) (ha : ∑ i, a i = 1) (hu : ∀ j, 0 ≤ u j)
    (hτ : 0 ≤ τ2) (ht : 0 < t) {s : ℝ} (hs : ∀ j, u j * z j = s * a j)
    (hz : ∑ j, u j * (z j ^ 2 * (ownMinusAvg a j ⬝ᵥ (K' *ᵥ ownMinusAvg a j)))
      ≤ t * ∑ j, u j * (z j * (1 - a j)))
    (h : ∀ c : J → ℝ, ∑ i, c i = 0 → c ⬝ᵥ (K *ᵥ c) ≤ 2 * (τ2 / t) * (c ⬝ᵥ (K' *ᵥ c))) :
    weightedMse u K τ2 (blendAround a z) ≤ weightedMse u K τ2 (fun _ => a) := by
  have hw : tilt u z a = 0 := by
    ext i
    simp only [tilt, hs, ← mul_sum, ha, Pi.zero_apply]
    ring
  rw [← sub_nonpos, weightedMse_blendAround_sub hK, hw, zero_dotProduct, mul_zero, add_zero]
  exact sum_contrast_part_nonpos ha hu hτ ht hz h

/-- **Finding 196, any average: how much the blend can lose.** Under the factor-two condition the
blend around any average `a` (the app's GLS average too) loses at most
`2√((2τ²/t)·V̂ar(wᵀy)·Var(aᵀy))`, `w = u∘z - (Σuᵢzᵢ)a`: little if the average's weights are nearly
proportional to `u∘z`, or if the average itself has little noise. -/
theorem weightedMse_blendAround_le_add (hK : K.PosDef) (ha : ∑ i, a i = 1)
    (hu : ∀ j, 0 ≤ u j) (hτ : 0 ≤ τ2) (ht : 0 < t)
    (hz : ∑ j, u j * (z j ^ 2 * (ownMinusAvg a j ⬝ᵥ (K' *ᵥ ownMinusAvg a j)))
      ≤ t * ∑ j, u j * (z j * (1 - a j)))
    (h : ∀ c : J → ℝ, ∑ i, c i = 0 → c ⬝ᵥ (K *ᵥ c) ≤ 2 * (τ2 / t) * (c ⬝ᵥ (K' *ᵥ c))) :
    weightedMse u K τ2 (blendAround a z) ≤ weightedMse u K τ2 (fun _ => a)
      + 2 * √(2 * (τ2 / t) * (tilt u z a ⬝ᵥ (K' *ᵥ tilt u z a)) * (a ⬝ᵥ (K *ᵥ a))) := by
  have hw : ∑ i, tilt u z a i = 0 := sum_tilt ha
  have hA : 0 ≤ a ⬝ᵥ (K *ᵥ a) := by simpa using hK.posSemidef.dotProduct_mulVec_nonneg a
  have h1 : tilt u z a ⬝ᵥ (K *ᵥ a)
      ≤ √(2 * (τ2 / t) * (tilt u z a ⬝ᵥ (K' *ᵥ tilt u z a)) * (a ⬝ᵥ (K *ᵥ a))) :=
    Real.le_sqrt_of_sq_le ((sq_dotProduct_mulVec_le hK _ _).trans
      (mul_le_mul_of_nonneg_right (h _ hw) hA))
  have h2 := weightedMse_blendAround_sub hK.isHermitian τ2 u a z
  have h3 := sum_contrast_part_nonpos (u := u) (z := z) ha hu hτ ht hz h
  linarith

/-- The cap on the factors, cohort by cohort: `0 ≤ zⱼ` and `zⱼV̂ar(yⱼ - aᵀy) ≤ t(1 - aⱼ)`. -/
lemma sum_sq_mul_le_of_le (hu : ∀ j, 0 ≤ u j) (hz0 : ∀ j, 0 ≤ z j)
    (hz : ∀ j, z j * (ownMinusAvg a j ⬝ᵥ (K' *ᵥ ownMinusAvg a j)) ≤ t * (1 - a j)) :
    ∑ j, u j * (z j ^ 2 * (ownMinusAvg a j ⬝ᵥ (K' *ᵥ ownMinusAvg a j)))
      ≤ t * ∑ j, u j * (z j * (1 - a j)) := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have := mul_le_mul_of_nonneg_left (hz j) (mul_nonneg (hu j) (hz0 j))
  linarith

/-- **Finding 196, damping halfway.** Independent cohorts with known variances `vⱼ ≥ 0`, `τ²` known,
any estimate `Σ̂ ⪰ 0` damped by `θ ≤ 1/2`. The blend around the credibility-weighted average is no
worse than that average if each `zⱼ` is between `0` and the best factor on the damped table. -/
theorem weightedMse_blendAround_damped_indep_le_of_half {θ : ℝ} {S : Matrix J J ℝ} {v : J → ℝ}
    (hτ : 0 < τ2) (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hS : S.PosSemidef) (hv : ∀ i, 0 ≤ v i)
    (ha : ∑ i, a i = 1) (hu : ∀ j, 0 ≤ u j) {s : ℝ} (hs : ∀ j, u j * z j = s * a j)
    (hz0 : ∀ j, 0 ≤ z j)
    (hz : ∀ j, z j * (ownMinusAvg a j ⬝ᵥ (dampedCov τ2 θ S (diagonal v) *ᵥ ownMinusAvg a j))
      ≤ τ2 * (1 - a j)) :
    weightedMse u (diagonal v + τ2 • 1) τ2 (blendAround a z)
      ≤ weightedMse u (diagonal v + τ2 • 1) τ2 (fun _ => a) :=
  weightedMse_blendAround_le (PosDef.posSemidef_add (PosSemidef.diagonal hv)
      (PosDef.one.smul hτ)).isHermitian ha hu hτ.le hτ hs (sum_sq_mul_le_of_le hu hz0 hz)
    (dampedCov_contrast_le hτ hθ0 hS (damped_indep_bound_of_half hτ hθ hv))

/-! ### No other average is protected -/

/-- **Finding 196, necessity.** `V ≻ 0` any noise covariance, `a` any average that is not
proportional to `u∘z`. Some noise covariance `V' ≻ 0` gives every contrast the same variance as `V`,
and under it the blend is worse than the average. So no condition on the variances of differences
between cohorts can protect the blend around `a`. -/
theorem exists_lt_weightedMse_blendAround (hV : V.PosDef) (τ2 : ℝ) (ha : ∑ i, a i = 1)
    (hw : tilt u z a ≠ 0) :
    ∃ V' : Matrix J J ℝ, V'.PosDef ∧
      (∀ c : J → ℝ, ∑ i, c i = 0 → c ⬝ᵥ (V' *ᵥ c) = c ⬝ᵥ (V *ᵥ c)) ∧
      weightedMse u (V' + τ2 • 1) τ2 (fun _ => a)
        < weightedMse u (V' + τ2 • 1) τ2 (blendAround a z) := by
  set w := tilt u z a with hwdef
  have hw1 : ∑ i, w i = 0 := sum_tilt ha
  have hww : 0 < w ⬝ᵥ w := by
    have := dotProduct_star_self_pos_iff.mpr hw
    simpa using this
  set E := weightedMse u (V + τ2 • 1) τ2 (blendAround a z)
    - weightedMse u (V + τ2 • 1) τ2 (fun _ => a) with hE
  -- The shift `r = l·w` and the common part `m` that keeps the matrix positive definite.
  obtain ⟨l, hl⟩ : ∃ l : ℝ, 0 < E + 2 * (l * (w ⬝ᵥ w)) :=
    ⟨(1 - E) / (2 * (w ⬝ᵥ w)), by field_simp; linarith⟩
  set r : J → ℝ := l • w with hr
  set m := r ⬝ᵥ (V⁻¹ *ᵥ r) + 1 with hm
  set D : Matrix J J ℝ := of fun i k => r i + r k + m with hD
  have hDv : ∀ x : J → ℝ, D *ᵥ x = (∑ i, x i) • r + fun _ => r ⬝ᵥ x + m * ∑ i, x i := by
    intro x; ext i
    simp only [hD, mulVec, dotProduct, of_apply, add_mul, sum_add_distrib, ← mul_sum,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hDq : ∀ x : J → ℝ, x ⬝ᵥ (D *ᵥ x)
      = 2 * (∑ i, x i) * (r ⬝ᵥ x) + m * (∑ i, x i) ^ 2 := by
    intro x
    have h1 : x ⬝ᵥ (fun _ => r ⬝ᵥ x + m * ∑ i, x i) = (∑ i, x i) * (r ⬝ᵥ x + m * ∑ i, x i) := by
      simp only [dotProduct, ← sum_mul]
    rw [hDv, dotProduct_add, dotProduct_smul, h1, smul_eq_mul, dotProduct_comm x r]
    ring
  have hDh : D.IsHermitian := by
    ext i k; simp [hD]; ring
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit
  have hpos : (V + D).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (hV.isHermitian.add hDh) fun x hx => ?_
    simp only [star_trivial, add_mulVec, dotProduct_add, hDq]
    set q := ∑ i, x i with hq
    -- `xᵀVx + 2q rᵀx + q² rᵀV⁻¹r = (x + qV⁻¹r)ᵀV(x + qV⁻¹r)`.
    have h1 := hV.posSemidef.dotProduct_mulVec_nonneg (x + q • (V⁻¹ *ᵥ r))
    have h2 : V *ᵥ (V⁻¹ *ᵥ r) = r := by
      rw [mulVec_mulVec, mul_nonsing_inv V hdet, one_mulVec]
    have h3 : (V⁻¹ *ᵥ r) ⬝ᵥ (V *ᵥ x) = r ⬝ᵥ x := by
      rw [dotProduct_mulVec_comm_of_isHermitian hV.isHermitian, h2, dotProduct_comm]
    simp only [star_trivial, mulVec_add, mulVec_smul, h2, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, h3, dotProduct_comm x r,
      dotProduct_comm (V⁻¹ *ᵥ r) r] at h1
    by_cases h0 : q = 0
    · have := hV.dotProduct_mulVec_pos hx
      simp only [star_trivial] at this
      simpa [h0] using this
    · have : 0 < q ^ 2 := by positivity
      rw [hm]; nlinarith
  have hcon : ∀ c : J → ℝ, ∑ i, c i = 0 → c ⬝ᵥ ((V + D) *ᵥ c) = c ⬝ᵥ (V *ᵥ c) := by
    intro c hc
    rw [add_mulVec, dotProduct_add, hDq, hc]; ring
  refine ⟨V + D, hpos, hcon, ?_⟩
  have hI : (τ2 • 1 : Matrix J J ℝ).IsHermitian := by
    ext i k; simp [Matrix.one_apply, eq_comm]
  have hwD : w ⬝ᵥ (D *ᵥ a) = l * (w ⬝ᵥ w) := by
    have h1 : w ⬝ᵥ (fun _ => r ⬝ᵥ a + m * ∑ i, a i) = 0 := by
      simp only [dotProduct, ← sum_mul, hw1, zero_mul]
    rw [hDv, dotProduct_add, h1, ha, one_smul, hr, dotProduct_smul, smul_eq_mul, add_zero]
  have e1 := weightedMse_blendAround_sub (hpos.isHermitian.add hI) τ2 u a z
  have e0 := weightedMse_blendAround_sub (hV.isHermitian.add hI) τ2 u a z
  have hsame : ∀ j, ownMinusAvg a j ⬝ᵥ ((V + D + τ2 • 1) *ᵥ ownMinusAvg a j)
      = ownMinusAvg a j ⬝ᵥ ((V + τ2 • 1) *ᵥ ownMinusAvg a j) := by
    intro j
    rw [add_mulVec (V + D), dotProduct_add, hcon _ (sum_ownMinusAvg ha j), add_mulVec V,
      dotProduct_add]
  have hlin : w ⬝ᵥ ((V + D + τ2 • 1) *ᵥ a) = w ⬝ᵥ ((V + τ2 • 1) *ᵥ a) + l * (w ⬝ᵥ w) := by
    rw [← hwD]
    simp only [add_mulVec, dotProduct_add]
    ring
  simp only [hsame, ← hwdef, hlin] at e1
  rw [← hE, ← hwdef] at e0
  linarith

/-! ### The app's blend: two examples -/

/-- GLS weights from their equation: `K a` constant and `Σaⱼ = 1`. -/
lemma glsWeight_eq_of_mulVec_const [Nonempty J] (hK : K.PosDef) {c : ℝ} (ha : ∑ i, a i = 1)
    (h : K *ᵥ a = fun _ => c) : glsWeight K = a ∧ (invTotal K)⁻¹ = c := by
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have h1 : a = c • (K⁻¹ *ᵥ 1) := by
    have : (fun _ => c : J → ℝ) = c • 1 := by ext; simp
    rw [← mulVec_smul, ← this, ← h, mulVec_mulVec, nonsing_inv_mul K hdet, one_mulVec]
  have h2 : c * invTotal K = 1 := by
    rw [← ha, h1, invTotal, one_dotProduct, mul_sum]; rfl
  have h3 : (invTotal K)⁻¹ = c := (eq_inv_of_mul_eq_one_left h2).symm
  exact ⟨by rw [glsWeight_eq_smul, h3, ← h1], h3⟩

/-- The app's factors, eq. (26): from the GLS weights `a` of `K` and `s² = 1ᵀK⁻¹1⁻¹ = c`. -/
lemma bestZ_eq_of_glsWeight (hK : K.PosDef) {c : ℝ} (ha : glsWeight K = a)
    (hc : (invTotal K)⁻¹ = c) (τ2 : ℝ) (v : J → ℝ) (j : J) :
    (moments K τ2 v j).bestZ = (1 - a j) * τ2 / (τ2 + v j - c) := by
  rw [bestZ_eq hK, ha, hc]

/-- **Finding 196, the app's blend is not protected.** Three cohorts, `τ² = 1`. The working noise
table `V̂` gives every difference between cohorts exactly its true variance. The fitted rate is no
worse than the average, but the blend on the same table (GLS weights and the factors (26), all
strictly between `0` and `1`) is worse. The true noise is nearly common to all cohorts, with
somewhat unequal strength. -/
theorem lt_sumMse_blend_exact_differences :
    ∃ V' V : Matrix (Fin 3) (Fin 3) ℝ, V'.PosDef ∧ V.PosDef ∧
      (∀ c : Fin 3 → ℝ, ∑ i, c i = 0 → c ⬝ᵥ (V *ᵥ c) = c ⬝ᵥ (V' *ᵥ c)) ∧
      (∀ j, 0 < glsWeight (V' + (1 : ℝ) • 1) j ∧ glsWeight (V' + (1 : ℝ) • 1) j < 1 ∧
        0 < (moments (V' + (1 : ℝ) • 1) 1 V'.diag j).bestZ ∧
        (moments (V' + (1 : ℝ) • 1) 1 V'.diag j).bestZ < 1) ∧
      sumMse (V + (1 : ℝ) • 1) 1 (contrastFit (V' + (1 : ℝ) • 1) 1 (glsWeight (V' + (1 : ℝ) • 1)))
        ≤ sumMse (V + (1 : ℝ) • 1) 1 (fun _ => glsWeight (V' + (1 : ℝ) • 1)) ∧
      sumMse (V + (1 : ℝ) • 1) 1 (fun _ => glsWeight (V' + (1 : ℝ) • 1))
        < sumMse (V + (1 : ℝ) • 1) 1 (fun j => blendWeight (V' + (1 : ℝ) • 1) j
            (moments (V' + (1 : ℝ) • 1) 1 V'.diag j).bestZ) := by
  have hV' : (!![2, 1, 0; 1, 2, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · have h : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        have := sq_pos_of_ne_zero hi
        fin_cases i <;> simp at this <;> positivity
      simp [mulVec, dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 2)]
  have hV : (!![33, 32, 22; 32, 33, 22; 22, 22, 15] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · have h : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        have := sq_pos_of_ne_zero hi
        fin_cases i <;> simp at this <;> positivity
      simp [mulVec, dotProduct, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (65 * (x 0 + x 1) + 44 * x 2),
        sq_nonneg (22 * (x 0 + x 1) + 15 * x 2), sq_nonneg (x 0 + x 1), sq_nonneg (x 2)]
  have hc : ∀ c : Fin 3 → ℝ, ∑ i, c i = 0 →
      c ⬝ᵥ ((!![33, 32, 22; 32, 33, 22; 22, 22, 15] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ c)
        = c ⬝ᵥ ((!![2, 1, 0; 1, 2, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ c) := by
    intro c hc
    rw [Fin.sum_univ_three] at hc
    have h2 : c 2 = -c 0 - c 1 := by linarith
    simp [mulVec, dotProduct, Fin.sum_univ_three, h2]
    ring
  have hK' := PosDef.add_posSemidef hV' ((PosSemidef.one (n := Fin 3) (R := ℝ)).smul
    (zero_le_one : (0 : ℝ) ≤ 1))
  obtain ⟨ha, hs⟩ := glsWeight_eq_of_mulVec_const (a := ![3 / 10, 3 / 10, 2 / 5]) (c := 6 / 5) hK'
    (by simp [Fin.sum_univ_three]; norm_num)
    (by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] <;>
          norm_num)
  have hz := bestZ_eq_of_glsWeight hK' ha hs 1 (!![2, 1, 0; 1, 2, 0; 0, 0, 2] : Matrix _ _ ℝ).diag
  refine ⟨_, _, hV', hV, hc, ?_, ?_, ?_⟩
  · intro j
    rw [hz, ha]
    fin_cases j <;> simp <;> norm_num
  · refine sumMse_contrastFit_le hK' one_pos (fun c h => ?_) _
    have h0 := hK'.posSemidef.dotProduct_mulVec_nonneg c
    simp only [star_trivial, add_mulVec, dotProduct_add] at h0 ⊢
    rw [hc c h]
    linarith
  · simp only [hz, blendWeight, ha]
    simp [sumMse, predMse, mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply,
      Pi.single_apply]
    norm_num

/-- **Finding 196, halfway is not always enough for the app's blend.** Three independent cohorts
with noise variances `1, 144, 144`, `τ² = 1/2`. The estimate `Σ̂ ⪰ 0` has the right variances, and the
table is damped by `θ = 1/2`: the fitted rate cannot lose (`sumMse_damped_indep_le_of_half`), but the blend
on the same table is worse than its average (by 0.14 % of the average's error). -/
theorem lt_sumMse_blend_damped_half :
    ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ), S.PosSemidef ∧ (∀ i, 0 < v i) ∧ S.diag = v ∧
      sumMse (diagonal v + (1 / 2 : ℝ) • 1) (1 / 2)
          (fun _ => glsWeight (dampedCov (1 / 2) (1 / 2) S (diagonal v)))
        < sumMse (diagonal v + (1 / 2 : ℝ) • 1) (1 / 2)
          (fun j => blendWeight (dampedCov (1 / 2) (1 / 2) S (diagonal v)) j
            (moments (dampedCov (1 / 2) (1 / 2) S (diagonal v)) (1 / 2) v j).bestZ) := by
  have hS : (vecMulVec ![1, -12, -12] ![1, -12, -12] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (![1, -12, -12] : Fin 3 → ℝ)
  have hv : ∀ i, 0 < (![1, 144, 144] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp
  have hK' := posDef_dampedCov (τ2 := 1 / 2) (θ := 1 / 2) (V := diagonal ![1, 144, 144])
    (by norm_num) (by norm_num) (by norm_num) hS (fun i => by simpa using (hv i).le)
  obtain ⟨ha, hs⟩ := glsWeight_eq_of_mulVec_const (a := ![457 / 487, 15 / 487, 15 / 487])
    (c := 1011 / 974) hK'
    (by simp [Fin.sum_univ_three]; norm_num)
    (by ext i; fin_cases i <;> simp [dampedCov, vecMulVec, mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.one_apply, diagonal] <;> norm_num)
  have hz := bestZ_eq_of_glsWeight hK' ha hs (1 / 2) ![1, 144, 144]
  refine ⟨_, _, hS, hv, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [vecMulVec] <;> norm_num
  · simp only [hz, blendWeight, ha]
    simp [sumMse, predMse, mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply,
      Pi.single_apply, diagonal]
    norm_num

end Core
end Credibility
