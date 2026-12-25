import Credibility.Core.Core

/-! # Bühlmann–Straub at the expected `τ̂²`: a bound for any number of cohorts

Fitted on correlated cohorts, Bühlmann–Straub's `τ̂²` is unbiased for `τ² - c̄`, `c̄` the
volume-weighted average noise covariance (`Model.tauHatBS_unbiased_corr`, Finding 49). This
file bounds what the rule costs with `τ̂²` put at that expected value, or at `0` if that is
negative (Finding 194): at most `A/a` times the best linear predictor, `a` and `A` the smallest
and largest eigenvalue of the noise correlation matrix, for any number of cohorts, any volumes
and any noise correlations with `c̄ ≥ 0` (with `c̄ < 0` it can fail). The working variance is a
constant here: the fit with the random estimate itself can cost more or less, and nothing in this
file bounds that. -/

open Finset Matrix

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J]

section ExpectedFit

/-- One coordinate of a zero-sum vector: `W uᵢ² ≤ wᵢ(W - wᵢ) Σₖ uₖ²/wₖ`, `W = Σₖ wₖ`. -/
lemma sum_mul_sq_le_of_sum_eq_zero {w u : J → ℝ} (hw : ∀ i, 0 < w i) (hu : ∑ i, u i = 0) (i : J) :
    (∑ k, w k) * u i ^ 2 ≤ w i * ((∑ k, w k) - w i) * ∑ k, u k ^ 2 / w k := by
  have h1 := add_sum_erase univ u (mem_univ i)
  have h2 := add_sum_erase univ w (mem_univ i)
  have h3 := add_sum_erase univ (fun k => u k ^ 2 / w k) (mem_univ i)
  have hc : (∑ k ∈ univ.erase i, u k) ^ 2
      ≤ (∑ k ∈ univ.erase i, w k) * ∑ k ∈ univ.erase i, u k ^ 2 / w k :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k _ => (hw k).le)
      (fun k _ => div_nonneg (sq_nonneg _) (hw k).le)
      (fun k _ => by rw [mul_div_cancel₀ _ (hw k).ne'])
  have hui : ∑ k ∈ univ.erase i, u k = -u i := by linarith
  rw [hui] at hc
  rw [← h3, ← h2]
  have hwi := hw i
  have e : w i * (u i ^ 2 / w i) = u i ^ 2 := mul_div_cancel₀ _ hwi.ne'
  set S := ∑ k ∈ univ.erase i, u k ^ 2 / w k
  set R := ∑ k ∈ univ.erase i, w k
  calc (w i + R) * u i ^ 2 = R * (w i * (u i ^ 2 / w i)) + w i * u i ^ 2 := by rw [e]; ring
    _ ≤ R * (w i * (u i ^ 2 / w i)) + w i * (R * S) := by
        have := mul_le_mul_of_nonneg_left hc hwi.le
        nlinarith
    _ = _ := by ring

/-- **A zero-sum vector against the volumes**: `W Σuᵢ² ≤ (W² - Σwᵢ²) Σuᵢ²/wᵢ` when
`Σuᵢ = 0`. (The largest eigenvalue of `diag(p)` compressed to `√p`'s complement is at most its
trace `1 - Σpᵢ²`, `p = w/W`.) Equality for two cohorts. -/
lemma sum_mul_sum_sq_le_of_sum_eq_zero {w u : J → ℝ} (hw : ∀ i, 0 < w i) (hu : ∑ i, u i = 0) :
    (∑ k, w k) * ∑ i, u i ^ 2 ≤ ((∑ k, w k) ^ 2 - ∑ i, w i ^ 2) * ∑ k, u k ^ 2 / w k := by
  rw [mul_sum]
  refine (sum_le_sum fun i _ => sum_mul_sq_le_of_sum_eq_zero hw hu i).trans_eq ?_
  rw [← sum_mul]
  congr 1
  rw [sq (∑ k, w k), sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **The average noise covariance is dominated by the noise** on zero-sum vectors: if the
noise variances are `Vᵢᵢ = s²/wᵢ`, the noise correlation matrix has eigenvalues at most `A`, and
`κ` is at most the volume-weighted average covariance `c̄ = Σᵢ≠ₖ wᵢwₖVᵢₖ/Σᵢ≠ₖ wᵢwₖ`, then
`κ Σuᵢ² ≤ (A - 1) Σ Vᵢᵢuᵢ²` whenever `Σuᵢ = 0`. -/
lemma avgCov_mul_sum_sq_le {V : Matrix J J ℝ} {w u : J → ℝ} {s2 A κ : ℝ} (hw : ∀ i, 0 < w i)
    (hs : 0 < s2) (hVw : ∀ i, V i i = s2 / w i)
    (hhi : ∀ y : J → ℝ, y ⬝ᵥ (V *ᵥ y) ≤ A * ∑ i, V i i * y i ^ 2)
    (hκ0 : 0 ≤ κ) (hκ : κ * ∑ p ∈ (univ : Finset J).offDiag, w p.1 * w p.2
      ≤ ∑ p ∈ (univ : Finset J).offDiag, w p.1 * w p.2 * V p.1 p.2)
    (hu : ∑ i, u i = 0) :
    κ * ∑ i, u i ^ 2 ≤ (A - 1) * ∑ i, V i i * u i ^ 2 := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp
  have hW : 0 < ∑ k, w k := sum_pos (fun k _ => hw k) univ_nonempty
  have hD : ∑ p ∈ (univ : Finset J).offDiag, w p.1 * w p.2 = (∑ k, w k) ^ 2 - ∑ i, w i ^ 2 := by
    rw [Finset.sum_offDiag_eq univ fun a b => w a * w b, ← sum_mul_sum]
    simp only [sq]
  have hq : w ⬝ᵥ (V *ᵥ w) = ∑ i, ∑ k, w i * w k * V i k := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hdw : ∑ i, V i i * w i ^ 2 = s2 * ∑ k, w k := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [hVw]; field_simp [(hw i).ne']
  have hN : ∑ p ∈ (univ : Finset J).offDiag, w p.1 * w p.2 * V p.1 p.2
      ≤ (A - 1) * (s2 * ∑ k, w k) := by
    rw [Finset.sum_offDiag_eq univ fun a b => w a * w b * V a b, ← hq]
    have h1 := hhi w
    have h2 : ∑ i, w i * w i * V i i = s2 * ∑ k, w k := by
      rw [← hdw]; exact sum_congr rfl fun i _ => by ring
    rw [hdw] at h1
    linarith
  have hu2 : ∑ i, V i i * u i ^ 2 = s2 * ∑ k, u k ^ 2 / w k := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [hVw]; ring
  have hU : 0 ≤ ∑ k, u k ^ 2 / w k := sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hw k).le
  have ht := sum_mul_sum_sq_le_of_sum_eq_zero hw hu
  rw [hD] at hκ
  rw [hu2]
  refine le_of_mul_le_mul_left ?_ hW
  calc (∑ k, w k) * (κ * ∑ i, u i ^ 2) = κ * ((∑ k, w k) * ∑ i, u i ^ 2) := by ring
    _ ≤ κ * (((∑ k, w k) ^ 2 - ∑ i, w i ^ 2) * ∑ k, u k ^ 2 / w k) :=
        mul_le_mul_of_nonneg_left ht hκ0
    _ = (κ * ((∑ k, w k) ^ 2 - ∑ i, w i ^ 2)) * ∑ k, u k ^ 2 / w k := by ring
    _ ≤ ((A - 1) * (s2 * ∑ k, w k)) * ∑ k, u k ^ 2 / w k :=
        mul_le_mul_of_nonneg_right (hκ.trans hN) hU
    _ = _ := by ring

/-- The discriminant step: `0 ≤ (A - 1)τB + 2Aκm + A(τU + N)` when `m² ≤ UB`,
`κU ≤ (A - 1)N` and `0 ≤ κ ≤ τ`. -/
lemma expectedFit_aux {A τ κ B U N m : ℝ} (hA : 1 ≤ A) (hκ0 : 0 ≤ κ) (hκτ : κ ≤ τ)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hN : 0 ≤ N) (hm : m ^ 2 ≤ U * B) (hκU : κ * U ≤ (A - 1) * N) :
    0 ≤ (A - 1) * τ * B + 2 * A * κ * m + A * (τ * U + N) := by
  have hτ : 0 ≤ τ := hκ0.trans hκτ
  have hA1 : 0 ≤ A - 1 := by linarith
  have hA0 : 0 ≤ A := by linarith
  -- `Aκ²U ≤ (A - 1)τ(τU + N)`
  have hd : A * κ ^ 2 * U ≤ (A - 1) * τ * (τ * U + N) := by
    have h1 : κ ^ 2 * U ≤ τ ^ 2 * U :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ0 hκτ 2) hU
    have h2 : κ * (κ * U) ≤ τ * ((A - 1) * N) :=
      mul_le_mul hκτ hκU (mul_nonneg hκ0 hU) hτ
    nlinarith [mul_le_mul_of_nonneg_left h1 hA1]
  set P := (A - 1) * τ * B with hP
  set S := A * (τ * U + N) with hS
  have hP0 : 0 ≤ P := by positivity
  have hS0 : 0 ≤ S := by positivity
  have hsq : (2 * A * κ * m) ^ 2 ≤ (P + S) ^ 2 := by
    have h1 : (A * κ) ^ 2 * m ^ 2 ≤ (A * κ) ^ 2 * (U * B) :=
      mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    have h2 : A * B * (A * κ ^ 2 * U) ≤ A * B * ((A - 1) * τ * (τ * U + N)) :=
      mul_le_mul_of_nonneg_left hd (mul_nonneg hA0 hB)
    have h3 : (A * κ) ^ 2 * m ^ 2 ≤ P * S := by
      calc _ ≤ _ := h1
        _ = A * B * (A * κ ^ 2 * U) := by ring
        _ ≤ _ := h2
        _ = P * S := by rw [hP, hS]; ring
    nlinarith [sq_nonneg (P - S)]
  have := abs_le_of_sq_le_sq' hsq (add_nonneg hP0 hS0)
  linarith [this.1]

/-- With `K = τ²I + V` and `L = τ²I`, the mean squared error of any weights `d` is
`τ²|d - eⱼ|² + dᵀVd`. -/
lemma predMse_smul_one_add (τ2 : ℝ) (V : Matrix J J ℝ) (j : J) (d : J → ℝ) :
    predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j) d
      = τ2 * ∑ i, (d i - (1 : Matrix J J ℝ) j i) ^ 2 + d ⬝ᵥ (V *ᵥ d) := by
  have h : ∑ i, (d i - (1 : Matrix J J ℝ) j i) ^ 2 = d ⬝ᵥ d - 2 * d j + 1 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, dotProduct, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sum_ite_eq, mem_univ, ite_true]
    congr 2
    exact sum_congr rfl fun i _ => sq _
  have h2 : d ⬝ᵥ ((τ2 • 1 : Matrix J J ℝ) j) = τ2 * d j := by
    simp [dotProduct, Matrix.smul_apply, Matrix.one_apply, mul_comm]
  rw [predMse, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, h, h2]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
  ring

/-- **Bühlmann–Straub at the expected `τ̂²` costs at most `A/a`, for any number of cohorts**
(Finding 194). The cohort estimates have covariance `K = τ²I + V`, the levels `L = τ²I`; the
noise variances are `Vᵢᵢ = s²/wᵢ` (`wᵢ` the volumes: one base variance `s²`), and the noise
correlation matrix has its eigenvalues in `[a, A]`, `a > 0` (`hlo`, `hhi`). The rule is the best
predictor of the working model without correlation, `K̃ = diag(τ² - κ + Vᵢᵢ)`,
`L̃ = (τ² - κ)I`, where `0 ≤ κ ≤ min(τ², c̄)` and `c̄ = Σᵢ≠ₖ wᵢwₖVᵢₖ/Σᵢ≠ₖ wᵢwₖ` is what
`τ̂²` misses on average (`Model.tauHatBS_unbiased_corr`): `κ = min(τ², c̄)` is the expected
`τ̂²`, cut at zero; `κ = 0` is the true `τ²`. Its mean squared error is at most `A/a` times the
smallest. The working variance is a constant; the random `τ̂²` can cost more or less, and is not
bounded here.

Proof: with `f(τ²)` the smallest value of `τ²|d - eⱼ|² + Σ Vᵢᵢdᵢ²`, the rule has at most
`A f(τ²)` (`avgCov_mul_sum_sq_le`, `expectedFit_aux`) and every rule at least `a f(τ²)`. -/
theorem predMse_expectedFit_le {τ2 κ a A s2 : ℝ} {V : Matrix J J ℝ} {w : J → ℝ} (hτ : 0 < τ2)
    (hV : V.IsHermitian) (hw : ∀ i, 0 < w i) (hs : 0 < s2) (hVw : ∀ i, V i i = s2 / w i)
    (ha : 0 < a) (hlo : ∀ y : J → ℝ, a * ∑ i, V i i * y i ^ 2 ≤ y ⬝ᵥ (V *ᵥ y))
    (hhi : ∀ y : J → ℝ, y ⬝ᵥ (V *ᵥ y) ≤ A * ∑ i, V i i * y i ^ 2)
    (hκ0 : 0 ≤ κ) (hκτ : κ ≤ τ2)
    (hκ : κ * ∑ p ∈ (univ : Finset J).offDiag, w p.1 * w p.2
      ≤ ∑ p ∈ (univ : Finset J).offDiag, w p.1 * w p.2 * V p.1 p.2) (j : J) :
    a * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j)
        (blupWeight (diagonal fun i => τ2 - κ + V i i) ((τ2 - κ) • 1) j)
      ≤ A * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j)
          (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  have : Nonempty J := ⟨j⟩
  have hv : ∀ i, 0 < V i i := fun i => by rw [hVw]; exact div_pos hs (hw i)
  have hN0 : ∀ y : J → ℝ, 0 ≤ ∑ i, V i i * y i ^ 2 := fun y =>
    sum_nonneg fun i _ => mul_nonneg (hv i).le (sq_nonneg _)
  have hVpsd : V.PosSemidef := .of_dotProduct_mulVec_nonneg hV fun y => by
    simpa using (mul_nonneg ha.le (hN0 y)).trans (hlo y)
  have hK : (τ2 • 1 + V).PosDef := (PosDef.one.smul hτ).add_posSemidef hVpsd
  have hK' : (diagonal fun i => τ2 - κ + V i i).PosDef :=
    posDef_diagonal_iff.2 fun i => by linarith [hv i]
  -- `a ≤ 1 ≤ A`, from the diagonal.
  have hone : (Pi.single j 1 : J → ℝ) ⬝ᵥ (V *ᵥ Pi.single j 1) = V j j ∧
      ∑ i, V i i * (Pi.single j 1 : J → ℝ) i ^ 2 = V j j := by
    constructor
    · simp
    · simp [Pi.single_apply]
  have ha1 : a ≤ 1 := by
    have := hlo (Pi.single j 1); rw [hone.1, hone.2] at this; nlinarith [hv j]
  have hA1 : 1 ≤ A := by
    have := hhi (Pi.single j 1); rw [hone.1, hone.2] at this; nlinarith [hv j]
  have hd1 := sum_blupWeight hK' ((τ2 - κ) • 1) j
  have he1 := sum_blupWeight hK (τ2 • 1) j
  have hfoc := mulVec_blupWeight hK' ((τ2 - κ) • 1) j
  rw [predMse_smul_one_add, predMse_smul_one_add]
  generalize blupWeight (diagonal fun i => τ2 - κ + V i i) ((τ2 - κ) • 1) j = d at *
  generalize blupWeight (τ2 • 1 + V) (τ2 • 1) j = e at *
  generalize (1 - 1 ⬝ᵥ ((diagonal fun i => τ2 - κ + V i i)⁻¹ *ᵥ ((τ2 - κ) • 1 : Matrix J J ℝ) j))
    * (invTotal (diagonal fun i => τ2 - κ + V i i))⁻¹ = c at hfoc
  set o : J → ℝ := fun i => (1 : Matrix J J ℝ) j i with ho
  set u : J → ℝ := e - d with hu
  have hu0 : ∑ i, u i = 0 := by simp [hu, sum_sub_distrib, hd1, he1]
  -- first-order condition of the rule, along `u`
  have hf : ∀ i, (τ2 - κ) * (d i - o i) + V i i * d i = c := fun i => by
    have := hfoc i
    rw [mulVec_diagonal] at this
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [← this]; ring
  have hcross : (τ2 - κ) * ∑ i, u i * (d i - o i) + ∑ i, V i i * (u i * d i) = 0 := by
    rw [mul_sum, ← sum_add_distrib]
    calc _ = ∑ i, u i * c := sum_congr rfl fun i _ => by rw [← hf i]; ring
      _ = 0 := by rw [← sum_mul, hu0, zero_mul]
  -- expand the best rule around the fitted one
  have hB : ∑ i, (e i - o i) ^ 2
      = ∑ i, (d i - o i) ^ 2 + 2 * ∑ i, u i * (d i - o i) + ∑ i, u i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [hu, Pi.sub_apply]; ring
  have hN : ∑ i, V i i * e i ^ 2
      = ∑ i, V i i * d i ^ 2 + 2 * ∑ i, V i i * (u i * d i) + ∑ i, V i i * u i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [hu, Pi.sub_apply]; ring
  have hcs : (∑ i, u i * (d i - o i)) ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, (d i - o i) ^ 2 :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  have haux := expectedFit_aux hA1 hκ0 hκτ (sum_nonneg fun i _ => sq_nonneg (d i - o i))
    (sum_nonneg fun i _ => sq_nonneg (u i)) (hN0 u) hcs
    (avgCov_mul_sum_sq_le hw hs hVw hhi hκ0 hκ hu0)
  have hBe : 0 ≤ ∑ i, (e i - o i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  -- the rule has at most `A(τ²B(e) + N(e))`, the best rule at least `a(τ²B(e) + N(e))`
  have hup : τ2 * ∑ i, (d i - o i) ^ 2 + d ⬝ᵥ (V *ᵥ d)
      ≤ A * (τ2 * ∑ i, (e i - o i) ^ 2 + ∑ i, V i i * e i ^ 2) := by
    rw [hB, hN]
    have := hhi d
    linear_combination this + haux - 2 * A * hcross
  have hdn : a * (τ2 * ∑ i, (e i - o i) ^ 2 + ∑ i, V i i * e i ^ 2)
      ≤ τ2 * ∑ i, (e i - o i) ^ 2 + e ⬝ᵥ (V *ᵥ e) := by
    nlinarith [hlo e, mul_nonneg (sub_nonneg.2 ha1) (mul_nonneg hτ.le hBe)]
  calc _ ≤ a * (A * (τ2 * ∑ i, (e i - o i) ^ 2 + ∑ i, V i i * e i ^ 2)) :=
        mul_le_mul_of_nonneg_left hup ha.le
    _ = A * (a * (τ2 * ∑ i, (e i - o i) ^ 2 + ∑ i, V i i * e i ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdn (by linarith)

/-- **Equal correlations**: if every two cohort estimates have noise correlation `r ∈ [0, 1)`,
Bühlmann–Straub at the expected `τ̂²`, cut at zero, costs at most `(1 + (J - 1)r)/(1 - r)` times
the best rule (Finding 194). Not sharp: for two cohorts `1/(1 - r²)` holds
(`TwoCohorts.linMse_pseudoTrue_le`). -/
theorem predMse_expectedFit_equicorr_le {τ2 κ r s2 : ℝ} {w : J → ℝ} (hτ : 0 < τ2)
    (hw : ∀ i, 0 < w i) (hs : 0 < s2) (hr0 : 0 ≤ r) (hr1 : r < 1) (hκ0 : 0 ≤ κ) (hκτ : κ ≤ τ2)
    (j : J) :
    let v : J → ℝ := fun i => s2 / w i
    let V : Matrix J J ℝ := of fun i k => if i = k then v i else r * √(v i * v k)
    κ * ∑ p ∈ (univ : Finset J).offDiag, w p.1 * w p.2
        ≤ ∑ p ∈ (univ : Finset J).offDiag, w p.1 * w p.2 * V p.1 p.2 →
    (1 - r) * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j)
        (blupWeight (diagonal fun i => τ2 - κ + V i i) ((τ2 - κ) • 1) j)
      ≤ (1 + ((Fintype.card J : ℝ) - 1) * r)
        * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j)
          (blupWeight (τ2 • 1 + V) (τ2 • 1) j) := by
  intro v V hκ
  have hv : ∀ i, 0 ≤ v i := fun i => (div_pos hs (hw i)).le
  have hd : ∀ i, V i i = v i := fun i => by simp [V]
  have hb : ∀ y : J → ℝ, -r * ∑ i, V i i * y i ^ 2 ≤ y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ∧
      y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2
        ≤ ((Fintype.card J : ℝ) - 1) * r * ∑ i, V i i * y i ^ 2 := equicorr_bounds hv hr0
  refine predMse_expectedFit_le hτ ?_ hw hs hd (by linarith) (fun y => ?_) (fun y => ?_)
    hκ0 hκτ hκ j
  · ext i k
    by_cases h : i = k
    · simp [V, h]
    · simp [V, h, Ne.symm h, mul_comm]
  · linarith [(hb y).1]
  · linarith [(hb y).2]

end ExpectedFit

end Core
end Credibility
