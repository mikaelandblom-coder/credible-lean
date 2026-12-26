import Credibility.Selection.CrossFit
import Credibility.Moments.CoreMoments
/-!
# The best rule against Bühlmann–Straub on a held-out year (Findings 65, 19 in one theorem) [F]

Cohort estimates with covariance `τ²I + V`, uncorrelated levels with variance `τ²`, noise correlation
between `-δ₋` and `δ₊` (Finding 19). A further year `μⱼ + εⱼ` is observed; its noise has mean zero and is
*uncorrelated* with the estimates and the levels (independence is not needed: both rules are linear).
Both rules are scored by `Σⱼ wⱼ(rateⱼ - yearⱼ)²`.

`heldOut_blup_bs`: the best linear unbiased rule scores better on average, by at most
`((δ₋ + δ₊)/(2 + δ₊ - δ₋))²` of the level error of Bühlmann–Straub, and
`heldOut_blup_bs_div`: as a share of its held-out score, by at most that times the level share.
Any law with these second moments. The true moments are used in both rules; what fitting them costs is
not in the bound.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace CrossFit

open Credibility.Core

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {J : Type*} [Fintype J] [DecidableEq J] {μ τ2 : ℝ} {V : Matrix J J ℝ}

/-- The Bühlmann–Straub weights: the best ones if the noise were uncorrelated. -/
noncomputable def bsWeight (τ2 : ℝ) (V : Matrix J J ℝ) (j : J) : J → ℝ :=
  blupWeight (diagonal fun i => τ2 + V i i) (τ2 • 1) j

/-- The weighted level error `Σⱼ wⱼ MSEⱼ` of the rates with weights `d`. -/
def levelError (w : J → ℝ) (τ2 : ℝ) (V : Matrix J J ℝ) (d : J → J → ℝ) : ℝ :=
  ∑ j, w j * predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j) (d j)

/-- The mean held-out score of an unbiased linear rule: its level error plus the year's noise. -/
theorem integral_score_portLin (E : Estimates (τ2 • 1 + V) (τ2 • 1) μ P) (w : J → ℝ)
    {ε : J → Ω → ℝ} (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (he : ∀ i j, P[fun ω => E.est i ω * ε j ω] = 0) (hl : ∀ j, P[fun ω => E.level j ω * ε j ω] = 0)
    {d : J → J → ℝ} (hd : ∀ j, ∑ i, d j i = 1) :
    P[score w (fun j => E.portLin (d j)) (fun j ω => E.level j ω + ε j ω)]
      = levelError w τ2 V d + ∑ j, w j * Var[ε j; P] := by
  have hp : ∀ j, MemLp (E.portLin (d j)) 2 P := fun j =>
    memLp_finsetSum _ fun i _ => (E.est_memLp i).const_mul (d j i)
  have cross : ∀ j, P[fun ω => (E.portLin (d j) ω - E.level j ω) * ε j ω] = 0 := fun j => by
    have h1 : ∀ i, Integrable (fun ω => d j i * (E.est i ω * ε j ω)) P := fun i =>
      ((E.est_memLp i).integrable_mul (hε j)).const_mul _
    have e : ∀ ω, (E.portLin (d j) ω - E.level j ω) * ε j ω
        = ∑ i, d j i * (E.est i ω * ε j ω) - E.level j ω * ε j ω := fun ω => by
      simp only [Estimates.portLin, Core.portLin, sub_mul, sum_mul, mul_assoc]
    simp only [e]
    have h2 : Integrable (fun ω => E.level j ω * ε j ω) P := (E.level_memLp j).integrable_mul (hε j)
    rw [integral_sub (integrable_finsetSum _ fun i _ => h1 i) h2, integral_finsetSum _ fun i _ => h1 i, hl]
    simp [integral_const_mul, he]
  have hL : P[loss w (fun j => E.portLin (d j)) E.level] = levelError w τ2 V d := by
    have h3 : ∀ j, Integrable (fun ω => w j * (E.portLin (d j) ω - E.level j ω) ^ 2) P := fun j =>
      ((hp j).sub (E.level_memLp j)).integrable_sq.const_mul (w j)
    unfold loss levelError
    refine (integral_finsetSum _ fun j _ => h3 j).trans ?_
    exact sum_congr rfl fun j _ => by rw [integral_const_mul, E.mse_portLin j _ (hd j)]
  rw [integral_score w hp E.level_memLp hε hm, hL]
  simp [cross]

/-- **The best rule against Bühlmann–Straub on a held-out year.** The best rule's mean score is no
higher, and lower by at most `((δ₋ + δ₊)/(2 + δ₊ - δ₋))²` times the level error of
Bühlmann–Straub (`δ²` for `δ₋ = δ₊ = δ`). -/
theorem heldOut_blup_bs (E : Estimates (τ2 • 1 + V) (τ2 • 1) μ P) (hτ : 0 < τ2)
    (hV : V.PosSemidef) {δm δp : ℝ} (hm0 : 0 ≤ δm) (hm1 : δm < 1) (hp0 : 0 ≤ δp)
    (hδ : ∀ y : J → ℝ, -δm * ∑ i, V i i * y i ^ 2 ≤ y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ∧
      y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ≤ δp * ∑ i, V i i * y i ^ 2)
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {ε : J → Ω → ℝ} (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (he : ∀ i j, P[fun ω => E.est i ω * ε j ω] = 0)
    (hl : ∀ j, P[fun ω => E.level j ω * ε j ω] = 0) :
    0 ≤ P[score w (fun j => E.portLin (bsWeight τ2 V j)) (fun j ω => E.level j ω + ε j ω)]
        - P[score w (fun j => E.portLin (blupWeight (τ2 • 1 + V) (τ2 • 1) j))
            (fun j ω => E.level j ω + ε j ω)] ∧
    P[score w (fun j => E.portLin (bsWeight τ2 V j)) (fun j ω => E.level j ω + ε j ω)]
        - P[score w (fun j => E.portLin (blupWeight (τ2 • 1 + V) (τ2 • 1) j))
            (fun j ω => E.level j ω + ε j ω)]
      ≤ ((δm + δp) / (2 + δp - δm)) ^ 2 * levelError w τ2 V (bsWeight τ2 V) := by
  have hv : ∀ i, 0 ≤ V i i := fun i => hV.diag_nonneg
  have hK : (τ2 • 1 + V).PosDef := (PosDef.one.smul hτ).add_posSemidef hV
  have hK' : (diagonal fun i => τ2 + V i i).PosDef :=
    PosDef.diagonal fun i => add_pos_of_pos_of_nonneg hτ (hv i)
  have s1 : ∀ j, ∑ i, bsWeight τ2 V j i = 1 := fun j => by
    have : Nonempty J := ⟨j⟩
    exact sum_blupWeight hK' _ j
  have s2 : ∀ j, ∑ i, blupWeight (τ2 • 1 + V) (τ2 • 1) j i = 1 := fun j => by
    have : Nonempty J := ⟨j⟩
    exact sum_blupWeight hK _ j
  rw [integral_score_portLin E w hε hm he hl s1, integral_score_portLin E w hε hm he hl s2,
    add_sub_add_right_eq_sub, levelError, levelError, ← sum_sub_distrib, mul_sum]
  have h2 : 2 + δp - δm ≠ 0 := by linarith
  have hk := one_sub_inv_kantorovich h2
  refine ⟨sum_nonneg fun j _ => ?_, sum_le_sum fun j _ => ?_⟩
  · have : Nonempty J := ⟨j⟩
    rw [← mul_sub]
    exact mul_nonneg (hw j) (sub_nonneg.2 (blupWeight_optimal hK _ j _ (s1 j)))
  · have h := linMse_ignoreCorr_le_two_sided hτ hV.isHermitian hv hm0 hm1 hp0 hδ j
    change _ * predMse _ _ _ (bsWeight τ2 V j) ≤ _ at h
    set a := predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j)
      (bsWeight τ2 V j)
    set b := predMse (τ2 • 1 + V) ((τ2 • 1 : Matrix J J ℝ) j) ((τ2 • 1 : Matrix J J ℝ) j j)
      (blupWeight (τ2 • 1 + V) (τ2 • 1) j)
    have hpos : 0 < (2 + δp - δm) ^ 2 := by positivity
    have h' : 4 * ((1 - δm) * (1 + δp)) / (2 + δp - δm) ^ 2 * a ≤ b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; linarith
    have : a - b ≤ ((δm + δp) / (2 + δp - δm)) ^ 2 * a := by rw [← hk]; linarith
    nlinarith [hw j]

/-- **As a share of the held-out score**: at most `((δ₋ + δ₊)/(2 + δ₊ - δ₋))²` times the level share of
Bühlmann–Straub, `M/(M + Σⱼ wⱼ Var εⱼ)`. -/
theorem heldOut_blup_bs_div (E : Estimates (τ2 • 1 + V) (τ2 • 1) μ P) (hτ : 0 < τ2)
    (hV : V.PosSemidef) {δm δp : ℝ} (hm0 : 0 ≤ δm) (hm1 : δm < 1) (hp0 : 0 ≤ δp)
    (hδ : ∀ y : J → ℝ, -δm * ∑ i, V i i * y i ^ 2 ≤ y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ∧
      y ⬝ᵥ (V *ᵥ y) - ∑ i, V i i * y i ^ 2 ≤ δp * ∑ i, V i i * y i ^ 2)
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    {ε : J → Ω → ℝ} (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (he : ∀ i j, P[fun ω => E.est i ω * ε j ω] = 0)
    (hl : ∀ j, P[fun ω => E.level j ω * ε j ω] = 0) :
    (P[score w (fun j => E.portLin (bsWeight τ2 V j)) (fun j ω => E.level j ω + ε j ω)]
        - P[score w (fun j => E.portLin (blupWeight (τ2 • 1 + V) (τ2 • 1) j))
            (fun j ω => E.level j ω + ε j ω)])
        / P[score w (fun j => E.portLin (bsWeight τ2 V j)) (fun j ω => E.level j ω + ε j ω)]
      ≤ ((δm + δp) / (2 + δp - δm)) ^ 2 * (levelError w τ2 V (bsWeight τ2 V)
          / (levelError w τ2 V (bsWeight τ2 V) + ∑ j, w j * Var[ε j; P])) := by
  have hK' : (diagonal fun i => τ2 + V i i).PosDef :=
    PosDef.diagonal fun i => add_pos_of_pos_of_nonneg hτ hV.diag_nonneg
  have hS := integral_score_portLin E w hε hm he hl (d := bsWeight τ2 V) fun j => by
    have : Nonempty J := ⟨j⟩
    exact sum_blupWeight hK' _ j
  have h0 : 0 ≤ P[score w (fun j => E.portLin (bsWeight τ2 V j)) (fun j ω => E.level j ω + ε j ω)] :=
    integral_nonneg fun ω => sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  rw [mul_div_assoc', ← hS]
  exact div_le_div_of_nonneg_right (heldOut_blup_bs E hτ hV hm0 hm1 hp0 hδ hw hε hm he hl).2 h0

end CrossFit
end Credibility
