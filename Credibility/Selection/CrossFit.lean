import Credibility.Price.PlugInMix
import Credibility.HigherMoments.Cumulants
/-!
# Choosing cohorts on held-out years: the winner's curse and cross-fitting (distribution-free)

Not in the thesis: an extension for the paper's first open direction. A tariff groups its cohorts
(or merges a pair) from the same estimates it then blends. A risk estimate for fixed groups does
not see that the groups were chosen, so the chosen partition looks better than it is: the
winner's curse (S61: cutting the sorted estimates where SURE is smallest lost to one group in
every simulated world).

Write `p̂ⱼ` for any prediction of cohort `j`'s level `μⱼ` (any rule, the choice of the partition
included), `errⱼ = p̂ⱼ - μⱼ` for its error and `xⱼ = μⱼ + εⱼ` for an observation of the cohort with
noise `εⱼ` of mean `0`. For weights `wⱼ` the score `Σⱼ wⱼ(p̂ⱼ - xⱼ)²` has mean, for every
distribution,

`E Σⱼ wⱼ(p̂ⱼ - xⱼ)² = E Σⱼ wⱼ errⱼ² + Σⱼ wⱼ Var εⱼ - 2 Σⱼ wⱼ E[errⱼεⱼ]`  (`integral_score`):

the true weighted MSE, plus the noise's known price, minus the optimism `2Σⱼ wⱼ E[errⱼεⱼ]`
(Efron's covariance penalty; Ye's generalized degrees of freedom). In sample, where `p̂` is built
from `x`, the optimism is what the selection inflates. On a held-out year (`p̂` fitted and chosen
on the other years, `εⱼ` independent of `errⱼ`) it is `0` (`integral_heldOutScore`): the held-out
score minus the price is unbiased for the true MSE of the rule *as chosen*, whatever the choice
and the noise distribution. Two rules scored on the same held-out year differ in mean exactly by
their difference in MSE (`integral_heldOutScore_sub`), the price cancels; averaging the folds of
a cross-fit keeps this (`integral_crossFitScore`).

Two limits, both standard for cross-validation: the score is for the rule fitted on the training
years (fewer years than the final fit), and choosing *among* rules by their held-out scores puts
a second, smaller winner's curse on the winning score: the mean of the smaller of two scores is at
most the smaller mean (`integral_min_score_le`), so the chosen rule's score needs a further fold
(nested cross-fitting) to be honest.

How sharp is one held-out year (Finding 60)? With `W = Σⱼ wⱼ`, the score difference per unit volume
`d = (score_A - score_B)/W` (`heldOutDiff`) of two fits and their distance
`D² = Σⱼ wⱼ(p_Aⱼ - p_Bⱼ)²/W` (`dist2`): if the year's noise is independent of the fits and levels,
with covariance `⪰ c·diag(σ²/wⱼ)`, then `Var d ≥ 4c(σ²/W)·E D²` (`le_variance_heldOutDiff`): the
noise moves the score at first order in `D`. The MSEs differ only at second order:
`|M_A - M_B| ≤ √(E D²)·√(2(M_A + M_B))` (`abs_mse_sub_le`, Cauchy–Schwarz). Together one year's
effect size is at most `√(M̄/(cσ²/W))` (`abs_integral_heldOutDiff_le`), for every distribution.
-/

open MeasureTheory ProbabilityTheory

namespace Credibility
namespace CrossFit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {J : Type*} [Fintype J]

/-- The score `Σⱼ wⱼ(p̂ⱼ - xⱼ)²` of predictions `p̂` against observations `x`. -/
def score (w : J → ℝ) (ph x : J → Ω → ℝ) (ω : Ω) : ℝ := ∑ j, w j * (ph j ω - x j ω) ^ 2

/-- The weighted loss `Σⱼ wⱼ(p̂ⱼ - μⱼ)²` against the true levels. -/
def loss (w : J → ℝ) (ph lev : J → Ω → ℝ) (ω : Ω) : ℝ := ∑ j, w j * (ph j ω - lev j ω) ^ 2

/-- **The mean of a score** (Efron's covariance penalty): with `xⱼ = μⱼ + εⱼ`, `E εⱼ = 0`,

`E Σⱼ wⱼ(p̂ⱼ - xⱼ)² = E Σⱼ wⱼ(p̂ⱼ - μⱼ)² + Σⱼ wⱼ Var εⱼ - 2 Σⱼ wⱼ E[(p̂ⱼ - μⱼ)εⱼ]`,

for every distribution with second moments. -/
theorem integral_score (w : J → ℝ) {ph lev ε : J → Ω → ℝ} (hph : ∀ j, MemLp (ph j) 2 P)
    (hlev : ∀ j, MemLp (lev j) 2 P) (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0) :
    P[score w ph (fun j ω => lev j ω + ε j ω)]
      = P[loss w ph lev] + ∑ j, w j * Var[ε j; P]
        - 2 * ∑ j, w j * P[fun ω => (ph j ω - lev j ω) * ε j ω] := by
  have he : ∀ j, MemLp (fun ω => ph j ω - lev j ω) 2 P := fun j => (hph j).sub (hlev j)
  have hpt : score w ph (fun j ω => lev j ω + ε j ω)
      = fun ω => ∑ j, (w j * (ph j ω - lev j ω) ^ 2 + w j * ε j ω ^ 2
          - 2 * (w j * ((ph j ω - lev j ω) * ε j ω))) := by
    funext ω
    exact Finset.sum_congr rfl fun j _ => by ring
  have iA : ∀ j, Integrable (fun ω => w j * (ph j ω - lev j ω) ^ 2) P := fun j =>
    (he j).integrable_sq.const_mul _
  have iB : ∀ j, Integrable (fun ω => w j * ε j ω ^ 2) P := fun j =>
    (hε j).integrable_sq.const_mul _
  have iC : ∀ j, Integrable (fun ω => 2 * (w j * ((ph j ω - lev j ω) * ε j ω))) P := fun j =>
    (((he j).integrable_mul (hε j)).const_mul _).const_mul _
  unfold loss
  rw [hpt, integral_finsetSum _ fun j _ => by exact ((iA j).add (iB j)).sub (iC j),
    integral_finsetSum _ fun j _ => iA j, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 := integral_sub ((iA j).add (iB j)) (iC j)
  have e2 := integral_add (iA j) (iB j)
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    variance_of_integral_eq_zero ((hε j).aestronglyMeasurable.aemeasurable) (hm j)]

/-- **The held-out score is unbiased for the chosen rule's MSE, up to the known price.** If each
cohort's held-out noise `εⱼ` (mean `0`) is independent of the prediction's error `p̂ⱼ - μⱼ` (the
rule, partition and all, fitted and chosen on other years), then

`E Σⱼ wⱼ(p̂ⱼ - xⱼ)² = E Σⱼ wⱼ(p̂ⱼ - μⱼ)² + Σⱼ wⱼ Var εⱼ`,

for every distribution: the selection cannot inflate it. -/
theorem integral_heldOutScore (w : J → ℝ) {ph lev ε : J → Ω → ℝ} (hph : ∀ j, MemLp (ph j) 2 P)
    (hlev : ∀ j, MemLp (lev j) 2 P) (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (hind : ∀ j, IndepFun (fun ω => ph j ω - lev j ω) (ε j) P) :
    P[score w ph (fun j ω => lev j ω + ε j ω)] = P[loss w ph lev] + ∑ j, w j * Var[ε j; P] := by
  rw [integral_score w hph hlev hε hm]
  have h0 : ∀ j, P[fun ω => (ph j ω - lev j ω) * ε j ω] = 0 := fun j =>
    integral_mul_eq_zero_of_indepFun (hind j) ((hph j).sub (hlev j)).aestronglyMeasurable
      (hε j).aestronglyMeasurable (hm j)
  simp [h0]

/-- **Comparing two rules on the same held-out year**: the difference of the mean scores is the
difference of the true MSEs; the price cancels. -/
theorem integral_heldOutScore_sub (w : J → ℝ) {ph ph' lev ε : J → Ω → ℝ}
    (hph : ∀ j, MemLp (ph j) 2 P) (hph' : ∀ j, MemLp (ph' j) 2 P)
    (hlev : ∀ j, MemLp (lev j) 2 P) (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (hind : ∀ j, IndepFun (fun ω => ph j ω - lev j ω) (ε j) P)
    (hind' : ∀ j, IndepFun (fun ω => ph' j ω - lev j ω) (ε j) P) :
    P[score w ph (fun j ω => lev j ω + ε j ω)] - P[score w ph' (fun j ω => lev j ω + ε j ω)]
      = P[loss w ph lev] - P[loss w ph' lev] := by
  rw [integral_heldOutScore w hph hlev hε hm hind, integral_heldOutScore w hph' hlev hε hm hind']
  ring

/-- **Cross-fitting**: fold `s` predicts with `p̂⁽ˢ⁾` (fitted and chosen without fold `s`) and is
scored on fold `s`'s observations `μ + ε⁽ˢ⁾`. With fold weights `πₛ`, the mean of the averaged score
is the averaged true MSE of the fold rules plus the averaged price, for every distribution. -/
theorem integral_crossFitScore {S : Type*} [Fintype S] (π : S → ℝ) (w : J → ℝ)
    {ph ε : S → J → Ω → ℝ} {lev : J → Ω → ℝ} (hph : ∀ s j, MemLp (ph s j) 2 P)
    (hlev : ∀ j, MemLp (lev j) 2 P) (hε : ∀ s j, MemLp (ε s j) 2 P)
    (hm : ∀ s j, P[ε s j] = 0)
    (hind : ∀ s j, IndepFun (fun ω => ph s j ω - lev j ω) (ε s j) P) :
    P[fun ω => ∑ s, π s * score w (ph s) (fun j ω => lev j ω + ε s j ω) ω]
      = ∑ s, π s * P[loss w (ph s) lev] + ∑ s, π s * ∑ j, w j * Var[ε s j; P] := by
  have hi : ∀ s, Integrable (score w (ph s) (fun j ω => lev j ω + ε s j ω)) P := fun s =>
    integrable_finsetSum _ fun j _ =>
      (((hph s j).sub ((hlev j).add (hε s j))).integrable_sq).const_mul (w j)
  rw [integral_finsetSum _ fun s _ => (hi s).const_mul (π s), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, integral_heldOutScore w (hph s) hlev (hε s) (hm s) (hind s), mul_add]

/-- **The second winner's curse**: choosing the better of two rules by their scores, the mean of
the winning score is at most the smaller of the two mean scores,
`E min(score, score') ≤ min(E score, E score')`, for every distribution. So the winning held-out
score is optimistic for the chosen rule; an honest score for it needs a further fold. -/
theorem integral_min_score_le (w : J → ℝ) {ph ph' x : J → Ω → ℝ}
    (hi : Integrable (score w ph x) P) (hi' : Integrable (score w ph' x) P) :
    P[fun ω => min (score w ph x ω) (score w ph' x ω)]
      ≤ min (P[score w ph x]) (P[score w ph' x]) :=
  le_min (integral_mono (hi.inf hi') hi fun _ => min_le_left _ _)
    (integral_mono (hi.inf hi') hi' fun _ => min_le_right _ _)


/-- One held-out year's score difference per unit volume, `d = (scoreₐ - score_b) / W`. -/
noncomputable def heldOutDiff (w : J → ℝ) (pA pB x : J → Ω → ℝ) (ω : Ω) : ℝ :=
  (score w pA x ω - score w pB x ω) / ∑ j, w j

/-- The squared distance of two fits per unit volume, `D² = Σⱼ wⱼ(pₐⱼ - p_bⱼ)² / W`. -/
noncomputable def dist2 (w : J → ℝ) (pA pB : J → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ j, w j * (pA j ω - pB j ω) ^ 2) / ∑ j, w j

omit [MeasurableSpace Ω] in
/-- The score difference splits into the loss difference and a term linear in the noise. -/
lemma score_sub_score (w : J → ℝ) (pA pB lev ε : J → Ω → ℝ) (ω : Ω) :
    score w pA (fun j ω => lev j ω + ε j ω) ω - score w pB (fun j ω => lev j ω + ε j ω) ω
      = loss w pA lev ω - loss w pB lev ω
        - 2 * ∑ j, w j * (pA j ω - pB j ω) * ε j ω := by
  simp only [score, loss, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The held-out year's noise moves the score at first order**: with that noise independent of
the two fits and the levels, mean `0` and covariance `⪰ c·diag(σ²/wⱼ)`,
`Var d ≥ 4c(σ²/W)·E D²`, for every distribution with fourth moments of the fits and levels. -/
theorem le_variance_heldOutDiff [IsProbabilityMeasure P] {w : J → ℝ} (hw : ∀ j, 0 < w j)
    {pA pB lev ε : J → Ω → ℝ} {c σ2 : ℝ}
    (hpA : ∀ j, MemLp (pA j) 4 P) (hpB : ∀ j, MemLp (pB j) 4 P) (hlev : ∀ j, MemLp (lev j) 4 P)
    (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (hind : IndepFun (fun ω j => (pA j ω, pB j ω, lev j ω)) (fun ω j => ε j ω) P)
    (hcov : ∀ v : J → ℝ, c * ∑ j, v j ^ 2 * (σ2 / w j)
      ≤ ∑ j, ∑ k, v j * v k * P[fun ω => ε j ω * ε k ω]) :
    4 * c * (σ2 / ∑ j, w j) * P[dist2 w pA pB]
      ≤ Var[heldOutDiff w pA pB (fun j ω => lev j ω + ε j ω); P] := by
  have h442 := ENNReal.holderTriple_four_four_two
  set W := ∑ j, w j with hW
  -- independence of any function of the past from any function of the noise
  have key : ∀ (φ : (J → ℝ × ℝ × ℝ) → ℝ) (ψ : (J → ℝ) → ℝ), Measurable φ → Measurable ψ →
      IndepFun (fun ω => φ (fun j => (pA j ω, pB j ω, lev j ω))) (fun ω => ψ (fun j => ε j ω)) P :=
    fun φ ψ hφ hψ => hind.comp hφ hψ
  set Δ : J → Ω → ℝ := fun j ω => pA j ω - pB j ω with hΔ
  set G : Ω → ℝ := fun ω => loss w pA lev ω - loss w pB lev ω with hG
  set H : Ω → ℝ := fun ω => ∑ j, w j * Δ j ω * ε j ω with hH
  have hΔ4 : ∀ j, MemLp (Δ j) 4 P := fun j => (hpA j).sub (hpB j)
  have hΔ2 : ∀ j, MemLp (Δ j) 2 P := fun j => (hΔ4 j).mono_exponent (by norm_num)
  have hsq4 : ∀ f : Ω → ℝ, MemLp f 4 P → MemLp (fun ω => f ω ^ 2) 2 P := fun f hf =>
    (hf.mul hf (p := 4) (q := 4) (r := 2)).congr_norm (hf.aestronglyMeasurable.pow 2)
      (.of_forall fun ω => by simp [sq])
  have hG2 : MemLp G 2 P := by
    have : ∀ (p : J → Ω → ℝ), (∀ j, MemLp (p j) 4 P) → MemLp (loss w p lev) 2 P := fun p hp => by
      unfold loss
      exact memLp_finsetSum _ fun j _ => (hsq4 _ ((hp j).sub (hlev j))).const_mul (w j)
    exact (this pA hpA).sub (this pB hpB)
  -- the noise terms
  have iΔε : ∀ j, MemLp (fun ω => Δ j ω * ε j ω) 2 P := fun j => by
    have hi : IndepFun (fun ω => Δ j ω ^ 2) (fun ω => ε j ω ^ 2) P :=
      key (fun q => ((q j).1 - (q j).2.1) ^ 2) (fun e => e j ^ 2) (by fun_prop) (by fun_prop)
    refine (memLp_two_iff_integrable_sq (((hΔ2 j).aestronglyMeasurable).mul
      (hε j).aestronglyMeasurable)).2 ?_
    exact (hi.integrable_mul (hΔ2 j).integrable_sq (hε j).integrable_sq).congr
      (.of_forall fun ω => by simp [mul_pow])
  have hH2 : MemLp H 2 P := memLp_finsetSum _ fun j _ => by
    simpa [mul_assoc] using (iΔε j).const_mul (w j)
  have hEH : P[H] = 0 := by
    rw [hH, integral_finsetSum _ fun j _ => by
      simpa [mul_assoc] using ((iΔε j).integrable (by norm_num)).const_mul (w j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_mul_eq_zero_of_indepFun
      (key (fun q => (q j).1 - (q j).2.1) (fun e => e j) (by fun_prop) (by fun_prop))
      (hΔ2 j).aestronglyMeasurable (hε j).aestronglyMeasurable (hm j), mul_zero]
  have hEGH : P[fun ω => G ω * H ω] = 0 := by
    have hi : ∀ j, IndepFun (fun ω => G ω * Δ j ω) (ε j) P := fun j =>
      key (fun q => ((∑ k, w k * ((q k).1 - (q k).2.2) ^ 2)
          - ∑ k, w k * ((q k).2.1 - (q k).2.2) ^ 2) * ((q j).1 - (q j).2.1))
        (fun e => e j) (by fun_prop) (by fun_prop)
    have hGΔ : ∀ j, Integrable (fun ω => G ω * Δ j ω) P := fun j => hG2.integrable_mul (hΔ2 j)
    have hpt : (fun ω => G ω * H ω) = fun ω => ∑ j, w j * (G ω * Δ j ω * ε j ω) := by
      funext ω; rw [hH, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hI : ∀ j, Integrable (fun ω => w j * (G ω * Δ j ω * ε j ω)) P := fun j =>
      ((hi j).integrable_mul (hGΔ j) ((hε j).integrable (by norm_num))).const_mul (w j)
    rw [hpt, integral_finsetSum _ fun j _ => hI j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_mul_eq_zero_of_indepFun (hi j) (hGΔ j).aestronglyMeasurable
      (hε j).aestronglyMeasurable (hm j), mul_zero]
  have hEH2 : c * σ2 * P[fun ω => ∑ j, w j * Δ j ω ^ 2] ≤ P[fun ω => H ω ^ 2] := by
    set C : J → J → ℝ := fun j k => P[fun ω => ε j ω * ε k ω] with hC
    have iΔΔ : ∀ j k, Integrable (fun ω => Δ j ω * Δ k ω) P := fun j k =>
      (hΔ2 j).integrable_mul (hΔ2 k)
    have iεε : ∀ j k, Integrable (fun ω => ε j ω * ε k ω) P := fun j k =>
      (hε j).integrable_mul (hε k)
    have hik : ∀ j k, IndepFun (fun ω => Δ j ω * Δ k ω) (fun ω => ε j ω * ε k ω) P := fun j k =>
      key (fun q => ((q j).1 - (q j).2.1) * ((q k).1 - (q k).2.1)) (fun e => e j * e k)
        (by fun_prop) (by fun_prop)
    have h1 : P[fun ω => H ω ^ 2] = ∑ j, ∑ k, w j * w k * (P[fun ω => Δ j ω * Δ k ω] * C j k) := by
      have hpt : (fun ω => H ω ^ 2) = fun ω => ∑ j, ∑ k,
          w j * w k * ((Δ j ω * Δ k ω) * (ε j ω * ε k ω)) := by
        funext ω; rw [sq, hH, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have hI : ∀ j k, Integrable (fun ω => w j * w k * ((Δ j ω * Δ k ω) * (ε j ω * ε k ω))) P :=
        fun j k => ((hik j k).integrable_mul (iΔΔ j k) (iεε j k)).const_mul _
      rw [hpt, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hI j k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => hI j k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]
      congr 1
      exact (hik j k).integral_mul_eq_mul_integral (iΔΔ j k).aestronglyMeasurable
        (iεε j k).aestronglyMeasurable
    have h2 : P[fun ω => ∑ j, ∑ k, (w j * Δ j ω) * (w k * Δ k ω) * C j k]
        = ∑ j, ∑ k, w j * w k * (P[fun ω => Δ j ω * Δ k ω] * C j k) := by
      have hpt : (fun ω => ∑ j, ∑ k, (w j * Δ j ω) * (w k * Δ k ω) * C j k)
          = fun ω => ∑ j, ∑ k, (w j * w k * C j k) * (Δ j ω * Δ k ω) := by
        funext ω
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have hI : ∀ j k, Integrable (fun ω => (w j * w k * C j k) * (Δ j ω * Δ k ω)) P :=
        fun j k => (iΔΔ j k).const_mul _
      rw [hpt, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hI j k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => hI j k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul]; ring
    rw [h1, ← h2, ← integral_const_mul]
    refine integral_mono ?_ ?_ fun ω => ?_
    · exact (integrable_finsetSum _ fun j _ => ((hΔ2 j).integrable_sq).const_mul (w j)).const_mul _
    · exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => by
        exact (((iΔΔ j k).const_mul (w j * w k)).mul_const (C j k)).congr
          (.of_forall fun ω => by simp only []; ring)
    · have := hcov fun j => w j * Δ j ω
      refine le_of_eq_of_le ?_ this
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [(hw j).ne']
  -- the variance of `G - 2H`
  have hY2 : MemLp (fun ω => G ω - 2 * H ω) 2 P := hG2.sub (hH2.const_mul 2)
  have iG2 := hG2.integrable_sq
  have iH2 := hH2.integrable_sq
  have iGH : Integrable (fun ω => G ω * H ω) P := hG2.integrable_mul hH2
  have hVY : Var[fun ω => G ω - 2 * H ω; P] = Var[G; P] + 4 * P[fun ω => H ω ^ 2] := by
    rw [variance_eq_sub hY2, variance_eq_sub hG2]
    have e1 : P[(fun ω => G ω - 2 * H ω) ^ 2]
        = P[G ^ 2] - 4 * P[fun ω => G ω * H ω] + 4 * P[fun ω => H ω ^ 2] := by
      have hpt : (fun ω => G ω - 2 * H ω) ^ 2
          = fun ω => (G ω ^ 2 - 4 * (G ω * H ω)) + 4 * H ω ^ 2 := by
        funext ω; simp only [Pi.pow_apply]; ring
      have a1 : P[fun ω => (G ω ^ 2 - 4 * (G ω * H ω)) + 4 * H ω ^ 2]
          = P[fun ω => G ω ^ 2 - 4 * (G ω * H ω)] + P[fun ω => 4 * H ω ^ 2] :=
        integral_add (iG2.sub (iGH.const_mul 4)) (iH2.const_mul 4)
      have a2 : P[fun ω => G ω ^ 2 - 4 * (G ω * H ω)]
          = P[fun ω => G ω ^ 2] - P[fun ω => 4 * (G ω * H ω)] :=
        integral_sub iG2 (iGH.const_mul 4)
      rw [hpt, a1, a2, integral_const_mul, integral_const_mul]
      rfl
    have e2 : P[fun ω => G ω - 2 * H ω] = P[G] := by
      rw [integral_sub (hG2.integrable (by norm_num)) ((hH2.integrable (by norm_num)).const_mul 2),
        integral_const_mul, hEH, mul_zero, sub_zero]
    rw [e1, e2, hEGH]; ring
  have hd : heldOutDiff w pA pB (fun j ω => lev j ω + ε j ω)
      = fun ω => W⁻¹ * (G ω - 2 * H ω) := by
    funext ω
    rw [heldOutDiff, score_sub_score, div_eq_inv_mul]
  have hD : P[dist2 w pA pB] = P[fun ω => ∑ j, w j * Δ j ω ^ 2] / W := integral_div _ _
  rw [hd, variance_const_mul, hVY, hD]
  have hVG := variance_nonneg G P
  have hW2 : 0 ≤ (W⁻¹) ^ 2 := sq_nonneg _
  calc 4 * c * (σ2 / W) * (P[fun ω => ∑ j, w j * Δ j ω ^ 2] / W)
      = W⁻¹ ^ 2 * (4 * (c * σ2 * P[fun ω => ∑ j, w j * Δ j ω ^ 2])) := by ring
    _ ≤ W⁻¹ ^ 2 * (Var[G; P] + 4 * P[fun ω => H ω ^ 2]) := by gcongr; linarith

/-- **Two good fits differ in MSE only at second order** (Cauchy–Schwarz): with volume-weighted
MSEs `M = E loss / W`, `|M_A - M_B| ≤ √(E D²)·√(2(M_A + M_B))`, for every distribution with second
moments. -/
theorem abs_mse_sub_le {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hW : 0 < ∑ j, w j)
    {pA pB lev : J → Ω → ℝ}
    (hpA : ∀ j, MemLp (pA j) 2 P) (hpB : ∀ j, MemLp (pB j) 2 P) (hlev : ∀ j, MemLp (lev j) 2 P) :
    |P[loss w pA lev] / ∑ j, w j - P[loss w pB lev] / ∑ j, w j|
      ≤ √(P[dist2 w pA pB]) * √(2 * (P[loss w pA lev] / ∑ j, w j + P[loss w pB lev] / ∑ j, w j)) := by
  set W := ∑ j, w j with hWdef
  set Δ : J → Ω → ℝ := fun j ω => pA j ω - pB j ω
  set S : J → Ω → ℝ := fun j ω => (pA j ω - lev j ω) + (pB j ω - lev j ω)
  have hΔ : ∀ j, MemLp (Δ j) 2 P := fun j => (hpA j).sub (hpB j)
  have hS : ∀ j, MemLp (S j) 2 P := fun j => ((hpA j).sub (hlev j)).add ((hpB j).sub (hlev j))
  let Q : (J → Ω → ℝ) → (J → Ω → ℝ) → Ω → ℝ := fun f g ω => ∑ j, w j * (f j ω * g j ω)
  have hQ : ∀ f g : J → Ω → ℝ, (∀ j, MemLp (f j) 2 P) → (∀ j, MemLp (g j) 2 P) →
      Integrable (Q f g) P := fun f g hf hg =>
    integrable_finsetSum _ fun j _ => ((hf j).integrable_mul (hg j)).const_mul (w j)
  set A := P[Q Δ Δ]
  set B := P[Q Δ S]
  set C := P[Q S S]
  -- the discriminant
  have hquad : ∀ x : ℝ, 0 ≤ A * (x * x) + 2 * B * x + C := fun x => by
    have hpt : (fun ω => ∑ j, w j * (x * Δ j ω + S j ω) ^ 2)
        = fun ω => (x * x) * Q Δ Δ ω + (2 * x) * Q Δ S ω + Q S S ω := by
      funext ω
      simp only [Q, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h0 : 0 ≤ P[fun ω => ∑ j, w j * (x * Δ j ω + S j ω) ^ 2] :=
      integral_nonneg fun ω => Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
    have a1 : P[fun ω => (x * x) * Q Δ Δ ω + (2 * x) * Q Δ S ω + Q S S ω]
        = P[fun ω => (x * x) * Q Δ Δ ω + (2 * x) * Q Δ S ω] + C :=
      integral_add (((hQ _ _ hΔ hΔ).const_mul _).add ((hQ _ _ hΔ hS).const_mul _)) (hQ _ _ hS hS)
    have a2 : P[fun ω => (x * x) * Q Δ Δ ω + (2 * x) * Q Δ S ω]
        = P[fun ω => (x * x) * Q Δ Δ ω] + P[fun ω => (2 * x) * Q Δ S ω] :=
      integral_add ((hQ _ _ hΔ hΔ).const_mul _) ((hQ _ _ hΔ hS).const_mul _)
    rw [hpt, a1, a2, integral_const_mul, integral_const_mul] at h0
    linarith
  have hBAC : B ^ 2 ≤ A * C := by
    have := discrim_le_zero hquad
    rw [discrim] at this
    nlinarith
  -- the loss difference and the sum
  have hB : P[loss w pA lev] - P[loss w pB lev] = B := by
    have hiA : Integrable (loss w pA lev) P := integrable_finsetSum _ fun j _ =>
      (((hpA j).sub (hlev j)).integrable_sq).const_mul (w j)
    have hiB : Integrable (loss w pB lev) P := integrable_finsetSum _ fun j _ =>
      (((hpB j).sub (hlev j)).integrable_sq).const_mul (w j)
    rw [← integral_sub hiA hiB]
    congr 1; funext ω
    simp only [loss, Q, Δ, S, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hC : C ≤ 2 * (P[loss w pA lev] + P[loss w pB lev]) := by
    have hiA : Integrable (loss w pA lev) P := integrable_finsetSum _ fun j _ =>
      (((hpA j).sub (hlev j)).integrable_sq).const_mul (w j)
    have hiB : Integrable (loss w pB lev) P := integrable_finsetSum _ fun j _ =>
      (((hpB j).sub (hlev j)).integrable_sq).const_mul (w j)
    rw [← integral_add hiA hiB, ← integral_const_mul]
    refine integral_mono (hQ _ _ hS hS) ((hiA.add hiB).const_mul 2) fun ω => ?_
    simp only [loss, Q, S, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := mul_nonneg (hw j) (sq_nonneg ((pA j ω - lev j ω) - (pB j ω - lev j ω)))
    nlinarith
  have hD : P[dist2 w pA pB] = A / W := by
    have : dist2 w pA pB = fun ω => Q Δ Δ ω / W := by
      funext ω
      simp only [dist2, Q, Δ, sq, hWdef]
    rw [this, integral_div]
  have hA0 : 0 ≤ A := integral_nonneg fun ω => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j) (mul_self_nonneg _)
  have hC0 : 0 ≤ C := integral_nonneg fun ω => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j) (mul_self_nonneg _)
  rw [← sub_div, hB, hD, ← add_div, abs_div, abs_of_pos hW, ← Real.sqrt_mul (div_nonneg hA0 hW.le)]
  calc |B| / W = √(B ^ 2 / W ^ 2) := by
        rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hW.le]
    _ ≤ √(A / W * (2 * ((P[loss w pA lev] + P[loss w pB lev]) / W))) := by
        refine Real.sqrt_le_sqrt ?_
        rw [div_le_iff₀ (by positivity)]
        calc B ^ 2 ≤ A * C := hBAC
          _ ≤ A * (2 * (P[loss w pA lev] + P[loss w pB lev])) := by gcongr
          _ = _ := by field_simp

/-- **One held-out year's effect size is small for two good fits**: under the hypotheses of
`le_variance_heldOutDiff`, with `c, σ² > 0`, the score difference has
`|E d| ≤ √(M̄ / (cσ²/W))·√(Var d)`, `M̄ = (M_A + M_B)/2`, for every distribution. So a paired
test on `n` held-out years needs `n ≳ 7.84·(cσ²/W)/M̄` for 80% power at 5%. -/
theorem abs_integral_heldOutDiff_le [IsProbabilityMeasure P] [Nonempty J] {w : J → ℝ}
    (hw : ∀ j, 0 < w j) {pA pB lev ε : J → Ω → ℝ} {c σ2 : ℝ} (hc : 0 < c) (hσ : 0 < σ2)
    (hpA : ∀ j, MemLp (pA j) 4 P) (hpB : ∀ j, MemLp (pB j) 4 P) (hlev : ∀ j, MemLp (lev j) 4 P)
    (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (hind : IndepFun (fun ω j => (pA j ω, pB j ω, lev j ω)) (fun ω j => ε j ω) P)
    (hcov : ∀ v : J → ℝ, c * ∑ j, v j ^ 2 * (σ2 / w j)
      ≤ ∑ j, ∑ k, v j * v k * P[fun ω => ε j ω * ε k ω]) :
    |P[heldOutDiff w pA pB (fun j ω => lev j ω + ε j ω)]|
      ≤ √(((P[loss w pA lev] / ∑ j, w j + P[loss w pB lev] / ∑ j, w j) / 2)
          / (c * σ2 / ∑ j, w j))
        * √(Var[heldOutDiff w pA pB (fun j ω => lev j ω + ε j ω); P]) := by
  set W := ∑ j, w j with hWdef
  have hW : 0 < W := Finset.sum_pos (fun j _ => hw j) Finset.univ_nonempty
  have h2 : ∀ {f : J → Ω → ℝ}, (∀ j, MemLp (f j) 4 P) → ∀ j, MemLp (f j) 2 P :=
    fun hf j => (hf j).mono_exponent (by norm_num)
  have hvar := le_variance_heldOutDiff hw hpA hpB hlev hε hm hind hcov
  have hcs := abs_mse_sub_le (fun j => (hw j).le) hW (h2 hpA) (h2 hpB) (h2 hlev)
  rw [← hWdef] at hvar hcs
  -- the mean of `d`
  have hiA : ∀ j, IndepFun (fun ω => pA j ω - lev j ω) (ε j) P := fun j =>
    hind.comp (φ := fun q : J → ℝ × ℝ × ℝ => (q j).1 - (q j).2.2) (ψ := fun e : J → ℝ => e j) (by fun_prop) (by fun_prop)
  have hiB : ∀ j, IndepFun (fun ω => pB j ω - lev j ω) (ε j) P := fun j =>
    hind.comp (φ := fun q : J → ℝ × ℝ × ℝ => (q j).2.1 - (q j).2.2) (ψ := fun e : J → ℝ => e j) (by fun_prop) (by fun_prop)
  have hE : P[heldOutDiff w pA pB (fun j ω => lev j ω + ε j ω)]
      = P[loss w pA lev] / W - P[loss w pB lev] / W := by
    have hs : ∀ (p : J → Ω → ℝ), (∀ j, MemLp (p j) 4 P) →
        Integrable (score w p (fun j ω => lev j ω + ε j ω)) P := fun p hp =>
      integrable_finsetSum _ fun j _ =>
        (((h2 hp j).sub ((h2 hlev j).add (hε j))).integrable_sq).const_mul (w j)
    have : heldOutDiff w pA pB (fun j ω => lev j ω + ε j ω) = fun ω =>
        (score w pA (fun j ω => lev j ω + ε j ω) ω - score w pB (fun j ω => lev j ω + ε j ω) ω)
          / W := rfl
    rw [this, integral_div, integral_sub (hs pA hpA) (hs pB hpB), ← sub_div,
      integral_heldOutScore_sub w (h2 hpA) (h2 hpB) (h2 hlev) hε hm hiA hiB]
  have hL : ∀ p : J → Ω → ℝ, 0 ≤ P[loss w p lev] := fun p => integral_nonneg fun ω =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)
  have hA := hL pA
  have hB := hL pB
  have ha : 0 ≤ P[dist2 w pA pB] := integral_nonneg fun ω => div_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) hW.le
  have hk : 0 < c * σ2 / W := by positivity
  rw [hE]
  refine hcs.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar)
    (Real.sqrt_nonneg _)))
  rw [← Real.sqrt_mul ha, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  ring

/-! ### How much a better level estimate can gain held out (Finding 65, S107)

A held-out year's mean score is the level MSE plus the year's own noise price
(`integral_heldOutScore`). A rule `A` whose level MSE is at least `1/κ` of rule `B`'s
(`M_B ≤ κ M_A`, e.g. Finding 19 with `B` ignoring the correlation and `A` the BLUP) can then gain at
most the fraction `1 − 1/κ` of `B`'s level MSE, i.e. `(1 − 1/κ)·M_B/(M_B + N)` of `B`'s held-out
score: the level share `M_B/(M_B + N)` caps any held-out gain, whatever the noise distribution. -/

/-- **The held-out gain is capped by the level MSE.** If `M_B ≤ κ M_A` (`κ > 0`), then
`E score_B − E score_A ≤ (1 − 1/κ)·M_B`, for every distribution. -/
theorem heldOut_gain_le (w : J → ℝ) {pA pB lev ε : J → Ω → ℝ}
    (hA : ∀ j, MemLp (pA j) 2 P) (hB : ∀ j, MemLp (pB j) 2 P)
    (hlev : ∀ j, MemLp (lev j) 2 P) (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (hindA : ∀ j, IndepFun (fun ω => pA j ω - lev j ω) (ε j) P)
    (hindB : ∀ j, IndepFun (fun ω => pB j ω - lev j ω) (ε j) P) {κ : ℝ} (hκ : 0 < κ)
    (hM : P[loss w pB lev] ≤ κ * P[loss w pA lev]) :
    P[score w pB (fun j ω => lev j ω + ε j ω)] - P[score w pA (fun j ω => lev j ω + ε j ω)]
      ≤ (1 - κ⁻¹) * P[loss w pB lev] := by
  rw [integral_heldOutScore_sub w hB hA hlev hε hm hindB hindA]
  have : κ⁻¹ * P[loss w pB lev] ≤ P[loss w pA lev] := by
    rw [inv_mul_le_iff₀ hκ]; exact hM
  linarith

/-- **As a share of the held-out score.** With nonnegative weights, the relative held-out gain of `A`
over `B` is at most `(1 − 1/κ)` times `B`'s level share `M_B/(M_B + Σⱼ wⱼ Var εⱼ)`. -/
theorem heldOut_gain_div_le (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) {pA pB lev ε : J → Ω → ℝ}
    (hA : ∀ j, MemLp (pA j) 2 P) (hB : ∀ j, MemLp (pB j) 2 P)
    (hlev : ∀ j, MemLp (lev j) 2 P) (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (hindA : ∀ j, IndepFun (fun ω => pA j ω - lev j ω) (ε j) P)
    (hindB : ∀ j, IndepFun (fun ω => pB j ω - lev j ω) (ε j) P) {κ : ℝ} (hκ : 0 < κ)
    (hM : P[loss w pB lev] ≤ κ * P[loss w pA lev]) :
    (P[score w pB (fun j ω => lev j ω + ε j ω)] - P[score w pA (fun j ω => lev j ω + ε j ω)])
        / P[score w pB (fun j ω => lev j ω + ε j ω)]
      ≤ (1 - κ⁻¹) * (P[loss w pB lev] / (P[loss w pB lev] + ∑ j, w j * Var[ε j; P])) := by
  have hS := integral_heldOutScore w hB hlev hε hm hindB
  have hN : 0 ≤ ∑ j, w j * Var[ε j; P] :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (variance_nonneg _ _)
  have hL : 0 ≤ P[loss w pB lev] :=
    integral_nonneg fun ω => Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
  rw [hS, mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (by rw [← hS]; exact heldOut_gain_le w hA hB hlev hε hm hindA hindB hκ hM) (by linarith)

/-- **Finding 19's ratio as a gain.** For the two-sided bound
`κ = (2 + δ₊ − δ₋)²/(4(1 − δ₋)(1 + δ₊))` of `Core.linMse_ignoreCorr_le_two_sided`,
`1 − 1/κ = ((δ₋ + δ₊)/(2 + δ₊ − δ₋))²`; with `δ₋ = δ₊ = δ` it is `δ²`. -/
theorem one_sub_inv_kantorovich {δm δp : ℝ} (h : 2 + δp - δm ≠ 0) :
    1 - (4 * ((1 - δm) * (1 + δp)) / (2 + δp - δm) ^ 2) = ((δm + δp) / (2 + δp - δm)) ^ 2 := by
  field_simp
  ring

end CrossFit
end Credibility
