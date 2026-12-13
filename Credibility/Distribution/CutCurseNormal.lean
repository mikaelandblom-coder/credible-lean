import Credibility.Selection.CutCurse
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The adjusted group credibility of a fixed cut under normal noise (distribution layer)

**Optional distribution layer** (owner, 2026-11-15): this file assumes *normal noise*, so nothing
in the core depends on it. Finding 101, paragraph "Adjusted group credibility, known `df`".

For a cut fixed in advance into two nonempty groups, the between sum of squares is
`B* = S²(1/W_A + 1/W_B)` with `S = Σ_{j∈A} wⱼ(xⱼ - x̄)` linear in the data (`cutGain_eq`). Under
independent normal noise `S` is normal with positive variance, so `B*/σ²` is a scaled
(noncentral) `χ²₁`, whose density does not vanish at `0`: `1/B*` is not integrable
(`not_integrable_inv_cutGain_of_normal`). Hence the selection-adjusted group credibility
`Ẑ_G = 1 - σ²(df - 1)/B*` (`adjGroupCred`) has no mean for any `df ≠ 1`
(`not_integrable_adjGroupCred_of_normal`): it is at most `1` and `E Ẑ_G = -∞`. Only the
truncation `max(0, Ẑ_G)` has a mean. Jensen's bound `CutCurse.integral_adjGroupCred_le` needs
`1/B*` integrable, which fails here.

* `not_integrable_inv_sq_gaussianReal`: `∫ x⁻² dN(m, v) = ∞` for `v ≠ 0`;
* `not_integrable_inv_sq_of_hasGaussianLaw`: the same for a normal random variable.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Credibility
namespace CutCurse

/-- **`x⁻²` is not integrable under a nondegenerate normal law**: the density is bounded below
near `0` and `∫₀¹ x⁻² dx = ∞`. -/
theorem not_integrable_inv_sq_gaussianReal (m : ℝ) {v : NNReal} (hv : v ≠ 0) :
    ¬ Integrable (fun x : ℝ => (x ^ 2)⁻¹) (gaussianReal m v) := by
  intro h
  rw [gaussianReal_of_var_ne_zero m hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF m v) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
  simp only [toReal_gaussianPDF, smul_eq_mul] at h
  -- a lower bound of the density on `(0, 1)`
  set c : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 + |m|) ^ 2 / (2 * v)) with hc
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (fun h0 => hv (NNReal.coe_eq_zero.1 h0.symm))
  have hcpos : 0 < c := by positivity
  have hlow : ∀ x ∈ Set.Ioo (0 : ℝ) 1, c ≤ gaussianPDFReal m v x := fun x hx => by
    rw [gaussianPDFReal_def, hc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have hxm : (x - m) ^ 2 ≤ (1 + |m|) ^ 2 := by
      exact sq_le_sq' (by linarith [le_abs_self m, hx.1, hx.2])
        (by linarith [neg_abs_le m, hx.1, hx.2])
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hxm (by positivity)
  have hon : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioo 0 1) := by
    have h1 : IntegrableOn (fun x => c⁻¹ * (gaussianPDFReal m v x * (x ^ 2)⁻¹)) (Set.Ioo 0 1) :=
      (h.integrableOn).const_mul _
    refine h1.mono' (by
        exact (measurable_id.pow_const _).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _),
      Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpos : 0 < (x ^ 2)⁻¹ := by positivity
    calc (x ^ 2)⁻¹ = c⁻¹ * (c * (x ^ 2)⁻¹) := by field_simp
      _ ≤ c⁻¹ * (gaussianPDFReal m v x * (x ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlow x hx) hpos.le)
          (inv_pos.2 hcpos).le
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -2) one_pos).1 hon
  norm_num at this

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The inverse square of a nondegenerate normal variable has no mean** (shifted by any
constant `c`). -/
theorem not_integrable_inv_sq_of_hasGaussianLaw {L : Ω → ℝ} (hL : HasGaussianLaw L P)
    (hv : Var[L; P] ≠ 0) (c : ℝ) : ¬ Integrable (fun ω => ((c + L ω) ^ 2)⁻¹) P := by
  intro h
  have hmap := hL.map_eq_gaussianReal
  have hv' : Var[L; P].toNNReal ≠ 0 := by
    intro h0
    rw [Real.toNNReal_eq_zero] at h0
    exact hv (le_antisymm h0 (variance_nonneg _ _))
  refine not_integrable_inv_sq_gaussianReal (P[L] + c) hv' ?_
  rw [← gaussianReal_map_const_add c, ← hmap,
    integrable_map_measure (by fun_prop) (by fun_prop),
    integrable_map_measure (by fun_prop) hL.aemeasurable]
  exact h

variable {J : Type*} [Fintype J]

/-- The group sum of deviations of a cut is a linear form in the data:
`Σ_{j∈A} wⱼ(xⱼ - x̄) = Σⱼ aⱼxⱼ` with `aⱼ = wⱼ(1_A(j) - W_A/W)`. -/
theorem sum_filter_mul_sub_wmean (w x : J → ℝ) (s : J → Prop) [DecidablePred s] :
    ∑ j ∈ univ.filter s, w j * (x j - wmean w x)
      = ∑ j, w j * ((if s j then 1 else 0) - (∑ k ∈ univ.filter s, w k) / ∑ k, w k) * x j := by
  simp only [mul_sub, Finset.sum_sub_distrib, sub_mul, wmean]
  congr 1
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  · rw [← Finset.sum_mul, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **The between sum of squares of a fixed cut is a scaled square**:
`B* = S²(1/W_A + 1/W_B)`, `S = Σ_{j∈A} wⱼ(xⱼ - x̄)`, since the two groups' sums cancel. -/
theorem cutGain_eq_sq_mul (w x : J → ℝ) (hw : ∀ j, 0 < w j) (s : J → Prop) [DecidablePred s] :
    cutGain w x s = (∑ j ∈ univ.filter s, w j * (x j - wmean w x)) ^ 2
      * (1 / ∑ j ∈ univ.filter s, w j + 1 / ∑ j ∈ univ.filter (fun k => ¬ s k), w j) := by
  have hsum := sum_mul_sub_wmean w x hw
  rw [← Finset.sum_filter_add_sum_filter_not univ s] at hsum
  have hB : ∑ j ∈ univ.filter (fun k => ¬ s k), w j * (x j - wmean w x)
      = -∑ j ∈ univ.filter s, w j * (x j - wmean w x) := by linarith
  rw [cutGain_eq w x hw, hB]
  ring

/-- **Under normal noise, `1/B*` of a fixed cut has no mean**: for a cut `s` fixed in advance with
two nonempty groups, levels `μ`, and independent normal noises of positive variances, the between
sum of squares `B*` of the data `x = μ + ε` is a positive multiple of the square of a normal
variable of positive variance (`cutGain_eq_sq_mul`), so `E[1/B*] = ∞`. -/
theorem not_integrable_inv_cutGain_of_normal (w : J → ℝ) (hw : ∀ j, 0 < w j) (μ : J → ℝ)
    (ε : J → Ω → ℝ) (hind : iIndepFun ε P) (hG : ∀ j, HasGaussianLaw (ε j) P)
    (hvar : ∀ j, 0 < Var[ε j; P]) (s : J → Prop) [DecidablePred s]
    (hA : ∃ j, s j) (hB : ∃ j, ¬ s j) :
    ¬ Integrable (fun ω => (cutGain w (fun j => μ j + ε j ω) s)⁻¹) P := by
  obtain ⟨jA, hjA⟩ := hA
  obtain ⟨jB, hjB⟩ := hB
  have hWA : 0 < ∑ k ∈ univ.filter s, w k :=
    Finset.sum_pos (fun j _ => hw j) ⟨jA, by simpa using hjA⟩
  have hWB : 0 < ∑ k ∈ univ.filter (fun k => ¬ s k), w k :=
    Finset.sum_pos (fun j _ => hw j) ⟨jB, by simpa using hjB⟩
  have hW : ∑ k, w k = ∑ k ∈ univ.filter s, w k + ∑ k ∈ univ.filter (fun k => ¬ s k), w k :=
    (Finset.sum_filter_add_sum_filter_not univ s w).symm
  set a : J → ℝ := fun j =>
    w j * ((if s j then 1 else 0) - (∑ k ∈ univ.filter s, w k) / ∑ k, w k) with ha
  set κ : ℝ := 1 / ∑ j ∈ univ.filter s, w j + 1 / ∑ j ∈ univ.filter (fun k => ¬ s k), w j
  have hκ : 0 < κ := by positivity
  set Y : Ω → ℝ := fun ω => ∑ j, a j * ε j ω with hY
  have hpt : ∀ ω, cutGain w (fun j => μ j + ε j ω) s = κ * (∑ j, a j * μ j + Y ω) ^ 2 := by
    intro ω
    rw [cutGain_eq_sq_mul w _ hw, sum_filter_mul_sub_wmean, mul_comm]
    congr 2
    simp only [hY, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [ha]; ring
  -- `Y` is normal with positive variance
  have hYG : HasGaussianLaw Y P := by
    have := iIndepFun.hasGaussianLaw_fun_sum (X := fun j ω => a j * ε j ω)
      (fun j => by simpa [smul_eq_mul] using (hG j).fun_smul (a j))
      (hind.comp (fun j x => a j * x) fun j => measurable_const.mul measurable_id)
    exact this
  have hYvar : Var[Y; P] = ∑ j, a j ^ 2 * Var[ε j; P] := by
    have hfun : Y = ∑ j, fun ω => a j * ε j ω := by
      funext ω; simp [hY, Finset.sum_apply]
    rw [hfun, IndepFun.variance_sum (fun j _ => ((hG j).memLp_two).const_mul (a j))]
    · exact Finset.sum_congr rfl fun j _ => variance_const_mul _ _ _
    · intro j _ k _ hjk
      exact (hind.indepFun hjk).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)
  have hajA : a jA ≠ 0 := by
    rw [ha]; simp only [hjA, ite_true]
    have : (∑ k ∈ univ.filter s, w k) / ∑ k, w k < 1 := by
      rw [div_lt_one (by rw [hW]; positivity), hW]; linarith
    exact mul_ne_zero (hw jA).ne' (sub_pos.2 this).ne'
  have hYv : Var[Y; P] ≠ 0 := by
    rw [hYvar]
    refine (Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (hvar j).le)
      ⟨jA, mem_univ _, mul_pos (by positivity) (hvar jA)⟩).ne'
  intro h
  refine not_integrable_inv_sq_of_hasGaussianLaw hYG hYv (∑ j, a j * μ j) ?_
  have := h.const_mul κ
  refine this.congr (ae_of_all _ fun ω => ?_)
  simp only [hpt]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]

/-- **Under normal noise the adjusted group credibility of a fixed cut has no mean** (Finding 101,
item (i)): with `B*` as in `not_integrable_inv_cutGain_of_normal`, any `σ² ≠ 0` and any
`df ≠ 1` (for a fixed cut the known value is `df = 2`, `cutDf_const`),
`Ẑ_G = 1 - σ²(df - 1)/B*` (`adjGroupCred`) is not integrable. For `σ²(df - 1) > 0` it is at most
`1`, so `E Ẑ_G = -∞`: the downward bias of item (i) is unbounded, and only the truncation
`max(0, Ẑ_G)` has a mean. -/
theorem not_integrable_adjGroupCred_of_normal (w : J → ℝ) (hw : ∀ j, 0 < w j) (μ : J → ℝ)
    (ε : J → Ω → ℝ) (hind : iIndepFun ε P) (hG : ∀ j, HasGaussianLaw (ε j) P)
    (hvar : ∀ j, 0 < Var[ε j; P]) (s : J → Prop) [DecidablePred s]
    (hA : ∃ j, s j) (hB : ∃ j, ¬ s j) {σ2 df : ℝ} (hσ : σ2 ≠ 0) (hdf : df ≠ 1) :
    ¬ Integrable (fun ω => adjGroupCred σ2 df (cutGain w (fun j => μ j + ε j ω) s)) P := by
  intro h
  have := (hG hA.choose).isProbabilityMeasure
  have hc : σ2 * (df - 1) ≠ 0 := mul_ne_zero hσ (sub_ne_zero.2 hdf)
  refine not_integrable_inv_cutGain_of_normal w hw μ ε hind hG hvar s hA hB ?_
  refine (((integrable_const 1).sub h).div_const (σ2 * (df - 1))).congr
    (ae_of_all _ fun ω => ?_)
  show (1 - adjGroupCred σ2 df _) / (σ2 * (df - 1)) = _
  rw [adjGroupCred, sub_sub_cancel, div_eq_mul_inv (σ2 * (df - 1)), mul_div_assoc, mul_comm,
    div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- **Finding 101, item (i), under normal noise, with the known `df`**: for a cut fixed in advance
into two nonempty groups and independent centred normal noises of variance `σ²/wⱼ` (`σ² > 0`),
the known degrees of freedom are `cutDf = 2` (`cutDf_const`) and `Ẑ_G = 1 - σ²/B*` has no mean
(`E Ẑ_G = -∞`). -/
theorem not_integrable_adjGroupCred_cutDf_of_normal [IsProbabilityMeasure P] (w : J → ℝ)
    (hw : ∀ j, 0 < w j) (μ : J → ℝ) (ε : J → Ω → ℝ) (hind : iIndepFun ε P)
    (hmeas : ∀ j, Measurable (ε j)) (hG : ∀ j, HasGaussianLaw (ε j) P) (hm : ∀ j, P[ε j] = 0)
    (σ2 : ℝ) (hσ : 0 < σ2) (hvar : ∀ j, Var[ε j; P] = σ2 / w j)
    (s : J → Prop) [DecidablePred s] (hA : ∃ j, s j) (hB : ∃ j, ¬ s j) :
    ¬ Integrable (fun ω => adjGroupCred σ2 (cutDf P w μ ε (fun _ => s) σ2)
      (cutGain w (fun j => μ j + ε j ω) s)) P := by
  rw [cutDf_const w hw μ ε hind hmeas (fun j => (hG j).memLp_two) hm σ2 hσ.ne' hvar s hA hB]
  exact not_integrable_adjGroupCred_of_normal w hw μ ε hind hG
    (fun j => by rw [hvar]; exact div_pos hσ (hw j)) s hA hB hσ.ne' (by norm_num)

end CutCurse
end Credibility
