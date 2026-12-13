import Credibility.Selection.CrossFit
/-!
# The winner's curse of a data-chosen cut, pathwise (distribution-free)

Not in the thesis: an extension for the paper's open direction "a correction for the winner's curse
of a data-chosen cut" (Finding 99). A tariff cuts its cohorts into two groups at a value of their
own estimates `xⱼ` (volumes `wⱼ > 0`) and then predicts each cohort by its group's mean. The
in-sample gain of the cut, the drop in the weighted sum of squares
`Σⱼ wⱼ(xⱼ - x̄)² - Σⱼ wⱼ(xⱼ - x̄_{g(j)})²` (`cutGain`), is the between-group sum of squares
`S²/W_A + S²/W_B` (`cutGain_eq`, with `S = Σ_{j∈A} wⱼ(xⱼ - x̄)`).

For a cut chosen to fit, the gain has a floor that holds for every data set: cutting at the
weighted mean `x̄` alone gives

`cutGain ≥ (Σⱼ wⱼ|xⱼ - x̄|)² / W`  (`sq_sum_abs_le_cutGain`),

so the best cut of the sorted estimates (or any search that contains that cut) explains at least
the squared ratio of the mean absolute deviation to the standard deviation of the spread (Geary's
ratio): about `2/π ≈ 64 %` for a bell-shaped spread, whatever the truth. In expectation, for any
joint law of the `xⱼ` (correlations allowed), the gain of the chosen cut is at least
`(Σⱼ wⱼ E|xⱼ - x̄|)² / W` (`sq_sum_integral_abs_le`). With no groups at all (all levels equal),
`xⱼ - x̄` is pure noise, and that floor grows like the number of cohorts, while a cut fixed in
advance has mean gain of one noise unit: the search costs about `(2/π)(n - 1)` degrees of
freedom, not `1`.

What the cut costs in mean, for any cut (Finding 101): pathwise the gain is a covariance of fit and
data, `cutGain = Σⱼ wⱼ gⱼ(xⱼ - x̄)` (`cutGain_eq_sum_mul`, `gⱼ` the group mean). For `x = μ + ε`
with independent noises of mean `0` and a cut chosen measurably (from `x` or otherwise),
`E cutGain = E Σⱼ wⱼ(gⱼ - x̄)(μⱼ - μ̄) + Σⱼ wⱼ E[gⱼεⱼ] - Σⱼ wⱼ² Var εⱼ / W` (`integral_cutGain`):
signal, plus the grouped fit's optimism (Efron's covariance penalty), minus one noise unit `σ²`
when `Var εⱼ = σ²/wⱼ` (`integral_cutGain_of_variance`).
-/

open MeasureTheory ProbabilityTheory Finset

namespace Credibility
namespace CutCurse

variable {J : Type*} [Fintype J]

/-- The weighted mean `x̄ = Σⱼ wⱼxⱼ / Σⱼ wⱼ`. -/
noncomputable def wmean (w x : J → ℝ) : ℝ := (∑ j, w j * x j) / ∑ j, w j

/-- The mean of `x` over a set `A` of cohorts, weighted by `w`. -/
noncomputable def setMean (w x : J → ℝ) (A : Finset J) : ℝ :=
  (∑ k ∈ A, w k * x k) / ∑ k ∈ A, w k

/-- The two groups of a cut `s`: cohort `j` is predicted by the mean of its own group. -/
noncomputable def groupMean (w x : J → ℝ) (s : J → Prop) [DecidablePred s] (j : J) : ℝ :=
  if s j then setMean w x (univ.filter s) else setMean w x (univ.filter fun k => ¬ s k)

/-- The in-sample gain of a cut `s`: the drop of the score (`CrossFit.score`, observations `x`) when
each cohort is predicted by its group's mean instead of the overall mean. -/
noncomputable def cutGain (w x : J → ℝ) (s : J → Prop) [DecidablePred s] : ℝ :=
  CrossFit.score w (fun _ (_ : Unit) => wmean w x) (fun j _ => x j) ()
    - CrossFit.score w (fun j (_ : Unit) => groupMean w x s j) (fun j _ => x j) ()

/-- The gain as a difference of weighted sums of squares. -/
theorem cutGain_eq_sub (w x : J → ℝ) (s : J → Prop) [DecidablePred s] :
    cutGain w x s
      = ∑ j, w j * (x j - wmean w x) ^ 2 - ∑ j, w j * (x j - groupMean w x s j) ^ 2 := by
  simp only [cutGain, CrossFit.score]
  congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype J] in
/-- On one group `A` with positive weights, replacing any centre `m` by the group's own mean `g`
lowers the sum of squares by `(Σ_A wⱼ(xⱼ - m))² / W_A` (`0` for an empty group). -/
theorem part_gain (w x : J → ℝ) (hw : ∀ j, 0 < w j) (A : Finset J) (m : ℝ) :
    ∑ j ∈ A, w j * (x j - m) ^ 2 - ∑ j ∈ A, w j * (x j - setMean w x A) ^ 2
      = (∑ j ∈ A, w j * (x j - m)) ^ 2 / ∑ j ∈ A, w j := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hWA : 0 < ∑ j ∈ A, w j := Finset.sum_pos (fun j _ => hw j) hA
  set g := setMean w x A with hg
  have h1 : ∑ j ∈ A, w j * (x j - m) ^ 2 - ∑ j ∈ A, w j * (x j - g) ^ 2
      = 2 * (g - m) * (∑ j ∈ A, w j * x j) + (m ^ 2 - g ^ 2) * ∑ j ∈ A, w j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ j ∈ A, w j * (x j - m) = (∑ j ∈ A, w j * x j) - m * ∑ j ∈ A, w j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, hg, setMean]
  field_simp
  ring

/-- **The gain of a cut is the between-group sum of squares**: `S_A²/W_A + S_B²/W_B` with
`S_A = Σ_{j∈A} wⱼ(xⱼ - x̄)`. -/
theorem cutGain_eq (w x : J → ℝ) (hw : ∀ j, 0 < w j) (s : J → Prop) [DecidablePred s] :
    cutGain w x s
      = (∑ j ∈ univ.filter s, w j * (x j - wmean w x)) ^ 2 / ∑ j ∈ univ.filter s, w j
        + (∑ j ∈ univ.filter (fun k => ¬ s k), w j * (x j - wmean w x)) ^ 2
          / ∑ j ∈ univ.filter (fun k => ¬ s k), w j := by
  rw [← part_gain w x hw, ← part_gain w x hw, cutGain_eq_sub,
    ← Finset.sum_filter_add_sum_filter_not univ s (fun j => w j * (x j - wmean w x) ^ 2),
    ← Finset.sum_filter_add_sum_filter_not univ s (fun j => w j * (x j - groupMean w x s j) ^ 2)]
  have hA : ∑ j ∈ univ.filter s, w j * (x j - groupMean w x s j) ^ 2
      = ∑ j ∈ univ.filter s, w j * (x j - setMean w x (univ.filter s)) ^ 2 :=
    Finset.sum_congr rfl fun j hj => by
      rw [groupMean, ite_eq_left (Finset.mem_filter.1 hj).2]
  have hB : ∑ j ∈ univ.filter (fun k => ¬ s k), w j * (x j - groupMean w x s j) ^ 2
      = ∑ j ∈ univ.filter (fun k => ¬ s k), w j * (x j - setMean w x (univ.filter fun k => ¬ s k))
        ^ 2 :=
    Finset.sum_congr rfl fun j hj => by
      rw [groupMean, ite_eq_right (Finset.mem_filter.1 hj).2]
  rw [hA, hB]
  ring

omit [Fintype J] in
/-- On one group `A` with positive weights, the group's mean times its sum of deviations from any
centre `m`: `ḡ_A·S = m·S + S²/W_A` with `S = Σ_{j∈A} wⱼ(xⱼ - m)` (`0 = 0` for an empty group). -/
theorem setMean_mul_sum (w x : J → ℝ) (hw : ∀ j, 0 < w j) (A : Finset J) (m : ℝ) :
    setMean w x A * ∑ j ∈ A, w j * (x j - m)
      = m * ∑ j ∈ A, w j * (x j - m) + (∑ j ∈ A, w j * (x j - m)) ^ 2 / ∑ j ∈ A, w j := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hWA : 0 < ∑ j ∈ A, w j := Finset.sum_pos (fun j _ => hw j) hA
  have h2 : ∑ j ∈ A, w j * (x j - m) = (∑ j ∈ A, w j * x j) - m * ∑ j ∈ A, w j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, setMean]
  field_simp
  ring

/-- The deviations from the weighted mean sum to `0`: `Σⱼ wⱼ(xⱼ - x̄) = 0`. -/
theorem sum_mul_sub_wmean (w x : J → ℝ) (hw : ∀ j, 0 < w j) :
    ∑ j, w j * (x j - wmean w x) = 0 := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp
  have hW : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hw j) univ_nonempty
  have h2 : ∑ j, w j * (x j - wmean w x) = (∑ j, w j * x j) - wmean w x * ∑ j, w j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, wmean]
  field_simp
  ring

/-- **The gain of a cut as a covariance of fit and data** (pathwise, every data set, every cut):
`cutGain = Σⱼ wⱼ gⱼ(xⱼ - x̄)`, `gⱼ` the mean of `j`'s group. The grouped fit `g` is linear in `x`
for a fixed cut; for a cut chosen from `x`, this is the form whose expectation splits into
signal, Efron's optimism `Σⱼ wⱼ E[gⱼεⱼ]` and the price of the overall mean
(`integral_cutGain`). -/
theorem cutGain_eq_sum_mul (w x : J → ℝ) (hw : ∀ j, 0 < w j) (s : J → Prop) [DecidablePred s] :
    cutGain w x s = ∑ j, w j * groupMean w x s j * (x j - wmean w x) := by
  rw [cutGain_eq w x hw, ← Finset.sum_filter_add_sum_filter_not univ s]
  set m := wmean w x
  have hA : ∑ j ∈ univ.filter s, w j * groupMean w x s j * (x j - m)
      = setMean w x (univ.filter s) * ∑ j ∈ univ.filter s, w j * (x j - m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [groupMean, ite_eq_left (Finset.mem_filter.1 hj).2]; ring
  have hB : ∑ j ∈ univ.filter (fun k => ¬ s k), w j * groupMean w x s j * (x j - m)
      = setMean w x (univ.filter fun k => ¬ s k)
        * ∑ j ∈ univ.filter (fun k => ¬ s k), w j * (x j - m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by
      rw [groupMean, ite_eq_right (Finset.mem_filter.1 hj).2]; ring
  have hsum := sum_mul_sub_wmean w x hw
  rw [← Finset.sum_filter_add_sum_filter_not univ s] at hsum
  rw [hA, hB, setMean_mul_sum w x hw, setMean_mul_sum w x hw]
  linear_combination (-m) * hsum

/-- The algebra behind the floor: for group volumes `a, b ≥ 0` with `a + b > 0`, and a group sum
`S` that vanishes when its group is empty, `(2S)²/(a + b) ≤ S²/a + S²/b`. -/
theorem sq_two_mul_div_le (a b S : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (ha0 : a = 0 → S = 0) (hb0 : b = 0 → S = 0) :
    (2 * S) ^ 2 / (a + b) ≤ S ^ 2 / a + S ^ 2 / b := by
  rcases ha.eq_or_lt with ha' | ha'
  · rw [ha0 ha'.symm]; simp
  rcases hb.eq_or_lt with hb' | hb'
  · rw [hb0 hb'.symm]; simp
  rw [div_add_div _ _ ha'.ne' hb'.ne', div_le_div_iff₀ hab (mul_pos ha' hb')]
  nlinarith [sq_nonneg (a - b), sq_nonneg S, mul_nonneg (sq_nonneg S) (sq_nonneg (a - b))]

/-- **The floor of a data-chosen cut** (pathwise, every data set): cutting at the weighted mean
gains at least `(Σⱼ wⱼ|xⱼ - x̄|)² / W`. So the best cut of the sorted estimates, which is at
least as good, explains at least the squared ratio of mean absolute deviation to standard
deviation of the spread, whatever the levels. -/
theorem sq_sum_abs_le_cutGain (w x : J → ℝ) (hw : ∀ j, 0 < w j) [Nonempty J] :
    (∑ j, w j * |x j - wmean w x|) ^ 2 / ∑ j, w j
      ≤ cutGain w x (fun j => wmean w x < x j) := by
  classical
  set m := wmean w x with hm
  set A := univ.filter (fun j => m < x j)
  set B := univ.filter (fun j => ¬ m < x j)
  have hW : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hw j) univ_nonempty
  rw [cutGain_eq w x hw]
  set SA := ∑ j ∈ A, w j * (x j - m)
  set SB := ∑ j ∈ B, w j * (x j - m)
  -- the two group sums cancel
  have hsum : SA + SB = 0 := by
    have : SA + SB = ∑ j, w j * (x j - m) :=
      Finset.sum_filter_add_sum_filter_not univ (fun j => m < x j) _
    rw [this]
    have h2 : ∑ j, w j * (x j - m) = (∑ j, w j * x j) - m * ∑ j, w j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2, hm, wmean]
    field_simp
    ring
  -- the absolute deviations add up to `SA - SB`
  have habs : ∑ j, w j * |x j - m| = SA - SB := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => m < x j), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by
        rw [abs_of_pos (sub_pos.2 (Finset.mem_filter.1 hj).2)]
    · exact Finset.sum_congr rfl fun j hj => by
        rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 (Finset.mem_filter.1 hj).2))]; ring
  have hSB : SB = -SA := by linarith
  have hWAB : ∑ j ∈ A, w j + ∑ j ∈ B, w j = ∑ j, w j :=
    Finset.sum_filter_add_sum_filter_not univ _ _
  have hA0 : ∑ j ∈ A, w j = 0 → SA = 0 := by
    intro h
    have : A = ∅ := by
      by_contra hne
      exact (Finset.sum_pos (fun j _ => hw j) (Finset.ne_empty_iff_nonempty.1 hne)).ne' h
    simp [SA, this]
  have hB0 : ∑ j ∈ B, w j = 0 → SA = 0 := by
    intro h
    have : B = ∅ := by
      by_contra hne
      exact (Finset.sum_pos (fun j _ => hw j) (Finset.ne_empty_iff_nonempty.1 hne)).ne' h
    have : SB = 0 := by simp [SB, this]
    linarith
  rw [habs, hSB, neg_sq, ← hWAB, show SA - -SA = 2 * SA by ring]
  exact sq_two_mul_div_le _ _ SA (Finset.sum_nonneg fun j _ => (hw j).le)
    (Finset.sum_nonneg fun j _ => (hw j).le) (hWAB ▸ hW) hA0 hB0

/-- **The floor in expectation** (any joint law, correlations allowed): if the chosen cut's gain
`G` is at least that of the cut at the weighted mean (as for the best cut of the sorted
estimates), then `E G ≥ (Σⱼ wⱼ E|xⱼ - x̄|)² / W`. -/
theorem sq_sum_integral_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Nonempty J] (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (x : J → Ω → ℝ) (hx : ∀ j, MemLp (x j) 2 P) (G : Ω → ℝ) (hG : Integrable G P)
    (hGe : ∀ ω, cutGain w (fun j => x j ω) (fun j => wmean w (fun k => x k ω) < x j ω) ≤ G ω) :
    (∑ j, w j * P[fun ω => |x j ω - wmean w (fun k => x k ω)|]) ^ 2 / ∑ j, w j ≤ P[G] := by
  have hW : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hw j) univ_nonempty
  set Y : Ω → ℝ := fun ω => ∑ j, w j * |x j ω - wmean w (fun k => x k ω)| with hY
  have hmean : MemLp (fun ω => wmean w (fun k => x k ω)) 2 P := by
    have : (fun ω => wmean w (fun k => x k ω))
        = fun ω => (∑ j, w j * x j ω) * (∑ j, w j)⁻¹ := by
      funext ω; rw [wmean, div_eq_mul_inv]
    rw [this]
    exact (memLp_finsetSum univ fun j _ => (hx j).const_mul (w j)).mul_const _
  have hdev : ∀ j, MemLp (fun ω => |x j ω - wmean w (fun k => x k ω)|) 2 P :=
    fun j => ((hx j).sub hmean).abs
  have hYL : MemLp Y 2 P := memLp_finsetSum univ fun j _ => (hdev j).const_mul (w j)
  have hEY : P[Y] = ∑ j, w j * P[fun ω => |x j ω - wmean w (fun k => x k ω)|] := by
    rw [hY, integral_finsetSum univ fun j _ => ((hdev j).integrable one_le_two).const_mul (w j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [← hEY]
  have hjensen : P[Y] ^ 2 ≤ P[fun ω => Y ω ^ 2] := by
    have := variance_nonneg Y P
    rw [variance_eq_sub hYL] at this
    simpa [Pi.pow_apply] using this
  have hpt : ∀ ω, Y ω ^ 2 / ∑ j, w j ≤ G ω := fun ω =>
    (sq_sum_abs_le_cutGain w (fun j => x j ω) hw).trans (hGe ω)
  calc P[Y] ^ 2 / ∑ j, w j ≤ P[fun ω => Y ω ^ 2] / ∑ j, w j :=
        div_le_div_of_nonneg_right hjensen hW.le
    _ = P[fun ω => Y ω ^ 2 / ∑ j, w j] := (integral_div _ _).symm
    _ ≤ P[G] := integral_mono (hYL.integrable_sq.div_const _) hG hpt

section Null

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Adding independent noise of mean `0` never lowers the mean absolute value:
`E|X + Y| ≥ E|X|` (Jensen in `Y` for each value of `X`). -/
theorem integral_abs_le_integral_abs_add {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hind : IndepFun X Y P) (hm : P[Y] = 0) :
    P[fun ω => |X ω|] ≤ P[fun ω => |X ω + Y ω|] := by
  have hXm := hX.aemeasurable
  have hYm := hY.aemeasurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hXm hYm).1 hind
  have hpair : AEMeasurable (fun ω => (X ω, Y ω)) P := hXm.prodMk hYm
  have hcont : Continuous fun p : ℝ × ℝ => |p.1 + p.2| := by fun_prop
  -- `E|X + Y|` as an iterated integral over the product of the two laws
  have hint : Integrable (fun p : ℝ × ℝ => |p.1 + p.2|) ((P.map X).prod (P.map Y)) := by
    rw [← hmap, integrable_map_measure hcont.aestronglyMeasurable hpair]
    exact (hX.add hY).abs
  have hL : P[fun ω => |X ω + Y ω|]
      = ∫ x, ∫ y, |x + y| ∂(P.map Y) ∂(P.map X) := by
    rw [← integral_prod _ hint, ← hmap,
      integral_map hpair hcont.aestronglyMeasurable]
  have hR : P[fun ω => |X ω|] = ∫ x, |x| ∂(P.map X) :=
    (integral_map hXm (continuous_abs.aestronglyMeasurable)).symm
  rw [hL, hR]
  have hYint : Integrable (fun y : ℝ => y) (P.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hYm).2 hY
  have hY0 : ∫ y, y ∂(P.map Y) = 0 := (integral_map hYm aestronglyMeasurable_id).trans hm
  refine integral_mono ?_ hint.integral_prod_left fun x => ?_
  · rw [integrable_map_measure continuous_abs.aestronglyMeasurable hXm]; exact hX.abs
  · have hxy : Integrable (fun y => x + y) (P.map Y) := (integrable_const x).add hYint
    calc |x| = |∫ y, (x + y) ∂(P.map Y)| := by
          rw [integral_add (integrable_const x) hYint, hY0]; simp
      _ ≤ ∫ y, |x + y| ∂(P.map Y) := abs_integral_le_integral_abs

/-- **With no groups the floor grows with the number of cohorts**: for independent noises `εⱼ` of
mean `0` (any law), the deviation from the weighted mean keeps at least the share `1 - wⱼ/W` of
`E|εⱼ|`: `E|εⱼ - ε̄| ≥ (1 - wⱼ/W)·E|εⱼ|`. With `sq_sum_integral_abs_le`, a cut chosen to fit pure
noise gains in mean at least `(Σⱼ wⱼ(1 - wⱼ/W)E|εⱼ|)² / W`; for `n` equal volumes and noise
variance `σ²` each, `(n - 1)²/n · (E|ε|)²`, i.e. `(2/π)(n - 1)²/n · σ²` under normal noise, against
`σ²` for a cut fixed in advance. -/
theorem integral_abs_sub_wmean_ge [Nonempty J] [DecidableEq J] (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (ε : J → Ω → ℝ) (hind : iIndepFun ε P) (hmeas : ∀ j, Measurable (ε j))
    (hint : ∀ j, Integrable (ε j) P) (hm : ∀ j, P[ε j] = 0) (j : J) :
    (1 - w j / ∑ k, w k) * P[fun ω => |ε j ω|]
      ≤ P[fun ω => |ε j ω - wmean w (fun k => ε k ω)|] := by
  set W := ∑ k, w k with hWdef
  have hW : 0 < W := Finset.sum_pos (fun k _ => hw k) univ_nonempty
  have hwW : w j ≤ W := Finset.single_le_sum (fun k _ => (hw k).le) (Finset.mem_univ j)
  have hc : 0 ≤ 1 - w j / W := by rw [sub_nonneg, div_le_one hW]; exact hwW
  set s := univ.erase j
  set R : Ω → ℝ := ∑ k ∈ s, fun ω => w k * ε k ω with hR
  have hRapp : ∀ ω, R ω = ∑ k ∈ s, w k * ε k ω := fun ω => by simp [hR, Finset.sum_apply]
  -- `ε_j - ε̄ = (1 - w_j/W) ε_j + (-R/W)`
  have hsplit : ∀ ω, ε j ω - wmean w (fun k => ε k ω)
      = (1 - w j / W) * ε j ω + (-(R ω) / W) := by
    intro ω
    have : ∑ k, w k * ε k ω = w j * ε j ω + R ω := by
      rw [hRapp, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    rw [wmean, ← hWdef, this]
    field_simp
    ring
  have hindR : IndepFun R (fun ω => w j * ε j ω) P := by
    have h := (hind.comp (fun k x => w k * x) fun k => measurable_const.mul measurable_id)
    exact h.indepFun_finsetSum_of_notMem (fun k => (measurable_const.mul (hmeas k)))
      (Finset.notMem_erase j univ)
  have hindXY : IndepFun (fun ω => (1 - w j / W) * ε j ω) (fun ω => -(R ω) / W) P := by
    have h0 : IndepFun (fun ω => ε j ω) R P := by
      have h1 := hindR.symm
      -- `ε_j` is `w_j⁻¹ * (w_j * ε_j)`
      have h2 := h1.comp (φ := fun x => (w j)⁻¹ * x) (ψ := id)
        (measurable_const.mul measurable_id) measurable_id
      have : (fun ω => ε j ω) = (fun x => (w j)⁻¹ * x) ∘ (fun ω => w j * ε j ω) := by
        funext ω; simp [(hw j).ne']
      rw [this]; exact h2
    exact h0.comp (φ := fun x => (1 - w j / W) * x) (ψ := fun r => -r / W)
      (measurable_const.mul measurable_id) (measurable_id.neg.div_const W)
  have hRfun : R = fun ω => ∑ k ∈ s, w k * ε k ω := funext hRapp
  have hRint : Integrable R P := by
    rw [hRfun]; exact integrable_finsetSum s fun k _ => (hint k).const_mul (w k)
  have hRm : P[fun ω => -(R ω) / W] = 0 := by
    rw [integral_div, integral_neg, hRfun, integral_finsetSum s fun k _ => (hint k).const_mul (w k)]
    simp [integral_const_mul, hm]
  have key := integral_abs_le_integral_abs_add ((hint j).const_mul (1 - w j / W))
    (hRint.neg.div_const W) hindXY hRm
  simp_rw [hsplit]
  calc (1 - w j / W) * P[fun ω => |ε j ω|]
      = P[fun ω => (1 - w j / W) * |ε j ω|] := (integral_const_mul _ _).symm
    _ = P[fun ω => |(1 - w j / W) * ε j ω|] := by
        congr 1; funext ω; simp only [abs_mul, abs_of_nonneg hc]
    _ ≤ _ := key

/-- **A cut chosen on pure noise** (any law, independent noises of mean `0`): if the chosen cut's
gain `G` is at least that of the cut at the weighted mean, then
`E G ≥ (Σⱼ wⱼ(1 - wⱼ/W)E|εⱼ|)² / W`; for `n` equal volumes, `((n - 1)²/n)(E|ε|)²`, against one
noise unit for a cut fixed in advance. -/
theorem integral_cutGain_null_ge [Nonempty J] [DecidableEq J] (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (ε : J → Ω → ℝ) (hind : iIndepFun ε P) (hmeas : ∀ j, Measurable (ε j))
    (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0) (G : Ω → ℝ) (hG : Integrable G P)
    (hGe : ∀ ω, cutGain w (fun j => ε j ω) (fun j => wmean w (fun k => ε k ω) < ε j ω) ≤ G ω) :
    (∑ j, w j * ((1 - w j / ∑ k, w k) * P[fun ω => |ε j ω|])) ^ 2 / ∑ k, w k ≤ P[G] := by
  have hW : 0 < ∑ k, w k := Finset.sum_pos (fun k _ => hw k) univ_nonempty
  have hc : ∀ j, 0 ≤ 1 - w j / ∑ k, w k := fun j => by
    rw [sub_nonneg, div_le_one hW]
    exact Finset.single_le_sum (fun k _ => (hw k).le) (Finset.mem_univ j)
  refine le_trans ?_ (sq_sum_integral_abs_le w hw ε hε G hG hGe)
  refine div_le_div_of_nonneg_right ?_ hW.le
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le
    (mul_nonneg (hc j) (integral_nonneg fun _ => abs_nonneg _))) ?_ 2
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (integral_abs_sub_wmean_ge w hw ε hind hmeas (fun k => (hε k).integrable one_le_two) hm j)
    (hw j).le

end Null

omit [Fintype J] in
/-- A group mean with positive weights is at most the sum of the absolute values:
`|ḡ_A| ≤ Σₖ |xₖ|`. -/
theorem abs_setMean_le [Fintype J] (w x : J → ℝ) (hw : ∀ j, 0 < w j) (A : Finset J) :
    |setMean w x A| ≤ ∑ k, |x k| := by
  have hS : 0 ≤ ∑ k, |x k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa [setMean] using hS
  have hWA : 0 < ∑ j ∈ A, w j := Finset.sum_pos (fun j _ => hw j) hA
  rw [setMean, abs_div, abs_of_pos hWA, div_le_iff₀ hWA, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_pos (hw j), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k => |x k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j))
    (hw j).le

/-- A group's mean is a weighted mean, so the fit preserves the total: `Σⱼ wⱼgⱼ = Σⱼ wⱼxⱼ`. -/
theorem sum_mul_groupMean (w x : J → ℝ) (hw : ∀ j, 0 < w j) (s : J → Prop) [DecidablePred s] :
    ∑ j, w j * groupMean w x s j = ∑ j, w j * x j := by
  have key : ∀ A : Finset J, setMean w x A * ∑ j ∈ A, w j = ∑ j ∈ A, w j * x j := fun A => by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    have hWA : 0 < ∑ j ∈ A, w j := Finset.sum_pos (fun j _ => hw j) hA
    rw [setMean]; field_simp
  rw [← Finset.sum_filter_add_sum_filter_not univ s,
    ← Finset.sum_filter_add_sum_filter_not univ s (fun j => w j * x j), ← key, ← key,
    Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j hj => ?_
  · rw [groupMean, ite_eq_left (Finset.mem_filter.1 hj).2]; ring
  · rw [groupMean, ite_eq_right (Finset.mem_filter.1 hj).2]; ring

/-- The gain of a cut on `x = μ + e`, split into signal, fit-noise covariance and the price of the
overall mean (pathwise): `cutGain = Σⱼ wⱼ(gⱼ - x̄)(μⱼ - μ̄) + Σⱼ wⱼgⱼeⱼ - x̄·Σⱼ wⱼeⱼ`. -/
theorem cutGain_add_eq (w μ e : J → ℝ) (hw : ∀ j, 0 < w j) (s : J → Prop) [DecidablePred s] :
    cutGain w (fun j => μ j + e j) s
      = ∑ j, w j * (groupMean w (fun k => μ k + e k) s j - wmean w (fun k => μ k + e k))
          * (μ j - wmean w μ)
        + ∑ j, w j * (groupMean w (fun k => μ k + e k) s j * e j)
        - wmean w (fun k => μ k + e k) * ∑ j, w j * e j := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · rw [cutGain_eq_sum_mul _ _ hw]; simp
  have hW : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hw j) univ_nonempty
  set x : J → ℝ := fun k => μ k + e k
  set g := groupMean w x s
  have hxbar : wmean w x = wmean w μ + wmean w e := by
    simp only [wmean, x, mul_add, Finset.sum_add_distrib, add_div]
  have hebar : wmean w e * ∑ j, w j = ∑ j, w j * e j := by rw [wmean]; field_simp
  have hxW : wmean w x * ∑ j, w j = ∑ j, w j * x j := by rw [wmean]; field_simp
  have hg := sum_mul_groupMean w x hw s
  have hμ := sum_mul_sub_wmean w μ hw
  rw [cutGain_eq_sum_mul w x hw]
  have h : ∀ j, w j * g j * (x j - wmean w x)
      = w j * (g j - wmean w x) * (μ j - wmean w μ) + w j * (g j * e j)
        - wmean w x * (w j * e j)
        + (wmean w x * (w j * (μ j - wmean w μ)) - wmean w e * (w j * g j)
          + wmean w x * (w j * e j)) := fun j => by
    simp only [x] at hxbar ⊢; rw [hxbar]; ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hμ, hg, ← hxW, ← hebar]
  ring

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype J] in
/-- A group mean over a measurably chosen group is measurable. -/
theorem measurable_setMean_filter [Fintype J] (w : J → ℝ) {x : J → Ω → ℝ}
    (hx : ∀ k, Measurable (x k)) (p : Ω → J → Prop) [∀ ω, DecidablePred (p ω)]
    (hp : ∀ k, MeasurableSet {ω | p ω k}) :
    Measurable fun ω => setMean w (fun k => x k ω) (univ.filter (p ω)) := by
  simp only [setMean, Finset.sum_filter]
  refine Measurable.div (Finset.measurable_sum _ fun k _ => ?_)
    (Finset.measurable_sum _ fun k _ => ?_)
  · exact Measurable.ite (hp k) (measurable_const.mul (hx k)) measurable_const
  · exact Measurable.ite (hp k) measurable_const measurable_const

omit [IsProbabilityMeasure P] in
/-- A group mean over a measurably chosen group is in `L²` when the data are: it is bounded by
`Σₖ |xₖ|` (`abs_setMean_le`). -/
theorem memLp_groupMean (w : J → ℝ) (hw : ∀ j, 0 < w j) {x : J → Ω → ℝ}
    (hxm : ∀ k, Measurable (x k)) (hxL : ∀ k, MemLp (x k) 2 P)
    (s : Ω → J → Prop) [∀ ω, DecidablePred (s ω)] (hs : ∀ j, MeasurableSet {ω | s ω j}) (j : J) :
    MemLp (fun ω => groupMean w (fun k => x k ω) (s ω) j) 2 P := by
  have hgm : Measurable fun ω => groupMean w (fun k => x k ω) (s ω) j := by
    simp only [groupMean]
    exact Measurable.ite (hs j) (measurable_setMean_filter w hxm s hs)
      (measurable_setMean_filter w hxm (fun ω k => ¬ s ω k) fun k => (hs k).compl)
  have hSL : MemLp (fun ω => ∑ k, |x k ω|) 2 P := memLp_finsetSum univ fun k _ => (hxL k).abs
  exact hSL.of_le hgm.aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (a := ∑ k, |x k ω|) (Finset.sum_nonneg fun k _ => abs_nonneg _)]
      simp only [groupMean]
      split_ifs <;> exact abs_setMean_le w _ hw _)

omit [IsProbabilityMeasure P] in
/-- The weighted mean of data in `L²` is in `L²`. -/
theorem memLp_wmean (w : J → ℝ) {x : J → Ω → ℝ} (hxL : ∀ k, MemLp (x k) 2 P) :
    MemLp (fun ω => wmean w (fun k => x k ω)) 2 P := by
  have : (fun ω => wmean w (fun k => x k ω)) = fun ω => (∑ j, w j * x j ω) * (∑ j, w j)⁻¹ := by
    funext ω; simp only [wmean, div_eq_mul_inv]
  rw [this]
  exact (memLp_finsetSum univ fun j _ => (hxL j).const_mul (w j)).mul_const _

omit [IsProbabilityMeasure P] in
/-- The gain of a measurably chosen cut on data in `L²` is integrable
(`cutGain = Σⱼ wⱼgⱼ(xⱼ - x̄)`, a sum of products of `L²` functions). -/
theorem integrable_cutGain (w : J → ℝ) (hw : ∀ j, 0 < w j) {x : J → Ω → ℝ}
    (hxm : ∀ k, Measurable (x k)) (hxL : ∀ k, MemLp (x k) 2 P)
    (s : Ω → J → Prop) [∀ ω, DecidablePred (s ω)] (hs : ∀ j, MeasurableSet {ω | s ω j}) :
    Integrable (fun ω => cutGain w (fun k => x k ω) (s ω)) P := by
  simp_rw [cutGain_eq_sum_mul w _ hw, mul_assoc]
  exact integrable_finsetSum _ fun j _ =>
    ((memLp_groupMean w hw hxm hxL s hs j).integrable_mul
      ((hxL j).sub (memLp_wmean w hxL))).const_mul (w j)

/-- **The mean gain of a data-chosen cut** (distribution-free, Finding 101): for `x = μ + ε`,
levels `μ` fixed, independent noises of mean `0` and finite variance, and any cut `s(ω)` chosen
measurably (from `x` or otherwise),
`E cutGain = E Σⱼ wⱼ(gⱼ - x̄)(μⱼ - μ̄) + Σⱼ wⱼ E[gⱼεⱼ] - Σⱼ wⱼ² Var εⱼ / W`:
the signal between the groups, plus the grouped fit's optimism (Efron's covariance penalty,
`σ²·df` for `Var εⱼ = σ²/wⱼ`), minus the price of fitting the overall mean
(`E[x̄ Σⱼ wⱼεⱼ]`). For a cut fixed in advance the optimism is `2σ²`, the classical
`E B = signal + σ²`. -/
theorem integral_cutGain [Nonempty J] (w : J → ℝ) (hw : ∀ j, 0 < w j) (μ : J → ℝ)
    (ε : J → Ω → ℝ) (hind : iIndepFun ε P) (hmeas : ∀ j, Measurable (ε j))
    (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0)
    (s : Ω → J → Prop) [∀ ω, DecidablePred (s ω)] (hs : ∀ j, MeasurableSet {ω | s ω j}) :
    P[fun ω => cutGain w (fun j => μ j + ε j ω) (s ω)]
      = P[fun ω => ∑ j, w j * (groupMean w (fun k => μ k + ε k ω) (s ω) j
            - wmean w (fun k => μ k + ε k ω)) * (μ j - wmean w μ)]
        + ∑ j, w j * P[fun ω => groupMean w (fun k => μ k + ε k ω) (s ω) j * ε j ω]
        - (∑ j, w j ^ 2 * Var[ε j; P]) / ∑ j, w j := by
  have hW : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hw j) univ_nonempty
  set x : J → Ω → ℝ := fun k ω => μ k + ε k ω with hxdef
  have hxm : ∀ k, Measurable (x k) := fun k => measurable_const.add (hmeas k)
  have hxL : ∀ k, MemLp (x k) 2 P := fun k => (memLp_const (μ k)).add (hε k)
  set g : J → Ω → ℝ := fun j ω => groupMean w (fun k => x k ω) (s ω) j with hgdef
  set xb : Ω → ℝ := fun ω => wmean w (fun k => x k ω) with hxbdef
  set E : Ω → ℝ := fun ω => ∑ j, w j * ε j ω with hEdef
  -- the group means are measurable and in `L²`
  have hgL : ∀ j, MemLp (g j) 2 P := memLp_groupMean w hw hxm hxL s hs
  have hxbL : MemLp xb 2 P := memLp_wmean w hxL
  have hEL : MemLp E 2 P := memLp_finsetSum univ fun j _ => (hε j).const_mul (w j)
  -- pathwise split
  have hpt : (fun ω => cutGain w (fun j => μ j + ε j ω) (s ω))
      = fun ω => ∑ j, w j * (g j ω - xb ω) * (μ j - wmean w μ)
          + ∑ j, w j * (g j ω * ε j ω) - xb ω * E ω := by
    funext ω; exact cutGain_add_eq w μ (fun j => ε j ω) hw (s ω)
  have i1 : Integrable (fun ω => ∑ j, w j * (g j ω - xb ω) * (μ j - wmean w μ)) P :=
    integrable_finsetSum _ fun j _ =>
      ((((hgL j).sub hxbL).integrable one_le_two).const_mul (w j)).mul_const _
  have i2 : ∀ j, Integrable (fun ω => g j ω * ε j ω) P := fun j => (hgL j).integrable_mul (hε j)
  have i2' : Integrable (fun ω => ∑ j, w j * (g j ω * ε j ω)) P :=
    integrable_finsetSum _ fun j _ => (i2 j).const_mul (w j)
  have i3 : Integrable (fun ω => xb ω * E ω) P := hxbL.integrable_mul hEL
  have i12 : Integrable (fun ω => ∑ j, w j * (g j ω - xb ω) * (μ j - wmean w μ)
      + ∑ j, w j * (g j ω * ε j ω)) P := i1.add i2'
  rw [hpt, integral_sub i12 i3, integral_add i1 i2',
    integral_finsetSum _ fun j _ => (i2 j).const_mul (w j)]
  simp only [integral_const_mul]
  congr 1
  -- the price of the overall mean: `E[x̄·Σ wε] = E[(Σ wε)²]/W = Σ w² Var ε / W`
  have hEm : P[E] = 0 := by
    rw [hEdef, integral_finsetSum _ fun j _ => ((hε j).integrable one_le_two).const_mul (w j)]
    simp [integral_const_mul, hm]
  have hxbE : (fun ω => xb ω * E ω)
      = fun ω => wmean w μ * E ω + E ω ^ 2 / ∑ j, w j := by
    funext ω
    simp only [hxbdef, hEdef, hxdef, wmean, mul_add, Finset.sum_add_distrib]
    field_simp
  have hVar : Var[E; P] = ∑ j, w j ^ 2 * Var[ε j; P] := by
    have hfun : E = ∑ j, fun ω => w j * ε j ω := by
      funext ω; simp [hEdef, Finset.sum_apply]
    rw [hfun, IndepFun.variance_sum (fun j _ => (hε j).const_mul (w j))]
    · exact Finset.sum_congr rfl fun j _ => variance_const_mul _ _ _
    · intro j _ k _ hjk
      exact (hind.indepFun hjk).comp (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)
  rw [hxbE, integral_add ((hEL.integrable one_le_two).const_mul _)
      (hEL.integrable_sq.div_const _), integral_const_mul, hEm, integral_div,
    ← variance_of_integral_eq_zero hEL.aestronglyMeasurable.aemeasurable hEm, hVar]
  ring

/-- **Finding 101's identity** (noise variance `σ²/wⱼ`): the price of the overall mean is one
noise unit, `E cutGain = E Σⱼ wⱼ(gⱼ - x̄)(μⱼ - μ̄) + Σⱼ wⱼ E[gⱼεⱼ] - σ²`. With
`df = Σⱼ wⱼ E[gⱼεⱼ]/σ²` (Efron's degrees of freedom of the grouped fit), the gain's mean is the
signal plus `σ²(df - 1)`. -/
theorem integral_cutGain_of_variance [Nonempty J] (w : J → ℝ) (hw : ∀ j, 0 < w j) (μ : J → ℝ)
    (ε : J → Ω → ℝ) (hind : iIndepFun ε P) (hmeas : ∀ j, Measurable (ε j))
    (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0) (σ2 : ℝ)
    (hvar : ∀ j, Var[ε j; P] = σ2 / w j)
    (s : Ω → J → Prop) [∀ ω, DecidablePred (s ω)] (hs : ∀ j, MeasurableSet {ω | s ω j}) :
    P[fun ω => cutGain w (fun j => μ j + ε j ω) (s ω)]
      = P[fun ω => ∑ j, w j * (groupMean w (fun k => μ k + ε k ω) (s ω) j
            - wmean w (fun k => μ k + ε k ω)) * (μ j - wmean w μ)]
        + ∑ j, w j * P[fun ω => groupMean w (fun k => μ k + ε k ω) (s ω) j * ε j ω]
        - σ2 := by
  have hW : 0 < ∑ j, w j := Finset.sum_pos (fun j _ => hw j) univ_nonempty
  rw [integral_cutGain w hw μ ε hind hmeas hε hm s hs]
  congr 1
  have : ∑ j, w j ^ 2 * Var[ε j; P] = σ2 * ∑ j, w j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hvar]; field_simp [(hw j).ne']
  rw [this]; field_simp

/-- **Efron's degrees of freedom of the grouped fit** (Finding 101): `df = Σⱼ wⱼ E[gⱼεⱼ] / σ²`,
`gⱼ` the mean of `j`'s group in the data `x = μ + ε`, the groups chosen by `s(ω)`. It is `2` for
a cut fixed in advance and about `(2/π)(n - 1)` for the best cut at the null (Finding 99). Here it
is a number computed from the law of `ε` (known `df`), not estimated from the data. -/
noncomputable def cutDf (P : Measure Ω) (w μ : J → ℝ) (ε : J → Ω → ℝ) (s : Ω → J → Prop)
    [∀ ω, DecidablePred (s ω)] (σ2 : ℝ) : ℝ :=
  (∑ j, w j * P[fun ω => groupMean w (fun k => μ k + ε k ω) (s ω) j * ε j ω]) / σ2

/-- **The selection-adjusted group credibility** (Finding 101, rule hierD without the cut at `0`):
`Ẑ_G = 1 - σ²(df - 1)/B*`, ANOVA's `1` replaced by `df - 1`. -/
noncomputable def adjGroupCred (σ2 df B : ℝ) : ℝ := 1 - σ2 * (df - 1) / B

/-- `Ẑ_G·B*` is the adjusted between sum of squares `B* - σ²(df - 1)` whenever `B* ≠ 0`. -/
theorem adjGroupCred_mul (σ2 df B : ℝ) (hB : B ≠ 0) :
    adjGroupCred σ2 df B * B = B - σ2 * (df - 1) := by
  rw [adjGroupCred]; field_simp

/-- **The selection-adjusted between sum of squares is unbiased** (distribution-free, Finding 101):
for `x = μ + ε`, levels `μ` fixed, independent noises of mean `0` and variance `σ²/wⱼ` (any
law), and any measurably chosen cut, with `df` its known degrees of freedom (`cutDf`),
`E[B* - σ²(df - 1)] = E Σⱼ wⱼ(gⱼ - x̄)(μⱼ - μ̄)`: subtracting `σ²(df - 1)` instead of ANOVA's
`σ²` removes the winner's curse of the search exactly. This is what makes
`Ẑ_G = 1 - σ²(df - 1)/B*` (`adjGroupCred`) the group credibility's moment estimator:
`Ẑ_G·B*` is this statistic whenever `B* ≠ 0` (`adjGroupCred_mul`). `Ẑ_G` itself, a ratio, and
its truncation at `0` are not unbiased; their bias depends on the noise law (Finding 101). -/
theorem integral_cutGain_sub_df [Nonempty J] (w : J → ℝ) (hw : ∀ j, 0 < w j) (μ : J → ℝ)
    (ε : J → Ω → ℝ) (hind : iIndepFun ε P) (hmeas : ∀ j, Measurable (ε j))
    (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0) (σ2 : ℝ) (hσ : σ2 ≠ 0)
    (hvar : ∀ j, Var[ε j; P] = σ2 / w j)
    (s : Ω → J → Prop) [∀ ω, DecidablePred (s ω)] (hs : ∀ j, MeasurableSet {ω | s ω j}) :
    P[fun ω => cutGain w (fun j => μ j + ε j ω) (s ω) - σ2 * (cutDf P w μ ε s σ2 - 1)]
      = P[fun ω => ∑ j, w j * (groupMean w (fun k => μ k + ε k ω) (s ω) j
            - wmean w (fun k => μ k + ε k ω)) * (μ j - wmean w μ)] := by
  have hint := integrable_cutGain (P := P) w hw (x := fun k ω => μ k + ε k ω)
    (fun k => measurable_const.add (hmeas k)) (fun k => (memLp_const (μ k)).add (hε k)) s hs
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_cutGain_of_variance w hw μ ε hind hmeas hε hm σ2 hvar s hs, cutDf]
  field_simp
  ring

/-- **Jensen for a reciprocal** (pathwise algebra plus the tangent line of `b ↦ 1/b`): for `B > 0`
a.s., integrable together with `1/B`, and `c ≥ 0`, `E[1 - c/B] ≤ 1 - c/E B`. -/
theorem integral_one_sub_div_le {B : Ω → ℝ} (hB : ∀ᵐ ω ∂P, 0 < B ω) (hBi : Integrable B P)
    (hinv : Integrable (fun ω => (B ω)⁻¹) P) {c : ℝ} (hc : 0 ≤ c) :
    P[fun ω => 1 - c / B ω] ≤ 1 - c / P[B] := by
  have hfun : (fun ω => 1 - c / B ω) = fun ω => 1 - c * (B ω)⁻¹ := by
    funext ω; rw [div_eq_mul_inv]
  rw [hfun, integral_sub (integrable_const _) (hinv.const_mul c), integral_const, probReal_univ,
    one_smul, integral_const_mul]
  have hinvnn : 0 ≤ P[fun ω => (B ω)⁻¹] :=
    integral_nonneg_of_ae (hB.mono fun ω h => (inv_pos.2 h).le)
  rcases le_or_gt P[B] 0 with hm | hm
  · have : c / P[B] ≤ 0 := div_nonpos_of_nonneg_of_nonpos hc hm
    nlinarith [mul_nonneg hc hinvnn]
  -- tangent line at `m = E B`: `1/b ≥ 2/m - b/m²`
  set m := P[B] with hmdef
  have htan : ∀ᵐ ω ∂P, 2 / m - B ω / m ^ 2 ≤ (B ω)⁻¹ := hB.mono fun ω hb => by
    have key : (B ω)⁻¹ - (2 / m - B ω / m ^ 2) = (B ω - m) ^ 2 / (B ω * m ^ 2) := by
      field_simp; ring
    have : 0 ≤ (B ω - m) ^ 2 / (B ω * m ^ 2) := by positivity
    linarith
  have hlow : P[fun ω => 2 / m - B ω / m ^ 2] ≤ P[fun ω => (B ω)⁻¹] :=
    integral_mono_ae ((integrable_const _).sub (hBi.div_const _)) hinv htan
  have hval : P[fun ω => 2 / m - B ω / m ^ 2] = 1 / m := by
    rw [integral_sub (integrable_const _) (hBi.div_const _), integral_const, probReal_univ,
      one_smul, integral_div, ← hmdef]
    field_simp; ring
  rw [hval] at hlow
  have : c / m ≤ c * P[fun ω => (B ω)⁻¹] := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlow hc
  linarith

/-- **The adjusted group credibility is biased downward** (distribution-free part of Finding 101,
item (i)): for a measurably chosen cut with known `df ≥ 1` (`cutDf`), `B* > 0` a.s. and `1/B*`
integrable, `E Ẑ_G ≤ 1 - σ²(df - 1)/E B* = S/(S + σ²(df - 1))`, `S` the mean between-group
signal (`integral_cutGain_sub_df`). Jensen on `1/B*`; its size depends on the law of `B*`.
Integrability of `1/B*` is a real condition: under normal noise and a cut fixed in advance it
fails and `E Ẑ_G = -∞` (`CutCurseNormal`). -/
theorem integral_adjGroupCred_le [Nonempty J] (w : J → ℝ) (hw : ∀ j, 0 < w j) (μ : J → ℝ)
    (ε : J → Ω → ℝ) (hind : iIndepFun ε P) (hmeas : ∀ j, Measurable (ε j))
    (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0) (σ2 : ℝ) (hσ : 0 < σ2)
    (hvar : ∀ j, Var[ε j; P] = σ2 / w j)
    (s : Ω → J → Prop) [∀ ω, DecidablePred (s ω)] (hs : ∀ j, MeasurableSet {ω | s ω j})
    (hdf : 1 ≤ cutDf P w μ ε s σ2)
    (hpos : ∀ᵐ ω ∂P, 0 < cutGain w (fun j => μ j + ε j ω) (s ω))
    (hinv : Integrable (fun ω => (cutGain w (fun j => μ j + ε j ω) (s ω))⁻¹) P) :
    P[fun ω => adjGroupCred σ2 (cutDf P w μ ε s σ2) (cutGain w (fun j => μ j + ε j ω) (s ω))]
      ≤ 1 - σ2 * (cutDf P w μ ε s σ2 - 1)
          / (P[fun ω => ∑ j, w j * (groupMean w (fun k => μ k + ε k ω) (s ω) j
              - wmean w (fun k => μ k + ε k ω)) * (μ j - wmean w μ)]
            + σ2 * (cutDf P w μ ε s σ2 - 1)) := by
  have hint := integrable_cutGain (P := P) w hw (x := fun k ω => μ k + ε k ω)
    (fun k => measurable_const.add (hmeas k)) (fun k => (memLp_const (μ k)).add (hε k)) s hs
  have hmean := integral_cutGain_sub_df w hw μ ε hind hmeas hε hm σ2 hσ.ne' hvar s hs
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul] at hmean
  have hEB : P[fun ω => cutGain w (fun j => μ j + ε j ω) (s ω)]
      = P[fun ω => ∑ j, w j * (groupMean w (fun k => μ k + ε k ω) (s ω) j
          - wmean w (fun k => μ k + ε k ω)) * (μ j - wmean w μ)]
        + σ2 * (cutDf P w μ ε s σ2 - 1) := by linarith
  rw [← hEB]
  exact integral_one_sub_div_le hpos hint hinv
    (mul_nonneg hσ.le (by linarith))

omit [Fintype J] in
/-- The optimism of one group mean: for a fixed group `G ∋ j` and independent noises of mean `0`,
`E[ḡ_G εⱼ] = wⱼ Var εⱼ / W_G`. -/
theorem integral_setMean_mul [Fintype J] (w : J → ℝ) (μ : J → ℝ) (ε : J → Ω → ℝ)
    (hind : iIndepFun ε P) (hmeas : ∀ j, Measurable (ε j)) (hε : ∀ j, MemLp (ε j) 2 P)
    (hm : ∀ j, P[ε j] = 0) (G : Finset J) {j : J} (hj : j ∈ G) :
    P[fun ω => setMean w (fun k => μ k + ε k ω) G * ε j ω]
      = w j * Var[ε j; P] / ∑ k ∈ G, w k := by
  classical
  have hint : ∀ k, Integrable (fun ω => w k * μ k * ε j ω + w k * (ε k ω * ε j ω)) P := fun k =>
    (((hε j).integrable one_le_two).const_mul _).add (((hε k).integrable_mul (hε j)).const_mul _)
  have hfun : (fun ω => setMean w (fun k => μ k + ε k ω) G * ε j ω)
      = fun ω => (∑ k ∈ G, (w k * μ k * ε j ω + w k * (ε k ω * ε j ω))) / ∑ k ∈ G, w k := by
    funext ω
    simp only [setMean, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ k ∈ G, P[fun ω => w k * μ k * ε j ω + w k * (ε k ω * ε j ω)]
      = if k = j then w j * Var[ε j; P] else 0 := fun k _ => by
    have i1 : Integrable (fun ω => w k * μ k * ε j ω) P :=
      ((hε j).integrable one_le_two).const_mul _
    have i2 : Integrable (fun ω => w k * (ε k ω * ε j ω)) P :=
      ((hε k).integrable_mul (hε j)).const_mul _
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, hm, mul_zero, zero_add]
    split_ifs with hkj
    · subst hkj
      rw [variance_of_integral_eq_zero (hmeas k).aemeasurable (hm k)]
      congr 1; exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])
    · rw [(hind.indepFun hkj).integral_fun_mul_eq_mul_integral (hmeas k).aestronglyMeasurable
        (hmeas j).aestronglyMeasurable, hm, zero_mul, mul_zero]
  rw [hfun, integral_div, integral_finsetSum _ fun k _ => hint k, Finset.sum_congr rfl hterm,
    Finset.sum_ite_eq' G j, ite_eq_left_iff.2 fun h => absurd hj h]

/-- **A cut fixed in advance has two degrees of freedom** (distribution-free, Finding 101): for
two nonempty groups, independent noises of mean `0` and variance `σ²/wⱼ`, `cutDf = 2`, so the
adjusted group credibility of a fixed cut is `1 - σ²/B*` (ANOVA's). -/
theorem cutDf_const (w : J → ℝ) (hw : ∀ j, 0 < w j) (μ : J → ℝ)
    (ε : J → Ω → ℝ) (hind : iIndepFun ε P) (hmeas : ∀ j, Measurable (ε j))
    (hε : ∀ j, MemLp (ε j) 2 P) (hm : ∀ j, P[ε j] = 0) (σ2 : ℝ) (hσ : σ2 ≠ 0)
    (hvar : ∀ j, Var[ε j; P] = σ2 / w j) (s : J → Prop) [DecidablePred s]
    (hA : ∃ j, s j) (hB : ∃ j, ¬ s j) :
    cutDf P w μ ε (fun _ => s) σ2 = 2 := by
  obtain ⟨jA, hjA⟩ := hA
  obtain ⟨jB, hjB⟩ := hB
  have hWA : 0 < ∑ k ∈ univ.filter s, w k :=
    Finset.sum_pos (fun j _ => hw j) ⟨jA, by simpa using hjA⟩
  have hWB : 0 < ∑ k ∈ univ.filter (fun k => ¬ s k), w k :=
    Finset.sum_pos (fun j _ => hw j) ⟨jB, by simpa using hjB⟩
  have hj : ∀ j, w j * P[fun ω => groupMean w (fun k => μ k + ε k ω) s j * ε j ω]
      = if s j then w j * σ2 / ∑ k ∈ univ.filter s, w k
        else w j * σ2 / ∑ k ∈ univ.filter (fun k => ¬ s k), w k := fun j => by
    by_cases hsj : s j
    · simp only [groupMean, hsj, ite_true]
      rw [integral_setMean_mul w μ ε hind hmeas hε hm _ (by simpa using hsj), hvar]
      field_simp [(hw j).ne']
    · simp only [groupMean, hsj, ite_false]
      rw [integral_setMean_mul w μ ε hind hmeas hε hm _ (by simpa using hsj), hvar]
      field_simp [(hw j).ne']
  rw [cutDf, Finset.sum_congr rfl fun j _ => hj j, Finset.sum_ite, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
  field_simp
  ring

end Mean

end CutCurse
end Credibility
