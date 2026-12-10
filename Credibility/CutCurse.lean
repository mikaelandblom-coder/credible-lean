import Credibility.CrossFit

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
      exact (Finset.sum_pos (fun j _ => hw j) (Finset.nonempty_iff_ne_empty.2 hne)).ne' h
    simp [SA, this]
  have hB0 : ∑ j ∈ B, w j = 0 → SA = 0 := by
    intro h
    have : B = ∅ := by
      by_contra hne
      exact (Finset.sum_pos (fun j _ => hw j) (Finset.nonempty_iff_ne_empty.2 hne)).ne' h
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

end CutCurse
end Credibility
