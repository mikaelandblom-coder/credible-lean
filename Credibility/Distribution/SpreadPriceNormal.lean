import Credibility.Selection.SpreadGuarantee
import Credibility.Distribution.ErrorEstimateNormal
import Credibility.HigherMoments.Cumulants
/-!
# The price of credibility with its own Fay–Herriot `τ̂²`, normal noise (Finding 165) [F]

Setting and notation of `Selection/SpreadGuarantee.lean`, but **under normal noise** `ε ~ N(0, V)`, `V = BBᵀ` known up to an independent `s`. The levels `μ` are any fixed numbers.
With `u = P(t̂)y`:

* `IsFamily.integral_loss_eq`: the mean loss given the levels is exactly `n + E[uᵀVu − 2tr(VP(t̂)) + price]`; `price` comes from fitting `t̂` and
  lies between 0 and 4 in every data set (`IsFamily.price_mem`).
* `IsFamily.stated_error`: so `n + uᵀVu − 2tr(VP) + 4`, which uses only the data, is on average at least the true error given the levels and at most 4 above it,
  cut at zero and refitted average included.
* `integral_rate_le`: in the volume form, unequal volumes, `s` independent of the means with mean at most `σ²`: total error at most `σ²(J + ν + 2)`; with
  the average fitted and `ν = J − 1`, `(2J + 1)σ²` where own experience has `Jσ²`.
* `integral_rate_add_pull_le`: and at most `σ²(J + ν + 4)` minus `2σ²` times the mean total pull, so better than own experience once the mean pull exceeds `ν/2 + 2` cohorts.

The proof is Stein's identity coordinate by coordinate (`integral_coord_mul`) with the slope of the implicit root `t̂(y)` (`IsFamily.hasDerivAt_step`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory
open Credibility.ErrorEstimate Credibility.Core
open scoped MatrixOrder ComplexOrder

namespace Credibility.SpreadPrice

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {V L : Matrix n n ℝ} {P : ℝ → Matrix n n ℝ}

/-! ### The fitted step along a line -/

/-- The derivative in direction `b` of `bᵀu`, `u = P(T y)y`: the first term at a fixed `T`, the second from the move of `T`. -/
noncomputable def slope (L : Matrix n n ℝ) (P : ℝ → Matrix n n ℝ) (T : (n → ℝ) → ℝ) (b y : n → ℝ) : ℝ :=
  b ⬝ᵥ (P (T y) *ᵥ b) - if 0 < T y then
    2 * (b ⬝ᵥ (P (T y) *ᵥ y)) * (b ⬝ᵥ (P (T y) *ᵥ (L *ᵥ (P (T y) *ᵥ y))))
      / ((P (T y) *ᵥ y) ⬝ᵥ (L *ᵥ (P (T y) *ᵥ y))) else 0

section Line

variable (h : IsFamily V L P) {ν : ℝ} (hν : 0 < ν) {T : (n → ℝ) → ℝ} (hT : ∀ y, IsRoot P ν (T y) y)
include h hν hT

omit [DecidableEq n] in
lemma IsFamily.continuous_fitted : Continuous fun y => P (T y) :=
  h.cont.comp_continuous (h.continuous_root hν hT) fun y => (hT y).1

omit [DecidableEq n] in
lemma IsFamily.continuous_step : Continuous fun y => P (T y) *ᵥ y :=
  (h.continuous_fitted hν hT).matrix_mulVec continuous_id

omit hν [DecidableEq n] in
/-- **How far the root moves, exactly**: between two data sets with a root above zero,
`(t' − t)·uᵀLu' = (y' − y)ᵀ(u + u')`. -/
lemma IsFamily.root_sub {y y' : n → ℝ} (e : y ⬝ᵥ (P (T y) *ᵥ y) = ν) (e' : y' ⬝ᵥ (P (T y') *ᵥ y') = ν) :
    (T y' - T y) * ((P (T y) *ᵥ y) ⬝ᵥ (L *ᵥ (P (T y') *ᵥ y')))
      = (y' - y) ⬝ᵥ (P (T y) *ᵥ y + P (T y') *ᵥ y') := by
  have h1 := congrArg (fun v => y ⬝ᵥ v) (h.sub_mulVec (hT y).1 (hT y').1 y')
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
  rw [symm_form (h.symm _ (hT y).1) y (L *ᵥ _), dotProduct_comm (L *ᵥ _)] at h1
  rw [← h1, symm_form (h.symm _ (hT y).1) y y']
  simp only [dotProduct_add, sub_dotProduct]
  linarith

omit [DecidableEq n] in
/-- Away from the point where the cut at zero sets in, `bᵀu` has the derivative `slope`. -/
lemma IsFamily.hasDerivAt_step (y b : n → ℝ) (hy : y ⬝ᵥ (P 0 *ᵥ y) ≠ ν) :
    HasDerivAt (fun s : ℝ => b ⬝ᵥ (P (T (y + s • b)) *ᵥ (y + s • b))) (slope L P T b y) 0 := by
  have hl : Continuous fun s : ℝ => y + s • b := by fun_prop
  have hq0 : Continuous fun s : ℝ => (y + s • b) ⬝ᵥ (P 0 *ᵥ (y + s • b)) :=
    hl.dotProduct (continuous_const.matrix_mulVec hl)
  have hz : y + (0 : ℝ) • b = y := by simp
  have cP : Continuous fun s : ℝ => P (T (y + s • b)) := (h.continuous_fitted hν hT).comp hl
  have cu : Continuous fun s : ℝ => P (T (y + s • b)) *ᵥ (y + s • b) := (h.continuous_step hν hT).comp hl
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · -- the cut binds nearby
    have ev : ∀ᶠ s : ℝ in nhds 0, T (y + s • b) = 0 := by
      have : ∀ᶠ s : ℝ in nhds 0, (y + s • b) ⬝ᵥ (P 0 *ᵥ (y + s • b)) < ν :=
        hq0.continuousAt.eventually_lt_const (by simpa using hlt)
      filter_upwards [this] with s hs
      rcases (hT (y + s • b)).2.2 with e | e
      · exact e
      · linarith [h.form_anti le_rfl (hT (y + s • b)).1 (y + s • b)]
    have hT0 : T y = 0 := by simpa using ev.self_of_nhds
    have : HasDerivAt (fun s : ℝ => b ⬝ᵥ (P 0 *ᵥ y) + s * (b ⬝ᵥ (P 0 *ᵥ b))) (slope L P T b y) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (b ⬝ᵥ (P 0 *ᵥ b))).const_add (b ⬝ᵥ (P 0 *ᵥ y))
      simpa [slope, hT0] using this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [ev] with s hs
    simp only [hs, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  · have root : ∀ y', ν < y' ⬝ᵥ (P 0 *ᵥ y') → y' ⬝ᵥ (P (T y') *ᵥ y') = ν := fun y' h' => by
      rcases (hT y').2.2 with e | e
      · have := (hT y').2.1; rw [e] at this; linarith
      · exact e
    have hTy : 0 < T y := (hT y).1.lt_of_ne fun e => by
      have := (hT y).2.1; rw [← e] at this; linarith
    have hu : P (T y) *ᵥ y ≠ 0 := fun e => by
      have := root y hgt; rw [e] at this; simp at this; linarith
    have hd := form_pos h.L_pos hu
    have ev : ∀ᶠ s : ℝ in nhds 0, ν < (y + s • b) ⬝ᵥ (P 0 *ᵥ (y + s • b)) :=
      hq0.continuousAt.eventually_const_lt (by simpa using hgt)
    have cd : Continuous fun s : ℝ => (P (T y) *ᵥ y) ⬝ᵥ (L *ᵥ (P (T (y + s • b)) *ᵥ (y + s • b))) :=
      continuous_const.dotProduct (continuous_const.matrix_mulVec cu)
    have ev2 : ∀ᶠ s : ℝ in nhds 0, 0 < (P (T y) *ᵥ y) ⬝ᵥ (L *ᵥ (P (T (y + s • b)) *ᵥ (y + s • b))) :=
      cd.continuousAt.eventually_const_lt (by simpa using hd)
    rw [hasDerivAt_iff_tendsto_slope]
    have lim : Filter.Tendsto (fun s : ℝ => b ⬝ᵥ (P (T (y + s • b)) *ᵥ b)
        - (b ⬝ᵥ (P (T y) *ᵥ y + P (T (y + s • b)) *ᵥ (y + s • b)))
          / ((P (T y) *ᵥ y) ⬝ᵥ (L *ᵥ (P (T (y + s • b)) *ᵥ (y + s • b))))
          * (b ⬝ᵥ (P (T (y + s • b)) *ᵥ (L *ᵥ (P (T y) *ᵥ y))))) (nhds 0) (nhds (slope L P T b y)) := by
      have c1 : ContinuousAt (fun s : ℝ => b ⬝ᵥ (P (T (y + s • b)) *ᵥ b)
        - (b ⬝ᵥ (P (T y) *ᵥ y + P (T (y + s • b)) *ᵥ (y + s • b)))
          / ((P (T y) *ᵥ y) ⬝ᵥ (L *ᵥ (P (T (y + s • b)) *ᵥ (y + s • b))))
          * (b ⬝ᵥ (P (T (y + s • b)) *ᵥ (L *ᵥ (P (T y) *ᵥ y))))) 0 := by
        refine (continuous_const.dotProduct (cP.matrix_mulVec continuous_const)).continuousAt.sub
          (((continuous_const.dotProduct (continuous_const.add cu)).continuousAt.div cd.continuousAt ?_).mul
            (continuous_const.dotProduct (cP.matrix_mulVec continuous_const)).continuousAt)
        simpa using hd.ne'
      have := c1.tendsto
      simp only [hz] at this
      convert this using 2
      rw [slope, ite_eq_left hTy, dotProduct_add]
      ring
    refine (lim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds ev, nhdsWithin_le_nhds ev2, self_mem_nhdsWithin] with s h1 h2 hs
    have hs : s ≠ 0 := hs
    have r := h.root_sub hT (root y hgt) (root _ h1)
    set y' := y + s • b with hy'
    rw [show y' - y = s • b by rw [hy']; abel, smul_dotProduct, smul_eq_mul] at r
    have k := h.sub_mulVec (hT y').1 (hT y).1 y
    have k2 : b ⬝ᵥ (P (T y') *ᵥ y') = b ⬝ᵥ (P (T y) *ᵥ y) + s * (b ⬝ᵥ (P (T y') *ᵥ b))
        - (T y' - T y) * (b ⬝ᵥ (P (T y') *ᵥ (L *ᵥ (P (T y) *ᵥ y)))) := by
      have k3 := congrArg (fun v => b ⬝ᵥ v) k
      simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul] at k3
      have : P (T y') *ᵥ y' = P (T y') *ᵥ y + s • (P (T y') *ᵥ b) := by rw [hy', mulVec_add, mulVec_smul]
      rw [this, dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
    rw [slope_def_field, hz, ← hy', k2, sub_zero]
    have r2 : T y' - T y = s * (b ⬝ᵥ (P (T y) *ᵥ y + P (T y') *ᵥ y')) / ((P (T y) *ᵥ y) ⬝ᵥ (L *ᵥ (P (T y') *ᵥ y'))) := by
      rw [eq_div_iff h2.ne']; exact r
    rw [r2]
    field_simp
    ring

end Line

section Line2

variable (h : IsFamily V L P) {ν : ℝ} (hν : 0 < ν) {T : (n → ℝ) → ℝ} (hT : ∀ y, IsRoot P ν (T y) y)
include h

omit [DecidableEq n] in
/-- A direction the design absorbs changes nothing. -/
lemma IsFamily.mulVec_eq_zero {b : n → ℝ} (hb : b ⬝ᵥ (P 0 *ᵥ b) = 0) {t : ℝ} (ht : 0 ≤ t) : P t *ᵥ b = 0 := by
  have h0 : P 0 *ᵥ b = 0 := by
    by_contra hc
    have := h.form_eq le_rfl b
    have h1 := form_pos h.V_pos hc
    rw [hb] at this; linarith
  have := h.sub_mulVec ht le_rfl b
  rw [h0] at this
  simpa using this

include hν hT

omit [DecidableEq n] in
lemma IsFamily.measurable_slope (b : n → ℝ) : Measurable (slope L P T b) := by
  have c1 := h.continuous_fitted hν hT
  have c2 := h.continuous_step hν hT
  have m1 : Measurable fun y => b ⬝ᵥ (P (T y) *ᵥ b) :=
    (continuous_const.dotProduct (c1.matrix_mulVec continuous_const)).measurable
  have m2 : Measurable fun y => b ⬝ᵥ (P (T y) *ᵥ y) := (continuous_const.dotProduct c2).measurable
  have m3 : Measurable fun y => b ⬝ᵥ (P (T y) *ᵥ (L *ᵥ (P (T y) *ᵥ y))) :=
    (continuous_const.dotProduct (c1.matrix_mulVec (continuous_const.matrix_mulVec c2))).measurable
  have m4 : Measurable fun y => (P (T y) *ᵥ y) ⬝ᵥ (L *ᵥ (P (T y) *ᵥ y)) :=
    (c2.dotProduct (continuous_const.matrix_mulVec c2)).measurable
  exact m1.sub (Measurable.ite (measurableSet_lt measurable_const (h.continuous_root hν hT).measurable)
    (((m2.const_mul 2).mul m3).div m4) measurable_const)

omit hν in
lemma IsFamily.abs_slope_le (b : n → ℝ) : ∃ C, ∀ y, |slope L P T b y| ≤ C := by
  -- `(Pb)ᵀL(Pb)` is bounded over `t ≥ 0`
  obtain ⟨C₂, hC₂⟩ : ∃ C, ∀ t, 0 ≤ t → (P t *ᵥ b) ⬝ᵥ (L *ᵥ (P t *ᵥ b)) ≤ C := by
    have hc : ContinuousOn (fun t => (P t *ᵥ b) ⬝ᵥ (L *ᵥ (P t *ᵥ b))) (Set.Icc 0 1) := by
      have c1 : Continuous fun M : Matrix n n ℝ => M *ᵥ b := continuous_id.matrix_mulVec continuous_const
      exact (c1.dotProduct (continuous_const.matrix_mulVec c1)).comp_continuousOn
        (h.cont.mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) 1 ⊆ _))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨max C (b ⬝ᵥ (P 0 *ᵥ b)), fun t ht => ?_⟩
    rcases le_total t 1 with h1 | h1
    · exact (le_abs_self _).trans ((hC t ⟨ht, h1⟩).trans (le_max_left _ _))
    · refine le_trans ?_ (le_max_right _ _)
      have e := h.form_eq ht b
      have := h.form_anti le_rfl ht b
      nlinarith [form_nonneg h.V_pos (P t *ᵥ b), form_nonneg h.L_pos (P t *ᵥ b)]
  refine ⟨b ⬝ᵥ (P 0 *ᵥ b) + (b ⬝ᵥ (L⁻¹ *ᵥ b) + C₂), fun y => ?_⟩
  have t0 := (hT y).1
  have a1 : |b ⬝ᵥ (P (T y) *ᵥ b)| ≤ b ⬝ᵥ (P 0 *ᵥ b) := by
    rw [abs_of_nonneg (h.form_nonneg' t0 b)]; exact h.form_anti le_rfl t0 b
  have hC0 : 0 ≤ C₂ := (form_nonneg h.L_pos _).trans (hC₂ 0 le_rfl)
  have hL0 := form_nonneg h.L_pos.inv b
  refine (abs_sub _ _).trans (add_le_add a1 ?_)
  split_ifs with hp
  swap
  · simpa using add_nonneg hL0 hC0
  set u := P (T y) *ᵥ y with hu
  rcases (form_nonneg h.L_pos u).eq_or_lt with e | e
  · rw [← e]; simpa using add_nonneg hL0 hC0
  have i1 : (b ⬝ᵥ u) ^ 2 ≤ (b ⬝ᵥ (L⁻¹ *ᵥ b)) * (u ⬝ᵥ (L *ᵥ u)) := by
    have := sq_form_le h.L_pos (L⁻¹ *ᵥ b) u
    have hi : L *ᵥ (L⁻¹ *ᵥ b) = b := by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.L_pos.det_pos.ne'), one_mulVec]
    rwa [symm_form (posDef_symm h.L_pos) _ u, hi, dotProduct_comm u, dotProduct_comm (L⁻¹ *ᵥ b)] at this
  have i2 : (b ⬝ᵥ (P (T y) *ᵥ (L *ᵥ u))) ^ 2 ≤ C₂ * (u ⬝ᵥ (L *ᵥ u)) := by
    rw [symm_form (h.symm _ t0), dotProduct_comm]
    exact (sq_form_le h.L_pos _ u).trans (mul_le_mul_of_nonneg_right (hC₂ _ t0) e.le)
  rw [abs_div, abs_of_pos e, div_le_iff₀ e, mul_assoc, abs_mul, abs_two, abs_mul]
  nlinarith [sq_nonneg (|b ⬝ᵥ u| - |b ⬝ᵥ (P (T y) *ᵥ (L *ᵥ u))|), sq_abs (b ⬝ᵥ u), sq_abs (b ⬝ᵥ (P (T y) *ᵥ (L *ᵥ u)))]

/-- **`bᵀu` is the integral of its derivative along every line**, across the kinks where the cut at zero sets in. -/
lemma IsFamily.step_sub_eq_integral (y b : n → ℝ) (x x' : ℝ) :
    b ⬝ᵥ (P (T (y + x' • b)) *ᵥ (y + x' • b)) - b ⬝ᵥ (P (T (y + x • b)) *ᵥ (y + x • b))
      = ∫ s in x..x', slope L P T b (y + s • b) := by
  rcases (h.form_nonneg' le_rfl b).eq_or_lt with e | ha
  · have z : ∀ y', P (T y') *ᵥ b = 0 := fun y' => h.mulVec_eq_zero e.symm (hT y').1
    have z' : ∀ y' v, b ⬝ᵥ (P (T y') *ᵥ v) = 0 := fun y' v => by
      rw [symm_form (h.symm _ (hT y').1), z]; simp
    simp [slope, z']
  have hl : Continuous fun s : ℝ => y + s • b := by fun_prop
  refine (integral_eq_of_hasDerivAt_off_countable (fun s : ℝ => b ⬝ᵥ (P (T (y + s • b)) *ᵥ (y + s • b))) _
    (s := {s | (y + s • b) ⬝ᵥ (P 0 *ᵥ (y + s • b)) = ν}) ?_ ?_ ?_ ?_).symm
  · -- at most two points
    have quad : ∀ s : ℝ, (y + s • b) ⬝ᵥ (P 0 *ᵥ (y + s • b))
        = y ⬝ᵥ (P 0 *ᵥ y) + 2 * s * (y ⬝ᵥ (P 0 *ᵥ b)) + s ^ 2 * (b ⬝ᵥ (P 0 *ᵥ b)) := fun s => by
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        symm_form (h.symm 0 le_rfl) b y]
      ring
    rcases Set.eq_empty_or_nonempty {s : ℝ | (y + s • b) ⬝ᵥ (P 0 *ᵥ (y + s • b)) = ν} with h0 | ⟨r, hr⟩
    · rw [h0]; exact Set.countable_empty
    · refine (Set.toFinite {r, -(2 * (y ⬝ᵥ (P 0 *ᵥ b))) / (b ⬝ᵥ (P 0 *ᵥ b)) - r}).countable.mono fun s hs => ?_
      simp only [Set.mem_ofPred_eq, quad] at hr hs
      have : (s - r) * ((b ⬝ᵥ (P 0 *ᵥ b)) * (s + r) + 2 * (y ⬝ᵥ (P 0 *ᵥ b))) = 0 := by linarith
      rcases mul_eq_zero.1 this with e | e
      · left; linarith
      · right
        show s = _
        rw [eq_sub_iff_add_eq, eq_div_iff ha.ne']; linarith
  · exact (continuous_const.dotProduct ((h.continuous_step hν hT).comp hl)).continuousOn
  · intro s hs
    have h1 := h.hasDerivAt_step hν hT (y + s • b) b hs.2
    have h2 : HasDerivAt (fun r : ℝ => r - s) 1 s := (hasDerivAt_id s).sub_const s
    rw [← sub_self s] at h1
    have h3 := HasDerivAt.comp (h₂ := fun r : ℝ => b ⬝ᵥ (P (T (y + s • b + r • b)) *ᵥ (y + s • b + r • b))) (h := fun r : ℝ => r - s) s h1 h2
    rw [mul_one] at h3
    refine h3.congr_of_eventuallyEq (.of_forall fun r => ?_)
    have : y + s • b + (r - s) • b = y + r • b := by rw [sub_smul]; abel
    simp only [Function.comp, this]
  · obtain ⟨C, hC⟩ := h.abs_slope_le hT b
    exact (intervalIntegrable_const (c := C)).mono_fun
      ((h.measurable_slope hν hT b).comp hl.measurable).aestronglyMeasurable
      (.of_forall fun s => (hC _).trans (le_abs_self C))
end Line2

/-! ### Stein's identity in one coordinate of many -/

section Pi

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Independent standard normal sources. -/
noncomputable abbrev stdNormal (m : Type*) [Fintype m] : Measure (m → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- Drawing one coordinate afresh changes nothing. -/
lemma measurePreserving_update (i : m) :
    MeasurePreserving (fun p : (m → ℝ) × ℝ => Function.update p.1 i p.2) ((stdNormal m).prod (gaussianReal 0 1)) (stdNormal m) := by
  have hm : Measurable fun p : (m → ℝ) × ℝ => Function.update p.1 i p.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simpa using measurable_snd
    · simpa [hj, Function.comp_def] using (measurable_pi_apply j).comp (measurable_fst (α := m → ℝ) (β := ℝ))
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  have : (fun p : (m → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s
      = Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro hp
      refine ⟨fun j => ?_, by simpa using hp i⟩
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using hp j
    · rintro ⟨h1, h2⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simpa using h2
      · simpa [hj] using h1 j
  rw [this, Measure.prod_prod, Measure.pi_pi, ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

omit [DecidableEq m] in
lemma integrable_coord_mul (i : m) {f : (m → ℝ) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ e, |f e| ≤ C) :
    Integrable (fun e => e i * f e) (stdNormal m) := by
  have h1 : Integrable (fun e : m → ℝ => e i) (stdNormal m) :=
    (measurePreserving_eval (fun _ : m => gaussianReal 0 1) i).integrable_comp_of_integrable
      ((memLp_id_gaussianReal 1).integrable le_rfl)
  exact h1.mul_bdd hf.aestronglyMeasurable (.of_forall hC)

/-- `E eᵢf(e) = E f'(e)` for bounded `f`, `f'`, when `f` is the integral of `f'` in the coordinate `i`. -/
lemma integral_coord_mul (i : m) {f f' : (m → ℝ) → ℝ} (hf : Measurable f) (hf' : Measurable f') {C C' : ℝ}
    (hC : ∀ e, |f e| ≤ C) (hC' : ∀ e, |f' e| ≤ C')
    (hff : ∀ e x y, f (Function.update e i y) - f (Function.update e i x) = ∫ t in x..y, f' (Function.update e i t)) :
    ∫ e, e i * f e ∂stdNormal m = ∫ e, f' e ∂stdNormal m := by
  have hp := measurePreserving_update (m := m) i
  have i1 := integrable_coord_mul i hf hC
  have i2 : Integrable f' (stdNormal m) := .of_bound hf'.aestronglyMeasurable C' (.of_forall hC')
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact i1.aestronglyMeasurable),
    integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact i2.aestronglyMeasurable)]
  have j1 := hp.integrable_comp_of_integrable i1
  have j2 := hp.integrable_comp_of_integrable i2
  simp only [Function.comp_def] at j1 j2
  rw [integral_prod _ j1, integral_prod _ j2]
  refine integral_congr_ae ?_
  filter_upwards [j1.prod_right_ae, j2.prod_right_ae] with e h1 h2
  simp only [Function.update_self] at h1 ⊢
  have := integral_sub_mul_gaussian (μ := 0) (V := 1) one_ne_zero (g := fun t => f (Function.update e i t))
    (g' := fun t => f' (Function.update e i t)) (hf'.comp (measurable_update e)) (fun x y => hff e x y) (by simpa using h1) h2
  simpa using this
end Pi

/-! ### The price of the fitted level variance -/

lemma trace_mul_nonneg' {M : Matrix n n ℝ} (hM : M.PosSemidef) (hL : L.PosDef) : 0 ≤ (M * L).trace := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hL.posSemidef.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same C).trace_nonneg

/-- `(Lu)ᵀM(Lu) ≤ tr(ML)·uᵀLu`. -/
lemma trace_mul_ge {M : Matrix n n ℝ} (hM : M.PosSemidef) (hL : L.PosDef) (u : n → ℝ) :
    (L *ᵥ u) ⬝ᵥ (M *ᵥ (L *ᵥ u)) ≤ (M * L).trace * (u ⬝ᵥ (L *ᵥ u)) := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hC
  have e1 : (L *ᵥ u) ⬝ᵥ (M *ᵥ (L *ᵥ u)) = ∑ i, (C i ⬝ᵥ (L *ᵥ u)) ^ 2 := by
    rw [hC, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    simp only [dotProduct, mulVec, pow_two]
  have e2 : (M * L).trace = ∑ i, C i ⬝ᵥ (L *ᵥ C i) := by
    rw [hC, Matrix.mul_assoc, trace_mul_comm Cᵀ, trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, ← mul_mul_transpose_diag]
  rw [e1, e2, sum_mul]
  exact sum_le_sum fun i _ => sq_form_le hL _ _

/-- What fitting `T` on the same data adds to the error, in own-noise units: `0` where it is cut at zero, else
`4uᵀVPLu/uᵀLu`, `u = P(T y)y`. Always between 0 and 4 (`price_mem`). -/
noncomputable def price (V L : Matrix n n ℝ) (P : ℝ → Matrix n n ℝ) (T : (n → ℝ) → ℝ) (y : n → ℝ) : ℝ :=
  if 0 < T y then 4 * ((P (T y) *ᵥ y) ⬝ᵥ (V *ᵥ (P (T y) *ᵥ (L *ᵥ (P (T y) *ᵥ y)))))
    / ((P (T y) *ᵥ y) ⬝ᵥ (L *ᵥ (P (T y) *ᵥ y))) else 0

section Main

variable {m : Type*} [Fintype m] [DecidableEq m] (h : IsFamily V L P) {ν : ℝ} (hν : 0 < ν) {T : (n → ℝ) → ℝ}
  (hT : ∀ y, IsRoot P ν (T y) y)
include h

omit [DecidableEq n] in
/-- `uᵀVPLu = uᵀLu − t·(Lu)ᵀP(Lu)` for `u = Py`, whatever the design. -/
lemma IsFamily.cross_eq {t : ℝ} (ht : 0 ≤ t) (y v : n → ℝ) :
    (P t *ᵥ y) ⬝ᵥ (V *ᵥ (P t *ᵥ v)) = (P t *ᵥ y) ⬝ᵥ v - t * ((P t *ᵥ y) ⬝ᵥ (L *ᵥ (P t *ᵥ v))) := by
  have h1 : (P t *ᵥ y) ⬝ᵥ ((V + t • L) *ᵥ (P t *ᵥ v)) = (P t *ᵥ y) ⬝ᵥ v := by
    rw [dotProduct_comm, dotProduct_comm _ v, ← symm_form (h.symm t ht) y v]
    conv_rhs => rw [← h.quad t ht]
    rw [← mulVec_mulVec, ← mulVec_mulVec, symm_form (h.symm t ht), dotProduct_comm]
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  linarith

omit [DecidableEq n] in
lemma IsFamily.price_mem {y : n → ℝ} (ht : 0 ≤ T y) : 0 ≤ price V L P T y ∧ price V L P T y ≤ 4 := by
  rw [price]
  split_ifs with hp
  swap
  · norm_num
  set t := T y
  set u := P t *ᵥ y with hu
  rcases (form_nonneg h.L_pos u).eq_or_lt with e | e
  · rw [← e]; simp
  have hc := h.cross_eq ht y (L *ᵥ u)
  rw [← hu] at hc
  set w := P t *ᵥ (L *ᵥ u) with hw
  have e1 : u ⬝ᵥ (L *ᵥ w) = (L *ᵥ u) ⬝ᵥ w := by rw [symm_form (posDef_symm h.L_pos), dotProduct_comm]
  have e2 : 0 ≤ (L *ᵥ u) ⬝ᵥ w := h.form_nonneg' ht (L *ᵥ u)
  have e3 := h.form_eq ht (L *ᵥ u)
  rw [← hw] at e3
  have e4 := form_nonneg h.V_pos w
  have e5 := sq_form_le h.L_pos u w
  rw [e1] at hc e5
  -- `t·(Lu)ᵀw ≤ uᵀLu`
  have e6 : t * ((L *ᵥ u) ⬝ᵥ w) ≤ u ⬝ᵥ (L *ᵥ u) := by
    rcases e2.eq_or_lt with z | z
    · rw [← z]; simpa using e.le
    · have : t * ((L *ᵥ u) ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ (L *ᵥ u)) * ((L *ᵥ u) ⬝ᵥ w) := by
        nlinarith [mul_le_mul_of_nonneg_left e5 ht]
      exact le_of_mul_le_mul_right (by nlinarith) z
  rw [hc]
  constructor
  · exact div_nonneg (by linarith) e.le
  · rw [div_le_iff₀ e]; nlinarith [mul_nonneg ht e2]

/-- The price is also at most four times the total pull `tr(VP)`. `Q` is the residual maker of `L` alone, the limit of `tP(t)`. -/
lemma IsFamily.price_le_trace {Q : Matrix n n ℝ} (hQ : Qᵀ = Q) (hQQ : Q * L * Q = Q) (hPQ : ∀ t, 0 ≤ t → P t * L * Q = P t)
    (hQP : ∀ t, 0 ≤ t → Q * (V + t • L) * P t = Q) {y : n → ℝ} (ht : 0 ≤ T y) :
    price V L P T y ≤ 4 * (V * P (T y)).trace := by
  set t := T y with htd
  have hPs := h.symm t ht
  have hLs := posDef_symm h.L_pos
  have hQLP : Q * L * P t = P t := by
    have := congrArg transpose (hPQ t ht)
    simpa only [transpose_mul, hQ, hPs, hLs, ← Matrix.mul_assoc] using this
  -- `M = Q − tP = QVP`
  have hM : Q * V * P t = Q - t • P t := by
    have := hQP t ht
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hQLP] at this
    exact eq_sub_of_add_eq this
  have hMp : (Q - t • P t).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun a => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul, hQ, hPs]
    rw [star_trivial, Matrix.sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have q1 : a ⬝ᵥ (Q *ᵥ a) = (Q *ᵥ a) ⬝ᵥ (L *ᵥ (Q *ᵥ a)) := by
      conv_lhs => rw [← hQQ]
      rw [← mulVec_mulVec, ← mulVec_mulVec, symm_form hQ, dotProduct_comm]
    have q2 : a ⬝ᵥ (P t *ᵥ a) = (Q *ᵥ a) ⬝ᵥ (L *ᵥ (P t *ᵥ a)) := by
      conv_lhs => rw [← hQLP]
      rw [← mulVec_mulVec, ← mulVec_mulVec, symm_form hQ, dotProduct_comm]
    have q3 := sq_form_le h.L_pos (Q *ᵥ a) (P t *ᵥ a)
    rw [← q1, ← q2] at q3
    have q4 := h.form_eq ht a
    have q5 := form_nonneg h.V_pos (P t *ᵥ a)
    have q6 : 0 ≤ a ⬝ᵥ (Q *ᵥ a) := by rw [q1]; exact form_nonneg h.L_pos _
    rcases (h.form_nonneg' ht a).eq_or_lt with e | e
    · rw [← e]; simpa using q6
    · have : t * (a ⬝ᵥ (P t *ᵥ a)) ^ 2 ≤ (a ⬝ᵥ (Q *ᵥ a)) * (a ⬝ᵥ (P t *ᵥ a)) := by
        nlinarith [mul_le_mul_of_nonneg_left q3 ht]
      have := le_of_mul_le_mul_right (by linarith : t * (a ⬝ᵥ (P t *ᵥ a)) * (a ⬝ᵥ (P t *ᵥ a)) ≤ (a ⬝ᵥ (Q *ᵥ a)) * (a ⬝ᵥ (P t *ᵥ a))) e
      linarith
  have htr : ((Q - t • P t) * L).trace = (V * P t).trace := by
    rw [← hM, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ t ht,
      trace_mul_comm]
  have ray : ∀ u : n → ℝ, (L *ᵥ u) ⬝ᵥ ((Q - t • P t) *ᵥ (L *ᵥ u)) ≤ (V * P t).trace * (u ⬝ᵥ (L *ᵥ u)) := fun u => by
    rw [← htr]
    exact trace_mul_ge hMp h.L_pos u
  have tr0 : 0 ≤ (V * P t).trace := by
    rw [← htr]; exact trace_mul_nonneg' hMp h.L_pos
  rw [price, ← htd]
  split_ifs with hp
  swap
  · positivity
  set u := P t *ᵥ y with hu
  rcases (form_nonneg h.L_pos u).eq_or_lt with e | e
  · rw [← e]; simpa using tr0
  have hc := h.cross_eq ht y (L *ᵥ u)
  rw [← hu] at hc
  have e1 : u ⬝ᵥ (L *ᵥ (P t *ᵥ (L *ᵥ u))) = (L *ᵥ u) ⬝ᵥ (P t *ᵥ (L *ᵥ u)) := by rw [symm_form hLs, dotProduct_comm]
  have e2 : (L *ᵥ u) ⬝ᵥ (Q *ᵥ (L *ᵥ u)) = u ⬝ᵥ (L *ᵥ u) := by
    have : Q *ᵥ (L *ᵥ u) = u := by rw [hu, mulVec_mulVec, mulVec_mulVec, hQLP]
    rw [this, dotProduct_comm]
  have r1 := ray u
  rw [Matrix.sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, e2] at r1
  rw [hc, e1, div_le_iff₀ e]
  linarith

omit [DecidableEq n] [DecidableEq m] in
/-- `tr(VP)` is the total pull; it lies between 0 and its value without level variance. -/
lemma IsFamily.trace_mem {B : Matrix n m ℝ} (hB : B * Bᵀ = V) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (V * P t).trace ∧ (V * P t).trace ≤ (V * P 0).trace := by
  have s1 : ∀ M : Matrix n n ℝ, (V * M).trace = ∑ i, Bᵀ i ⬝ᵥ (M *ᵥ Bᵀ i) := fun M => by
    rw [← hB, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_mul_apply]
  rw [s1, s1]
  exact ⟨sum_nonneg fun i _ => h.form_nonneg' ht _, sum_le_sum fun i _ => h.form_anti le_rfl ht _⟩

include hν hT

omit [DecidableEq n] in
lemma IsFamily.measurable_trace : Measurable fun y => (V * P (T y)).trace :=
  (continuous_const.matrix_mul (h.continuous_fitted hν hT)).matrix_trace.measurable

omit [DecidableEq n] in
lemma IsFamily.measurable_form : Measurable fun y => (P (T y) *ᵥ y) ⬝ᵥ (V *ᵥ (P (T y) *ᵥ y)) :=
  ((h.continuous_step hν hT).dotProduct (continuous_const.matrix_mulVec (h.continuous_step hν hT))).measurable

omit [DecidableEq n] in
lemma IsFamily.measurable_price : Measurable (price V L P T) := by
  have c1 := h.continuous_fitted hν hT
  have cu := h.continuous_step hν hT
  exact Measurable.ite (measurableSet_lt measurable_const (h.continuous_root hν hT).measurable)
    ((((cu.dotProduct (continuous_const.matrix_mulVec (c1.matrix_mulVec (continuous_const.matrix_mulVec cu)))).measurable).const_mul
      4).div (cu.dotProduct (continuous_const.matrix_mulVec cu)).measurable) measurable_const

omit [DecidableEq n] hν in
/-- **In every data set** the squared step in own-noise units, `uᵀVu`, is at most `ν`. -/
lemma IsFamily.form_mem (y : n → ℝ) : 0 ≤ (P (T y) *ᵥ y) ⬝ᵥ (V *ᵥ (P (T y) *ᵥ y)) ∧ (P (T y) *ᵥ y) ⬝ᵥ (V *ᵥ (P (T y) *ᵥ y)) ≤ ν := by
  have t0 := (hT y).1
  have := h.form_eq t0 y
  exact ⟨form_nonneg h.V_pos _, by linarith [(hT y).2.1, mul_nonneg t0 (form_nonneg h.L_pos (P (T y) *ᵥ y))]⟩

omit [DecidableEq n] [DecidableEq m] in
/-- The three terms are integrable. -/
lemma IsFamily.integrable_terms {B : Matrix n m ℝ} (hB : B * Bᵀ = V) (μ : n → ℝ) :
    Integrable (fun e => (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) ⬝ᵥ (V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)))) (stdNormal m) ∧
    Integrable (fun e => (V * P (T (μ + B *ᵥ e))).trace) (stdNormal m) ∧
    Integrable (fun e => price V L P T (μ + B *ᵥ e)) (stdNormal m) := by
  have hy : Measurable fun e : m → ℝ => μ + B *ᵥ e :=
    (continuous_const.add (continuous_const.matrix_mulVec continuous_id)).measurable
  refine ⟨.of_bound ((h.measurable_form hν hT).comp hy).aestronglyMeasurable ν (.of_forall fun e => ?_),
    .of_bound ((h.measurable_trace hν hT).comp hy).aestronglyMeasurable (V * P 0).trace (.of_forall fun e => ?_),
    .of_bound ((h.measurable_price hν hT).comp hy).aestronglyMeasurable 4 (.of_forall fun e => ?_)⟩
  · have := h.form_mem hT (μ + B *ᵥ e)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  · have := h.trace_mem hB (hT (μ + B *ᵥ e)).1
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  · have := h.price_mem (hT (μ + B *ᵥ e)).1
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

/-- Noise times fitted step, on average. -/
lemma IsFamily.integral_noise_step (B : Matrix n m ℝ) (hB : B * Bᵀ = V) (μ : n → ℝ) :
    Integrable (fun e => (B *ᵥ e) ⬝ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e))) (stdNormal m) ∧
    ∫ e, (B *ᵥ e) ⬝ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) ∂stdNormal m
      = ∫ e, ((V * P (T (μ + B *ᵥ e))).trace - price V L P T (μ + B *ᵥ e) / 2) ∂stdNormal m := by
  have hy : Continuous fun e : m → ℝ => μ + B *ᵥ e := continuous_const.add (continuous_const.matrix_mulVec continuous_id)
  have e0 : ∀ e : m → ℝ, (B *ᵥ e) ⬝ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e))
      = ∑ i, e i * (Bᵀ i ⬝ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e))) := fun e => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]; rfl
  have m1 : ∀ i, Measurable fun e : m → ℝ => Bᵀ i ⬝ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) := fun i =>
    (continuous_const.dotProduct ((h.continuous_step hν hT).comp hy)).measurable
  have b1 : ∀ i (e : m → ℝ), |Bᵀ i ⬝ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e))| ≤ (Bᵀ i ⬝ᵥ (P 0 *ᵥ Bᵀ i) + ν) / 2 := fun i e => by
    refine (h.abs_form_le (hT _).1 _ _).trans ?_
    linarith [h.form_anti le_rfl (hT (μ + B *ᵥ e)).1 (Bᵀ i), (hT (μ + B *ᵥ e)).2.1]
  have m2 : ∀ i, Measurable fun e : m → ℝ => slope L P T (Bᵀ i) (μ + B *ᵥ e) := fun i =>
    (h.measurable_slope hν hT _).comp hy.measurable
  have key : ∀ i, ∫ e, e i * (Bᵀ i ⬝ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e))) ∂stdNormal m
      = ∫ e, slope L P T (Bᵀ i) (μ + B *ᵥ e) ∂stdNormal m := fun i => by
    obtain ⟨C, hC⟩ := h.abs_slope_le hT (Bᵀ i)
    refine integral_coord_mul i (m1 i) (m2 i) (b1 i) (fun e => hC _) fun e x x' => ?_
    obtain ⟨c, hu⟩ : ∃ c, ∀ s, μ + B *ᵥ Function.update e i s = c + s • Bᵀ i := by
      refine ⟨μ + B *ᵥ Function.update e i 0, fun s => ?_⟩
      have : Function.update e i s = Function.update e i 0 + s • Pi.single i 1 := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      rw [this, mulVec_add, mulVec_smul, mulVec_single_one, add_assoc]; rfl
    simp only [hu]
    exact h.step_sub_eq_integral hν hT _ _ _ _
  have i1 := fun i => integrable_coord_mul i (m1 i) (b1 i)
  refine ⟨by simp only [e0]; exact integrable_finsetSum _ fun i _ => i1 i, ?_⟩
  simp only [e0]
  rw [integral_finsetSum _ fun i _ => i1 i]
  simp only [key]
  rw [← integral_finsetSum _ fun i _ => ?_]
  swap
  · obtain ⟨C, hC⟩ := h.abs_slope_le hT (Bᵀ i)
    exact .of_bound (m2 i).aestronglyMeasurable C (.of_forall fun e => hC _)
  refine integral_congr_ae (.of_forall fun e => ?_)
  -- the sum over the sources
  have s1 : ∀ M : Matrix n n ℝ, ∑ i, Bᵀ i ⬝ᵥ (M *ᵥ Bᵀ i) = (V * M).trace := fun M => by
    rw [← hB, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, mul_mul_apply]
  have s2 : ∀ a c : n → ℝ, ∑ i, (Bᵀ i ⬝ᵥ a) * (Bᵀ i ⬝ᵥ c) = a ⬝ᵥ (V *ᵥ c) := fun a c => by
    rw [← hB, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]; rfl
  have e2 : ∀ (c : Prop) [Decidable c] (f : m → ℝ), ∑ i, (if c then f i else 0) = if c then ∑ i, f i else 0 := fun c _ f => by
    split_ifs <;> simp
  simp only [slope, sum_sub_distrib, s1, price, e2]
  congr 1
  split_ifs with hp
  · rw [← s2, ← sum_div]
    have : ∀ d a c : ℝ, 2 * a * c / d = 2 * (a * c) / d := fun d a c => by ring
    simp only [mul_assoc, ← mul_sum]
    ring
  · simp

lemma IsFamily.loss_aux (B : Matrix n m ℝ) (hB : B * Bᵀ = V) (μ : n → ℝ) :
    Integrable (fun e => (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ) ⬝ᵥ
        (V⁻¹ *ᵥ (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ))) (stdNormal m) ∧
    ∫ e, (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ) ⬝ᵥ
        (V⁻¹ *ᵥ (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ)) ∂stdNormal m
      = Fintype.card n + ∫ e, ((P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) ⬝ᵥ (V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)))
          - 2 * (V * P (T (μ + B *ᵥ e))).trace + price V L P T (μ + B *ᵥ e)) ∂stdNormal m := by
  have hy : Continuous fun e : m → ℝ => μ + B *ᵥ e := continuous_const.add (continuous_const.matrix_mulVec continuous_id)
  have hVi : V⁻¹ * V = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h.V_pos.det_pos.ne')
  have hVs := posDef_symm h.V_pos
  have hVis := posDef_symm h.V_pos.inv
  obtain ⟨iN, eN⟩ := h.integral_noise_step hν hT B hB μ
  -- own experience
  have hind : iIndepFun (fun (i : m) (e : m → ℝ) => e i) (stdNormal m) := iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have me := fun i : m => measurePreserving_eval (fun _ : m => gaussianReal 0 1) i
  have hL2 : ∀ i, MemLp (fun e : m → ℝ => e i) 2 (stdNormal m) := fun i =>
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (me i)
  have h0 : ∀ i, ∫ e, e i ∂stdNormal m = 0 := fun i => by
    have := integral_map (μ := stdNormal m) (me i).measurable.aemeasurable (f := id) aestronglyMeasurable_id
    rw [(me i).map_eq] at this
    exact this.symm.trans integral_id_gaussianReal
  have h1 : ∀ i, ∫ e, e i * e i ∂stdNormal m = 1 := fun i => by
    have := integral_map (μ := stdNormal m) (me i).measurable.aemeasurable (f := fun x : ℝ => x * x)
      (by fun_prop : Continuous fun x : ℝ => x * x).aestronglyMeasurable
    rw [(me i).map_eq] at this
    refine this.symm.trans ?_
    have v := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    rw [variance_id_gaussianReal] at v
    simp only [Pi.pow_apply, id, integral_id_gaussianReal, pow_two] at v
    simpa using v.symm
  have own0 : ∀ e : m → ℝ, (B *ᵥ e) ⬝ᵥ (V⁻¹ *ᵥ (B *ᵥ e)) = ∑ i, ∑ j, (Bᵀ * V⁻¹ * B) i j * (e i * e j) := fun e => by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, dotProduct_comm]
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have ij : ∀ i j, Integrable (fun e : m → ℝ => (Bᵀ * V⁻¹ * B) i j * (e i * e j)) (stdNormal m) := fun i j =>
    ((hL2 i).integrable_mul (hL2 j)).const_mul _
  have iO : Integrable (fun e : m → ℝ => (B *ᵥ e) ⬝ᵥ (V⁻¹ *ᵥ (B *ᵥ e))) (stdNormal m) := by
    simp only [own0]; exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ij i j
  have eO : ∫ e, (B *ᵥ e) ⬝ᵥ (V⁻¹ *ᵥ (B *ᵥ e)) ∂stdNormal m = Fintype.card n := by
    simp only [own0]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ij i j]
    have : ∀ i, ∫ e, ∑ j, (Bᵀ * V⁻¹ * B) i j * (e i * e j) ∂stdNormal m = (Bᵀ * V⁻¹ * B) i i := fun i => by
      rw [integral_finsetSum _ fun j _ => ij i j]
      simp only [integral_const_mul,
        Cumulants.integral_mul2_indep _ hind (fun i => measurable_pi_apply i) h0 (fun _ => 1) h1]
      simp
    simp only [this]
    change (Bᵀ * V⁻¹ * B).trace = _
    rw [trace_mul_comm, ← Matrix.mul_assoc, hB, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.V_pos.det_pos.ne'), trace_one]
  obtain ⟨iS, iT, iPr⟩ := h.integrable_terms hν hT hB μ
  have iP := iT.sub (iPr.div_const 2)
  simp only [Pi.sub_def] at iP
  have pt : ∀ e : m → ℝ, (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ) ⬝ᵥ
        (V⁻¹ *ᵥ (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ))
      = (B *ᵥ e) ⬝ᵥ (V⁻¹ *ᵥ (B *ᵥ e)) - 2 * ((B *ᵥ e) ⬝ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)))
        + (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) ⬝ᵥ (V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e))) := fun e => by
    set u := P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)
    have a1 : μ + B *ᵥ e - V *ᵥ u - μ = B *ᵥ e - V *ᵥ u := by abel
    have a2 : V⁻¹ *ᵥ (V *ᵥ u) = u := by rw [mulVec_mulVec, hVi, one_mulVec]
    have a3 : (V *ᵥ u) ⬝ᵥ (V⁻¹ *ᵥ (B *ᵥ e)) = (B *ᵥ e) ⬝ᵥ u := by rw [symm_form hVis, a2]
    rw [a1, mulVec_sub, a2, dotProduct_sub, sub_dotProduct, sub_dotProduct, a3, dotProduct_comm (V *ᵥ u) u]
    ring
  simp only [pt]
  refine ⟨(iO.sub (iN.const_mul 2)).add iS, ?_⟩
  have e1 := integral_add (iO.sub (iN.const_mul 2)) iS
  have e2 := integral_sub iO (iN.const_mul 2)
  simp only [Pi.sub_apply] at e1 e2
  rw [e1, e2, integral_const_mul, eN, eO, ← integral_const_mul, sub_add, ← integral_sub (iP.const_mul 2) iS, ← sub_neg_eq_add,
    ← integral_neg]
  congr 1
  refine integral_congr_ae (.of_forall fun e => ?_)
  simp only
  ring

/-- The loss is integrable. -/
lemma IsFamily.integrable_loss (B : Matrix n m ℝ) (hB : B * Bᵀ = V) (μ : n → ℝ) :
    Integrable (fun e => (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ) ⬝ᵥ
        (V⁻¹ *ᵥ (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ))) (stdNormal m) := (h.loss_aux hν hT B hB μ).1

/-- **The error of credibility with the Fay–Herriot level variance, exactly.** `y = μ + Be`, `e` independent standard normal, `V = BBᵀ`
the noise covariance (any), `μ` any fixed levels, `T` the root of `yᵀP(t)y = ν` cut at zero. The rates `y − Vu`, `u = P(T)y`, have total error in
own-noise units `n + E[uᵀVu − 2tr(VP) + price]`, `0 ≤ price ≤ 4`. Own experience has `n`. -/
theorem IsFamily.integral_loss_eq (B : Matrix n m ℝ) (hB : B * Bᵀ = V) (μ : n → ℝ) :
    ∫ e, (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ) ⬝ᵥ
        (V⁻¹ *ᵥ (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ)) ∂stdNormal m
      = Fintype.card n + ∫ e, ((P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) ⬝ᵥ (V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)))
          - 2 * (V * P (T (μ + B *ᵥ e))).trace + price V L P T (μ + B *ᵥ e)) ∂stdNormal m := (h.loss_aux hν hT B hB μ).2

/-- **A stated portfolio error that is not too small, from the portfolio itself**, given the levels, with the level variance cut at zero and the
average refitted: `n + 4 + uᵀVu − 2tr(VP)` is on average at least the true total error, and at most four units of own noise above it. -/
theorem IsFamily.stated_error (B : Matrix n m ℝ) (hB : B * Bᵀ = V) (μ : n → ℝ) :
    let loss := ∫ e, (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ) ⬝ᵥ
        (V⁻¹ *ᵥ (μ + B *ᵥ e - V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) - μ)) ∂stdNormal m
    let stated := ∫ e, (Fintype.card n + 4 + (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) ⬝ᵥ (V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)))
          - 2 * (V * P (T (μ + B *ᵥ e))).trace) ∂stdNormal m
    loss ≤ stated ∧ stated ≤ loss + 4 := by
  obtain ⟨iS, iT, iPr⟩ := h.integrable_terms hν hT hB μ
  have e1 : ∫ e, (Fintype.card n + 4 + (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) ⬝ᵥ (V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)))
          - 2 * (V * P (T (μ + B *ᵥ e))).trace) ∂stdNormal m
      = Fintype.card n + 4 + (∫ e, (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e)) ⬝ᵥ (V *ᵥ (P (T (μ + B *ᵥ e)) *ᵥ (μ + B *ᵥ e))) ∂stdNormal m)
        - 2 * ∫ e, (V * P (T (μ + B *ᵥ e))).trace ∂stdNormal m := by
    have a1 := integral_sub ((integrable_const (Fintype.card n + 4 : ℝ)).add iS) (iT.const_mul 2)
    have a2 := integral_add (integrable_const (μ := stdNormal m) (Fintype.card n + 4 : ℝ)) iS
    simp only [Pi.add_apply] at a1 a2
    rw [a1, a2, integral_const_mul]; simp
  have e2 := h.integral_loss_eq hν hT B hB μ
  have a3 := integral_add (iS.sub (iT.const_mul 2)) iPr
  have a4 := integral_sub iS (iT.const_mul 2)
  simp only [Pi.sub_apply] at a3 a4
  rw [a3, a4, integral_const_mul] at e2
  have p0 : 0 ≤ ∫ e, price V L P T (μ + B *ᵥ e) ∂stdNormal m :=
    integral_nonneg fun e => (h.price_mem (hT (μ + B *ᵥ e)).1).1
  have p4 : ∫ e, price V L P T (μ + B *ᵥ e) ∂stdNormal m ≤ 4 := by
    have := integral_mono iPr (integrable_const 4) fun e => (h.price_mem (hT (μ + B *ᵥ e)).1).2
    simpa using this
  intro loss stated
  simp only [loss, stated]
  rw [e1, e2]
  constructor <;> linarith

end Main

section Estimated

variable {m : Type*} [Fintype m] [DecidableEq m] (h : IsFamily V L P) {ν : ℝ} (hν : 0 < ν)
include h hν

/-- The same with a noise level `σ²` that is estimated by `s` (a given number here): noise `σBe`, `V = BBᵀ` its known shape, the level variance in
units of `s`: root of `yᵀP(κ)y = νs`. In units of `σ²`: loss plus `2α` pulls `≤ n + C + νs/σ²`, for `α, C` with `price ≤ C + 2(1 − α)tr(VP)`:
`α = 1, C = 4` (`price_mem`) or `α = 0, C = 2` (with `price_le_trace`). -/
theorem IsFamily.integral_loss_le_scaled (B : Matrix n m ℝ) (hB : B * Bᵀ = V) (μ : n → ℝ) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s)
    {Kh : (n → ℝ) → ℝ} (hK : ∀ y, IsRoot P (ν * s) (Kh y) y) {α C : ℝ}
    (hC : ∀ (T : (n → ℝ) → ℝ) y, 0 ≤ T y → price V L P T y ≤ C + 2 * (1 - α) * (V * P (T y)).trace) :
    ∫ e, ((μ + σ • (B *ᵥ e) - V *ᵥ (P (Kh (μ + σ • (B *ᵥ e))) *ᵥ (μ + σ • (B *ᵥ e))) - μ) ⬝ᵥ
        (V⁻¹ *ᵥ (μ + σ • (B *ᵥ e) - V *ᵥ (P (Kh (μ + σ • (B *ᵥ e))) *ᵥ (μ + σ • (B *ᵥ e))) - μ))
        + 2 * α * σ ^ 2 * (V * P (Kh (μ + σ • (B *ᵥ e)))).trace) ∂stdNormal m
      ≤ σ ^ 2 * (Fintype.card n + C) + ν * s := by
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hν' : 0 < ν * s / σ ^ 2 := by positivity
  have hT : ∀ y, IsRoot P (ν * s / σ ^ 2) (Kh (σ • y)) y := fun y => by
    obtain ⟨k1, k2, k3⟩ := hK (σ • y)
    have e : (σ • y) ⬝ᵥ (P (Kh (σ • y)) *ᵥ (σ • y)) = y ⬝ᵥ (P (Kh (σ • y)) *ᵥ y) * σ ^ 2 := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    rw [e] at k2 k3
    exact ⟨k1, (le_div_iff₀ hσ2).2 k2, k3.imp id fun k => (eq_div_iff hσ2.ne').2 k⟩
  have key := h.integral_loss_eq hν' hT B hB (σ⁻¹ • μ)
  obtain ⟨iS, iT, iPr⟩ := h.integrable_terms hν' hT hB (σ⁻¹ • μ)
  have sc : ∀ e : m → ℝ, σ • (σ⁻¹ • μ + B *ᵥ e) = μ + σ • (B *ᵥ e) := fun e => by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have iF := (iS.sub (iT.const_mul 2)).add iPr
  have hle : ∫ e, (((P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e))) *ᵥ (σ⁻¹ • μ + B *ᵥ e)) ⬝ᵥ (V *ᵥ (P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e))) *ᵥ (σ⁻¹ • μ + B *ᵥ e)))
          - 2 * (V * P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e)))).trace + price V L P (fun y => Kh (σ • y)) (σ⁻¹ • μ + B *ᵥ e))
        + 2 * α * (V * P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e)))).trace) ∂stdNormal m ≤ ν * s / σ ^ 2 + C := by
    have := integral_mono (iF.add (iT.const_mul (2 * α))) (integrable_const (ν * s / σ ^ 2 + C)) fun e => by
      have p1 := (h.form_mem hT (σ⁻¹ • μ + B *ᵥ e)).2
      have p2 := hC (fun y => Kh (σ • y)) (σ⁻¹ • μ + B *ᵥ e) (hT (σ⁻¹ • μ + B *ᵥ e)).1
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith
    simpa using this
  have e1 := integral_add iF (iT.const_mul (2 * α))
  simp only [Pi.add_apply, Pi.sub_apply] at e1
  rw [e1] at hle
  -- the scaled loss
  have pt : ∀ e : m → ℝ, (μ + σ • (B *ᵥ e) - V *ᵥ (P (Kh (μ + σ • (B *ᵥ e))) *ᵥ (μ + σ • (B *ᵥ e))) - μ) ⬝ᵥ
        (V⁻¹ *ᵥ (μ + σ • (B *ᵥ e) - V *ᵥ (P (Kh (μ + σ • (B *ᵥ e))) *ᵥ (μ + σ • (B *ᵥ e))) - μ))
        + 2 * α * σ ^ 2 * (V * P (Kh (μ + σ • (B *ᵥ e)))).trace
      = σ ^ 2 * ((σ⁻¹ • μ + B *ᵥ e - V *ᵥ (P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e))) *ᵥ (σ⁻¹ • μ + B *ᵥ e)) - σ⁻¹ • μ) ⬝ᵥ
        (V⁻¹ *ᵥ (σ⁻¹ • μ + B *ᵥ e - V *ᵥ (P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e))) *ᵥ (σ⁻¹ • μ + B *ᵥ e)) - σ⁻¹ • μ))
        + 2 * α * (V * P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e)))).trace) := fun e => by
    have : μ + σ • (B *ᵥ e) - V *ᵥ (P (Kh (μ + σ • (B *ᵥ e))) *ᵥ (μ + σ • (B *ᵥ e))) - μ
        = σ • (σ⁻¹ • μ + B *ᵥ e - V *ᵥ (P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e))) *ᵥ (σ⁻¹ • μ + B *ᵥ e)) - σ⁻¹ • μ) := by
      rw [← sc e]
      simp only [mulVec_smul, smul_sub]
      rw [smul_smul σ σ⁻¹ μ, mul_inv_cancel₀ hσ.ne', one_smul]
    rw [this, sc e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  simp only [pt]
  rw [integral_const_mul]
  have iL : Integrable (fun e : m → ℝ => (σ⁻¹ • μ + B *ᵥ e - V *ᵥ (P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e))) *ᵥ (σ⁻¹ • μ + B *ᵥ e)) - σ⁻¹ • μ) ⬝ᵥ
        (V⁻¹ *ᵥ (σ⁻¹ • μ + B *ᵥ e - V *ᵥ (P (Kh (σ • (σ⁻¹ • μ + B *ᵥ e))) *ᵥ (σ⁻¹ • μ + B *ᵥ e)) - σ⁻¹ • μ))) (stdNormal m) :=
    h.integrable_loss hν' hT B hB (σ⁻¹ • μ)
  have e2 := integral_add iL (iT.const_mul (2 * α))
  rw [e2, key]
  have : σ ^ 2 * (Fintype.card n + C) + ν * s = σ ^ 2 * (Fintype.card n + (ν * s / σ ^ 2 + C)) := by field_simp; ring
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ hσ2.le
  linarith

end Estimated

section Models

variable {q : Type*} [Fintype q] [DecidableEq q] {X : Matrix n q ℝ}

/-- The volume form of `integral_loss_le_scaled`, averaged over the noise estimate `s`. -/
lemma integral_rate_aux {w : n → ℝ} (hw : ∀ j, 0 < w j) (hX : Function.Injective X.mulVec) (μ : n → ℝ) {σ ν : ℝ} (hσ : 0 < σ)
    (hν : 0 < ν) {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hs : ∀ᵐ s ∂ρ, 0 < s) (hsi : Integrable (fun s => s) ρ) (hsm : ∫ s, s ∂ρ ≤ σ ^ 2)
    {Kh : ℝ → (n → ℝ) → ℝ}
    (hK : ∀ s, 0 < s → ∀ y, IsRoot (fun κ => residK (diagonal (fun i => (w i)⁻¹) + κ • (1 : Matrix n n ℝ)) X) (ν * s) (Kh s y) y)
    {α C : ℝ} (hα : 0 ≤ α) (hC : ∀ (T : (n → ℝ) → ℝ) y, 0 ≤ T y →
      price (diagonal fun i => (w i)⁻¹) 1 (fun κ => residK (diagonal (fun i => (w i)⁻¹) + κ • (1 : Matrix n n ℝ)) X) T y
        ≤ C + 2 * (1 - α) * ((diagonal fun i => (w i)⁻¹) * residK (diagonal (fun i => (w i)⁻¹) + T y • (1 : Matrix n n ℝ)) X).trace) :
    ∫ s, ∫ e, ((∑ j, w j * (rate w X (Kh s fun i => μ i + σ * e i / √(w i)) (fun i => μ i + σ * e i / √(w i)) j - μ j) ^ 2)
        + 2 * α * σ ^ 2 * ∑ j, pull w X (Kh s fun i => μ i + σ * e i / √(w i)) j) ∂stdNormal n ∂ρ
      ≤ σ ^ 2 * (Fintype.card n + ν + C) := by
  have hV : (diagonal fun i => (w i)⁻¹ : Matrix n n ℝ).PosDef := PosDef.diagonal fun i => inv_pos.2 (hw i)
  have h := isFamily_residK (X := X) hV PosDef.one hX
  set B : Matrix n n ℝ := diagonal fun i => (√(w i))⁻¹ with hBd
  have hB : B * Bᵀ = diagonal fun i => (w i)⁻¹ := by
    rw [hBd, diagonal_transpose, diagonal_mul_diagonal]
    congr 1; funext i; rw [← mul_inv, Real.mul_self_sqrt (hw i).le]
  have hy : ∀ e : n → ℝ, (fun i => μ i + σ * e i / √(w i)) = μ + σ • (B *ᵥ e) := fun e => by
    funext i; simp [hBd, mulVec_diagonal]; ring
  have hVi : (diagonal fun i => (w i)⁻¹ : Matrix n n ℝ)⁻¹ = diagonal w := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hw i).ne'
  have pt : ∀ s (e : n → ℝ), (∑ j, w j * (rate w X (Kh s fun i => μ i + σ * e i / √(w i)) (fun i => μ i + σ * e i / √(w i)) j - μ j) ^ 2)
        + 2 * α * σ ^ 2 * ∑ j, pull w X (Kh s fun i => μ i + σ * e i / √(w i)) j
      = (μ + σ • (B *ᵥ e) - (diagonal fun i => (w i)⁻¹) *ᵥ
          (residK (diagonal (fun i => (w i)⁻¹) + Kh s (μ + σ • (B *ᵥ e)) • (1 : Matrix n n ℝ)) X *ᵥ (μ + σ • (B *ᵥ e))) - μ) ⬝ᵥ
        ((diagonal fun i => (w i)⁻¹)⁻¹ *ᵥ (μ + σ • (B *ᵥ e) - (diagonal fun i => (w i)⁻¹) *ᵥ
          (residK (diagonal (fun i => (w i)⁻¹) + Kh s (μ + σ • (B *ᵥ e)) • (1 : Matrix n n ℝ)) X *ᵥ (μ + σ • (B *ᵥ e))) - μ))
        + 2 * α * σ ^ 2 * ((diagonal fun i => (w i)⁻¹)
          * residK (diagonal (fun i => (w i)⁻¹) + Kh s (μ + σ • (B *ᵥ e)) • (1 : Matrix n n ℝ)) X).trace := fun s e => by
    rw [hy e, hVi]
    congr 1
    · simp only [dotProduct, mulVec_diagonal, rate, Pi.sub_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [div_eq_inv_mul]; ring
    · congr 1
      simp only [trace, diag_apply, diagonal_mul, pull]
      exact sum_congr rfl fun j _ => div_eq_inv_mul _ _
  simp only [pt]
  refine (integral_mono_of_nonneg (g := fun s => σ ^ 2 * (Fintype.card n + C) + ν * s) ?_ ?_ ?_).trans ?_
  · filter_upwards [hs] with s hs
    refine integral_nonneg fun e => ?_
    rw [← pt]
    refine add_nonneg (sum_nonneg fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) ?_
    refine mul_nonneg (by positivity) (sum_nonneg fun j _ => div_nonneg ?_ (hw j).le)
    have := h.form_nonneg' (hK s hs (fun i => μ i + σ * e i / √(w i))).1 (Pi.single j 1)
    simpa using this
  · exact (integrable_const _).add (hsi.const_mul ν)
  · filter_upwards [hs] with s hs
    exact h.integral_loss_le_scaled hν B hB μ hσ hs (hK s hs) hC
  · rw [integral_add (integrable_const _) (hsi.const_mul ν), integral_const_mul ν]
    have := mul_le_mul_of_nonneg_left hsm hν.le
    simp only [integral_const, probReal_univ, one_smul]
    linarith
/-- **Credibility with the Fay–Herriot `τ̂²`, everything from the data, normal own means.** Volumes `w`, any levels `μ`, own means
`μⱼ + σeⱼ/√wⱼ`, noise estimate `s > 0` independent of them with mean at most `σ²`, `κ̂` the root of
`Σⱼ(yⱼ − m)²/(1/wⱼ + κ) = νs` (cut at zero). Total error in volume weights at most `σ²(J + ν + 2)`, with
`ν = J − 1` at most `σ²(2J + 1)`: about twice own experience (`σ²J`), for all volumes and all levels. -/
theorem integral_rate_le {w : n → ℝ} (hw : ∀ j, 0 < w j) (hX : Function.Injective X.mulVec) (μ : n → ℝ) {σ ν : ℝ} (hσ : 0 < σ)
    (hν : 0 < ν) {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hs : ∀ᵐ s ∂ρ, 0 < s) (hsi : Integrable (fun s => s) ρ) (hsm : ∫ s, s ∂ρ ≤ σ ^ 2)
    {Kh : ℝ → (n → ℝ) → ℝ}
    (hK : ∀ s, 0 < s → ∀ y, IsRoot (fun κ => residK (diagonal (fun i => (w i)⁻¹) + κ • (1 : Matrix n n ℝ)) X) (ν * s) (Kh s y) y) :
    ∫ s, ∫ e, ∑ j, w j * (rate w X (Kh s fun i => μ i + σ * e i / √(w i)) (fun i => μ i + σ * e i / √(w i)) j - μ j) ^ 2 ∂stdNormal n ∂ρ
      ≤ σ ^ 2 * (Fintype.card n + ν + 2) := by
  have hV : (diagonal fun i => (w i)⁻¹ : Matrix n n ℝ).PosDef := PosDef.diagonal fun i => inv_pos.2 (hw i)
  have h := isFamily_residK (X := X) hV PosDef.one hX
  have hKp : ∀ t : ℝ, 0 ≤ t → ((diagonal fun i => (w i)⁻¹ : Matrix n n ℝ) + t • (1 : Matrix n n ℝ)).PosDef := fun t ht =>
    hV.add_posSemidef (PosDef.one.posSemidef.smul ht)
  have := integral_rate_aux hw hX μ hσ hν hs hsi hsm hK (α := 0) (C := 2) le_rfl fun T y ht => by
    have p1 := (h.price_mem ht).2
    have p2 := h.price_le_trace (residK_transpose transpose_one X) (residK_mul_mul_residK_of hX PosDef.one PosDef.one)
      (fun t ht => residK_mul_mul_residK_of hX (hKp t ht) PosDef.one) (fun t ht => residK_mul_mul_residK_of hX PosDef.one (hKp t ht)) ht
    linarith
  simpa using this

/-- **When it is better than own experience.** As `integral_rate_le`, with the total pull kept: error plus `2σ²·Σ pullⱼ` is at most `σ²(J + ν + 4)`,
so Fay–Herriot credibility beats own experience whenever the mean total pull exceeds `ν/2 + 2` cohorts. -/
theorem integral_rate_add_pull_le {w : n → ℝ} (hw : ∀ j, 0 < w j) (hX : Function.Injective X.mulVec) (μ : n → ℝ) {σ ν : ℝ} (hσ : 0 < σ)
    (hν : 0 < ν) {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hs : ∀ᵐ s ∂ρ, 0 < s) (hsi : Integrable (fun s => s) ρ) (hsm : ∫ s, s ∂ρ ≤ σ ^ 2)
    {Kh : ℝ → (n → ℝ) → ℝ}
    (hK : ∀ s, 0 < s → ∀ y, IsRoot (fun κ => residK (diagonal (fun i => (w i)⁻¹) + κ • (1 : Matrix n n ℝ)) X) (ν * s) (Kh s y) y) :
    ∫ s, ∫ e, ((∑ j, w j * (rate w X (Kh s fun i => μ i + σ * e i / √(w i)) (fun i => μ i + σ * e i / √(w i)) j - μ j) ^ 2)
        + 2 * σ ^ 2 * ∑ j, pull w X (Kh s fun i => μ i + σ * e i / √(w i)) j) ∂stdNormal n ∂ρ
      ≤ σ ^ 2 * (Fintype.card n + ν + 4) := by
  have hV : (diagonal fun i => (w i)⁻¹ : Matrix n n ℝ).PosDef := PosDef.diagonal fun i => inv_pos.2 (hw i)
  have h := isFamily_residK (X := X) hV PosDef.one hX
  have := integral_rate_aux hw hX μ hσ hν hs hsi hsm hK (α := 1) (C := 4) zero_le_one fun T y ht => by
    have p1 := (h.price_mem ht).2
    linarith
  simpa using this

end Models

end Credibility.SpreadPrice
