import Credibility.Selection.CrossFit
/-!
# Choosing between rules costs only the noise they disagree on (distribution-free)

Not in the thesis: an extension (`notes/model-comparison.md` §5, Finding 125; part F).
A set `A` of rules, each a vector of predictions `p`, is scored on held-out averages `X` by
`|p - X|² = Σⱼ vⱼ(pⱼ - Xⱼ)²` (`wdist`), while the aim is a target `m` (next year's levels, say).
The chosen rule `p̂` scores no worse than some rule `p*` of `A` (the best one, say).

* **Claim 1** (`sqrt_wdist_le`), in every data set: `√L(p̂) ≤ √L(p*) + 2|P(X - m)|`, `L(p) = |p - m|²`,
  `P` the projection (in the weights `v`) on the span of the differences of the rules (`dirs`).
  The factor `2` cannot be lowered (`sqrt_wdist_le_sharp`).
* **Claim 2** (`integral_wdist_choice_le_periods`), second moments only: over `n` periods with own
  noise at most `s²/(vⱼW)`, a common shock of variance `c` and levels `μ` in the scored periods,
  `E L(p̂) ≤ (√L(p*) + 2√(r s²/(Wn) + c|P1|²/n + |P(μ - m)|²))²`, `r` the dimension of the span.
  `integral_disagree_le` has it for any noise covariance bounded in the same form.
* **Balance** (`forall_wdist_le_add_const_iff`): if all rules have the same weighted mean `Σⱼ vⱼpⱼ`,
  a common shift of the held-out data does not change which rules are chosen, and `P1 = 0`
  (`disagree_add_const`). If two rules' means differ, some shift puts either one first
  (`exists_shift_wdist_lt`).

In Claim 2 the rules are fixed numbers: read it conditionally on the data they were fitted on.
The expectation of the loss is Lean's integral, which is `0` for a non-integrable function; the
bound inside it holds for every outcome (Claim 1), so for a measurable choice nothing is hidden.
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Credibility
namespace ModelChoice

/-! ### The inner-product lemma -/

/-- If `p` is at least as close to `x` as `q` is, and `p - q ∈ U`, then
`‖p - m‖ ≤ ‖q - m‖ + 2‖P_U (x - m)‖` for every `m`. -/
theorem norm_sub_le_add_two_mul_norm_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] {p q x : E}
    (hU : p - q ∈ U) (h : ‖p - x‖ ≤ ‖q - x‖) (m : E) :
    ‖p - m‖ ≤ ‖q - m‖ + 2 * ‖U.starProjection (x - m)‖ := by
  set a := p - m with ha
  set b := q - m with hb
  set z := x - m with hz
  have hab : a - b = p - q := by simp [ha, hb]
  have h1 : ‖a - z‖ ^ 2 ≤ ‖b - z‖ ^ 2 := by
    have e1 : a - z = p - x := by simp [ha, hz]
    have e2 : b - z = q - x := by simp [hb, hz]
    rw [e1, e2]; gcongr
  rw [norm_sub_sq_real a z, norm_sub_sq_real b z] at h1
  have h2 : ⟪a - b, z⟫_ℝ = ⟪a - b, U.starProjection z⟫_ℝ := by
    have hm : a - b ∈ U := hab ▸ hU
    rw [← U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr hm]
  have h3 : ⟪a - b, U.starProjection z⟫_ℝ ≤ (‖a‖ + ‖b‖) * ‖U.starProjection z‖ :=
    (real_inner_le_norm _ _).trans (by gcongr; exact norm_sub_le _ _)
  rw [← h2, inner_sub_left] at h3
  by_contra hc
  push Not at hc
  have hP := norm_nonneg (U.starProjection z)
  have hB := norm_nonneg b
  have hs : 0 < ‖a‖ + ‖b‖ := by linarith
  nlinarith [mul_pos hs (sub_pos.mpr hc)]

variable {J : Type*} [Fintype J]

/-! ### Rules, scores and the directions in which the rules disagree -/

/-- The weighted squared distance `|p - x|² = Σⱼ vⱼ(pⱼ - xⱼ)²`: a score when `x` is held-out data,
a loss when `x` is the target. -/
def wdist (v p x : J → ℝ) : ℝ := ∑ j, v j * (p j - x j) ^ 2

/-- `CrossFit.score` at an outcome is this distance (so is `CrossFit.loss`). -/
lemma score_eq_wdist {Ω : Type*} (w : J → ℝ)
    (ph x : J → Ω → ℝ) (ω : Ω) :
    CrossFit.score w ph x ω = wdist w (fun j => ph j ω) fun j => x j ω := rfl

/-- Coordinates `√vⱼ xⱼ`, in which the weighted norm is the Euclidean one. -/
noncomputable def emb (v x : J → ℝ) : EuclideanSpace ℝ J := WithLp.toLp 2 fun j => √(v j) * x j

/-- The span of the differences of the rules in `A` (in the coordinates `emb`). -/
noncomputable def dirs (v : J → ℝ) (A : Set (J → ℝ)) : Submodule ℝ (EuclideanSpace ℝ J) :=
  vectorSpan ℝ (emb v '' A)

/-- `|P x|²`: the squared weighted length of the part of `x` that the rules in `A` disagree on. -/
noncomputable def disagree (v : J → ℝ) (A : Set (J → ℝ)) (x : J → ℝ) : ℝ :=
  ‖(dirs v A).starProjection (emb v x)‖ ^ 2

omit [Fintype J] in
lemma emb_sub (v x y : J → ℝ) : emb v (x - y) = emb v x - emb v y := by
  ext j; simp [emb, mul_sub]

omit [Fintype J] in
lemma emb_add (v x y : J → ℝ) : emb v (x + y) = emb v x + emb v y := by
  ext j; simp [emb, mul_add]

lemma norm_emb_sub_sq {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) (p x : J → ℝ) :
    ‖emb v p - emb v x‖ ^ 2 = wdist v p x := by
  rw [← emb_sub, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ => by
    simp [emb, mul_pow, Real.sq_sqrt (hv j)]

lemma sqrt_wdist {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) (p x : J → ℝ) :
    √(wdist v p x) = ‖emb v p - emb v x‖ := by
  rw [← norm_emb_sub_sq hv, Real.sqrt_sq (norm_nonneg _)]

lemma wdist_nonneg {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) (p x : J → ℝ) : 0 ≤ wdist v p x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (sq_nonneg _)

lemma disagree_nonneg (v : J → ℝ) (A : Set (J → ℝ)) (x : J → ℝ) : 0 ≤ disagree v A x :=
  sq_nonneg _

/-- The part the rules disagree on is at most the whole: `|P x|² ≤ Σⱼ vⱼxⱼ²`. For `x = 1` and
volume shares it is at most `1`. -/
theorem disagree_le {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) (A : Set (J → ℝ)) (x : J → ℝ) :
    disagree v A x ≤ ∑ j, v j * x j ^ 2 := by
  have h : ‖emb v x‖ ^ 2 = ∑ j, v j * x j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by simp [emb, mul_pow, Real.sq_sqrt (hv j)]
  rw [← h, disagree]
  gcongr
  exact Submodule.norm_starProjection_apply_le _ _

/-- At most as many directions as cohorts. -/
theorem finrank_dirs_le_card (v : J → ℝ) (A : Set (J → ℝ)) :
    Module.finrank ℝ (dirs v A) ≤ Fintype.card J := by
  simpa using Submodule.finrank_le (dirs v A)

/-- A list of `k + 1` rules disagrees in at most `k` directions. -/
theorem finrank_dirs_range_le {ι : Type*} [Fintype ι] (v : J → ℝ) (p : ι → J → ℝ) {k : ℕ}
    (hk : Fintype.card ι = k + 1) : Module.finrank ℝ (dirs v (Set.range p)) ≤ k := by
  rw [dirs, ← Set.range_comp]
  exact finrank_vectorSpan_range_le ℝ _ hk

/-- **Choosing by the total score over periods is choosing by the distance to the average**:
`Σₜ |p - xₜ|² = n|p - x̄|² + Σₜ |x̄ - xₜ|²`, and the last term is the same for every rule. -/
theorem sum_wdist_periods {T : Type*} [Fintype T] [Nonempty T] (v p : J → ℝ) (x : T → J → ℝ) :
    ∑ t, wdist v p (x t)
      = Fintype.card T * wdist v p (fun j => (Fintype.card T : ℝ)⁻¹ * ∑ t, x t j)
        + ∑ t, wdist v (fun j => (Fintype.card T : ℝ)⁻¹ * ∑ t, x t j) (x t) := by
  have hn : (Fintype.card T : ℝ) ≠ 0 := by simp
  simp only [wdist]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset T)), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  set S := ∑ t, x t j with hS
  have e : ∀ a : ℝ, ∑ t, (a - x t j) ^ 2 = Fintype.card T * a ^ 2 - 2 * a * S + ∑ t, x t j ^ 2 := by
    intro a
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS]
    simp
  rw [e, e]
  field_simp
  ring

/-! ### Claim 1: every data set -/

/-- **Choosing costs only what the rules disagree on, in every data set.** For any set `A` of rules,
if `p̂ ∈ A` scores no worse on `X` than `p* ∈ A`, then for every target `m`

`√L(p̂) ≤ √L(p*) + 2|P(X - m)|`, `L(p) = Σⱼ vⱼ(pⱼ - mⱼ)²`. No probability is involved. -/
theorem sqrt_wdist_le {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) {A : Set (J → ℝ)} {ph ps X : J → ℝ}
    (hph : ph ∈ A) (hps : ps ∈ A) (hmin : wdist v ph X ≤ wdist v ps X) (m : J → ℝ) :
    √(wdist v ph m) ≤ √(wdist v ps m) + 2 * √(disagree v A (X - m)) := by
  rw [sqrt_wdist hv, sqrt_wdist hv, disagree, Real.sqrt_sq (norm_nonneg _), emb_sub]
  refine norm_sub_le_add_two_mul_norm_starProjection (dirs v A) ?_ ?_ _
  · exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ hph) (Set.mem_image_of_mem _ hps)
  · rw [← sqrt_wdist hv, ← sqrt_wdist hv]
    exact Real.sqrt_le_sqrt hmin

/-- **The bound is sharp**: for every size `b ≥ 0` of the best loss and `N ≥ 0` of the noise there are
two rules (one cohort, target `0`) with equality. -/
theorem sqrt_wdist_le_sharp {b N : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N) :
    ∃ ph ps X : Unit → ℝ, wdist 1 ph X ≤ wdist 1 ps X ∧ wdist 1 ps 0 ≤ wdist 1 ph 0 ∧
      √(wdist 1 ps 0) = b ∧ √(disagree 1 {ph, ps} (X - 0)) = N ∧
      √(wdist 1 ph 0) = √(wdist 1 ps 0) + 2 * √(disagree 1 {ph, ps} (X - 0)) := by
  have h1 : ∀ j : Unit, (0 : ℝ) ≤ (1 : Unit → ℝ) j := fun _ => zero_le_one
  set ph : Unit → ℝ := fun _ => -(b + 2 * N) with hph
  set ps : Unit → ℝ := fun _ => b with hps
  set X : Unit → ℝ := fun _ => -N with hX
  have hmin : wdist 1 ph X ≤ wdist 1 ps X := by
    simp only [wdist, hph, hps, hX, Pi.one_apply, Finset.univ_unique, Finset.sum_singleton]
    apply le_of_eq; ring
  have eb : √(wdist 1 ps 0) = b := by simp [wdist, hps, Real.sqrt_sq hb]
  have eh : √(wdist 1 ph 0) = b + 2 * N := by
    simp only [wdist, hph, Pi.one_apply, Finset.univ_unique, Finset.sum_singleton, Pi.zero_apply,
      sub_zero, one_mul, neg_sq]
    exact Real.sqrt_sq (by positivity)
  have hle : √(disagree 1 {ph, ps} (X - 0)) ≤ N := by
    refine Real.sqrt_le_iff.mpr ⟨hN, (disagree_le h1 _ _).trans (le_of_eq ?_)⟩
    simp [hX]
  have hge := sqrt_wdist_le h1 (A := {ph, ps}) (by simp) (by simp) hmin 0
  rw [eb, eh] at hge
  have eN : √(disagree 1 {ph, ps} (X - 0)) = N := by linarith
  refine ⟨ph, ps, X, hmin, ?_, eb, eN, by rw [eN, eb, eh]⟩
  rw [← Real.sqrt_le_sqrt_iff (wdist_nonneg h1 _ _), eb, eh]
  linarith

/-! ### Balance: a common shift of the held-out data -/

/-- A common shift `a` moves the score of `p` by `-2a Σⱼ vⱼpⱼ` and a term equal for all rules. -/
lemma wdist_add_const (v p X : J → ℝ) (a : ℝ) :
    wdist v p (X + fun _ => a)
      = wdist v p X - 2 * a * ∑ j, v j * p j + ∑ j, v j * (2 * a * X j + a ^ 2) := by
  simp only [wdist, Pi.add_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- With equal weighted means, a common shift does not change the comparison of two rules. -/
theorem wdist_add_const_le_iff {v p q : J → ℝ} (hbal : ∑ j, v j * p j = ∑ j, v j * q j)
    (X : J → ℝ) (a : ℝ) :
    wdist v p (X + fun _ => a) ≤ wdist v q (X + fun _ => a) ↔ wdist v p X ≤ wdist v q X := by
  rw [wdist_add_const, wdist_add_const, hbal]
  constructor <;> intro h <;> linarith

/-- **Balanced rules: a common shift does not change which rules are chosen.** If all rules in `A`
have the same weighted mean `Σⱼ vⱼpⱼ = B`, then `p` is best in `A` on `X + a` iff it is on `X`, in
every data set. -/
theorem forall_wdist_le_add_const_iff {v : J → ℝ} {A : Set (J → ℝ)} {B : ℝ}
    (hbal : ∀ q ∈ A, ∑ j, v j * q j = B) {p : J → ℝ} (hp : p ∈ A) (X : J → ℝ) (a : ℝ) :
    (∀ q ∈ A, wdist v p (X + fun _ => a) ≤ wdist v q (X + fun _ => a))
      ↔ ∀ q ∈ A, wdist v p X ≤ wdist v q X :=
  forall₂_congr fun q hq => wdist_add_const_le_iff ((hbal p hp).trans (hbal q hq).symm) X a

/-- **Without balance the shift decides**: if two rules' weighted means differ, then on any data
some common shift puts the first strictly ahead (and, exchanging them, another the second). -/
theorem exists_shift_wdist_lt {v p q : J → ℝ} (h : ∑ j, v j * p j ≠ ∑ j, v j * q j)
    (X : J → ℝ) : ∃ a : ℝ, wdist v p (X + fun _ => a) < wdist v q (X + fun _ => a) := by
  have hd := sub_ne_zero.mpr h
  refine ⟨(wdist v p X - wdist v q X + 1) / (2 * (∑ j, v j * p j - ∑ j, v j * q j)), ?_⟩
  set a := (wdist v p X - wdist v q X + 1) / (2 * (∑ j, v j * p j - ∑ j, v j * q j)) with ha
  have e : 2 * a * (∑ j, v j * p j - ∑ j, v j * q j) = wdist v p X - wdist v q X + 1 := by
    rw [ha]; field_simp
  rw [wdist_add_const, wdist_add_const]
  linarith

/-- With balanced rules a common shift is orthogonal to every difference of rules. -/
lemma starProjection_emb_const {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) {A : Set (J → ℝ)} {B : ℝ}
    (hbal : ∀ q ∈ A, ∑ j, v j * q j = B) (a : ℝ) :
    (dirs v A).starProjection (emb v fun _ => a) = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff]
  suffices h : dirs v A ≤ (ℝ ∙ emb v fun _ => a)ᗮ by
    exact (Submodule.le_orthogonal_iff_le_orthogonal.mp h) (Submodule.mem_span_singleton_self _)
  rw [dirs, vectorSpan_def, Submodule.span_le]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
  change ⟪emb v fun _ => a, emb v p - emb v q⟫_ℝ = 0
  rw [← emb_sub]
  have : ∑ j, v j * (p j - q j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hbal p hp, hbal q hq, sub_self]
  calc ⟪emb v fun _ => a, emb v (p - q)⟫_ℝ = ∑ j, a * (v j * (p j - q j)) := by
        simp only [emb, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.sub_apply]
        exact Finset.sum_congr rfl fun j _ => by
          linear_combination a * (p j - q j) * Real.mul_self_sqrt (hv j)
    _ = 0 := by rw [← Finset.mul_sum, this, mul_zero]

/-- **Balanced rules: `P1 = 0`.** A common shift drops out of what the rules disagree on. -/
theorem disagree_add_const {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) {A : Set (J → ℝ)} {B : ℝ}
    (hbal : ∀ q ∈ A, ∑ j, v j * q j = B) (x : J → ℝ) (a : ℝ) :
    disagree v A (x + fun _ => a) = disagree v A x := by
  rw [disagree, emb_add, map_add, starProjection_emb_const hv hbal, add_zero, disagree]

lemma disagree_const {v : J → ℝ} (hv : ∀ j, 0 ≤ v j) {A : Set (J → ℝ)} {B : ℝ}
    (hbal : ∀ q ∈ A, ∑ j, v j * q j = B) (a : ℝ) : disagree v A (fun _ => a) = 0 := by
  rw [disagree, starProjection_emb_const hv hbal, norm_zero, sq, mul_zero]

/-! ### Claim 2: the expected form, second moments only -/

/-- `|P x|²` as a sum of squared linear forms, one per direction. -/
lemma disagree_eq_sum (v : J → ℝ) (A : Set (J → ℝ)) (x : J → ℝ) :
    disagree v A x = ∑ i, (∑ j, √(v j) * (stdOrthonormalBasis ℝ (dirs v A) i).1 j * x j) ^ 2 := by
  set b := stdOrthonormalBasis ℝ (dirs v A)
  have h := b.sum_sq_norm_inner_right ((dirs v A).orthogonalProjectionOnto (emb v x))
  rw [disagree, Submodule.starProjection_apply, Submodule.norm_coe, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  congr 1
  simp only [emb, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma integrable_disagree (v : J → ℝ) (A : Set (J → ℝ)) {Z : J → Ω → ℝ}
    (hZ : ∀ j, MemLp (Z j) 2 P) : Integrable (fun ω => disagree v A fun j => Z j ω) P := by
  simp only [disagree_eq_sum]
  exact integrable_finsetSum _ fun i _ =>
    (memLp_finsetSum _ fun j _ => (hZ j).const_mul _).integrable_sq

/-- **What the rules disagree on, in mean**, for any noise with second moments. If `η` has mean `0`
and `Σᵢⱼ uᵢuⱼE[ηᵢηⱼ] ≤ a Σⱼ uⱼ²/vⱼ + c(Σⱼ uⱼ)²` for all `u` (own noise plus a common shock), then for
every fixed `d` (a change), with `r` the number of directions,

`E|P(η + d)|² ≤ r a + c|P1|² + |P d|²`. -/
theorem integral_disagree_le [IsProbabilityMeasure P] {v : J → ℝ} (hv : ∀ j, 0 < v j)
    (A : Set (J → ℝ)) {η : J → Ω → ℝ} (hη : ∀ j, MemLp (η j) 2 P) (hm : ∀ j, P[η j] = 0)
    {a c : ℝ} (hcov : ∀ u : J → ℝ, ∑ j, ∑ k, u j * u k * P[fun ω => η j ω * η k ω]
      ≤ a * ∑ j, u j ^ 2 / v j + c * (∑ j, u j) ^ 2) (d : J → ℝ) :
    P[fun ω => disagree v A fun j => η j ω + d j]
      ≤ Module.finrank ℝ (dirs v A) * a + c * disagree v A (fun _ => 1) + disagree v A d := by
  set b := stdOrthonormalBasis ℝ (dirs v A) with hb
  set u : Fin (Module.finrank ℝ (dirs v A)) → J → ℝ := fun i j => √(v j) * (b i).1 j with hu
  have hexp : ∀ x, disagree v A x = ∑ i, (∑ j, u i j * x j) ^ 2 := disagree_eq_sum v A
  have hF : ∀ i, MemLp (fun ω => ∑ j, u i j * η j ω) 2 P := fun i =>
    memLp_finsetSum _ fun j _ => (hη j).const_mul _
  -- one direction
  have hone : ∀ i, P[fun ω => (∑ j, u i j * (η j ω + d j)) ^ 2]
      ≤ a + c * (∑ j, u i j * 1) ^ 2 + (∑ j, u i j * d j) ^ 2 := fun i => by
    set D := ∑ j, u i j * d j
    have hpt : (fun ω => (∑ j, u i j * (η j ω + d j)) ^ 2)
        = fun ω => ((∑ j, u i j * η j ω) ^ 2 + 2 * D * ∑ j, u i j * η j ω) + D ^ 2 := by
      funext ω
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    have i1 := (hF i).integrable_sq
    have i2 := ((hF i).integrable (by norm_num)).const_mul (2 * D)
    have h0 : P[fun ω => ∑ j, u i j * η j ω] = 0 := by
      rw [integral_finsetSum _ fun j _ => ((hη j).integrable (by norm_num)).const_mul _]
      simp [integral_const_mul, hm]
    have hsq : P[fun ω => (∑ j, u i j * η j ω) ^ 2]
        = ∑ j, ∑ k, u i j * u i k * P[fun ω => η j ω * η k ω] := by
      have hI : ∀ j k, Integrable (fun ω => u i j * u i k * (η j ω * η k ω)) P := fun j k =>
        ((hη j).integrable_mul (hη k)).const_mul _
      have : (fun ω => (∑ j, u i j * η j ω) ^ 2)
          = fun ω => ∑ j, ∑ k, u i j * u i k * (η j ω * η k ω) := by
        funext ω
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [this, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hI j k]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => hI j k]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    have hunit : ∑ j, u i j ^ 2 / v j = 1 := by
      have h1 : ‖(b i).1‖ ^ 2 = 1 := by
        rw [Submodule.norm_coe, b.orthonormal.1 i, one_pow]
      rw [← h1, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hu, mul_pow, Real.sq_sqrt (hv j).le, mul_div_cancel_left₀ _ (hv j).ne',
        Real.norm_eq_abs, sq_abs]
    have e1 : P[fun ω => ((∑ j, u i j * η j ω) ^ 2 + 2 * D * ∑ j, u i j * η j ω) + D ^ 2]
        = P[fun ω => (∑ j, u i j * η j ω) ^ 2 + 2 * D * ∑ j, u i j * η j ω]
          + P[fun _ => D ^ 2] := integral_add (i1.add i2) (integrable_const _)
    have e2 : P[fun ω => (∑ j, u i j * η j ω) ^ 2 + 2 * D * ∑ j, u i j * η j ω]
        = P[fun ω => (∑ j, u i j * η j ω) ^ 2] + P[fun ω => 2 * D * ∑ j, u i j * η j ω] :=
      integral_add i1 i2
    have h := hcov (u i)
    rw [hunit, mul_one] at h
    rw [hpt, e1, e2, integral_const_mul, h0, hsq]
    simp only [mul_one, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    linarith
  simp only [hexp]
  rw [integral_finsetSum _ fun i _ => by
    exact (memLp_finsetSum _ fun j _ =>
      ((hη j).add (memLp_const (d j))).const_mul (u i j)).integrable_sq]
  refine (Finset.sum_le_sum fun i _ => hone i).trans (le_of_eq ?_)
  simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- **From every data set to the mean**: a chosen rule's expected loss, for any random `X` with
second moments: `E L(p̂) ≤ (√L(p*) + 2√(E|P(X - m)|²))²`. -/
theorem integral_wdist_choice_le [IsProbabilityMeasure P] {v : J → ℝ} (hv : ∀ j, 0 ≤ v j)
    {A : Set (J → ℝ)} {X : J → Ω → ℝ} (hX : ∀ j, MemLp (X j) 2 P) {ph : Ω → J → ℝ} {ps : J → ℝ}
    (hph : ∀ ω, ph ω ∈ A) (hps : ps ∈ A)
    (hmin : ∀ ω, wdist v (ph ω) (fun j => X j ω) ≤ wdist v ps (fun j => X j ω)) (m : J → ℝ) :
    P[fun ω => wdist v (ph ω) m]
      ≤ (√(wdist v ps m) + 2 * √(P[fun ω => disagree v A fun j => X j ω - m j])) ^ 2 := by
  set l := √(wdist v ps m) with hl
  set D : Ω → ℝ := fun ω => disagree v A fun j => X j ω - m j with hD
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => disagree_nonneg _ _ _
  have iD : Integrable D P :=
    integrable_disagree v A fun j => (hX j).sub (memLp_const (m j))
  have hN : MemLp (fun ω => √(D ω)) 2 P := by
    rw [memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable iD.aestronglyMeasurable)]
    exact iD.congr (.of_forall fun ω => (Real.sq_sqrt (hD0 ω)).symm)
  have iN : Integrable (fun ω => √(D ω)) P := hN.integrable (by norm_num)
  -- Jensen
  have hJ : P[fun ω => √(D ω)] ≤ √(P[D]) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h := variance_nonneg (fun ω => √(D ω)) P
    rw [variance_eq_sub hN] at h
    have e : P[(fun ω => √(D ω)) ^ 2] = P[D] :=
      integral_congr_ae (.of_forall fun ω => Real.sq_sqrt (hD0 ω))
    rw [e] at h
    linarith
  have hpt : ∀ ω, wdist v (ph ω) m ≤ l ^ 2 + 4 * l * √(D ω) + 4 * D ω := fun ω => by
    have h := sqrt_wdist_le hv (hph ω) hps (hmin ω) m
    have h' : √(wdist v (ph ω) m) ≤ l + 2 * √(D ω) := h
    calc wdist v (ph ω) m = √(wdist v (ph ω) m) ^ 2 := (Real.sq_sqrt (wdist_nonneg hv _ _)).symm
      _ ≤ (l + 2 * √(D ω)) ^ 2 := by gcongr
      _ = _ := by linear_combination 4 * Real.sq_sqrt (hD0 ω)
  have i1 : Integrable (fun ω => l ^ 2 + 4 * l * √(D ω)) P :=
    (integrable_const _).add (iN.const_mul _)
  have e1 : P[fun ω => l ^ 2 + 4 * l * √(D ω) + 4 * D ω]
      = P[fun ω => l ^ 2 + 4 * l * √(D ω)] + P[fun ω => 4 * D ω] :=
    integral_add i1 (iD.const_mul 4)
  have e2 : P[fun ω => l ^ 2 + 4 * l * √(D ω)] = P[fun _ => l ^ 2] + P[fun ω => 4 * l * √(D ω)] :=
    integral_add (integrable_const _) (iN.const_mul _)
  refine (integral_mono_of_nonneg (.of_forall fun ω => wdist_nonneg hv _ _)
    (i1.add (iD.const_mul 4)) (.of_forall hpt)).trans ?_
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hs : √(P[D]) ^ 2 = P[D] := Real.sq_sqrt (integral_nonneg hD0)
  calc P[fun ω => l ^ 2 + 4 * l * √(D ω) + 4 * D ω]
      = l ^ 2 + 4 * l * P[fun ω => √(D ω)] + 4 * P[D] := by
        rw [e1, e2, integral_const_mul, integral_const_mul]; simp
    _ ≤ l ^ 2 + 4 * l * √(P[D]) + 4 * P[D] := by gcongr
    _ = (l + 2 * √(P[D])) ^ 2 := by linear_combination -4 * hs

section Periods

variable {T : Type*} [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq J]

/-- The average over the periods of noise that is uncorrelated between periods, with own variance
`sⱼ²/(vⱼW)`, `sⱼ² ≤ s²`, and a common shock of variance `c`, satisfies the covariance condition of
`integral_disagree_le` with `a = s²/(Wn)` and `c/n`. -/
lemma avg_cov_le {v : J → ℝ} (hv : ∀ j, 0 < v j) {W s2 c : ℝ} (hW : 0 < W) {sj2 : J → ℝ}
    (hs : ∀ j, sj2 j ≤ s2) {ε : T → J → Ω → ℝ} (hε : ∀ t j, MemLp (ε t j) 2 P)
    (hcov : ∀ t t' j k, P[fun ω => ε t j ω * ε t' k ω]
      = if t = t' then (if j = k then sj2 j / (v j * W) else 0) + c else 0) (u : J → ℝ) :
    ∑ j, ∑ k, u j * u k * P[fun ω => ((Fintype.card T : ℝ)⁻¹ * ∑ t, ε t j ω)
        * ((Fintype.card T : ℝ)⁻¹ * ∑ t, ε t k ω)]
      ≤ s2 / (W * Fintype.card T) * ∑ j, u j ^ 2 / v j + c / Fintype.card T * (∑ j, u j) ^ 2 := by
  set n : ℝ := (Fintype.card T : ℝ) with hn
  have hn0 : 0 < n := by simp [hn, Fintype.card_pos]
  have hE : ∀ j k, P[fun ω => (n⁻¹ * ∑ t, ε t j ω) * (n⁻¹ * ∑ t, ε t k ω)]
      = n⁻¹ * ((if j = k then sj2 j / (v j * W) else 0) + c) := fun j k => by
    have hI : ∀ t t', Integrable (fun ω => ε t j ω * ε t' k ω) P := fun t t' =>
      (hε t j).integrable_mul (hε t' k)
    have : (fun ω => (n⁻¹ * ∑ t, ε t j ω) * (n⁻¹ * ∑ t, ε t k ω))
        = fun ω => (n⁻¹ * n⁻¹) * ∑ t, ∑ t', ε t j ω * ε t' k ω := by
      funext ω; rw [← Finset.sum_mul_sum]; ring
    rw [this, integral_const_mul,
      integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ => hI t t']
    have h2 : ∀ t, P[fun ω => ∑ t', ε t j ω * ε t' k ω]
        = (if j = k then sj2 j / (v j * W) else 0) + c := fun t => by
      rw [integral_finsetSum _ fun t' _ => hI t t']
      simp [hcov]
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
    field_simp
  simp only [hE]
  have hsum : ∑ j, ∑ k, u j * u k * (n⁻¹ * ((if j = k then sj2 j / (v j * W) else 0) + c))
      = n⁻¹ * ∑ j, u j ^ 2 * (sj2 j / (v j * W)) + c / n * (∑ j, u j) ^ 2 := by
    rw [sq (∑ j, u j), Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ k, u j * u k * (n⁻¹ * ((if j = k then sj2 j / (v j * W) else 0) + c))
        = (if j = k then n⁻¹ * (u j * u k * (sj2 j / (v j * W))) else 0) + c / n * (u j * u k) := by
      intro k; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    ring
  rw [hsum]
  refine add_le_add ?_ le_rfl
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hvj := hv j
  calc n⁻¹ * (u j ^ 2 * (sj2 j / (v j * W))) = u j ^ 2 / (v j * W * n) * sj2 j := by field_simp
    _ ≤ u j ^ 2 / (v j * W * n) * s2 := by gcongr; exact hs j
    _ = _ := by field_simp

variable [IsProbabilityMeasure P] {v : J → ℝ} {W s2 c : ℝ} {sj2 : J → ℝ} {A : Set (J → ℝ)}
  {ε : T → J → Ω → ℝ} {ph : Ω → J → ℝ} {ps : J → ℝ}

/-- **The expected cost of choosing: own noise, common shock, change.** Rules `A` fixed before the `n`
scored periods, held-out averages `X = μ + ε̄`; the noise has mean `0`, is uncorrelated between
periods and has covariance `diag(sⱼ²/(vⱼW)) + c11ᵀ` within one, `sⱼ² ≤ s²`. For every distribution
with these moments, every target `m` and every `p* ∈ A`,

`E L(p̂) ≤ (√L(p*) + 2√(r s²/(Wn) + (c/n)|P1|² + |P(μ - m)|²))²`. -/
theorem integral_wdist_choice_le_periods (hv : ∀ j, 0 < v j) (hW : 0 < W) (hs : ∀ j, sj2 j ≤ s2)
    (hε : ∀ t j, MemLp (ε t j) 2 P) (hm : ∀ t j, P[ε t j] = 0)
    (hcov : ∀ t t' j k, P[fun ω => ε t j ω * ε t' k ω]
      = if t = t' then (if j = k then sj2 j / (v j * W) else 0) + c else 0)
    (μ m : J → ℝ) (hph : ∀ ω, ph ω ∈ A) (hps : ps ∈ A)
    (hmin : ∀ ω, wdist v (ph ω) (fun j => μ j + (Fintype.card T : ℝ)⁻¹ * ∑ t, ε t j ω)
      ≤ wdist v ps (fun j => μ j + (Fintype.card T : ℝ)⁻¹ * ∑ t, ε t j ω)) :
    P[fun ω => wdist v (ph ω) m]
      ≤ (√(wdist v ps m) + 2 * √(Module.finrank ℝ (dirs v A) * (s2 / (W * Fintype.card T))
          + c / Fintype.card T * disagree v A (fun _ => 1) + disagree v A (μ - m))) ^ 2 := by
  have hη : ∀ j, MemLp (fun ω => (Fintype.card T : ℝ)⁻¹ * ∑ t, ε t j ω) 2 P := fun j =>
    (memLp_finsetSum _ fun t _ => hε t j).const_mul _
  have hη0 : ∀ j, P[fun ω => (Fintype.card T : ℝ)⁻¹ * ∑ t, ε t j ω] = 0 := fun j => by
    rw [integral_const_mul, integral_finsetSum _ fun t _ => (hε t j).integrable (by norm_num)]
    simp [hm]
  have h1 := integral_wdist_choice_le (fun j => (hv j).le)
    (fun j => (memLp_const (μ j)).add (hη j)) hph hps hmin m
  have h2 := integral_disagree_le hv A hη hη0 (avg_cov_le hv hW hs hε hcov) (μ - m)
  have e : (fun ω => disagree v A fun j =>
        ((fun _ => μ j) + fun ω => (Fintype.card T : ℝ)⁻¹ * ∑ t, ε t j ω : Ω → ℝ) ω - m j)
      = fun ω => disagree v A fun j =>
        (Fintype.card T : ℝ)⁻¹ * ∑ t, ε t j ω + (μ - m) j := by
    funext ω; congr 1; funext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [e] at h1
  exact h1.trans (by gcongr)

/-- **Balanced rules: only own noise and relative change cost.** If moreover all rules have the same
weighted mean, the common shock `c` and any common change `a` (`μ - m = d + a`) leave the bound:

`E L(p̂) ≤ (√L(p*) + 2√(r s²/(Wn) + |P d|²))²`. -/
theorem integral_wdist_choice_le_of_balanced (hv : ∀ j, 0 < v j) (hW : 0 < W)
    (hs : ∀ j, sj2 j ≤ s2) (hε : ∀ t j, MemLp (ε t j) 2 P) (hm : ∀ t j, P[ε t j] = 0)
    (hcov : ∀ t t' j k, P[fun ω => ε t j ω * ε t' k ω]
      = if t = t' then (if j = k then sj2 j / (v j * W) else 0) + c else 0)
    {B : ℝ} (hbal : ∀ q ∈ A, ∑ j, v j * q j = B) {μ m d : J → ℝ} {a : ℝ}
    (hd : μ - m = d + fun _ => a) (hph : ∀ ω, ph ω ∈ A) (hps : ps ∈ A)
    (hmin : ∀ ω, wdist v (ph ω) (fun j => μ j + (Fintype.card T : ℝ)⁻¹ * ∑ t, ε t j ω)
      ≤ wdist v ps (fun j => μ j + (Fintype.card T : ℝ)⁻¹ * ∑ t, ε t j ω)) :
    P[fun ω => wdist v (ph ω) m]
      ≤ (√(wdist v ps m) + 2 * √(Module.finrank ℝ (dirs v A) * (s2 / (W * Fintype.card T))
          + disagree v A d)) ^ 2 := by
  have h := integral_wdist_choice_le_periods hv hW hs hε hm hcov μ m hph hps hmin
  rwa [hd, disagree_add_const (fun j => (hv j).le) hbal,
    disagree_const (fun j => (hv j).le) hbal, mul_zero, add_zero] at h

end Periods

end ModelChoice
end Credibility
