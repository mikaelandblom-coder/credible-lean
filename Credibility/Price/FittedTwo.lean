import Credibility.Price.FittedAgainstBest
/-!
# Two correlated cohorts: the random `τ̂²` costs at most own experience or twice the best rule (Finding 195) [E]

`two_fitted_le`: error of the fitted rate `≤ max(v₁, 2·best)`, `v₁ = σ²/w₁` own experience's error; any volumes, noise covariance `0 ≤ c ≤ v₁`,
`σ²` estimated with mean at most `σ²`. "Best" is over fixed weights with sum one, chosen with the true moments.

Not covered: `c > v₁` (the larger of two strongly correlated cohorts) and `c < 0`. It needs more than second moments: `hreg`, which normal
claims give (`Distribution/FittedBestNormal`) but independent right-skewed claims with equally distributed levels never do; for some of those the bound
is false (computed, Finding 195). For any claims law: `FittedAnyLaw`, `FittedUnbiased`. A bound by the best rule alone does not exist (`Distribution/FittedNoBound`).
-/

open Finset Matrix MeasureTheory
open Credibility.SpreadPrice

namespace Credibility.FittedBest

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Two cohorts, any volumes -/

section Two

variable {P : Measure Ω} [IsProbabilityMeasure P] {m τ2 a b c σ2 : ℝ} {N : J → J → ℝ} {L e : J → Ω → ℝ} {s : Ω → ℝ} {w : J → ℝ} {i k : J}

/-- The best rule's error for cohort `i` of two: no weights do better than `a − (a − c)²/M`, `M = a + b − 2c + 2τ²`. -/
lemma two_rule_ge (H : World P m τ2 N L e) (hik : i ≠ k) (hU : (univ : Finset J) = {i, k}) (ha : N i i = a) (hb : N k k = b)
    (hc : N i k = c) (hc' : N k i = c) (hM : 0 < a + b - 2 * c + 2 * τ2) {d : J → ℝ} (hd : ∑ j, d j = 1) :
    a - (a - c) ^ 2 / (a + b - 2 * c + 2 * τ2) ≤ ∫ x, (∑ j, d j * (L j x + e j x) - L i x) ^ 2 ∂P := by
  rw [H.integral_rule hd]
  rw [hU, sum_pair hik] at hd
  simp only [hU, sum_pair hik, ha, hb, hc, hc', ite_true, hik.symm, ite_false, sub_zero]
  have h1 : d i = 1 - d k := by linarith
  rw [h1, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hM]
  nlinarith [sq_nonneg ((a + b - 2 * c + 2 * τ2) * d k - (a - c))]

/-- The arithmetic behind the bound. -/
lemma two_arith {a b c M : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hca : c ≤ a) (ha : 0 < a) (hM : 0 < M) :
    a + max 0 (a ^ 2 / (a + b) - 2 * a * ((a - c) / M)) ≤ max a (2 * (a - (a - c) ^ 2 / M)) := by
  rcases le_total (a ^ 2 / (a + b) - 2 * a * ((a - c) / M)) 0 with h | h
  · rw [max_eq_left h, add_zero]; exact le_max_left _ _
  · rw [max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    have h1 : a ^ 2 / (a + b) ≤ a := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (a - c) ^ 2 / M ≤ a * ((a - c) / M) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hM]; nlinarith
    linarith

/-- **Two correlated cohorts: Bühlmann–Straub with its own random `τ̂²` costs at most own experience or twice the best rule, whichever is
larger.** Any volumes, any `τ² > 0`, noise covariance `0 ≤ c ≤ v₁`; noise variance estimated by `s` with mean at most `σ²`. `d` runs over all weights that sum
to one, chosen with the true moments. Beyond second moments (`hreg`): the best rule's error has conditional mean zero given the
difference between the cohorts and `s`; true for normal claims (`Distribution/FittedBestNormal`). -/
theorem two_fitted_le (H : World P m τ2 N L e) (hik : i ≠ k) (hU : (univ : Finset J) = {i, k}) (hw : ∀ j, 0 < w j) (hσ : 0 < σ2) (hτ : 0 < τ2)
    (ha : N i i = σ2 / w i) (hb : N k k = σ2 / w k) (hc : N i k = c) (hc' : N k i = c) (c0 : 0 ≤ c) (hca : c ≤ σ2 / w i)
    (ms : Measurable s) (hs : ∀ x, 0 ≤ s x) (is : Integrable s P) (hsσ : ∫ x, s x ∂P ≤ σ2)
    (hreg : P[fun x => e i x - (σ2 / w i - c) / (σ2 / w i + σ2 / w k - 2 * c + 2 * τ2) * (L i x + e i x - (L k x + e k x)) |
      MeasurableSpace.comap (fun x => (L i x + e i x - (L k x + e k x), s x)) inferInstance] =ᵐ[P] 0)
    {d : J → ℝ} (hd : ∑ j, d j = 1) :
    ∫ x, (fitted w (s x) (fun j => L j x + e j x) i - L i x) ^ 2 ∂P
      ≤ max (σ2 / w i) (2 * ∫ x, (∑ j, d j * (L j x + e j x) - L i x) ^ 2 ∂P) := by
  have a0 : 0 < σ2 / w i := div_pos hσ (hw i)
  have b0 : 0 < σ2 / w k := div_pos hσ (hw k)
  set a := σ2 / w i with had
  set b := σ2 / w k with hbd
  set D : Ω → ℝ := fun x => L i x + e i x - (L k x + e k x) with hD
  -- the difference and the noise as linear forms
  let p : J → ℝ := fun j => (if j = i then 1 else 0) - if j = k then 1 else 0
  let q : J → ℝ := fun j => if j = i then 1 else 0
  have eD : D = World.lin m L e p p := by
    funext x; simp only [World.lin, hU, sum_pair hik, p, hD, ite_true, hik, hik.symm, ite_false]; ring
  have ee : e i = World.lin m L e 0 q := by
    funext x; simp [World.lin, q]
  have mD : MemLp D 2 P := eD ▸ H.memLp_lin p p
  have measD : Measurable D := eD ▸ H.measurable_lin p p
  have nn : 0 ≤ a + b - 2 * c := by
    have h := H.integral_lin_lin 0 p 0 p
    have h2 : 0 ≤ ∫ x, World.lin m L e 0 p x * World.lin m L e 0 p x ∂P := integral_nonneg fun x => mul_self_nonneg _
    rw [h] at h2
    simp only [hU, sum_pair hik, p, ite_true, hik, hik.symm, ite_false, ha, hb, hc, hc', Pi.zero_apply] at h2
    linarith
  have hM : 0 < a + b - 2 * c + 2 * τ2 := by linarith
  set M := a + b - 2 * c + 2 * τ2 with hMd
  have hO : ∫ x, e i x ^ 2 ∂P = a := by simp only [sq]; rw [H.cove, ha]
  -- the regression
  have hC : ∫ x, s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b)) * (e i x * D x) ∂P
      = (a - c) / M * ∫ x, s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b)) * D x ^ 2 ∂P := by
    let h : ℝ × ℝ → ℝ := fun z => z.2 / σ2 * a / max (z.1 ^ 2) (z.2 / σ2 * (a + b)) * z.1
    have mh : Measurable h := by fun_prop
    have mφ : Measurable fun x => s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b)) := by fun_prop
    have bφ : ∀ x, ‖s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b))‖ ≤ a / (a + b) := fun x => by
      have := phi_mem a0.le (by positivity : 0 < a + b) (div_nonneg (hs x) hσ.le) (sq_nonneg (D x))
      rw [Real.norm_of_nonneg this.1]; exact this.2
    have j1 : Integrable (fun x => s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b)) * (e i x * D x)) P :=
      ((H.meme i).integrable_mul mD).bdd_mul mφ.aestronglyMeasurable (.of_forall bφ)
    have j2 : Integrable (fun x => s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b)) * D x ^ 2) P :=
      mD.integrable_sq.bdd_mul mφ.aestronglyMeasurable (.of_forall bφ)
    have e1 : ∀ x, h (D x, s x) * (e i x - (a - c) / M * D x)
        = s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b)) * (e i x * D x)
          - (a - c) / M * (s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b)) * D x ^ 2) := fun x => by simp only [h]; ring
    have h0 := integral_comp_mul_eq_zero (measD.prodMk ms) hreg
      (((H.meme i).integrable one_le_two).sub ((mD.integrable one_le_two).const_mul _)) mh
      (by
        change Integrable (fun x => h (D x, s x) * (e i x - (a - c) / M * D x)) P
        simp only [e1]; exact j1.sub (j2.const_mul _))
    change ∫ x, h (D x, s x) * (e i x - (a - c) / M * D x) ∂P = 0 at h0
    simp only [e1] at h0
    rw [integral_sub j1 (j2.const_mul _), integral_const_mul] at h0
    linarith
  have key := integral_shrink_loss_le (P := P) (O := fun x => e i x ^ 2) (C := fun x => e i x * D x) (S := fun x => D x ^ 2)
    (θ := fun x => s x / σ2) (A := a) (V := a + b) (β := (a - c) / M) a0.le (by positivity) (fun x => div_nonneg (hs x) hσ.le)
    (fun x => sq_nonneg _) (ms.div_const _) (measD.pow_const 2) (H.meme i).integrable_sq ((H.meme i).integrable_mul mD) mD.integrable_sq
    (is.div_const _) (by rw [integral_div]; exact div_le_one_of_le₀ hsσ hσ.le) hC
  have e2 : ∀ x, (fitted w (s x) (fun j => L j x + e j x) i - L i x) ^ 2 = e i x ^ 2
      - 2 * (s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b))) * (e i x * D x)
      + (s x / σ2 * a / max (D x ^ 2) (s x / σ2 * (a + b))) ^ 2 * D x ^ 2 := fun x => by
    rw [fitted_two hik hU hw (hs x)]
    have f1 : s x / w i = s x / σ2 * a := by rw [had]; field_simp
    have f2 : s x / w i + s x / w k = s x / σ2 * (a + b) := by rw [had, hbd]; field_simp
    rw [f2, f1]
    simp only [hD]; ring
  simp only [e2]
  refine key.trans ?_
  rw [hO]
  refine (two_arith b0 c0 hca a0 hM).trans (max_le_max le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (two_rule_ge H hik hU ha hb hc hc' hM hd) zero_le_two

end Two

end Credibility.FittedBest
