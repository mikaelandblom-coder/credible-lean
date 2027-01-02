import Credibility.Core.TariffBlend
import Credibility.Models.YearTotals
/-!
# Year figures: the year taken out in the classical case [E]

Book, `book/chapters/ch06.tex`, Corollary `cor:yearfigures`. Observations `i`, each of a cohort `coh i`,
made in a year `yr i`, with volume `wᵢ > 0`; `K⁰ = τ²·[same cohort] + diag(σ²/wᵢ)` (`classicalCov`),
target the level of cohort `j` (`cohortTarget`). Any histories; every year has an observation.

* `existsUnique_yearFigures`: there is exactly one set of year figures `β̂` with `YearFigures`:
  `β̂ₜ = Σ_{year t} wᵢ(yᵢ - z r) / Σ_{year t} wᵢ`, `r` the volume-weighted mean of the cohort's
  `y - β̂` (`cohResid`) and `z = w•/(w• + κ)` (`cohZ`).
* `yearOut_dotProduct_eq`: the premium with the year taken out (`yearOut`) is `(1/T)Σβ̂ₜ + zⱼrⱼ`.

The two are the book's proof: `K⁰⁻¹x` in closed form (`classicalCov_mulVec_inverse`) and the GLS form of
the best premium (`Core.blup_dotProduct_of_gls`). No random variables here.
-/

open Finset Matrix

namespace Credibility.EqualShock

open Credibility.Core PooledPattern

variable {n J T : Type*} [Fintype n] [DecidableEq n] [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (coh : n → J) (yr : n → T) (w : n → ℝ) (τ2 σ2 : ℝ)

/-- The classical covariances of single observations: `τ²` within a cohort, noise `σ²/wᵢ`. -/
noncomputable def classicalCov : Matrix n n ℝ :=
  τ2 • Model.sameGroup coh + diagonal fun i => σ2 / w i

/-- The covariances with the level of cohort `j`. -/
def cohortTarget (j : J) : n → ℝ := fun i => if coh i = j then τ2 else 0

/-- The total volume `w•` of a cohort. -/
def cohVol (c : J) : ℝ := ∑ i, if coh i = c then w i else 0

/-- The credibility factor `z = w•/(w• + κ)`, `κ = σ²/τ²`. -/
noncomputable def cohZ (c : J) : ℝ := cohVol coh w c / (cohVol coh w c + σ2 / τ2)

/-- The volume-weighted mean over a cohort's own observations. -/
noncomputable def cohMean (x : n → ℝ) (c : J) : ℝ :=
  ∑ i, if coh i = c then w i / cohVol coh w c * x i else 0

/-- `r_c = Σₜ (w_ct/w_c•)(Y_ct - β_t)`: what is left of a cohort's experience. -/
noncomputable def cohResid (y : n → ℝ) (β : T → ℝ) (c : J) : ℝ :=
  cohMean coh w (fun i => y i - β (yr i)) c

/-- The equations of the year figures: `β_t = Σ_{year t} w (y - z r) / Σ_{year t} w`. -/
def YearFigures (y : n → ℝ) (β : T → ℝ) : Prop :=
  ∀ t, β t = (∑ i, if yr i = t then
      w i * (y i - cohZ coh w τ2 σ2 (coh i) * cohResid coh yr w y β (coh i)) else 0)
    / (∑ i, if yr i = t then w i else 0)

variable {coh yr w τ2 σ2}
variable (hw : ∀ i, 0 < w i) (hτ : 0 < τ2) (hσ : 0 < σ2)

omit [Fintype T] [DecidableEq T] in
include hw hτ hσ in
lemma classicalCov_posDef : (classicalCov coh w τ2 σ2).PosDef := by
  have h := (PosDef.diagonal fun i => div_pos hσ (hw i)).add_posSemidef
    ((Model.sameGroup_posSemidef coh).smul hτ.le)
  rwa [add_comm] at h

omit [DecidableEq n] [Fintype J] in
include hw in
lemma cohVol_pos (i : n) : 0 < cohVol coh w (coh i) := by
  refine sum_pos' (fun k _ => ?_) ⟨i, mem_univ _, by simpa using hw i⟩
  split_ifs
  exacts [(hw k).le, le_rfl]

/-- `K⁰⁻¹x` has the elements `wᵢ(xᵢ - z x̄)/σ²`. -/
noncomputable def classicalSolve (coh : n → J) (w : n → ℝ) (τ2 σ2 : ℝ) (x : n → ℝ) : n → ℝ :=
  fun i => w i / σ2 * (x i - cohZ coh w τ2 σ2 (coh i) * cohMean coh w x (coh i))

omit [DecidableEq n] [Fintype J] in
include hw hτ hσ in
/-- The sum of `K⁰⁻¹x` over a cohort that is observed: `w•(1 - z) x̄ / σ²`. -/
lemma sum_classicalSolve (x : n → ℝ) (i : n) :
    (∑ k, if coh k = coh i then classicalSolve coh w τ2 σ2 x k else 0)
      = cohZ coh w τ2 σ2 (coh i) * cohMean coh w x (coh i) / τ2 := by
  have hV := cohVol_pos (coh := coh) hw i
  set c := coh i
  set V := cohVol coh w c with hVdef
  set z := cohZ coh w τ2 σ2 c with hz
  set m := cohMean coh w x c with hm
  have hsum : (∑ k, if coh k = c then w k * x k else 0) = V * m := by
    rw [hm, cohMean, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← hVdef]
    split_ifs
    · field_simp
    · simp
  have h1 : (∑ k, if coh k = c then classicalSolve coh w τ2 σ2 x k else 0)
      = (∑ k, if coh k = c then w k * x k else 0) / σ2 - z * m / σ2 * V := by
    rw [hVdef, cohVol, mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h
    · simp only [classicalSolve, h, ← hz, ← hm]
      ring
    · simp
  have hk : V + σ2 / τ2 ≠ 0 := (add_pos hV (div_pos hσ hτ)).ne'
  have hz' : z = V / (V + σ2 / τ2) := by rw [hz, cohZ, ← hVdef]
  have hk' : V * τ2 + σ2 ≠ 0 := by positivity
  rw [h1, hsum, hz']
  field_simp
  ring

omit [Fintype J] in
include hw hτ hσ in
/-- `K⁰ (classicalSolve x) = x`. -/
lemma classicalCov_mulVec_solve (x : n → ℝ) :
    classicalCov coh w τ2 σ2 *ᵥ classicalSolve coh w τ2 σ2 x = x := by
  funext i
  have h1 : (Model.sameGroup coh *ᵥ classicalSolve coh w τ2 σ2 x) i
      = ∑ k, if coh k = coh i then classicalSolve coh w τ2 σ2 x k else 0 := by
    simp [Model.sameGroup, mulVec, dotProduct, eq_comm]
  rw [classicalCov, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, h1,
    sum_classicalSolve hw hτ hσ, mulVec_diagonal, classicalSolve, smul_eq_mul]
  have := (hw i).ne'
  field_simp
  ring

include hw hτ hσ in
lemma classicalCov_inv_mulVec (x : n → ℝ) :
    (classicalCov coh w τ2 σ2)⁻¹ *ᵥ x = classicalSolve coh w τ2 σ2 x := by
  conv_lhs => rw [← classicalCov_mulVec_solve hw hτ hσ (coh := coh) x]
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2
    (classicalCov_posDef hw hτ hσ).det_pos.ne'), one_mulVec]

variable (hyr : Function.Surjective yr)
include hyr

omit [DecidableEq n] [Fintype T] in
include hw in
lemma yearVol_pos (t : T) : 0 < ∑ i, if yr i = t then w i else 0 := by
  obtain ⟨i, rfl⟩ := hyr t
  refine sum_pos' (fun k _ => ?_) ⟨i, mem_univ _, by simpa using hw i⟩
  split_ifs
  exacts [(hw k).le, le_rfl]

include hw hτ hσ in
/-- The equations of the year figures are the normal equations `XᵀK⁻¹Xβ = XᵀK⁻¹y`. -/
lemma yearFigures_iff (y : n → ℝ) (β : T → ℝ) :
    YearFigures coh yr w τ2 σ2 y β ↔
      ((perMat yr)ᵀ * (classicalCov coh w τ2 σ2)⁻¹ * perMat yr) *ᵥ β
        = ((perMat yr)ᵀ * (classicalCov coh w τ2 σ2)⁻¹) *ᵥ y := by
  have hx : (y - perMat yr *ᵥ β) = fun i => y i - β (yr i) := by
    funext i; rw [Pi.sub_apply, perMat_mulVec]
  have key : ((perMat yr)ᵀ * (classicalCov coh w τ2 σ2)⁻¹) *ᵥ y
      - ((perMat yr)ᵀ * (classicalCov coh w τ2 σ2)⁻¹ * perMat yr) *ᵥ β
      = yearTotal yr (classicalSolve coh w τ2 σ2 fun i => y i - β (yr i)) := by
    rw [← mulVec_mulVec β, ← mulVec_sub, ← mulVec_mulVec, classicalCov_inv_mulVec hw hτ hσ, hx,
      perMat_transpose_mulVec]
  rw [eq_comm (b := _ *ᵥ y), ← sub_eq_zero, key, funext_iff]
  refine forall_congr' fun t => ?_
  have hW := yearVol_pos hw hyr t
  have h : yearTotal yr (classicalSolve coh w τ2 σ2 fun i => y i - β (yr i)) t
      = ((∑ i, if yr i = t then w i * (y i - cohZ coh w τ2 σ2 (coh i)
            * cohResid coh yr w y β (coh i)) else 0)
          - β t * ∑ i, if yr i = t then w i else 0) / σ2 := by
    rw [yearTotal, mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · simp only [classicalSolve, cohResid, h]
      ring
    · simp
  rw [h, Pi.zero_apply, eq_div_iff hW.ne', div_eq_zero_iff, sub_eq_zero]
  simp [hσ.ne', eq_comm]

include hw hτ hσ in
/-- **The year figures exist and are unique** (book, `cor:yearfigures`). -/
theorem existsUnique_yearFigures (y : n → ℝ) : ∃! β, YearFigures coh yr w τ2 σ2 y β := by
  set K := classicalCov coh w τ2 σ2 with hKdef
  have hM : IsUnit ((perMat yr)ᵀ * K⁻¹ * perMat yr).det := isUnit_iff_ne_zero.2
    (info_posDef (classicalCov_posDef hw hτ hσ) (perMat_mulVec_injective hyr)).det_pos.ne'
  refine ⟨((perMat yr)ᵀ * K⁻¹ * perMat yr)⁻¹ *ᵥ (((perMat yr)ᵀ * K⁻¹) *ᵥ y), ?_, fun β hβ => ?_⟩
  · simp only
    rw [yearFigures_iff hw hτ hσ hyr, ← hKdef, mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
  · simp only at hβ
    rw [yearFigures_iff hw hτ hσ hyr, ← hKdef] at hβ
    rw [← hβ, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]

include hw hτ hσ in
/-- **The year taken out in the classical case** (book, `cor:yearfigures`): for the level of cohort `j`,
`Pᶠ = (1/T)Σₜ β̂ₜ + zⱼ rⱼ` for every data vector `y`. -/
theorem yearOut_dotProduct_eq (j : J) {y : n → ℝ} {β : T → ℝ}
    (hβ : YearFigures coh yr w τ2 σ2 y β) :
    yearOut yr (classicalCov coh w τ2 σ2) (cohortTarget coh τ2 j) ⬝ᵥ y
      = (∑ t, β t) / Fintype.card T + cohZ coh w τ2 σ2 j * cohResid coh yr w y β j := by
  have hx : (y - perMat yr *ᵥ β) = fun i => y i - β (yr i) := by
    funext i; rw [Pi.sub_apply, perMat_mulVec]
  rw [yearOut, blup_dotProduct_of_gls (classicalCov_posDef hw hτ hσ) (perMat_mulVec_injective hyr)
    _ _ ((yearFigures_iff hw hτ hσ hyr y β).1 hβ), classicalCov_inv_mulVec hw hτ hσ, hx]
  congr 1
  · simp only [dotProduct, ← mul_sum]
    ring
  · set u := classicalSolve coh w τ2 σ2 fun i => y i - β (yr i) with hu
    have h : cohortTarget coh τ2 j ⬝ᵥ u = τ2 * ∑ k, if coh k = j then u k else 0 := by
      simp [cohortTarget, dotProduct, mul_sum, ite_mul]
    rw [h]
    by_cases hj : ∃ i, coh i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hu, sum_classicalSolve hw hτ hσ, cohResid, mul_div_cancel₀ _ hτ.ne']
    · push Not at hj
      simp [hj, cohZ, cohVol]

end Credibility.EqualShock
