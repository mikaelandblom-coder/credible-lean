import Credibility.Fitting.FactorEstimation
/-!
# A development pattern shared by cohorts: the exact cross-cohort moments (Finding 91)

Pricing data that are chain-ladder loss ratios `μ̂ⱼₜ = Cⱼₜ/(wⱼₜp̂ₜ)` factor exactly as
`μ̂ⱼₜ = Uⱼₜ·ρⱼₜ`: `Uⱼₜ = Cⱼₜ/(wⱼₜpₜ)` is the year's ratio with the true pattern and
`ρⱼₜ = pₜ/p̂ₜ` the relative error of the estimated pattern. A **pooled** pattern has
`ρⱼₜ = ρₜ` for every cohort; **per-cohort** patterns have one `ρ` per cohort.

When the pattern is estimated from data independent of the pricing ratios (accident years
outside the pricing window, another book, a benchmark), the families `U` and `ρ` are
independent and the raw second moments multiply **exactly**:
`E[μ̂ₚμ̂_q] = E[UₚU_q]·E[ρₚρ_q]` (`integral_mul_mul_of_indepFun`); no linearisation.
For two different cohorts with no market shock, `E[UᵢₜUⱼₛ] = λᵢλⱼ` (their means), so the
cross-cohort table is `λᵢλⱼRₜₛ` with `R = E[ρρᵀ] = Γ + ππᵀ` (`Γ = Cov ρ`, `π = E ρ`): the
factor table of `Factor` with loadings the means and factor second moments `R`.

* `covG_ofCross`, `crossHat_cross_unbiased`: any table whose cross-cohort part is `λᵢλⱼRₜₛ`
  is a `Factor.covG`, so `Shock.crossHat` is unbiased for `λᵢλⱼΣₜ(eₜ - aᵢ)ᵀR(eₜ - aⱼ)/Σₜdᵢⱼₜ`
  (a corollary of `crossHat_factor_unbiased`).
* `integral_crossHat_pattern`: the same for actual random variables `Uₚρₚ`.
* `integral_crossHat_pooled`: **a pooled pattern biases the shock fit exactly**: with no shock,
  `E Ĉᵢⱼ = λᵢλⱼΣₜ(eₜ - aᵢ)ᵀR(eₜ - aⱼ)/Σₜdᵢⱼₜ`, `R = E[ρρᵀ]` (`secondMoment_posSemidef`).
* `integral_crossHat_perCohort`: **per-cohort patterns** that are uncorrelated across cohorts
  with mean one leave `E Ĉᵢⱼ = 0`.

Distribution-free: independence of the pattern from the pricing ratios and second moments only.

**A pattern fitted on the pricing triangles themselves** (Finding 91 (iv)): a year's own row never
enters its pattern factor, nor an older year's, but an older year's row enters a newer year's.
* `cov_mul_mul_inSample`: exactly, `Cov(Uᵢρₜ, Uⱼρₛ) = E Uᵢ·E Uⱼ·Cov(ρₜ, ρₛ)
  + E Uᵢ·E[ρₜρₛ(Uⱼ - E Uⱼ)]`; the extra term is zero at first order but not in general
  (it depends on third moments of the cells: Finding 91 (iv) gives a counterexample).
* `cov_mul_mul_inSample_sameYear`: for the same year the extra term vanishes, so the same-year
  cross-cohort covariance is exactly `E Uᵢ·E Uⱼ·Var ρₜ`.
* `integral_crossHat_inSample`: the shock fit with an in-sample pooled pattern,
  `E Ĉᵢⱼ` = the value of `integral_crossHat_pooled` plus the residual weights applied to the
  remainder `inSampleRem` (`λᵢE[ρₜρₛ(Uⱼₛ - λⱼ)]` for `s ≤ t`), which stays unevaluated;
  via `integral_crossHat_eq` (`E Ĉᵢⱼ` from the raw cross moments) and
  `integral_mul_mul_inSample` (one cross moment).
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Factor

/-! ### Products of independent families -/

section Products

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Raw second moments of products of independent families**: if the family `U` is
independent of the family `ρ`, then `E[(Uₚρₚ)(U_qρ_q)] = E[UₚU_q]·E[ρₚρ_q]`. -/
theorem integral_mul_mul_of_indepFun (U ρ : ι → Ω → ℝ) (hUm : ∀ p, Measurable (U p))
    (hρm : ∀ p, Measurable (ρ p))
    (hind : IndepFun (fun ω p => U p ω) (fun ω p => ρ p ω) P) (p q : ι) :
    ∫ ω, U p ω * ρ p ω * (U q ω * ρ q ω) ∂P
      = (∫ ω, U p ω * U q ω ∂P) * ∫ ω, ρ p ω * ρ q ω ∂P := by
  have h := hind.comp (φ := fun u : ι → ℝ => u p * u q) (ψ := fun r : ι → ℝ => r p * r q)
    (by fun_prop) (by fun_prop)
  have := h.integral_fun_mul_eq_mul_integral
    ((hUm p).mul (hUm q)).aestronglyMeasurable ((hρm p).mul (hρm q)).aestronglyMeasurable
  simp only [Function.comp_apply] at this
  rw [show (fun ω => U p ω * ρ p ω * (U q ω * ρ q ω))
      = fun ω => U p ω * U q ω * (ρ p ω * ρ q ω) from funext fun ω => by ring, this]

/-- The products `(Uₚρₚ)(U_qρ_q)` of square-integrable independent families are integrable. -/
theorem integrable_mul_mul_of_indepFun (U ρ : ι → Ω → ℝ) (hU : ∀ p, MemLp (U p) 2 P)
    (hρ : ∀ p, MemLp (ρ p) 2 P)
    (hind : IndepFun (fun ω p => U p ω) (fun ω p => ρ p ω) P) (p q : ι) :
    Integrable (fun ω => U p ω * ρ p ω * (U q ω * ρ q ω)) P := by
  have h := hind.comp (φ := fun u : ι → ℝ => u p * u q) (ψ := fun r : ι → ℝ => r p * r q)
    (by fun_prop) (by fun_prop)
  have := h.integrable_mul ((hU p).integrable_mul (hU q)) ((hρ p).integrable_mul (hρ q))
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, Function.comp_apply]
  ring

/-- **The second-moment matrix `E[ρₜρₛ]` of square-integrable variables is positive
semidefinite**: `xᵀRx = E[(Σₜxₜρₜ)²]`. -/
theorem secondMoment_posSemidef [Fintype ι] (ρ : ι → Ω → ℝ) (hρ : ∀ t, MemLp (ρ t) 2 P) :
    (Matrix.of fun t s => ∫ ω, ρ t ω * ρ s ω ∂P).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext t s; simp [Matrix.conjTranspose_apply, mul_comm]
  · have hI : ∀ t s, Integrable (fun ω => x t * (ρ t ω * ρ s ω * x s)) P := fun t s =>
      (((hρ t).integrable_mul (hρ s)).mul_const (x s)).const_mul (x t)
    have hsq : ∀ ω, (∑ t, x t * ρ t ω) ^ 2 = ∑ t, ∑ s, x t * (ρ t ω * ρ s ω * x s) :=
      fun ω => by
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring
    have : x ⬝ᵥ ((Matrix.of fun t s => ∫ ω, ρ t ω * ρ s ω ∂P) *ᵥ x)
        = ∫ ω, (∑ t, x t * ρ t ω) ^ 2 ∂P := by
      simp only [dotProduct, mulVec, Matrix.of_apply, hsq]
      rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ => hI t s]
      refine sum_congr rfl fun t _ => ?_
      rw [integral_finsetSum _ fun s _ => hI t s, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [integral_const_mul, integral_mul_const]
    simp only [star_trivial, this]
    exact integral_nonneg fun ω => sq_nonneg _

end Products

/-! ### A table whose cross-cohort part is a factor -/

section Cross

variable {J T : Type*} [DecidableEq J] [DecidableEq T]

/-- The factor model that reads a table with cross-cohort entries `λᵢλⱼRₜₛ`: loadings `λ`,
factor second moments `R`, no shock, unit noise and volumes (each cohort's own block goes into
the per-cohort part `crossG`). -/
def ofCross (lam : J → ℝ) (R : Matrix T T ℝ) (hR : R.PosSemidef) : Factor J T :=
  ⟨1, 0, fun _ => 1, fun _ _ => 1, lam, R, one_pos, PosSemidef.zero, fun _ => one_pos,
    fun _ _ => one_pos, hR⟩

/-- The per-cohort part: each cohort's block of the table minus what `ofCross` puts there. -/
noncomputable def crossG (tab : J × T → J × T → ℝ) (lam : J → ℝ) (R : Matrix T T ℝ)
    (hR : R.PosSemidef) : J → Matrix T T ℝ :=
  fun i t s => tab (i, t) (i, s) - (ofCross lam R hR).obsCov i i t s

/-- **A table whose cross-cohort entries are `λᵢλⱼRₜₛ` is a factor table** (`Factor.covG`). -/
theorem covG_ofCross {tab : J × T → J × T → ℝ} {lam : J → ℝ} {R : Matrix T T ℝ}
    (hR : R.PosSemidef)
    (htab : ∀ i j t s, i ≠ j → tab (i, t) (j, s) = lam i * lam j * R t s) :
    (ofCross lam R hR).covG (crossG tab lam R hR) = tab := by
  funext p q
  obtain ⟨i, t⟩ := p
  obtain ⟨j, s⟩ := q
  by_cases hij : i = j
  · subst hij; simp [covG, obsCovG, crossG]
  · simp [covG, obsCovG, hij, htab i j t s hij, obsCov, ofCross, toShock, Shock.obsCov]

variable [Fintype J] [Fintype T] {a : J → T → ℝ}

/-- **`Shock.crossHat` reads a cross-cohort factor** (`i ≠ j`): if the table's cross-cohort
entries are `λᵢλⱼRₜₛ` with `R ⪰ 0`, `Ĉᵢⱼ` is unbiased for `λᵢλⱼΣₜ(eₜ - aᵢ)ᵀR(eₜ - aⱼ)/Σₜdᵢⱼₜ`
(`crossHat_factor_unbiased` for `ofCross`). -/
theorem crossHat_cross_unbiased {tab : J × T → J × T → ℝ} {lam : J → ℝ} {R : Matrix T T ℝ}
    (hR : R.PosSemidef)
    (htab : ∀ i j t s, i ≠ j → tab (i, t) (j, s) = lam i * lam j * R t s)
    (ha : ∀ j, ∑ t, a j t = 1) {i j : J} (hij : i ≠ j) (hd : ∑ t, Shock.d a i j t ≠ 0) :
    Core.UnbiasedMean tab (oneMean J T) (fun X => Shock.crossHat a X i j)
      (lam i * lam j * (∑ t, resQuad a R i j t) / ∑ t, Shock.d a i j t) := by
  have h := (ofCross lam R hR).crossHat_factor_unbiased (crossG tab lam R hR) ha hij hd
  rw [covG_ofCross hR htab] at h
  simpa [ofCross] using h

end Cross

/-! ### The moment layer: actual chain-ladder ratios -/

section Moments

variable {J T Ω : Type*} [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
  [MeasurableSpace Ω] {P : Measure Ω} {a : J → T → ℝ}

/-- **The shock fit on products `Uₚρₚ`** (`i ≠ j`): with the family `U` independent of the
family `ρ`, cross-cohort moments `E[UᵢₜUⱼₛ] = λᵢλⱼ` (no market shock) and
`E[ρᵢₜρⱼₛ] = Rₜₛ` with `R ⪰ 0`,
`E Ĉᵢⱼ = λᵢλⱼΣₜ(eₜ - aᵢ)ᵀR(eₜ - aⱼ)/Σₜdᵢⱼₜ`. Exact, distribution-free. -/
theorem integral_crossHat_pattern (U ρ : J × T → Ω → ℝ) (hU : ∀ p, MemLp (U p) 2 P)
    (hρ : ∀ p, MemLp (ρ p) 2 P) (hUm : ∀ p, Measurable (U p)) (hρm : ∀ p, Measurable (ρ p))
    (hind : IndepFun (fun ω p => U p ω) (fun ω p => ρ p ω) P) (lam : J → ℝ)
    {R : Matrix T T ℝ} (hR : R.PosSemidef)
    (hUc : ∀ i j t s, i ≠ j → ∫ ω, U (i, t) ω * U (j, s) ω ∂P = lam i * lam j)
    (hρc : ∀ i j t s, i ≠ j → ∫ ω, ρ (i, t) ω * ρ (j, s) ω ∂P = R t s)
    (ha : ∀ j, ∑ t, a j t = 1) {i j : J} (hij : i ≠ j) (hd : ∑ t, Shock.d a i j t ≠ 0) :
    ∫ ω, Shock.crossHat a (fun p => U p ω * ρ p ω) i j ∂P
      = lam i * lam j * (∑ t, resQuad a R i j t) / ∑ t, Shock.d a i j t := by
  set tab : J × T → J × T → ℝ := fun p q =>
    (∫ ω, U p ω * U q ω ∂P) * ∫ ω, ρ p ω * ρ q ω ∂P with htab_def
  have htab : ∀ i j t s, i ≠ j → tab (i, t) (j, s) = lam i * lam j * R t s :=
    fun i j t s h => by simp only [htab_def, hUc i j t s h, hρc i j t s h]
  obtain ⟨Q, hQ, hE⟩ := crossHat_cross_unbiased hR htab ha hij hd
  rw [← hE (fun _ => 0), ← Model.Ecov_eq_EcovMean]
  simp only [← hQ, Core.quad, Model.Ecov]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
    ((integrable_mul_mul_of_indepFun U ρ hU hρ hind p q).const_mul (Q p q)).congr
      (Filter.Eventually.of_forall fun ω => by ring)]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ =>
    ((integrable_mul_mul_of_indepFun U ρ hU hρ hind p q).const_mul (Q p q)).congr
      (Filter.Eventually.of_forall fun ω => by ring)]
  refine sum_congr rfl fun q _ => ?_
  rw [show (fun ω => Q p q * (U p ω * ρ p ω) * (U q ω * ρ q ω))
      = fun ω => Q p q * (U p ω * ρ p ω * (U q ω * ρ q ω)) from funext fun ω => by ring,
    integral_const_mul, integral_mul_mul_of_indepFun U ρ hUm hρm hind p q]
  simp [htab_def]

/-- **Finding 91, exact: a pooled pattern biases the shock fit.** Chain-ladder ratios
`Uⱼₜρₜ` with one relative pattern error `ρₜ` for all cohorts, independent of the year ratios
`U` (a pattern fitted on data outside the pricing cells), and no market shock
(`E[UᵢₜUⱼₛ] = λᵢλⱼ`, `i ≠ j`): `E Ĉᵢⱼ = λᵢλⱼΣₜ(eₜ - aᵢ)ᵀR(eₜ - aⱼ)/Σₜdᵢⱼₜ` with
`R = E[ρρᵀ] = Cov ρ + (E ρ)(E ρ)ᵀ`. It is `> 0` with equal weights whenever `ρ` is not constant
across the years (`Σₜ(eₜ - a)ᵀR(eₜ - a) = Σₜ E[(ρₜ - aᵀρ)²]`). -/
theorem integral_crossHat_pooled (U : J × T → Ω → ℝ) (ρ : T → Ω → ℝ)
    (hU : ∀ p, MemLp (U p) 2 P) (hρ : ∀ t, MemLp (ρ t) 2 P) (hUm : ∀ p, Measurable (U p))
    (hρm : ∀ t, Measurable (ρ t)) (hind : IndepFun (fun ω p => U p ω) (fun ω t => ρ t ω) P)
    (lam : J → ℝ) (hUc : ∀ i j t s, i ≠ j → ∫ ω, U (i, t) ω * U (j, s) ω ∂P = lam i * lam j)
    (ha : ∀ j, ∑ t, a j t = 1) {i j : J} (hij : i ≠ j) (hd : ∑ t, Shock.d a i j t ≠ 0) :
    ∫ ω, Shock.crossHat a (fun p => U p ω * ρ p.2 ω) i j ∂P
      = lam i * lam j * (∑ t, resQuad a (Matrix.of fun t s => ∫ ω, ρ t ω * ρ s ω ∂P) i j t)
        / ∑ t, Shock.d a i j t := by
  have hind' : IndepFun (fun ω p => U p ω) (fun ω (p : J × T) => ρ p.2 ω) P :=
    hind.comp (φ := id) (ψ := fun (r : T → ℝ) (p : J × T) => r p.2) measurable_id (by fun_prop)
  exact integral_crossHat_pattern U (fun p => ρ p.2) hU (fun p => hρ p.2) hUm (fun p => hρm p.2)
    hind' lam (secondMoment_posSemidef ρ hρ) hUc (fun _ _ t s _ => rfl) ha hij hd

/-- **Per-cohort patterns leave the shock fit unbiased**: relative pattern errors `ρⱼₜ`
independent of the year ratios, with `E[ρᵢₜρⱼₛ] = 1` across cohorts (uncorrelated across
cohorts, mean one), and no market shock: `E Ĉᵢⱼ = 0`. -/
theorem integral_crossHat_perCohort (U ρ : J × T → Ω → ℝ) (hU : ∀ p, MemLp (U p) 2 P)
    (hρ : ∀ p, MemLp (ρ p) 2 P) (hUm : ∀ p, Measurable (U p)) (hρm : ∀ p, Measurable (ρ p))
    (hind : IndepFun (fun ω p => U p ω) (fun ω p => ρ p ω) P) (lam : J → ℝ)
    (hUc : ∀ i j t s, i ≠ j → ∫ ω, U (i, t) ω * U (j, s) ω ∂P = lam i * lam j)
    (hρc : ∀ i j t s, i ≠ j → ∫ ω, ρ (i, t) ω * ρ (j, s) ω ∂P = 1)
    (ha : ∀ j, ∑ t, a j t = 1) {i j : J} (hij : i ≠ j) (hd : ∑ t, Shock.d a i j t ≠ 0) :
    ∫ ω, Shock.crossHat a (fun p => U p ω * ρ p ω) i j ∂P = 0 := by
  have hR : (Matrix.of fun (_ : T) (_ : T) => (1 : ℝ)).PosSemidef := by
    simpa using secondMoment_posSemidef (P := (Measure.dirac (0 : ℝ)))
      (fun (_ : T) (_ : ℝ) => (1 : ℝ)) fun _ => memLp_const 1
  rw [integral_crossHat_pattern U ρ hU hρ hUm hρm hind lam hR hUc hρc ha hij hd]
  have h0 : ∀ t, resQuad a (Matrix.of fun (_ : T) (_ : T) => (1 : ℝ)) i j t = 0 := fun t => by
    simp only [resQuad, Matrix.of_apply, mul_one, ← sum_mul, ← mul_sum, sum_sub_distrib,
      sum_ite_eq', mem_univ, ite_true, ha]
    ring
  simp [h0]

end Moments

/-! ### A pattern fitted on the pricing triangles themselves -/

section InSample

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The cross-cohort covariance with an in-sample pattern, exactly** (Finding 91 (iv)).
Chain-ladder ratios `Uᵢρₜ` (cohort `i`, newer year `t`) and `Uⱼρₛ` (cohort `j ≠ i`, older
year `s`), with the pattern fitted on the pricing triangles: row `(i,t)` enters neither `ρₜ`
nor `ρₛ` (`Uᵢ` independent of `(ρₜ, Uⱼ, ρₛ)`) and row `(j,s)` does not enter `ρₛ`
(`Uⱼ` independent of `ρₛ`), but it may enter `ρₜ`. Then
`Cov(Uᵢρₜ, Uⱼρₛ) = E Uᵢ·E Uⱼ·Cov(ρₜ, ρₛ) + E Uᵢ·E[ρₜρₛ(Uⱼ - E Uⱼ)]`: the factor term plus an
extra term `E Uᵢ·Cov(ρₜ, (Uⱼ - E Uⱼ)ρₛ)` carried by row `(j,s)`'s share in `ρₜ`. Exact and
distribution-free; the extra term is not a second moment (Finding 91 (iv): zero at first order,
not zero in general). -/
theorem cov_mul_mul_inSample (Ui Uj ρt ρs : Ω → ℝ) (hUi : Measurable Ui) (hUj : Measurable Uj)
    (hρt : Measurable ρt) (hρs : Measurable ρs)
    (hi : IndepFun Ui (fun ω => (ρt ω, Uj ω, ρs ω)) P) (hj : IndepFun Uj ρs P)
    (h3 : Integrable (fun ω => ρt ω * ρs ω * Uj ω) P) (h2 : Integrable (fun ω => ρt ω * ρs ω) P) :
    ∫ ω, Ui ω * ρt ω * (Uj ω * ρs ω) ∂P - (∫ ω, Ui ω * ρt ω ∂P) * ∫ ω, Uj ω * ρs ω ∂P
      = (∫ ω, Ui ω ∂P) * (∫ ω, Uj ω ∂P) * ((∫ ω, ρt ω * ρs ω ∂P) - (∫ ω, ρt ω ∂P) * ∫ ω, ρs ω ∂P)
        + (∫ ω, Ui ω ∂P) * ∫ ω, ρt ω * ρs ω * (Uj ω - ∫ ω', Uj ω' ∂P) ∂P := by
  have e1 : ∫ ω, Ui ω * ρt ω * (Uj ω * ρs ω) ∂P
      = (∫ ω, Ui ω ∂P) * ∫ ω, ρt ω * ρs ω * Uj ω ∂P := by
    have h := (hi.comp (φ := id) (ψ := fun x : ℝ × ℝ × ℝ => x.1 * x.2.2 * x.2.1)
      measurable_id (by fun_prop)).integral_fun_mul_eq_mul_integral
      hUi.aestronglyMeasurable ((hρt.mul hρs).mul hUj).aestronglyMeasurable
    simp only [Function.comp_apply, id] at h
    rw [show (fun ω => Ui ω * ρt ω * (Uj ω * ρs ω))
        = fun ω => Ui ω * (ρt ω * ρs ω * Uj ω) from funext fun ω => by ring, h]
  have e2 : ∫ ω, Ui ω * ρt ω ∂P = (∫ ω, Ui ω ∂P) * ∫ ω, ρt ω ∂P := by
    have h := (hi.comp (φ := id) (ψ := fun x : ℝ × ℝ × ℝ => x.1) measurable_id
      measurable_fst).integral_fun_mul_eq_mul_integral
      hUi.aestronglyMeasurable hρt.aestronglyMeasurable
    simpa only [Function.comp_apply, id] using h
  have e3 : ∫ ω, Uj ω * ρs ω ∂P = (∫ ω, Uj ω ∂P) * ∫ ω, ρs ω ∂P :=
    hj.integral_fun_mul_eq_mul_integral hUj.aestronglyMeasurable hρs.aestronglyMeasurable
  have e4 : ∫ ω, ρt ω * ρs ω * (Uj ω - ∫ ω', Uj ω' ∂P) ∂P
      = (∫ ω, ρt ω * ρs ω * Uj ω ∂P) - (∫ ω', Uj ω' ∂P) * ∫ ω, ρt ω * ρs ω ∂P := by
    simp only [mul_sub]
    rw [integral_sub h3 (h2.mul_const _), integral_mul_const, mul_comm]
  rw [e1, e2, e3, e4]
  ring

/-- **The same-year cross-cohort covariance with an in-sample pattern is exactly the factor
term** (Finding 91 (iv)): if row `(i,t)` is independent of `(ρₜ, row (j,t))` and row `(j,t)`
of `ρₜ` (a year's own row never enters its pattern factor), then
`Cov(Uᵢρₜ, Uⱼρₜ) = E Uᵢ·E Uⱼ·Var ρₜ`, with no linearisation. A corollary of
`cov_mul_mul_inSample` with `s = t`: the extra term `E[ρₜ²(Uⱼ - E Uⱼ)]` vanishes. -/
theorem cov_mul_mul_inSample_sameYear [IsProbabilityMeasure P] (Ui Uj ρt : Ω → ℝ)
    (hUi : Measurable Ui) (hUj : Measurable Uj) (hρt : Measurable ρt)
    (hUjI : Integrable Uj P) (hρ2 : MemLp ρt 2 P)
    (hi : IndepFun Ui (fun ω => (ρt ω, Uj ω)) P) (hj : IndepFun Uj ρt P) :
    ∫ ω, Ui ω * ρt ω * (Uj ω * ρt ω) ∂P - (∫ ω, Ui ω * ρt ω ∂P) * ∫ ω, Uj ω * ρt ω ∂P
      = (∫ ω, Ui ω ∂P) * (∫ ω, Uj ω ∂P) * ((∫ ω, ρt ω * ρt ω ∂P) - (∫ ω, ρt ω ∂P) ^ 2) := by
  have hi' : IndepFun Ui (fun ω => (ρt ω, Uj ω, ρt ω)) P :=
    hi.comp (φ := id) (ψ := fun x : ℝ × ℝ => (x.1, x.2, x.1)) measurable_id (by fun_prop)
  have hsq : Integrable (fun ω => ρt ω * ρt ω) P := hρ2.integrable_mul hρ2
  have hjc : IndepFun (fun ω => ρt ω * ρt ω) (fun ω => Uj ω - ∫ ω', Uj ω' ∂P) P :=
    hj.symm.comp (φ := fun r => r * r) (ψ := fun u => u - ∫ ω', Uj ω' ∂P)
      (by fun_prop) (by fun_prop)
  have h3 : Integrable (fun ω => ρt ω * ρt ω * Uj ω) P := by
    have := (hj.symm.comp (φ := fun r => r * r) (ψ := id) (by fun_prop)
      measurable_id).integrable_mul hsq hUjI
    exact this.congr (Filter.Eventually.of_forall fun ω => by simp)
  rw [cov_mul_mul_inSample Ui Uj ρt ρt hUi hUj hρt hρt hi' hj h3 hsq]
  have h0 : ∫ ω, ρt ω * ρt ω * (Uj ω - ∫ ω', Uj ω' ∂P) ∂P = 0 := by
    rw [hjc.integral_fun_mul_eq_mul_integral (hρt.mul hρt).aestronglyMeasurable
      (hUj.sub measurable_const).aestronglyMeasurable,
      integral_sub hUjI (integrable_const _), integral_const]
    simp
  rw [h0]
  ring

/-- **The sign** (article 3, Prop 5.4): under the independence of `cov_mul_mul_inSample_sameYear`,
positive means and a pattern factor with positive variance make the same-year cross-cohort
covariance strictly positive. -/
theorem cov_mul_mul_inSample_sameYear_pos [IsProbabilityMeasure P] (Ui Uj ρt : Ω → ℝ)
    (hUi : Measurable Ui) (hUj : Measurable Uj) (hρt : Measurable ρt)
    (hUjI : Integrable Uj P) (hρ2 : MemLp ρt 2 P)
    (hi : IndepFun Ui (fun ω => (ρt ω, Uj ω)) P) (hj : IndepFun Uj ρt P)
    (hmi : 0 < ∫ ω, Ui ω ∂P) (hmj : 0 < ∫ ω, Uj ω ∂P)
    (hvar : 0 < (∫ ω, ρt ω * ρt ω ∂P) - (∫ ω, ρt ω ∂P) ^ 2) :
    0 < ∫ ω, Ui ω * ρt ω * (Uj ω * ρt ω) ∂P - (∫ ω, Ui ω * ρt ω ∂P) * ∫ ω, Uj ω * ρt ω ∂P := by
  rw [cov_mul_mul_inSample_sameYear Ui Uj ρt hUi hUj hρt hUjI hρ2 hi hj]
  positivity

end InSample

/-! ### The shock fit with an in-sample pooled pattern -/

section InSampleFit

variable {J T Ω : Type*} [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
  [MeasurableSpace Ω] {P : Measure Ω} {a : J → T → ℝ}

omit [DecidableEq J] [Fintype J] in
/-- **`E Ĉᵢⱼ` from the raw cross moments**: for any data whose cross products
`Xᵢₜ'Xⱼₛ'` are integrable, `E Ĉᵢⱼ = Σₜ(eₜ - aᵢ)ᵀA(eₜ - aⱼ)/Σₜdᵢⱼₜ` with `Aₜₛ = E[XᵢₜXⱼₛ]`.
No moment structure assumed: `Ĉᵢⱼ` only sees the cross block of the raw second moments. -/
theorem integral_crossHat_eq (X : J × T → Ω → ℝ) (i j : J)
    (hX : ∀ t s, Integrable (fun ω => X (i, t) ω * X (j, s) ω) P) :
    ∫ ω, Shock.crossHat a (fun p => X p ω) i j ∂P
      = (∑ t, resQuad a (Matrix.of fun t s => ∫ ω, X (i, t) ω * X (j, s) ω ∂P) i j t)
        / ∑ t, Shock.d a i j t := by
  have hres : ∀ (Y : J × T → ℝ) k t,
      Shock.res a Y k t = ∑ t', ((if t' = t then 1 else 0) - a k t') * Y (k, t') := by
    intro Y k t
    simp [Shock.res, sub_mul, sum_sub_distrib, ite_mul]
  have hpt : ∀ ω, Shock.crossHat a (fun p => X p ω) i j
      = (∑ t, ∑ t', ∑ s', ((if t' = t then 1 else 0) - a i t') *
          ((if s' = t then 1 else 0) - a j s') * (X (i, t') ω * X (j, s') ω))
        / ∑ t, Shock.d a i j t := by
    intro ω
    simp only [Shock.crossHat, hres, sum_mul_sum]
    congr 1
    exact sum_congr rfl fun t _ => sum_congr rfl fun t' _ => sum_congr rfl fun s' _ => by ring
  simp_rw [hpt]
  rw [integral_div]
  congr 1
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun t' _ =>
    integrable_finsetSum _ fun s' _ => (hX t' s').const_mul _]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun t' _ => integrable_finsetSum _ fun s' _ => (hX t' s').const_mul _]
  refine sum_congr rfl fun t' _ => ?_
  rw [integral_finsetSum _ fun s' _ => (hX t' s').const_mul _]
  refine sum_congr rfl fun s' _ => ?_
  rw [integral_const_mul]
  rfl

/-- The in-sample remainder of the cross moments (Finding 91 (iv)), years ordered oldest first:
for `s ≤ t` (row `(j,s)` may enter `ρₜ`) it is `λᵢE[ρₜρₛ(Uⱼₛ - λⱼ)]`, for `t < s` (row `(i,t)`
may enter `ρₛ`) `λⱼE[ρₜρₛ(Uᵢₜ - λᵢ)]`. It is zero on the diagonal under the same-year
independence (`cov_mul_mul_inSample_sameYear`); off it, a third-moment term, left unevaluated. -/
noncomputable def inSampleRem [LinearOrder T] (U : J × T → Ω → ℝ) (ρ : T → Ω → ℝ) (lam : J → ℝ)
    (i j : J) : Matrix T T ℝ :=
  Matrix.of fun t s => if s ≤ t then lam i * ∫ ω, ρ t ω * ρ s ω * (U (j, s) ω - lam j) ∂P
    else lam j * ∫ ω, ρ t ω * ρ s ω * (U (i, t) ω - lam i) ∂P

omit [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T] in
/-- One cross moment with an in-sample pattern: `E[Uᵢρₜ·Uⱼρₛ] = λᵢλⱼE[ρₜρₛ] + λᵢE[ρₜρₛ(Uⱼ - λⱼ)]`
under the independence of `cov_mul_mul_inSample` (its covariance form plus the two means). -/
theorem integral_mul_mul_inSample (Ui Uj ρt ρs : Ω → ℝ) (hUi : Measurable Ui)
    (hUj : Measurable Uj) (hρt : Measurable ρt) (hρs : Measurable ρs)
    (hi : IndepFun Ui (fun ω => (ρt ω, Uj ω, ρs ω)) P) (hj : IndepFun Uj ρs P)
    (h3 : Integrable (fun ω => ρt ω * ρs ω * Uj ω) P) (h2 : Integrable (fun ω => ρt ω * ρs ω) P) :
    ∫ ω, Ui ω * ρt ω * (Uj ω * ρs ω) ∂P
      = (∫ ω, Ui ω ∂P) * (∫ ω, Uj ω ∂P) * ∫ ω, ρt ω * ρs ω ∂P
        + (∫ ω, Ui ω ∂P) * ∫ ω, ρt ω * ρs ω * (Uj ω - ∫ ω', Uj ω' ∂P) ∂P := by
  have h := cov_mul_mul_inSample Ui Uj ρt ρs hUi hUj hρt hρs hi hj h3 h2
  have e2 : ∫ ω, Ui ω * ρt ω ∂P = (∫ ω, Ui ω ∂P) * ∫ ω, ρt ω ∂P := by
    have h' := (hi.comp (φ := id) (ψ := fun x : ℝ × ℝ × ℝ => x.1) measurable_id
      measurable_fst).integral_fun_mul_eq_mul_integral
      hUi.aestronglyMeasurable hρt.aestronglyMeasurable
    simpa only [Function.comp_apply, id] using h'
  have e3 : ∫ ω, Uj ω * ρs ω ∂P = (∫ ω, Uj ω ∂P) * ∫ ω, ρs ω ∂P :=
    hj.integral_fun_mul_eq_mul_integral hUj.aestronglyMeasurable hρs.aestronglyMeasurable
  rw [e2, e3] at h
  linarith

omit [DecidableEq J] [Fintype J] in
/-- **Finding 91 (iv), the shock fit with an in-sample pooled pattern.** Chain-ladder ratios
`Uⱼₜρₜ` with one pattern fitted on the pricing triangles themselves (years ordered oldest
first, `i ≠ j`): for `s ≤ t`, row `(i,t)` is independent of `(ρₜ, Uⱼₛ, ρₛ)` and `Uⱼₛ` of `ρₛ`;
for `t < s` the same with the cohorts' roles swapped; year means `E Uₖₜ = λₖ`. Then
`E Ĉᵢⱼ = λᵢλⱼΣₜ(eₜ - aᵢ)ᵀR(eₜ - aⱼ)/Σₜdᵢⱼₜ + Σₜ(eₜ - aᵢ)ᵀE(eₜ - aⱼ)/Σₜdᵢⱼₜ`, `R = E[ρρᵀ]`:
the value of `integral_crossHat_pooled` (pattern independent of the cells) plus the residual
weights applied to the remainder `E = inSampleRem` (`λᵢE[ρₜρₛ(Uⱼₛ - λⱼ)]` for `s ≤ t`).
Exact and distribution-free; the remainder depends on third moments and is not evaluated. -/
theorem integral_crossHat_inSample [LinearOrder T] (U : J × T → Ω → ℝ) (ρ : T → Ω → ℝ)
    (hUm : ∀ p, Measurable (U p)) (hρm : ∀ t, Measurable (ρ t)) (hU : ∀ p, Integrable (U p) P)
    (hρ : ∀ t, MemLp (ρ t) 2 P) (lam : J → ℝ) (hlam : ∀ k t, ∫ ω, U (k, t) ω ∂P = lam k)
    (h3 : ∀ k u t s, Integrable (fun ω => ρ t ω * ρ s ω * U (k, u) ω) P) {i j : J}
    (hnew : ∀ t s, s ≤ t → IndepFun (U (i, t)) (fun ω => (ρ t ω, U (j, s) ω, ρ s ω)) P ∧
      IndepFun (U (j, s)) (ρ s) P)
    (hold : ∀ t s, t < s → IndepFun (U (j, s)) (fun ω => (ρ s ω, U (i, t) ω, ρ t ω)) P ∧
      IndepFun (U (i, t)) (ρ t) P) :
    ∫ ω, Shock.crossHat a (fun p => U p ω * ρ p.2 ω) i j ∂P
      = lam i * lam j * (∑ t, resQuad a (Matrix.of fun t s => ∫ ω, ρ t ω * ρ s ω ∂P) i j t)
          / ∑ t, Shock.d a i j t
        + (∑ t, resQuad a (inSampleRem (P := P) U ρ lam i j) i j t) / ∑ t, Shock.d a i j t := by
  have h2 : ∀ t s, Integrable (fun ω => ρ t ω * ρ s ω) P := fun t s => (hρ t).integrable_mul (hρ s)
  -- each cross moment: the factor term plus the remainder
  have hmom : ∀ t s, ∫ ω, U (i, t) ω * ρ t ω * (U (j, s) ω * ρ s ω) ∂P
      = lam i * lam j * (∫ ω, ρ t ω * ρ s ω ∂P) + inSampleRem (P := P) U ρ lam i j t s := by
    intro t s
    by_cases hst : s ≤ t
    · obtain ⟨hi, hj⟩ := hnew t s hst
      rw [integral_mul_mul_inSample _ _ _ _ (hUm _) (hUm _) (hρm t) (hρm s) hi hj (h3 j s t s)
        (h2 t s)]
      simp [inSampleRem, hst, hlam]
    · obtain ⟨hj, hi⟩ := hold t s (lt_of_not_ge hst)
      have h := integral_mul_mul_inSample _ _ _ _ (hUm (j, s)) (hUm (i, t)) (hρm s) (hρm t) hj hi
        (h3 i t s t) (h2 s t)
      rw [show (fun ω => U (i, t) ω * ρ t ω * (U (j, s) ω * ρ s ω))
          = fun ω => U (j, s) ω * ρ s ω * (U (i, t) ω * ρ t ω) from funext fun ω => by ring, h]
      simp only [inSampleRem, Matrix.of_apply, hst, ite_false, hlam]
      simp only [mul_comm (ρ s _) (ρ t _)]
      ring
  have hint : ∀ t s, Integrable (fun ω => U (i, t) ω * ρ t ω * (U (j, s) ω * ρ s ω)) P := by
    intro t s
    by_cases hst : s ≤ t
    · obtain ⟨hi, -⟩ := hnew t s hst
      have hind := hi.comp (φ := id) (ψ := fun x : ℝ × ℝ × ℝ => x.1 * x.2.2 * x.2.1)
        measurable_id (by fun_prop)
      exact (hind.integrable_mul (hU _) (h3 j s t s)).congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply, Function.comp_apply, id]; ring)
    · obtain ⟨hj, -⟩ := hold t s (lt_of_not_ge hst)
      have hind := hj.comp (φ := id) (ψ := fun x : ℝ × ℝ × ℝ => x.1 * x.2.2 * x.2.1)
        measurable_id (by fun_prop)
      exact (hind.integrable_mul (hU _) (h3 i t s t)).congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.mul_apply, Function.comp_apply, id]; ring)
  rw [integral_crossHat_eq (fun p ω => U p ω * ρ p.2 ω) i j hint, ← add_div]
  congr 1
  simp only [hmom, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [resQuad, Matrix.of_apply, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun t' _ => sum_congr rfl fun s' _ => by ring

end InSampleFit

end Factor
end Credibility
