import Credibility.CoreVectorMoments
import Credibility.CoreHenderson

/-!
# Estimating the layer moments `S` and `Λ` (multidimensional Bühlmann–Straub, distribution-free)

`Layers.lean` compares the layer blends for given `Λ` (between cohorts) and `S` (within a cohort);
S93 estimated both from the LGPIF data. Here the two estimators are unbiased in every world with
the right first and second moments.

The data: cohort `j` is observed in the years `Tⱼ` (`obs j`, unequal lengths allowed), cell `(j, t)`
has a vector `Xⱼₜ` (one pure premium per layer `p`) and one volume `vⱼₜ > 0` shared by its layers
(e.g. the coverage: Bühlmann & Gisler 2005, (7.31), one weight per cell). Only moments are assumed
(`Cells`, the case of common moments of `Hetero`, whose cohorts have their own `mⱼ`, `Λⱼ`, `Sⱼ`;
the helpers below are stated for `Hetero`): `E Xⱼₜ = m`, and
`cov(Xⱼₜ, Xᵢₛ) = δⱼᵢ(Λ + δₜₛ S/vⱼₜ)`: cohorts uncorrelated, a cohort's years share its level
(`Λ`) and have uncorrelated noise `S/vⱼₜ` across years, with any covariance across layers.

* `cov_cohortMean`: the cohort means `X̄ⱼ = Σₜ (vⱼₜ/vⱼ)Xⱼₜ` have
  `cov(X̄ⱼ, X̄ᵢ) = δⱼᵢ(Λ + S/vⱼ)`.
* `integral_contrast_mul`: for contrasts within a cohort (`Σ cₜ = Σ dₜ = 0`),
  `E[(Σ cₜXⱼₜₚ)(Σ dₜXⱼₜᵣ)] = Sₚᵣ Σₜ cₜdₜ/vⱼₜ`: the level cancels.
* `withinS_unbiased`: `Ŝ = Σⱼ Σₜ vⱼₜ(Xⱼₜ − X̄ⱼ)(Xⱼₜ − X̄ⱼ)ᵀ / Σⱼ(Tⱼ − 1)` has `E Ŝ = S`.
* `lambdaHat_unbiased`: B&G's (4.26) in matrix form with the coverage-weighted collective,
  `Λ̂ = c(J/(J − 1) Σⱼ (vⱼ/v)(X̄ⱼ − X̄)(X̄ⱼ − X̄)ᵀ − J Ŝ/v)`, `c = (J − 1)/J / Σⱼ (vⱼ/v)(1 − vⱼ/v)`
  (`lambdaHat_eq_bg`), has `E Λ̂ = Λ`. Nothing new is proved for it: it is
  `CoreVector.correctedLambda` with weights `vⱼ/v` and noise estimates `Ŝ/vⱼ`
  (`CoreVector.integral_correctedLambda`).

Entry by entry these are the scalar Bühlmann–Straub estimators (eqs. (37)–(41) with independent
cohorts): each entry `(p, r)` is a bilinear form in the layer data. The volume shared by the layers
matters: with a volume per layer and noise `S/√(vⱼₜ⁽ᵖ⁾vⱼₜ⁽ʳ⁾)`, the weighted cross-products
`Σₜ √(vⱼₜ⁽ᵖ⁾vⱼₜ⁽ʳ⁾)(Xⱼₜₚ − X̄ⱼₚ)(Xⱼₜᵣ − X̄ⱼᵣ)` have mean `(Tⱼ − 2 + R²/(vⱼ⁽ᵖ⁾vⱼ⁽ʳ⁾))Sₚᵣ`,
`R = Σₜ √(vⱼₜ⁽ᵖ⁾vⱼₜ⁽ʳ⁾)`, below `(Tⱼ − 1)Sₚᵣ` unless the layers' volumes are proportional
(Finding 59; the per-pair count of eq. (39) corrects it).

**As Core instances** (`notes/unification.md` §3 U1; section "The estimators as Core instances"):
the data are indexed by the observed cells × layers (`Idx`, any `T`), the mean is `Xβ`
(`cohortDesign`: a level per cohort and layer; `commonDesign`: a level per layer) and the
covariance is linear in `(Λ, S)` (`layerCov_eq_linCov`). Both estimators are quadratic forms of
that kind: `withinSI_unbiased` (`Ŝ`, whatever the cohort levels), `lambdaHatI_unbiased` (`Λ̂`),
each a use of `Core.unbiasedMean_weighted_spread`; `cohortMean_eq`, `withinS_eq`, `lambdaHat_eq`
tie them to the definitions above, and `Cells.withinS_unbiased`, `Cells.lambdaHat_unbiased` are
`UnbiasedMean.integral_eq` of the Core statements (`Cells.integral_cellData`, the one bridge; they
need `Fintype P`, which the index needs). The moment lemmas of `Hetero` are kept for `LayerLimits`
(cards whose moments differ: that is not a `Core.UnbiasedMean` statement, its table has no single
`Λ`, `S`). Not of that form: the cohort means (linear in the data, an input of `Λ̂`) and the PSD
projection of `Λ̂` (`ConeProjection`, nonlinear, gives up unbiasedness). `Λ̂` is also the Henderson
III solution for `(Λₚᵣ, Sₚᵣ)` from the within-sum and the spread (a 2×2 system per entry:
`E` within `= (Σⱼ(Tⱼ − 1))Sₚᵣ`, `E` spread `= (1 − Σⱼ(vⱼ/v)²)Λₚᵣ + ((J − 1)/v)Sₚᵣ`), solved by
hand here rather than through `Core.henderson`.

Not covered: the plug-in's MSE (the blends with `Ŝ`, `Λ̂` in place of `S`, `Λ`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility.LayerEstimation

variable {Ω J T P : Type*} [MeasurableSpace Ω]

/-- Cell data of cards whose moments differ (their own sums insured, `LayerLimits`):
`E Xⱼₜₚ = mⱼₚ`, `cov(Xⱼₜ, Xᵢₛ) = δⱼᵢ(Λⱼ + δₜₛ Sⱼ/vⱼₜ)`. `Cells` is the case of common `m`, `Λ`, `S`. -/
structure Hetero [DecidableEq J] [DecidableEq T] (obs : J → Finset T) (v : J → T → ℝ)
    (m : J → P → ℝ) (Λ S : J → Matrix P P ℝ) (Pr : Measure Ω) where
  /-- The layer data `Xⱼₜₚ`. -/
  X : J → T → P → Ω → ℝ
  memLp : ∀ j, ∀ t ∈ obs j, ∀ p, MemLp (X j t p) 2 Pr
  mean : ∀ j, ∀ t ∈ obs j, ∀ p, Pr[X j t p] = m j p
  cov : ∀ j, ∀ t ∈ obs j, ∀ i, ∀ s ∈ obs i, ∀ p r,
    cov[X j t p, X i s r; Pr] =
      if j = i then Λ j p r + (if t = s then S j p r / v j t else 0) else 0

/-- Cell data of the multidimensional Bühlmann–Straub model with one volume per cell, as moment
assumptions only: `E Xⱼₜₚ = mₚ`, `cov(Xⱼₜₚ, Xᵢₛᵣ) = δⱼᵢ(Λₚᵣ + δₜₛ Sₚᵣ/vⱼₜ)` on observed cells.
`Hetero` with the same `m`, `Λ`, `S` for every cohort. -/
abbrev Cells [DecidableEq J] [DecidableEq T] (obs : J → Finset T) (v : J → T → ℝ) (m : P → ℝ)
    (Λ S : Matrix P P ℝ) (Pr : Measure Ω) :=
  Hetero obs v (fun _ => m) (fun _ => Λ) (fun _ => S) Pr

variable (obs : J → Finset T) (v : J → T → ℝ)

/-- `vⱼ = Σ_{t∈Tⱼ} vⱼₜ`. -/
def vtot (j : J) : ℝ := ∑ t ∈ obs j, v j t

/-- `v = Σⱼ vⱼ`. -/
def vall [Fintype J] : ℝ := ∑ j, vtot obs v j

/-- The cohort mean `X̄ⱼₚ = Σ_{t∈Tⱼ} (vⱼₜ/vⱼ) Xⱼₜₚ`. -/
noncomputable def cohortMean (X : J → T → P → Ω → ℝ) (j : J) (p : P) (ω : Ω) : ℝ :=
  ∑ t ∈ obs j, v j t / vtot obs v j * X j t p ω

/-- The within-cohort cross-products `Σⱼ Σ_{t∈Tⱼ} vⱼₜ(Xⱼₜ − X̄ⱼ)(Xⱼₜ − X̄ⱼ)ᵀ`. -/
noncomputable def withinSum [Fintype J] (X : J → T → P → Ω → ℝ) (ω : Ω) : Matrix P P ℝ :=
  Matrix.of fun p r => ∑ j, ∑ t ∈ obs j,
    v j t * ((X j t p ω - cohortMean obs v X j p ω) * (X j t r ω - cohortMean obs v X j r ω))

/-- The within estimator `Ŝ = Σⱼ Σₜ vⱼₜ(Xⱼₜ − X̄ⱼ)(Xⱼₜ − X̄ⱼ)ᵀ / Σⱼ(Tⱼ − 1)`. -/
noncomputable def withinS [Fintype J] (X : J → T → P → Ω → ℝ) (ω : Ω) : Matrix P P ℝ :=
  (∑ j, ((#(obs j) : ℝ) - 1))⁻¹ • withinSum obs v X ω

/-- The between estimator: `CoreVector.correctedLambda` with coverage weights `vⱼ/v` on the cohort
means and the noise estimates `N̂ⱼⱼ = Ŝ/vⱼ`, `N̂ᵢₖ = 0` for `i ≠ k`. -/
noncomputable def lambdaHat [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] (X : J → T → P → Ω → ℝ) (ω : Ω) :
    Matrix P P ℝ :=
  CoreVector.correctedLambda (fun j => vtot obs v j / vall obs v)
    (fun x => cohortMean obs v X x.1 x.2)
    (fun ω i k => if i = k then (vtot obs v i)⁻¹ • withinS obs v X ω else 0) ω

omit [MeasurableSpace Ω] in
/-- **B&G's (4.26) in matrix form.** With the collective `X̄ = Σⱼ (vⱼ/v)X̄ⱼ`, the spread
`B = Σⱼ (vⱼ/v)(X̄ⱼ − X̄)(X̄ⱼ − X̄)ᵀ` and `c = (J − 1)/J / Σⱼ (vⱼ/v)(1 − vⱼ/v)`,
`Λ̂ = c(J/(J − 1)·B − J·Ŝ/v)`, for at least two cohorts with positive volume. -/
theorem lambdaHat_eq_bg [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]
    (hJ : 2 ≤ Fintype.card J) (hV : ∀ j, 0 < vtot obs v j) (X : J → T → P → Ω → ℝ) (ω : Ω) :
    lambdaHat obs v X ω
      = (((Fintype.card J : ℝ) - 1) / Fintype.card J
          / ∑ j, vtot obs v j / vall obs v * (1 - vtot obs v j / vall obs v)) •
        (((Fintype.card J : ℝ) / (Fintype.card J - 1)) •
            CoreVector.spread (fun j => vtot obs v j / vall obs v)
              (fun x => cohortMean obs v X x.1 x.2) ω
          - ((Fintype.card J : ℝ) / vall obs v) • withinS obs v X ω) := by
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => hV j) univ_nonempty
  unfold lambdaHat CoreVector.correctedLambda
  set w : J → ℝ := fun j => vtot obs v j / vall obs v with hwdef
  set Sh := withinS obs v X ω
  set B := CoreVector.spread w (fun x => cohortMean obs v X x.1 x.2) ω
  have hw : ∑ j, w j = 1 := by rw [hwdef, ← sum_div]; exact div_self hall.ne'
  have h1 : ∑ j, w j • (if j = j then (vtot obs v j)⁻¹ • Sh else 0)
      = ((Fintype.card J : ℝ) / vall obs v) • Sh := by
    simp only [ite_true, smul_smul]
    rw [← sum_smul]
    congr 1
    rw [sum_congr rfl fun j _ => show w j * (vtot obs v j)⁻¹ = 1 / vall obs v by
      simp only [hwdef]; field_simp [(hV j).ne']]
    simp [div_eq_mul_inv]
  have h2 : ∑ i, ∑ k, (w i * w k) • (if i = k then (vtot obs v i)⁻¹ • Sh else 0)
      = (1 / vall obs v) • Sh := by
    simp only [smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true, smul_smul]
    rw [← sum_smul]
    congr 1
    rw [sum_congr rfl fun j _ => show w j * w j * (vtot obs v j)⁻¹ = w j / vall obs v by
      simp only [hwdef]; field_simp [(hV j).ne']]
    rw [← sum_div, hw]
  have h3 : ∑ j, w j * (1 - w j) = 1 - ∑ j, w j ^ 2 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw, sq]
  have hJ1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  have hJ0 : (Fintype.card J : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  rw [h1, h2, h3]
  generalize 1 - ∑ j, w j ^ 2 = D
  ext p r
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  field_simp
  ring

variable {obs v}

section vtot

variable (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)

include hv hobs in
lemma vtot_pos (j : J) : 0 < vtot obs v j := sum_pos (fun t ht => hv j t ht) (hobs j)

include hv hobs in
lemma sum_div_vtot (j : J) : ∑ t ∈ obs j, v j t / vtot obs v j = 1 := by
  rw [← sum_div]; exact div_self (vtot_pos hv hobs j).ne'

end vtot

section Hetero

variable [DecidableEq J] [DecidableEq T] {m : J → P → ℝ} {Λ S : J → Matrix P P ℝ}
  {Pr : Measure Ω} (C : Hetero obs v m Λ S Pr)

namespace Hetero

lemma memLp_lin (j : J) (c : T → ℝ) (p : P) :
    MemLp (fun ω => ∑ t ∈ obs j, c t * C.X j t p ω) 2 Pr :=
  memLp_finsetSum _ fun t ht => (C.memLp j t ht p).const_mul (c t)

variable [IsProbabilityMeasure Pr]

lemma integral_lin (j : J) (c : T → ℝ) (p : P) :
    Pr[fun ω => ∑ t ∈ obs j, c t * C.X j t p ω] = (∑ t ∈ obs j, c t) * m j p := by
  rw [integral_finsetSum _ fun t ht => ((C.memLp j t ht p).integrable (by norm_num)).const_mul (c t),
    sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [integral_const_mul, C.mean j t ht p]

/-- The covariance of two linear combinations of cells: within one cohort
`Σₜ Σₛ cₜdₛ (Λⱼ)ₚᵣ + (Sⱼ)ₚᵣ Σₜ cₜdₜ/vⱼₜ`, across cohorts `0`. -/
lemma cov_lin (j i : J) (c d : T → ℝ) (p r : P) :
    cov[fun ω => ∑ t ∈ obs j, c t * C.X j t p ω, fun ω => ∑ s ∈ obs i, d s * C.X i s r ω; Pr]
      = if j = i then (∑ t ∈ obs j, c t) * (∑ s ∈ obs j, d s) * Λ j p r
          + S j p r * ∑ t ∈ obs j, c t * d t / v j t else 0 := by
  rw [covariance_fun_sum_fun_sum' (fun t ht => (C.memLp j t ht p).const_mul (c t))
    (fun s hs => (C.memLp i s hs r).const_mul (d s))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  rw [sum_congr rfl fun t ht => sum_congr rfl fun s hs => by rw [C.cov j t ht i s hs p r]]
  split_ifs with h
  · subst h
    simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq, sum_mul, mul_sum]
    congr 1
    · rw [sum_comm]; exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring
    · exact sum_congr rfl fun t ht => by simp only [ht, ite_true]; ring
  · simp

/-- **Contrasts within a cohort see only the noise**: for `Σ cₜ = Σ dₜ = 0`,
`E[(Σ cₜXⱼₜₚ)(Σ dₜXⱼₜᵣ)] = (Sⱼ)ₚᵣ Σₜ cₜdₜ/vⱼₜ`: the mean and level cancel. -/
theorem integral_contrast_mul (j : J) (c d : T → ℝ) (hc : ∑ t ∈ obs j, c t = 0)
    (hd : ∑ t ∈ obs j, d t = 0) (p r : P) :
    Pr[fun ω => (∑ t ∈ obs j, c t * C.X j t p ω) * ∑ t ∈ obs j, d t * C.X j t r ω]
      = S j p r * ∑ t ∈ obs j, c t * d t / v j t := by
  have e := covariance_eq_sub (C.memLp_lin j c p) (C.memLp_lin j d r)
  rw [C.cov_lin, C.integral_lin, C.integral_lin, hc, hd] at e
  simp only [ite_true, zero_mul, mul_zero, zero_add, sub_zero] at e
  exact e.symm

omit [IsProbabilityMeasure Pr] in
/-- `Xⱼₜₚ − X̄ⱼₚ` as a contrast of the cohort's cells, with coefficients `δₛₜ − vⱼₛ/vⱼ`. -/
lemma sub_cohortMean_eq (j : J) {t : T} (ht : t ∈ obs j) (p : P) (ω : Ω) :
    C.X j t p ω - cohortMean obs v C.X j p ω
      = ∑ s ∈ obs j, ((if s = t then 1 else 0) - v j s / vtot obs v j) * C.X j s p ω := by
  simp [cohortMean, sub_mul, sum_sub_distrib, ite_mul, ht]

omit [IsProbabilityMeasure Pr] in
lemma memLp_cohortMean (j : J) (p : P) : MemLp (cohortMean obs v C.X j p) 2 Pr :=
  C.memLp_lin j _ p

omit [IsProbabilityMeasure Pr] in
lemma integrable_within_cohort (j : J) (p r : P) :
    Integrable (fun ω => ∑ t ∈ obs j, v j t * ((C.X j t p ω - cohortMean obs v C.X j p ω)
      * (C.X j t r ω - cohortMean obs v C.X j r ω))) Pr :=
  integrable_finsetSum _ fun t ht => (((C.memLp j t ht p).sub (C.memLp_cohortMean j p)).integrable_mul
    ((C.memLp j t ht r).sub (C.memLp_cohortMean j r))).const_mul _

variable (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)

include hv hobs in
/-- **The cohort means**: `E X̄ⱼ = mⱼ`, `cov(X̄ⱼ, X̄ᵢ) = δⱼᵢ(Λⱼ + Sⱼ/vⱼ)`. -/
theorem cov_cohortMean (j i : J) (p r : P) :
    cov[cohortMean obs v C.X j p, cohortMean obs v C.X i r; Pr]
      = (if j = i then Λ j p r else 0) + (if j = i then S j p r / vtot obs v j else 0) := by
  show cov[fun ω => ∑ t ∈ obs j, v j t / vtot obs v j * C.X j t p ω,
    fun ω => ∑ s ∈ obs i, v i s / vtot obs v i * C.X i s r ω; Pr] = _
  rw [C.cov_lin]
  split_ifs with h
  · subst h
    have hV := (vtot_pos hv hobs j).ne'
    have h1 := sum_div_vtot hv hobs j
    have h2 : ∑ t ∈ obs j, v j t / vtot obs v j * (v j t / vtot obs v j) / v j t
        = 1 / vtot obs v j := by
      rw [sum_congr rfl fun t ht => show v j t / vtot obs v j * (v j t / vtot obs v j) / v j t
          = v j t / vtot obs v j / vtot obs v j by field_simp [(hv j t ht).ne'], ← sum_div,
        h1]
    rw [h1, h2]; ring
  · simp

include hv hobs in
theorem integral_cohortMean (j : J) (p : P) : Pr[cohortMean obs v C.X j p] = m j p := by
  show Pr[fun ω => ∑ t ∈ obs j, v j t / vtot obs v j * C.X j t p ω] = _
  rw [C.integral_lin, sum_div_vtot hv hobs j, one_mul]

include hv hobs in
/-- One cohort's weighted cross-products: `E Σₜ vⱼₜ(Xⱼₜₚ − X̄ⱼₚ)(Xⱼₜᵣ − X̄ⱼᵣ) = (Tⱼ − 1)(Sⱼ)ₚᵣ`. -/
theorem integral_within_cohort (j : J) (p r : P) :
    Pr[fun ω => ∑ t ∈ obs j, v j t * ((C.X j t p ω - cohortMean obs v C.X j p ω)
        * (C.X j t r ω - cohortMean obs v C.X j r ω))]
      = ((#(obs j) : ℝ) - 1) * S j p r := by
  set V := vtot obs v j with hVdef
  have hV : 0 < V := vtot_pos hv hobs j
  have h1 : ∑ s ∈ obs j, v j s / V = 1 := sum_div_vtot hv hobs j
  let c : T → T → ℝ := fun t s => (if s = t then 1 else 0) - v j s / V
  have hc : ∀ t ∈ obs j, ∑ s ∈ obs j, c t s = 0 := fun t ht => by
    simp only [c, sum_sub_distrib, sum_ite_eq', ht, ite_true, h1, sub_self]
  have hsq : ∀ t ∈ obs j, ∑ s ∈ obs j, c t s * c t s / v j s = 1 / v j t - 1 / V := by
    intro t ht
    have e : ∀ s ∈ obs j, c t s * c t s / v j s
        = (if s = t then 1 / v j t - 2 / V else 0) + v j s / V / V := by
      intro s hs
      have := (hv j s hs).ne'
      simp only [c]
      split_ifs with h
      · subst h; field_simp; ring
      · field_simp; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_ite_eq', ← sum_div, h1]
    simp only [ht, ite_true]; ring
  have hfun : (fun ω => ∑ t ∈ obs j, v j t * ((C.X j t p ω - cohortMean obs v C.X j p ω)
      * (C.X j t r ω - cohortMean obs v C.X j r ω)))
      = fun ω => ∑ t ∈ obs j, v j t * ((∑ s ∈ obs j, c t s * C.X j s p ω)
        * ∑ s ∈ obs j, c t s * C.X j s r ω) := by
    funext ω; exact sum_congr rfl fun t ht => by rw [C.sub_cohortMean_eq j ht p, C.sub_cohortMean_eq j ht r]
  rw [hfun, integral_finsetSum (obs j) (f := fun t ω => v j t * ((∑ s ∈ obs j, c t s * C.X j s p ω)
      * ∑ s ∈ obs j, c t s * C.X j s r ω)) fun t _ =>
    ((C.memLp_lin j (c t) p).integrable_mul (C.memLp_lin j (c t) r)).const_mul _]
  rw [sum_congr rfl fun t ht => by
    rw [integral_const_mul, C.integral_contrast_mul j (c t) (c t) (hc t ht) (hc t ht), hsq t ht]]
  rw [sum_congr rfl fun t ht => show v j t * (S j p r * (1 / v j t - 1 / V))
      = S j p r - S j p r * (v j t / V) by field_simp [(hv j t ht).ne']]
  rw [sum_sub_distrib, ← mul_sum, h1, sum_const, nsmul_eq_mul]; ring

end Hetero

end Hetero

/-! ### The estimators as Core instances (part D)

`Ŝ` and `Λ̂` are quadratic forms in the cell data with mean `Xβ` and a covariance table linear in
`(Λ, S)`, so `Core.UnbiasedMean` (`CoreHenderson`) applies; the data live on their own index
(observed cells × layers, any `T`), not on `J × T`. Both are instances of the one Core result
`Core.unbiasedMean_weighted_spread` (a weighted sum of squares around the weighted mean of linear
estimates that share one estimand): `Ŝ` over the cells of each cohort, the spread of `Λ̂` over the
cohort means. Nothing about moments is proved here: `UnbiasedMean.integral_eq` turns each statement
into one about random variables with these first and second moments
(`Cells.lambdaHat_unbiased`). -/

/-- The index of the data: the observed cells `(j, t ∈ Tⱼ)` times the layers `p`. -/
abbrev Idx (obs : J → Finset T) (P : Type*) := Σ j : J, ↥(obs j) × P

/-- The entry `(j, t, p)` of the index. -/
abbrev idx {obs : J → Finset T} (j : J) (t : ↥(obs j)) (p : P) : Idx obs P := ⟨j, (t, p)⟩

section Table

variable [DecidableEq J] [DecidableEq T] (obs : J → Finset T) (v : J → T → ℝ)

/-- **The covariance table of `Cells`** on the index: `cov(Xⱼₜₚ, Xᵢₛᵣ) = δⱼᵢ(Λₚᵣ + δₜₛSₚᵣ/vⱼₜ)`.
Linear in `(Λ, S)`: `layerCov_eq_linCov`. -/
noncomputable def layerCov (Λ S : Matrix P P ℝ) : Idx obs P → Idx obs P → ℝ := fun x y =>
  if x.1 = y.1 then Λ x.2.2 y.2.2
    + (if (x.2.1 : T) = y.2.1 then S x.2.2 y.2.2 / v x.1 x.2.1 else 0) else 0

/-- The table at two entries. -/
lemma layerCov_idx (Λ S : Matrix P P ℝ) (j i : J) (t : ↥(obs j)) (s : ↥(obs i)) (p r : P) :
    layerCov obs v Λ S (idx j t p) (idx i s r)
      = if j = i then Λ p r + (if (t : T) = s then S p r / v j t else 0) else 0 := rfl

variable [Fintype J] [Fintype P]

omit [DecidableEq J] [DecidableEq T] in
/-- A sum over the index is a sum over the observed cells and the layers. -/
lemma sum_idx (F : J → T → P → ℝ) :
    ∑ x : Idx obs P, F x.1 x.2.1 x.2.2 = ∑ j, ∑ t ∈ obs j, ∑ p, F j t p := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  exact sum_coe_sort (obs j) (fun t => ∑ p, F j t p)

variable [DecidableEq P]

/-- The cohort mean `X̄ⱼₚ = Σₜ (vⱼₜ/vⱼ)Xⱼₜₚ` as a linear form `cmvᵀy` in the data. -/
noncomputable def cmv (j : J) (p : P) : Idx obs P → ℝ := fun x =>
  if x.1 = j ∧ x.2.2 = p then v j x.2.1 / vtot obs v j else 0

omit [DecidableEq T] in
/-- Applying the cohort mean form to anything: a weighted sum over the cohort's cells. -/
lemma sum_cmv (j : J) (p : P) (h : Idx obs P → ℝ) :
    ∑ x, cmv obs v j p x * h x = ∑ t : ↥(obs j), v j t / vtot obs v j * h (idx j t p) := by
  rw [Fintype.sum_sigma, sum_eq_single j]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_eq_single p]
    · simp [cmv, idx]
    · intro q _ hq; simp [cmv, hq]
    · simp
  · intro i _ hi
    refine sum_eq_zero fun z _ => ?_
    simp [cmv, hi]
  · simp

end Table


section Within

variable [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P] [DecidableEq P]
  (obs : J → Finset T) (v : J → T → ℝ)

/-- The design with one level per cohort and layer, `E Xⱼₜₚ = mⱼₚ` (`Ŝ` is unbiased under it:
the levels cancel within a cohort). -/
def cohortDesign : Matrix (Idx obs P) (J × P) ℝ :=
  Matrix.of fun x b => if x.1 = b.1 ∧ x.2.2 = b.2 then 1 else 0

/-- The design with one level per layer, `E Xⱼₜₚ = mₚ` (`Cells`). -/
def commonDesign : Matrix (Idx obs P) P ℝ :=
  Matrix.of fun x b => if x.2.2 = b then 1 else 0

/-- The cohort mean `X̄ⱼₚ` of data on the index (`cohortMean_eq`). -/
noncomputable def cmI (y : Idx obs P → ℝ) (j : J) (p : P) : ℝ :=
  ∑ t : ↥(obs j), v j t / vtot obs v j * y (idx j t p)

/-- The within-cohort cross-products of data on the index (`withinSum`, entry `(p, r)`). -/
noncomputable def withinSumI (y : Idx obs P → ℝ) (p r : P) : ℝ :=
  ∑ j, ∑ t : ↥(obs j), v j t * ((y (idx j t p) - cmI obs v y j p) * (y (idx j t r) - cmI obs v y j r))

/-- `Ŝₚᵣ` of data on the index (`withinS_eq`). -/
noncomputable def withinSI (y : Idx obs P → ℝ) (p r : P) : ℝ :=
  (∑ j, ((#(obs j) : ℝ) - 1))⁻¹ * withinSumI obs v y p r

variable {obs v}

/-- Reading one entry of the data. -/
lemma sum_single_mul {n : Type*} [Fintype n] [DecidableEq n] (a : n) (y : n → ℝ) :
    ∑ x, (Pi.single a 1 : n → ℝ) x * y x = y a := by
  simp [Pi.single_apply]

omit [DecidableEq J] [DecidableEq T] [Fintype J] in
/-- `vⱼ` as a sum over the index of the cohort. -/
lemma sum_coe_vtot (j : J) : ∑ t : ↥(obs j), v j t = vtot obs v j :=
  sum_coe_sort (obs j) (fun t => v j t)

/-- **The within-cohort cross-products are an unbiased quadratic form**, for any covariance table of
`layerCov` shape: `Σⱼ Σₜ vⱼₜ(Xⱼₜ − X̄ⱼ)(Xⱼₜ − X̄ⱼ)ᵀ` has mean `Σⱼ(Tⱼ − 1)Sₚᵣ` under the design with one
level per cohort and layer. The case of `Core.unbiasedMean_weighted_spread` with the cells of a
cohort as the estimates. -/
theorem withinSumI_unbiased (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (Λ S : Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (cohortDesign obs) (fun y => withinSumI obs v y p r)
      (∑ j, ((#(obs j) : ℝ) - 1) * S p r) := by
  have hj : ∀ j, Core.UnbiasedMean (layerCov obs v Λ S) (cohortDesign obs)
      (fun y => ∑ t : ↥(obs j), v j t * ((y (idx j t p) - cmI obs v y j p)
        * (y (idx j t r) - cmI obs v y j r))) (((#(obs j) : ℝ) - 1) * S p r) := by
    intro j
    have hV0 := (vtot_pos hv hobs j).ne'
    have h := Core.unbiasedMean_weighted_spread (layerCov obs v Λ S) (cohortDesign obs)
      (fun t : ↥(obs j) => v j t) (vtot obs v j) (sum_coe_vtot j) hV0
      (fun t => Pi.single (idx j t p) 1) (fun t => Pi.single (idx j t r) 1)
      (fun t s => Core.mulVec_single_sub_single _ (by
        ext b; simp [cohortDesign, idx]))
    refine h.congr (fun y => ?_) ?_
    · simp only [sum_single_mul]; rfl
    · simp only [Core.bil_sub_sub, Core.bil_single, layerCov_idx, ite_true]
      have hvj : ∀ t : ↥(obs j), v j t ≠ 0 := fun t => (hv j t t.2).ne'
      have key : ∀ x x_1 : ↥(obs j), v j ↑x * v j ↑x_1 *
            (Λ p r + S p r / v j ↑x - (Λ p r + if (x : T) = x_1 then S p r / v j ↑x else 0) -
                (Λ p r + if (x_1 : T) = x then S p r / v j ↑x_1 else 0) +
              (Λ p r + S p r / v j ↑x_1))
          = S p r * (v j x_1 + v j x) - (if x = x_1 then 2 * S p r * v j x else 0) := by
        intro x x_1
        have := hvj x; have := hvj x_1
        by_cases h : x = x_1
        · subst h; simp; field_simp; ring
        · have h' : (x : T) ≠ x_1 := fun e => h (Subtype.ext e)
          have h'' : (x_1 : T) ≠ x := fun e => h' e.symm
          simp [h', h'', h]; field_simp; ring
      simp only [key, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq,
        mem_univ, ite_true, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, sum_coe_vtot]
      field_simp
      ring
  exact (Core.UnbiasedMean.sum univ fun j _ => hj j)

/-- **`Ŝ` is unbiased** (`Core.UnbiasedMean`), whatever the cohort levels. -/
theorem withinSI_unbiased (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) (Λ S : Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (cohortDesign obs) (fun y => withinSI obs v y p r)
      (S p r) :=
  ((withinSumI_unbiased hv hobs Λ S p r).const_mul (∑ j, ((#(obs j) : ℝ) - 1))⁻¹).congr
    (fun _ => rfl) (by rw [← sum_mul, ← mul_assoc, inv_mul_cancel₀ hdf, one_mul])

/-- The map from levels per cohort and layer to levels per layer (forget the cohort). -/
def levelMap : Matrix (J × P) P ℝ := Matrix.of fun b q => if b.2 = q then 1 else 0

omit [DecidableEq T] in
/-- Forgetting the cohort: `cohortDesign * levelMap = commonDesign`. -/
lemma cohortDesign_mul_levelMap :
    (cohortDesign obs : Matrix (Idx obs P) (J × P) ℝ) * (levelMap : Matrix (J × P) P ℝ)
      = (commonDesign obs : Matrix (Idx obs P) P ℝ) := by
  refine Matrix.ext fun x q => ?_
  rw [Matrix.mul_apply]
  simp [cohortDesign, levelMap, commonDesign, Fintype.sum_prod_type, ite_and]

/-- **`Ŝ` under the common level** (smaller design, `UnbiasedMean.of_mul`). -/
theorem withinSI_unbiased_common (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) (Λ S : Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (commonDesign obs) (fun y => withinSI obs v y p r)
      (S p r) := by
  rw [← cohortDesign_mul_levelMap]
  exact (withinSI_unbiased hv hobs hdf Λ S p r).of_mul _

end Within

section Param

variable [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P] [DecidableEq P]
  (obs : J → Finset T) (v : J → T → ℝ)

/-- The tables `Vₗ` of the parameters `l = (b, p, r)`: `Λₚᵣ` (`b = false`) and `Sₚᵣ` (`b = true`). -/
noncomputable def layerV : Bool × P × P → Matrix (Idx obs P) (Idx obs P) ℝ := fun b =>
  Matrix.of fun x y =>
    if x.1 = y.1 ∧ x.2.2 = b.2.1 ∧ y.2.2 = b.2.2 then
      (if b.1 then (if (x.2.1 : T) = y.2.1 then 1 / v x.1 x.2.1 else 0) else 1) else 0

/-- The parameters `θₗ`, the entries of `Λ` and `S`. -/
def layerParam (Λ S : Matrix P P ℝ) : Bool × P × P → ℝ := fun b =>
  if b.1 then S b.2.1 b.2.2 else Λ b.2.1 b.2.2

omit [Fintype J] in
/-- **The covariance is linear in the parameters**: `layerCov = Σₗ θₗVₗ` (`Core.linCov`), the form
`Core.henderson_unbiased` and `Core.UnbiasedMean` are about. -/
theorem layerCov_eq_linCov (Λ S : Matrix P P ℝ) :
    layerCov obs v Λ S = Core.linCov (layerV obs v) (layerParam Λ S) := by
  funext x y
  simp only [Core.linCov, layerV, layerParam, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, layerCov]
  by_cases h : x.1 = y.1
  · simp [h, mul_ite, ite_and, div_eq_mul_inv]
    ring
  · simp [h]

end Param

section Between

variable [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P] [DecidableEq P]
  {obs : J → Finset T} {v : J → T → ℝ}
  (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)

omit [DecidableEq J] [DecidableEq T] [Fintype J] in
include hv hobs in
/-- The weights of the cohort mean add to one. -/
lemma sum_cmv_one (j : J) : ∑ t : ↥(obs j), v j t / vtot obs v j = 1 := by
  rw [← sum_div, sum_coe_vtot]; exact div_self (vtot_pos hv hobs j).ne'

include hv hobs in
/-- **The cohort means' covariance, at table level**: `cov(X̄ⱼₚ, X̄ₖᵣ) = δⱼₖ(Λₚᵣ + Sₚᵣ/vⱼ)`. -/
lemma bil_cmv (Λ S : Matrix P P ℝ) (j k : J) (p r : P) :
    Core.bil (layerCov obs v Λ S) (cmv obs v j p) (cmv obs v k r)
      = if j = k then Λ p r + S p r / vtot obs v j else 0 := by
  unfold Core.bil
  have h1 : ∀ x : Idx obs P, ∑ y, cmv obs v j p x * cmv obs v k r y * layerCov obs v Λ S x y
      = cmv obs v j p x * ∑ s : ↥(obs k), v k s / vtot obs v k
          * layerCov obs v Λ S x (idx k s r) := by
    intro x
    rw [← sum_cmv obs v k r (fun y => layerCov obs v Λ S x y), mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp_rw [h1]
  rw [sum_cmv obs v j p (fun x => ∑ s : ↥(obs k), v k s / vtot obs v k
    * layerCov obs v Λ S x (idx k s r))]
  simp only [layerCov_idx]
  by_cases h : j = k
  · subst h
    have hV := (vtot_pos hv hobs j).ne'
    have inner : ∀ t : ↥(obs j), ∑ s : ↥(obs j), v j s / vtot obs v j
        * (Λ p r + if (t : T) = s then S p r / v j t else 0) = Λ p r + S p r / vtot obs v j := by
      intro t
      have := (hv j t t.2).ne'
      simp only [mul_add, sum_add_distrib, ← sum_mul, sum_cmv_one hv hobs j, one_mul,
        Subtype.coe_inj, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      field_simp
    simp only [ite_true, inner, ← sum_mul, sum_cmv_one hv hobs j, one_mul]
  · simp [h]

end Between

section Spread

variable [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P] [DecidableEq P]
  (obs : J → Finset T) (v : J → T → ℝ)

/-- The spread `Σⱼ (vⱼ/v)(X̄ⱼ − X̄)(X̄ⱼ − X̄)ᵀ` of the cohort means, entry `(p, r)`, for data on the
index (`CoreVector.spread`, `lambdaHat_eq`). -/
noncomputable def spreadI (y : Idx obs P → ℝ) (p r : P) : ℝ :=
  ∑ j, vtot obs v j / vall obs v * ((cmI obs v y j p - ∑ k, vtot obs v k / vall obs v * cmI obs v y k p)
    * (cmI obs v y j r - ∑ k, vtot obs v k / vall obs v * cmI obs v y k r))

/-- `Λ̂ₚᵣ = (1 − Σⱼ(vⱼ/v)²)⁻¹(spread − ((J − 1)/v)Ŝ)` of data on the index: `lambdaHat` with its
correction terms summed (`lambdaHat_eq`). -/
noncomputable def lambdaHatI (y : Idx obs P → ℝ) (p r : P) : ℝ :=
  (1 - ∑ j, (vtot obs v j / vall obs v) ^ 2)⁻¹ *
    (spreadI obs v y p r - ((Fintype.card J : ℝ) - 1) / vall obs v * withinSI obs v y p r)

variable {obs v}
  (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)

include hv hobs in
omit [DecidableEq T] in
/-- With at least two cohorts the coverage weights `vⱼ/v` have `Σⱼ(vⱼ/v)² ≠ 1`. -/
lemma sum_weight_sq_ne_one (hJ : 2 ≤ Fintype.card J) :
    ∑ j, (vtot obs v j / vall obs v) ^ 2 ≠ 1 := by
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => vtot_pos hv hobs j) univ_nonempty
  set w : J → ℝ := fun j => vtot obs v j / vall obs v with hwdef
  have hwpos : ∀ j, 0 < w j := fun j => div_pos (vtot_pos hv hobs j) hall
  have hw : ∑ j, w j = 1 := by rw [hwdef, ← sum_div]; exact div_self hall.ne'
  have hw1 : ∀ j, w j < 1 := by
    intro j
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by omega) j
    have e := Finset.add_sum_erase univ w (mem_univ j)
    have h2 : 0 < ∑ x ∈ univ.erase j, w x := sum_pos (fun x _ => hwpos x) ⟨k, by simp [hk]⟩
    linarith
  have : ∑ j, w j ^ 2 < ∑ j, w j :=
    sum_lt_sum_of_nonempty univ_nonempty fun j _ => by nlinarith [hwpos j, hw1 j]
  linarith

include hv hobs in
/-- **The spread of the cohort means is an unbiased quadratic form** under the common level:
mean `(1 − Σⱼ(vⱼ/v)²)Λ + ((J − 1)/v)S`. The case of `Core.unbiasedMean_weighted_spread` with the
cohort means as the estimates. -/
theorem spreadI_unbiased (hJ : 2 ≤ Fintype.card J) (Λ S : Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (commonDesign obs) (fun y => spreadI obs v y p r)
      ((1 - ∑ j, (vtot obs v j / vall obs v) ^ 2) * Λ p r
        + ((Fintype.card J : ℝ) - 1) / vall obs v * S p r) := by
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => vtot_pos hv hobs j) univ_nonempty
  have hw : ∑ j, vtot obs v j / vall obs v = 1 := by
    rw [← sum_div]; exact div_self hall.ne'
  have hℓ : ∀ (q : P) (j k : J),
      (commonDesign obs : Matrix (Idx obs P) P ℝ)ᵀ *ᵥ (cmv obs v j q - cmv obs v k q) = 0 := by
    intro q j k
    ext b
    have e : ∀ i, ∑ x, commonDesign obs x b * cmv obs v i q x = if q = b then 1 else 0 := by
      intro i
      rw [sum_congr rfl fun x _ => mul_comm (commonDesign obs x b) (cmv obs v i q x),
        sum_cmv obs v i q (fun x => commonDesign obs x b)]
      have : ∀ t : ↥(obs i), commonDesign obs (idx i t q) b = if q = b then 1 else 0 :=
        fun t => rfl
      simp only [this, ← sum_mul, sum_cmv_one hv hobs i, one_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, mul_sub,
      sum_sub_distrib, Pi.zero_apply]
    rw [e j, e k, sub_self]
  have h := Core.unbiasedMean_weighted_spread (layerCov obs v Λ S) (commonDesign obs)
    (fun j => vtot obs v j / vall obs v) 1 hw one_ne_zero (fun j => cmv obs v j p)
    (fun j => cmv obs v j r) (fun j k => hℓ p j k)
  refine h.congr (fun y => ?_) ?_
  · simp only [sum_cmv, div_one]; rfl
  · simp only [Core.bil_sub_sub, bil_cmv hv hobs, ite_true]
    have hV : ∀ j, vtot obs v j ≠ 0 := fun j => (vtot_pos hv hobs j).ne'
    have key : ∀ x x1 : J, vtot obs v x / vall obs v * (vtot obs v x1 / vall obs v) *
        (((Λ p r + S p r / vtot obs v x - if x = x1 then Λ p r + S p r / vtot obs v x else 0) -
          if x1 = x then Λ p r + S p r / vtot obs v x1 else 0) +
          (Λ p r + S p r / vtot obs v x1))
        = 2 * Λ p r * (vtot obs v x / vall obs v) * (vtot obs v x1 / vall obs v)
          + S p r / vall obs v * (vtot obs v x1 / vall obs v)
          + S p r / vall obs v * (vtot obs v x / vall obs v)
          - (if x = x1 then 2 * Λ p r * (vtot obs v x / vall obs v) * (vtot obs v x / vall obs v)
              + 2 * S p r / vall obs v * (vtot obs v x / vall obs v) else 0) := by
      intro x x1
      have := hV x; have := hV x1; have := hall.ne'
      by_cases h : x = x1
      · subst h; simp; field_simp; ring
      · simp [h, Ne.symm h]; field_simp; ring
    simp only [key, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hw, sum_ite_eq,
      mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
    have e2 : ∑ x, 2 * Λ p r * (vtot obs v x / vall obs v) * (vtot obs v x / vall obs v)
        = 2 * Λ p r * ∑ x, (vtot obs v x / vall obs v) ^ 2 :=
      by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [e2]
    ring

include hv hobs in
/-- **`Λ̂` is unbiased** (`Core.UnbiasedMean`), for at least two cohorts and two years in some
cohort. -/
theorem lambdaHatI_unbiased (hJ : 2 ≤ Fintype.card J) (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0)
    (Λ S : Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (commonDesign obs) (fun y => lambdaHatI obs v y p r)
      (Λ p r) := by
  have hw2 := sum_weight_sq_ne_one hv hobs hJ
  have hD : 1 - ∑ j, (vtot obs v j / vall obs v) ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hw2)
  refine (((spreadI_unbiased hv hobs hJ Λ S p r).add
    ((withinSI_unbiased_common hv hobs hdf Λ S p r).const_mul
      (-(((Fintype.card J : ℝ) - 1) / vall obs v)))).const_mul
    (1 - ∑ j, (vtot obs v j / vall obs v) ^ 2)⁻¹).congr (fun y => ?_) ?_
  · simp only [lambdaHatI]; ring
  · generalize (∑ j, (vtot obs v j / vall obs v) ^ 2) = a at hD ⊢
    generalize ((Fintype.card J : ℝ) - 1) / vall obs v = c
    field_simp
    ring

end Spread

section Link

variable {Ω : Type*} [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P] [DecidableEq P]
  {obs : J → Finset T} {v : J → T → ℝ}

/-- The cells of a world at `ω`, as a point of the table index. -/
def cellData (X : J → T → P → Ω → ℝ) (ω : Ω) : Idx obs P → ℝ :=
  fun x => X x.1 x.2.1 x.2.2 ω

omit [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P] [DecidableEq P] in
/-- `cohortMean` is `cmI` of the cells. -/
lemma cohortMean_eq (X : J → T → P → Ω → ℝ) (j : J) (p : P) (ω : Ω) :
    cohortMean obs v X j p ω = cmI obs v (cellData X ω) j p :=
  (sum_coe_sort (obs j) fun t => v j t / vtot obs v j * X j t p ω).symm

omit [DecidableEq J] [DecidableEq T] [Fintype P] [DecidableEq P] in
/-- `withinS` is `withinSI` of the cells. -/
lemma withinS_eq (X : J → T → P → Ω → ℝ) (ω : Ω) (p r : P) :
    withinS obs v X ω p r = withinSI obs v (cellData X ω) p r := by
  simp only [withinS, withinSum, withinSI, withinSumI, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, cohortMean_eq]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact (sum_coe_sort (obs j) fun t => v j t * ((X j t p ω - cmI obs v (cellData X ω) j p)
    * (X j t r ω - cmI obs v (cellData X ω) j r))).symm

omit [DecidableEq T] in
/-- `lambdaHat` is `lambdaHatI` of the cells. -/
lemma lambdaHat_eq (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (hJ : 2 ≤ Fintype.card J) (X : J → T → P → Ω → ℝ) (ω : Ω) (p r : P) :
    lambdaHat obs v X ω p r = lambdaHatI obs v (cellData X ω) p r := by
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => vtot_pos hv hobs j) univ_nonempty
  have hw : ∑ j, vtot obs v j / vall obs v = 1 := by
    rw [← sum_div]; exact div_self hall.ne'
  have hJ1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  have hJ0 : (Fintype.card J : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  rw [lambdaHat_eq_bg obs v hJ (fun j => vtot_pos hv hobs j)]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hs : CoreVector.spread (fun j => vtot obs v j / vall obs v)
      (fun x => cohortMean obs v X x.1 x.2) ω p r = spreadI obs v (cellData X ω) p r := by
    simp only [CoreVector.spread, Matrix.of_apply, spreadI, cohortMean_eq]
  have h3 : ∑ j, vtot obs v j / vall obs v * (1 - vtot obs v j / vall obs v)
      = 1 - ∑ j, (vtot obs v j / vall obs v) ^ 2 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw, sq]
  rw [hs, withinS_eq, h3]
  unfold lambdaHatI
  have hD := sum_weight_sq_ne_one hv hobs hJ
  have hD' : 1 - ∑ j, (vtot obs v j / vall obs v) ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hD)
  generalize (∑ j, (vtot obs v j / vall obs v) ^ 2) = a at hD' ⊢
  generalize spreadI obs v (cellData X ω) p r = B
  generalize withinSI obs v (cellData X ω) p r = W
  field_simp

end Link

namespace Cells

variable [DecidableEq J] [DecidableEq T] {m : P → ℝ} {Λ S : Matrix P P ℝ} {Pr : Measure Ω}
  [IsProbabilityMeasure Pr] (C : Cells obs v m Λ S Pr) [Fintype J] [Fintype P] [DecidableEq P]

/-- **From the Core statement to random variables**: a function of the cells that is unbiased
(`Core.UnbiasedMean`) for the table `layerCov` and a level per layer has expectation `θ` in every
world with these first and second moments (`Core.UnbiasedMean.integral_eq`). -/
theorem integral_cellData {f : (Idx obs P → ℝ) → ℝ} {θ : ℝ}
    (h : Core.UnbiasedMean (layerCov obs v Λ S) (commonDesign obs) f θ) :
    Pr[fun ω => f (cellData C.X ω)] = θ :=
  h.integral_eq (P := Pr) (fun x ω => C.X x.1 x.2.1 x.2.2 ω) m
    (fun x => C.memLp x.1 x.2.1 x.2.1.2 x.2.2)
    (fun x => by
      rw [C.mean x.1 x.2.1 x.2.1.2 x.2.2]
      simp [commonDesign, Matrix.mulVec, dotProduct])
    (fun x y => C.cov x.1 x.2.1 x.2.1.2 y.1 y.2.1 y.2.1.2 x.2.2 y.2.2)

/-- **The within estimator is unbiased**: `E Ŝ = S`, in every world with these moments, provided
some cohort has two years (`Σⱼ(Tⱼ − 1) ≠ 0`). The Core instance `withinSI_unbiased_common`, read on
random variables. -/
theorem withinS_unbiased (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) :
    Matrix.of (fun p r => Pr[fun ω => withinS obs v C.X ω p r]) = S := by
  ext p r
  have h := C.integral_cellData (withinSI_unbiased_common hv hobs hdf Λ S p r)
  simp only [Matrix.of_apply]
  simp_rw [withinS_eq]
  exact h

/-- **The between estimator (B&G 4.26, coverage-weighted collective) is unbiased**: `E Λ̂ = Λ`,
for at least two cohorts and two years in some cohort. Distribution-free. The Core instance
`lambdaHatI_unbiased`, read on random variables. -/
theorem lambdaHat_unbiased (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (hJ : 2 ≤ Fintype.card J) (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) :
    Matrix.of (fun p r => Pr[fun ω => lambdaHat obs v C.X ω p r]) = Λ := by
  ext p r
  have h := C.integral_cellData (lambdaHatI_unbiased hv hobs hJ hdf Λ S p r)
  simp only [Matrix.of_apply]
  simp_rw [lambdaHat_eq hv hobs hJ]
  exact h

end Cells

end Credibility.LayerEstimation
