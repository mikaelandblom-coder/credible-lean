import Credibility.CoreVectorMoments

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

Not covered: the plug-in's MSE (the blends with `Ŝ`, `Λ̂` in place of `S`, `Λ`), and the PSD
projection of `Λ̂` (`ConeProjection`), which gives up unbiasedness.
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

namespace Cells

variable [DecidableEq J] [DecidableEq T] {m : P → ℝ} {Λ S : Matrix P P ℝ} {Pr : Measure Ω}
  [IsProbabilityMeasure Pr] (C : Cells obs v m Λ S Pr) (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)

variable [Fintype J]

include hv hobs in
/-- **The within estimator is unbiased**: `E Ŝ = S`, in every world with these moments, provided
some cohort has two years (`Σⱼ(Tⱼ − 1) ≠ 0`). -/
theorem withinS_unbiased (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) :
    Matrix.of (fun p r => Pr[fun ω => withinS obs v C.X ω p r]) = S := by
  ext p r
  simp only [Matrix.of_apply, withinS, withinSum, Matrix.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => C.integrable_within_cohort j p r]
  simp only [C.integral_within_cohort hv hobs, ← sum_mul]
  field_simp

include hv hobs in
/-- **The between estimator (B&G 4.26, coverage-weighted collective) is unbiased**: `E Λ̂ = Λ`,
for at least two cohorts and two years in some cohort. Distribution-free. -/
theorem lambdaHat_unbiased [Fintype P] [DecidableEq P] (hJ : 2 ≤ Fintype.card J) (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) :
    Matrix.of (fun p r => Pr[fun ω => lambdaHat obs v C.X ω p r]) = Λ := by
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => vtot_pos hv hobs j) univ_nonempty
  set w : J → ℝ := fun j => vtot obs v j / vall obs v with hwdef
  have hwpos : ∀ j, 0 < w j := fun j => div_pos (vtot_pos hv hobs j) hall
  have hw : ∑ j, w j = 1 := by rw [hwdef, ← sum_div]; exact div_self hall.ne'
  have hw2 : ∑ j, w j ^ 2 ≠ 1 := by
    have hw1 : ∀ j, w j < 1 := by
      intro j
      obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by omega) j
      have e := Finset.add_sum_erase univ w (mem_univ j)
      have h2 : 0 < ∑ x ∈ univ.erase j, w x := sum_pos (fun x _ => hwpos x) ⟨k, by simp [hk]⟩
      linarith
    have : ∑ j, w j ^ 2 < ∑ j, w j :=
      sum_lt_sum_of_nonempty univ_nonempty fun j _ => by nlinarith [hwpos j, hw1 j]
    linarith
  have hS := C.withinS_unbiased hv hobs hdf
  have hSe : ∀ p r, Pr[fun ω => withinS obs v C.X ω p r] = S p r := fun p r => by
    simpa using congrFun (congrFun hS p) r
  have hSi : ∀ p r, Integrable (fun ω => withinS obs v C.X ω p r) Pr := fun p r => by
    simp only [withinS, withinSum, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (integrable_finsetSum _ fun j _ => C.integrable_within_cohort j p r).const_mul _
  exact CoreVector.integral_correctedLambda (fun x => cohortMean obs v C.X x.1 x.2) m Λ
    (fun j i => if j = i then (vtot obs v j)⁻¹ • S else 0)
    (fun x => C.memLp_cohortMean x.1 x.2) (fun x => C.integral_cohortMean hv hobs x.1 x.2)
    (fun j i p r => by
      rw [C.cov_cohortMean hv hobs]
      by_cases h : j = i <;> simp [h, div_eq_inv_mul])
    w hw hw2 _
    (fun i k p r => by
      by_cases h : i = k
      · simpa [h] using (hSi p r).const_mul (vtot obs v k)⁻¹
      · simp [h])
    (fun i k p r => by
      by_cases h : i = k <;> simp [h, integral_const_mul, hSe])

end Cells

end Credibility.LayerEstimation
