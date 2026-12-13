import Credibility.Core.CoreHenderson
/-!
# Estimating the layer moments `S` and `Λ` (multidimensional Bühlmann–Straub, distribution-free)

`Layers.lean` compares the layer blends for given `Λ` (between cohorts) and `S` (within a cohort);
S93 estimated both from the LGPIF data. Here the two estimators are unbiased in every world with
the right first and second moments.

The data: cohort `j` is observed in the years `Tⱼ` (`obs j`, unequal lengths allowed), cell `(j, t)`
has a vector `Xⱼₜ` (one pure premium per layer `p`) and one volume `vⱼₜ > 0` shared by its layers
(e.g. the coverage: Bühlmann & Gisler 2005, (7.31), one weight per cell). Only moments are assumed
(`Hetero`: card `j` has its own `mⱼ`, `Λⱼ`, `Sⱼ`; `Cells`: the same for every card):
`E Xⱼₜ = mⱼ`, `cov(Xⱼₜ, Xᵢₛ) = δⱼᵢ(Λⱼ + δₜₛ Sⱼ/vⱼₜ)`: cohorts uncorrelated, a cohort's years share
its level (`Λⱼ`) and have uncorrelated noise `Sⱼ/vⱼₜ` across years, with any covariance across layers.

**One definition per estimator** (`notes/unification.md` §5 U1e). The data are a vector on the
observed cells × layers (`Idx`, any `T`); each estimator is a function of that vector:
* `cmI`: the cohort means `X̄ⱼ = Σₜ (vⱼₜ/vⱼ)Xⱼₜ`;
* `withinSI`: `Ŝ = Σⱼ Σₜ vⱼₜ(Xⱼₜ − X̄ⱼ)(Xⱼₜ − X̄ⱼ)ᵀ / Σⱼ(Tⱼ − 1)`;
* `lambdaHatI`: `Λ̂ = (1 − Σⱼ(vⱼ/v)²)⁻¹(B − ((J − 1)/v)Ŝ)`, `B` the coverage-weighted spread of the
  cohort means (`spreadI`); B&G's (4.26) in matrix form (`lambdaHatI_eq_bg`).
The random estimator is the same function of the cells, `cellData X ω`.

**At the level of `K`**: the covariance table `layerCov` has a `Λⱼ`, `Sⱼ` per cohort and is linear
in them (`layerCov_eq_linCov`). For that table:
* `withinSI_unbiased`: `Ŝ` is unbiased for `S̄ = Σⱼ(Tⱼ − 1)Sⱼ / Σⱼ(Tⱼ − 1)` (`sbar`), whatever the
  cohort levels (design `cohortDesign`);
* `lambdaHatI_unbiased`: under one level per layer (`commonDesign`), `Λ̂` is unbiased for
  `(1 − Σw²)⁻¹(Σⱼ wⱼ(1 − wⱼ)Λⱼ + v⁻¹Σⱼ(1 − wⱼ)(Sⱼ − S̄))`, `wⱼ = vⱼ/v`.
Each is a use of `Core.unbiasedMean_weighted_spread` (over the cells of a cohort; over the cohort
means). With common `Λ`, `S` the values are `S` and `Λ`.

**On random variables** (`Hetero.integral_cellData`): an unbiased form of the cells has expectation
`θ + f(μ)` in every world with these moments, `μ` the cell means (`Core.UnbiasedMean.integral_eq_add`),
and `f(μ) = 0` when `μ` lies in the design (`Core.UnbiasedMean.apply_mulVec_eq_zero`). So
`Cells.withinS_unbiased`, `Cells.lambdaHat_unbiased` (`E Ŝ = S`, `E Λ̂ = Λ`) are one line each, and
cards whose moments differ (`LayerLimits`, Finding 96) need no moment lemma of their own.

Entry by entry these are the scalar Bühlmann–Straub estimators (eqs. (37)–(41) with independent
cohorts): each entry `(p, r)` is a bilinear form in the layer data. The volume shared by the layers
matters: with a volume per layer and noise `S/√(vⱼₜ⁽ᵖ⁾vⱼₜ⁽ʳ⁾)`, the weighted cross-products
`Σₜ √(vⱼₜ⁽ᵖ⁾vⱼₜ⁽ʳ⁾)(Xⱼₜₚ − X̄ⱼₚ)(Xⱼₜᵣ − X̄ⱼᵣ)` have mean `(Tⱼ − 2 + R²/(vⱼ⁽ᵖ⁾vⱼ⁽ʳ⁾))Sₚᵣ`,
`R = Σₜ √(vⱼₜ⁽ᵖ⁾vⱼₜ⁽ʳ⁾)`, below `(Tⱼ − 1)Sₚᵣ` unless the layers' volumes are proportional
(Finding 59; the per-pair count of eq. (39) corrects it).

Not of the form: the cohort means (linear in the data, an input of `Λ̂`) and the PSD projection of
`Λ̂` (`ConeProjection`, nonlinear, gives up unbiasedness). `Λ̂` is also the Henderson III solution
for `(Λₚᵣ, Sₚᵣ)` from the within-sum and the spread (a 2×2 system per entry), solved by hand here
rather than through `Core.henderson`. Not covered: the plug-in's MSE.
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

/-- The pooled noise `S̄ = Σⱼ(Tⱼ − 1)Sⱼ / Σⱼ(Tⱼ − 1)`, weighted by the degrees of freedom. -/
noncomputable def sbar [Fintype J] (S : J → Matrix P P ℝ) : Matrix P P ℝ :=
  (∑ j, ((#(obs j) : ℝ) - 1))⁻¹ • ∑ j, ((#(obs j) : ℝ) - 1) • S j

variable {obs v}

/-- With a common noise, `S̄ = S` (some cohort has two years). -/
lemma sbar_const [Fintype J] (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) (S : Matrix P P ℝ) :
    sbar obs (fun _ => S) = S := by
  rw [sbar, ← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hdf, one_smul]

lemma vtot_pos (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty) (j : J) :
    0 < vtot obs v j := sum_pos (fun t ht => hv j t ht) (hobs j)

/-! ### The estimators as Core instances (part D)

`Ŝ` and `Λ̂` are quadratic forms in the cell data with mean `Xβ` and a covariance table linear in
`(Λⱼ, Sⱼ)`, so `Core.UnbiasedMean` (`CoreHenderson`) applies; the data live on their own index
(observed cells × layers, any `T`), not on `J × T`. Both are instances of the one Core result
`Core.unbiasedMean_weighted_spread` (a weighted sum of squares around the weighted mean of linear
estimates that share one estimand): `Ŝ` over the cells of each cohort, the spread of `Λ̂` over the
cohort means. Nothing about moments is proved here: `UnbiasedMean.integral_eq_add` turns each
statement into one about random variables with these first and second moments
(`Hetero.integral_cellData`). -/

/-- The index of the data: the observed cells `(j, t ∈ Tⱼ)` times the layers `p`. -/
abbrev Idx (obs : J → Finset T) (P : Type*) := Σ j : J, ↥(obs j) × P

/-- The entry `(j, t, p)` of the index. -/
abbrev idx {obs : J → Finset T} (j : J) (t : ↥(obs j)) (p : P) : Idx obs P := ⟨j, (t, p)⟩

section Table

variable [DecidableEq J] [DecidableEq T] (obs : J → Finset T) (v : J → T → ℝ)

/-- **The covariance table of `Hetero`** on the index:
`cov(Xⱼₜₚ, Xᵢₛᵣ) = δⱼᵢ((Λⱼ)ₚᵣ + δₜₛ(Sⱼ)ₚᵣ/vⱼₜ)`, a level covariance and a noise per cohort (`Cells`:
the same for all). Linear in `(Λⱼ, Sⱼ)`: `layerCov_eq_linCov`. -/
noncomputable def layerCov (Λ S : J → Matrix P P ℝ) : Idx obs P → Idx obs P → ℝ := fun x y =>
  if x.1 = y.1 then Λ x.1 x.2.2 y.2.2
    + (if (x.2.1 : T) = y.2.1 then S x.1 x.2.2 y.2.2 / v x.1 x.2.1 else 0) else 0

/-- The table at two entries. -/
lemma layerCov_idx (Λ S : J → Matrix P P ℝ) (j i : J) (t : ↥(obs j)) (s : ↥(obs i)) (p r : P) :
    layerCov obs v Λ S (idx j t p) (idx i s r)
      = if j = i then Λ j p r + (if (t : T) = s then S j p r / v j t else 0) else 0 := rfl

variable [Fintype J] [Fintype P]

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
`layerCov` shape: `Σⱼ Σₜ vⱼₜ(Xⱼₜ − X̄ⱼ)(Xⱼₜ − X̄ⱼ)ᵀ` has mean `Σⱼ(Tⱼ − 1)(Sⱼ)ₚᵣ` under the design with
one level per cohort and layer: the levels `Λⱼ` cancel within a cohort. The case of `Core.unbiasedMean_weighted_spread` with the cells of a
cohort as the estimates. -/
theorem withinSumI_unbiased (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (Λ S : J → Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (cohortDesign obs) (fun y => withinSumI obs v y p r)
      (∑ j, ((#(obs j) : ℝ) - 1) * S j p r) := by
  have hj : ∀ j, Core.UnbiasedMean (layerCov obs v Λ S) (cohortDesign obs)
      (fun y => ∑ t : ↥(obs j), v j t * ((y (idx j t p) - cmI obs v y j p)
        * (y (idx j t r) - cmI obs v y j r))) (((#(obs j) : ℝ) - 1) * S j p r) := by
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
            (Λ j p r + S j p r / v j ↑x - (Λ j p r + if (x : T) = x_1 then S j p r / v j ↑x else 0) -
                (Λ j p r + if (x_1 : T) = x then S j p r / v j ↑x_1 else 0) +
              (Λ j p r + S j p r / v j ↑x_1))
          = S j p r * (v j x_1 + v j x) - (if x = x_1 then 2 * S j p r * v j x else 0) := by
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

/-- **`Ŝ` is unbiased for the pooled noise `S̄`** (`Core.UnbiasedMean`), whatever the cohort levels
and level covariances: `S̄ = Σⱼ(Tⱼ − 1)Sⱼ / Σⱼ(Tⱼ − 1)` (`sbar`), `S` when the noise is common
(`sbar_const`). -/
theorem withinSI_unbiased (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)
    (Λ S : J → Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (cohortDesign obs) (fun y => withinSI obs v y p r)
      (sbar obs S p r) :=
  ((withinSumI_unbiased hv hobs Λ S p r).const_mul (∑ j, ((#(obs j) : ℝ) - 1))⁻¹).congr
    (fun _ => rfl) (by simp [sbar, Matrix.sum_apply])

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
    (Λ S : J → Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (commonDesign obs) (fun y => withinSI obs v y p r)
      (sbar obs S p r) := by
  rw [← cohortDesign_mul_levelMap]
  exact (withinSI_unbiased hv hobs Λ S p r).of_mul _

end Within

section Param

variable [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P] [DecidableEq P]
  (obs : J → Finset T) (v : J → T → ℝ)

/-- The tables `Vₗ` of the parameters `l = (b, j, p, r)`: `(Λⱼ)ₚᵣ` (`b = false`) and `(Sⱼ)ₚᵣ`
(`b = true`). -/
noncomputable def layerV : Bool × J × P × P → Matrix (Idx obs P) (Idx obs P) ℝ := fun b =>
  Matrix.of fun x y =>
    if x.1 = b.2.1 ∧ y.1 = b.2.1 ∧ x.2.2 = b.2.2.1 ∧ y.2.2 = b.2.2.2 then
      (if b.1 then (if (x.2.1 : T) = y.2.1 then 1 / v x.1 x.2.1 else 0) else 1) else 0

/-- The parameters `θₗ`, the entries of the `Λⱼ` and `Sⱼ`. -/
def layerParam (Λ S : J → Matrix P P ℝ) : Bool × J × P × P → ℝ := fun b =>
  if b.1 then S b.2.1 b.2.2.1 b.2.2.2 else Λ b.2.1 b.2.2.1 b.2.2.2

/-- **The covariance is linear in the parameters**: `layerCov = Σₗ θₗVₗ` (`Core.linCov`), the form
`Core.henderson_unbiased` and `Core.UnbiasedMean` are about. -/
theorem layerCov_eq_linCov (Λ S : J → Matrix P P ℝ) :
    layerCov obs v Λ S = Core.linCov (layerV obs v) (layerParam Λ S) := by
  funext x y
  simp only [Core.linCov, layerV, layerParam, Matrix.of_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, layerCov]
  by_cases h : x.1 = y.1
  · simp [h, mul_ite, ite_and, div_eq_mul_inv]
    ring
  · have hn : ∀ a b c, ¬(x.1 = a ∧ y.1 = a ∧ x.2.2 = b ∧ y.2.2 = c) :=
      fun a b c ⟨h1, h2, _⟩ => h (h1.trans h2.symm)
    simp [h, hn]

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
/-- **The cohort means' covariance, at table level**: `cov(X̄ⱼₚ, X̄ₖᵣ) = δⱼₖ((Λⱼ)ₚᵣ + (Sⱼ)ₚᵣ/vⱼ)`. -/
lemma bil_cmv (Λ S : J → Matrix P P ℝ) (j k : J) (p r : P) :
    Core.bil (layerCov obs v Λ S) (cmv obs v j p) (cmv obs v k r)
      = if j = k then Λ j p r + S j p r / vtot obs v j else 0 := by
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
        * (Λ j p r + if (t : T) = s then S j p r / v j t else 0)
          = Λ j p r + S j p r / vtot obs v j := by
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

omit [DecidableEq T] [Fintype P] [DecidableEq P] in
/-- The pair-sum of the spread: for weights summing to one,
`½ Σₓ Σᵧ wₓwᵧ(Kₓ − δₓᵧKₓ − δᵧₓKᵧ + Kᵧ) = Σⱼ wⱼ(1 − wⱼ)Kⱼ`. -/
lemma sum_pair_spread (w K : J → ℝ) (hw : ∑ j, w j = 1) :
    1 / (2 * 1) * ∑ x, ∑ x1, w x * w x1 *
        (K x - (if x = x1 then K x else 0) - (if x1 = x then K x1 else 0) + K x1)
      = ∑ j, w j * (1 - w j) * K j := by
  have e : ∀ x x1, w x * w x1 *
      (K x - (if x = x1 then K x else 0) - (if x1 = x then K x1 else 0) + K x1)
      = w x1 * (w x * K x) + w x * (w x1 * K x1) - (if x = x1 then 2 * (w x * (w x * K x)) else 0) := by
    intro x x1
    by_cases h : x = x1
    · subst h; simp; ring
    · simp [h, Ne.symm h]; ring
  have e2 : ∑ j, w j * (1 - w j) * K j = ∑ j, w j * K j - ∑ j, w j * (w j * K j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hw, sum_ite_eq, mem_univ,
    ite_true, one_mul, e2]
  ring

include hv hobs in
/-- **The spread of the cohort means is an unbiased quadratic form** under the common level:
mean `Σⱼ wⱼ(1 − wⱼ)(Λⱼ + Sⱼ/vⱼ)`, `wⱼ = vⱼ/v`. The case of `Core.unbiasedMean_weighted_spread` with
the cohort means as the estimates. -/
theorem spreadI_unbiased (hJ : 2 ≤ Fintype.card J) (Λ S : J → Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (commonDesign obs) (fun y => spreadI obs v y p r)
      (∑ j, vtot obs v j / vall obs v * (1 - vtot obs v j / vall obs v)
        * (Λ j p r + S j p r / vtot obs v j)) := by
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
    exact sum_pair_spread (fun j => vtot obs v j / vall obs v)
      (fun j => Λ j p r + S j p r / vtot obs v j) hw

include hv hobs in
/-- **What `Λ̂` is unbiased for** (`Core.UnbiasedMean`, one level per layer), for at least two
cohorts: with `wⱼ = vⱼ/v` and `S̄` the pooled noise (`sbar`),
`(1 − Σⱼwⱼ²)⁻¹(Σⱼ wⱼ(1 − wⱼ)(Λⱼ)ₚᵣ + v⁻¹Σⱼ(1 − wⱼ)((Sⱼ)ₚᵣ − S̄ₚᵣ))`. With common `Λ`, `S` this is
`Λₚᵣ` (`Cells.lambdaHat_unbiased`); cards whose moments differ: `LayerLimits`, Finding 96. -/
theorem lambdaHatI_unbiased (hJ : 2 ≤ Fintype.card J) (Λ S : J → Matrix P P ℝ) (p r : P) :
    Core.UnbiasedMean (layerCov obs v Λ S) (commonDesign obs) (fun y => lambdaHatI obs v y p r)
      ((1 - ∑ j, (vtot obs v j / vall obs v) ^ 2)⁻¹ *
        (∑ j, vtot obs v j / vall obs v * (1 - vtot obs v j / vall obs v) * Λ j p r
          + (vall obs v)⁻¹ * ∑ j, (1 - vtot obs v j / vall obs v) * (S j p r - sbar obs S p r))) := by
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => vtot_pos hv hobs j) univ_nonempty
  have hw : ∑ j, vtot obs v j / vall obs v = 1 := by
    rw [← sum_div]; exact div_self hall.ne'
  refine (((spreadI_unbiased hv hobs hJ Λ S p r).add
    ((withinSI_unbiased_common hv hobs Λ S p r).const_mul
      (-(((Fintype.card J : ℝ) - 1) / vall obs v)))).const_mul
    (1 - ∑ j, (vtot obs v j / vall obs v) ^ 2)⁻¹).congr (fun y => ?_) ?_
  · simp only [lambdaHatI]; ring
  · congr 1
    have e1 : ∀ j, vtot obs v j / vall obs v * (1 - vtot obs v j / vall obs v)
        * (Λ j p r + S j p r / vtot obs v j)
        = vtot obs v j / vall obs v * (1 - vtot obs v j / vall obs v) * Λ j p r
          + (vall obs v)⁻¹ * ((1 - vtot obs v j / vall obs v) * S j p r) := fun j => by
      have := (vtot_pos hv hobs j).ne'; have := hall.ne'
      field_simp
    have e2 : ∑ j, (1 - vtot obs v j / vall obs v) * (S j p r - sbar obs S p r)
        = ∑ j, (1 - vtot obs v j / vall obs v) * S j p r
          - ((Fintype.card J : ℝ) - 1) * sbar obs S p r := by
      have hJs : ∑ j : J, (1 - vtot obs v j / vall obs v) = (Fintype.card J : ℝ) - 1 := by
        rw [sum_sub_distrib, hw]; simp
      rw [← hJs, sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun j _ => e1 j, sum_add_distrib, ← mul_sum, e2]
    ring

omit [DecidableEq T] [Fintype P] [DecidableEq P] in
include hv hobs in
/-- **B&G's (4.26) in matrix form.** With the collective `X̄ = Σⱼ (vⱼ/v)X̄ⱼ`, the spread
`B = Σⱼ (vⱼ/v)(X̄ⱼ − X̄)(X̄ⱼ − X̄)ᵀ` (`spreadI`) and `c = (J − 1)/J / Σⱼ (vⱼ/v)(1 − vⱼ/v)`,
`Λ̂ = c(J/(J − 1)·B − J·Ŝ/v)`, for at least two cohorts. -/
theorem lambdaHatI_eq_bg (hJ : 2 ≤ Fintype.card J) (y : Idx obs P → ℝ) (p r : P) :
    lambdaHatI obs v y p r
      = ((Fintype.card J : ℝ) - 1) / Fintype.card J
          / (∑ j, vtot obs v j / vall obs v * (1 - vtot obs v j / vall obs v)) *
        ((Fintype.card J : ℝ) / (Fintype.card J - 1) * spreadI obs v y p r
          - (Fintype.card J : ℝ) / vall obs v * withinSI obs v y p r) := by
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => vtot_pos hv hobs j) univ_nonempty
  have hw : ∑ j, vtot obs v j / vall obs v = 1 := by
    rw [← sum_div]; exact div_self hall.ne'
  have h3 : ∑ j, vtot obs v j / vall obs v * (1 - vtot obs v j / vall obs v)
      = 1 - ∑ j, (vtot obs v j / vall obs v) ^ 2 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw, sq]
  have hD : 1 - ∑ j, (vtot obs v j / vall obs v) ^ 2 ≠ 0 :=
    sub_ne_zero.2 (Ne.symm (sum_weight_sq_ne_one hv hobs hJ))
  have hJ2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have hJ1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have hJ0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  rw [h3, lambdaHatI]
  generalize (∑ j, (vtot obs v j / vall obs v) ^ 2) = a at hD ⊢
  have := hall.ne'
  field_simp

end Spread


/-! ### On random variables

The random estimators are the functions above applied to the cells, `cellData X ω`; one lemma
(`Hetero.integral_cellData`) turns every Core statement into an expectation. -/

section Link

variable {Ω : Type*} [MeasurableSpace Ω] [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype P]
  [DecidableEq P] {obs : J → Finset T} {v : J → T → ℝ}

/-- The cells of a world at `ω`, as a point of the table index. -/
def cellData (X : J → T → P → Ω → ℝ) (ω : Ω) : Idx obs P → ℝ :=
  fun x => X x.1 x.2.1 x.2.2 ω

/-- The cell means `mⱼₚ`, as a point of the table index. -/
def cellMean (m : J → P → ℝ) : Idx obs P → ℝ := fun x => m x.1 x.2.2

omit [DecidableEq T] in
/-- Cell means of cards lie in the design with one level per cohort and layer. -/
lemma cellMean_eq_cohortDesign (m : J → P → ℝ) :
    (cellMean m : Idx obs P → ℝ) = cohortDesign obs *ᵥ fun b => m b.1 b.2 := by
  funext x
  simp [cellMean, cohortDesign, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_and]

omit [DecidableEq J] [DecidableEq T] [Fintype J] in
/-- Common cell means lie in the design with one level per layer. -/
lemma cellMean_const (m : P → ℝ) :
    (cellMean (fun _ => m) : Idx obs P → ℝ) = commonDesign obs *ᵥ m := by
  funext x
  simp [cellMean, commonDesign, Matrix.mulVec, dotProduct]

namespace Hetero

variable {m : J → P → ℝ} {Λ S : J → Matrix P P ℝ} {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  (C : Hetero obs v m Λ S Pr)

omit [DecidableEq P] in
/-- **From the Core statement to random variables**: a function `f` of the cells that is unbiased
(`Core.UnbiasedMean`) for `θ` under the table `layerCov` and any design has expectation
`θ + f(m)` in every world with these first and second moments (`m` the cell means,
`Core.UnbiasedMean.integral_eq_add`); `f(m) = 0` when the means lie in the design
(`Core.UnbiasedMean.apply_mulVec_eq_zero`, `cellMean_eq_cohortDesign`, `cellMean_const`). -/
theorem integral_cellData {B : Type*} [Fintype B] {X : Matrix (Idx obs P) B ℝ}
    {f : (Idx obs P → ℝ) → ℝ} {θ : ℝ} (h : Core.UnbiasedMean (layerCov obs v Λ S) X f θ) :
    Pr[fun ω => f (cellData C.X ω)] = θ + f (cellMean m) :=
  h.integral_eq_add (P := Pr) (fun x ω => C.X x.1 x.2.1 x.2.2 ω) (cellMean m)
    (fun x => C.memLp x.1 x.2.1 x.2.1.2 x.2.2) (fun x => C.mean x.1 x.2.1 x.2.1.2 x.2.2)
    (fun x y => C.cov x.1 x.2.1 x.2.1.2 y.1 y.2.1 y.2.1.2 x.2.2 y.2.2)

end Hetero

namespace Cells

variable {m : P → ℝ} {Λ S : Matrix P P ℝ} {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  (C : Cells obs v m Λ S Pr) (hv : ∀ j, ∀ t ∈ obs j, 0 < v j t) (hobs : ∀ j, (obs j).Nonempty)

include hv hobs in
/-- **The within estimator is unbiased**: `E Ŝ = S`, in every world with these moments, provided
some cohort has two years (`Σⱼ(Tⱼ − 1) ≠ 0`). `withinSI_unbiased` at common moments. -/
theorem withinS_unbiased (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) :
    Matrix.of (fun p r => Pr[fun ω => withinSI obs v (cellData C.X ω) p r]) = S := by
  ext p r
  have h := withinSI_unbiased hv hobs (fun _ => Λ) (fun _ => S) p r
  rw [Matrix.of_apply, Hetero.integral_cellData C h, cellMean_eq_cohortDesign,
    h.apply_mulVec_eq_zero, add_zero, sbar_const hdf]

include hv hobs in
/-- **The between estimator (B&G 4.26, coverage-weighted collective) is unbiased**: `E Λ̂ = Λ`,
for at least two cohorts and two years in some cohort. Distribution-free. `lambdaHatI_unbiased`
at common moments. -/
theorem lambdaHat_unbiased (hJ : 2 ≤ Fintype.card J) (hdf : ∑ j, ((#(obs j) : ℝ) - 1) ≠ 0) :
    Matrix.of (fun p r => Pr[fun ω => lambdaHatI obs v (cellData C.X ω) p r]) = Λ := by
  ext p r
  have h := lambdaHatI_unbiased hv hobs hJ (fun _ => Λ) (fun _ => S) p r
  rw [Matrix.of_apply, Hetero.integral_cellData C h, cellMean_const, h.apply_mulVec_eq_zero,
    add_zero, sbar_const hdf]
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  have hall : 0 < vall obs v := sum_pos (fun j _ => vtot_pos hv hobs j) univ_nonempty
  have hw : ∑ j, vtot obs v j / vall obs v = 1 := by
    rw [← sum_div]; exact div_self hall.ne'
  have hD : 1 - ∑ j, (vtot obs v j / vall obs v) ^ 2 ≠ 0 :=
    sub_ne_zero.2 (Ne.symm (sum_weight_sq_ne_one hv hobs hJ))
  have h3 : ∑ j, vtot obs v j / vall obs v * (1 - vtot obs v j / vall obs v)
      = 1 - ∑ j, (vtot obs v j / vall obs v) ^ 2 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw, sq]
  simp only [sub_self, mul_zero, sum_const_zero, add_zero, ← sum_mul, h3]
  rw [← mul_assoc, inv_mul_cancel₀ hD, one_mul]

end Cells

end Link

end Credibility.LayerEstimation
