import Credibility.Core.Blend
/-!
# Bornhuetter–Ferguson, chain ladder and Benktander as one credibility blend

One accident row: `R` is the amount reported so far (the seen part), `V` the amount still to
come (the unseen part), `U = R + V` the ultimate. The development pattern says
`E R = p μ` and `E U = μ`, with `p ∈ (0, 1)` the developed share and `μ` the prior ultimate
(e.g. a Bühlmann–Straub estimate from mature years, `notes/card-data.md`).
Two classical predictors of `U`:

* chain ladder (CL): `R / p`;
* Bornhuetter–Ferguson (BF): `R + (1 - p) μ`.

Both have mean `μ`, so the blend `Z · CL + (1 - Z) · BF` is the thesis's two-estimator
blend (§2.1.1, eq. (7), `BlendMoments`) with CL as the "cohort" estimate, BF as the
"portfolio" estimate and `U` as the target. Its six second moments follow from
`r = Var R`, `c = Cov(R, V)`, `v = Var V` alone (`moments`); as everywhere in the core they
are given numbers, nothing distributional is assumed.

Every affine predictor `μ + β (R - p μ)` with mean `μ` is such a blend
(`blend_eq_affine`, `Z = p (β - 1) / (1 - p)`), so the BLUP of `U` given `R` (prior mean known)
is the blend at the best factor, which is (`bestZ_eq`)

  `Z* = p c / ((1 - p) r) = Cov(V, R) / Var R ÷ ((1 - p) / p)`,

the regression slope of the unseen on the seen, measured against the slope `(1 - p) / p`
that chain ladder implies. Special cases:

* `c = 0` (unseen uncorrelated with seen): `Z* = 0`, BF (`bestZ_bf`);
* `R = p U` (the shock multiplies the whole ultimate): `Z* = 1`, CL (`bestZ_cl`);
* `R = p U + ε` with `Var U = τ²`, `Var ε = σ²`, `Cov(U, ε) = 0`:
  `Z* = p (p (1 - p) τ² - σ²) / ((1 - p) (p² τ² + σ²))` (`bestZ_noise`), always `≤ 1`
  (`bestZ_noise_le_one`), and `≥ 0` iff `σ² ≤ p (1 - p) τ²`;
* Mack (2000)'s scaling `σ² = p (1 - p) s²`: `Z* = p (τ² - s²) / (p τ² + (1 - p) s²)`
  (`bestZ_mack`), i.e. Mack's `p / (p + t)` with `t = s² / (τ² - s²)`.
  Benktander's method is the blend at `Z = p` (`benktander_eq`).

A wrong prior (`μ̂ = μ + δ`) adds `((1 - Z)(1 - p) δ)²` to the error, as if BF had the extra
variance `((1 - p) δ)²` (`biased`, `errVar_biased`), and the best factor becomes the
credibility mix `(r Z* + p² δ² · 1) / (r + p² δ²)` of `Z*` and CL (`bestZ_biased`):
a prior bias pulls the weight towards chain ladder. Finding 76. A random prior `U₀`
independent of `R, V` with `Var U₀ = v₀` does the same with `δ² = v₀` (`bestZ_randomPrior`,
Mack 2000 Thm 2).
-/

namespace Credibility
namespace Benktander

/-- The second moments of the blend `Z · (R / p) + (1 - Z) · (R + (1 - p) μ)` as a predictor
of `U = R + V`, from `r = Var R`, `c = Cov(R, V)`, `v = Var V`: CL is the cohort estimate,
BF the portfolio estimate, `U` the target. -/
noncomputable def moments (p r c v : ℝ) : BlendMoments where
  varCohort := r / p ^ 2
  varPortfolio := r
  varTarget := r + 2 * c + v
  covEst := r / p
  covCohortTarget := (r + c) / p
  covPortfolioTarget := r + c

/-- Every blend of CL and BF is the affine predictor `μ + β (R - p μ)` with slope
`β = 1 + Z (1 - p) / p`: it has mean `μ` for every `Z`. -/
theorem blend_eq_affine {p : ℝ} (hp : p ≠ 0) (R μ Z : ℝ) :
    Z * (R / p) + (1 - Z) * (R + (1 - p) * μ) = μ + (1 + Z * (1 - p) / p) * (R - p * μ) := by
  field_simp; ring

/-- …and conversely every slope `β` is reached, at `Z = p (β - 1) / (1 - p)`. -/
theorem affine_eq_blend {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (R μ β : ℝ) :
    μ + β * (R - p * μ) =
      (p * (β - 1) / (1 - p)) * (R / p) + (1 - p * (β - 1) / (1 - p)) * (R + (1 - p) * μ) := by
  have : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  field_simp; ring

/-- Benktander's method, BF applied to the BF ultimate, is the blend at `Z = p`. -/
theorem benktander_eq (p R μ : ℝ) (hp : p ≠ 0) :
    R + (1 - p) * (R + (1 - p) * μ) = p * (R / p) + (1 - p) * (R + (1 - p) * μ) := by
  field_simp

/-- `Var(CL - BF) = r (1 - p)² / p²`. -/
theorem gap_eq {p : ℝ} (hp : p ≠ 0) (r c v : ℝ) :
    (moments p r c v).gap = r * (1 - p) ^ 2 / p ^ 2 := by
  simp only [BlendMoments.gap, moments]; field_simp; ring

theorem gap_pos {p r : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hr : 0 < r) (c v : ℝ) :
    0 < (moments p r c v).gap := by
  rw [gap_eq hp]
  have : 0 < (1 - p) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hp1))))
  positivity

/-- The best CL weight: `Z* = p c / ((1 - p) r)`. -/
theorem bestZ_eq {p r : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hr : r ≠ 0) (c v : ℝ) :
    (moments p r c v).bestZ = p * c / ((1 - p) * r) := by
  have : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  rw [BlendMoments.bestZ, gap_eq hp]
  simp only [moments]
  field_simp; ring

/-- The blend at `Z*` is the BLUP of the ultimate: no blend of CL and BF (equivalently, by
`affine_eq_blend`, no affine predictor with mean `μ`) has a smaller error variance. -/
theorem bestZ_optimal {p r : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hr : 0 < r) (c v z : ℝ) :
    (moments p r c v).errVar (moments p r c v).bestZ ≤ (moments p r c v).errVar z :=
  (moments p r c v).bestZ_optimal (gap_pos hp hp1 hr c v) z

/-- Bornhuetter–Ferguson is the BLUP exactly when the unseen part is uncorrelated with the
seen part. -/
theorem bestZ_bf {p r : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hr : r ≠ 0) (v : ℝ) :
    (moments p r 0 v).bestZ = 0 := by
  rw [bestZ_eq hp hp1 hr]; simp

theorem bestZ_eq_zero_iff {p r : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hr : r ≠ 0) (c v : ℝ) :
    (moments p r c v).bestZ = 0 ↔ c = 0 := by
  have : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  rw [bestZ_eq hp hp1 hr]
  constructor
  · intro h
    rcases div_eq_zero_iff.mp h with h | h
    · exact (mul_eq_zero.mp h).resolve_left hp
    · exact absurd h (mul_ne_zero this hr)
  · rintro rfl; simp

/-- Chain ladder is the BLUP when the reported amount is the share `p` of the ultimate
(`R = p U`, `Var U = τ²`): the shock multiplies the whole ultimate. -/
theorem bestZ_cl {p τ2 : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hτ : τ2 ≠ 0) :
    (moments p (p ^ 2 * τ2) (p * (1 - p) * τ2) ((1 - p) ^ 2 * τ2)).bestZ = 1 := by
  have : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  rw [bestZ_eq hp hp1 (by positivity)]
  field_simp

/-- Reported = share times ultimate plus noise: `R = p U + ε`, `Var U = τ²`, `Var ε = σ²`,
`Cov(U, ε) = 0`, so `Var R = p² τ² + σ²`, `Cov(R, V) = p (1 - p) τ² - σ²`,
`Var V = (1 - p)² τ² + σ²`. -/
theorem bestZ_noise {p τ2 σ2 : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hr : p ^ 2 * τ2 + σ2 ≠ 0) :
    (moments p (p ^ 2 * τ2 + σ2) (p * (1 - p) * τ2 - σ2) ((1 - p) ^ 2 * τ2 + σ2)).bestZ =
      p * (p * (1 - p) * τ2 - σ2) / ((1 - p) * (p ^ 2 * τ2 + σ2)) :=
  bestZ_eq hp hp1 hr _ _

/-- In the noise model the best CL weight never exceeds one: more than chain ladder needs a
negative noise variance. -/
theorem bestZ_noise_le_one {p τ2 σ2 : ℝ} (hp : 0 < p) (hp1 : p < 1) (hσ : 0 ≤ σ2)
    (hr : 0 < p ^ 2 * τ2 + σ2) :
    (moments p (p ^ 2 * τ2 + σ2) (p * (1 - p) * τ2 - σ2) ((1 - p) ^ 2 * τ2 + σ2)).bestZ ≤ 1 := by
  rw [bestZ_noise hp.ne' hp1.ne hr.ne', div_le_one (by nlinarith)]
  nlinarith

/-- …and it is nonnegative exactly when `σ² ≤ p (1 - p) τ²`, i.e. `Cov(R, V) ≥ 0`. -/
theorem bestZ_noise_nonneg_iff {p τ2 σ2 : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hr : 0 < p ^ 2 * τ2 + σ2) :
    0 ≤ (moments p (p ^ 2 * τ2 + σ2) (p * (1 - p) * τ2 - σ2) ((1 - p) ^ 2 * τ2 + σ2)).bestZ ↔
      σ2 ≤ p * (1 - p) * τ2 := by
  have h1 : 0 < 1 - p := sub_pos.mpr hp1
  rw [bestZ_noise hp.ne' hp1.ne hr.ne', div_nonneg_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · have := (mul_nonneg_iff_of_pos_left hp).mp h; linarith
    · nlinarith [mul_pos h1 hr]
  · intro h
    left
    exact ⟨mul_nonneg hp.le (by linarith), (mul_pos h1 hr).le⟩

/-- The error variance of the whole family when the noise adds to the ultimate: `R = p U + ε`,
future `V = (1 - p) U + η`, with `U, ε, η` uncorrelated (`Var U = τ²`, `Var ε = σ²`,
`Var η = σV²`), so `Var R = p² τ² + σ²`, `Cov(R, V) = p (1 - p) τ²`,
`Var V = (1 - p)² τ² + σV²`. The blend at `Z` has
`Var(blend - U) = (1 - Z)² (1 - p)² τ² + Z² (1 - p)² σ² / p² + σV²`
(Finding 88, target T4). -/
theorem errVar_noise_add {p τ2 σ2 σV2 : ℝ} (hp : p ≠ 0) (z : ℝ) :
    (moments p (p ^ 2 * τ2 + σ2) (p * (1 - p) * τ2) ((1 - p) ^ 2 * τ2 + σV2)).errVar z =
      (1 - z) ^ 2 * (1 - p) ^ 2 * τ2 + z ^ 2 * (1 - p) ^ 2 * σ2 / p ^ 2 + σV2 := by
  simp only [BlendMoments.errVar, moments]
  field_simp
  ring

/-- Benktander's method (`Z = p`): error variance `(1 - p)⁴ τ² + (1 - p)² σ² + σV²`. -/
theorem errVar_noise_add_benktander {p τ2 σ2 σV2 : ℝ} (hp : p ≠ 0) :
    (moments p (p ^ 2 * τ2 + σ2) (p * (1 - p) * τ2) ((1 - p) ^ 2 * τ2 + σV2)).errVar p =
      (1 - p) ^ 4 * τ2 + (1 - p) ^ 2 * σ2 + σV2 := by
  rw [errVar_noise_add hp]
  field_simp

/-- Mack (2000)'s scaling of the noise,`σ² = p (1 - p) s²` (`s² = E α²(U)` in his notation):
`Z* = p (τ² - s²) / (p τ² + (1 - p) s²)`, which is his `p / (p + t)` with
`t = s² / (τ² - s²)`. -/
theorem bestZ_mack {p τ2 s2 : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hd : p * τ2 + (1 - p) * s2 ≠ 0) :
    (moments p (p ^ 2 * τ2 + p * (1 - p) * s2) (p * (1 - p) * τ2 - p * (1 - p) * s2)
        ((1 - p) ^ 2 * τ2 + p * (1 - p) * s2)).bestZ =
      p * (τ2 - s2) / (p * τ2 + (1 - p) * s2) := by
  have h1 : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hr : p ^ 2 * τ2 + p * (1 - p) * s2 ≠ 0 := by
    rw [show p ^ 2 * τ2 + p * (1 - p) * s2 = p * (p * τ2 + (1 - p) * s2) by ring]
    exact mul_ne_zero hp hd
  rw [bestZ_eq hp hp1 hr]
  field_simp

/-! ### A CL weight fitted on a wrong `k` (Finding 133) -/

/-- **BF against chain ladder, Mack's `t` within a factor two.** Chain ladder is own experience and
BF the tariff. If the best weight has Mack's form `p/(p + t)`, `t > 0` (`bestZ_mack`, or a level plus
independent increments, `errVar_noise_add`), the weight `p/(p + t̂)` is never worse than BF if
`t ≤ 2t̂` and never worse than chain ladder if `t̂ ≤ 2t`. -/
theorem mack_factorTwo {p r c v t t' : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) (hr : 0 < r) (ht : 0 < t)
    (ht' : 0 < t') (hz : (moments p r c v).bestZ = p / (p + t)) :
    (t ≤ 2 * t' → (moments p r c v).errVar (p / (p + t')) ≤ (moments p r c v).errVar 0) ∧
      (t' ≤ 2 * t → (moments p r c v).errVar (p / (p + t')) ≤ (moments p r c v).errVar 1) :=
  (moments p r c v).errVar_factorTwo (gap_pos hp.ne' hp1 hr c v) hp ht ht' hz

/-- **No factor saves a positive CL weight when `Cov(R, V) ≤ 0`**: BF is then strictly better than
every blend with `Z > 0`. In the noise model `R = pU + ε` (`bestZ_noise`) this is
`σ² ≥ p(1 - p)τ²`, so there `σ²/τ²` within a factor two is not enough against BF. -/
theorem errVar_bf_lt {p r c v z : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (hc : c ≤ 0)
    (hz : 0 < z) : (moments p r c v).errVar 0 < (moments p r c v).errVar z := by
  rw [← not_le, (moments p r c v).errVar_le_zero_iff (gap_pos hp.ne' hp1.ne hr c v) hz,
    bestZ_eq hp.ne' hp1.ne hr.ne', not_le]
  have : p * c / ((1 - p) * r) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.le hc)
      (mul_pos (sub_pos.2 hp1) hr).le
  linarith

/-! ### A wrong prior -/

/-- With the prior `μ̂ = μ + δ` the BF estimate carries the bias `(1 - p) δ`, and the
blend's mean squared error is the error variance of these moments: BF gets the extra
"variance" `((1 - p) δ)²` (`errVar_biased`). -/
noncomputable def biased (p r c v δ : ℝ) : BlendMoments :=
  { moments p r c v with varPortfolio := r + ((1 - p) * δ) ^ 2 }

/-- MSE of the blend with a biased prior = error variance + squared bias `((1 - Z)(1 - p) δ)²`. -/
theorem errVar_biased (p r c v δ z : ℝ) :
    (biased p r c v δ).errVar z = (moments p r c v).errVar z + ((1 - z) * ((1 - p) * δ)) ^ 2 := by
  simp only [BlendMoments.errVar, biased, moments]; ring

/-- The best weight under a prior bias `δ` mixes `Z*` and chain ladder (`Z = 1`) with
weights `r` and `p² δ²`: a bias pulls the weight towards CL. -/
theorem bestZ_biased {p r : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hr : 0 < r) (c v δ : ℝ) :
    (biased p r c v δ).bestZ =
      (r * (moments p r c v).bestZ + p ^ 2 * δ ^ 2 * 1) / (r + p ^ 2 * δ ^ 2) := by
  have h1 : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
  have hd : r + p ^ 2 * δ ^ 2 ≠ 0 := by positivity
  rw [bestZ_eq hp hp1 hr.ne', BlendMoments.bestZ, BlendMoments.gap]
  simp only [biased, moments]
  have hg : r + ((1 - p) * δ) ^ 2 - 2 * (r / p) + r / p ^ 2 =
      (1 - p) ^ 2 * (r + p ^ 2 * δ ^ 2) / p ^ 2 := by field_simp; ring
  rw [hg]
  field_simp; ring

/-! ### A random prior (Mack 2000, Thm 2) -/

/-- The blend moments when BF uses a *random* prior ultimate `U₀`, independent of `R` and `V`, with
`E U₀ = E U` and `Var U₀ = v₀`: BF is `R + (1 - p) U₀`, so `Var BF = r + (1 - p)² v₀`, and
independence leaves `Cov(CL, BF) = r / p` and `Cov(BF, U) = r + c` as with a known prior mean. -/
noncomputable def randomPrior (p r c v v₀ : ℝ) : BlendMoments :=
  { moments p r c v with varPortfolio := r + (1 - p) ^ 2 * v₀ }

/-- A random prior with variance `v₀ ≥ 0` is a prior bias with `δ² = v₀`. -/
theorem randomPrior_eq_biased (p r c v : ℝ) {v₀ : ℝ} (hv : 0 ≤ v₀) :
    randomPrior p r c v v₀ = biased p r c v (Real.sqrt v₀) := by
  simp only [randomPrior, biased, mul_pow, Real.sq_sqrt hv]

/-- Random-prior form of the best weight, as in Mack (2000), Thm 2, and Hürlimann, Thm 4.1: with
`Var U₀ = v₀` the best CL weight is `(r Z* + p² v₀) / (r + p² v₀)`, the credibility mix of `Z*`
and chain ladder in which the prior variance plays the role of the squared bias `δ²`. -/
theorem bestZ_randomPrior {p r : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (hr : 0 < r) (c v : ℝ) {v₀ : ℝ}
    (hv : 0 ≤ v₀) :
    (randomPrior p r c v v₀).bestZ =
      (r * (moments p r c v).bestZ + p ^ 2 * v₀) / (r + p ^ 2 * v₀) := by
  rw [randomPrior_eq_biased p r c v hv, bestZ_biased hp hp1 hr, Real.sq_sqrt hv, mul_one]

/-! ### Entering BF as an observation of the level (journal article, Prop 9.2(ii)) -/

/-- The moments of the blend `z Û + (1 - z) μ` as an estimator of the level `μⱼ`, with `μ`
known: `Û = μⱼ + e`, `e` uncorrelated with `μⱼ`, `Var μⱼ = τ²`, `Var e = v`. The blend of the
chain-ladder ultimate and the prior mean, `Var Û = τ² + v`, `Var μ = 0`. -/
def levelPrior (τ2 v : ℝ) : BlendMoments where
  varCohort := τ2 + v
  varPortfolio := 0
  varTarget := τ2
  covEst := 0
  covCohortTarget := τ2
  covPortfolioTarget := 0

/-- The variance of the BF error, `V_BF = p²v + (1 - p)²τ²` (`var_bf_sub_level`). -/
def vBF (p τ2 v : ℝ) : ℝ := p ^ 2 * v + (1 - p) ^ 2 * τ2

/-- The weight on the data when `Û^BF` is entered as an observation of `μⱼ` with independent
noise `V_BF`: the factor `τ²/(τ² + V_BF)` on `Û^BF = p Û + (1 - p) μ`, so `p τ²/(τ² + V_BF)`
on `Û`. -/
noncomputable def bfObsWeight (p τ2 v : ℝ) : ℝ := p * τ2 / (τ2 + vBF p τ2 v)

/-- The best weight of the data is `z* = τ²/(τ² + v)`. -/
theorem bestZ_levelPrior {τ2 v : ℝ} (h : τ2 + v ≠ 0) :
    (levelPrior τ2 v).bestZ = τ2 / (τ2 + v) := by
  simp only [BlendMoments.bestZ, BlendMoments.gap, levelPrior]
  congr 1 <;> ring

theorem gap_levelPrior (τ2 v : ℝ) : (levelPrior τ2 v).gap = τ2 + v := by
  simp only [BlendMoments.gap, levelPrior]; ring

/-- **BF shrinks twice** (journal article, Prop 9.2(ii)):
`z* - p τ²/(τ² + V_BF) = τ²(1 - p)((2 - p)τ² - p v) / ((τ² + v)(τ² + V_BF))`. -/
theorem bestZ_sub_bfObsWeight {p τ2 v : ℝ} (h : τ2 + v ≠ 0) (hV : τ2 + vBF p τ2 v ≠ 0) :
    (levelPrior τ2 v).bestZ - bfObsWeight p τ2 v =
      τ2 * (1 - p) * ((2 - p) * τ2 - p * v) / ((τ2 + v) * (τ2 + vBF p τ2 v)) := by
  rw [bestZ_levelPrior h, bfObsWeight, div_sub_div _ _ h hV]
  congr 1
  unfold vBF
  ring

/-- …positive exactly when `p v < (2 - p) τ²`, that is, unless the data are very noisy. -/
theorem bestZ_sub_bfObsWeight_pos_iff {p τ2 v : ℝ} (hτ : 0 < τ2) (hv : 0 ≤ v) (hp : p < 1) :
    0 < (levelPrior τ2 v).bestZ - bfObsWeight p τ2 v ↔ p * v < (2 - p) * τ2 := by
  have h : τ2 + v ≠ 0 := by positivity
  have hVp : 0 < τ2 + vBF p τ2 v := by unfold vBF; positivity
  rw [bestZ_sub_bfObsWeight h hVp.ne', div_pos_iff_of_pos_right (mul_pos (by positivity) hVp),
    mul_assoc, mul_pos_iff_of_pos_left hτ, mul_pos_iff_of_pos_left (by linarith), sub_pos]

/-- The excess error of the double shrinkage is `(difference)²(τ² + v)`. -/
theorem errVar_bfObsWeight {p τ2 v : ℝ} (h : τ2 + v ≠ 0) :
    (levelPrior τ2 v).errVar (bfObsWeight p τ2 v) =
      (levelPrior τ2 v).errVar (levelPrior τ2 v).bestZ
        + ((levelPrior τ2 v).bestZ - bfObsWeight p τ2 v) ^ 2 * (τ2 + v) := by
  rw [(levelPrior τ2 v).errVar_eq (by rw [gap_levelPrior]; exact h), gap_levelPrior]
  ring


/-- The moments of the blend `z Û^BF + (1 - z) μ` as an estimator of `μⱼ`, with the moments of
`Û^BF = p Û + (1 - p) μ` *carried along*: `Var Û^BF = p²(τ² + v)`, `Cov(Û^BF, μⱼ) = p τ²`. -/
def bfLevelPrior (p τ2 v : ℝ) : BlendMoments where
  varCohort := p ^ 2 * (τ2 + v)
  varPortfolio := 0
  varTarget := τ2
  covEst := 0
  covCohortTarget := p * τ2
  covPortfolioTarget := 0

/-- **The recode costs nothing** (article 3, Prop 5.2(iii)): the blend of `Û^BF` with factor `z`
is the blend of `Û` with factor `p z`, so it has that error. -/
theorem errVar_bfLevelPrior (p τ2 v z : ℝ) :
    (bfLevelPrior p τ2 v).errVar z = (levelPrior τ2 v).errVar (p * z) := by
  simp only [BlendMoments.errVar, bfLevelPrior, levelPrior]
  ring

/-- …and the best factor on `Û^BF` is `z*/p`, so the best predictor is the same one
(`p · bestZ' = z*`; for `p ≠ 0`, `p²(τ² + v) ≠ 0`). -/
theorem bestZ_bfLevelPrior {p τ2 v : ℝ} (hp : p ≠ 0) (h : τ2 + v ≠ 0) :
    p * (bfLevelPrior p τ2 v).bestZ = (levelPrior τ2 v).bestZ := by
  rw [bestZ_levelPrior h]
  simp only [BlendMoments.bestZ, BlendMoments.gap, bfLevelPrior]
  field_simp
  ring

/-- The best error is unchanged: `errVar'(z*/p) = errVar(z*)`. -/
theorem errVar_bfLevelPrior_best {p τ2 v : ℝ} (hp : p ≠ 0) (h : τ2 + v ≠ 0) :
    (bfLevelPrior p τ2 v).errVar (bfLevelPrior p τ2 v).bestZ
      = (levelPrior τ2 v).errVar (levelPrior τ2 v).bestZ := by
  rw [errVar_bfLevelPrior, bestZ_bfLevelPrior hp h]

end Benktander
end Credibility
