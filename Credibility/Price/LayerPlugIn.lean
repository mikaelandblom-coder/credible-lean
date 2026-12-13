import Credibility.Models.Layers
import Credibility.Price.BlupPrice
/-!
# The price of fitting the layer moments: matrix blend against split (first order)

`Layers.lean` ranks the layer blends with known `Λ`, `S`: the matrix blend `Z* = Λ(Λ + S)⁻¹` is
never worse than split (one `z_ℓ` per layer). With fitted moments (`LayerEstimation`) each blend
pays for its estimation error, and the matrix blend fits more: every off-diagonal entry. S93 found
it no better than split when `Λ̂` is near diagonal. This file prices that, as `BlupPrice` does for
the BLUP against the blend, at the level of given moments.

* `bestZ_layer`: `Z* = Λ(Λ + S)⁻¹`.
* `bestZ_sub_eq` (exact): fitted `Λ'`, `S'` give
  `Z*' − Z* = ((I − Z*)(Λ' − Λ) − Z*(S' − S))(Λ' + S')⁻¹`.
* `excess_eq`: a fixed `Z` loses `vᵀ(Λ + S)v`, `v = (Z − Z*)ᵀa`, on the premium `aᵀμⱼ`.
* `tendsto_plugInPrice`: along `Λ + tΔΛ`, `S + tΔS` the loss divided by `t²` tends to
  `plugInPrice = vᵀ(Λ + S)v` with `v = Dᵀa`, `D = ((I − Z*)ΔΛ − Z*ΔS)(Λ + S)⁻¹` (`dBestZ`).
* Diagonal truth (`Λ = diag λ`, `S = diag s`; then `Z*` is the split, `Layers.bestZ_diagonal`):
  `dBestZ_diagonal` gives `Dᵢₖ = ((1 − zᵢ)ΔΛᵢₖ − zᵢΔSᵢₖ)/gₖ`, `gₖ = λₖ + sₖ`; the split fits only
  the diagonals, and its direction is the diagonal of `D` (`dBestZ_split`). So
  `plugInPrice = Σₖ gₖ(Σᵢ aᵢDᵢₖ)²` (`plugInPrice_diagonal`) and the split pays `Σₖ gₖ(aₖDₖₖ)²`.
* `splitPrice_le_single`: for the premium of one layer the matrix blend's first-order price is at
  least the split's, for every estimation error (pathwise, so in every world).
* `matrixPrice_sub_splitPrice`: in general the difference is
  `Σₖ gₖ(oₖ² + 2aₖDₖₖoₖ)`, `oₖ = Σ_{i≠k} aᵢDᵢₖ`: the price of the fitted zeros `oₖ²` plus a cross
  term between the errors of the diagonal and the off-diagonal fits.
* `matrixPrice_lt_splitPrice_example`: for the total the cross term can win: two layers,
  `λ = s = 1`, `ΔΛ = [[1, −1], [−1, 1]]`, `ΔS = 0`: matrix `0`, split `1/4`.

So in expectation the matrix blend pays more than split at a diagonal truth unless the diagonal and
off-diagonal estimation errors are correlated (`E[DₖₖDᵢₖ] < 0` enough). Finding 62 settles when:

* `integral_matrixPrice_sub_splitPrice`, `integral_splitPrice_le`: with uncoupled errors
  (`E[ΔΛₖₖΔΛᵢₖ] = E[ΔΛₖₖΔSᵢₖ] = E[ΔSₖₖΔΛᵢₖ] = E[ΔSₖₖΔSᵢₖ] = 0`, `i ≠ k`) the expected excess is
  `Σₖ gₖ E[oₖ²] ≥ 0`: split is never dearer, for every premium, the total included.
* `integral_mul_bilinear_eq_zero`, `integral_splitPrice_le_of_indep`: independent pieces give
  uncoupled errors, since a fitted off-diagonal moment `Σₜ φₜ(Xₖ)ψₜ(Xᵢ)` with centered `ψₜ` is
  uncorrelated with any statistic of piece `k` alone. Size bands of a compound-Poisson cell with independent band levels are such
  pieces (Poisson thinning), so there the cross term is exactly zero.
* `diagonal_excess_pos`, `bestZ_two_apply`: layer slices never have a diagonal truth (their noise
  covariance is `≥ E N · E[g₁g₂] > 0`, Finding 53), so `Z*₀₁ = −λ₀S₀₁/det(Λ + S) ≠ 0` and every
  diagonal `Z`, the split's included, loses a fixed amount with known moments; the fitting price is
  of the order of the estimation variance, so with enough data the matrix blend wins there, whatever
  the cross term.

Finding 63, the break-even (moment estimators `Λ̂ = B − Ŝ`, `B` the fitted covariance of the cohort
means):
* `plugInPrice_moment`: the price is `wᵀG⁻¹w`, `w = ΔB·u − ΔS·a`, `u = G⁻¹Sa` (since `I − Z* = SG⁻¹`).
* `integral_plugInPrice_moment`: its expectation from the fits' second moments, no distribution.
* `integral_plugInPrice_closed`: with the second moments of sample covariances (`n_B`, `n_S` degrees
  of freedom) plus fourth-cumulant parts, `E price = (P + 1)q/n_B + (q + tr(G⁻¹S)·aᵀSa)/n_S + K`,
  `q = (Sa)ᵀG⁻¹(Sa)`. Against split's fixed bias `β` (`diagonal_excess_pos`) the matrix blend wins
  once `J − 1 > (P + 1)q/β` (first order, `K` small).
-/

open Matrix Filter Topology Finset

namespace Credibility.Layers

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- `Z* = Λᵀ(Λ + S)⁻¹` for the layer moments. -/
lemma bestZ_layer (Λ S : Matrix P P ℝ) : (layerMoments Λ S).bestZ = Λᵀ * (Λ + S)⁻¹ := by
  simp [VecBlendMoments.bestZ, VecBlendMoments.cross, VecBlendMoments.gap, layerMoments]

omit [Fintype P] [DecidableEq P] in
lemma gap_layer (Λ S : Matrix P P ℝ) : (layerMoments Λ S).gap = Λ + S := by
  simp [VecBlendMoments.gap, layerMoments]

/-- **The fitted matrix blend's weight error, exactly.** For symmetric `Λ` and invertible
`Λ + S`, `Λ' + S'`: `Z*(Λ', S') − Z*(Λ, S) = ((I − Z*)(Λ' − Λ) − Z*(S' − S))(Λ' + S')⁻¹`. -/
theorem bestZ_sub_eq {Λ S Λ' S' : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hΛ' : Λ'ᵀ = Λ')
    (hG : IsUnit (Λ + S).det) (hG' : IsUnit (Λ' + S').det) :
    (layerMoments Λ' S').bestZ - (layerMoments Λ S).bestZ
      = ((1 - (layerMoments Λ S).bestZ) * (Λ' - Λ) - (layerMoments Λ S).bestZ * (S' - S))
          * (Λ' + S')⁻¹ := by
  rw [bestZ_layer, bestZ_layer, hΛ, hΛ']
  set Z := Λ * (Λ + S)⁻¹
  have h : Z * Λ + Z * S = Λ := by
    rw [← Matrix.mul_add, Matrix.mul_assoc, nonsing_inv_mul _ hG, Matrix.mul_one]
  have e : (1 - Z) * (Λ' - Λ) - Z * (S' - S) - (Λ' - Z * (Λ' + S')) = Z * Λ + Z * S - Λ := by
    noncomm_ring
  rw [h, sub_self] at e
  rw [sub_eq_zero.mp e, Matrix.sub_mul, Matrix.mul_assoc, mul_nonsing_inv _ hG', Matrix.mul_one]

/-- **What a fixed `Z` loses against `Z*`** on the premium `aᵀμⱼ`: `vᵀ(Λ + S)v`,
`v = (Z − Z*)ᵀa`. -/
theorem excess_eq {Λ S : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hS : Sᵀ = S) (hG : IsUnit (Λ + S).det)
    (Z : Matrix P P ℝ) (a : P → ℝ) :
    a ⬝ᵥ ((layerMoments Λ S).errVar Z *ᵥ a) - a ⬝ᵥ ((layerMoments Λ S).errVar
        (layerMoments Λ S).bestZ *ᵥ a)
      = ((Z - (layerMoments Λ S).bestZ)ᵀ *ᵥ a) ⬝ᵥ
          ((Λ + S) *ᵥ ((Z - (layerMoments Λ S).bestZ)ᵀ *ᵥ a)) := by
  have hsym : (Λ + S)ᵀ = Λ + S := by rw [transpose_add, hΛ, hS]
  have hg : IsUnit (layerMoments Λ S).gap.det := by rwa [gap_layer]
  rw [(layerMoments Λ S).errVar_eq hsym (by simp [layerMoments]) hg Z, gap_layer, add_mulVec, dotProduct_add,
    add_sub_cancel_left, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

/-- The first-order direction of `Z*` when `Λ`, `S` move by `ΔΛ`, `ΔS`:
`D = ((I − Z*)ΔΛ − Z*ΔS)(Λ + S)⁻¹`. -/
noncomputable def dBestZ (Λ S ΔΛ ΔS : Matrix P P ℝ) : Matrix P P ℝ :=
  ((1 - (layerMoments Λ S).bestZ) * ΔΛ - (layerMoments Λ S).bestZ * ΔS) * (Λ + S)⁻¹

/-- **The first-order price** of the fitted matrix blend for the premium `aᵀμⱼ`:
`vᵀ(Λ + S)v` with `v = Dᵀa`. -/
noncomputable def plugInPrice (Λ S ΔΛ ΔS : Matrix P P ℝ) (a : P → ℝ) : ℝ :=
  ((dBestZ Λ S ΔΛ ΔS)ᵀ *ᵥ a) ⬝ᵥ ((Λ + S) *ᵥ ((dBestZ Λ S ΔΛ ΔS)ᵀ *ᵥ a))

/-- **The price at first order.** Along `Λ + tΔΛ`, `S + tΔS` (symmetric, `Λ + S` positive
definite, `Λ + S + t(ΔΛ + ΔS)` eventually invertible), the extra MSE of the fitted `Z*` for
`aᵀμⱼ`, divided by `t²`, tends to `plugInPrice`. -/
theorem tendsto_plugInPrice {Λ S ΔΛ ΔS : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hS : Sᵀ = S)
    (hΔΛ : ΔΛᵀ = ΔΛ) (hG : (Λ + S).PosDef)
    (hGt : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit ((Λ + t • ΔΛ) + (S + t • ΔS)).det) (a : P → ℝ) :
    Tendsto (fun t : ℝ => (a ⬝ᵥ ((layerMoments Λ S).errVar
          (layerMoments (Λ + t • ΔΛ) (S + t • ΔS)).bestZ *ᵥ a)
        - a ⬝ᵥ ((layerMoments Λ S).errVar (layerMoments Λ S).bestZ *ᵥ a)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (plugInPrice Λ S ΔΛ ΔS a)) := by
  have hGu : IsUnit (Λ + S).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  set Z := (layerMoments Λ S).bestZ
  set R := (1 - Z) * ΔΛ - Z * ΔS
  have hi := Core.continuousAt_inv_line hG (ΔΛ + ΔS)
  have hw : Tendsto (fun t : ℝ => (R * ((Λ + S) + t • (ΔΛ + ΔS))⁻¹)ᵀ *ᵥ a) (𝓝[≠] 0)
      (𝓝 ((dBestZ Λ S ΔΛ ΔS)ᵀ *ᵥ a)) := by
    have hc : Continuous fun M : Matrix P P ℝ => (R * M)ᵀ *ᵥ a :=
      ((continuous_const.matrix_mul continuous_id).matrix_transpose).matrix_mulVec continuous_const
    have := (hc.continuousAt.comp hi).tendsto
    simp only [Function.comp_def, zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hq := Core.tendsto_quad (K := Λ + S) hw
  refine hq.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hGt, self_mem_nhdsWithin] with t hGt' ht
  have hsym : (Λ + t • ΔΛ)ᵀ = Λ + t • ΔΛ := by
    rw [transpose_add, transpose_smul, hΛ, hΔΛ]
  rw [excess_eq hΛ hS hGu, bestZ_sub_eq hΛ hsym hGu hGt']
  have e1 : Λ + t • ΔΛ - Λ = t • ΔΛ := by abel
  have e2 : S + t • ΔS - S = t • ΔS := by abel
  have e3 : Λ + t • ΔΛ + (S + t • ΔS) = (Λ + S) + t • (ΔΛ + ΔS) := by rw [smul_add]; abel
  have e4 : (1 - Z) * (t • ΔΛ) - Z * (t • ΔS) = t • R := by
    rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_sub]
  rw [e1, e2, e3, e4, Matrix.smul_mul, transpose_smul, smul_mulVec]
  exact (Core.quad_smul_div t ht _).symm

/-! ### A diagonal truth: the matrix blend against split -/

/-- At a diagonal truth, `Dᵢₖ = ((1 − zᵢ)ΔΛᵢₖ − zᵢΔSᵢₖ)/(λₖ + sₖ)`, `zᵢ = λᵢ/(λᵢ + sᵢ)`. -/
theorem dBestZ_diagonal (lam s : P → ℝ) (hpos : ∀ k, lam k + s k ≠ 0) (ΔΛ ΔS : Matrix P P ℝ)
    (i k : P) :
    dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k
      = ((1 - lam i / (lam i + s i)) * ΔΛ i k - lam i / (lam i + s i) * ΔS i k)
          / (lam k + s k) := by
  have hinv : (diagonal lam + diagonal s)⁻¹ = diagonal fun k => (lam k + s k)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_add, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k; exact inv_mul_cancel₀ (hpos k)
  have hZ := bestZ_diagonal lam s hpos
  simp only [dBestZ, hZ, hinv, mul_diagonal, Matrix.sub_apply, Matrix.sub_mul, Matrix.one_mul,
    diagonal_mul]
  field_simp [hpos k]

/-- **The split's direction is the diagonal of the matrix blend's.** The split fits only the
diagonals of `Λ`, `S` (its `Z` is `Z*` of the diagonal moments, `bestZ_diagonal`). -/
theorem dBestZ_split (lam s : P → ℝ) (hpos : ∀ k, lam k + s k ≠ 0) (ΔΛ ΔS : Matrix P P ℝ) :
    dBestZ (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ i i) (diagonal fun i => ΔS i i)
      = diagonal fun i => dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i i := by
  ext i k
  rw [dBestZ_diagonal lam s hpos]
  by_cases h : i = k
  · subst h; simp [dBestZ_diagonal lam s hpos]
  · simp [diagonal_apply_ne _ h]

/-- At a diagonal truth the price is `Σₖ gₖ(Σᵢ aᵢDᵢₖ)²`, `gₖ = λₖ + sₖ`. -/
theorem plugInPrice_diagonal (lam s : P → ℝ) (ΔΛ ΔS : Matrix P P ℝ) (a : P → ℝ) :
    plugInPrice (diagonal lam) (diagonal s) ΔΛ ΔS a
      = ∑ k, (lam k + s k) * (∑ i, a i * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k) ^ 2 := by
  simp only [plugInPrice, diagonal_add]
  simp only [dotProduct, mulVec_diagonal]
  simp only [mulVec, dotProduct, transpose_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_comm (a _)]
  ring

/-- **Matrix against split, the difference of the prices.** At a diagonal truth,
`matrix − split = Σₖ gₖ(oₖ² + 2aₖDₖₖoₖ)`, `oₖ = Σ_{i≠k} aᵢDᵢₖ`. -/
theorem matrixPrice_sub_splitPrice (lam s : P → ℝ) (hpos : ∀ k, lam k + s k ≠ 0)
    (ΔΛ ΔS : Matrix P P ℝ) (a : P → ℝ) :
    plugInPrice (diagonal lam) (diagonal s) ΔΛ ΔS a
        - plugInPrice (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ i i)
            (diagonal fun i => ΔS i i) a
      = ∑ k, (lam k + s k) *
          ((∑ i ∈ univ.erase k, a i * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k) ^ 2
            + 2 * (a k * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS k k)
              * ∑ i ∈ univ.erase k, a i * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k) := by
  rw [plugInPrice_diagonal, plugInPrice_diagonal, dBestZ_split lam s hpos, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h1 : ∑ i, a i * (diagonal fun i => dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i i) i k
      = a k * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS k k := by
    rw [sum_eq_single k (fun b _ hb => by simp [diagonal_apply_ne _ hb]) (by simp)]
    simp
  rw [h1, ← add_sum_erase _ _ (mem_univ k)]
  ring

/-- **For one layer's premium the split is cheaper**, for every estimation error: at a diagonal
truth with `λₖ + sₖ > 0`, the matrix blend's first-order price for `μⱼₘ` is at least the split's. -/
theorem splitPrice_le_single (lam s : P → ℝ) (hpos : ∀ k, 0 < lam k + s k)
    (ΔΛ ΔS : Matrix P P ℝ) (m : P) :
    plugInPrice (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ i i)
        (diagonal fun i => ΔS i i) (Pi.single m 1)
      ≤ plugInPrice (diagonal lam) (diagonal s) ΔΛ ΔS (Pi.single m 1) := by
  refine sub_nonneg.1 ?_
  rw [matrixPrice_sub_splitPrice lam s (fun k => (hpos k).ne')]
  refine sum_nonneg fun k _ => ?_
  by_cases h : k = m
  · subst h
    have : ∑ i ∈ univ.erase k, (Pi.single k 1 : P → ℝ) i
        * dBestZ (diagonal lam) (diagonal s) ΔΛ ΔS i k = 0 :=
      sum_eq_zero fun i hi => by simp [(mem_erase.1 hi).1]
    rw [this]; simp
  · have : (Pi.single m 1 : P → ℝ) k = 0 := by simp [h]
    simp only [this, mul_zero, zero_mul, add_zero]
    exact mul_nonneg (hpos k).le (sq_nonneg _)

/-- **For the total the matrix blend can be cheaper.** Two layers, `λ = s = 1`,
`ΔΛ = [[1, −1], [−1, 1]]`, `ΔS = 0`: price `0` for the matrix blend, `1/4` for split. -/
theorem matrixPrice_lt_splitPrice_example :
    plugInPrice (diagonal fun _ : Fin 2 => (1 : ℝ)) (diagonal fun _ => 1) !![1, -1; -1, 1] 0
        (fun _ => 1) = 0 ∧
      plugInPrice (diagonal fun _ : Fin 2 => (1 : ℝ)) (diagonal fun _ => 1)
        (diagonal fun i => (!![(1 : ℝ), -1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i i)
        (diagonal fun i => (0 : Matrix (Fin 2) (Fin 2) ℝ) i i) (fun _ => 1) = 1 / 4 := by
  have hp : ∀ k : Fin 2, (1 : ℝ) + 1 ≠ 0 := fun _ => by norm_num
  constructor
  · rw [plugInPrice_diagonal]
    simp only [dBestZ_diagonal _ _ hp, Fin.sum_univ_two]
    norm_num
  · rw [plugInPrice_diagonal]
    simp only [dBestZ_diagonal _ _ hp, Fin.sum_univ_two]
    norm_num

/-! ### In expectation: uncoupled errors, and a non-diagonal truth -/

section Expectation

open MeasureTheory ProbabilityTheory

/-- **With uncoupled errors the matrix blend pays the fitted zeros.** At a diagonal truth
(`gₖ = λₖ + sₖ ≠ 0`), random estimation errors `ΔΛ`, `ΔS` with square-integrable entries whose
diagonal and off-diagonal parts are uncoupled (`E[ΔΛₖₖΔΛᵢₖ] = E[ΔΛₖₖΔSᵢₖ] = E[ΔSₖₖΔΛᵢₖ] =
E[ΔSₖₖΔSᵢₖ] = 0` for `i ≠ k`): `E[matrix − split] = Σₖ gₖ E[oₖ²]`, `oₖ = Σ_{i≠k} aᵢDᵢₖ`. -/
theorem integral_matrixPrice_sub_splitPrice {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (lam s : P → ℝ) (hpos : ∀ k, lam k + s k ≠ 0)
    (ΔΛ ΔS : Ω → Matrix P P ℝ) (a : P → ℝ)
    (hΛ2 : ∀ i k, MeasureTheory.MemLp (fun ω => ΔΛ ω i k) 2 μ)
    (hS2 : ∀ i k, MeasureTheory.MemLp (fun ω => ΔS ω i k) 2 μ)
    (hLL : ∀ i k, i ≠ k → ∫ ω, ΔΛ ω k k * ΔΛ ω i k ∂μ = 0)
    (hLS : ∀ i k, i ≠ k → ∫ ω, ΔΛ ω k k * ΔS ω i k ∂μ = 0)
    (hSL : ∀ i k, i ≠ k → ∫ ω, ΔS ω k k * ΔΛ ω i k ∂μ = 0)
    (hSS : ∀ i k, i ≠ k → ∫ ω, ΔS ω k k * ΔS ω i k ∂μ = 0) :
    ∫ ω, (plugInPrice (diagonal lam) (diagonal s) (ΔΛ ω) (ΔS ω) a
        - plugInPrice (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ ω i i)
            (diagonal fun i => ΔS ω i i) a) ∂μ
      = ∑ k, (lam k + s k) *
          ∫ ω, (∑ i ∈ univ.erase k, a i * dBestZ (diagonal lam) (diagonal s) (ΔΛ ω) (ΔS ω) i k)
            ^ 2 ∂μ := by
  set D := fun ω => dBestZ (diagonal lam) (diagonal s) (ΔΛ ω) (ΔS ω) with hDdef
  set z := fun i => lam i / (lam i + s i)
  have hDe : ∀ i k, (fun ω => D ω i k)
      = fun ω => ((1 - z i) * ΔΛ ω i k - z i * ΔS ω i k) / (lam k + s k) := by
    intro i k; funext ω; exact dBestZ_diagonal lam s hpos _ _ i k
  have hD : ∀ i k, MemLp (fun ω => D ω i k) 2 μ := by
    intro i k; rw [hDe]
    simp only [div_eq_mul_inv]
    exact (((hΛ2 i k).const_mul _).sub ((hS2 i k).const_mul _)).mul_const _
  have hint : ∀ i k i' k', Integrable (fun ω => D ω i k * D ω i' k') μ :=
    fun i k i' k' => (hD i k).integrable_mul (hD i' k')
  have hO : ∀ k, MemLp (fun ω => ∑ i ∈ univ.erase k, a i * D ω i k) 2 μ :=
    fun k => by
      have h := memLp_finsetSum' (univ.erase k) fun i _ => (hD i k).const_mul (a i)
      convert h using 1; funext ω; simp [Finset.sum_apply]
  have hOint : ∀ k, Integrable (fun ω => (∑ i ∈ univ.erase k, a i * D ω i k) ^ 2) μ :=
    fun k => (hO k).integrable_sq
  have hcross : ∀ k, Integrable (fun ω => D ω k k * ∑ i ∈ univ.erase k, a i * D ω i k) μ :=
    fun k => (hD k k).integrable_mul (hO k)
  -- the coupling vanishes
  have hzero : ∀ i k, i ≠ k → ∫ ω, D ω k k * D ω i k ∂μ = 0 := by
    intro i k hik
    have e : (fun ω => D ω k k * D ω i k) = fun ω =>
        ((1 - z k) * (1 - z i) * (ΔΛ ω k k * ΔΛ ω i k) - (1 - z k) * z i * (ΔΛ ω k k * ΔS ω i k)
          - z k * (1 - z i) * (ΔS ω k k * ΔΛ ω i k) + z k * z i * (ΔS ω k k * ΔS ω i k))
          / ((lam k + s k) * (lam k + s k)) := by
      funext ω
      rw [show D ω k k = _ from congrFun (hDe k k) ω, show D ω i k = _ from congrFun (hDe i k) ω]
      field_simp; ring
    have iLL := (hΛ2 k k).integrable_mul (hΛ2 i k)
    have iLS := (hΛ2 k k).integrable_mul (hS2 i k)
    have iSL := (hS2 k k).integrable_mul (hΛ2 i k)
    have iSS := (hS2 k k).integrable_mul (hS2 i k)
    rw [e, integral_div, integral_add, integral_sub, integral_sub, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
    · simp only [Pi.mul_def] at *
      rw [hLL i k hik, hLS i k hik, hSL i k hik, hSS i k hik]; ring
    all_goals first
      | exact iLL.const_mul _ | exact iLS.const_mul _ | exact iSL.const_mul _
      | exact iSS.const_mul _
      | exact (iLL.const_mul _).sub (iLS.const_mul _)
      | exact ((iLL.const_mul _).sub (iLS.const_mul _)).sub (iSL.const_mul _)
  have hcross0 : ∀ k, ∫ ω, D ω k k * ∑ i ∈ univ.erase k, a i * D ω i k ∂μ = 0 := by
    intro k
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => by
      simpa [mul_left_comm] using (hint k k i k).const_mul (a i)]
    refine sum_eq_zero fun i hi => ?_
    simp_rw [mul_left_comm (D _ k k) (a i)]
    rw [integral_const_mul, hzero i k (mem_erase.1 hi).1, mul_zero]
  have hpath : ∀ ω, plugInPrice (diagonal lam) (diagonal s) (ΔΛ ω) (ΔS ω) a
        - plugInPrice (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ ω i i)
            (diagonal fun i => ΔS ω i i) a
      = ∑ k, ((lam k + s k) * (∑ i ∈ univ.erase k, a i * D ω i k) ^ 2
          + (lam k + s k) * (2 * a k) * (D ω k k * ∑ i ∈ univ.erase k, a i * D ω i k)) := by
    intro ω
    rw [matrixPrice_sub_splitPrice lam s hpos]
    refine sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hpath]
  rw [integral_finsetSum univ fun k _ => ?_]
  swap
  · exact ((hOint k).const_mul _).add ((hcross k).const_mul _)
  refine sum_congr rfl fun k _ => ?_
  rw [integral_add ((hOint k).const_mul _) ((hcross k).const_mul _), integral_const_mul,
    integral_const_mul, hcross0 k, mul_zero, add_zero]

/-- **Uncoupled errors: split is never dearer in expectation** (`gₖ > 0`), whatever the
premium `aᵀμⱼ`. -/
theorem integral_splitPrice_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} (lam s : P → ℝ) (hpos : ∀ k, 0 < lam k + s k)
    (ΔΛ ΔS : Ω → Matrix P P ℝ) (a : P → ℝ)
    (hΛ2 : ∀ i k, MeasureTheory.MemLp (fun ω => ΔΛ ω i k) 2 μ)
    (hS2 : ∀ i k, MeasureTheory.MemLp (fun ω => ΔS ω i k) 2 μ)
    (hLL : ∀ i k, i ≠ k → ∫ ω, ΔΛ ω k k * ΔΛ ω i k ∂μ = 0)
    (hLS : ∀ i k, i ≠ k → ∫ ω, ΔΛ ω k k * ΔS ω i k ∂μ = 0)
    (hSL : ∀ i k, i ≠ k → ∫ ω, ΔS ω k k * ΔΛ ω i k ∂μ = 0)
    (hSS : ∀ i k, i ≠ k → ∫ ω, ΔS ω k k * ΔS ω i k ∂μ = 0) :
    0 ≤ ∫ ω, (plugInPrice (diagonal lam) (diagonal s) (ΔΛ ω) (ΔS ω) a
        - plugInPrice (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ ω i i)
            (diagonal fun i => ΔS ω i i) a) ∂μ := by
  rw [integral_matrixPrice_sub_splitPrice lam s (fun k => (hpos k).ne') ΔΛ ΔS a hΛ2 hS2
    hLL hLS hSL hSS]
  exact sum_nonneg fun k _ =>
    mul_nonneg (hpos k).le (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)

/-- **Independent pieces give uncoupled errors.** If the data `X` of piece `k` and `Y` of piece
`i` are independent, a fitted off-diagonal moment of the bilinear form `Σₜ φₜ(X)ψₜ(Y)` with
centered `ψₜ(Y)` (`E ψₜ(Y) = 0`, e.g. `Y`'s deviations from its means) is uncorrelated with every
statistic `F(X)` of piece `k` alone, in particular with the fitted diagonal moments of `k`. -/
theorem integral_mul_bilinear_eq_zero {Ω α β T : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [Fintype T] {μ : MeasureTheory.Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hXY : ProbabilityTheory.IndepFun X Y μ)
    {F : α → ℝ} {φ : T → α → ℝ} {ψ : T → β → ℝ} (hF : Measurable F) (hφ : ∀ t, Measurable (φ t))
    (hψ : ∀ t, Measurable (ψ t))
    (hFφ : ∀ t, MeasureTheory.Integrable (fun ω => F (X ω) * φ t (X ω)) μ)
    (hψi : ∀ t, MeasureTheory.Integrable (fun ω => ψ t (Y ω)) μ)
    (hψ0 : ∀ t, ∫ ω, ψ t (Y ω) ∂μ = 0) :
    ∫ ω, F (X ω) * ∑ t, φ t (X ω) * ψ t (Y ω) ∂μ = 0 := by
  have hind : ∀ t, IndepFun (fun ω => F (X ω) * φ t (X ω)) (fun ω => ψ t (Y ω)) μ := fun t =>
    hXY.comp (φ := fun x => F x * φ t x) (ψ := ψ t) (hF.mul (hφ t)) (hψ t)
  have e : (fun ω => F (X ω) * ∑ t, φ t (X ω) * ψ t (Y ω))
      = fun ω => ∑ t, (F (X ω) * φ t (X ω)) * ψ t (Y ω) := by
    funext ω; rw [Finset.mul_sum]; simp_rw [mul_assoc]
  rw [e, integral_finsetSum univ fun t _ => ?_]
  swap
  · exact (hind t).integrable_mul (hFφ t) (hψi t)
  refine sum_eq_zero fun t _ => ?_
  rw [(hind t).integral_fun_mul_eq_mul_integral (hFφ t).aestronglyMeasurable
    (hψi t).aestronglyMeasurable, hψ0 t, mul_zero]

/-- **Independent pieces: split is never dearer in expectation.** At a diagonal truth
(`gₖ > 0`), let piece `k` have data `Xₖ`, independent of every other piece's, the fitted diagonal
moments of `k` be statistics of `Xₖ` alone (`ΔΛₖₖ = fΛₖ(Xₖ)`, `ΔSₖₖ = fSₖ(Xₖ)`), and the fitted
off-diagonal ones bilinear, `ΔΛᵢₖ = Σₜ φₜ(Xₖ)ψₜ(Xᵢ)` with centered `ψₜ(Xᵢ)` (likewise `ΔSᵢₖ`).
Then `E[matrix − split] ≥ 0` for every premium. Size bands of a compound-Poisson cell with
independent band levels are such pieces. -/
theorem integral_splitPrice_le_of_indep {Ω α T : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype T] {μ : Measure Ω} (lam s : P → ℝ) (hpos : ∀ k, 0 < lam k + s k)
    (ΔΛ ΔS : Ω → Matrix P P ℝ) (a : P → ℝ) (X : P → Ω → α)
    (hind : ∀ i k, i ≠ k → IndepFun (X k) (X i) μ)
    (hΛ2 : ∀ i k, MemLp (fun ω => ΔΛ ω i k) 2 μ) (hS2 : ∀ i k, MemLp (fun ω => ΔS ω i k) 2 μ)
    (fΛ fS : P → α → ℝ) (hfΛ : ∀ k, Measurable (fΛ k)) (hfS : ∀ k, Measurable (fS k))
    (hΛd : ∀ k ω, ΔΛ ω k k = fΛ k (X k ω)) (hSd : ∀ k ω, ΔS ω k k = fS k (X k ω))
    (φΛ φS ψΛ ψS : P → P → T → α → ℝ)
    (hφΛ : ∀ i k t, Measurable (φΛ i k t)) (hφS : ∀ i k t, Measurable (φS i k t))
    (hψΛ : ∀ i k t, Measurable (ψΛ i k t)) (hψS : ∀ i k t, Measurable (ψS i k t))
    (hΛo : ∀ i k, i ≠ k → ∀ ω, ΔΛ ω i k = ∑ t, φΛ i k t (X k ω) * ψΛ i k t (X i ω))
    (hSo : ∀ i k, i ≠ k → ∀ ω, ΔS ω i k = ∑ t, φS i k t (X k ω) * ψS i k t (X i ω))
    (hφΛ2 : ∀ i k t, MemLp (fun ω => φΛ i k t (X k ω)) 2 μ)
    (hφS2 : ∀ i k t, MemLp (fun ω => φS i k t (X k ω)) 2 μ)
    (hψΛi : ∀ i k t, Integrable (fun ω => ψΛ i k t (X i ω)) μ)
    (hψSi : ∀ i k t, Integrable (fun ω => ψS i k t (X i ω)) μ)
    (hψΛ0 : ∀ i k t, ∫ ω, ψΛ i k t (X i ω) ∂μ = 0)
    (hψS0 : ∀ i k t, ∫ ω, ψS i k t (X i ω) ∂μ = 0) :
    0 ≤ ∫ ω, (plugInPrice (diagonal lam) (diagonal s) (ΔΛ ω) (ΔS ω) a
        - plugInPrice (diagonal lam) (diagonal s) (diagonal fun i => ΔΛ ω i i)
            (diagonal fun i => ΔS ω i i) a) ∂μ := by
  have hfΛ2 : ∀ k, MemLp (fun ω => fΛ k (X k ω)) 2 μ := fun k => by
    simpa [hΛd] using hΛ2 k k
  have hfS2 : ∀ k, MemLp (fun ω => fS k (X k ω)) 2 μ := fun k => by
    simpa [hSd] using hS2 k k
  refine integral_splitPrice_le lam s hpos ΔΛ ΔS a hΛ2 hS2 ?_ ?_ ?_ ?_ <;> intro i k hik <;>
    simp only [hΛd, hSd, hΛo i k hik, hSo i k hik]
  · exact integral_mul_bilinear_eq_zero (hind i k hik) (hfΛ k) (hφΛ i k) (hψΛ i k)
      (fun t => (hfΛ2 k).integrable_mul (hφΛ2 i k t)) (hψΛi i k) (hψΛ0 i k)
  · exact integral_mul_bilinear_eq_zero (hind i k hik) (hfΛ k) (hφS i k) (hψS i k)
      (fun t => (hfΛ2 k).integrable_mul (hφS2 i k t)) (hψSi i k) (hψS0 i k)
  · exact integral_mul_bilinear_eq_zero (hind i k hik) (hfS k) (hφΛ i k) (hψΛ i k)
      (fun t => (hfS2 k).integrable_mul (hφΛ2 i k t)) (hψΛi i k) (hψΛ0 i k)
  · exact integral_mul_bilinear_eq_zero (hind i k hik) (hfS k) (hφS i k) (hψS i k)
      (fun t => (hfS2 k).integrable_mul (hφS2 i k t)) (hψSi i k) (hψS0 i k)

/-- **A non-diagonal truth: every diagonal `Z` is strictly worse.** If `Z*` has an off-diagonal
entry in row `m` (`Λ + S` positive definite), every `Z = diag z`, the split's in particular,
loses a positive amount on the premium of layer `m`, with known moments. -/
theorem diagonal_excess_pos {Λ S : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hS : Sᵀ = S)
    (hG : (Λ + S).PosDef) (z : P → ℝ) {m k : P} (hmk : m ≠ k)
    (hZ : (layerMoments Λ S).bestZ m k ≠ 0) :
    0 < (Pi.single m 1 : P → ℝ) ⬝ᵥ ((layerMoments Λ S).errVar (diagonal z) *ᵥ Pi.single m 1)
      - (Pi.single m 1 : P → ℝ) ⬝ᵥ ((layerMoments Λ S).errVar (layerMoments Λ S).bestZ
          *ᵥ Pi.single m 1) := by
  have hGu : IsUnit (Λ + S).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  rw [excess_eq hΛ hS hGu]
  have hv : (diagonal z - (layerMoments Λ S).bestZ)ᵀ *ᵥ Pi.single m 1 ≠ 0 := by
    intro hv
    have := congrFun hv k
    rw [mulVec_single_one] at this
    exact hZ (by simpa [diagonal_apply_ne _ (Ne.symm hmk)] using this)
  exact hG.dotProduct_mulVec_pos hv

/-- **Two layers with correlated noise: `Z*` is not diagonal.** Diagonal `Λ` with `λ₀ ≠ 0`,
`Λ + S` invertible, `S₀₁ ≠ 0` (layer slices of one cell, Finding 53): `Z*₀₁ = −λ₀S₀₁/det(Λ + S)`. -/
theorem bestZ_two_apply (lam : Fin 2 → ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    (layerMoments (diagonal lam) S).bestZ 0 1
      = -(lam 0 * S 0 1) / (diagonal lam + S).det := by
  rw [bestZ_layer, diagonal_transpose, Matrix.inv_def, adjugate_fin_two]
  simp [Matrix.mul_apply, diagonal_apply, Ring.inverse_eq_inv']
  ring

/-! ### The moment estimators: price in closed form -/

/-- **The price of the moment estimators, pathwise.** With `Λ̂ = B − Ŝ` (`B` the fitted covariance
of the cohort means, `Ŝ` the fitted noise of a cohort mean; errors `ΔB`, `ΔS`, so `ΔΛ = ΔB − ΔS`),
symmetric `Λ`, `S`, `ΔB`, `ΔS` and invertible `G = Λ + S`:
`price = wᵀG⁻¹w`, `w = ΔB·u − ΔS·a`, `u = G⁻¹Sa`. (`I − Z* = SG⁻¹`, so the error of `Z*` is
`(SG⁻¹ΔB − ΔS)G⁻¹`.) -/
theorem plugInPrice_moment {Λ S ΔB ΔS : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hS : Sᵀ = S)
    (hB : ΔBᵀ = ΔB) (hΔS : ΔSᵀ = ΔS) (hG : IsUnit (Λ + S).det) (a : P → ℝ) :
    plugInPrice Λ S (ΔB - ΔS) ΔS a
      = (ΔB *ᵥ ((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) - ΔS *ᵥ a) ⬝ᵥ
          ((Λ + S)⁻¹ *ᵥ (ΔB *ᵥ ((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) - ΔS *ᵥ a)) := by
  set G := Λ + S
  have hGs : Gᵀ = G := by simp [G, transpose_add, hΛ, hS]
  have hGi : (G⁻¹)ᵀ = G⁻¹ := by rw [transpose_nonsing_inv, hGs]
  have h1 : (1 : Matrix P P ℝ) - (layerMoments Λ S).bestZ = S * G⁻¹ := by
    rw [bestZ_layer, hΛ]
    have : Λ = G - S := by simp [G]
    conv_lhs => rw [show (1 : Matrix P P ℝ) = G * G⁻¹ from (mul_nonsing_inv G hG).symm]
    rw [this, Matrix.sub_mul]; abel
  have hD : dBestZ Λ S (ΔB - ΔS) ΔS = (S * G⁻¹ * ΔB - ΔS) * G⁻¹ := by
    unfold dBestZ
    rw [h1]
    congr 1
    have : S * G⁻¹ * (ΔB - ΔS) - (layerMoments Λ S).bestZ * ΔS
        = S * G⁻¹ * ΔB - ((S * G⁻¹ + (layerMoments Λ S).bestZ) * ΔS) := by
      rw [Matrix.mul_sub, Matrix.add_mul]; abel
    rw [this, ← h1, sub_add_cancel, Matrix.one_mul]
  have hv : (dBestZ Λ S (ΔB - ΔS) ΔS)ᵀ *ᵥ a = G⁻¹ *ᵥ (ΔB *ᵥ (G⁻¹ *ᵥ (S *ᵥ a)) - ΔS *ᵥ a) := by
    rw [hD, transpose_mul, transpose_sub, transpose_mul, transpose_mul, hGi, hB, hΔS, hS,
      ← mulVec_mulVec, Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  unfold plugInPrice
  rw [hv]
  set w := ΔB *ᵥ (G⁻¹ *ᵥ (S *ᵥ a)) - ΔS *ᵥ a
  change G⁻¹ *ᵥ w ⬝ᵥ (G *ᵥ (G⁻¹ *ᵥ w)) = w ⬝ᵥ (G⁻¹ *ᵥ w)
  rw [mulVec_mulVec, mul_nonsing_inv G hG, one_mulVec, dotProduct_comm]

/-- The expansion of `wⱼwₗ` for `w = X·u − Y·a`. -/
lemma mulVec_sub_mul_apply (X Y : Matrix P P ℝ) (u a : P → ℝ) (j l : P) :
    (X *ᵥ u - Y *ᵥ a) j * (X *ᵥ u - Y *ᵥ a) l
      = ∑ i, ∑ k, (u i * u k * (X j i * X l k) - u i * a k * (X j i * Y l k)
          - a i * u k * (Y j i * X l k) + a i * a k * (Y j i * Y l k)) := by
  simp only [Pi.sub_apply, mulVec, dotProduct]
  rw [sub_mul, mul_sub, mul_sub, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_mul_sum]
  rw [show ∀ A B C D : ℝ, A - B - (C - D) = A - B - C + D by intros; ring]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-- `w ⬝ (H w)` as a double sum of `Hⱼₗ wⱼwₗ`. -/
lemma dotProduct_mulVec_eq_sum (H : Matrix P P ℝ) (w : P → ℝ) :
    w ⬝ᵥ (H *ᵥ w) = ∑ j, ∑ l, H j l * (w j * w l) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-- **Expected price of the moment estimators, from the second moments of the fits.** With
`E[ΔBᵢⱼΔBₖₗ] = C^B_{ijkl}`, `E[ΔSᵢⱼΔSₖₗ] = C^S_{ijkl}`, `E[ΔBᵢⱼΔSₖₗ] = C^X_{ijkl}` (given numbers),
`H = G⁻¹`, `u = G⁻¹Sa`: `E price = Σⱼₗ Hⱼₗ Σᵢₖ (uᵢuₖC^B_{jilk} − uᵢaₖC^X_{jilk} − aᵢuₖC^X_{lkji}
+ aᵢaₖC^S_{jilk})`. No distribution is assumed. -/
theorem integral_plugInPrice_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Λ S : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hS : Sᵀ = S) (hG : IsUnit (Λ + S).det)
    (ΔB ΔS : Ω → Matrix P P ℝ) (hBs : ∀ ω, (ΔB ω)ᵀ = ΔB ω) (hSs : ∀ ω, (ΔS ω)ᵀ = ΔS ω)
    (hB2 : ∀ i j, MemLp (fun ω => ΔB ω i j) 2 μ) (hS2 : ∀ i j, MemLp (fun ω => ΔS ω i j) 2 μ)
    (CB CS CX : P → P → P → P → ℝ)
    (hCB : ∀ i j k l, ∫ ω, ΔB ω i j * ΔB ω k l ∂μ = CB i j k l)
    (hCS : ∀ i j k l, ∫ ω, ΔS ω i j * ΔS ω k l ∂μ = CS i j k l)
    (hCX : ∀ i j k l, ∫ ω, ΔB ω i j * ΔS ω k l ∂μ = CX i j k l) (a : P → ℝ) :
    ∫ ω, plugInPrice Λ S (ΔB ω - ΔS ω) (ΔS ω) a ∂μ
      = ∑ j, ∑ l, (Λ + S)⁻¹ j l * ∑ i, ∑ k,
          ((((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) i * ((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) k * CB j i l k
            - ((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) i * a k * CX j i l k
            - a i * ((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) k * CX l k j i) + a i * a k * CS j i l k) := by
  set H := (Λ + S)⁻¹
  set u := H *ᵥ (S *ᵥ a)
  have iBB : ∀ i j k l, Integrable (fun ω => ΔB ω i j * ΔB ω k l) μ := fun i j k l =>
    (hB2 i j).integrable_mul (hB2 k l)
  have iSS : ∀ i j k l, Integrable (fun ω => ΔS ω i j * ΔS ω k l) μ := fun i j k l =>
    (hS2 i j).integrable_mul (hS2 k l)
  have iBS : ∀ i j k l, Integrable (fun ω => ΔB ω i j * ΔS ω k l) μ := fun i j k l =>
    (hB2 i j).integrable_mul (hS2 k l)
  have iSB : ∀ i j k l, Integrable (fun ω => ΔS ω i j * ΔB ω k l) μ := fun i j k l =>
    (hS2 i j).integrable_mul (hB2 k l)
  have hpath : ∀ ω, plugInPrice Λ S (ΔB ω - ΔS ω) (ΔS ω) a
      = ∑ j, ∑ l, H j l * ∑ i, ∑ k, (u i * u k * (ΔB ω j i * ΔB ω l k)
          - u i * a k * (ΔB ω j i * ΔS ω l k) - a i * u k * (ΔS ω j i * ΔB ω l k)
          + a i * a k * (ΔS ω j i * ΔS ω l k)) := by
    intro ω
    rw [plugInPrice_moment hΛ hS (hBs ω) (hSs ω) hG, dotProduct_mulVec_eq_sum]
    simp only [mulVec_sub_mul_apply]
    rfl
  have hterm : ∀ j l i k, Integrable (fun ω => u i * u k * (ΔB ω j i * ΔB ω l k)
      - u i * a k * (ΔB ω j i * ΔS ω l k) - a i * u k * (ΔS ω j i * ΔB ω l k)
      + a i * a k * (ΔS ω j i * ΔS ω l k)) μ := fun j l i k =>
    ((((iBB j i l k).const_mul _).sub ((iBS j i l k).const_mul _)).sub
      ((iSB j i l k).const_mul _)).add ((iSS j i l k).const_mul _)
  have hinner : ∀ j l, Integrable (fun ω => ∑ i, ∑ k, (u i * u k * (ΔB ω j i * ΔB ω l k)
      - u i * a k * (ΔB ω j i * ΔS ω l k) - a i * u k * (ΔS ω j i * ΔB ω l k)
      + a i * a k * (ΔS ω j i * ΔS ω l k))) μ := fun j l =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hterm j l i k
  simp_rw [hpath]
  rw [integral_finsetSum univ fun j _ => ?_]
  swap
  · exact integrable_finsetSum _ fun l _ => (hinner j l).const_mul _
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum univ fun l _ => ?_]
  swap
  · exact (hinner j l).const_mul _
  refine sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_finsetSum univ fun i _ => ?_]
  swap
  · exact integrable_finsetSum _ fun k _ => hterm j l i k
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum univ fun k _ => ?_]
  swap
  · exact hterm j l i k
  refine sum_congr rfl fun k _ => ?_
  have hX' : ∫ ω, ΔS ω j i * ΔB ω l k ∂μ = CX l k j i := by
    rw [← hCX]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  have i1 := (iBB j i l k).const_mul (u i * u k)
  have i2 := (iBS j i l k).const_mul (u i * a k)
  have i3 := (iSB j i l k).const_mul (a i * u k)
  have i4 := (iSS j i l k).const_mul (a i * a k)
  have i12 : Integrable (fun ω => u i * u k * (ΔB ω j i * ΔB ω l k)
      - u i * a k * (ΔB ω j i * ΔS ω l k)) μ := i1.sub i2
  have i123 : Integrable (fun ω => u i * u k * (ΔB ω j i * ΔB ω l k)
      - u i * a k * (ΔB ω j i * ΔS ω l k) - a i * u k * (ΔS ω j i * ΔB ω l k)) μ := i12.sub i3
  rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hCB, hCX, hCS, hX']

omit [DecidableEq P] in
/-- The normal-theory sum: for symmetric `M`,
`Σⱼₗ Hⱼₗ Σᵢₖ xᵢxₖ(MⱼₗMᵢₖ + MⱼₖMᵢₗ) = tr(HM)·xᵀMx + (Mx)ᵀH(Mx)`. -/
lemma sum_wishart (H M : Matrix P P ℝ) (hM : Mᵀ = M) (x : P → ℝ) :
    ∑ j, ∑ l, H j l * ∑ i, ∑ k, x i * x k * (M j l * M i k + M j k * M i l)
      = trace (H * M) * (x ⬝ᵥ (M *ᵥ x)) + (M *ᵥ x) ⬝ᵥ (H *ᵥ (M *ᵥ x)) := by
  have hMs : ∀ i l, M l i = M i l := fun i l => by
    rw [← transpose_apply M i l, hM]
  have hjl : ∀ j l, ∑ i, ∑ k, x i * x k * (M j l * M i k + M j k * M i l)
      = M j l * (x ⬝ᵥ (M *ᵥ x)) + (M *ᵥ x) l * (M *ᵥ x) j := by
    intro j l
    simp only [dotProduct, mulVec]
    rw [Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hMs i l]; ring
  simp only [hjl]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [hMs j l]; ring
  · change _ = ∑ j, (M *ᵥ x) j * ∑ l, H j l * (M *ᵥ x) l
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    ring

/-- **The expected price in closed form.** If the fitted covariance `B` of the cohort means has
the second moments of a sample covariance with `n_B` degrees of freedom, `E[ΔBᵢⱼΔBₖₗ] =
(GᵢₖGⱼₗ + GᵢₗGⱼₖ)/n_B + κ^B_{ijkl}`, and the fitted noise `Ŝ` likewise with `S`, `n_S`, `κ^S`, and
`E[ΔBᵢⱼΔSₖₗ] = κ^X_{ijkl}` (`κ`: the fourth-cumulant parts, zero under normal noise; balanced
cohorts: `n_B = J − 1`, `n_S = J(T − 1)`), then with `q = (Sa)ᵀG⁻¹(Sa)`:
`E price = (P + 1)q/n_B + (q + tr(G⁻¹S)·aᵀSa)/n_S + K`, `K` the `κ` terms. -/
theorem integral_plugInPrice_closed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Λ S : Matrix P P ℝ} (hΛ : Λᵀ = Λ) (hS : Sᵀ = S) (hG : IsUnit (Λ + S).det)
    (ΔB ΔS : Ω → Matrix P P ℝ) (hBs : ∀ ω, (ΔB ω)ᵀ = ΔB ω) (hSs : ∀ ω, (ΔS ω)ᵀ = ΔS ω)
    (hB2 : ∀ i j, MemLp (fun ω => ΔB ω i j) 2 μ) (hS2 : ∀ i j, MemLp (fun ω => ΔS ω i j) 2 μ)
    (nB nS : ℝ) (κB κS κX : P → P → P → P → ℝ)
    (hCB : ∀ i j k l, ∫ ω, ΔB ω i j * ΔB ω k l ∂μ
      = ((Λ + S) i k * (Λ + S) j l + (Λ + S) i l * (Λ + S) j k) / nB + κB i j k l)
    (hCS : ∀ i j k l, ∫ ω, ΔS ω i j * ΔS ω k l ∂μ = (S i k * S j l + S i l * S j k) / nS + κS i j k l)
    (hCX : ∀ i j k l, ∫ ω, ΔB ω i j * ΔS ω k l ∂μ = κX i j k l) (a : P → ℝ) :
    ∫ ω, plugInPrice Λ S (ΔB ω - ΔS ω) (ΔS ω) a ∂μ
      = (Fintype.card P + 1) * ((S *ᵥ a) ⬝ᵥ ((Λ + S)⁻¹ *ᵥ (S *ᵥ a))) / nB
        + ((S *ᵥ a) ⬝ᵥ ((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) + trace ((Λ + S)⁻¹ * S) * (a ⬝ᵥ (S *ᵥ a))) / nS
        + ∑ j, ∑ l, (Λ + S)⁻¹ j l * ∑ i, ∑ k,
          ((((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) i * ((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) k * κB j i l k
            - ((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) i * a k * κX j i l k
            - a i * ((Λ + S)⁻¹ *ᵥ (S *ᵥ a)) k * κX l k j i) + a i * a k * κS j i l k) := by
  set G := Λ + S
  set H := G⁻¹
  set u := H *ᵥ (S *ᵥ a)
  have hGs : Gᵀ = G := by simp [G, transpose_add, hΛ, hS]
  have hHs : Hᵀ = H := by simp only [H]; rw [transpose_nonsing_inv, hGs]
  rw [integral_plugInPrice_moment hΛ hS hG ΔB ΔS hBs hSs hB2 hS2 _ _ _ (fun i j k l => hCB i j k l)
    (fun i j k l => hCS i j k l) hCX a]
  have hB := sum_wishart H G hGs u
  have hSw := sum_wishart H S hS a
  have hGu : G *ᵥ u = S *ᵥ a := by
    simp only [u, H, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv G hG, Matrix.one_mul]
  have htr : trace (H * G) = Fintype.card P := by
    rw [nonsing_inv_mul G hG, trace_one]
  have huq : u ⬝ᵥ (S *ᵥ a) = (S *ᵥ a) ⬝ᵥ (H *ᵥ (S *ᵥ a)) := by
    simp only [u]; rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hHs]
  rw [hGu, htr, huq] at hB
  -- split the sum into its normal-theory parts and the cumulant part
  have split : ∑ j, ∑ l, H j l * ∑ i, ∑ k,
      (u i * u k * ((G j l * G i k + G j k * G i l) / nB + κB j i l k)
        - u i * a k * κX j i l k - a i * u k * κX l k j i
        + a i * a k * ((S j l * S i k + S j k * S i l) / nS + κS j i l k))
      = (∑ j, ∑ l, H j l * ∑ i, ∑ k, u i * u k * (G j l * G i k + G j k * G i l)) / nB
        + (∑ j, ∑ l, H j l * ∑ i, ∑ k, a i * a k * (S j l * S i k + S j k * S i l)) / nS
        + ∑ j, ∑ l, H j l * ∑ i, ∑ k, (u i * u k * κB j i l k - u i * a k * κX j i l k
            - a i * u k * κX l k j i + a i * a k * κS j i l k) := by
    simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => sum_congr rfl fun i _ =>
      sum_congr rfl fun k _ => ?_
    ring
  rw [split, hB, hSw]
  ring

end Expectation

end Credibility.Layers
