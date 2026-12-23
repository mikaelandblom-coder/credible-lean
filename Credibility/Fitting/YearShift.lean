import Credibility.Fitting.YearEffect
import Credibility.Fitting.FactorHenderson
import Credibility.Core.Core
/-!
# Which fits are immune to a common year effect (Finding 143, S144)

A year effect adds the same `eₜ` to every cohort in year `t`. No law is assumed for it: the
statements hold for every realized effect, or for given second moments.

**On the noise table.** With volumes `wⱼₜ = vⱼuₜ` (every cohort has the same share of its volume in
each year), the pair table of eq. (39) changes by `β1ᵀ + 1βᵀ` (`shiftTable`,
`sigRhoHat_addYear`); an effect that is only a constant covariance `c` is `β = c/2`.

* **Immune.** Exactly the linear functions of the table whose coefficients have row plus column
  sums zero (`forall_shift_iff`): `τ̂²` of eq. (39) (`tauHat_addYear`), one-step MINQUE
  (`minqueTau_shift`), and the noise variance from year-centred data (`contrastVar_addYear`,
  `contrastVar_eq_centred`). Eq. (39)'s `τ̂²` *is* Bühlmann–Straub's formula with that noise
  variance (`tauHat_eq_contrastVar`, any design). The predictor of a *difference* between cohorts
  is immune too (`blup_shift_zero`, `blup_shift_sub`).
* **Not immune: the level.** The weights of a rate itself change by `-x₀ · blup K 1 β 0`
  (`blup_shift`), so linearly in the size of the effect, unless `β` is constant
  (`blup_shift_eq_iff`).
* **Constant covariance** (`β` constant): `b`, `z` unchanged, the error of every blend rises by `c`
  (`glsWeight_add_const`, `bestZ_add_const`, `errVar_add_const`). One pooled variance and one pooled
  covariance turn every shift into this case (`pooledTable_shift`; equal volumes).
* **Bühlmann–Straub gives up**: its `σ̂²` books the effect as noise, so `τ̂² → -∞`
  (`tauHatBS_addYear_tendsto`), truncated at 0: every cohort gets the average.
* **An effect loaded by the level** `m` (`K + κmmᵀ`): the weights' total loading `mᵀd` is divided by
  `1 + κq`, `q > 0` unless `m` is constant (`dotProduct_blup_loading`), so a fit that is told so
  predicts no difference between levels when `κ` is large (`tendsto_dotProduct_blup_loading`).
* **No table helps when the cohorts' year profiles differ**: the own averages are immune up to a
  common shift iff `wⱼₜ/wⱼ*` is the same for all cohorts (`muHat_addYear_iff`).
* **What centred data can know**: the noise table up to `β1ᵀ + 1βᵀ`, no more and no less
  (`removed_cov_eq_iff`).

The invariance of predicted differences is known in genetics (Strandén & Christensen 2011, allele
coding, a fixed general mean).
-/

open Finset Matrix Filter

namespace Credibility.YearShift

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

/-- The design of one common mean. -/
abbrev oneCol (J : Type*) : Matrix J Unit ℝ := Matrix.of fun _ _ => 1

omit [Fintype J] [DecidableEq J] in
/-- `S + u1ᵀ + 1uᵀ`: what a common year effect does to a noise table. -/
def shiftTable (S : Matrix J J ℝ) (u : J → ℝ) : Matrix J J ℝ :=
  S + vecMulVec u 1 + vecMulVec 1 u

omit [Fintype J] [DecidableEq J] in
@[simp] lemma shiftTable_apply (S : Matrix J J ℝ) (u : J → ℝ) (i j : J) :
    shiftTable S u i j = S i j + u i + u j := by
  simp [shiftTable]

omit [Fintype J] [DecidableEq J] in
/-- A constant covariance `c` is the shift by `c/2`. -/
lemma add_const_eq_shiftTable (S : Matrix J J ℝ) (c : ℝ) :
    S + c • vecMulVec 1 1 = shiftTable S fun _ => c / 2 := by
  ext i j; simp; ring

/-! ### Which functions of the table are immune -/

omit [DecidableEq J] in
/-- **A linear function `Σ CᵢⱼSᵢⱼ` of the noise table is immune to every year effect iff each
cohort's row and column of `C` add up to zero.** -/
theorem forall_shift_iff (C : Matrix J J ℝ) :
    (∀ S u, ∑ i, ∑ j, C i j * shiftTable S u i j = ∑ i, ∑ j, C i j * S i j)
      ↔ ∀ i, ∑ j, (C i j + C j i) = 0 := by
  classical
  have key : ∀ S u, ∑ i, ∑ j, C i j * shiftTable S u i j
      = ∑ i, ∑ j, C i j * S i j + ∑ i, u i * ∑ j, (C i j + C j i) := by
    intro S u
    have h : ∑ i, ∑ j, C i j * u j = ∑ i, ∑ j, C j i * u i := sum_comm
    simp only [shiftTable_apply, mul_add, sum_add_distrib, mul_sum, h]
    rw [add_assoc]
    congr 2 <;> exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨fun h i => ?_, fun h S u => by rw [key]; simp only [h, mul_zero, sum_const_zero, add_zero]⟩
  have := h 0 (Pi.single i 1)
  rw [key, add_eq_left] at this
  simpa [Pi.single_apply] using this

/-- The noise variance per unit of volume that the table shows in differences between cohorts:
`(Σⱼ WⱼSⱼⱼ - Σᵢⱼ WᵢWⱼSᵢⱼ/W)/(J - 1)`. -/
noncomputable def contrastVar (W : J → ℝ) (S : Matrix J J ℝ) : ℝ :=
  (∑ j, W j * S j j - (∑ i, ∑ j, W i * W j * S i j) / ∑ j, W j) / ((Fintype.card J : ℝ) - 1)

omit [DecidableEq J] in
/-- **It is immune to every year effect.** -/
theorem contrastVar_shift {W : J → ℝ} (hW : ∑ j, W j ≠ 0) (S : Matrix J J ℝ) (u : J → ℝ) :
    contrastVar W (shiftTable S u) = contrastVar W S := by
  have h1 : ∑ i, ∑ j, W i * W j * shiftTable S u i j
      = ∑ i, ∑ j, W i * W j * S i j + 2 * (∑ j, W j) * ∑ j, W j * u j := by
    have e1 : ∑ i, ∑ j, W i * W j * u i = (∑ j, W j) * ∑ j, W j * u j := by
      rw [mul_comm, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, ∑ j, W i * W j * u j = (∑ j, W j) * ∑ j, W j * u j := by
      rw [sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [shiftTable_apply, mul_add, sum_add_distrib, e1, e2]; ring
  have h2 : ∑ j, W j * shiftTable S u j j = ∑ j, W j * S j j + 2 * ∑ j, W j * u j := by
    simp only [shiftTable_apply, mul_add, sum_add_distrib]; ring
  rw [contrastVar, contrastVar, h1, h2]
  congr 1
  field_simp
  ring

/-- **It is the noise variance `s²` when the table is `s²/Wⱼ` plus any constant covariance**, so a
common shock neither biases it nor moves it. -/
theorem contrastVar_diag_add_const (hJ : 2 ≤ Fintype.card J) {W : J → ℝ} (hW : ∀ j, 0 < W j)
    (s2 c : ℝ) :
    contrastVar W (diagonal (fun j => s2 / W j) + c • vecMulVec 1 1) = s2 := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hS : ∑ j, W j ≠ 0 := (sum_pos (fun j _ => hW j) univ_nonempty).ne'
  have hJ1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  rw [add_const_eq_shiftTable, contrastVar_shift hS, contrastVar]
  have h1 : ∑ j, W j * diagonal (fun j => s2 / W j) j j = Fintype.card J * s2 := by
    rw [sum_congr rfl fun j _ => by rw [diagonal_apply_eq, mul_div_cancel₀ _ (hW j).ne']]
    simp
  have h2 : ∑ i, ∑ j, W i * W j * diagonal (fun j => s2 / W j) i j = s2 * ∑ j, W j := by
    simp only [diagonal_apply, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_sum]
    exact sum_congr rfl fun j _ => by field_simp [(hW j).ne']
  rw [h1, h2, mul_div_cancel_right₀ _ hS]
  field_simp

omit [Fintype T] in
/-- **Eq. (39)'s `τ̂²` is Bühlmann–Straub's formula (13) with the noise variance taken from
differences between cohorts**: `τ̂² = (Σⱼ wⱼ*(μ̂ⱼ - μ̄)² - (J - 1)σ̂²_c)/(w** - Σⱼ wⱼ*²/w**)`.
Any observed periods and volumes. -/
theorem tauHat_eq_contrastVar (hJ : 2 ≤ Fintype.card J) (obs : J → Finset T) (w : J → T → ℝ)
    (X : J × T → ℝ) :
    Core.tauHat obs w X
      = (∑ j, Core.wtot obs w j * (Core.muHat obs w X j
            - ∑ i, Core.wtot obs w i / Core.wall obs w * Core.muHat obs w X i) ^ 2
          - ((Fintype.card J : ℝ) - 1)
            * contrastVar (Core.wtot obs w) (Matrix.of (Core.sigRhoHat obs w X)))
        / (Core.wall obs w - ∑ i, Core.wtot obs w i ^ 2 / Core.wall obs w) := by
  have hJ1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  rw [contrastVar, mul_div_cancel₀ _ hJ1, Core.tauHat]
  congr 1
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  simp only [Core.cHat, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true, mul_sub, Matrix.of_apply]
  congr 1
  rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp), sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, sum_div]
  exact sum_congr rfl fun i _ => by simp only [Core.wall]; ring

/-! ### MINQUE -/

omit [Fintype T] [DecidableEq T] [DecidableEq J] [Fintype J] in
/-- **The MINQUE projection does not see `YDᵀ + DYᵀ` in the prior table.** -/
theorem minqueR_add_design {n B : Type*} [Fintype n] [DecidableEq n] [Fintype B] [DecidableEq B]
    {W : Matrix n n ℝ} {D Y : Matrix n B ℝ} (hW : IsUnit W.det)
    (hD : IsUnit (Dᵀ * W⁻¹ * D).det) (hW' : IsUnit (W + Y * Dᵀ + D * Yᵀ).det)
    (hD' : IsUnit (Dᵀ * (W + Y * Dᵀ + D * Yᵀ)⁻¹ * D).det) :
    Model.minqueR (W + Y * Dᵀ + D * Yᵀ) D = Model.minqueR W D := by
  set W' := W + Y * Dᵀ + D * Yᵀ with hWdef
  set R := Model.minqueR W D with hR
  set R' := Model.minqueR W' D with hR'
  have a1 : Dᵀ * R = 0 := Model.transpose_mul_minqueR W hD
  have a2 : R' * D = 0 := Model.minqueR_mul W' hD'
  have h1 : R' * W' * R = R := by
    have : R' * W' = 1 - W'⁻¹ * D * (Dᵀ * W'⁻¹ * D)⁻¹ * Dᵀ := by
      rw [hR', Model.minqueR, Matrix.sub_mul, nonsing_inv_mul _ hW', Matrix.mul_assoc _ W'⁻¹ W',
        nonsing_inv_mul _ hW', Matrix.mul_one]
    rw [this, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc _ Dᵀ R, a1, Matrix.mul_zero,
      sub_zero]
  have h2 : R' * W * R = R' := by
    have : W * R = 1 - D * ((Dᵀ * W⁻¹ * D)⁻¹ * Dᵀ * W⁻¹) := by
      rw [hR, Model.minqueR, Matrix.mul_sub, mul_nonsing_inv _ hW]
      simp only [← Matrix.mul_assoc]
      rw [mul_nonsing_inv _ hW, Matrix.one_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc R' D, a2,
      Matrix.zero_mul, sub_zero]
  have h3 : R' * W' * R = R' * W * R := by
    rw [hWdef, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      ← Matrix.mul_assoc R' D, a2, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      ← Matrix.mul_assoc R' Y, Matrix.mul_assoc _ Dᵀ R, a1, Matrix.mul_zero, add_zero]
  rw [← h2, ← h3, h1]

/-- One-step MINQUE of `τ²` from the cohort estimates `m` with the noise table `S` taken as given
and the prior `τ₀²`: `(mᵀR²m - tr(R²S))/tr(R²)`, `R` the projection at `S + τ₀²I`. -/
noncomputable def minqueTau (S : Matrix J J ℝ) (t0 : ℝ) (m : J → ℝ) : ℝ :=
  let R := Model.minqueR (S + t0 • (1 : Matrix J J ℝ)) (oneCol J)
  ((R *ᵥ m) ⬝ᵥ (R *ᵥ m) - trace (R * R * S)) / trace (R * R)

omit [Fintype J] [DecidableEq J] in
lemma shiftTable_eq (S : Matrix J J ℝ) (u : J → ℝ) :
    shiftTable S u = S + (Matrix.of fun i (_ : Unit) => u i) * (oneCol J)ᵀ
      + oneCol J * (Matrix.of fun i (_ : Unit) => u i)ᵀ := by
  ext i j; simp [Matrix.mul_apply]

omit [Fintype J] [DecidableEq J] in
lemma oneCol_injective [Nonempty J] : Function.Injective (oneCol J).mulVec := by
  intro a b h
  obtain ⟨i⟩ := ‹Nonempty J›
  funext t
  simpa [mulVec, dotProduct, Subsingleton.elim t ()] using congrFun h i

/-- **One-step MINQUE is immune**: a shift `u1ᵀ + 1uᵀ` of the noise table and a common shift `a` of
the cohort estimates change nothing. -/
theorem minqueTau_shift [Nonempty J] {S : Matrix J J ℝ} {t0 : ℝ} {u : J → ℝ}
    (hS : (S + t0 • (1 : Matrix J J ℝ)).PosDef)
    (hS' : (shiftTable S u + t0 • (1 : Matrix J J ℝ)).PosDef) (m : J → ℝ) (a : ℝ) :
    minqueTau (shiftTable S u) t0 (fun j => m j + a) = minqueTau S t0 m := by
  set D := oneCol J
  set Y : Matrix J Unit ℝ := Matrix.of fun i _ => u i
  have hu : ∀ {W : Matrix J J ℝ}, W.PosDef → IsUnit W.det ∧ IsUnit (Dᵀ * W⁻¹ * D).det :=
    fun h => ⟨isUnit_iff_ne_zero.2 h.det_pos.ne',
      isUnit_iff_ne_zero.2 (Core.info_posDef h oneCol_injective).det_pos.ne'⟩
  have hW : shiftTable S u + t0 • (1 : Matrix J J ℝ)
      = S + t0 • (1 : Matrix J J ℝ) + Y * Dᵀ + D * Yᵀ := by rw [shiftTable_eq]; abel
  have hR : Model.minqueR (shiftTable S u + t0 • (1 : Matrix J J ℝ)) D
      = Model.minqueR (S + t0 • (1 : Matrix J J ℝ)) D := by
    rw [hW] at hS' ⊢
    exact minqueR_add_design (hu hS).1 (hu hS).2 (hu hS').1 (hu hS').2
  set R := Model.minqueR (S + t0 • (1 : Matrix J J ℝ)) D with hRdef
  have a1 : Dᵀ * R = 0 := Model.transpose_mul_minqueR _ (hu hS).2
  have a2 : R * D = 0 := Model.minqueR_mul _ (hu hS).2
  have hm : R *ᵥ (fun j => m j + a) = R *ᵥ m := by
    have : (fun j => m j + a) = m + D *ᵥ (fun _ => a) := by
      funext j; simp [D, mulVec, dotProduct]
    rw [this, mulVec_add, mulVec_mulVec, a2, zero_mulVec, add_zero]
  have ht : trace (R * R * shiftTable S u) = trace (R * R * S) := by
    rw [shiftTable_eq, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add]
    have e1 : trace (R * R * (Y * Dᵀ)) = 0 := by
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a1,
        Matrix.zero_mul, Matrix.zero_mul, trace_zero]
    have e2 : trace (R * R * (D * Yᵀ)) = 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc R R D, a2, Matrix.mul_zero, Matrix.zero_mul,
        trace_zero]
    rw [e1, e2, add_zero, add_zero]
  simp only [minqueTau]
  rw [hR, hm, ht]

/-! ### The predictor: differences are immune, levels are not -/

section Blup

variable [Nonempty J] {K : Matrix J J ℝ} {u : J → ℝ}

/-- **A shifted table changes the weights of a rate by `-x₀` times the weights for the target
covariance `u`**; replacing `u` by `s·u` changes them linearly in `s` (`Core.blup_smul_add`). -/
theorem blup_shift (hK : K.PosDef) (hK' : (shiftTable K u).PosDef) (ℓ : J → ℝ) (x₀ : ℝ) :
    Core.blup (shiftTable K u) (oneCol J) ℓ (fun _ => x₀)
      = Core.blup K (oneCol J) ℓ (fun _ => x₀) - x₀ • Core.blup K (oneCol J) u 0 := by
  have h := (Core.blup_add_rankTwo_one hK u ℓ 0 x₀ 0
    (by simpa [shiftTable] using hK')).1
  simp only [zero_smul, add_zero] at h
  rw [shiftTable, h]
  have h2 := Core.blup_smul_add K (oneCol J) (-x₀) u ℓ 0 (fun _ => x₀)
  rw [smul_zero, zero_add] at h2
  rw [show ℓ - x₀ • u = -x₀ • u + ℓ by rw [neg_smul]; abel, h2, neg_smul]
  abel

/-- **The best predictor of a difference between cohorts (weights summing to zero) is immune.** -/
theorem blup_shift_zero (hK : K.PosDef) (hK' : (shiftTable K u).PosDef) (ℓ : J → ℝ) :
    Core.blup (shiftTable K u) (oneCol J) ℓ 0 = Core.blup K (oneCol J) ℓ 0 := by
  have h := blup_shift hK hK' ℓ 0
  rwa [zero_smul, sub_zero] at h

/-- **So the difference between two cohorts' rates is immune**, though each rate is not. -/
theorem blup_shift_sub (hK : K.PosDef) (hK' : (shiftTable K u).PosDef) (ℓ₁ ℓ₂ : J → ℝ) (x₀ : ℝ) :
    Core.blup (shiftTable K u) (oneCol J) ℓ₁ (fun _ => x₀)
        - Core.blup (shiftTable K u) (oneCol J) ℓ₂ (fun _ => x₀)
      = Core.blup K (oneCol J) ℓ₁ (fun _ => x₀) - Core.blup K (oneCol J) ℓ₂ (fun _ => x₀) := by
  rw [blup_shift hK hK', blup_shift hK hK']; abel

/-- **The weights of a rate are immune iff the shift is constant** (the case of a constant
covariance). -/
theorem blup_shift_eq_iff (hK : K.PosDef) (hK' : (shiftTable K u).PosDef) (ℓ : J → ℝ) {x₀ : ℝ}
    (hx : x₀ ≠ 0) :
    Core.blup (shiftTable K u) (oneCol J) ℓ (fun _ => x₀) = Core.blup K (oneCol J) ℓ (fun _ => x₀)
      ↔ ∃ a, ∀ j, u j = a := by
  rw [blup_shift hK hK', sub_eq_self, smul_eq_zero, or_iff_right hx,
    Core.blup_eq_zero_iff hK oneCol_injective]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a (), fun j => by rw [ha]; simp [mulVec, dotProduct]⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun _ => a, by funext j; simp [mulVec, dotProduct, ha]⟩

/-! ### A constant covariance -/

/-- **A constant covariance leaves the GLS weights unchanged.** -/
theorem glsWeight_add_const (hK : K.PosDef) {c : ℝ} (hK' : (K + c • vecMulVec 1 1).PosDef) :
    glsWeight (K + c • vecMulVec 1 1) = glsWeight K := by
  have hq : ∀ b : J → ℝ, ∑ j, b j = 1 →
      b ⬝ᵥ ((K + c • vecMulVec 1 1) *ᵥ b) = b ⬝ᵥ (K *ᵥ b) + c := by
    intro b hb
    have h1 : (1 : J → ℝ) ⬝ᵥ b = 1 := by simpa [dotProduct] using hb
    have h2 : b ⬝ᵥ (1 : J → ℝ) = 1 := by rw [dotProduct_comm, h1]
    have h3 : vecMulVec (1 : J → ℝ) 1 *ᵥ b = 1 := by
      rw [vecMulVec_mulVec, h1]; simp
    rw [add_mulVec, smul_mulVec, h3, dotProduct_add, dotProduct_smul, h2, smul_eq_mul, mul_one]
  refine glsWeight_unique hK _ (sum_glsWeight hK') ?_
  have h := glsWeight_optimal hK' (glsWeight K) (sum_glsWeight hK)
  rw [hq _ (sum_glsWeight hK'), hq _ (sum_glsWeight hK)] at h
  linarith

/-- …and raises the variance of the portfolio estimate by `c`. -/
theorem inv_invTotal_add_const (hK : K.PosDef) {c : ℝ} (hK' : (K + c • vecMulVec 1 1).PosDef) :
    (invTotal (K + c • vecMulVec 1 1))⁻¹ = (invTotal K)⁻¹ + c := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have h := congrFun (mulVec_glsWeight hK') j
  have h1 : (1 : J → ℝ) ⬝ᵥ glsWeight K = 1 := by
    have : Nonempty J := ⟨j⟩
    simpa [dotProduct] using sum_glsWeight hK
  rw [glsWeight_add_const hK hK', add_mulVec, smul_mulVec, vecMulVec_mulVec, h1,
    Pi.add_apply, congrFun (mulVec_glsWeight hK) j] at h
  simpa using h.symm

/-- `(K + c11ᵀ)b = (s² + c)1`. -/
lemma mulVec_glsWeight_add_const (hK : K.PosDef) {c : ℝ} (hK' : (K + c • vecMulVec 1 1).PosDef)
    (j : J) : ((K + c • vecMulVec 1 1) *ᵥ glsWeight K) j = (invTotal K)⁻¹ + c := by
  have h := congrFun (mulVec_glsWeight hK') j
  rwa [glsWeight_add_const hK hK', inv_invTotal_add_const hK hK'] at h

/-- **The best credibility factor is unchanged** (eq. (26)). -/
theorem bestZ_add_const (hK : K.PosDef) {c : ℝ} (hK' : (K + c • vecMulVec 1 1).PosDef) (τ2 : ℝ)
    (v : J → ℝ) (j : J) :
    (Core.moments (K + c • vecMulVec 1 1) τ2 (fun i => v i + c) j).bestZ
      = (Core.moments K τ2 v j).bestZ := by
  simp only [BlendMoments.bestZ, BlendMoments.gap, Core.moments, mulVec_glsWeight hK,
    glsWeight_add_const hK hK', mulVec_glsWeight_add_const hK hK', inv_invTotal_add_const hK hK']
  congr 1 <;> ring

/-- **The error of every blend rises by exactly `c`.** -/
theorem errVar_add_const (hK : K.PosDef) {c : ℝ} (hK' : (K + c • vecMulVec 1 1).PosDef) (τ2 : ℝ)
    (v : J → ℝ) (j : J) (z : ℝ) :
    (Core.moments (K + c • vecMulVec 1 1) τ2 (fun i => v i + c) j).errVar z
      = (Core.moments K τ2 v j).errVar z + c := by
  simp only [BlendMoments.errVar, Core.moments, mulVec_glsWeight hK,
    glsWeight_add_const hK hK', mulVec_glsWeight_add_const hK hK', inv_invTotal_add_const hK hK']
  ring

/-! ### An effect loaded by the level -/

/-- `mᵀ blup K 1 m 0` is the quadratic form of `K` at those weights: nonnegative, and zero only for
a constant `m`. -/
theorem dotProduct_blup_self_pos_iff (hK : K.PosDef) (m : J → ℝ) :
    0 ≤ m ⬝ᵥ Core.blup K (oneCol J) m 0 ∧
      (0 < m ⬝ᵥ Core.blup K (oneCol J) m 0 ↔ ¬ ∃ a, ∀ j, m j = a) := by
  set q := Core.blup K (oneCol J) m 0 with hq
  have h0 := Core.transpose_mulVec_blup hK oneCol_injective m 0
  have h1 := Core.mulVec_blup hK (oneCol J) m 0
  have hform : m ⬝ᵥ q = q ⬝ᵥ (K *ᵥ q) := by
    rw [sub_eq_iff_eq_add.1 h1, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, h0,
      zero_dotProduct, zero_add, dotProduct_comm]
  have hiff : q = 0 ↔ ∃ a, ∀ j, m j = a := by
    rw [hq, Core.blup_eq_zero_iff hK oneCol_injective]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a (), fun j => by rw [ha]; simp [mulVec, dotProduct]⟩
    · rintro ⟨a, ha⟩
      exact ⟨fun _ => a, by funext j; simp [mulVec, dotProduct, ha]⟩
  rw [hform, ← hiff]
  refine ⟨by simpa using hK.posSemidef.dotProduct_mulVec_nonneg q, fun h h0 => ?_, fun h => ?_⟩
  · rw [h0] at h; simp at h
  · simpa using hK.dotProduct_mulVec_pos h

/-- **A year effect loaded by `m`** (`K + κmmᵀ`, `κ ≥ 0`): the best weights' total loading `mᵀd` is
that of `K` divided by `1 + κ·mᵀblup K 1 m 0`. With `m` the levels, `mᵀd` is the rate (or, with
`x₀ = 0`, the difference between rates) that the weights give to the true levels. -/
theorem dotProduct_blup_loading (hK : K.PosDef) (m ℓ : J → ℝ) (x₀ : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    m ⬝ᵥ Core.blup (K + κ • vecMulVec m m) (oneCol J) ℓ (fun _ => x₀)
      = m ⬝ᵥ Core.blup K (oneCol J) ℓ (fun _ => x₀)
        / (1 + κ * (m ⬝ᵥ Core.blup K (oneCol J) m 0)) := by
  have hK' := Core.posDef_add_rankOne hK m hκ
  have hq := (dotProduct_blup_self_pos_iff hK m).1
  set d := Core.blup (K + κ • vecMulVec m m) (oneCol J) ℓ (fun _ => x₀) with hd
  have h1 := Core.mulVec_blup hK' (oneCol J) ℓ (fun _ => x₀)
  rw [← hd] at h1
  have h2 : d = Core.blup K (oneCol J) (ℓ - (κ * (m ⬝ᵥ d)) • m) (fun _ => x₀) := by
    refine Core.eq_blup_of_normal hK oneCol_injective _ _ (Eq.trans ?_ h1)
      (Core.transpose_mulVec_blup hK' oneCol_injective _ _)
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec]
    ext i; simp; ring
  have h3 := Core.blup_smul_add K (oneCol J) (-(κ * (m ⬝ᵥ d))) m ℓ 0 (fun _ => x₀)
  rw [smul_zero, zero_add, neg_smul, neg_add_eq_sub, ← h2] at h3
  have h4 := congrArg (m ⬝ᵥ ·) h3
  simp only [dotProduct_add, neg_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul] at h4
  rw [eq_div_iff (by positivity)]
  linarith

/-- **So a large effect loaded by the levels removes the differences between them**: the difference
the weights give to the true levels tends to 0 (as does the rate itself), unless all levels are
equal. -/
theorem tendsto_dotProduct_blup_loading (hK : K.PosDef) {m : J → ℝ} (hm : ¬ ∃ a, ∀ j, m j = a)
    (ℓ : J → ℝ) (x₀ : ℝ) :
    Tendsto (fun κ : ℝ => m ⬝ᵥ Core.blup (K + κ • vecMulVec m m) (oneCol J) ℓ (fun _ => x₀))
      atTop (nhds 0) := by
  have hq := (dotProduct_blup_self_pos_iff hK m).2.2 hm
  have h : Tendsto (fun κ : ℝ => m ⬝ᵥ Core.blup K (oneCol J) ℓ (fun _ => x₀)
      / (1 + κ * (m ⬝ᵥ Core.blup K (oneCol J) m 0))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hq))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with κ hκ
  exact (dotProduct_blup_loading hK m ℓ x₀ hκ).symm

end Blup

/-! ### One pooled variance and one pooled covariance -/

/-- The table with every diagonal entry replaced by their mean and every off-diagonal entry by
theirs: one noise variance, one covariance. -/
noncomputable def pooledTable (S : Matrix J J ℝ) : Matrix J J ℝ := Matrix.of fun i j =>
  if i = j then (∑ k, S k k) / Fintype.card J
  else (∑ p ∈ (univ : Finset J).offDiag, S p.1 p.2) / #(univ : Finset J).offDiag

/-- **Pooling turns every shift into a constant covariance** `2ū`, which moves neither `b` nor `z`
(`glsWeight_add_const`, `bestZ_add_const`). -/
theorem pooledTable_shift (hJ : 2 ≤ Fintype.card J) (S : Matrix J J ℝ) (u : J → ℝ) :
    pooledTable (shiftTable S u)
      = pooledTable S + (2 * (∑ k, u k) / Fintype.card J) • vecMulVec 1 1 := by
  have hJ0 : (Fintype.card J : ℝ) ≠ 0 := by
    have : 0 < Fintype.card J := by omega
    positivity
  have hJ1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  have hcard : (#(univ : Finset J).offDiag : ℝ) = Fintype.card J * (Fintype.card J - 1) := by
    rw [offDiag_card, card_univ, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring
  have hoff : ∑ p ∈ (univ : Finset J).offDiag, (u p.1 + u p.2)
      = 2 * ((Fintype.card J : ℝ) - 1) * ∑ k, u k := by
    refine (Finset.sum_offDiag_eq univ (fun i j => u i + u j)).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; ring
  ext i j
  by_cases h : i = j
  · simp [pooledTable, h, sum_add_distrib]
    field_simp; ring
  · simp only [pooledTable, Matrix.of_apply, h, ite_false, shiftTable_apply, Matrix.add_apply,
      Matrix.smul_apply, vecMulVec_apply, add_assoc]
    rw [sum_add_distrib, hoff, hcard]
    simp
    field_simp

/-! ### What centred data can know -/

omit [DecidableEq J] in
/-- Subtracting a year's index removes a common effect and nothing else: two years' vectors have the
same centred version iff they differ by a constant. So a fit is immune to every common year effect
iff it is a function of the centred data. -/
theorem removeMap_mulVec_eq_iff [DecidableEq J] {a : J → ℝ} (ha : ∑ j, a j = 1) (x y : J → ℝ) :
    YearEffect.removeMap a *ᵥ x = YearEffect.removeMap a *ᵥ y ↔ ∃ e, ∀ j, x j = y j + e := by
  have h : ∀ x : J → ℝ, ∀ j, (YearEffect.removeMap a *ᵥ x) j = x j - ∑ k, a k * x k := by
    intro x j
    rw [YearEffect.removeMap, sub_mulVec, one_mulVec, Pi.sub_apply]
    simp [mulVec, dotProduct]
  constructor
  · intro he
    refine ⟨∑ k, a k * x k - ∑ k, a k * y k, fun j => ?_⟩
    have := congrFun he j
    rw [h, h] at this; linarith
  · rintro ⟨e, he⟩
    ext j
    rw [h, h]
    simp only [he, mul_add, sum_add_distrib, ← sum_mul, ha]; ring

/-- **Year-centred data determine the noise table up to `u1ᵀ + 1uᵀ`, no more and no less.** Two
symmetric tables give the same covariance after subtracting an index with weights `a` iff they
differ by such a shift. -/
theorem removed_cov_eq_iff {a : J → ℝ} (ha : ∑ j, a j = 1) {S S' : Matrix J J ℝ}
    (hS : Sᵀ = S) (hS' : S'ᵀ = S') :
    YearEffect.removeMap a * S' * (YearEffect.removeMap a)ᵀ
        = YearEffect.removeMap a * S * (YearEffect.removeMap a)ᵀ
      ↔ ∃ u, S' = shiftTable S u := by
  have h : ∀ (M : Matrix J J ℝ) i j,
      (YearEffect.removeMap a * M * (YearEffect.removeMap a)ᵀ) i j
        = M i j - ∑ k, a k * M k j - ∑ k, M i k * a k + ∑ k, ∑ l, a k * M k l * a l := by
    intro M i j
    have hP : ∀ (i k : J), YearEffect.removeMap a i k = (if i = k then 1 else 0) - a k := by
      intro i k; simp [YearEffect.removeMap, Matrix.one_apply]
    simp only [Matrix.mul_apply, transpose_apply, hP, sub_mul, mul_sub, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_mul]
    rw [sum_comm (f := fun x i => a i * M i x * a x)]
    ring
  constructor
  · intro he
    refine ⟨fun i => (∑ k, (S' i k - S i k) * a k)
      - (∑ k, ∑ l, a k * (S' k l - S k l) * a l) / 2, ?_⟩
    ext i j
    have h1 := congrFun (congrFun he i) j
    rw [h, h] at h1
    have h2 : ∀ M : Matrix J J ℝ, Mᵀ = M → ∑ k, a k * M k j = ∑ k, M j k * a k := by
      intro M hM
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm, ← congrFun (congrFun hM k) j, transpose_apply]
    rw [h2 S hS, h2 S' hS'] at h1
    simp only [shiftTable_apply, sub_mul, mul_sub, sum_sub_distrib]
    linarith
  · rintro ⟨u, rfl⟩
    ext i j
    rw [h, h]
    have e1 : ∀ c : ℝ, ∑ k, a k * c = c := fun c => by rw [← sum_mul, ha, one_mul]
    have e2 : ∀ c : ℝ, ∑ k, c * a k = c := fun c => by rw [← mul_sum, ha, mul_one]
    have e3 : ∑ k, ∑ l, a k * shiftTable S u k l * a l
        = ∑ k, ∑ l, a k * S k l * a l + 2 * ∑ k, a k * u k := by
      have : ∀ k, ∑ l, a k * shiftTable S u k l * a l
          = ∑ l, a k * S k l * a l + a k * u k + a k * ∑ l, a l * u l := by
        intro k
        simp only [shiftTable_apply, mul_add, add_mul, sum_add_distrib, e2, mul_sum]
        congr 1
        exact sum_congr rfl fun l _ => by ring
      simp only [this, sum_add_distrib, ← sum_mul, ha]; ring
    rw [e3]
    simp only [shiftTable_apply, mul_add, add_mul, sum_add_distrib, e1, e2]
    rw [sum_congr rfl fun k _ => mul_comm (u k) (a k)]
    ring

/-! ### The data: one effect per year added to every cohort -/

section Data

/-- The data with `eₜ` added to every cohort in year `t`. -/
def addYear (X : J × T → ℝ) (e : T → ℝ) : J × T → ℝ := fun p => X p + e p.2

omit [DecidableEq J] [DecidableEq T] [Fintype J] in
/-- The own averages move by the effect weighted with the cohort's own year profile. -/
lemma muHat_addYear (w : J → T → ℝ) (X : J × T → ℝ) (e : T → ℝ) (j : J) :
    Model.muHat w (addYear X e) j
      = Model.muHat w X j + ∑ t, w j t / Model.wtot w j * e t := by
  simp only [Core.muHat, addYear, mul_add, sum_add_distrib]

omit [Fintype J] [DecidableEq J] in
/-- **The own averages of two cohorts keep their difference under every year effect iff the two have
the same share of their volume in each year.** Otherwise no table and no weights on the averages
repair it: the effect is in the averages. -/
theorem muHat_addYear_iff (w : J → T → ℝ) (X : J × T → ℝ) (i j : J) :
    (∀ e, Model.muHat w (addYear X e) i - Model.muHat w (addYear X e) j
        = Model.muHat w X i - Model.muHat w X j)
      ↔ ∀ t, w i t / Model.wtot w i = w j t / Model.wtot w j := by
  simp only [muHat_addYear]
  constructor
  · intro h t
    have := h (Pi.single t 1)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
    linarith
  · intro h e
    simp only [h]; ring

variable {w : J → T → ℝ} {v : J → ℝ} {u : T → ℝ}

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma wtot_profile (hw : ∀ j t, w j t = v j * u t) (j : J) :
    Model.wtot w j = v j * ∑ t, u t := by simp [Core.wtot, hw, mul_sum]

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
lemma share_profile (hv : ∀ j, 0 < v j) (hw : ∀ j t, w j t = v j * u t) (j : J) (t : T) :
    w j t / Model.wtot w j = u t / ∑ s, u s := by
  rw [wtot_profile hw, hw, mul_div_mul_left _ _ (hv j).ne']

omit [Fintype J] [DecidableEq J] in
lemma sqrtSum_profile (hu : ∀ t, 0 < u t) (hw : ∀ j t, w j t = v j * u t) (hv : ∀ j, 0 < v j)
    (i j : J) : Model.sqrtSum w i j = √(v i * v j) * ∑ t, u t := by
  simp only [Core.sqrtSum_univ, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [hw, hw, show v i * u t * (v j * u t) = v i * v j * u t ^ 2 by ring,
    Real.sqrt_mul (mul_pos (hv i) (hv j)).le, Real.sqrt_sq (hu t).le]

omit [Fintype J] [DecidableEq J] in
lemma qHat_profile (hu : ∀ t, 0 < u t) (hw : ∀ j t, w j t = v j * u t) (hv : ∀ j, 0 < v j)
    (X : J × T → ℝ) (i j : J) :
    Model.qHat w X i j = √(v i * v j) * ∑ t, u t * ((X (i, t) - Model.muHat w X i)
      * (X (j, t) - Model.muHat w X j)) := by
  simp only [Core.qHat_univ, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [hw, hw, show v i * u t * (v j * u t) = v i * v j * u t ^ 2 by ring,
    Real.sqrt_mul (mul_pos (hv i) (hv j)).le, Real.sqrt_sq (hu t).le]
  ring

omit [Fintype J] [DecidableEq J] in
/-- Eq. (39)'s table for proportional volumes: `Σₜ uₜ rᵢₜrⱼₜ/(U(T - 1))`, `r` the residuals. -/
lemma sigRhoHat_profile (hT : 2 ≤ Fintype.card T) (hu : ∀ t, 0 < u t)
    (hw : ∀ j t, w j t = v j * u t) (hv : ∀ j, 0 < v j) (X : J × T → ℝ) (i j : J) :
    Model.sigRhoHat w X i j = (∑ t, u t * ((X (i, t) - Model.muHat w X i)
      * (X (j, t) - Model.muHat w X j))) / ((∑ t, u t) * ((Fintype.card T : ℝ) - 1)) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hU : 0 < ∑ t, u t := sum_pos (fun t _ => hu t) univ_nonempty
  have hT1 : (0 : ℝ) < (Fintype.card T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
    linarith
  have hvv := mul_pos (hv i) (hv j)
  have hs : 0 < √(v i * v j) := Real.sqrt_pos.mpr hvv
  have hss : √(v i * v j) ^ 2 = v i * v j := Real.sq_sqrt hvv.le
  rw [Model.sigRhoHat_eq (fun j t => by rw [hw]; exact mul_pos (hv j) (hu t)),
    qHat_profile hu hw hv, sqrtSum_profile hu hw hv, wtot_profile hw, wtot_profile hw]
  have hden : √(v i * v j) * ∑ t, u t + ((Fintype.card T : ℝ) - 2) * (v i * ∑ t, u t)
        * (v j * ∑ t, u t) / (√(v i * v j) * ∑ t, u t)
      = √(v i * v j) * ((∑ t, u t) * ((Fintype.card T : ℝ) - 1)) := by
    field_simp
    rw [hss]; ring
  rw [hden, mul_div_mul_left _ _ hs.ne']

/-- The shift of cohort `j`: the effect's covariance with the cohort's residuals plus half its own
variance, `Σₜ uₜ(eₜ - ē)(rⱼₜ + (eₜ - ē)/2)/(U(T - 1))`. -/
noncomputable def yearLoad (w : J → T → ℝ) (u : T → ℝ) (X : J × T → ℝ) (e : T → ℝ) (j : J) : ℝ :=
  (∑ t, u t * ((e t - ∑ s, u s / (∑ r, u r) * e s)
    * (X (j, t) - Model.muHat w X j + (e t - ∑ s, u s / (∑ r, u r) * e s) / 2)))
    / ((∑ t, u t) * ((Fintype.card T : ℝ) - 1))

omit [Fintype J] [DecidableEq J] in
/-- **A common year effect shifts eq. (39)'s table by `β1ᵀ + 1βᵀ`, exactly.** -/
theorem sigRhoHat_addYear (hT : 2 ≤ Fintype.card T) (hu : ∀ t, 0 < u t)
    (hw : ∀ j t, w j t = v j * u t) (hv : ∀ j, 0 < v j) (X : J × T → ℝ) (e : T → ℝ) :
    Matrix.of (Model.sigRhoHat w (addYear X e))
      = shiftTable (Matrix.of (Model.sigRhoHat w X)) (yearLoad w u X e) := by
  ext i j
  rw [shiftTable_apply, Matrix.of_apply, Matrix.of_apply, sigRhoHat_profile hT hu hw hv,
    sigRhoHat_profile hT hu hw hv, yearLoad, yearLoad, ← add_div, ← add_div]
  congr 1
  simp only [muHat_addYear, share_profile hv hw, addYear, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

/-- **`τ̂²` of eq. (39) does not see a common year effect.** -/
theorem tauHat_addYear (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J) (hu : ∀ t, 0 < u t)
    (hw : ∀ j t, w j t = v j * u t) (hv : ∀ j, 0 < v j) (X : J × T → ℝ) (e : T → ℝ) :
    Model.tauHat w (addYear X e) = Model.tauHat w X := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hw' : ∀ j t, 0 < w j t := fun j t => by rw [hw]; exact mul_pos (hv j) (hu t)
  have hW : ∑ j, Model.wtot w j ≠ 0 :=
    (sum_pos (fun j _ => Model.wtot_pos hw' j) univ_nonempty).ne'
  have hsh : ∑ i, Model.wtot w i / Model.wall w = 1 := by
    rw [← sum_div]; exact div_self hW
  have hm : ∀ j, Model.muHat w (addYear X e) j
        - ∑ i, Model.wtot w i / Model.wall w * Model.muHat w (addYear X e) i
      = Model.muHat w X j - ∑ i, Model.wtot w i / Model.wall w * Model.muHat w X i := by
    intro j
    simp only [muHat_addYear, share_profile hv hw, mul_add, sum_add_distrib, ← sum_mul, hsh]
    ring
  rw [Model.tauHat, Model.tauHat, tauHat_eq_contrastVar hJ, tauHat_eq_contrastVar hJ,
    sigRhoHat_addYear hT hu hw hv, contrastVar_shift hW]
  simp only [hm]

omit [DecidableEq J] in
/-- **The noise variance from differences between cohorts does not see it either.** -/
theorem contrastVar_addYear (hT : 2 ≤ Fintype.card T) [Nonempty J] (hu : ∀ t, 0 < u t)
    (hw : ∀ j t, w j t = v j * u t) (hv : ∀ j, 0 < v j) (X : J × T → ℝ) (e : T → ℝ) :
    contrastVar (Model.wtot w) (Matrix.of (Model.sigRhoHat w (addYear X e)))
      = contrastVar (Model.wtot w) (Matrix.of (Model.sigRhoHat w X)) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hw' : ∀ j t, 0 < w j t := fun j t => by rw [hw]; exact mul_pos (hv j) (hu t)
  rw [sigRhoHat_addYear hT hu hw hv, contrastVar_shift
    (sum_pos (fun j _ => Model.wtot_pos hw' j) univ_nonempty).ne']

omit [DecidableEq J] in
/-- **It is the residual variance after removing each year's volume-weighted mean**, with
`(J - 1)(T - 1)` degrees of freedom:
`Σⱼₜ wⱼₜ(Xⱼₜ - μ̂ⱼ - Σᵢ vᵢ(Xᵢₜ - μ̂ᵢ)/V)²/((J - 1)(T - 1))`. -/
theorem contrastVar_eq_centred (hT : 2 ≤ Fintype.card T) [Nonempty J] (hu : ∀ t, 0 < u t)
    (hw : ∀ j t, w j t = v j * u t) (hv : ∀ j, 0 < v j) (X : J × T → ℝ) :
    contrastVar (Model.wtot w) (Matrix.of (Model.sigRhoHat w X))
      = (∑ t, ∑ j, w j t * (X (j, t) - Model.muHat w X j
          - (∑ i, v i * (X (i, t) - Model.muHat w X i)) / ∑ i, v i) ^ 2)
        / (((Fintype.card J : ℝ) - 1) * ((Fintype.card T : ℝ) - 1)) := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have hU : 0 < ∑ t, u t := sum_pos (fun t _ => hu t) univ_nonempty
  have hV : 0 < ∑ j, v j := sum_pos (fun j _ => hv j) univ_nonempty
  have hT1 : (0 : ℝ) < (Fintype.card T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
    linarith
  set r : J → T → ℝ := fun j t => X (j, t) - Model.muHat w X j with hr
  have hS : ∀ i j, Model.sigRhoHat w X i j
      = (∑ t, u t * (r i t * r j t)) / ((∑ t, u t) * ((Fintype.card T : ℝ) - 1)) :=
    sigRhoHat_profile hT hu hw hv X
  have h1 : ∑ j, Model.wtot w j * Model.sigRhoHat w X j j
      = (∑ t, u t * ∑ j, v j * r j t ^ 2) / ((Fintype.card T : ℝ) - 1) := by
    have e : ∀ j, Model.wtot w j * Model.sigRhoHat w X j j
        = (∑ t, u t * (v j * r j t ^ 2)) / ((Fintype.card T : ℝ) - 1) := by
      intro j
      have e1 : ∑ t, u t * (v j * r j t ^ 2) = v j * ∑ t, u t * (r j t * r j t) := by
        rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      rw [hS, wtot_profile hw, e1]
      field_simp
    simp only [e, mul_sum]
    rw [← sum_div, sum_comm]
  have h2 : ∑ i, ∑ j, Model.wtot w i * Model.wtot w j * Model.sigRhoHat w X i j
      = (∑ t, u t) * (∑ t, u t * (∑ j, v j * r j t) ^ 2) / ((Fintype.card T : ℝ) - 1) := by
    have e : ∀ t, (∑ j, v j * r j t) ^ 2 = ∑ i, ∑ j, v i * v j * (r i t * r j t) := by
      intro t; rw [sq, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e2 : ∑ t, u t * (∑ j, v j * r j t) ^ 2
        = ∑ i, ∑ j, v i * v j * ∑ t, u t * (r i t * r j t) := by
      simp only [e, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by ring
    rw [e2, mul_sum, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [hS, wtot_profile hw, wtot_profile hw]
    field_simp
  have h3 : ∑ j, Model.wtot w j = (∑ j, v j) * ∑ t, u t := by
    simp only [wtot_profile hw, sum_mul]
  have h4 : ∀ t, ∑ j, w j t * (r j t - (∑ i, v i * r i t) / ∑ i, v i) ^ 2
      = u t * (∑ j, v j * r j t ^ 2) - u t * (∑ j, v j * r j t) ^ 2 / ∑ j, v j := by
    intro t
    set m := (∑ i, v i * r i t) / ∑ i, v i with hm
    have hmV : ∑ j, v j * r j t = m * ∑ j, v j := by rw [hm, div_mul_cancel₀ _ hV.ne']
    have : ∑ j, w j t * (r j t - m) ^ 2
        = u t * ∑ j, v j * r j t ^ 2 - 2 * m * u t * ∑ j, v j * r j t
          + m ^ 2 * u t * ∑ j, v j := by
      simp only [mul_sum]
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [hw]; ring
    rw [this, hmV]
    field_simp
    ring
  simp only [contrastVar, Matrix.of_apply]
  rw [h1, h2, h3, sum_congr rfl fun t _ => h4 t, sum_sub_distrib, ← sum_div]
  have key : ∀ A B : ℝ, A / ((Fintype.card T : ℝ) - 1)
        - (∑ t, u t) * B / ((Fintype.card T : ℝ) - 1) / ((∑ j, v j) * ∑ t, u t)
      = (A - B / ∑ j, v j) / ((Fintype.card T : ℝ) - 1) := fun A B => by field_simp
  rw [key, div_div, mul_comm ((Fintype.card T : ℝ) - 1)]

omit [DecidableEq J] [DecidableEq T] in
/-- **Bühlmann–Straub gives up**: a year effect that is not the same in every year sends its `τ̂²`
(eq. (13)) to `-∞` as the effect grows, so the truncated `τ̂²` is 0 and every cohort gets the
average. Its `σ̂²` books the effect as noise. -/
theorem tauHatBS_addYear_tendsto (hT : 2 ≤ Fintype.card T) (hJ : 2 ≤ Fintype.card J)
    (hu : ∀ t, 0 < u t) (hw : ∀ j t, w j t = v j * u t) (hv : ∀ j, 0 < v j) (X : J × T → ℝ)
    {e : T → ℝ} (he : ¬ ∃ a, ∀ t, e t = a) :
    Tendsto (fun s : ℝ => Model.tauHatBS w (addYear X fun t => s * e t)) atTop atBot := by
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hw' : ∀ j t, 0 < w j t := fun j t => by rw [hw]; exact mul_pos (hv j) (hu t)
  have hWp : ∀ j, 0 < Model.wtot w j := Model.wtot_pos hw'
  have hW : 0 < Model.wall w := sum_pos (fun j _ => hWp j) univ_nonempty
  have hT1 : (0 : ℝ) < (Fintype.card T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
    linarith
  have hJ1 : (0 : ℝ) < (Fintype.card J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
    linarith
  have hJ0 : (0 : ℝ) < Fintype.card J := by linarith
  set D := Model.wall w - ∑ i, Model.wtot w i ^ 2 / Model.wall w with hD
  have hDpos : 0 < D := by
    have hnt : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hlt : ∀ i, Model.wtot w i < Model.wall w := by
      intro i
      obtain ⟨k, hk⟩ := exists_ne i
      exact single_lt_sum hk (mem_univ i) (mem_univ k) (hWp k) fun l _ _ => (hWp l).le
    rw [hD, ← sum_div, sub_pos, div_lt_iff₀ hW]
    calc ∑ i, Model.wtot w i ^ 2 < ∑ i, Model.wtot w i * Model.wall w :=
          sum_lt_sum_of_nonempty univ_nonempty fun i _ => by
            rw [sq]; exact mul_lt_mul_of_pos_left (hlt i) (hWp i)
      _ = Model.wall w * Model.wall w := by rw [← sum_mul]; rfl
  set d : T → ℝ := fun t => e t - ∑ s, u s / (∑ r, u r) * e s with hd
  -- the squared size of the effect, as Bühlmann–Straub's `σ̂²` books it
  set C := ∑ j, ∑ t, w j t * d t ^ 2 / ((Fintype.card T : ℝ) - 1) with hC
  have hCpos : 0 < C := by
    obtain ⟨t, ht⟩ : ∃ t, d t ≠ 0 := by
      by_contra h
      push Not at h
      exact he ⟨_, fun t => sub_eq_zero.mp (h t)⟩
    refine sum_pos (fun j _ => ?_) univ_nonempty
    refine sum_pos' (fun s _ => ?_) ⟨t, mem_univ t, ?_⟩
    · exact div_nonneg (mul_nonneg (hw' j s).le (sq_nonneg _)) hT1.le
    · exact div_pos (mul_pos (hw' j t) (pow_pos (abs_pos.mpr ht) 2 |>.trans_eq (sq_abs _))) hT1
  have hsh : ∑ i, Model.wtot w i / Model.wall w = 1 := by
    rw [← sum_div]; exact div_self hW.ne'
  have hmu : ∀ (s : ℝ) j, Model.muHat w (addYear X fun t => s * e t) j
      = Model.muHat w X j + s * ∑ t, u t / (∑ r, u r) * e t := by
    intro s j
    rw [muHat_addYear]
    simp only [share_profile hv hw, mul_sum]
    congr 1
    exact sum_congr rfl fun t _ => by ring
  have hb : ∀ (s : ℝ) j, Model.muHat w (addYear X fun t => s * e t) j
        - ∑ i, Model.wtot w i / Model.wall w * Model.muHat w (addYear X fun t => s * e t) i
      = Model.muHat w X j - ∑ i, Model.wtot w i / Model.wall w * Model.muHat w X i := by
    intro s j
    simp only [hmu, mul_add, sum_add_distrib, ← sum_mul, hsh]; ring
  have hsig : ∀ s : ℝ, (s ^ 2 * C / 2) / Fintype.card J - Model.sigHatBS w X
      ≤ Model.sigHatBS w (addYear X fun t => s * e t) := by
    intro s
    rw [Model.sigHatBS, Model.sigHatBS, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hJ0.le
    rw [hC, mul_div_assoc, sum_div, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [sum_div, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun t _ => ?_
    have hr : addYear X (fun t => s * e t) (j, t) - Model.muHat w (addYear X fun t => s * e t) j
        = (X (j, t) - Model.muHat w X j) + s * d t := by
      rw [hmu]; simp only [addYear, hd]; ring
    rw [hr, show s ^ 2 * (w j t * d t ^ 2 / ((Fintype.card T : ℝ) - 1) / 2)
        - w j t * (X (j, t) - Model.muHat w X j) ^ 2 / ((Fintype.card T : ℝ) - 1)
      = w j t * (s ^ 2 * d t ^ 2 / 2 - (X (j, t) - Model.muHat w X j) ^ 2)
        / ((Fintype.card T : ℝ) - 1) by ring]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hw' j t).le) hT1.le
    nlinarith [sq_nonneg (2 * (X (j, t) - Model.muHat w X j) + s * d t)]
  set B := ∑ j, Model.wtot w j * (Model.muHat w X j
    - ∑ i, Model.wtot w i / Model.wall w * Model.muHat w X i) ^ 2 with hB
  have hbound : ∀ s : ℝ, Model.tauHatBS w (addYear X fun t => s * e t)
      ≤ (B + ((Fintype.card J : ℝ) - 1) * Model.sigHatBS w X) / D
        - s ^ 2 * (((Fintype.card J : ℝ) - 1) * C / (2 * Fintype.card J * D)) := by
    intro s
    have h := mul_le_mul_of_nonneg_left (hsig s) hJ1.le
    rw [Model.tauHatBS]
    simp only [hb]
    rw [show s ^ 2 * (((Fintype.card J : ℝ) - 1) * C / (2 * Fintype.card J * D))
      = (((Fintype.card J : ℝ) - 1) * ((s ^ 2 * C / 2) / Fintype.card J)) / D by
        field_simp, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hDpos.le
    linarith
  refine tendsto_atBot_mono hbound ?_
  refine tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp ?_)
  exact (tendsto_pow_atTop two_ne_zero).atTop_mul_const (by positivity)

omit [DecidableEq J] [Fintype T] [DecidableEq T] in
/-- **A multiplicative year effect**: dividing every cohort's figure by the year's index removes any
factor `fₜ` common to all cohorts, so every fit on the relativities is immune to it. -/
theorem div_yearIndex_mul (a : J → ℝ) (X : J × T → ℝ) {f : T → ℝ} (hf : ∀ t, f t ≠ 0) (p : J × T) :
    f p.2 * X p / ∑ k, a k * (f p.2 * X (k, p.2)) = X p / ∑ k, a k * X (k, p.2) := by
  rw [show ∑ k, a k * (f p.2 * X (k, p.2)) = f p.2 * ∑ k, a k * X (k, p.2) by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring, mul_div_mul_left _ _ (hf _)]

end Data

end Credibility.YearShift
