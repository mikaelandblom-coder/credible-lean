import Credibility.Price.DampedTable
import Credibility.Fitting.ConeProjection
import Credibility.Fitting.CrossedSmall
/-!
# What projecting an invalid table does to the rates (Finding 200) [E]

A fitted covariance table `Σ̂` need not be positive semidefinite. `Fitting/ConeProjection` shows that
its projection is closer to the true table. Here: what the *rates* gain or lose.

True moments: levels `Σ`, noise `R = diag r`, `K = Σ + R`. The rates are the BLUPs on `Σ̂ + R`, with a
design `X` whose coefficients are fitted (no columns: known tariff). Loss: `volLoss`, the mean
squared errors summed with weights `1/rⱼ`, i.e. by volume when `rⱼ = σ²/wⱼ`. Raw rates are compared with
projected ones only when `Σ̂ + R ≻ 0`; otherwise the raw rates are not the BLUP of any model.

* `IsPosPart S P`: `P ⪰ 0`, `P - S ⪰ 0`, `P(P - S) = 0`: negative eigenvalues set to zero. It exists
  (`exists_isPosPart`) and is exactly the nearest valid table of `ConeProjection` in the
  Frobenius norm (`isPosPart_iff_proj`), which is what `projectPSD` in the app computes.
* The rates see `Σ̂` only through the *contrast table* `NᵀΣ̂N`, `N` a basis of the contrasts (`XᵀN = 0`)
  scaled by the noise (`NᵀRN = 1`): `volLoss_eq`; such an `N` always exists (`exists_contrastBasis`).
* **Projecting the contrast table never hurts** (`volLoss_le_of_isPosPart`), for any truth, with the
  gain exactly `2 tr(DA) + tr(D(A + 1)D)` (`volLoss_sub_of_isPosPart`), and the projected rates'
  loss is bounded (`volLoss_le_card_add_trace`).
* Known tariff, noise uncorrelated with the same variance everywhere: that is the app's projection
  (`volLoss_le_of_equal`). Equal volumes are not enough if the noise differs, e.g. between coverages.
* **Projecting the whole table can hurt**: with a fitted mean, even for equal noise
  (`lt_volLoss_fitted_mean`); with unequal noise, even for a known tariff (`lt_volLoss_unequal`). One
  cohort can lose when the sum gains (`lt_predMse_one_cohort`).
* The same algebra for a table of the *noise* (`sumMse_contrastFit_le_of_isPosPart`; volumes free),
  **with the average held fixed**. The BLUP's own average has weights that change with the table, and its
  error can rise by more than the rest falls (numerical example in Finding 200).
* A table fitted from the same data, balanced case (`trace_sq_sub_le_of_isPosPart`): for each data set
  the projected rates are nearer to the best rule's.

`Σ̂` is a given table; if it is fitted on data independent of `y`, the statements hold given it, hence on
average over the tables with `Σ̂ + R ≻ 0`. Second moments only.
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {m n q : Type*} [Fintype m] [Fintype n] [Fintype q] [DecidableEq m] [DecidableEq n]
  [DecidableEq q]

/-! ### The positive part of a table is its projection -/

/-- `P` is the positive part of the symmetric table `S`: `P ⪰ 0`, `P - S ⪰ 0` and `P(P - S) = 0`. -/
structure IsPosPart (S P : Matrix m m ℝ) : Prop where
  pos : P.PosSemidef
  neg : (P - S).PosSemidef
  orth : P * (P - S) = 0

omit [Fintype m] [DecidableEq m] in
lemma transpose_eq_of_posSemidef {P : Matrix m m ℝ} (h : P.PosSemidef) : Pᵀ = P := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact h.isHermitian

omit [DecidableEq m] in
lemma IsPosPart.orth' {S P : Matrix m m ℝ} (h : IsPosPart S P) : (P - S) * P = 0 := by
  have := congrArg transpose h.orth
  rwa [transpose_mul, transpose_eq_of_posSemidef h.pos, transpose_eq_of_posSemidef h.neg, transpose_zero] at this

/-- Every symmetric table has a positive part: set its negative eigenvalues to zero. -/
theorem exists_isPosPart {S : Matrix m m ℝ} (hS : S.IsHermitian) : ∃ P, IsPosPart S P := by
  set U : Matrix m m ℝ := (hS.eigenvectorUnitary : Matrix m m ℝ) with hU
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hspec : S = U * diagonal hS.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hS.spectral_theorem
  have hdiff : U * diagonal (fun i => max (hS.eigenvalues i) 0) * Uᴴ - S
      = U * diagonal (fun i => max (hS.eigenvalues i) 0 - hS.eigenvalues i) * Uᴴ := by
    refine (congrArg (_ - ·) hspec).trans ?_
    simp only [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  refine ⟨U * diagonal (fun i => max (hS.eigenvalues i) 0) * Uᴴ, ?_, ?_, ?_⟩
  · exact (PosSemidef.diagonal fun i => le_max_right _ _).mul_mul_conjTranspose_same U
  · rw [hdiff]
    exact (PosSemidef.diagonal fun i => sub_nonneg.2 (le_max_left _ _)).mul_mul_conjTranspose_same U
  · rw [hdiff]
    have : ∀ A B : Matrix m m ℝ, U * A * Uᴴ * (U * B * Uᴴ) = U * (A * B) * Uᴴ := fun A B => by
      rw [show U * A * Uᴴ * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ by simp only [Matrix.mul_assoc],
        hUU, Matrix.mul_one, Matrix.mul_assoc U A B]
    rw [this, diagonal_mul_diagonal]
    have h0 : (fun i => max (hS.eigenvalues i) 0 * (max (hS.eigenvalues i) 0 - hS.eigenvalues i))
        = 0 := by
      funext i
      rcases le_total (hS.eigenvalues i) 0 with h | h <;> simp [h]
    rw [h0]; simp

/-- A table as the vector of its entries. -/
def entries (A : Matrix m m ℝ) : m × m → ℝ := fun p => A p.1 p.2

/-- The table with given entries (linear). -/
def ofEntries : (m × m → ℝ) →ₗ[ℝ] Matrix m m ℝ where
  toFun v := of fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq m] in
lemma hsq_entries [DecidableEq (m × m)] (A : Matrix m m ℝ) :
    ConeProjection.hsq 1 (entries A) = (Aᵀ * A).trace := by
  simp only [ConeProjection.hsq, one_mulVec, dotProduct, entries, trace, diag_apply,
    Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
  exact sum_comm

omit [DecidableEq m] in
/-- The positive part is a nearest valid table in the Frobenius norm. -/
theorem IsPosPart.hsq_le [DecidableEq (m × m)] {S P Y : Matrix m m ℝ} (h : IsPosPart S P)
    (hY : Y.PosSemidef) :
    ConeProjection.hsq 1 (entries P - entries S) ≤ ConeProjection.hsq 1 (entries Y - entries S) := by
  classical
  have e : ∀ A B : Matrix m m ℝ, entries A - entries B = entries (A - B) := fun _ _ => rfl
  rw [e, e, hsq_entries, hsq_entries]
  have h1 : Y - S = (Y - P) + (P - S) := by abel
  have h2 : 0 ≤ (Y * (P - S)).trace := CrossedSmall.trace_mul_nonneg hY h.neg
  have h3 : 0 ≤ ((Y - P)ᵀ * (Y - P)).trace := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self (Y - P)).trace_nonneg
  have h4 : ((Y - S)ᵀ * (Y - S)).trace = ((Y - P)ᵀ * (Y - P)).trace + 2 * (Y * (P - S)).trace
      + ((P - S)ᵀ * (P - S)).trace := by
    have t1 : ((P - S) * Y).trace = (Y * (P - S)).trace := trace_mul_comm _ _
    rw [h1, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, transpose_eq_of_posSemidef h.neg,
      transpose_sub, transpose_eq_of_posSemidef hY, transpose_eq_of_posSemidef h.pos, Matrix.sub_mul Y P (P - S), h.orth,
      Matrix.mul_sub (P - S) Y P, h.orth']
    simp only [trace_add, trace_sub, trace_zero, t1]
    ring
  linarith

/-- **Setting the negative eigenvalues to zero is the projection of `ConeProjection`** onto the valid
tables, in the Frobenius norm. -/
theorem isPosPart_iff_proj {S P : Matrix m m ℝ} (hS : S.IsHermitian) :
    IsPosPart S P ↔ entries P ∈ {v : m × m → ℝ | ∀ _ : Unit, (ofEntries v).PosSemidef} ∧
      ∀ y ∈ {v : m × m → ℝ | ∀ _ : Unit, (ofEntries v).PosSemidef},
        ConeProjection.hsq 1 (entries P - entries S) ≤ ConeProjection.hsq 1 (y - entries S) := by
  have fwd : ∀ {P}, IsPosPart S P →
      entries P ∈ {v : m × m → ℝ | ∀ _ : Unit, (ofEntries v).PosSemidef} ∧
      ∀ y ∈ {v : m × m → ℝ | ∀ _ : Unit, (ofEntries v).PosSemidef},
        ConeProjection.hsq 1 (entries P - entries S) ≤ ConeProjection.hsq 1 (y - entries S) :=
    fun {P} h => ⟨fun _ => h.pos, fun y hy => h.hsq_le (Y := ofEntries y) (hy ())⟩
  refine ⟨fwd, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨P', hP'⟩ := exists_isPosPart hS
  have hc := ConeProjection.convex_setOf_posSemidef (κ := Unit) fun _ => ofEntries (m := m)
  have := ConeProjection.hsq_proj_unique PosDef.one hc h1 (fwd hP').1 h2 (fwd hP').2
  have e : P = P' := by ext i j; exact congrFun this (i, j)
  rwa [e]

omit [DecidableEq m] in
lemma IsPosPart.smul {S P : Matrix m m ℝ} (h : IsPosPart S P) {c : ℝ} (hc : 0 ≤ c) :
    IsPosPart (c • S) (c • P) := by
  refine ⟨h.pos.smul hc, ?_, ?_⟩
  · rw [← smul_sub]; exact h.neg.smul hc
  · rw [← smul_sub, Matrix.smul_mul, Matrix.mul_smul, h.orth, smul_zero, smul_zero]

omit [DecidableEq m] [DecidableEq n] in
/-- If the removed part respects the contrasts (`NNᵀ` commutes with it), projecting the whole table
projects the contrast table. -/
lemma IsPosPart.contrast {S P : Matrix n n ℝ} (h : IsPosPart S P) (N : Matrix n m ℝ)
    (hN : N * Nᵀ * (P - S) = (P - S) * (N * Nᵀ)) : IsPosPart (Nᵀ * S * N) (Nᵀ * P * N) := by
  have e : Nᵀ * P * N - Nᵀ * S * N = Nᵀ * (P - S) * N := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  refine ⟨?_, ?_, ?_⟩
  · simpa [conjTranspose_eq_transpose_of_trivial] using h.pos.conjTranspose_mul_mul_same N
  · rw [e]
    simpa [conjTranspose_eq_transpose_of_trivial] using h.neg.conjTranspose_mul_mul_same N
  · rw [e, show Nᵀ * P * N * (Nᵀ * (P - S) * N) = Nᵀ * P * (N * Nᵀ * (P - S)) * N by
        simp only [Matrix.mul_assoc], hN,
      show Nᵀ * P * ((P - S) * (N * Nᵀ)) * N = Nᵀ * (P * (P - S)) * (N * Nᵀ) * N by
        simp only [Matrix.mul_assoc], h.orth]
    simp

/-! ### The algebra: what clipping changes in the inverse -/

section Algebra

variable {S P : Matrix m m ℝ} {t : ℝ}

/-- What the projection takes away from the inverse: `D = (S + t)⁻¹ - (P + t)⁻¹`. -/
noncomputable def clipGain (S P : Matrix m m ℝ) (t : ℝ) : Matrix m m ℝ :=
  (S + t • 1)⁻¹ - (P + t • 1)⁻¹

lemma IsPosPart.posDef_add (h : IsPosPart S P) (ht : 0 < t) : (P + t • 1).PosDef :=
  PosDef.posSemidef_add h.pos (PosDef.one.smul ht)

/-- `(P + t)⁻¹(P - S) = t⁻¹(P - S)`. -/
lemma IsPosPart.inv_mul_neg (h : IsPosPart S P) (ht : 0 < t) :
    (P + t • 1)⁻¹ * (P - S) = t⁻¹ • (P - S) := by
  have hu := isUnit_iff_ne_zero.2 (h.posDef_add ht).det_pos.ne'
  have : (P + t • 1) * (t⁻¹ • (P - S)) = P - S := by
    rw [Matrix.add_mul, Matrix.mul_smul, h.orth, smul_zero, zero_add, Matrix.smul_mul,
      Matrix.one_mul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  conv_lhs => rw [← this]
  rw [nonsing_inv_mul_cancel_left _ _ hu]

lemma IsPosPart.clipGain_eq (h : IsPosPart S P) (ht : 0 < t) (hS : (S + t • 1).PosDef) :
    clipGain S P t = t⁻¹ • ((P - S) * (S + t • 1)⁻¹) := by
  have hu := isUnit_iff_ne_zero.2 (h.posDef_add ht).det_pos.ne'
  have hv := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  rw [← Matrix.smul_mul, ← h.inv_mul_neg ht, show P - S = (P + t • 1) - (S + t • 1) by abel,
    Matrix.mul_sub, nonsing_inv_mul _ hu, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_nonsing_inv_cancel_right _ _ hv, clipGain]

/-- `(P + t)⁻¹D = t⁻¹D`: the gain lives where the projected table is zero. -/
lemma IsPosPart.inv_mul_clipGain (h : IsPosPart S P) (ht : 0 < t) (hS : (S + t • 1).PosDef) :
    (P + t • 1)⁻¹ * clipGain S P t = t⁻¹ • clipGain S P t := by
  rw [h.clipGain_eq ht hS, Matrix.mul_smul, ← Matrix.mul_assoc, h.inv_mul_neg ht, Matrix.smul_mul]

lemma IsPosPart.clipGain_mul (h : IsPosPart S P) (ht : 0 < t) (hS : (S + t • 1).PosDef) :
    clipGain S P t * (S + t • 1) = t⁻¹ • (P - S) := by
  rw [h.clipGain_eq ht hS, Matrix.smul_mul,
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hS.det_pos.ne')]

lemma IsPosPart.clipGain_transpose (h : IsPosPart S P) (ht : 0 < t) (hS : (S + t • 1).PosDef) :
    (clipGain S P t)ᵀ = clipGain S P t := by
  rw [clipGain, transpose_sub, transpose_nonsing_inv, transpose_nonsing_inv,
    transpose_eq_of_posSemidef hS.posSemidef, transpose_eq_of_posSemidef (h.posDef_add ht).posSemidef]

/-- `D = D(S + t)D + t⁻²(P - S)`, so `D ⪰ 0`. -/
theorem IsPosPart.clipGain_posSemidef (h : IsPosPart S P) (ht : 0 < t) (hS : (S + t • 1).PosDef) :
    (clipGain S P t).PosSemidef := by
  have hT := h.clipGain_transpose ht hS
  have hv := isUnit_iff_ne_zero.2 hS.det_pos.ne'
  have hQS : (P - S) * S = -((P - S) * (P - S)) := by
    have := h.orth'
    rw [Matrix.mul_sub, this, zero_sub, neg_neg]
  have hQG : (P - S) * (P - S) * (S + t • 1)⁻¹ = t • ((P - S) * (S + t • 1)⁻¹) - (P - S) := by
    have : (P - S) * (P - S) = t • (P - S) - (P - S) * (S + t • 1) := by
      rw [Matrix.mul_add, hQS, Matrix.mul_smul, Matrix.mul_one]; abel
    rw [this, Matrix.sub_mul, Matrix.mul_nonsing_inv_cancel_right _ _ hv, Matrix.smul_mul]
  have key : clipGain S P t = clipGain S P t * (S + t • 1) * (clipGain S P t)ᵀ
      + (t⁻¹ * t⁻¹) • (P - S) := by
    rw [hT, h.clipGain_mul ht hS]
    conv_rhs => rw [h.clipGain_eq ht hS]
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hQG, h.clipGain_eq ht hS]
    simp only [smul_sub, smul_smul]
    rw [show t⁻¹ * (t⁻¹ * t) = t⁻¹ by field_simp]
    abel
  rw [key]
  refine PosSemidef.add ?_ (h.neg.smul (by positivity))
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hS.posSemidef.mul_mul_conjTranspose_same (clipGain S P t)

/-- **The exact gain.** With `G(T) = (T + t)⁻¹`, true contrast moments `A` (the other source) and
`K = A + s`: `t² tr(GKG) - 2ts tr G` falls by `2t tr(DA) + t² tr(DKD)` when `S` is replaced by its
positive part. -/
theorem IsPosPart.quad_sub (h : IsPosPart S P) (ht : 0 < t) (hS : (S + t • 1).PosDef)
    (A : Matrix m m ℝ) (s : ℝ) :
    (t ^ 2 * ((S + t • 1)⁻¹ * (A + s • 1) * (S + t • 1)⁻¹).trace - 2 * t * s * ((S + t • 1)⁻¹).trace)
      - (t ^ 2 * ((P + t • 1)⁻¹ * (A + s • 1) * (P + t • 1)⁻¹).trace
          - 2 * t * s * ((P + t • 1)⁻¹).trace)
      = 2 * t * (clipGain S P t * A).trace
        + t ^ 2 * (clipGain S P t * (A + s • 1) * clipGain S P t).trace := by
  set D := clipGain S P t with hD
  set G := (P + t • 1)⁻¹ with hG
  have hGs : Gᵀ = G := by
    rw [hG, transpose_nonsing_inv, transpose_eq_of_posSemidef (h.posDef_add ht).posSemidef]
  have hDs : Dᵀ = D := h.clipGain_transpose ht hS
  have e : (S + t • 1)⁻¹ = G + D := by rw [hD, clipGain, ← hG]; abel
  have hGD : G * D = t⁻¹ • D := h.inv_mul_clipGain ht hS
  have hDG : D * G = t⁻¹ • D := by
    have := congrArg transpose hGD
    rwa [transpose_mul, hGs, hDs, transpose_smul, hDs] at this
  have c1 : (G * (A + s • 1) * D).trace = t⁻¹ * ((D * A).trace + s * D.trace) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hDG, Matrix.smul_mul, trace_smul, Matrix.mul_add,
      trace_add, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, smul_eq_mul]
  have c2 : (D * (A + s • 1) * G).trace = t⁻¹ * ((D * A).trace + s * D.trace) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hGD, Matrix.smul_mul, trace_smul, Matrix.mul_add,
      trace_add, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul, smul_eq_mul]
  rw [e]
  generalize A + s • (1 : Matrix m m ℝ) = K at c1 c2 ⊢
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, c1, c2]
  field_simp
  ring

/-- The gain is nonnegative. -/
theorem IsPosPart.quad_le (h : IsPosPart S P) (ht : 0 < t) (hS : (S + t • 1).PosDef)
    {A : Matrix m m ℝ} (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    t ^ 2 * ((P + t • 1)⁻¹ * (A + s • 1) * (P + t • 1)⁻¹).trace - 2 * t * s * ((P + t • 1)⁻¹).trace
      ≤ t ^ 2 * ((S + t • 1)⁻¹ * (A + s • 1) * (S + t • 1)⁻¹).trace
        - 2 * t * s * ((S + t • 1)⁻¹).trace := by
  have hD := h.clipGain_posSemidef ht hS
  have h1 := CrossedSmall.trace_mul_nonneg hD hA
  have hK : (A + s • 1).PosSemidef := hA.add (PosSemidef.one.smul hs)
  have h2 : 0 ≤ (clipGain S P t * (A + s • 1) * clipGain S P t).trace := by
    have := (hK.mul_mul_conjTranspose_same (clipGain S P t)).trace_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_eq_of_posSemidef hD] at this
  have := h.quad_sub ht hS A s
  have : 0 ≤ 2 * t * (clipGain S P t * A).trace
      + t ^ 2 * (clipGain S P t * (A + s • 1) * clipGain S P t).trace := by positivity
  linarith

/-- **A table fitted from the same data, balanced case.** The data have the square `M = c(S + 1)`, i.e.
the table is `S = M/c - 1`. For each data set the rates on the positive part are nearer to those of any
rule `C ⪰ 0` (the best rule, `C = A(A + 1)⁻¹`) than the rates on `S`; the gain is
`c tr((P - S)D) + 2c tr((P - S)C)`. -/
theorem trace_sq_sub_of_isPosPart (h : IsPosPart S P) (hS : (S + (1 : ℝ) • 1).PosDef)
    {C : Matrix m m ℝ} (hC : Cᵀ = C) (c : ℝ) :
    ((1 - (S + (1 : ℝ) • 1)⁻¹ - C) * (c • (S + (1 : ℝ) • 1)) * (1 - (S + (1 : ℝ) • 1)⁻¹ - C)ᵀ).trace
      - ((1 - (P + (1 : ℝ) • 1)⁻¹ - C) * (c • (S + (1 : ℝ) • 1))
          * (1 - (P + (1 : ℝ) • 1)⁻¹ - C)ᵀ).trace
      = c * ((P - S) * clipGain S P 1).trace + 2 * c * ((P - S) * C).trace := by
  set D := clipGain S P 1 with hD
  set G := (P + (1 : ℝ) • 1)⁻¹ with hG
  set M := S + (1 : ℝ) • 1 with hM
  have hMs : Mᵀ = M := transpose_eq_of_posSemidef hS.posSemidef
  have hGs : Gᵀ = G := by
    rw [hG, transpose_nonsing_inv, transpose_eq_of_posSemidef (h.posDef_add one_pos).posSemidef]
  have hDs : Dᵀ = D := h.clipGain_transpose one_pos hS
  have hDM : D * M = P - S := by
    have := h.clipGain_mul one_pos hS
    rwa [inv_one, one_smul (M := ℝ) (P - S)] at this
  have hQG : (P - S) * G = P - S := by
    have := congrArg transpose (h.inv_mul_neg (t := 1) one_pos)
    rwa [transpose_mul, ← hG, hGs, transpose_eq_of_posSemidef h.neg, inv_one, one_smul, transpose_eq_of_posSemidef h.neg]
      at this
  set B := 1 - G - C with hB
  have hBs : Bᵀ = B := by rw [hB, transpose_sub, transpose_sub, transpose_one, hGs, hC]
  have e : 1 - M⁻¹ - C = B - D := by rw [hB, hD, clipGain, ← hG]; abel
  have hQB : (P - S) * B = -((P - S) * C) := by
    rw [hB, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, hQG]; abel
  have x1 : (D * M * B).trace = -((P - S) * C).trace := by rw [hDM, hQB, trace_neg]
  have x2 : (B * M * D).trace = -((P - S) * C).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, hDs, hMs, hBs, ← Matrix.mul_assoc, x1]
  have x3 : (D * M * D).trace = ((P - S) * D).trace := by rw [hDM]
  rw [e, transpose_sub, hDs, hBs]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, trace_sub,
    trace_smul, x1, x2, x3, smul_eq_mul]
  ring

theorem trace_sq_sub_le_of_isPosPart (h : IsPosPart S P) (hS : (S + (1 : ℝ) • 1).PosDef)
    {C : Matrix m m ℝ} (hC : C.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((1 - (P + (1 : ℝ) • 1)⁻¹ - C) * (c • (S + (1 : ℝ) • 1))
          * (1 - (P + (1 : ℝ) • 1)⁻¹ - C)ᵀ).trace
      ≤ ((1 - (S + (1 : ℝ) • 1)⁻¹ - C) * (c • (S + (1 : ℝ) • 1))
          * (1 - (S + (1 : ℝ) • 1)⁻¹ - C)ᵀ).trace := by
  have h1 := CrossedSmall.trace_mul_nonneg h.neg (h.clipGain_posSemidef one_pos hS)
  have h2 := CrossedSmall.trace_mul_nonneg h.neg hC
  have h3 := trace_sq_sub_of_isPosPart h hS (transpose_eq_of_posSemidef hC) c
  have : 0 ≤ c * ((P - S) * clipGain S P 1).trace + 2 * c * ((P - S) * C).trace := by positivity
  linarith

end Algebra

/-! ### The rates see only the contrast table -/

/-- `N` is a basis of the contrasts of the design `X`, scaled by the noise `R`: `XᵀN = 0`,
`NᵀRN = 1`, and every `c` with `Xᵀc = 0` is some `Na`. -/
structure IsContrastBasis (X : Matrix n q ℝ) (R : Matrix n n ℝ) (N : Matrix n m ℝ) : Prop where
  design : Xᵀ * N = 0
  noise : Nᵀ * R * N = 1
  span : ∀ c : n → ℝ, Xᵀ *ᵥ c = 0 → ∃ a : m → ℝ, c = N *ᵥ a

/-- `residK K X = N(NᵀKN)⁻¹Nᵀ`. -/
theorem residK_eq_contrast {K R : Matrix n n ℝ} {X : Matrix n q ℝ} {N : Matrix n m ℝ}
    (hK : K.PosDef) (hX : Function.Injective X.mulVec) (hN : IsContrastBasis X R N)
    (hW : (Nᵀ * K * N).PosDef) : residK K X = N * (Nᵀ * K * N)⁻¹ * Nᵀ := by
  have hNX : Nᵀ * X = 0 := by
    have := congrArg transpose hN.design
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  have key : ∀ y, residK K X *ᵥ y = (N * (Nᵀ * K * N)⁻¹ * Nᵀ) *ᵥ y := fun y => by
    obtain ⟨a, ha⟩ := hN.span _ (transpose_mulVec_residK hK hX y)
    have h1 : (Nᵀ * K * N) *ᵥ a = Nᵀ *ᵥ y := by
      rw [← mulVec_mulVec, ← ha, ← mulVec_mulVec, mulVec_residK hK, mulVec_sub,
        mulVec_mulVec _ Nᵀ X, hNX, zero_mulVec, sub_zero]
    have h2 : a = (Nᵀ * K * N)⁻¹ *ᵥ (Nᵀ *ᵥ y) := by
      rw [← h1, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hW.det_pos.ne'), one_mulVec]
    rw [ha, h2, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  exact Matrix.ext_of_mulVec_single fun j => key _

/-- The volume-weighted mean squared error of the rates on the table `T`: `Σⱼ rⱼ⁻¹ MSE(rate j)`, the
rates being the BLUPs on `T + diag r` where the truth is `S + diag r`. -/
noncomputable def volLoss (S : Matrix n n ℝ) (r : n → ℝ) (X : Matrix n q ℝ) (T : Matrix n n ℝ) : ℝ :=
  ∑ j, (r j)⁻¹ * predMse (S + diagonal r) (S *ᵥ Pi.single j 1) (S j j)
    (blup (T + diagonal r) X (T *ᵥ Pi.single j 1) (Xᵀ *ᵥ Pi.single j 1))

/-- **The loss of the rates is a function of the contrast table `NᵀTN` alone.** -/
theorem volLoss_eq {S T : Matrix n n ℝ} {r : n → ℝ} (hr : ∀ j, 0 < r j) (hS : S.IsHermitian)
    {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec) (hT : (T + diagonal r).PosDef)
    {N : Matrix n m ℝ} (hN : IsContrastBasis X (diagonal r) N)
    (hW : (Nᵀ * T * N + 1).PosDef) :
    volLoss S r X T = Fintype.card n - 2 * ((Nᵀ * T * N + 1)⁻¹).trace
      + ((Nᵀ * T * N + 1)⁻¹ * (Nᵀ * S * N + 1) * (Nᵀ * T * N + 1)⁻¹).trace := by
  have e1 : ∀ B : Matrix n n ℝ, Nᵀ * (B + diagonal r) * N = Nᵀ * B * N + 1 := fun B => by
    rw [Matrix.mul_add, Matrix.add_mul, hN.noise]
  set G := (Nᵀ * T * N + 1)⁻¹ with hG
  set R := residK (T + diagonal r) X with hR
  have hRe : R = N * G * Nᵀ := by
    rw [hR, residK_eq_contrast hT hX hN (by rw [e1]; exact hW), e1]
  have hRs : Rᵀ = R := residK_transpose (transpose_eq_of_posSemidef hT.posSemidef) X
  have hd : (diagonal r).IsHermitian := isHermitian_diagonal _
  have term : ∀ j, (r j)⁻¹ * predMse (S + diagonal r) (S *ᵥ Pi.single j 1) (S j j)
      (blup (T + diagonal r) X (T *ᵥ Pi.single j 1) (Xᵀ *ᵥ Pi.single j 1))
      = 1 - 2 * (diagonal r * R) j j + (diagonal r * (R * (S + diagonal r) * R)) j j := fun j => by
    have h1 : T *ᵥ Pi.single j 1
        = (T + diagonal r) *ᵥ Pi.single j 1 - (diagonal r) *ᵥ Pi.single j 1 := by
      rw [add_mulVec, add_sub_cancel_right]
    have h2 : S j j = Pi.single j 1 ⬝ᵥ (S *ᵥ Pi.single j 1) := by simp
    have h3 : (diagonal r) *ᵥ Pi.single j 1 = r j • Pi.single j 1 := by
      ext i
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    have h4 : (R * (S + diagonal r) * R) j j
        = (R *ᵥ Pi.single j 1) ⬝ᵥ ((S + diagonal r) *ᵥ (R *ᵥ Pi.single j 1)) := by
      rw [mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc, Matrix.mul_apply]
      refine sum_congr rfl fun i _ => ?_
      have : R j i = R i j := congrFun₂ hRs i j
      simp [this, col_apply]
    have h5 : Pi.single j 1 ⬝ᵥ (R *ᵥ Pi.single j 1) = R j j := by simp
    rw [h1, blup_eq_own_sub hT hX, h2, predMse_own_sub hS hd, h3, ← hR, mulVec_smul, predMse,
      diagonal_mul, diagonal_mul, h4]
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (R *ᵥ Pi.single j 1) (Pi.single j 1), h5]
    have : Pi.single j (1 : ℝ) ⬝ᵥ Pi.single j 1 = (1 : ℝ) := by simp
    rw [this]
    have := (hr j).ne'
    field_simp
    ring
  rw [volLoss, sum_congr rfl fun j _ => term j, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have t1 : ∑ j, (diagonal r * R) j j = G.trace := by
    change (diagonal r * R).trace = _
    rw [hRe, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hN.noise,
      Matrix.one_mul]
  have t2 : ∑ j, (diagonal r * (R * (S + diagonal r) * R)) j j
      = (G * (Nᵀ * S * N + 1) * G).trace := by
    change (diagonal r * (R * (S + diagonal r) * R)).trace = _
    rw [hRe, ← e1 S, show diagonal r * (N * G * Nᵀ * (S + diagonal r) * (N * G * Nᵀ))
        = (diagonal r * N * G * (Nᵀ * (S + diagonal r) * N) * G) * Nᵀ by
          simp only [Matrix.mul_assoc], trace_mul_comm,
      show Nᵀ * (diagonal r * N * G * (Nᵀ * (S + diagonal r) * N) * G)
        = (Nᵀ * diagonal r * N) * (G * (Nᵀ * (S + diagonal r) * N) * G) by
          simp only [Matrix.mul_assoc], hN.noise, Matrix.one_mul]
  rw [t1, t2]
  simp

omit [Fintype q] [DecidableEq q] in
/-- A contrast basis exists for every design and all positive noise variances. -/
theorem exists_contrastBasis (X : Matrix n q ℝ) {r : n → ℝ} (hr : ∀ j, 0 < r j) :
    ∃ (k : ℕ) (N : Matrix n (Fin k) ℝ), IsContrastBasis X (diagonal r) N := by
  classical
  set d : n → ℝ := fun j => (√(r j))⁻¹ with hd
  have hdr : ∀ j, d j * r j * d j = 1 := fun j => by
    have h0 := Real.sqrt_pos.2 (hr j)
    change (√(r j))⁻¹ * r j * (√(r j))⁻¹ = 1
    nth_rewrite 2 [← Real.mul_self_sqrt (hr j).le]
    rw [inv_mul_cancel_left₀ h0.ne', mul_inv_cancel₀ h0.ne']
  have hd0 : ∀ j, d j ≠ 0 := fun j => inv_ne_zero (Real.sqrt_pos.2 (hr j)).ne'
  set W : Submodule ℝ (EuclideanSpace ℝ n) :=
    LinearMap.ker ((Matrix.mulVecLin (Xᵀ * diagonal d)).comp
      (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap) with hW
  set b := stdOrthonormalBasis ℝ W
  set M : Matrix n (Fin (Module.finrank ℝ W)) ℝ := of fun i k => (b k : EuclideanSpace ℝ n) i with hM
  have hMM : Mᵀ * M = 1 := by
    ext k l
    have := b.inner_eq_ite k l
    rw [Submodule.coe_inner, PiLp.inner_apply] at this
    simp only [Matrix.mul_apply, transpose_apply, hM, of_apply, Matrix.one_apply]
    rw [← this]
    exact sum_congr rfl fun i _ => (mul_comm _ _).trans rfl
  refine ⟨_, diagonal d * M, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]
    ext i k
    exact congrFun (LinearMap.mem_ker.1 (b k).2) i
  · rw [transpose_mul, diagonal_transpose,
      show Mᵀ * diagonal d * diagonal r * (diagonal d * M)
        = Mᵀ * (diagonal d * diagonal r * diagonal d) * M by simp only [Matrix.mul_assoc],
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [hdr, diagonal_one, Matrix.mul_one, hMM]
  · intro c hc
    set w : EuclideanSpace ℝ n := WithLp.toLp 2 fun i => (d i)⁻¹ * c i with hw
    have hdc : diagonal d *ᵥ (fun i => (d i)⁻¹ * c i) = c := by
      ext i; rw [mulVec_diagonal, mul_inv_cancel_left₀ (hd0 i)]
    have hwW : w ∈ W := by
      rw [hW, LinearMap.mem_ker]
      change (Xᵀ * diagonal d) *ᵥ (fun i => (d i)⁻¹ * c i) = 0
      rw [← mulVec_mulVec, hdc, hc]
    refine ⟨fun k => b.repr ⟨w, hwW⟩ k, ?_⟩
    have h := congrArg (Subtype.val) (b.sum_repr ⟨w, hwW⟩)
    have h' : M *ᵥ (fun k => b.repr ⟨w, hwW⟩ k) = fun i => (d i)⁻¹ * c i := by
      ext i
      have := congrFun (congrArg WithLp.ofLp h) i
      simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [show (d i)⁻¹ * c i = w.ofLp i from rfl, ← this]
      simp only [mulVec, dotProduct, hM, of_apply]
      exact sum_congr rfl fun k _ => mul_comm _ _
    rw [← mulVec_mulVec, h', hdc]

/-! ### Projecting the contrast table -/

section Rates

variable {S T T' : Matrix n n ℝ} {r : n → ℝ} {X : Matrix n q ℝ} {N : Matrix n m ℝ}

omit [Fintype q] [DecidableEq q] in
lemma posDef_contrast (hN : IsContrastBasis X (diagonal r) N) (hT : (T + diagonal r).PosDef) :
    (Nᵀ * T * N + 1).PosDef := by
  have hinj : Function.Injective N.mulVec := fun a b h => by
    have := congrArg (fun v => (Nᵀ * diagonal r) *ᵥ v) h
    simpa [mulVec_mulVec, hN.noise] using this
  have := hT.conjTranspose_mul_mul_same hinj
  rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.add_mul, hN.noise] at this

/-- **The exact gain in the rates**: `A = NᵀΣN` the true contrast table, `D` the gain in the
inverse; `volLoss(T) - volLoss(T') = 2 tr(DA) + tr(D(A + 1)D)` when the contrast table of `T'` is the
positive part of that of `T`. -/
theorem volLoss_sub_of_isPosPart (hr : ∀ j, 0 < r j) (hS : S.IsHermitian)
    (hX : Function.Injective X.mulVec) (hN : IsContrastBasis X (diagonal r) N)
    (hT : (T + diagonal r).PosDef) (hT' : (T' + diagonal r).PosDef)
    (h : IsPosPart (Nᵀ * T * N) (Nᵀ * T' * N)) :
    volLoss S r X T - volLoss S r X T'
      = 2 * (clipGain (Nᵀ * T * N) (Nᵀ * T' * N) 1 * (Nᵀ * S * N)).trace
        + (clipGain (Nᵀ * T * N) (Nᵀ * T' * N) 1 * (Nᵀ * S * N + 1)
            * clipGain (Nᵀ * T * N) (Nᵀ * T' * N) 1).trace := by
  have hW := posDef_contrast hN hT
  have := h.quad_sub one_pos (by simpa using hW) (Nᵀ * S * N) 1
  simp only [one_smul, one_pow, one_mul, mul_one] at this
  rw [volLoss_eq hr hS hX hT hN hW, volLoss_eq hr hS hX hT' hN (posDef_contrast hN hT')]
  linarith

/-- **Projecting the contrast table never hurts the rates**: any design, any volumes, any true table
`Σ ⪰ 0`, any fitted table with `Σ̂ + R ≻ 0`. -/
theorem volLoss_le_of_isPosPart (hr : ∀ j, 0 < r j) (hS : S.PosSemidef)
    (hX : Function.Injective X.mulVec) (hN : IsContrastBasis X (diagonal r) N)
    (hT : (T + diagonal r).PosDef) (hT' : (T' + diagonal r).PosDef)
    (h : IsPosPart (Nᵀ * T * N) (Nᵀ * T' * N)) : volLoss S r X T' ≤ volLoss S r X T := by
  have hA : (Nᵀ * S * N).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same N
  have := h.quad_le one_pos (by simpa using posDef_contrast hN hT) hA zero_le_one
  simp only [one_smul, one_pow, one_mul, mul_one] at this
  rw [volLoss_eq hr hS.isHermitian hX hT hN (posDef_contrast hN hT),
    volLoss_eq hr hS.isHermitian hX hT' hN (posDef_contrast hN hT')]
  linarith

/-- **A valid table bounds the loss, however wrong it is**: at most the loss of own experience (the
number of cohorts) plus the true contrast variance `tr(NᵀΣN)`. -/
theorem volLoss_le_card_add_trace (hr : ∀ j, 0 < r j) (hS : S.PosSemidef)
    (hX : Function.Injective X.mulVec) (hN : IsContrastBasis X (diagonal r) N)
    (hT : (T + diagonal r).PosDef) (h : (Nᵀ * T * N).PosSemidef) :
    volLoss S r X T ≤ Fintype.card n + (Nᵀ * S * N).trace := by
  have hA : (Nᵀ * S * N).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same N
  have hW := posDef_contrast hN hT
  rw [volLoss_eq hr hS.isHermitian hX hT hN hW]
  set P := Nᵀ * T * N
  set A := Nᵀ * S * N
  set G := (P + 1)⁻¹ with hG
  have hu := isUnit_iff_ne_zero.2 hW.det_pos.ne'
  have hGP : G.PosSemidef := hW.inv.posSemidef
  have hGs := transpose_eq_of_posSemidef hGP
  have c1 : G * (P + 1) = 1 := nonsing_inv_mul _ hu
  have c2 : (P + 1) * G = 1 := mul_nonsing_inv _ hu
  have e1 : G - G * G = G * P * G := by
    have : G * P = 1 - G := by rw [← c1, Matrix.mul_add, Matrix.mul_one]; abel
    rw [this, Matrix.sub_mul, Matrix.one_mul]
  have p1 : (G - G * G).PosSemidef := by
    have := h.mul_mul_conjTranspose_same G
    rwa [conjTranspose_eq_transpose_of_trivial, hGs, ← e1] at this
  have p2 : (1 - G * G).PosSemidef := by
    have e2 : 1 - G * G = G * (P * P + (2 : ℝ) • P) * G := by
      have : P * P + (2 : ℝ) • P = (P + 1) * (P + 1) - 1 := by
        rw [Matrix.add_mul, Matrix.mul_add, two_smul]; simp; abel
      rw [this, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, c1, Matrix.one_mul, c2,
        Matrix.mul_one]
    have hPP : (P * P).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self P
      rwa [conjTranspose_eq_transpose_of_trivial, transpose_eq_of_posSemidef h] at this
    have := (hPP.add (h.smul (by norm_num : (0 : ℝ) ≤ 2))).mul_mul_conjTranspose_same G
    rwa [conjTranspose_eq_transpose_of_trivial, hGs, ← e2] at this
  have i1 : (G * (A + 1) * G).trace = (A * (G * G)).trace + (G * G).trace := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, trace_add, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc]
  have i2 := CrossedSmall.trace_mul_nonneg hA p2
  have i3 := p1.trace_nonneg
  have i4 := hGP.trace_nonneg
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub] at i2
  rw [trace_sub] at i3
  rw [i1]
  linarith

/-- **The app's projection, known tariff, equal and uncorrelated noise**: setting the negative eigenvalues of the
whole table to zero never hurts the sum of the mean squared errors. -/
theorem volLoss_le_of_equal {c : ℝ} (hc : 0 < c) (hS : S.PosSemidef)
    (hT : (T + diagonal fun _ => c).PosDef) (h : IsPosPart T T') :
    volLoss S (fun _ => c) (0 : Matrix n Empty ℝ) T'
      ≤ volLoss S (fun _ => c) (0 : Matrix n Empty ℝ) T := by
  have hs := Real.mul_self_sqrt hc.le
  have hs0 := Real.sqrt_pos.2 hc
  have hN : IsContrastBasis (0 : Matrix n Empty ℝ) (diagonal fun _ => c)
      ((√c)⁻¹ • (1 : Matrix n n ℝ)) := by
    refine ⟨by simp, ?_, fun x _ => ⟨√c • x, ?_⟩⟩
    · rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul, ← smul_one_eq_diagonal, smul_smul]
      nth_rewrite 3 [← hs]
      rw [show (√c)⁻¹ * (√c)⁻¹ * (√c * √c) = 1 by field_simp, one_smul]
    · rw [smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  have e : ∀ B : Matrix n n ℝ, ((√c)⁻¹ • (1 : Matrix n n ℝ))ᵀ * B * ((√c)⁻¹ • (1 : Matrix n n ℝ))
      = ((√c)⁻¹ * (√c)⁻¹) • B := fun B => by simp [smul_smul]
  refine volLoss_le_of_isPosPart (fun _ => hc) hS (Function.injective_of_subsingleton _) hN hT
    (PosDef.posSemidef_add h.pos (PosDef.diagonal fun _ => hc)) ?_
  rw [e, e]
  exact h.smul (by positivity)

/-- **Nearer to the truth and no worse rates.** The projection of `ConeProjection` (Frobenius norm), known
tariff, uncorrelated noise with the same variance everywhere: the projected table is at least as near to the
true one, and the rates computed on it have at most the same summed mean squared error. -/
theorem volLoss_le_of_proj {c : ℝ} (hc : 0 < c) (hS : S.PosSemidef)
    (hT : (T + diagonal fun _ => c).PosDef)
    (hmem : entries T' ∈ {v : n × n → ℝ | ∀ _ : Unit, (ofEntries v).PosSemidef})
    (hmin : ∀ y ∈ {v : n × n → ℝ | ∀ _ : Unit, (ofEntries v).PosSemidef},
      ConeProjection.hsq 1 (entries T' - entries T) ≤ ConeProjection.hsq 1 (y - entries T)) :
    ConeProjection.hsq 1 (entries T' - entries S) ≤ ConeProjection.hsq 1 (entries T - entries S) ∧
      volLoss S (fun _ => c) (0 : Matrix n Empty ℝ) T'
        ≤ volLoss S (fun _ => c) (0 : Matrix n Empty ℝ) T := by
  have hTs : T.IsHermitian := by
    have := hT.isHermitian.sub (isHermitian_diagonal fun _ : n => c)
    rwa [add_sub_cancel_right] at this
  exact ⟨ConeProjection.hsq_proj_le PosSemidef.one
      (ConeProjection.convex_setOf_posSemidef (κ := Unit) fun _ => ofEntries (m := n))
      (fun _ => hS) hmem hmin,
    volLoss_le_of_equal hc hS hT ((isPosPart_iff_proj hTs).2 ⟨hmem, hmin⟩)⟩

/-- **Equal noise, fitted coefficients**: the app's projection of the whole table does not hurt
either when the part it removes respects the contrasts of the design. A table `Λ̂ ⊗ I` (the same
coverage table for each of many cohorts, one mean per coverage) is such a case, but only if every coverage
has the same noise variance and their noises are uncorrelated. -/
theorem volLoss_le_of_commute {c : ℝ} (hc : 0 < c) (hS : S.PosSemidef)
    (hX : Function.Injective X.mulVec) (hN : IsContrastBasis X (diagonal fun _ => c) N)
    (hT : (T + diagonal fun _ => c).PosDef) (h : IsPosPart T T')
    (hcomm : N * Nᵀ * (T' - T) = (T' - T) * (N * Nᵀ)) :
    volLoss S (fun _ => c) X T' ≤ volLoss S (fun _ => c) X T :=
  volLoss_le_of_isPosPart (fun _ => hc) hS hX hN hT
    (PosDef.posSemidef_add h.pos (PosDef.diagonal fun _ => hc)) (h.contrast N hcomm)

end Rates

/-! ### The table of the noise -/

/-- **Projecting a table of the noise**: levels `τ²I`, `Cov y = V + τ²I`, rates `aᵀy + t̂P̂y` on
`K̂ = V̂ + t̂I` (Finding 132), with a **fixed** average `a`. If the contrast table of `V̂'` is the positive part of
that of `V̂`, the summed mean squared error does not rise, for any volumes and any `t̂ > 0`. Not for the
BLUP, `a = glsWeight K̂`: there `a` changes with the table too, and the sum can rise. -/
theorem sumMse_contrastFit_le_of_isPosPart [Nonempty n] {V T T' : Matrix n n ℝ} {τ2 t : ℝ}
    (hV : V.PosSemidef) (hτ : 0 ≤ τ2) (ht : 0 < t) {N : Matrix n m ℝ}
    (hN : IsContrastBasis (replicateCol Unit (1 : n → ℝ)) (1 : Matrix n n ℝ) N)
    (hT : (T + t • 1).PosDef) (hT' : (T' + t • 1).PosDef)
    (h : IsPosPart (Nᵀ * T * N) (Nᵀ * T' * N)) (a : n → ℝ) :
    sumMse (V + τ2 • 1) τ2 (contrastFit (T' + t • 1) t a)
      ≤ sumMse (V + τ2 • 1) τ2 (contrastFit (T + t • 1) t a) := by
  have hNN : Nᵀ * N = 1 := by simpa using hN.noise
  have hinj : Function.Injective N.mulVec := fun a b h => by
    have := congrArg (fun v => Nᵀ *ᵥ v) h
    simpa [mulVec_mulVec, hNN] using this
  have e : ∀ (B : Matrix n n ℝ) (s : ℝ), Nᵀ * (B + s • 1) * N = Nᵀ * B * N + s • 1 := fun B s => by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hNN]
  have pd : ∀ {B : Matrix n n ℝ}, (B + t • 1).PosDef → (Nᵀ * B * N + t • 1).PosDef := fun hB => by
    have := hB.conjTranspose_mul_mul_same hinj
    rwa [conjTranspose_eq_transpose_of_trivial, e] at this
  have val : ∀ {B : Matrix n n ℝ}, (B + t • 1).PosDef →
      t ^ 2 * (contrastMat (B + t • 1) * (V + τ2 • 1) * contrastMat (B + t • 1)).trace
        - 2 * t * τ2 * (contrastMat (B + t • 1)).trace
      = t ^ 2 * ((Nᵀ * B * N + t • 1)⁻¹ * (Nᵀ * V * N + τ2 • 1) * (Nᵀ * B * N + t • 1)⁻¹).trace
        - 2 * t * τ2 * ((Nᵀ * B * N + t • 1)⁻¹).trace := fun {B} hB => by
    have hR : contrastMat (B + t • 1) = N * (Nᵀ * B * N + t • 1)⁻¹ * Nᵀ := by
      rw [contrastMat, residK_eq_contrast hB replicateCol_one_mulVec_injective hN
        (by rw [e]; exact pd hB), e]
    set G := (Nᵀ * B * N + t • 1)⁻¹
    have t1 : (N * G * Nᵀ).trace = G.trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hNN, Matrix.one_mul]
    have t2 : (N * G * Nᵀ * (V + τ2 • 1) * (N * G * Nᵀ)).trace
        = (G * (Nᵀ * V * N + τ2 • 1) * G).trace := by
      rw [← e, show N * G * Nᵀ * (V + τ2 • 1) * (N * G * Nᵀ)
          = N * (G * (Nᵀ * (V + τ2 • 1) * N) * G) * Nᵀ by simp only [Matrix.mul_assoc],
        trace_mul_comm, ← Matrix.mul_assoc, hNN, Matrix.one_mul]
    rw [hR, t1, t2]
  rw [← sub_le_sub_iff_right (sumMse (V + τ2 • 1) τ2 fun _ => a), sumMse_contrastFit_sub hT,
    sumMse_contrastFit_sub hT', val hT, val hT']
  refine h.quad_le ht (pd hT) ?_ hτ
  simpa [conjTranspose_eq_transpose_of_trivial] using hV.conjTranspose_mul_mul_same N

/-! ### Projecting the whole table can hurt -/

/-- `volLoss_eq` with the inverse given. -/
lemma volLoss_eq_of_inv {S T : Matrix n n ℝ} {r : n → ℝ} (hr : ∀ j, 0 < r j) (hS : S.IsHermitian)
    {X : Matrix n q ℝ} (hX : Function.Injective X.mulVec) (hT : (T + diagonal r).PosDef)
    {N : Matrix n m ℝ} (hN : IsContrastBasis X (diagonal r) N) {G : Matrix m m ℝ}
    (hG : (Nᵀ * T * N + 1) * G = 1) :
    volLoss S r X T
      = Fintype.card n - 2 * G.trace + (G * (Nᵀ * S * N + 1) * G).trace := by
  rw [volLoss_eq hr hS hX hT hN (posDef_contrast hN hT), inv_eq_right_inv hG]

/-- **With a fitted mean the app's projection can hurt, also for equal noise.** Two cohorts, noise `1/2`
each, true table `I/8`, fitted table `diag(1/2, -1/4)`: its difference of the cohorts is exactly right, so
the raw rates are the best ones. The projection `diag(1/2, 0)` makes the difference twice as variable:
loss `6/5` raw, `11/9` projected. -/
theorem lt_volLoss_fitted_mean :
    IsPosPart (diagonal ![1 / 2, -1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) (diagonal ![1 / 2, 0]) ∧
    (diagonal ![1 / 2, -1 / 4] + diagonal fun _ => 1 / 2 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    volLoss (diagonal fun _ => 1 / 8 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 1 / 2)
        (replicateCol Unit 1) (diagonal ![1 / 2, -1 / 4]) = 6 / 5 ∧
    volLoss (diagonal fun _ => 1 / 8 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => 1 / 2)
        (replicateCol Unit 1) (diagonal ![1 / 2, 0]) = 11 / 9 := by
  have hp : (diagonal ![1 / 2, -1 / 4] + diagonal fun _ => 1 / 2 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    rw [diagonal_add]
    exact PosDef.diagonal fun i => by fin_cases i <;> norm_num
  have hp' : (diagonal ![1 / 2, 0] + diagonal fun _ => 1 / 2 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    rw [diagonal_add]
    exact PosDef.diagonal fun i => by fin_cases i <;> norm_num
  have hN : IsContrastBasis (replicateCol Unit (1 : Fin 2 → ℝ)) (diagonal fun _ => 1 / 2)
      (!![1; -1] : Matrix (Fin 2) (Fin 1) ℝ) := by
    refine ⟨?_, ?_, fun c hc => ⟨![c 0], ?_⟩⟩
    · ext i j; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
    · have h0 := congrFun hc ()
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h0
      ext i; fin_cases i
      · simp [mulVec, dotProduct]
      · simp [mulVec, dotProduct]; linarith
  refine ⟨⟨PosSemidef.diagonal fun i => by fin_cases i <;> norm_num, ?_, ?_⟩, hp, ?_, ?_⟩
  · rw [diagonal_sub]
    exact PosSemidef.diagonal fun i => by fin_cases i <;> norm_num
  · rw [diagonal_sub, diagonal_mul_diagonal, ← diagonal_zero]
    congr 1; funext i; fin_cases i <;> norm_num
  · rw [volLoss_eq_of_inv (fun _ => by norm_num) (isHermitian_diagonal _)
      replicateCol_one_mulVec_injective hp hN (G := !![4 / 5])]
    · simp only [trace, diag_apply, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, diagonal_apply, transpose_apply]
      norm_num
    · ext i j; fin_cases i; fin_cases j
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
  · rw [volLoss_eq_of_inv (fun _ => by norm_num) (isHermitian_diagonal _)
      replicateCol_one_mulVec_injective hp' hN (G := !![2 / 3])]
    · simp only [trace, diag_apply, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, diagonal_apply, transpose_apply]
      norm_num
    · ext i j; fin_cases i; fin_cases j
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]

/-- **With unequal volumes the app's projection can hurt, also for a known tariff.** Noise `1` and `9`
(volumes `9 : 1`), true table `I/40`, fitted table `1/8` on the diagonal and `3/8` off it, projected to
`1/4` everywhere: volume-weighted loss `3797/65610` raw, `1401/21160` projected, 14 % more. -/
theorem lt_volLoss_unequal :
    IsPosPart (!![1 / 8, 3 / 8; 3 / 8, 1 / 8] : Matrix (Fin 2) (Fin 2) ℝ)
      !![1 / 4, 1 / 4; 1 / 4, 1 / 4] ∧
    (!![1 / 8, 3 / 8; 3 / 8, 1 / 8] + diagonal ![1, 9] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    volLoss (diagonal fun _ => 1 / 40 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 9]
        (0 : Matrix (Fin 2) Empty ℝ) !![1 / 8, 3 / 8; 3 / 8, 1 / 8] = 3797 / 65610 ∧
    volLoss (diagonal fun _ => 1 / 40 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 9]
        (0 : Matrix (Fin 2) Empty ℝ) !![1 / 4, 1 / 4; 1 / 4, 1 / 4] = 1401 / 21160 := by
  have psd : ∀ a b c : ℝ, 0 < a → b * b ≤ a * c → (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    fun a b c ha h => by
      refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        fun x => ?_
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
      have : 0 ≤ a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + c * x 1)) := by
        nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.2 h) (sq_nonneg (x 1))]
      exact nonneg_of_mul_nonneg_right this ha
  have hd : (diagonal ![1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    PosDef.diagonal fun i => by fin_cases i <;> norm_num
  have hp : (!![1 / 8, 3 / 8; 3 / 8, 1 / 8] + diagonal ![1, 9] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    have := PosDef.posSemidef_add (psd (5 / 8) (3 / 8) (69 / 8) (by norm_num) (by norm_num)) hd
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hp' : (!![1 / 4, 1 / 4; 1 / 4, 1 / 4] + diagonal ![1, 9] : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    PosDef.posSemidef_add (psd _ _ _ (by norm_num) (by norm_num))
      (PosDef.diagonal fun i => by fin_cases i <;> norm_num)
  have hr : ∀ j, 0 < (![1, 9] : Fin 2 → ℝ) j := fun j => by fin_cases j <;> norm_num
  have hN : IsContrastBasis (0 : Matrix (Fin 2) Empty ℝ) (diagonal ![1, 9])
      (!![1, 0; 0, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ⟨by simp, ?_, fun c _ => ⟨![c 0, 3 * c 1], ?_⟩⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
    · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨psd _ _ _ (by norm_num) (by norm_num), ?_, ?_⟩, hp, ?_, ?_⟩
  · have := psd (1 / 8) (-1 / 8) (1 / 8) (by norm_num) (by norm_num)
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [volLoss_eq_of_inv hr (isHermitian_diagonal _) (Function.injective_of_subsingleton _) hp hN
      (G := !![73 / 81, -1 / 9; -1 / 9, 1])]
    · simp only [trace, diag_apply, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
        diagonal_apply, transpose_apply]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
  · rw [volLoss_eq_of_inv hr (isHermitian_diagonal _) (Function.injective_of_subsingleton _) hp' hN
      (G := !![37 / 46, -3 / 46; -3 / 46, 45 / 46])]
    · simp only [trace, diag_apply, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_two,
        diagonal_apply, transpose_apply]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]

/-- **One cohort can lose when the sum gains.** Known tariff, noise `1` each, true table all ones, fitted table
`2/5, 3/10; 3/10, -2/5`, projected to `9/20, 3/20; 3/20, 1/20`: the first cohort's error rises from `9/25` to
`23/50` (the sum falls, `volLoss_le_of_equal`). -/
theorem lt_predMse_one_cohort :
    IsPosPart (!![2 / 5, 3 / 10; 3 / 10, -2 / 5] : Matrix (Fin 2) (Fin 2) ℝ)
      !![9 / 20, 3 / 20; 3 / 20, 1 / 20] ∧
    predMse (!![1, 1; 1, 1] + 1) ![1, 1] 1
        (blup (!![2 / 5, 3 / 10; 3 / 10, -2 / 5] + 1) (0 : Matrix (Fin 2) Empty ℝ) ![2 / 5, 3 / 10] 0)
      = 9 / 25 ∧
    predMse (!![1, 1; 1, 1] + 1) ![1, 1] 1
        (blup (!![9 / 20, 3 / 20; 3 / 20, 1 / 20] + 1) (0 : Matrix (Fin 2) Empty ℝ) ![9 / 20, 3 / 20] 0)
      = 23 / 50 := by
  have psd : ∀ a b c : ℝ, 0 < a → b * b ≤ a * c → (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    fun a b c ha h => by
      refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i <;> fin_cases j <;> simp)
        fun x => ?_
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
      have : 0 ≤ a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + c * x 1)) := by
        nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.2 h) (sq_nonneg (x 1))]
      exact nonneg_of_mul_nonneg_right this ha
  have hb : ∀ (K G : Matrix (Fin 2) (Fin 2) ℝ) (ℓ : Fin 2 → ℝ), K * G = 1 →
      blup K (0 : Matrix (Fin 2) Empty ℝ) ℓ 0 = G *ᵥ ℓ := fun K G ℓ h => by
    rw [blup, inv_eq_right_inv h]; simp
  refine ⟨⟨psd _ _ _ (by norm_num) (by norm_num), ?_, ?_⟩, ?_, ?_⟩
  · have := psd (1 / 20) (-3 / 20) (9 / 20) (by norm_num) (by norm_num)
    convert this using 1
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hb _ !![4 / 5, -2 / 5; -2 / 5, 28 / 15]]
    · norm_num [predMse, mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
  · rw [hb _ !![7 / 10, -1 / 10; -1 / 10, 29 / 30]]
    · norm_num [predMse, mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]

end Core
end Credibility
