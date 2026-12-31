import Credibility.Core.BlupSingular
import Credibility.Core.Core
/-!
# Volume-weighted cohort means lose nothing [B]

Book, `book/chapters/ch02.tex`, Proposition `prop:means`. The observations are cells `(j, t)`,
`t : T j`, so the cohorts may have different years. `Y_jt = μ + a_j + e_jt` with one unknown mean,
levels with **any** covariance matrix `L ⪰ 0`, noise uncorrelated with everything and
`Var e_jt = σ²/w_jt`, `σ² ≥ 0`. The target is any variable whose covariance with a cell depends on
the cohort only, so any target uncorrelated with the noise. Then the best unbiased linear rule computed from the volume-weighted cohort means, used as a rule on the
observations, is best among all unbiased linear rules on the observations
(`forall_predMse_meanWeights_le`). No matrix is assumed invertible: with `σ² = 0` the covariance
matrix of the observations is singular.

Known in the Bühlmann-Straub model; the credit is in the book's chapter 2, "Sources and credit".
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J] {T : J → Type*} [∀ j, Fintype (T j)]
  [∀ j, DecidableEq (T j)]

/-- The covariance matrix of the cells: `L_ij` from the levels, `σ²/w_jt` on the diagonal. -/
noncomputable def cellsCov (L : Matrix J J ℝ) (σ2 : ℝ) (w : (Σ j, T j) → ℝ) :
    Matrix (Σ j, T j) (Σ j, T j) ℝ :=
  L.submatrix Sigma.fst Sigma.fst + diagonal fun p => σ2 / w p

/-- The volume-weighted means as a matrix: `Ȳ = Aᵀy` with `A_{(j,t),i} = δ_ij w_jt/w_j•`. -/
noncomputable def meanMat (w : (Σ j, T j) → ℝ) : Matrix (Σ j, T j) J ℝ :=
  Matrix.of fun p j => if p.1 = j then w p / ∑ t, w ⟨p.1, t⟩ else 0

omit [∀ j, DecidableEq (T j)] in
/-- A mean over the cells of a cohort: `(Aᵀu)_j = Σ_t w_jt u_jt/w_j•`. -/
lemma meanMat_transpose_mulVec (w : (Σ j, T j) → ℝ) (u : (Σ j, T j) → ℝ) (j : J) :
    ((meanMat w)ᵀ *ᵥ u) j = ∑ t, w ⟨j, t⟩ / (∑ s, w ⟨j, s⟩) * u ⟨j, t⟩ := by
  simp only [mulVec, dotProduct, transpose_apply, meanMat, of_apply, ite_mul, zero_mul]
  rw [Fintype.sum_sigma]
  rw [sum_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

omit [∀ j, DecidableEq (T j)] in
/-- The mean of a vector that is constant on each cohort is that constant: `Aᵀ(u ∘ cohort) = u`. -/
lemma meanMat_transpose_mulVec_comp [∀ j, Nonempty (T j)] {w : (Σ j, T j) → ℝ} (hw : ∀ p, 0 < w p)
    (u : J → ℝ) : (meanMat w)ᵀ *ᵥ (fun p : Σ j, T j => u p.1) = u := by
  funext j
  have hW : 0 < ∑ s, w ⟨j, s⟩ := sum_pos (fun s _ => hw _) univ_nonempty
  rw [meanMat_transpose_mulVec]
  change ∑ t, w ⟨j, t⟩ / (∑ s, w ⟨j, s⟩) * u j = u j
  rw [← sum_mul, ← sum_div, div_self hW.ne', one_mul]

omit [Fintype J] [∀ j, Fintype (T j)] in
lemma posSemidef_cellsCov [Finite J] [∀ j, Finite (T j)] {L : Matrix J J ℝ} (hL : L.PosSemidef)
    {σ2 : ℝ} (hσ : 0 ≤ σ2) {w : (Σ j, T j) → ℝ} (hw : ∀ p, 0 < w p) :
    (cellsCov L σ2 w).PosSemidef :=
  (hL.submatrix _).add (PosSemidef.diagonal fun p => div_nonneg hσ (hw p).le)

/-- **The cells see only the cohorts**: for weights `Ac` on the cells, the covariance with cell
`(j, t)` is `(Lc)_j + σ²c_j/w_j•`, the same for all `t`. -/
lemma cellsCov_mulVec_meanMat [∀ j, Nonempty (T j)] (L : Matrix J J ℝ) (σ2 : ℝ)
    {w : (Σ j, T j) → ℝ} (hw : ∀ p, 0 < w p) (c : J → ℝ) :
    cellsCov L σ2 w *ᵥ (meanMat w *ᵥ c)
      = fun p => (L *ᵥ c) p.1 + σ2 * c p.1 / ∑ t, w ⟨p.1, t⟩ := by
  have hA : ∀ p, (meanMat w *ᵥ c) p = w p / (∑ t, w ⟨p.1, t⟩) * c p.1 := fun p => by
    simp [mulVec, dotProduct, meanMat, ite_mul]
  funext p
  have h1 : (L.submatrix (Sigma.fst : (Σ j, T j) → J) Sigma.fst *ᵥ (meanMat w *ᵥ c)) p
      = (L *ᵥ c) p.1 := by
    have hcol : ∑ q : Σ j, T j, L p.1 q.1 * (meanMat w *ᵥ c) q
        = ∑ j, L p.1 j * ((meanMat w)ᵀ *ᵥ (fun _ => c j)) j := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      rw [meanMat_transpose_mulVec, mul_sum]
      exact sum_congr rfl fun t _ => by rw [hA]
    change ∑ q : Σ j, T j, L p.1 q.1 * (meanMat w *ᵥ c) q = ∑ j, L p.1 j * c j
    rw [hcol]
    refine sum_congr rfl fun j _ => ?_
    rw [meanMat_transpose_mulVec_comp hw fun _ => c j]
  rw [cellsCov, add_mulVec, Pi.add_apply, h1, mulVec_diagonal, hA]
  have := (hw p).ne'
  field_simp

/-- The covariance matrix of the means, `AᵀKA = L + diag(σ²/w_j•)`. -/
lemma meanMat_transpose_mul_cellsCov [∀ j, Nonempty (T j)] (L : Matrix J J ℝ) (σ2 : ℝ)
    {w : (Σ j, T j) → ℝ} (hw : ∀ p, 0 < w p) :
    (meanMat w)ᵀ * cellsCov L σ2 w * meanMat w
      = L + diagonal fun j => σ2 / ∑ t, w ⟨j, t⟩ := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, cellsCov_mulVec_meanMat L σ2 hw,
    meanMat_transpose_mulVec_comp hw
      fun j => (L *ᵥ Pi.single i 1) j + σ2 * (Pi.single i 1 : J → ℝ) j / ∑ t, w ⟨j, t⟩, add_mulVec]
  funext j
  rw [Pi.add_apply, mulVec_diagonal, div_mul_eq_mul_div]

/-- **Volume-weighted means are enough** (book, `prop:means`, `prop:effective`): take any target with
covariance `ℓⱼ` with every cell of cohort `j`, the same in all its years (a target uncorrelated with
the noise: any combination of the levels, with `ℓ = Lg`; the mean `μ`; a group's level; a cohort
without data) and any variance `v`, and any sum `s` that unbiasedness asks of the weights. Let `c` be
best for it among the weights on the cohort means with `Σc = s`. Then the weights `Ac` on the cells
have the same sum and error, and are best among all weights on the cells with sum `s`. -/
theorem forall_predMse_meanWeights_le [∀ j, Nonempty (T j)] {L : Matrix J J ℝ}
    (hL : L.PosSemidef) {σ2 : ℝ} (hσ : 0 ≤ σ2) {w : (Σ j, T j) → ℝ} (hw : ∀ p, 0 < w p)
    (ℓ c : J → ℝ) (v s : ℝ) (hc : ∑ j, c j = s)
    (hbest : ∀ c' : J → ℝ, ∑ j, c' j = s →
      predMse ((meanMat w)ᵀ * cellsCov L σ2 w * meanMat w)
          ((meanMat w)ᵀ *ᵥ fun p => ℓ p.1) v c
        ≤ predMse ((meanMat w)ᵀ * cellsCov L σ2 w * meanMat w)
          ((meanMat w)ᵀ *ᵥ fun p => ℓ p.1) v c') :
    ∑ p, (meanMat w *ᵥ c) p = s
      ∧ predMse (cellsCov L σ2 w) (fun p => ℓ p.1) v (meanMat w *ᵥ c)
          = predMse ((meanMat w)ᵀ * cellsCov L σ2 w * meanMat w)
              ((meanMat w)ᵀ *ᵥ fun p => ℓ p.1) v c
      ∧ ∀ e : (Σ j, T j) → ℝ, ∑ p, e p = s →
          predMse (cellsCov L σ2 w) (fun p => ℓ p.1) v (meanMat w *ᵥ c)
            ≤ predMse (cellsCov L σ2 w) (fun p => ℓ p.1) v e := by
  have hK := posSemidef_cellsCov hL hσ hw
  have hsum : ∑ p, (meanMat w *ᵥ c) p = ∑ j, c j := by
    have h1 : ∀ j, ∑ t, (meanMat w *ᵥ c) ⟨j, t⟩ = c j := fun j => by
      have hW : 0 < ∑ s, w ⟨j, s⟩ := sum_pos (fun s _ => hw _) univ_nonempty
      have : ∀ t, (meanMat w *ᵥ c) ⟨j, t⟩ = w ⟨j, t⟩ / (∑ s, w ⟨j, s⟩) * c j := fun t => by
        simp [mulVec, dotProduct, meanMat, ite_mul]
      simp only [this]
      rw [← sum_mul, ← sum_div, div_self hW.ne', one_mul]
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => h1 j
  -- the condition on the means: `AᵀKAc - Aᵀℓ = λ1`
  have hKm : ((meanMat w)ᵀ * cellsCov L σ2 w * meanMat w).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same (meanMat w)
  obtain ⟨lam, hlam⟩ := (forall_predMse_le_iff_normal hKm (replicateCol Unit (1 : J → ℝ))
    _ v c).1 fun e he => hbest e (by
      rw [replicateCol_one_transpose_mulVec, replicateCol_one_transpose_mulVec] at he
      exact (congrFun he ()).trans hc)
  -- on the cells `K(Ac) - ℓ` is constant within cohorts, so it is its own cohort mean, `λ`
  set u : J → ℝ := fun j => (L *ᵥ c) j + σ2 * c j / (∑ t, w ⟨j, t⟩) - ℓ j with hu
  have hcell : cellsCov L σ2 w *ᵥ (meanMat w *ᵥ c) - (fun p => ℓ p.1)
      = fun p => u p.1 := by
    rw [cellsCov_mulVec_meanMat L σ2 hw]; rfl
  have hul : u = fun _ => lam () := by
    have h := meanMat_transpose_mulVec_comp hw u
    rw [← hcell, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hlam] at h
    rw [← h]
    funext j
    simp [mulVec, dotProduct]
  have hnormal : cellsCov L σ2 w *ᵥ (meanMat w *ᵥ c) - (fun p => ℓ p.1)
      = replicateCol Unit (1 : (Σ j, T j) → ℝ) *ᵥ lam := by
    rw [hcell, hul]
    funext p
    simp [mulVec, dotProduct]
  refine ⟨hsum.trans hc, (predMse_mulVec _ _ _ _ _).symm, fun e he => ?_⟩
  exact (forall_predMse_le_iff_normal hK _ _ v _).2 ⟨lam, hnormal⟩ e (by
    rw [replicateCol_one_transpose_mulVec, replicateCol_one_transpose_mulVec, he, hsum, hc])

/-- **The classical model from single observations** (book, `cor:bscells`), cohorts with any years:
uncorrelated levels with variance `τ² > 0`. With `vⱼ = σ²/w_j•` and `zⱼ = τ²/(τ² + vⱼ)`, the
blend `zⱼȲⱼ + (1 - zⱼ)μ̂` of the means is best for `μ + a_j` among all weights on the single
observations with sum one. -/
theorem forall_predMse_blend_cells_le [∀ j, Nonempty (T j)] {τ2 σ2 : ℝ} (hτ : 0 < τ2)
    (hσ : 0 ≤ σ2) {w : (Σ j, T j) → ℝ} (hw : ∀ p, 0 < w p) (j : J) :
    let v := fun i => σ2 / ∑ t, w ⟨i, t⟩
    let d := meanMat w *ᵥ blendWeight (diagonal fun i => τ2 + v i) j (τ2 / (τ2 + v j))
    let ℓ := fun p : Σ i, T i => (τ2 • (Pi.single j 1 : J → ℝ)) p.1
    ∑ p, d p = 1 ∧ ∀ e : (Σ i, T i) → ℝ, ∑ p, e p = 1 →
      predMse (cellsCov (τ2 • (1 : Matrix J J ℝ)) σ2 w) ℓ τ2 d
        ≤ predMse (cellsCov (τ2 • (1 : Matrix J J ℝ)) σ2 w) ℓ τ2 e := by
  intro v d ℓ
  have : Nonempty J := ⟨j⟩
  have hv : ∀ i, 0 ≤ v i := fun i =>
    div_nonneg hσ (sum_nonneg fun t _ => (hw _).le)
  have hpos : ∀ i, 0 < τ2 + v i := fun i => add_pos_of_pos_of_nonneg hτ (hv i)
  have hL : (τ2 • (1 : Matrix J J ℝ)).PosSemidef := PosSemidef.one.smul hτ.le
  have hKm : (meanMat w)ᵀ * cellsCov (τ2 • (1 : Matrix J J ℝ)) σ2 w * meanMat w
      = diagonal fun i => τ2 + v i := by
    rw [meanMat_transpose_mul_cellsCov _ _ hw, smul_one_eq_diagonal, diagonal_add]
  have hℓ : (meanMat w)ᵀ *ᵥ ℓ = τ2 • (Pi.single j 1 : J → ℝ) :=
    meanMat_transpose_mulVec_comp hw _
  have hbs := (predMse_blend_diag (τ2 := τ2) (v := v) hτ.ne' hpos j).1
  have hD : (diagonal fun i => τ2 + v i).PosDef := by
    rw [posDef_diagonal_iff]; exact hpos
  have h := forall_predMse_meanWeights_le hL hσ hw (τ2 • Pi.single j 1)
    (blendWeight (diagonal fun i => τ2 + v i) j (τ2 / (τ2 + v j))) τ2 1
    (sum_blendWeight hD j _) (fun c' hc' => by
      rw [hKm, show (meanMat w)ᵀ *ᵥ (fun p => (τ2 • (Pi.single j 1 : J → ℝ)) p.1)
        = τ2 • (Pi.single j 1 : J → ℝ) from hℓ]
      exact hbs c' hc')
  exact ⟨h.1, h.2.2⟩

end Core
end Credibility
