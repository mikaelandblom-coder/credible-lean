import Credibility.Price.SafeFitLayers
/-!
# Totals in a two-way table against the tariff; three crossed factors (Finding 159; extension)

Finding 137 for crossed levels, now for *every* target with weights `c ≥ 0` (a cell, a row, a portfolio's total): with
independent working noise and every level variance, true over working, in `[σ, 2σ]`, the rule is never worse than
the known tariff, for any set of cells (`Crossed.predMse_blup_crossed_le_tariff`).

Why it is harder than one cell: the rule's covariance with the target through the row effects and through the
column effects is `≥ 0` (`Core.layer_left_le`, from the maximum principle `Crossed.layer_max`), but through the cell
effects it can be negative for a total. The three together still suffice.

**With three crossed factors it is false, already for a single cell** (`Core.lt_predMse_three_factors`).
The loss there is 0.1 %. No range protects, however narrow (`Core.exists_lt_predMse_three_factors`, Finding 166); how much any number of
crossed factors can cost is settled in `CrossedMany.lean` (at a factor two: at most an eighth, and an eighth is approached).
-/

open Matrix Finset

namespace Credibility
namespace Core

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Two layers over independent noise, any weights `≥ 0` -/

section TwoLayers

variable {A B : Matrix n n ℝ} {δ : n → ℝ}

omit [DecidableEq n] in
/-- `uᵀMw = wᵀMu`. -/
lemma quad_comm {M : Matrix n n ℝ} (hM : M.IsHermitian) (u w : n → ℝ) :
    u ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec_eq_transpose_mulVec, ← conjTranspose_eq_transpose_of_trivial, hM.eq,
    dotProduct_comm]

omit [DecidableEq n] in
lemma quad_mono {M : Matrix n n ℝ} (hM : ∀ i j, 0 ≤ M i j) {h c : n → ℝ} (h0 : ∀ i, 0 ≤ h i)
    (hc : ∀ i, h i ≤ c i) : h ⬝ᵥ (M *ᵥ h) ≤ c ⬝ᵥ (M *ᵥ c) := by
  simp only [dotProduct, mulVec]
  exact sum_le_sum fun i _ => mul_le_mul (hc i)
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hM i j))
    (sum_nonneg fun j _ => mul_nonneg (hM i j) (h0 j)) ((h0 i).trans (hc i))

/-- **The step every layer needs.** `e = c − d` is what the rule `d` leaves of the target weights `c ≥ 0`; `x` the
part of `c` that the noise takes, so `(A + B + D)e = Dx`. If the other layer never pulls this one negative
(`hmax`, a maximum principle), then `hᵀAe ≤ cᵀAc` for all `0 ≤ h ≤ c`. -/
lemma layer_left_le (hA : A.PosSemidef) (hA0 : ∀ i j, 0 ≤ A i j) (hB : B.PosSemidef)
    (hδ : ∀ i, 0 < δ i)
    (hmax : ∀ x z : n → ℝ, (∀ i, 0 ≤ x i) → (A + B + diagonal δ) *ᵥ z = B *ᵥ x →
      ∀ i, 0 ≤ (A *ᵥ z) i) {c x e h : n → ℝ} (x0 : ∀ i, 0 ≤ x i) (xc : ∀ i, x i ≤ c i)
    (he : (A + B + diagonal δ) *ᵥ e = diagonal δ *ᵥ x) (h0 : ∀ i, 0 ≤ h i) (hc : ∀ i, h i ≤ c i) :
    h ⬝ᵥ (A *ᵥ e) ≤ c ⬝ᵥ (A *ᵥ c) := by
  have hD : (diagonal δ).PosDef := PosDef.diagonal hδ
  have hK : (A + B + diagonal δ).PosDef := PosDef.posSemidef_add (hA.add hB) hD
  set z := (A + B + diagonal δ)⁻¹ *ᵥ (A *ᵥ x) with hz
  have hKz : (A + B + diagonal δ) *ᵥ z = A *ᵥ x := by
    rw [hz, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK.isUnit), one_mulVec]
  set g := x - z with hg
  have pos : ∀ {M : Matrix n n ℝ}, M.PosSemidef → ∀ u : n → ℝ, 0 ≤ u ⬝ᵥ (M *ᵥ u) := fun hM u => by
    simpa using hM.dotProduct_mulVec_nonneg u
  -- `Ae ≤ Ag`
  have s2 : ∀ i, (A *ᵥ e) i ≤ (A *ᵥ g) i := fun i => by
    have := hmax x (x - e - z) x0 (by
      rw [mulVec_sub, mulVec_sub, he, hKz, add_mulVec, add_mulVec]; abel) i
    rw [hg]
    simp only [mulVec_sub, Pi.sub_apply] at this ⊢
    linarith
  -- `gᵀAg ≤ xᵀAx`
  have s3 : g ⬝ᵥ (A *ᵥ g) ≤ x ⬝ᵥ (A *ᵥ x) := by
    have e1 : A *ᵥ g = B *ᵥ z + diagonal δ *ᵥ z := by
      rw [hg, mulVec_sub, ← hKz, add_mulVec, add_mulVec]; abel
    have e2 : z ⬝ᵥ (A *ᵥ g) = z ⬝ᵥ (B *ᵥ z) + z ⬝ᵥ (diagonal δ *ᵥ z) := by
      rw [e1, dotProduct_add]
    have e3 : g ⬝ᵥ (A *ᵥ g) = x ⬝ᵥ (A *ᵥ g) - z ⬝ᵥ (A *ᵥ g) := by
      conv_lhs => rw [hg, sub_dotProduct, ← hg]
    have e4 := pos hA (x - g)
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct] at e4
    have e5 := quad_comm hA.isHermitian g x
    linarith [pos hB z, pos hD.posSemidef z]
  have s4 : h ⬝ᵥ (A *ᵥ e) ≤ h ⬝ᵥ (A *ᵥ g) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (s2 i) (h0 i)
  have s5 := pos hA (h - g)
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct] at s5
  have s6 := quad_comm hA.isHermitian g h
  linarith [quad_mono hA0 h0 hc, quad_mono hA0 x0 xc]

omit [DecidableEq n] in
/-- One layer's share, true variance `a`, working `t`, `σt ≤ a ≤ 2σt`. -/
lemma layer_share {M : Matrix n n ℝ} (hM : M.PosSemidef) (hM0 : ∀ i j, 0 ≤ M i j)
    {a t σ : ℝ} (ht : 0 ≤ t) (h1 : σ * t ≤ a) (h2 : a ≤ 2 * σ * t) {c d x : n → ℝ}
    (x0 : ∀ i, 0 ≤ x i) (xc : ∀ i, x i ≤ c i)
    (hx : x ⬝ᵥ ((t • M) *ᵥ (c - d)) ≤ c ⬝ᵥ ((t • M) *ᵥ c)) :
    0 ≤ 2 * σ * t * (c ⬝ᵥ (M *ᵥ c) - c ⬝ᵥ (M *ᵥ d) - x ⬝ᵥ (M *ᵥ (c - d)))
      + 2 * (a - σ * t) * (c ⬝ᵥ (M *ᵥ d)) + (2 * σ * t - a) * (d ⬝ᵥ (M *ᵥ d)) := by
  have p : 0 ≤ (c - d - x) ⬝ᵥ (M *ᵥ (c - d - x)) := by
    simpa using hM.dotProduct_mulVec_nonneg (c - d - x)
  have m := quad_mono hM0 x0 xc
  have k1 : 0 ≤ (a - σ * t) * (c ⬝ᵥ (M *ᵥ c) - x ⬝ᵥ (M *ᵥ (c - d))) := by
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at hx
    rcases ht.eq_or_lt with h | h
    · subst h; have : a = 0 := by linarith
      simp [this]
    · exact mul_nonneg (by linarith) (sub_nonneg.2 (le_of_mul_le_mul_left hx h))
  have k2 : 0 ≤ (2 * σ * t - a) * ((c - d - x) ⬝ᵥ (M *ᵥ (c - d - x)) + c ⬝ᵥ (M *ᵥ c)
      - x ⬝ᵥ (M *ᵥ x)) := mul_nonneg (by linarith) (by linarith)
  have q1 := quad_comm hM.isHermitian d c
  have q2 := quad_comm hM.isHermitian x c
  have q3 := quad_comm hM.isHermitian x d
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct] at k1 k2 ⊢
  rw [q1, q2, q3] at *
  nlinarith

/-- **Two layers, a cell layer and independent working noise, any target weights `c ≥ 0`.** `M`, `N` the two
patterns (entrywise `≥ 0`), `d` the rule's weights on the working moments, each level variance, true over
working, in `[σ, 2σ]`, the true noise `S` at most `2σ` times the working. If each layer satisfies the maximum
principle against the other, the rule is no worse than the known tariff. The cell layer alone may count
against the rule. -/
theorem predMse_two_layers_le_tariff {M N S : Matrix n n ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef)
    (hM0 : ∀ i j, 0 ≤ M i j) (hN0 : ∀ i j, 0 ≤ N i j) {α β γ α' β' γ' σ : ℝ}
    (hα' : 0 ≤ α') (hβ' : 0 ≤ β') (hγ' : 0 ≤ γ')
    (h1 : σ * α' ≤ α) (h1' : α ≤ 2 * σ * α') (h2 : σ * β' ≤ β) (h2' : β ≤ 2 * σ * β')
    (h3 : σ * γ' ≤ γ) (h3' : γ ≤ 2 * σ * γ') {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hS : ∀ d : n → ℝ, d ⬝ᵥ (S *ᵥ d) ≤ 2 * σ * (d ⬝ᵥ (diagonal v *ᵥ d)))
    (hmM : ∀ x z : n → ℝ, (∀ i, 0 ≤ x i) →
      (α' • M + β' • N + diagonal fun i => v i + γ') *ᵥ z = (β' • N) *ᵥ x →
        ∀ i, 0 ≤ ((α' • M) *ᵥ z) i)
    (hmN : ∀ x z : n → ℝ, (∀ i, 0 ≤ x i) →
      (β' • N + α' • M + diagonal fun i => v i + γ') *ᵥ z = (α' • M) *ᵥ x →
        ∀ i, 0 ≤ ((β' • N) *ᵥ z) i)
    {c d : n → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hd : (α' • M + β' • N + γ' • (1 : Matrix n n ℝ) + diagonal v) *ᵥ d
      = (α' • M + β' • N + γ' • (1 : Matrix n n ℝ)) *ᵥ c) (V0 : ℝ) :
    predMse (α • M + β • N + γ • (1 : Matrix n n ℝ) + S)
      ((α • M + β • N + γ • (1 : Matrix n n ℝ)) *ᵥ c) V0 d ≤ V0 := by
  have hδ : ∀ i, 0 < v i + γ' := fun i => by linarith [hv i]
  set x : n → ℝ := fun i => v i * c i / (v i + γ') with hx
  have x0 : ∀ i, 0 ≤ x i := fun i => div_nonneg (mul_nonneg (hv i).le (hc i)) (hδ i).le
  have xc : ∀ i, x i ≤ c i := fun i => by
    rw [hx, div_le_iff₀ (hδ i)]; nlinarith [mul_nonneg hγ' (hc i)]
  have eD : ∀ u : n → ℝ, (diagonal fun i => v i + γ') *ᵥ u
      = γ' • u + diagonal v *ᵥ u := fun u => by
    funext i; simp only [mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have eDx : (diagonal fun i => v i + γ') *ᵥ x = diagonal v *ᵥ c := by
    funext i; simp only [mulVec_diagonal, hx]; field_simp [(hδ i).ne']
  have hd' : (α' • M) *ᵥ d + (β' • N) *ᵥ d + γ' • d + diagonal v *ᵥ d
      = (α' • M) *ᵥ c + (β' • N) *ᵥ c + γ' • c := by
    simpa only [add_mulVec, smul_mulVec, one_mulVec] using hd
  have he : (α' • M + β' • N + diagonal fun i => v i + γ') *ᵥ (c - d)
      = (diagonal fun i => v i + γ') *ᵥ x := by
    rw [eDx, mulVec_sub, add_mulVec, add_mulVec, add_mulVec, add_mulVec, eD, eD,
      sub_eq_iff_eq_add, ← add_assoc ((α' • M) *ᵥ d + _), hd']
    abel
  have he' : (β' • N + α' • M + diagonal fun i => v i + γ') *ᵥ (c - d)
      = (diagonal fun i => v i + γ') *ᵥ x := by rw [← he, add_comm (β' • N)]
  have sM := hM.smul hα'
  have sN := hN.smul hβ'
  have sM0 : ∀ i j, 0 ≤ (α' • M) i j := fun i j => mul_nonneg hα' (hM0 i j)
  have sN0 : ∀ i j, 0 ≤ (β' • N) i j := fun i j => mul_nonneg hβ' (hN0 i j)
  have rle : ∀ i, c i ≤ c i := fun _ => le_rfl
  have a1 := layer_left_le sM sM0 sN hδ hmM x0 xc he x0 xc
  have a2 := layer_left_le sM sM0 sN hδ hmM x0 xc he hc rle
  have b1 := layer_left_le sN sN0 sM hδ hmN x0 xc he' x0 xc
  have b2 := layer_left_le sN sN0 sM hδ hmN x0 xc he' hc rle
  have qM := layer_share hM hM0 hα' h1 h1' x0 xc a1
  have qN := layer_share hN hN0 hβ' h2 h2' x0 xc b1
  have pos : ∀ {Q : Matrix n n ℝ}, Q.PosSemidef → ∀ u : n → ℝ, 0 ≤ u ⬝ᵥ (Q *ᵥ u) := fun hQ u => by
    simpa using hQ.dotProduct_mulVec_nonneg u
  -- the cell layer: `γ'·dᵀc`
  have cell : γ' * (c ⬝ᵥ d) = γ' * (c ⬝ᵥ (c - x))
      + α' * (c ⬝ᵥ (M *ᵥ c) - c ⬝ᵥ (M *ᵥ d) - x ⬝ᵥ (M *ᵥ (c - d)))
      + β' * (c ⬝ᵥ (N *ᵥ c) - c ⬝ᵥ (N *ᵥ d) - x ⬝ᵥ (N *ᵥ (c - d))) := by
    have t1 := congrArg (fun u => (c - x) ⬝ᵥ u) hd'
    have t2 : d ⬝ᵥ ((diagonal fun i => v i + γ') *ᵥ (c - x)) = γ' * (c ⬝ᵥ d) := by
      rw [mulVec_sub, eDx, eD, add_sub_cancel_right, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have t3 := quad_comm (M := diagonal fun i => v i + γ')
      (PosDef.diagonal hδ).isHermitian d (c - x)
    rw [t2, eD] at t3
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, smul_mulVec, sub_dotProduct,
      mulVec_sub, dotProduct_sub] at t1 t3 ⊢
    rw [dotProduct_comm x c] at t1
    linarith
  -- the working noise
  have noise : d ⬝ᵥ (diagonal v *ᵥ d) = α' * (c ⬝ᵥ (M *ᵥ d)) + β' * (c ⬝ᵥ (N *ᵥ d)) + γ' * (c ⬝ᵥ d)
      - α' * (d ⬝ᵥ (M *ᵥ d)) - β' * (d ⬝ᵥ (N *ᵥ d)) - γ' * (d ⬝ᵥ d) := by
    have t1 := congrArg (fun u => d ⬝ᵥ u) hd'
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, smul_mulVec] at t1
    rw [quad_comm hM.isHermitian c d, quad_comm hN.isHermitian c d, dotProduct_comm c d]
    linarith
  have hSd := hS d
  rw [noise] at hSd
  have dd : 0 ≤ d ⬝ᵥ d := sum_nonneg fun i _ => mul_self_nonneg _
  have cx : 0 ≤ c ⬝ᵥ (c - x) := sum_nonneg fun i _ => mul_nonneg (hc i) (sub_nonneg.2 (xc i))
  have share : ∀ {a t Y : ℝ}, 0 ≤ t → σ * t ≤ a → a ≤ 2 * σ * t → 0 ≤ t * Y →
      0 ≤ (a - σ * t) * Y := fun {a t Y} ht ha hb hY => by
    rcases ht.eq_or_lt with h | h
    · subst h; have : a = 0 := by linarith
      simp [this]
    · exact mul_nonneg (by linarith) (nonneg_of_mul_nonneg_right hY h)
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, mulVec_sub, dotProduct_sub] at a2 b2
  have u1 := share hα' h1 h1' (Y := c ⬝ᵥ (M *ᵥ d)) (by linarith)
  have u2 := share hβ' h2 h2' (Y := c ⬝ᵥ (N *ᵥ d)) (by linarith)
  have w1 := mul_nonneg (by linarith : 0 ≤ 2 * σ * α' - α) (pos hM d)
  have w2 := mul_nonneg (by linarith : 0 ≤ 2 * σ * β' - β) (pos hN d)
  have w3 := mul_nonneg (by linarith : 0 ≤ 2 * σ * γ' - γ) dd
  suffices H : 0 ≤ 2 * (γ - σ * γ') * (c ⬝ᵥ d) + (2 * (α - σ * α') * (c ⬝ᵥ (M *ᵥ d))
      + (2 * σ * α' - α) * (d ⬝ᵥ (M *ᵥ d))) + (2 * (β - σ * β') * (c ⬝ᵥ (N *ᵥ d))
      + (2 * σ * β' - β) * (d ⬝ᵥ (N *ᵥ d))) by
    have f1 := quad_comm hM.isHermitian d c
    have f2 := quad_comm hN.isHermitian d c
    have f3 := dotProduct_comm d c
    simp only [predMse, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, f1, f2, f3]
    linarith
  rcases le_total 0 (c ⬝ᵥ d) with h | h
  · have := mul_nonneg (by linarith : 0 ≤ γ - σ * γ') h
    linarith
  · have k1 := mul_nonneg (by linarith : 0 ≤ 2 * σ * γ' - γ) (neg_nonneg.2 h)
    have hσ : 0 ≤ σ * γ' := by linarith
    have k2 := mul_nonneg hσ cx
    have k3 := congrArg (fun u => σ * u) cell
    linarith

end TwoLayers

/-- **Three crossed factors: the factor two no longer protects, not even one cell.** Cells
`T = (0,0,0)`, `P = (0,1,1)`, `Q = (1,0,1)`, target `T`; true variances of the three factors 2, 2, 100, working 2, 1, 100;
the noise `10⁶, 1, 1` is right and there is no cell effect. The rule's error exceeds the tariff's (104). -/
theorem lt_predMse_three_factors :
    let G₁ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 0; 0, 0, 1]
    let G₂ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 0; 1, 0, 1]
    let G₃ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 1; 0, 1, 1]
    let L := (2 : ℝ) • G₁ + (2 : ℝ) • G₂ + (100 : ℝ) • G₃
    let L' := (2 : ℝ) • G₁ + (1 : ℝ) • G₂ + (100 : ℝ) • G₃
    let V : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1000000, 1, 1]
    ∃ d : Fin 3 → ℝ, (L' + V) *ᵥ d = L' *ᵥ Pi.single 0 1 ∧
      (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ (L *ᵥ Pi.single 0 1)
        < predMse (L + V) (L *ᵥ Pi.single 0 1)
          ((Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ (L *ᵥ Pi.single 0 1)) d := by
  refine ⟨![3497 / 34003497, 4500000 / 34003497, -4000000 / 34003497], ?_, ?_⟩
  · funext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, Pi.single_apply] <;> norm_num
  · simp [predMse, mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, Pi.single_apply]
    norm_num

/-- **Three crossed factors: no range protects, however narrow** (Finding 166). Same cells as `lt_predMse_three_factors`; true variances
`1, 1, K`, working variances `1, r, K`, no cell effect, the noise `N, 1, 1` right. For every `r < 1` there are `K` and `N` for which one cell's rule has a
larger error than the tariff. -/
theorem exists_lt_predMse_three_factors {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    let G₁ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 1, 1, 0; 0, 0, 1]
    let G₂ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 0; 1, 0, 1]
    let G₃ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 1; 0, 1, 1]
    ∃ K N : ℝ, 0 < K ∧ 0 < N ∧
    let L := (1 : ℝ) • G₁ + (1 : ℝ) • G₂ + K • G₃
    let L' := (1 : ℝ) • G₁ + r • G₂ + K • G₃
    let V : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![N, 1, 1]
    ∃ d : Fin 3 → ℝ, (L' + V) *ᵥ d = L' *ᵥ Pi.single 0 1 ∧
      (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ (L *ᵥ Pi.single 0 1)
        < predMse (L + V) (L *ᵥ Pi.single 0 1)
          ((Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ (L *ᵥ Pi.single 0 1)) d := by
  intro G₁ G₂ G₃
  -- weights on the difference and on the sum of the two other cells
  set δ := (1 - r) / (2 + r) with hδ
  have δ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have eδ : δ * (2 + r) = 1 - r := div_mul_cancel₀ _ (by linarith)
  set K := 4 / δ ^ 2 with hK
  have K0 : 0 < K := by positivity
  have eK : K * δ ^ 2 = 4 := div_mul_cancel₀ _ (by positivity)
  set m := (1 + r) / (2 + r + 2 * K) with hm
  have m0 : 0 < m := by positivity
  have em : m * (2 + r + 2 * K) = 1 + r := div_mul_cancel₀ _ (by positivity)
  have m1 : m < δ ^ 2 / 2 := by
    rw [hm, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (pow_pos δ0 2) (show 0 < 2 + r by linarith)]
  set p := (m + δ) / 2 with hp
  set q := (m - δ) / 2 with hq
  set Q := (3 + 2 * K) * m ^ 2 / 2 + 3 * δ ^ 2 / 2 with hQ
  have Q0 : 0 < Q := by positivity
  have gap : 0 < Q - 2 * m := by
    have : 0 < (3 + 2 * K) * m ^ 2 / 2 := by positivity
    have := pow_pos δ0 2
    linarith
  set B := Q + 2 + K with hB
  have B0 : 0 < B := by positivity
  set t := (Q - 2 * m) / (4 * B) with ht
  have t0 : 0 < t := by positivity
  have et : t * (4 * B) = Q - 2 * m := div_mul_cancel₀ _ (by positivity)
  have t1 : t < 1 := by rw [ht, div_lt_one (by positivity)]; linarith
  have δ1 : δ < 1 := by rw [hδ, div_lt_one (by linarith)]; linarith
  have n0 : 0 < 1 + r + K - p - r * q := by
    have h1 : m < 1 := by nlinarith
    have h2 : p < 1 := by rw [hp]; linarith
    have h3 : r * q ≤ r := by nlinarith [show q < 1 by rw [hq]; linarith]
    linarith
  set N := (1 - t) * (1 + r + K - p - r * q) / t with hN
  have N0 : 0 < N := div_pos (mul_pos (by linarith) n0) t0
  have eN : N * t = (1 - t) * (1 + r + K - p - r * q) := div_mul_cancel₀ _ t0.ne'
  have e1 : (2 + r + K) * p + K * q = 1 := by rw [hp, hq]; linarith
  have e2 : K * p + (2 + r + K) * q = r := by rw [hp, hq]; linarith
  have eQ : (3 + K) * (p ^ 2 + q ^ 2) + 2 * K * (p * q) = Q := by rw [hp, hq, hQ]; ring
  have pq : p + q = m := by rw [hp, hq]; ring
  refine ⟨K, N, K0, N0, ![t, (1 - t) * p, (1 - t) * q], ?_, ?_⟩
  · funext i
    fin_cases i
    · simp [G₁, G₂, G₃, mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, Pi.single_apply]; linarith
    · simp [G₁, G₂, G₃, mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, Pi.single_apply]; linear_combination (1 - t) * e1
    · simp [G₁, G₂, G₃, mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, Pi.single_apply]; linear_combination (1 - t) * e2
  · have main : predMse ((1 : ℝ) • G₁ + (1 : ℝ) • G₂ + K • G₃ + diagonal ![N, 1, 1]) (((1 : ℝ) • G₁ + (1 : ℝ) • G₂ + K • G₃) *ᵥ Pi.single 0 1)
          ((Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ (((1 : ℝ) • G₁ + (1 : ℝ) • G₂ + K • G₃) *ᵥ Pi.single 0 1)) ![t, (1 - t) * p, (1 - t) * q]
        = (2 + K) + t ^ 2 * (2 + K) + t * (N * t) + 2 * t * (1 - t) * (p + q)
          + (1 - t) ^ 2 * ((3 + K) * (p ^ 2 + q ^ 2) + 2 * K * (p * q)) - 2 * t * (2 + K) - 2 * (1 - t) * (p + q) := by
      simp [G₁, G₂, G₃, predMse, mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, Pi.single_apply]; ring
    have tar : (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ (((1 : ℝ) • G₁ + (1 : ℝ) • G₂ + K • G₃) *ᵥ Pi.single 0 1) = 2 + K := by
      simp [G₁, G₂, G₃, mulVec, dotProduct, Pi.single_apply]; ring
    refine lt_of_eq_of_lt tar (lt_of_lt_of_eq ?_ main.symm)
    rw [pq, eQ]
    clear_value t Q m N K
    have h1 : 0 < t * (N * t) := by positivity
    have h2 : 0 < t ^ 2 * (2 + K) := by positivity
    have h3 : 0 < 2 * t * (1 - t) * m := by have : 0 < 1 - t := by linarith
                                            positivity
    have h4 : 0 < t ^ 2 * Q := by positivity
    have h5 : 0 < t * m := by positivity
    have h6 : 4 * (t * Q) + 4 * (t * (2 + K)) = Q - 2 * m := by rw [← et, hB]; ring
    linarith

end Core

namespace Crossed

variable {n A T : Type*} [Fintype n] [DecidableEq n] [DecidableEq A] [DecidableEq T]
  (row : n → A) (col : n → T)

/-- **Maximum principle.** What the column layer hands on through the rule is never negative in the row layer:
if `(αR + βC + D)z = βCx` with `x ≥ 0`, then `αRz ≥ 0`. -/
lemma layer_max {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {δ : n → ℝ} (hδ : ∀ i, 0 < δ i) (x z : n → ℝ)
    (x0 : ∀ i, 0 ≤ x i)
    (h : (α • Model.sameGroup row + β • Model.sameGroup col + diagonal δ) *ᵥ z
      = (β • Model.sameGroup col) *ᵥ x) (i : n) : 0 ≤ ((α • Model.sameGroup row) *ᵥ z) i := by
  have ea : ∀ k, ((α • Model.sameGroup row) *ᵥ z) k = α * ∑ m, if row k = row m then z m else 0 :=
    fun k => by rw [smul_mulVec, Pi.smul_apply, Model.sameGroup_mulVec_apply, smul_eq_mul]
  have eb : ∀ k, ((β • Model.sameGroup col) *ᵥ (x - z)) k
      = β * ∑ m, if col k = col m then x m - z m else 0 :=
    fun k => by rw [smul_mulVec, Pi.smul_apply, Model.sameGroup_mulVec_apply, smul_eq_mul]; rfl
  set a := (α • Model.sameGroup row) *ᵥ z with ha
  set b := (β • Model.sameGroup col) *ᵥ (x - z) with hb
  have hz : ∀ k, δ k * z k = b k - a k := fun k => by
    have := congrFun h k
    simp only [add_mulVec, Pi.add_apply, mulVec_diagonal] at this
    simp only [hb, mulVec_sub, Pi.sub_apply, ha]
    linarith
  have : Nonempty n := ⟨i⟩
  obtain ⟨i₁, h₁⟩ := Finite.exists_min a
  obtain ⟨i₂, h₂⟩ := Finite.exists_min b
  refine le_trans ?_ (h₁ i)
  rcases le_total (a i₁) (b i₂) with hle | hle
  · -- the smallest value is a row's: its weights are `≥ 0`
    rw [ea]
    refine mul_nonneg hα (sum_nonneg fun m _ => ?_)
    split_ifs with hm
    · have e : a m = a i₁ := by rw [ea, ea, hm]
      refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ δ m * z m) (hδ m)
      rw [hz, e]; linarith [h₂ m]
    · exact le_rfl
  · -- it is a column's
    refine le_trans ?_ hle
    rw [eb]
    refine mul_nonneg hβ (sum_nonneg fun m _ => ?_)
    split_ifs with hm
    · have e : b m = b i₂ := by rw [eb, eb, hm]
      have h3 : δ m * z m ≤ 0 := by rw [hz, e]; linarith [h₁ m]
      linarith [x0 m, nonpos_of_mul_nonpos_right h3 (hδ m)]
    · exact le_rfl

/-- **Crossed levels against the tariff, any target with weights `c ≥ 0`** (a cell, a row, a total). Independent
working noise. If the row, column and cell variances, true over working, all lie in `[σ, 2σ]`, and the true
noise `S` (any shape) is at most `2σ` times the working one, the rule is never worse than the known tariff,
any set of cells, balanced or not. -/
theorem predMse_blup_crossed_le_tariff [Fintype A] [Fintype T] {α β γ α' β' γ' σ : ℝ}
    (hα' : 0 ≤ α') (hβ' : 0 ≤ β') (hγ' : 0 ≤ γ')
    (h1 : σ * α' ≤ α) (h1' : α ≤ 2 * σ * α') (h2 : σ * β' ≤ β) (h2' : β ≤ 2 * σ * β')
    (h3 : σ * γ' ≤ γ) (h3' : γ ≤ 2 * σ * γ') {S : Matrix n n ℝ} {v : n → ℝ} (hv : ∀ i, 0 < v i)
    (hS : ∀ c : n → ℝ, c ⬝ᵥ (S *ᵥ c) ≤ 2 * σ * (c ⬝ᵥ (diagonal v *ᵥ c))) {c : n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (V0 : ℝ) :
    Core.predMse (K row col α β γ S) (levelCov row col α β γ *ᵥ c) V0
        (Core.blup (K row col α' β' γ' (diagonal v)) (0 : Matrix n (Fin 0) ℝ)
          (levelCov row col α' β' γ' *ᵥ c) 0) ≤ V0 := by
  have hd := Core.mulVec_blup_known (K_posDef row col hα' hβ' hγ' (PosDef.diagonal hv))
    (levelCov row col α' β' γ' *ᵥ c)
  have h0 : ∀ i j : n, 0 ≤ Model.sameGroup row i j := fun i j => by
    simp only [Model.sameGroup, of_apply]; split_ifs <;> norm_num
  have h0' : ∀ i j : n, 0 ≤ Model.sameGroup col i j := fun i j => by
    simp only [Model.sameGroup, of_apply]; split_ifs <;> norm_num
  have hδ : ∀ i, 0 < v i + γ' := fun i => by linarith [hv i]
  exact Core.predMse_two_layers_le_tariff (Model.sameGroup_posSemidef row)
    (Model.sameGroup_posSemidef col) h0 h0' hα' hβ' hγ' h1 h1' h2 h2' h3 h3' hv hS
    (layer_max row col hα' hβ' hδ) (layer_max col row hβ' hα' hδ) hc hd V0

end Crossed
end Credibility
