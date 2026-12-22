import Credibility.Price.SafeFit
/-!
# One cohort against the average fitted with the same working weights (Finding 136; extension)

`Price/SafeFit` shows that a single cohort can lose against the portfolio average when that average
is weighted with the working covariance `K̂ = λL + νV` itself (`Core.lt_predMse_blup_fitted_average`).
This file says for which cohorts. `r = ν/λ = k̂/k`.

* **Any covariance, any design, any target** (`Core.predMse_blup_sub_fitted_average`): with `a` the
  average's weights, `d` the rule's and `c = d - a`,
  `ν(MSE(d) - MSE(a)) = (λ - 2ν)cᵀℓ - (λ - ν)(dᵀLd - aᵀLa)`. No noise term is left.
* **Independent cohorts** (`Core.predMse_blup_le_fitted_average_iff`): cohort `j` is no worse off
  **iff** `vⱼ(1 - 2r + 2(1-r)H) ≤ τ² + ρ`, where `H = ∑ pᵢ²` measures how concentrated the average of
  the *other* cohorts is and `ρ` is that average's true variance. So only cohorts with much noise
  can lose.
* **`k̂ ≥ ¾k` is always enough** for independent cohorts, whatever the volumes, also with a common
  shock (`Core.predMse_blup_le_fitted_average`), and `3/4` is the exact border over all portfolios
  (`Core.forall_predMse_blup_le_fitted_average_iff`).
* **Correlated noise**: no such border; even `k̂ = 2k` can lose
  (`Core.lt_predMse_blup_fitted_average_of_corr`).

The working moments are given numbers, not fitted on the same data. Second moments only.
-/

open Matrix Finset

namespace Credibility
namespace Core

section general

variable {n q : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  {L V : Matrix n n ℝ} {X : Matrix n q ℝ}

/-- **The rule against its own fitted average, exactly.** `K = L + V`, `K̂ = λL + νV`, `d` the
plug-in BLUP of any target `ℓ`, `a` the average with the same working weights. The excess is read off
the weights and `L`: `ν(MSE(d) - MSE(a)) = (λ - 2ν)(d - a)ᵀℓ - (λ - ν)(dᵀLd - aᵀLa)`. -/
theorem predMse_blup_sub_fitted_average (hL : L.IsHermitian) (hV : V.IsHermitian) {lam ν : ℝ}
    (hK' : (lam • L + ν • V).PosDef) (hX : Function.Injective X.mulVec) (ℓ : n → ℝ) (v : ℝ)
    (x₀ : q → ℝ) :
    let a := blup (lam • L + ν • V) X 0 x₀
    let d := blup (lam • L + ν • V) X (lam • ℓ) x₀
    ν * (predMse (L + V) ℓ v d - predMse (L + V) ℓ v a)
      = (lam - 2 * ν) * ((d - a) ⬝ᵥ ℓ) - (lam - ν) * (d ⬝ᵥ (L *ᵥ d) - a ⬝ᵥ (L *ᵥ a)) := by
  intro a d
  set c := residK (lam • L + ν • V) X *ᵥ (lam • ℓ) with hc
  have hd : d = a + c := blup_eq_add_residK _ X _ x₀
  obtain ⟨γ, hγ⟩ := mulVec_blup_zero hK' X x₀
  have h1 : c ⬝ᵥ ((lam • L + ν • V) *ᵥ c) = lam * (c ⬝ᵥ ℓ) := by
    rw [hc, residK_quad hK' hX, dotProduct_smul, smul_eq_mul]
  have h2 : c ⬝ᵥ ((lam • L + ν • V) *ᵥ a) = 0 := by
    rw [show (lam • L + ν • V) *ᵥ a = X *ᵥ γ from hγ, dotProduct_mulVec_eq_transpose_mulVec X, hc,
      transpose_mulVec_residK hK' hX, zero_dotProduct]
  have hs : a ⬝ᵥ (L *ᵥ c) = c ⬝ᵥ (L *ᵥ a) := by
    rw [dotProduct_mulVec_eq_transpose_mulVec, ← conjTranspose_eq_transpose_of_trivial, hL.eq,
      dotProduct_comm]
  rw [hd, predMse_add_sub (hL.add hV), add_sub_cancel_left]
  simp only [add_mulVec, mulVec_add, smul_mulVec, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_eq_mul, hs] at h1 h2 ⊢
  linear_combination h1 + 2 * h2

end general

/-! ### Independent cohorts -/

section indep

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
lemma one_col_injective [Nonempty J] :
    Function.Injective (replicateCol Unit (1 : J → ℝ)).mulVec := fun u w h => by
  funext i
  simpa [mulVec, dotProduct] using congrFun h (Classical.arbitrary J)

/-- Weight `x` on cohort `j` and `1 - x` on an average `p` of the others. -/
def ownRest (j : J) (p : J → ℝ) (x : ℝ) : J → ℝ := fun i => if i = j then x else (1 - x) * p i

lemma sum_ownRest (j : J) {p : J → ℝ} (hp : ∑ i ∈ univ.erase j, p i = 1) (x : ℝ) :
    ∑ i, ownRest j p x i = 1 := by
  rw [← add_sum_erase _ _ (mem_univ j), sum_congr rfl (g := fun i => (1 - x) * p i)
    fun i hi => by simp [ownRest, ne_of_mem_erase hi], ← mul_sum, hp]
  simp [ownRest]

/-- Error of own weight `x` for cohort `j`, independent cohorts: `(1-x)²(τ² + ρ) + x²vⱼ`, with `ρ`
the variance of the others' average. -/
lemma predMse_ownRest (τ2 : ℝ) (v : J → ℝ) (j : J) (p : J → ℝ) (x : ℝ) :
    predMse (τ2 • 1 + diagonal v) (τ2 • Pi.single j 1) τ2 (ownRest j p x)
      = (1 - x) ^ 2 * (τ2 + ∑ i ∈ univ.erase j, p i ^ 2 * (τ2 + v i)) + x ^ 2 * v j := by
  have e : predMse (τ2 • 1 + diagonal v) (τ2 • Pi.single j 1) τ2 (ownRest j p x)
      = ∑ i, ownRest j p x i ^ 2 * (τ2 + v i) - 2 * (x * τ2) + τ2 := by
    simp only [predMse, add_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_single]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
    simp only [ownRest, ite_true]
    congr 2
    · exact sum_congr rfl fun i _ => by ring
    · ring
  rw [e, ← add_sum_erase _ _ (mem_univ j), sum_congr rfl
    (g := fun i => (1 - x) ^ 2 * (p i ^ 2 * (τ2 + v i)))
    fun i hi => by simp [ownRest, ne_of_mem_erase hi]; ring, ← mul_sum]
  simp only [ownRest, ite_true]
  ring

variable (τ2 r : ℝ) (v : J → ℝ) (j : J)

/-- Share of cohort `i` in the average of the cohorts other than `j`, working weights
`1/(τ² + r vᵢ)`. -/
noncomputable def othersShare (i : J) : ℝ :=
  (τ2 + r * v i)⁻¹ / ∑ m ∈ univ.erase j, (τ2 + r * v m)⁻¹

/-- `H`: how concentrated the average of the others is (`1/(J-1)` for equal volumes, `1` if one
cohort carries it). -/
noncomputable def othersConc : ℝ := ∑ i ∈ univ.erase j, othersShare τ2 r v j i ^ 2

/-- `ρ`: the true variance of the average of the others. -/
noncomputable def othersVar : ℝ := ∑ i ∈ univ.erase j, othersShare τ2 r v j i ^ 2 * (τ2 + v i)

variable {τ2 r v} [Nontrivial J]

section
variable (hτ : 0 < τ2) (hr : 0 < r) (hv : ∀ i, 0 < v i)
include hτ hr hv

lemma others_pos : 0 < ∑ m ∈ univ.erase j, (τ2 + r * v m)⁻¹ := by
  obtain ⟨i, hi⟩ := exists_ne j
  exact sum_pos (fun m _ => inv_pos.2 (add_pos hτ (mul_pos hr (hv m)))) ⟨i, by simp [hi]⟩

lemma sum_othersShare : ∑ i ∈ univ.erase j, othersShare τ2 r v j i = 1 := by
  simp only [othersShare, ← sum_div]
  exact div_self (others_pos j hτ hr hv).ne'

lemma othersConc_le_one : othersConc τ2 r v j ≤ 1 := by
  have h0 : ∀ i, 0 ≤ othersShare τ2 r v j i := fun i =>
    div_nonneg (inv_pos.2 (add_pos hτ (mul_pos hr (hv i)))).le (others_pos j hτ hr hv).le
  rw [← sum_othersShare j hτ hr hv]
  refine sum_le_sum fun i hi => ?_
  have h1 : othersShare τ2 r v j i ≤ 1 :=
    (single_le_sum (fun i _ => h0 i) hi).trans_eq (sum_othersShare j hτ hr hv)
  nlinarith [h0 i]

omit [Nontrivial J] hr in
lemma othersVar_nonneg : 0 ≤ othersVar τ2 r v j :=
  sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (add_pos hτ (hv i)).le

/-- True and working variance of the others' average: `rρ + (1-r)τ²H = 1/∑ŵᵢ`. -/
lemma othersVar_working : r * othersVar τ2 r v j + (1 - r) * τ2 * othersConc τ2 r v j
    = (∑ m ∈ univ.erase j, (τ2 + r * v m)⁻¹)⁻¹ := by
  set W := ∑ m ∈ univ.erase j, (τ2 + r * v m)⁻¹ with hW
  have hW0 : W ≠ 0 := (others_pos j hτ hr hv).ne'
  have e : ∀ i, r * (othersShare τ2 r v j i ^ 2 * (τ2 + v i))
      + (1 - r) * τ2 * othersShare τ2 r v j i ^ 2 = (τ2 + r * v i)⁻¹ / W ^ 2 := fun i => by
    have : τ2 + r * v i ≠ 0 := (add_pos hτ (mul_pos hr (hv i))).ne'
    rw [othersShare, ← hW]; field_simp; ring
  rw [othersVar, othersConc, mul_sum, mul_sum, ← sum_add_distrib, sum_congr rfl fun i _ => e i,
    ← sum_div, ← hW]
  field_simp

/-- The average and the rule put the *same* relative weights on the other cohorts. With
`A = 1/∑ŵᵢ` over the others and `t ∈ {0, τ²}`: own weight `(t + A)/(τ² + r vⱼ + A)`. -/
lemma blup_eq_ownRest (t : ℝ) :
    blup (τ2 • 1 + r • diagonal v) (replicateCol Unit 1) (t • Pi.single j 1) 1
      = ownRest j (othersShare τ2 r v j)
          ((t + (∑ m ∈ univ.erase j, (τ2 + r * v m)⁻¹)⁻¹)
            / (τ2 + r * v j + (∑ m ∈ univ.erase j, (τ2 + r * v m)⁻¹)⁻¹)) := by
  have hK' : (τ2 • 1 + r • diagonal v : Matrix J J ℝ).PosDef :=
    (PosDef.one.smul hτ).add ((PosDef.diagonal hv).smul hr)
  have hW := others_pos j hτ hr hv
  set W := ∑ m ∈ univ.erase j, (τ2 + r * v m)⁻¹ with hWd
  have hj : 0 < τ2 + r * v j := add_pos hτ (mul_pos hr (hv j))
  have hD : 0 < τ2 + r * v j + W⁻¹ := add_pos hj (inv_pos.2 hW)
  set x := (t + W⁻¹) / (τ2 + r * v j + W⁻¹) with hx
  have hxD : x * (τ2 + r * v j + W⁻¹) = t + W⁻¹ := div_mul_cancel₀ _ hD.ne'
  refine (eq_blup_of_normal (c := fun _ => (1 - x) * W⁻¹) hK' one_col_injective _ _ ?_ ?_).symm
  · funext i
    have hi : τ2 + r * v i ≠ 0 := (add_pos hτ (mul_pos hr (hv i))).ne'
    have e1 : (replicateCol Unit (1 : J → ℝ) *ᵥ fun _ => (1 - x) * W⁻¹) i = (1 - x) * W⁻¹ := by
      simp [mulVec, dotProduct]
    simp only [e1, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      mulVec_diagonal, smul_eq_mul, ownRest, Pi.single_apply]
    split_ifs with h
    · subst h; linear_combination hxD
    · rw [othersShare, ← hWd]; field_simp; ring
  · funext i
    have := sum_ownRest j (sum_othersShare j hτ hr hv) x
    simpa [mulVec, dotProduct] using this

/-- **For which cohorts the rule loses to its own fitted average** (independent cohorts,
`r = k̂/k`): cohort `j` is no worse off **iff** `vⱼ(1 - 2r + 2(1-r)H) ≤ τ² + ρ`. -/
theorem predMse_blup_le_fitted_average_iff :
    predMse (τ2 • 1 + diagonal v) (τ2 • Pi.single j 1) τ2
        (blup (τ2 • 1 + r • diagonal v) (replicateCol Unit 1) (τ2 • Pi.single j 1) 1)
      ≤ predMse (τ2 • 1 + diagonal v) (τ2 • Pi.single j 1) τ2
        (blup (τ2 • 1 + r • diagonal v) (replicateCol Unit 1) 0 1)
      ↔ v j * (1 - 2 * r + 2 * (1 - r) * othersConc τ2 r v j) ≤ τ2 + othersVar τ2 r v j := by
  have h0 := blup_eq_ownRest j hτ hr hv 0
  rw [zero_smul] at h0
  rw [blup_eq_ownRest j hτ hr hv τ2, h0, predMse_ownRest, predMse_ownRest]
  have hA := othersVar_working j hτ hr hv
  have hA0 := inv_pos.2 (others_pos j hτ hr hv)
  set A := (∑ m ∈ univ.erase j, (τ2 + r * v m)⁻¹)⁻¹
  change (1 - _) ^ 2 * (τ2 + othersVar τ2 r v j) + _ ≤
    (1 - _) ^ 2 * (τ2 + othersVar τ2 r v j) + _ ↔ _
  set R := othersVar τ2 r v j
  set H := othersConc τ2 r v j
  have hD : 0 < τ2 + r * v j + A := by have := mul_pos hr (hv j); linarith
  have e : (1 - (τ2 + A) / (τ2 + r * v j + A)) ^ 2 * (τ2 + R)
        + ((τ2 + A) / (τ2 + r * v j + A)) ^ 2 * v j
      - ((1 - (0 + A) / (τ2 + r * v j + A)) ^ 2 * (τ2 + R)
        + ((0 + A) / (τ2 + r * v j + A)) ^ 2 * v j)
      = τ2 ^ 2 / (τ2 + r * v j + A) ^ 2
        * (v j * (1 - 2 * r + 2 * (1 - r) * H) - (τ2 + R)) := by
    field_simp
    linear_combination (-2 * v j * τ2) * hA
  have hp : 0 < τ2 ^ 2 / (τ2 + r * v j + A) ^ 2 := by positivity
  rw [← sub_nonpos, e, ← sub_nonpos (a := v j * _)]
  exact ⟨fun h => nonpos_of_mul_nonpos_right h hp,
    fun h => mul_nonpos_of_nonneg_of_nonpos hp.le h⟩

/-- **`k` understated by at most a quarter: never worse than the fitted average**, for every one of
the independent cohorts, whatever the volumes. A common shock with true variance `s` and working
variance `s'` changes nothing. -/
theorem predMse_blup_le_fitted_average (h : 3 / 4 ≤ r) {s s' : ℝ} (hs' : 0 ≤ s') :
    predMse (τ2 • 1 + diagonal v + s • vecMulVec 1 1) (τ2 • Pi.single j 1) τ2
        (blup (τ2 • 1 + r • diagonal v + s' • vecMulVec 1 1) (replicateCol Unit 1)
          (τ2 • Pi.single j 1) 1)
      ≤ predMse (τ2 • 1 + diagonal v + s • vecMulVec 1 1) (τ2 • Pi.single j 1) τ2
        (blup (τ2 • 1 + r • diagonal v + s' • vecMulVec 1 1) (replicateCol Unit 1) 0 1) := by
  have hK' : (τ2 • 1 + r • diagonal v : Matrix J J ℝ).PosDef :=
    (PosDef.one.smul hτ).add ((PosDef.diagonal hv).smul hr)
  have e1 : (1 : J → ℝ) = replicateCol Unit (1 : J → ℝ) *ᵥ (1 : Unit → ℝ) := by
    funext i; simp [mulVec, dotProduct]
  have hb : ∀ ℓ : J → ℝ, blup (τ2 • 1 + r • diagonal v + s' • vecMulVec 1 1)
      (replicateCol Unit 1) ℓ 1 = blup (τ2 • 1 + r • diagonal v) (replicateCol Unit 1) ℓ 1 :=
    fun ℓ => by
      have := blup_add_rankOne_of_mem_range hK' one_col_injective ℓ 1 1 hs'
      rwa [← e1] at this
  have hd : ∀ ℓ : J → ℝ, (1 : J → ℝ) ⬝ᵥ blup (τ2 • 1 + r • diagonal v) (replicateCol Unit 1) ℓ 1
      = 1 := fun ℓ => by
    have := dotProduct_blup_mem_range hK' one_col_injective ℓ 1 1
    rw [← e1] at this
    simpa using this
  rw [hb, hb, predMse_add_rankOne, predMse_add_rankOne, hd, hd, add_le_add_iff_right,
    predMse_blup_le_fitted_average_iff j hτ hr hv]
  have hH1 := othersConc_le_one j hτ hr hv
  have hH0 : 0 ≤ othersConc τ2 r v j := sum_nonneg fun i _ => sq_nonneg _
  have hR := othersVar_nonneg (r := r) j hτ hv
  have h2 : 1 - 2 * r + 2 * (1 - r) * othersConc τ2 r v j ≤ 0 := by
    rcases le_total r 1 with h1 | h1
    · nlinarith [mul_le_mul_of_nonneg_left hH1 (sub_nonneg.2 h1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) hH0]
  nlinarith [mul_nonneg (hv j).le (neg_nonneg.2 h2)]

/-- **Inside the factor two** (`k̂ ≥ k/2`): a cohort with `vⱼH ≤ τ²` is no worse off. Since `1/H` is
the effective number of other cohorts, the cohort's `k/n` may be as large as that number. -/
theorem predMse_blup_le_fitted_average_of_conc (h : 1 / 2 ≤ r)
    (hj : v j * othersConc τ2 r v j ≤ τ2) :
    predMse (τ2 • 1 + diagonal v) (τ2 • Pi.single j 1) τ2
        (blup (τ2 • 1 + r • diagonal v) (replicateCol Unit 1) (τ2 • Pi.single j 1) 1)
      ≤ predMse (τ2 • 1 + diagonal v) (τ2 • Pi.single j 1) τ2
        (blup (τ2 • 1 + r • diagonal v) (replicateCol Unit 1) 0 1) := by
  rw [predMse_blup_le_fitted_average_iff j hτ hr hv]
  have hH0 : 0 ≤ othersConc τ2 r v j := sum_nonneg fun i _ => sq_nonneg _
  have hR := othersVar_nonneg (r := r) j hτ hv
  have h1 := mul_nonneg (hv j).le hH0
  nlinarith [mul_nonneg (hv j).le (sub_nonneg.2 h), mul_nonneg h1 (sub_nonneg.2 h)]

end
end indep

/-- **Three quarters is exact.** Independent cohorts: the rule is no worse than the average with the
same working weights for every cohort of every two-cohort portfolio **iff** `k̂/k ≥ 3/4`; for larger
portfolios `3/4` is still enough (`predMse_blup_le_fitted_average`). -/
theorem forall_predMse_blup_le_fitted_average_iff {τ2 r : ℝ} (hτ : 0 < τ2) (hr : 0 < r) :
    (∀ (v : Fin 2 → ℝ), (∀ i, 0 < v i) → ∀ j,
      predMse (τ2 • 1 + diagonal v) (τ2 • Pi.single j 1) τ2
          (blup (τ2 • 1 + r • diagonal v) (replicateCol Unit 1) (τ2 • Pi.single j 1) 1)
        ≤ predMse (τ2 • 1 + diagonal v) (τ2 • Pi.single j 1) τ2
          (blup (τ2 • 1 + r • diagonal v) (replicateCol Unit 1) 0 1)) ↔ 3 / 4 ≤ r := by
  constructor
  · intro h
    by_contra! hlt
    have h3 : 0 < 3 - 4 * r := by linarith
    set x := (2 * τ2 + 2) / (3 - 4 * r) with hx
    have hx0 : 0 < x := by positivity
    have hv : ∀ i, 0 < (![x, 1] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> simp [hx0]
    have h1 := (predMse_blup_le_fitted_average_iff 0 hτ hr hv).1 (h _ hv 0)
    have hu : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hp : (τ2 + r)⁻¹ / (τ2 + r)⁻¹ = 1 := div_self (by positivity)
    simp only [othersConc, othersVar, othersShare, hu, sum_singleton, cons_val_zero, cons_val_one,
      mul_one, hp, one_pow, one_mul] at h1
    have h2 : x * (3 - 4 * r) = 2 * τ2 + 2 := div_mul_cancel₀ _ h3.ne'
    nlinarith
  · intro h v hv j
    have := predMse_blup_le_fitted_average j hτ hr hv h (s := 0) (s' := 0) le_rfl
    simpa only [zero_smul, add_zero] using this

/-- **Correlated noise has no such border.** Two cohorts, `τ² = 1`, noise `[9, 11; 11, 14]` with the
right pattern and `k` *over*stated by two: cohort 1 has MSE `151/16`, the average with the same
working weights `149/16`. (That average puts a negative weight on cohort 2.) -/
theorem lt_predMse_blup_fitted_average_of_corr :
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![9, 11; 11, 14]
    let X : Matrix (Fin 2) Unit ℝ := replicateCol Unit 1
    let e : Fin 2 → ℝ := ![1, 0]
    V.PosDef ∧ predMse (L + V) e 1 (blup (L + (2 : ℝ) • V) X 0 1)
      < predMse (L + V) e 1 (blup (L + (2 : ℝ) • V) X e 1) := by
  intro L V X e
  have hV : V.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> simp [V])
      fun x hx => ?_
    have h0 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h; exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])
    simp only [star_trivial, V, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
    rcases h0 with h | h
    · nlinarith [sq_nonneg (11 * x 0 + 14 * x 1), pow_pos (abs_pos.2 h) 2, sq_abs (x 0)]
    · nlinarith [sq_nonneg (9 * x 0 + 11 * x 1), pow_pos (abs_pos.2 h) 2, sq_abs (x 1)]
  have hK' : (L + (2 : ℝ) • V).PosDef := PosDef.one.add (hV.smul two_pos)
  have h1 : (![7 / 4, -3 / 4] : Fin 2 → ℝ) = blup (L + (2 : ℝ) • V) X 0 1 := by
    refine eq_blup_of_normal hK' one_col_injective _ _ (c := fun _ => 67 / 4) ?_ ?_
    · funext i; fin_cases i <;> simp [L, V, mulVec, dotProduct] <;> norm_num
    · funext i; simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have h2 : (![2, -1] : Fin 2 → ℝ) = blup (L + (2 : ℝ) • V) X e 1 := by
    refine eq_blup_of_normal hK' one_col_injective _ _ (c := fun _ => 15) ?_ ?_
    · funext i; fin_cases i <;> simp [L, V, e, mulVec, dotProduct] <;> norm_num
    · funext i; simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨hV, ?_⟩
  rw [← h1, ← h2]
  simp [predMse, L, V, e, mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

end Core
end Credibility
