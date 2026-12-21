import Credibility.Core.Blup
import Credibility.Models.Model
/-!
# The cost of aggregating cells to cohort means

The thesis predicts the level `μₖ` from the cohort means `μ̂ⱼ = Σₜ aⱼₜ μⱼₜ` (eq. (22), weights
eq. (23)). The cells `μⱼₜ` themselves, `J·T` numbers with covariance `K̄` of eq. (16)
(`cellCov`), could do better: when volume shares move over time, a cell-level predictor can
weight each period differently in each cohort and so hedge the period's correlated noise.

* `predMse_cohortMeans_eq_cells_add`: any unbiased rule on the cohort means loses against the
  best predictor from the cells exactly `(Ac - d*)ᵀK̄(Ac - d*)` (`A` the aggregation; Handbook
  `res:blup`).
* `cellCov_posDef`: `K̄ ≻ 0` when `ρ ≻ 0` (`ρ ⪰ 0` is not enough for the cells).
* `blup_cells_eq_aggMat_mulVec_blupWeight`, `predMse_blupWeight_eq_cells`: the loss is zero, and
  the cell-level best predictor *is* the thesis's best predictor on the cohort means, whenever
  `σᵢₜ/σⱼₜ` does not depend on `t` for every pair with `ρᵢⱼ ≠ 0`. This covers both cases of the
  conjecture: uncorrelated cohorts (`ρᵢⱼ = 0`, `i ≠ j`), and proportional volumes
  `wⱼₜ = uⱼpₜ` with `σⱼₜ² = sⱼ²/wⱼₜ` (then `σᵢₜ/σⱼₜ = (sᵢ/sⱼ)√(uⱼ/uᵢ)`).

The proof is the lifting lemma `Core.blup_eq_mulVec_blup_aggregate`: under the condition,
`K̄A` is constant over the periods of each cohort, so it lies in the range of the cohort
indicator, as do the target covariances `τ²δⱼₖ` and the design `1`.

* For any cell covariance and any cohort weights (`Core.cohortAgg`, `Core.cohortTarget`):
  `Core.blup_cells_eq_cohortAgg_mulVec_iff` is the exact test for one target (article 3,
  Theorem 3.1(iii)): the best rule on the cohort means `c*` loses nothing iff `K̄(Ac*)` is constant
  over each cohort's periods; `Core.blup_cells_eq_cohortAgg_mulVec` the sufficient condition for
  every target (`K̄A` constant over periods). `predMse_blupWeight_eq_cells_iff` is the test for
  the thesis's model, stated as a price. The common-shock model is `Models/ShockCells.lean`.
* The converse for every target (Finding 120): `Core.mul_eq_of_blup_eq_mulVec_blup_aggregate`
  (any aggregation with `AᵀB = 1`; the `J` levels span every target in the range of `B`, then the
  general `Core.blup_eq_mulVec_blup_aggregate_forall_iff`, article 3, Theorem 3.1(iv)),
  `Core.blup_cells_eq_cohortAgg_mulVec_forall_iff`: lossless for
  every `μₖ` iff `K̄A` is constant over periods; for the thesis's model
  `blup_cells_eq_aggMat_mulVec_blupWeight_iff` (iff `σᵢₜ/σⱼₜ` is flat for correlated pairs,
  `cellCov_mul_aggMat_const_iff`). One target is not enough in general (Finding 120).
-/

open Finset Matrix

namespace Credibility.Core

/-! ### Lossless for every target: the converse

For any `K̄ ≻ 0`: if aggregation loses nothing for every target level, the covariance `KA` lies in
the range of `B`. -/

section Converse

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Lossless for every target forces `KA = B(AᵀKA)`** (Finding 120). Take aggregated data `Aᵀx`
with `AᵀB = 1` and one common mean `1 = B1`, and targets with covariances `ℓₖ = B(τ²eₖ)`,
`τ² ≠ 0` (a cohort level `μₖ`: cells `B`, cohort means `A`). If the best predictor from `x` is
the lifted best one from `Aᵀx` for *every* `k`, then `KA` lies in the range of `B`. Proof: the gap
between the two predictors is linear in the target and its mean and ignores a multiple of `1`
added to the target (`blup_add_mulVec`); the `k` targets sum to `τ²1` with mean `|m|`, so the mean
alone is lossless, then every `eₖ`, then every target in the range of `B`, and
`blup_eq_mulVec_blup_aggregate_forall_iff` gives `KA = BM`. -/
theorem mul_eq_of_blup_eq_mulVec_blup_aggregate [Nonempty m] {K : Matrix n n ℝ} (hK : K.PosDef) {A B : Matrix n m ℝ}
    (hAB : Aᵀ * B = 1) (hB : B *ᵥ 1 = 1) {τ2 : ℝ} (hτ : τ2 ≠ 0)
    (h : ∀ k, blup K (replicateCol Unit (1 : n → ℝ)) (B *ᵥ (τ2 • (1 : Matrix m m ℝ)) k) 1
      = A *ᵥ blup (Aᵀ * K * A) (replicateCol Unit (1 : m → ℝ)) ((τ2 • (1 : Matrix m m ℝ)) k) 1) :
    K * A = B * (Aᵀ * K * A) := by
  have hn : Nonempty n := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := congrFun (congrFun hAB (Classical.arbitrary m)) (Classical.arbitrary m)
    simp [Matrix.mul_apply] at this
  have hA : Function.Injective A.mulVec := by
    intro u w huw
    have e : ∀ x, x = (Aᵀ * B)ᵀ *ᵥ x := fun x => by rw [hAB, transpose_one, one_mulVec]
    rw [e u, e w, transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, huw]
  set X := replicateCol Unit (1 : n → ℝ) with hX
  set X' := replicateCol Unit (1 : m → ℝ) with hX'
  set M := Aᵀ * K * A with hMdef
  have hM : M.PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same hA
  have hXB : X = B * X' := by
    ext x u
    simpa [hX, hX', replicateCol, Matrix.mul_apply, mulVec, dotProduct] using (congrFun hB x).symm
  have hAX : Aᵀ * X = X' := by rw [hXB, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  -- the gap between the two predictors is linear in the target and its mean
  let D : (m → ℝ) × (Unit → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun p => blup K X (B *ᵥ p.1) p.2 - A *ᵥ blup M X' p.1 p.2
      map_add' := fun p p' => by
        have h1 := blup_smul_add K X 1 (B *ᵥ p.1) (B *ᵥ p'.1) p.2 p'.2
        have h2 := blup_smul_add M X' 1 p.1 p'.1 p.2 p'.2
        simp only [one_smul] at h1 h2
        simp only [Prod.fst_add, Prod.snd_add, mulVec_add, h1, h2]
        abel
      map_smul' := fun r p => by
        have h1 := blup_smul_add K X r (B *ᵥ p.1) 0 p.2 0
        have h2 := blup_smul_add M X' r p.1 0 p.2 0
        have z1 : blup K X 0 0 = 0 := by simp [blup]
        have z2 : blup M X' 0 0 = 0 := by simp [blup]
        simp only [add_zero, z1, z2] at h1 h2
        simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, h1, h2, RingHom.id_apply,
          smul_sub] }
  have hD : ∀ l x, D (l, x) = blup K X (B *ᵥ l) x - A *ᵥ blup M X' l x := fun _ _ => rfl
  -- adding the design to the target changes neither predictor
  have hinv : ∀ w x, D (X' *ᵥ w, x) = D (0, x) := by
    intro w x
    have hBX : B *ᵥ (X' *ᵥ w) = 0 + X *ᵥ w := by rw [zero_add, hXB, mulVec_mulVec]
    rw [hD, hD, hBX, blup_add_mulVec hK (hX ▸ replicateCol_one_mulVec_injective),
      ← zero_add (X' *ᵥ w), blup_add_mulVec hM (hX' ▸ replicateCol_one_mulVec_injective),
      mulVec_zero]
  have hk : ∀ k, D ((τ2 • (1 : Matrix m m ℝ)) k, 1) = 0 := fun k => by rw [hD, h k, sub_self]
  -- summing the targets: the mean alone (`ℓ = 0`, `x₀ = 1`) is lossless
  have h01 : D (0, 1) = 0 := by
    have hs : ∑ k, ((τ2 • (1 : Matrix m m ℝ)) k, (1 : Unit → ℝ))
        = (X' *ᵥ fun _ => τ2, (Fintype.card m : ℝ) • (1 : Unit → ℝ)) := by
      ext i
      · simp only [Prod.fst_sum]
        change (∑ k : m, (fun j => (τ2 • (1 : Matrix m m ℝ)) k j)) i = _
        rw [Finset.sum_apply]
        simp [Matrix.one_apply, hX', replicateCol, mulVec, dotProduct]
      · simp [Prod.snd_sum, Finset.sum_apply]
    have := map_sum D (fun k => ((τ2 • (1 : Matrix m m ℝ)) k, (1 : Unit → ℝ))) univ
    rw [hs, hinv, Finset.sum_eq_zero fun k _ => hk k] at this
    have e : ((0 : m → ℝ), (Fintype.card m : ℝ) • (1 : Unit → ℝ))
        = (Fintype.card m : ℝ) • ((0 : m → ℝ), (1 : Unit → ℝ)) := by simp
    rw [e, map_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  -- then each `ℓ = eₖ` with mean `0`, and by linearity every target
  have hD0 : D = 0 := by
    apply LinearMap.prod_ext
    · refine LinearMap.pi_ext fun k r => ?_
      have e : ((τ2 • (1 : Matrix m m ℝ)) k, (1 : Unit → ℝ))
          = τ2 • (Pi.single k 1, 0) + ((0 : m → ℝ), (1 : Unit → ℝ)) := by
        ext i <;> simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      have h1 := hk k
      rw [e, map_add, h01, add_zero, map_smul] at h1
      have h2 := (smul_eq_zero.1 h1).resolve_left hτ
      have e2 : ((Pi.single k r : m → ℝ), (0 : Unit → ℝ)) = r • (Pi.single k 1, 0) := by
        ext i <;> simp [Pi.single_apply]
      simp only [LinearMap.coe_comp, LinearMap.coe_inl, Function.comp_apply, LinearMap.zero_apply]
      rw [e2, map_smul, h2, smul_zero]
    · refine LinearMap.pi_ext fun u r => ?_
      have e2 : ((0 : m → ℝ), (Pi.single u r : Unit → ℝ)) = r • ((0 : m → ℝ), (1 : Unit → ℝ)) := by
        ext i
        · simp
        · simp [Subsingleton.elim i u]
      simp only [LinearMap.coe_comp, LinearMap.coe_inr, Function.comp_apply, LinearMap.zero_apply]
      rw [e2, map_smul, h01, smul_zero]
  have hall : ∀ (l : m → ℝ) (x₀ : Unit → ℝ), blup K X (B *ᵥ l) x₀
      = A *ᵥ blup (Aᵀ * K * A) (Aᵀ * X) (Aᵀ *ᵥ (B *ᵥ l)) x₀ := by
    intro l x₀
    rw [hAX, mulVec_mulVec, hAB, one_mulVec, ← sub_eq_zero, ← hD, hD0, LinearMap.zero_apply]
  obtain ⟨M', hKA⟩ := (blup_eq_mulVec_blup_aggregate_forall_iff hK
    (hX ▸ replicateCol_one_mulVec_injective) hXB (by rw [hAB]; exact isUnit_one)).1 hall
  have : M = M' := by rw [hMdef, Matrix.mul_assoc, hKA, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  rw [this, hKA]

end Converse

/-! ### Cohort means of a `J × T` grid of cells, for any cell covariance -/

section CohortAgg

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]

/-- The aggregation to cohort means with weights `a`: `μ̂ⱼ = Σₜ aⱼₜ μⱼₜ = (Aᵀμ)ⱼ`, eq. (22). -/
def cohortAgg (a : J → T → ℝ) : Matrix (J × T) J ℝ := fun x j => if x.1 = j then a j x.2 else 0

/-- The cohort indicator: cell `(i, t)` belongs to cohort `i`. -/
def cohortInd : Matrix (J × T) J ℝ := fun x j => if x.1 = j then 1 else 0

/-- `cov(μⱼₜ, μₖ) = τ²δⱼₖ`: the covariances of the cells with the target level `μₖ`. -/
def cohortTarget (τ2 : ℝ) (k : J) : J × T → ℝ := fun x => τ2 * if x.1 = k then 1 else 0

omit [Fintype T] [DecidableEq T] in
lemma cohortInd_mulVec_apply (g : J → ℝ) (x : J × T) :
    ((cohortInd : Matrix (J × T) J ℝ) *ᵥ g) x = g x.1 := by
  rw [mulVec, dotProduct, Finset.sum_eq_single x.1
    (fun b _ hb => by simp [cohortInd, Ne.symm hb]) (by simp)]
  simp [cohortInd]

omit [Fintype T] [DecidableEq T] in
/-- A cell vector lies in the range of the cohort indicator iff it is constant over each
cohort's periods. -/
lemma exists_eq_cohortInd_mulVec_iff [Nonempty T] (v : J × T → ℝ) :
    (∃ g, v = (cohortInd : Matrix (J × T) J ℝ) *ᵥ g) ↔ ∀ i t s, v (i, t) = v (i, s) := by
  constructor
  · rintro ⟨g, rfl⟩ i t s
    simp [cohortInd_mulVec_apply]
  · intro h
    refine ⟨fun i => v (i, Classical.arbitrary T), funext fun x => ?_⟩
    rw [cohortInd_mulVec_apply]
    exact h x.1 x.2 _

omit [DecidableEq T] in
/-- `AᵀB = 1` when the weights of each cohort sum to one. -/
lemma cohortAgg_transpose_mul_cohortInd {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1) :
    (cohortAgg a)ᵀ * (cohortInd : Matrix (J × T) J ℝ) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, cohortAgg, cohortInd,
    mul_ite, mul_one, mul_zero]
  by_cases h : i = j
  · subst h; simp [ha]
  · simp [Matrix.one_apply_ne h]
    intro h'; exact absurd h'.symm h

omit [Fintype T] [DecidableEq T] in
lemma cohortTarget_eq (τ2 : ℝ) (k : J) :
    (cohortTarget τ2 k : J × T → ℝ)
      = (cohortInd : Matrix (J × T) J ℝ) *ᵥ (τ2 • (1 : Matrix J J ℝ)) k := by
  funext x
  rw [cohortInd_mulVec_apply]
  by_cases h : x.1 = k
  · simp [cohortTarget, h]
  · simp [cohortTarget, h, Matrix.one_apply_ne (Ne.symm h)]

omit [Fintype T] [DecidableEq T] in
lemma replicateCol_one_eq_cohortInd_mul :
    replicateCol Unit (1 : J × T → ℝ)
      = (cohortInd : Matrix (J × T) J ℝ) * replicateCol Unit (1 : J → ℝ) := by
  refine Matrix.ext fun x u => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single x.1 (fun b _ hb => by simp [cohortInd, Ne.symm hb])
    (by simp)]
  simp [cohortInd, replicateCol]

omit [DecidableEq T] in
/-- `Aᵀℓ = τ²eₖ`: the cohort means covary with `μₖ` as in the thesis, `L = τ²I`. -/
lemma cohortAgg_transpose_mulVec_cohortTarget {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1)
    (τ2 : ℝ) (k : J) :
    (cohortAgg a)ᵀ *ᵥ cohortTarget τ2 k = (τ2 • (1 : Matrix J J ℝ)) k := by
  rw [cohortTarget_eq, mulVec_mulVec, cohortAgg_transpose_mul_cohortInd ha, one_mulVec]

omit [DecidableEq T] in
/-- `Aᵀ1 = 1`. -/
lemma cohortAgg_transpose_mul_replicateCol {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1) :
    (cohortAgg a)ᵀ * replicateCol Unit (1 : J × T → ℝ) = replicateCol Unit (1 : J → ℝ) := by
  rw [replicateCol_one_eq_cohortInd_mul, ← Matrix.mul_assoc, cohortAgg_transpose_mul_cohortInd ha,
    Matrix.one_mul]

omit [DecidableEq T] in
/-- The aggregation `A` is injective (`AᵀB = 1`). -/
lemma cohortAgg_mulVec_injective {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1) :
    Function.Injective (cohortAgg a).mulVec := by
  intro u v h
  have e : ∀ w, ((cohortAgg a)ᵀ * (cohortInd : Matrix (J × T) J ℝ))ᵀ *ᵥ w
      = (cohortInd : Matrix (J × T) J ℝ)ᵀ *ᵥ (cohortAgg a *ᵥ w) := fun w => by
    rw [transpose_mul, transpose_transpose, mulVec_mulVec]
  have hu := e u
  have hv := e v
  rw [cohortAgg_transpose_mul_cohortInd ha, transpose_one, one_mulVec] at hu hv
  rw [hu, hv, h]

/-- **The exact test for cohort means** (article 3, Theorem 3.1(iii)): for any cell covariance
`K̄ ≻ 0` and cohort weights summing to one, the best predictor of `μₖ` on the cohort means `c*`,
spread over the cells as `Ac*`, is the best predictor from the cells iff `K̄(Ac*)` is constant
over each cohort's periods. -/
theorem blup_cells_eq_cohortAgg_mulVec_iff [Nonempty T] {K : Matrix (J × T) (J × T) ℝ}
    (hK : K.PosDef) {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1) (τ2 : ℝ) (k : J) :
    blup K (replicateCol Unit (1 : J × T → ℝ)) (cohortTarget τ2 k) 1
        = cohortAgg a *ᵥ blup ((cohortAgg a)ᵀ * K * cohortAgg a) (replicateCol Unit (1 : J → ℝ))
          ((τ2 • (1 : Matrix J J ℝ)) k) 1
      ↔ ∀ i t s, (K *ᵥ (cohortAgg a *ᵥ blup ((cohortAgg a)ᵀ * K * cohortAgg a)
            (replicateCol Unit (1 : J → ℝ)) ((τ2 • (1 : Matrix J J ℝ)) k) 1)) (i, t)
          = (K *ᵥ (cohortAgg a *ᵥ blup ((cohortAgg a)ᵀ * K * cohortAgg a)
            (replicateCol Unit (1 : J → ℝ)) ((τ2 • (1 : Matrix J J ℝ)) k) 1)) (i, s) := by
  have : Nonempty J := ⟨k⟩
  have h := blup_eq_mulVec_blup_aggregate_iff hK replicateCol_one_mulVec_injective
    (cohortTarget τ2 k) 1 (cohortTarget_eq τ2 k) replicateCol_one_eq_cohortInd_mul
    (A := cohortAgg a) (by rw [cohortAgg_transpose_mul_cohortInd ha]; exact isUnit_one)
  rw [cohortAgg_transpose_mul_replicateCol ha, cohortAgg_transpose_mulVec_cohortTarget ha] at h
  rw [h, exists_eq_cohortInd_mulVec_iff]

/-- **Cohort means are free when `K̄A` is constant over periods** (article 3, Corollary 3.2):
then the best predictor of every `μₖ` from the cells is the best one on the cohort means,
lifted. -/
theorem blup_cells_eq_cohortAgg_mulVec [Nonempty T] {K : Matrix (J × T) (J × T) ℝ}
    (hK : K.PosDef) {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1)
    (hconst : ∀ i t s j, (K * cohortAgg a) (i, t) j = (K * cohortAgg a) (i, s) j)
    (τ2 : ℝ) (k : J) :
    blup K (replicateCol Unit (1 : J × T → ℝ)) (cohortTarget τ2 k) 1
      = cohortAgg a *ᵥ blup ((cohortAgg a)ᵀ * K * cohortAgg a) (replicateCol Unit (1 : J → ℝ))
          ((τ2 • (1 : Matrix J J ℝ)) k) 1 := by
  refine (blup_cells_eq_cohortAgg_mulVec_iff hK ha τ2 k).2 fun i t s => ?_
  rw [mulVec_mulVec]
  simp only [mulVec, dotProduct, hconst i t s]

/-- **Cohort means are free for every target iff `K̄A` is constant over periods** (Finding 120;
article 3, Corollary 3.2 and its converse): for any cell covariance `K̄ ≻ 0`, cohort weights
summing to one and `τ² ≠ 0`, the best predictor on the cohort means loses nothing for every
target level `μₖ` iff `(K̄A)₍ᵢ,ₜ₎ⱼ` does not depend on `t`. One target is not enough (Finding 120). -/
theorem blup_cells_eq_cohortAgg_mulVec_forall_iff [Nonempty T] [Nonempty J]
    {K : Matrix (J × T) (J × T) ℝ} (hK : K.PosDef) {a : J → T → ℝ} (ha : ∀ j, ∑ t, a j t = 1)
    {τ2 : ℝ} (hτ : τ2 ≠ 0) :
    (∀ k, blup K (replicateCol Unit (1 : J × T → ℝ)) (cohortTarget τ2 k) 1
        = cohortAgg a *ᵥ blup ((cohortAgg a)ᵀ * K * cohortAgg a) (replicateCol Unit (1 : J → ℝ))
          ((τ2 • (1 : Matrix J J ℝ)) k) 1)
      ↔ ∀ i t s j, (K * cohortAgg a) (i, t) j = (K * cohortAgg a) (i, s) j := by
  refine ⟨fun h i t s j => ?_, fun h k => blup_cells_eq_cohortAgg_mulVec hK ha h τ2 k⟩
  have hB : (cohortInd : Matrix (J × T) J ℝ) *ᵥ 1 = 1 := funext fun x => by
    rw [cohortInd_mulVec_apply]; rfl
  have hKA := mul_eq_of_blup_eq_mulVec_blup_aggregate hK (cohortAgg_transpose_mul_cohortInd ha)
    hB hτ fun k => by rw [← cohortTarget_eq]; exact h k
  rw [hKA, Matrix.mul_apply, Matrix.mul_apply]
  simp [cohortInd]

end CohortAgg

end Credibility.Core

namespace Credibility.Model

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
variable (M : Model J T)

/-- The covariance `K̄` of the cells `μⱼₜ`, eq. (16), as a matrix over `J × T`. -/
def cellCov : Matrix (J × T) (J × T) ℝ := fun x y => M.obsCov x.1 y.1 x.2 y.2

/-- The aggregation to cohort means with the thesis's weights, eq. (22)-(23). -/
noncomputable def aggMat : Matrix (J × T) J ℝ := Core.cohortAgg M.a

/-- `cov(μⱼₜ, μₖ) = τ²δⱼₖ`: the covariances of the cells with the target level `μₖ`. -/
def cellTarget (k : J) : J × T → ℝ := Core.cohortTarget M.τ2 k

omit [Fintype J] [DecidableEq J] [DecidableEq T] in
/-- The weights of a cohort sum to one: the case `Tⱼ = T` of `Unequal.sum_a`. -/
lemma sum_a [Nonempty T] (j : J) : ∑ t, M.a j t = 1 := by
  classical
  have h := M.toUnequal.sum_a j
  rw [M.toUnequal_a] at h
  simpa [Model.toUnequal] using h

/-- The cohort means have covariance `AᵀK̄A = K`, eq. (21). -/
theorem aggMat_transpose_mul_cellCov_mul_aggMat : M.aggMatᵀ * M.cellCov * M.aggMat = M.K := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, aggMat, Core.cohortAgg,
    cellCov, K, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

/-- `K̄A`, entry `((i, t), j)`: `σᵢₜσⱼₜρᵢⱼaⱼₜ + τ²δᵢⱼ`. -/
lemma cellCov_mul_aggMat_apply [Nonempty T] (i : J) (t : T) (j : J) :
    (M.cellCov * M.aggMat) (i, t) j
      = M.σ i t * M.σ j t * M.ρ i j * M.a j t + M.τ2 * if i = j then 1 else 0 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, cellCov, aggMat, Core.cohortAgg, obsCov,
    mul_ite, mul_zero]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp only [ite_true, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    mem_univ, mul_one]
  by_cases h : i = j <;> simp [h, ← Finset.mul_sum, M.sum_a]

/-- Under the condition, `K̄A` is constant over the periods of each cohort. -/
lemma cellCov_mul_aggMat_apply_eq [Nonempty T]
    (hσ : ∀ i j t s, M.ρ i j ≠ 0 → M.σ i t * M.σ j s = M.σ i s * M.σ j t)
    (i : J) (t s : T) (j : J) :
    (M.cellCov * M.aggMat) (i, t) j = (M.cellCov * M.aggMat) (i, s) j := by
  rw [M.cellCov_mul_aggMat_apply, M.cellCov_mul_aggMat_apply]
  congr 1
  have e : ∀ u, M.σ i u * M.σ j u * M.ρ i j * M.a j u
      = M.ρ i j * (M.σ i u / M.σ j u) * (∑ x, (M.σ j x ^ 2)⁻¹)⁻¹ := by
    intro u
    have := (M.σ_pos j u).ne'
    simp only [a, invVarWeight]
    field_simp
  by_cases hρ : M.ρ i j = 0
  · simp [hρ]
  rw [e t, e s, (div_eq_div_iff (M.σ_pos j t).ne' (M.σ_pos j s).ne').2 (hσ i j t s hρ)]

/-- The cells determine `K`: if `K̄ ≻ 0` then `K = AᵀK̄A ≻ 0`. -/
theorem K_posDef_of_cellCov [Nonempty T] (hK : M.cellCov.PosDef) : M.K.PosDef := by
  rw [← M.aggMat_transpose_mul_cellCov_mul_aggMat]
  simpa [conjTranspose_eq_transpose_of_trivial, aggMat] using
    hK.conjTranspose_mul_mul_same (Core.cohortAgg_mulVec_injective M.sum_a)

/-- **Aggregating to cohort means has an exact price** (Handbook `res:blup`): any unbiased
rule `Σⱼ cⱼμ̂ⱼ` (`Σⱼ cⱼ = 1`) on the cohort means predicts `μₖ` with the error of the best
predictor from the cells plus exactly `(Ac - d*)ᵀK̄(Ac - d*)`, `A` the aggregation of eq. (22). -/
theorem predMse_cohortMeans_eq_cells_add [Nonempty T] (hK : M.cellCov.PosDef) (k : J)
    {c : J → ℝ} (hc : ∑ j, c j = 1) :
    Core.predMse M.K ((M.τ2 • (1 : Matrix J J ℝ)) k) M.τ2 c
      = Core.predMse M.cellCov (M.cellTarget k) M.τ2
          (Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (M.cellTarget k) 1)
        + (M.aggMat *ᵥ c - Core.blup M.cellCov (replicateCol Unit 1) (M.cellTarget k) 1)
          ⬝ᵥ (M.cellCov *ᵥ (M.aggMat *ᵥ c
            - Core.blup M.cellCov (replicateCol Unit 1) (M.cellTarget k) 1)) := by
  have : Nonempty J := ⟨k⟩
  have hX : Function.Injective (replicateCol Unit (1 : J × T → ℝ)).mulVec :=
    Core.replicateCol_one_mulVec_injective
  have hc' : (M.aggMatᵀ * replicateCol Unit (1 : J × T → ℝ))ᵀ *ᵥ c = 1 := by
    rw [aggMat, Core.cohortAgg_transpose_mul_replicateCol M.sum_a,
      Core.replicateCol_one_transpose_mulVec, hc]
    rfl
  have h := Core.predMse_aggregate_eq_blup_add hK hX (M.cellTarget k) M.τ2 1 M.aggMat hc'
  rwa [M.aggMat_transpose_mul_cellCov_mul_aggMat, aggMat, cellTarget,
    Core.cohortAgg_transpose_mulVec_cohortTarget M.sum_a] at h

/-- The best predictor on the cohort means is the general one on the aggregated data. -/
lemma blupWeight_K_eq_blup_aggregate [Nonempty T] (hK : M.cellCov.PosDef) (k : J) :
    Core.blupWeight M.K (M.τ2 • 1) k
      = Core.blup (M.aggMatᵀ * M.cellCov * M.aggMat) (replicateCol Unit (1 : J → ℝ))
          ((M.τ2 • (1 : Matrix J J ℝ)) k) 1 := by
  rw [M.aggMat_transpose_mul_cellCov_mul_aggMat, Core.blupWeight_eq_blup (M.K_posDef_of_cellCov hK)]

/-- **Cohort means lose nothing when the noise keeps its shape across correlated cohorts**:
if `σᵢₜ/σⱼₜ` does not depend on `t` whenever `ρᵢⱼ ≠ 0` (uncorrelated cohorts, or proportional
volumes `wⱼₜ = uⱼpₜ`), the best linear unbiased predictor of `μₖ` from all `J·T` cells is the
best one from the cohort means, lifted: `d* = A d*_K` with `d*_K = Core.blupWeight K (τ²I) k`. -/
theorem blup_cells_eq_aggMat_mulVec_blupWeight [Nonempty T] (hK : M.cellCov.PosDef)
    (hσ : ∀ i j t s, M.ρ i j ≠ 0 → M.σ i t * M.σ j s = M.σ i s * M.σ j t) (k : J) :
    Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (M.cellTarget k) 1
      = M.aggMat *ᵥ Core.blupWeight M.K (M.τ2 • 1) k := by
  rw [M.blupWeight_K_eq_blup_aggregate hK]
  exact Core.blup_cells_eq_cohortAgg_mulVec hK M.sum_a
    (fun i t s j => M.cellCov_mul_aggMat_apply_eq hσ i t s j) M.τ2 k

/-- …so then the thesis's best predictor on the cohort means has the error of the best
predictor from the cells. -/
theorem predMse_blupWeight_eq_cells [Nonempty T] (hK : M.cellCov.PosDef)
    (hσ : ∀ i j t s, M.ρ i j ≠ 0 → M.σ i t * M.σ j s = M.σ i s * M.σ j t) (k : J) :
    Core.predMse M.K ((M.τ2 • (1 : Matrix J J ℝ)) k) M.τ2 (Core.blupWeight M.K (M.τ2 • 1) k)
      = Core.predMse M.cellCov (M.cellTarget k) M.τ2
          (Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (M.cellTarget k) 1) := by
  rw [M.blup_cells_eq_aggMat_mulVec_blupWeight hK hσ k, ← Core.predMse_mulVec,
    M.aggMat_transpose_mul_cellCov_mul_aggMat, aggMat, cellTarget,
    Core.cohortAgg_transpose_mulVec_cohortTarget M.sum_a]

/-- `K̄A` is constant over the periods of each cohort **iff** `σᵢₜ/σⱼₜ` does not depend on `t`
for every pair with `ρᵢⱼ ≠ 0` (article 3, Corollary 3.2(a)). -/
lemma cellCov_mul_aggMat_const_iff [Nonempty T] :
    (∀ i j t s, (M.cellCov * M.aggMat) (i, t) j = (M.cellCov * M.aggMat) (i, s) j)
      ↔ ∀ i j t s, M.ρ i j ≠ 0 → M.σ i t * M.σ j s = M.σ i s * M.σ j t := by
  refine ⟨fun h i j t s hρ => ?_, fun hσ i j t s => M.cellCov_mul_aggMat_apply_eq hσ i t s j⟩
  have e : ∀ u, M.σ i u * M.σ j u * M.ρ i j * M.a j u
      = M.ρ i j * (M.σ i u / M.σ j u) * (∑ x, (M.σ j x ^ 2)⁻¹)⁻¹ := by
    intro u
    have := (M.σ_pos j u).ne'
    simp only [a, invVarWeight]
    field_simp
  have hv : (∑ x, (M.σ j x ^ 2)⁻¹)⁻¹ ≠ 0 :=
    inv_ne_zero (Finset.sum_pos (fun x _ => inv_pos.2 (pow_pos (M.σ_pos j x) 2))
      Finset.univ_nonempty).ne'
  have h1 := h i j t s
  rw [M.cellCov_mul_aggMat_apply, M.cellCov_mul_aggMat_apply, e t, e s, add_left_inj,
    mul_left_inj' hv, mul_right_inj' hρ, div_eq_div_iff (M.σ_pos j t).ne' (M.σ_pos j s).ne'] at h1
  linarith

/-- **Cohort means lose nothing for every target iff the noise keeps its shape** (Finding 120,
the converse left open by Finding 92): under the thesis's model with inverse-variance weights, the
best predictor of every level `μₖ` from the cells is the thesis's best predictor on the cohort
means, lifted, iff `σᵢₜ/σⱼₜ` does not depend on `t` for every pair with `ρᵢⱼ ≠ 0`. -/
theorem blup_cells_eq_aggMat_mulVec_blupWeight_iff [Nonempty T] [Nonempty J]
    (hK : M.cellCov.PosDef) :
    (∀ k, Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (M.cellTarget k) 1
      = M.aggMat *ᵥ Core.blupWeight M.K (M.τ2 • 1) k)
      ↔ ∀ i j t s, M.ρ i j ≠ 0 → M.σ i t * M.σ j s = M.σ i s * M.σ j t := by
  simp only [M.blupWeight_K_eq_blup_aggregate hK]
  rw [← M.cellCov_mul_aggMat_const_iff]
  simp only [aggMat, cellTarget]
  rw [Core.blup_cells_eq_cohortAgg_mulVec_forall_iff hK M.sum_a M.τ2_pos.ne']
  exact ⟨fun h i j t s => h i t s j, fun h i t s j => h i j t s⟩

/-- **The exact test for one target** (article 3, Theorem 3.1(iii)): the thesis's best predictor
on the cohort means has the error of the best predictor from the cells iff `K̄(Ac*)` is constant
over each cohort's periods (`c*` its weights, `A` the aggregation). -/
theorem predMse_blupWeight_eq_cells_iff [Nonempty T] (hK : M.cellCov.PosDef) (k : J) :
    Core.predMse M.K ((M.τ2 • (1 : Matrix J J ℝ)) k) M.τ2 (Core.blupWeight M.K (M.τ2 • 1) k)
        = Core.predMse M.cellCov (M.cellTarget k) M.τ2
          (Core.blup M.cellCov (replicateCol Unit (1 : J × T → ℝ)) (M.cellTarget k) 1)
      ↔ ∀ i t s, (M.cellCov *ᵥ (M.aggMat *ᵥ Core.blupWeight M.K (M.τ2 • 1) k)) (i, t)
          = (M.cellCov *ᵥ (M.aggMat *ᵥ Core.blupWeight M.K (M.τ2 • 1) k)) (i, s) := by
  have : Nonempty J := ⟨k⟩
  rw [M.predMse_cohortMeans_eq_cells_add hK k
    (Core.sum_blupWeight (M.K_posDef_of_cellCov hK) _ k), add_eq_left]
  have hq : ∀ x : J × T → ℝ, x ⬝ᵥ (M.cellCov *ᵥ x) = 0 ↔ x = 0 := fun x => by
    refine ⟨fun h => by_contra fun hx => ?_, fun h => by simp [h]⟩
    have := hK.dotProduct_mulVec_pos hx
    simp only [star_trivial] at this
    linarith
  rw [hq, sub_eq_zero, eq_comm, M.blupWeight_K_eq_blup_aggregate hK]
  exact Core.blup_cells_eq_cohortAgg_mulVec_iff hK M.sum_a M.τ2 k

/-- The quadratic form of `K̄`: one `ρ`-form per period plus `τ²` times the squared cohort sums. -/
lemma dotProduct_cellCov_mulVec (x : J × T → ℝ) :
    x ⬝ᵥ (M.cellCov *ᵥ x) = ∑ t, (fun j => M.σ j t * x (j, t)) ⬝ᵥ
        (of M.ρ *ᵥ fun j => M.σ j t * x (j, t)) + M.τ2 * ∑ j, (∑ t, x (j, t)) ^ 2 := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, cellCov, obsCov, of_apply, add_mul,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, sq]
  congr 1
  · simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true, mul_one, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- **`K̄ ≻ 0`** when the correlations `ρ` are positive definite (with `ρ` only semidefinite the
cells can be singular: two perfectly correlated cohorts, two periods). -/
theorem cellCov_posDef (hρ : (of M.ρ).PosDef) : M.cellCov.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun x y => ?_) fun x hx => ?_
  · simp only [cellCov, obsCov, star_trivial, M.ρ_symm y.1 x.1, eq_comm (a := y.2),
      eq_comm (a := y.1)]
    ring
  simp only [star_trivial]
  rw [M.dotProduct_cellCov_mulVec]
  obtain ⟨⟨j, t⟩, hjt⟩ := Function.ne_iff.1 hx
  have hy : (fun i => M.σ i t * x (i, t)) ≠ 0 := fun h =>
    hjt (by simpa [(M.σ_pos j t).ne'] using congrFun h j)
  have h1 : 0 < (fun i => M.σ i t * x (i, t)) ⬝ᵥ (of M.ρ *ᵥ fun i => M.σ i t * x (i, t)) := by
    simpa using hρ.dotProduct_mulVec_pos hy
  have h2 : ∀ s, 0 ≤ (fun i => M.σ i s * x (i, s)) ⬝ᵥ (of M.ρ *ᵥ fun i => M.σ i s * x (i, s)) :=
    fun s => by simpa using hρ.posSemidef.dotProduct_mulVec_nonneg (fun i => M.σ i s * x (i, s))
  have h3 : 0 ≤ M.τ2 * ∑ j, (∑ t, x (j, t)) ^ 2 :=
    mul_nonneg M.τ2_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 := Finset.single_le_sum (fun s _ => h2 s) (Finset.mem_univ t)
  linarith

end Credibility.Model
