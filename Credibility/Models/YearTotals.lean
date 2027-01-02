import Credibility.Core.BalanceShift
import Credibility.Core.BlupSingular
import Credibility.Models.Hierarchical
import Credibility.Reserving.PooledPattern
/-!
# A shock that is the same for all: only the year totals count [B, E]

Book, `book/chapters/ch06.tex`, Theorems `thm:yeartotals`, `thm:shockfree`, `thm:yearout` and Corollary
`cor:border`. Any observations `i`, each made in a year `yr i`, with covariances `K₀ ≻ 0`, so any
histories (not every cohort every year) and anything else in `K₀`. A shock of the year with variance
`ω²` hits all observations of the year alike: `K = K₀ + ω²·[same year]` (`shockCov`). The shock is
uncorrelated with the target, so `ℓ` and `v` stay. `p_t(d) = Σ_{i in year t} dᵢ` is the *year total*.

* `predMse_shockCov`, `sum_sq_yearTotal`, `floor_le_predMse`: `MSE(d) = M₀(d) + ω²Σp_t²`,
  `Σp_t² = 1/T + Σ(p_t - 1/T)²`, and no premium gets below `ω²/T`.
* The rule that ignores the shock, `ignored`: best with the shock too iff all its year totals are
  `1/T` (`best_eq_ignored_iff`); its loss is at most `ω²Σ(p_t - 1/T)²` (`loss_ignored_le`) and never
  decreases in `ω²` (`monotoneOn_loss_ignored`).
* The year taken out, `yearOut`: by definition the best weights with a mean of its own for every year and the plain
  average of these means as the target's mean; it is the only best one among the weights with year
  totals `1/T`, for every `ω²`, with error `M₀ + ω²/T` (`yearOut_best`); its loss is at most
  `M₀(yearOut) - M₀(ignored)` (`loss_yearOut_le`) and never increases (`antitoneOn_loss_yearOut`).
  As `ω² → ∞` it tends to zero and the best weights tend to `yearOut` (`tendsto_loss_yearOut`,
  `tendsto_best`), at the rate `1/ω²` (`loss_yearOut_le_div`).
* `ignored_lt_yearOut_iff`, `border_pos`, `ignored_eq_yearOut_at_border`: ignoring is better than taking
  out iff `ω²` is below the border; `yearOut_eq_ignored`: equal when the year totals are.

Short steps from the normal equations; credit in the book's chapter 6. Second moments are numbers.
-/

open Finset Matrix Filter Topology

namespace Credibility.EqualShock

open Credibility.Core PooledPattern

variable {n T : Type*} [Fintype n] [DecidableEq n] [Fintype T] [DecidableEq T]
variable (yr : n → T) (K₀ : Matrix n n ℝ) (ℓ : n → ℝ) (v ω2 : ℝ)

/-- The covariances with the shock: `ω²` more for two observations of the same year. -/
noncomputable def shockCov : Matrix n n ℝ := K₀ + ω2 • Model.sameGroup yr

/-- The year total `p_t = Σ_{i in year t} dᵢ`. -/
def yearTotal (d : n → ℝ) (t : T) : ℝ := ∑ i, if yr i = t then d i else 0

/-- `P⁰`: the best weights with sum one if there were no shock. -/
noncomputable def ignored : n → ℝ := blup K₀ (replicateCol Unit (1 : n → ℝ)) ℓ 1

/-- `P*`: the best weights with sum one when the shock is counted. -/
noncomputable def best : n → ℝ := blup (shockCov yr K₀ ω2) (replicateCol Unit (1 : n → ℝ)) ℓ 1

/-- `Pᶠ`, the year taken out: the best weights in the model without a shock where every year has an
unknown mean of its own and the target has the plain average of them as its mean. -/
noncomputable def yearOut : n → ℝ := blup K₀ (perMat yr) ℓ fun _ => 1 / (Fintype.card T : ℝ)

variable {yr K₀ ω2}

omit [DecidableEq n] [Fintype T] in
lemma perMat_transpose_mulVec (d : n → ℝ) : (perMat yr)ᵀ *ᵥ d = yearTotal yr d := by
  funext t
  simp [perMat, yearTotal, mulVec, dotProduct]

omit [Fintype n] [DecidableEq n] in
lemma shockCov_eq_sandwich :
    shockCov yr K₀ ω2 = K₀ + perMat yr * (ω2 • (1 : Matrix T T ℝ)) * (perMat yr)ᵀ := by
  ext i j
  simp [shockCov, Model.sameGroup, perMat, Matrix.mul_apply, eq_comm]

omit [DecidableEq n] in
/-- The shock adds `ω²p_t` to the covariance of the premium with an observation of year `t`. -/
lemma shockCov_mulVec (d : n → ℝ) (i : n) :
    (shockCov yr K₀ ω2 *ᵥ d) i = (K₀ *ᵥ d) i + ω2 * yearTotal yr d (yr i) := by
  rw [shockCov_eq_sandwich, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, perMat_transpose_mulVec,
    Pi.add_apply, perMat_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq n] in
lemma shockCov_posDef (hK : K₀.PosDef) (hω : 0 ≤ ω2) : (shockCov yr K₀ ω2).PosDef :=
  hK.add_posSemidef ((Model.sameGroup_posSemidef yr).smul hω)

omit [DecidableEq n] in
lemma sum_yearTotal (d : n → ℝ) : ∑ t, yearTotal yr d t = ∑ i, d i := by
  simp only [yearTotal]
  rw [sum_comm]
  simp

omit [DecidableEq n] in
/-- **The year totals** (book, `thm:yeartotals`, `eq:yeartotals`): `MSE(d) = M₀(d) + ω² Σ_t p_t²`, for
any weights. -/
theorem predMse_shockCov (d : n → ℝ) :
    predMse (shockCov yr K₀ ω2) ℓ v d = predMse K₀ ℓ v d + ω2 * ∑ t, yearTotal yr d t ^ 2 := by
  rw [shockCov_eq_sandwich, predMse_add_sandwich, perMat_transpose_mulVec, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, sq]

omit [DecidableEq n] in
/-- `Σ_t p_t² = 1/T + Σ_t (p_t - 1/T)²` for weights with sum one. -/
theorem sum_sq_yearTotal [Nonempty T] {d : n → ℝ} (hd : ∑ i, d i = 1) :
    ∑ t, yearTotal yr d t ^ 2
      = 1 / (Fintype.card T : ℝ) + ∑ t, (yearTotal yr d t - 1 / (Fintype.card T : ℝ)) ^ 2 := by
  have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_yearTotal, hd,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [DecidableEq n] in
/-- `Σ_t p_t² ≥ 1/T`. -/
lemma le_sum_sq_yearTotal [Nonempty T] {d : n → ℝ} (hd : ∑ i, d i = 1) :
    1 / (Fintype.card T : ℝ) ≤ ∑ t, yearTotal yr d t ^ 2 := by
  rw [sum_sq_yearTotal hd]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq n] in
/-- `Σ_t p_t² = 1/T` only for equal year totals. -/
lemma sum_sq_yearTotal_eq_iff [Nonempty T] {d : n → ℝ} (hd : ∑ i, d i = 1) :
    ∑ t, yearTotal yr d t ^ 2 = 1 / (Fintype.card T : ℝ)
      ↔ ∀ t, yearTotal yr d t = 1 / (Fintype.card T : ℝ) := by
  rw [sum_sq_yearTotal hd, add_eq_left, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp [sub_eq_zero]

omit [DecidableEq n] in
/-- **The floor** (book, `thm:yeartotals`): no premium has an error below `ω²/T`. That `M₀ ≥ 0` is
the only thing used about the target: `K₀`, `ℓ`, `v` are the moments of actual random variables. -/
theorem floor_le_predMse [Nonempty T] (hJ : (jointCov K₀ ℓ v).PosSemidef) (hω : 0 ≤ ω2)
    {d : n → ℝ} (hd : ∑ i, d i = 1) :
    ω2 / (Fintype.card T : ℝ) ≤ predMse (shockCov yr K₀ ω2) ℓ v d := by
  have h0 : 0 ≤ predMse K₀ ℓ v d := by
    rw [← padVec_dotProduct_jointCov]
    simpa using hJ.dotProduct_mulVec_nonneg (padVec d (-1))
  have := mul_le_mul_of_nonneg_left (le_sum_sq_yearTotal (yr := yr) hd) hω
  rw [mul_one_div] at this
  rw [predMse_shockCov]
  linarith

section Rules

omit [DecidableEq n] in
/-- `1ᵀd = 1` as a sum. -/
lemma one_tr {d : n → ℝ} :
    (replicateCol Unit (1 : n → ℝ))ᵀ *ᵥ d = 1 ↔ ∑ i, d i = 1 := by
  rw [replicateCol_one_transpose_mulVec]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

variable [Nonempty n] (hK : K₀.PosDef)
include hK

lemma sum_ignored : ∑ i, ignored K₀ ℓ i = 1 := one_tr.1 (transpose_mulVec_blup hK replicateCol_one_mulVec_injective ℓ 1)

lemma sum_best (hω : 0 ≤ ω2) : ∑ i, best yr K₀ ℓ ω2 i = 1 :=
  one_tr.1 (transpose_mulVec_blup (shockCov_posDef hK hω) replicateCol_one_mulVec_injective ℓ 1)

/-- `P⁰` has the smallest error without the shock. -/
lemma ignored_optimal {d : n → ℝ} (hd : ∑ i, d i = 1) :
    predMse K₀ ℓ v (ignored K₀ ℓ) ≤ predMse K₀ ℓ v d :=
  blup_optimal hK replicateCol_one_mulVec_injective ℓ v 1 (one_tr.2 hd)

/-- `P*` has the smallest error with the shock. -/
lemma best_optimal (hω : 0 ≤ ω2) {d : n → ℝ} (hd : ∑ i, d i = 1) :
    predMse (shockCov yr K₀ ω2) ℓ v (best yr K₀ ℓ ω2) ≤ predMse (shockCov yr K₀ ω2) ℓ v d :=
  blup_optimal (shockCov_posDef hK hω) replicateCol_one_mulVec_injective ℓ v 1 (one_tr.2 hd)

/-- **When an equal shock can be ignored** (book, `thm:shockfree` (a)): the rule that ignores the shock
is also best with it iff all its year totals are `1/T`. -/
theorem best_eq_ignored_iff (hyr : Function.Surjective yr) (hω : 0 < ω2) :
    best yr K₀ ℓ ω2 = ignored K₀ ℓ
      ↔ ∀ t, yearTotal yr (ignored K₀ ℓ) t = 1 / (Fintype.card T : ℝ) := by
  have : Nonempty T := ‹Nonempty n›.map yr
  have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨c, hc⟩ : ∃ c : Unit → ℝ, K₀ *ᵥ ignored K₀ ℓ - ℓ = replicateCol Unit 1 *ᵥ c :=
    ⟨_, mulVec_blup hK _ ℓ 1⟩
  have hc' : ∀ i, (K₀ *ᵥ ignored K₀ ℓ) i - ℓ i = c () := fun i => by
    simpa [mulVec, dotProduct] using congrFun hc i
  constructor
  · intro h
    obtain ⟨b, hb⟩ : ∃ b : Unit → ℝ,
        shockCov yr K₀ ω2 *ᵥ best yr K₀ ℓ ω2 - ℓ = replicateCol Unit 1 *ᵥ b :=
      ⟨_, mulVec_blup (shockCov_posDef hK hω.le) _ ℓ 1⟩
    -- the year totals are all `(b - c)/ω²`
    have hp : ∀ t, yearTotal yr (ignored K₀ ℓ) t = (b () - c ()) / ω2 := fun t => by
      obtain ⟨i, rfl⟩ := hyr t
      have h1 : (shockCov yr K₀ ω2 *ᵥ best yr K₀ ℓ ω2) i - ℓ i = b () := by
        simpa [mulVec, dotProduct] using congrFun hb i
      rw [h, shockCov_mulVec] at h1
      rw [eq_div_iff hω.ne']
      linarith [hc' i]
    have hs := sum_yearTotal (yr := yr) (ignored K₀ ℓ)
    simp only [hp, sum_const, card_univ, nsmul_eq_mul, sum_ignored ℓ hK] at hs
    intro t
    rw [hp, eq_div_iff hT, mul_comm, hs]
  · intro h
    refine (eq_blup_of_normal (shockCov_posDef hK hω.le) replicateCol_one_mulVec_injective ℓ 1
      (c := fun _ => c () + ω2 * (1 / (Fintype.card T : ℝ))) ?_
      (one_tr.2 (sum_ignored ℓ hK))).symm
    funext i
    have hX : (replicateCol Unit (1 : n → ℝ) *ᵥ fun _ => c () + ω2 * (1 / (Fintype.card T : ℝ))) i
        = c () + ω2 * (1 / (Fintype.card T : ℝ)) := by simp [mulVec, dotProduct]
    rw [Pi.sub_apply, shockCov_mulVec, h, hX]
    linarith [hc' i]

/-- **The loss of ignoring an equal shock** (book, `thm:shockfree` (b)): between zero and
`ω² Σ_t (p_t - 1/T)²`. -/
theorem loss_ignored_le [Nonempty T] (hω : 0 ≤ ω2) :
    let MSE := predMse (shockCov yr K₀ ω2) ℓ v
    0 ≤ MSE (ignored K₀ ℓ) - MSE (best yr K₀ ℓ ω2)
      ∧ MSE (ignored K₀ ℓ) - MSE (best yr K₀ ℓ ω2)
        ≤ ω2 * ∑ t, (yearTotal yr (ignored K₀ ℓ) t - 1 / (Fintype.card T : ℝ)) ^ 2 := by
  intro MSE
  refine ⟨sub_nonneg.2 (best_optimal ℓ v hK hω (sum_ignored ℓ hK)), ?_⟩
  have h1 := ignored_optimal ℓ v hK (sum_best (yr := yr) ℓ hK hω)
  have h2 := mul_le_mul_of_nonneg_left
    (le_sum_sq_yearTotal (yr := yr) (sum_best (yr := yr) ℓ hK hω)) hω
  simp only [MSE, predMse_shockCov]
  rw [sum_sq_yearTotal (sum_ignored ℓ hK), mul_add]
  linarith

/-- **The loss of ignoring an equal shock never decreases in `ω²`** (book, `thm:shockfree` (c)). -/
theorem monotoneOn_loss_ignored :
    MonotoneOn (fun ω2 => predMse (shockCov yr K₀ ω2) ℓ v (ignored K₀ ℓ)
      - predMse (shockCov yr K₀ ω2) ℓ v (best yr K₀ ℓ ω2)) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : 0 ≤ a := ha
  have hb' : 0 ≤ b := hb
  have h0 := best_optimal (yr := yr) ℓ v hK ha' (sum_ignored ℓ hK)
  have h1 := best_optimal (yr := yr) ℓ v hK hb' (sum_best (yr := yr) ℓ hK ha')
  have h2 := ignored_optimal ℓ v hK (sum_best (yr := yr) ℓ hK ha')
  have h3 := best_optimal (yr := yr) ℓ v hK hb' (sum_ignored ℓ hK)
  simp only [predMse_shockCov] at h0 h1 h3 ⊢
  rcases ha'.eq_or_lt with rfl | hpos
  · linarith
  · have hS : ∑ t, yearTotal yr (best yr K₀ ℓ a) t ^ 2 ≤ ∑ t, yearTotal yr (ignored K₀ ℓ) t ^ 2 :=
      le_of_mul_le_mul_left (by linarith) hpos
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hS)]

variable (hyr : Function.Surjective yr)
include hyr

omit [Nonempty n] in
/-- The year totals of `Pᶠ` are `1/T`. -/
lemma yearTotal_yearOut (t : T) :
    yearTotal yr (yearOut yr K₀ ℓ) t = 1 / (Fintype.card T : ℝ) := by
  rw [← perMat_transpose_mulVec, yearOut,
    transpose_mulVec_blup hK (perMat_mulVec_injective hyr)]

lemma sum_yearOut : ∑ i, yearOut yr K₀ ℓ i = 1 := by
  have : Nonempty T := ‹Nonempty n›.map yr
  have hT : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← sum_yearTotal (yr := yr)]
  simp [yearTotal_yearOut ℓ hK hyr, hT]

/-- `MSE(Pᶠ) = M₀(Pᶠ) + ω²/T`. -/
lemma predMse_yearOut : predMse (shockCov yr K₀ ω2) ℓ v (yearOut yr K₀ ℓ)
    = predMse K₀ ℓ v (yearOut yr K₀ ℓ) + ω2 / (Fintype.card T : ℝ) := by
  have : Nonempty T := ‹Nonempty n›.map yr
  rw [predMse_shockCov, (sum_sq_yearTotal_eq_iff (sum_yearOut ℓ hK hyr)).2
    (yearTotal_yearOut ℓ hK hyr), mul_one_div]

/-- **Taking the year out** (book, `thm:yearout` (a), (b)): for every `ω²` (zero and negative numbers
too), the weights `yearOut`, which do not contain `ω²`, are the only best ones among the weights with all
year totals `1/T`, and their error is `M₀ + ω²/T`. Part (b) is the definition of `yearOut`. -/
theorem yearOut_best (ω2 : ℝ) :
    let MSE := predMse (shockCov yr K₀ ω2) ℓ v
    (∀ t, yearTotal yr (yearOut yr K₀ ℓ) t = 1 / (Fintype.card T : ℝ))
      ∧ (∀ d : n → ℝ, (∀ t, yearTotal yr d t = 1 / (Fintype.card T : ℝ)) →
          d ≠ yearOut yr K₀ ℓ → MSE (yearOut yr K₀ ℓ) < MSE d)
      ∧ MSE (yearOut yr K₀ ℓ)
          = predMse K₀ ℓ v (yearOut yr K₀ ℓ) + ω2 / (Fintype.card T : ℝ) := by
  intro MSE
  refine ⟨yearTotal_yearOut ℓ hK hyr, fun d hd hne => ?_, predMse_yearOut ℓ v hK hyr⟩
  have hlt : predMse K₀ ℓ v (yearOut yr K₀ ℓ) < predMse K₀ ℓ v d :=
    lt_of_not_ge fun h => hne (blup_unique hK (perMat_mulVec_injective hyr) ℓ v _
      (by rw [perMat_transpose_mulVec]; exact funext hd) h)
  simp only [MSE, predMse_shockCov, hd, yearTotal_yearOut ℓ hK hyr]
  linarith

/-- **The loss of taking the year out** (book, `thm:yearout` (c)): between zero and what it would be
without any shock. -/
theorem loss_yearOut_le (hω : 0 ≤ ω2) :
    let MSE := predMse (shockCov yr K₀ ω2) ℓ v
    0 ≤ MSE (yearOut yr K₀ ℓ) - MSE (best yr K₀ ℓ ω2)
      ∧ MSE (yearOut yr K₀ ℓ) - MSE (best yr K₀ ℓ ω2)
        ≤ predMse K₀ ℓ v (yearOut yr K₀ ℓ) - predMse K₀ ℓ v (ignored K₀ ℓ) := by
  have : Nonempty T := ‹Nonempty n›.map yr
  intro MSE
  refine ⟨sub_nonneg.2 (best_optimal ℓ v hK hω (sum_yearOut ℓ hK hyr)), ?_⟩
  have h1 := ignored_optimal ℓ v hK (sum_best (yr := yr) ℓ hK hω)
  have h2 := mul_le_mul_of_nonneg_left
    (le_sum_sq_yearTotal (yr := yr) (sum_best (yr := yr) ℓ hK hω)) hω
  rw [mul_one_div] at h2
  simp only [MSE, predMse_yearOut ℓ v hK hyr]
  rw [predMse_shockCov]
  linarith

/-- **The loss of taking the year out never increases in `ω²`** (book, `thm:yearout` (c); its limit
zero is `tendsto_loss_yearOut`). -/
theorem antitoneOn_loss_yearOut :
    AntitoneOn (fun ω2 => predMse (shockCov yr K₀ ω2) ℓ v (yearOut yr K₀ ℓ)
      - predMse (shockCov yr K₀ ω2) ℓ v (best yr K₀ ℓ ω2)) (Set.Ici 0) := by
  have : Nonempty T := ‹Nonempty n›.map yr
  intro a ha b hb hab
  have hb' : 0 ≤ b := hb
  have h1 := best_optimal (yr := yr) ℓ v hK ha (sum_best (yr := yr) ℓ hK hb')
  have h2 := mul_le_mul_of_nonneg_left
    (le_sum_sq_yearTotal (yr := yr) (sum_best (yr := yr) ℓ hK hb')) (sub_nonneg.2 hab)
  simp only [predMse_yearOut ℓ v hK hyr]
  rw [predMse_shockCov, predMse_shockCov] at h1 ⊢
  rw [mul_one_div, sub_div] at h2
  linarith

/-- **How close the best rule is to the one with the year taken out**: with `K₀dᶠ - ℓ = c_t` for the
observations of year `t`, both the loss of `Pᶠ` and `(d* - dᶠ)ᵀK₀(d* - dᶠ)` are at most `Σ_t c_t²/ω²`. -/
theorem loss_yearOut_le_div (hω : 0 < ω2) {c : T → ℝ}
    (hc : K₀ *ᵥ yearOut yr K₀ ℓ - ℓ = perMat yr *ᵥ c) :
    predMse (shockCov yr K₀ ω2) ℓ v (yearOut yr K₀ ℓ)
        - predMse (shockCov yr K₀ ω2) ℓ v (best yr K₀ ℓ ω2) ≤ (∑ t, c t ^ 2) / ω2
      ∧ (best yr K₀ ℓ ω2 - yearOut yr K₀ ℓ) ⬝ᵥ (K₀ *ᵥ (best yr K₀ ℓ ω2 - yearOut yr K₀ ℓ))
        ≤ (∑ t, c t ^ 2) / ω2 := by
  have : Nonempty T := ‹Nonempty n›.map yr
  set d := best yr K₀ ℓ ω2
  set f := yearOut yr K₀ ℓ
  set x : T → ℝ := fun t => yearTotal yr d t - 1 / (Fintype.card T : ℝ)
  have hopt := best_optimal (yr := yr) ℓ v hK hω.le (sum_yearOut ℓ hK hyr)
  have hQ : 0 ≤ (d - f) ⬝ᵥ (K₀ *ᵥ (d - f)) := by
    simpa using hK.posSemidef.dotProduct_mulVec_nonneg (d - f)
  have hx : (perMat yr)ᵀ *ᵥ (d - f) = x := by
    rw [mulVec_sub, perMat_transpose_mulVec, perMat_transpose_mulVec]
    funext t
    simp only [Pi.sub_apply, x, f, yearTotal_yearOut ℓ hK hyr]
  have hcx : (d - f) ⬝ᵥ (K₀ *ᵥ f - ℓ) = ∑ t, x t * c t := by
    rw [hc, dotProduct_mulVec, ← mulVec_transpose, hx]; rfl
  have hs : f ⬝ᵥ (K₀ *ᵥ d) = d ⬝ᵥ (K₀ *ᵥ f) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial,
      hK.isHermitian.eq, dotProduct_comm]
  have hM : predMse K₀ ℓ v d = predMse K₀ ℓ v f + 2 * ∑ t, x t * c t
      + (d - f) ⬝ᵥ (K₀ *ᵥ (d - f)) := by
    rw [← hcx]
    simp only [predMse, mulVec_sub, dotProduct_sub, sub_dotProduct, hs]
    ring
  have hloss : predMse (shockCov yr K₀ ω2) ℓ v f - predMse (shockCov yr K₀ ω2) ℓ v d
      = -(2 * ∑ t, x t * c t) - (d - f) ⬝ᵥ (K₀ *ᵥ (d - f)) - ω2 * ∑ t, x t ^ 2 := by
    rw [predMse_yearOut ℓ v hK hyr, predMse_shockCov, sum_sq_yearTotal (sum_best ℓ hK hω.le), hM]
    ring
  have hsq : -(2 * ∑ t, x t * c t) - ω2 * ∑ t, x t ^ 2 ≤ (∑ t, c t ^ 2) / ω2 := by
    rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, sum_div]
    refine sum_le_sum fun t _ => ?_
    rw [le_div_iff₀ hω]
    nlinarith [sq_nonneg (ω2 * x t + c t)]
  constructor <;> linarith

/-- **The loss of taking the year out tends to zero as `ω² → ∞`** (book, `thm:yearout` (c)). -/
theorem tendsto_loss_yearOut :
    Tendsto (fun ω2 => predMse (shockCov yr K₀ ω2) ℓ v (yearOut yr K₀ ℓ)
      - predMse (shockCov yr K₀ ω2) ℓ v (best yr K₀ ℓ ω2)) atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ : ∃ c, K₀ *ᵥ yearOut yr K₀ ℓ - ℓ = perMat yr *ᵥ c := ⟨_, mulVec_blup hK _ ℓ _⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id) ?_ ?_ (g := fun _ => 0)
    (h := fun ω2 => (∑ t, c t ^ 2) / ω2)
  · filter_upwards [eventually_ge_atTop 0] with ω2 hω
    exact (loss_yearOut_le ℓ v hK hyr hω).1
  · filter_upwards [eventually_gt_atTop 0] with ω2 hω
    exact (loss_yearOut_le_div ℓ v hK hyr hω hc).1

/-- **The best weights tend to those with the year taken out as `ω² → ∞`** (book, `thm:yearout` (c)). -/
theorem tendsto_best :
    Tendsto (fun ω2 => best yr K₀ ℓ ω2) atTop (𝓝 (yearOut yr K₀ ℓ)) := by
  obtain ⟨c, hc⟩ : ∃ c, K₀ *ᵥ yearOut yr K₀ ℓ - ℓ = perMat yr *ᵥ c := ⟨_, mulVec_blup hK _ ℓ _⟩
  refine tendsto_pi_nhds.2 fun i => ?_
  -- Cauchy–Schwarz: `hᵢ² = (hᵀK₀y)² ≤ hᵀK₀h · yᵀK₀y` with `K₀y` the unit vector of `i`
  set y := K₀⁻¹ *ᵥ (Pi.single i 1 : n → ℝ)
  have hy : K₀ *ᵥ y = Pi.single i 1 := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hK.det_pos.ne'), one_mulVec]
  have hy0 : 0 ≤ y ⬝ᵥ (K₀ *ᵥ y) := by
    simpa using hK.posSemidef.dotProduct_mulVec_nonneg y
  have hsq : Tendsto (fun ω2 => (best yr K₀ ℓ ω2 i - yearOut yr K₀ ℓ i) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id) ?_ ?_ (g := fun _ => 0)
      (h := fun ω2 => (∑ t, c t ^ 2) * (y ⬝ᵥ (K₀ *ᵥ y)) / ω2)
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · filter_upwards [eventually_gt_atTop 0] with ω2 hω
      have h1 := sq_dotProduct_mulVec_le hK (best yr K₀ ℓ ω2 - yearOut yr K₀ ℓ) y
      rw [hy, dotProduct_single_one, Pi.sub_apply, ← hy] at h1
      refine h1.trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (loss_yearOut_le_div ℓ 0 hK hyr hω hc).2 hy0
  have h0 : Tendsto (fun ω2 => best yr K₀ ℓ ω2 i - yearOut yr K₀ ℓ i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa using h0.add_const (yearOut yr K₀ ℓ i)

/-- **Equal year totals** (book, `cor:border`): then taking the year out and ignoring the shock are the
same rule (and the best one, `best_eq_ignored_iff`). -/
theorem yearOut_eq_ignored
    (h : ∀ t, yearTotal yr (ignored K₀ ℓ) t = 1 / (Fintype.card T : ℝ)) :
    yearOut yr K₀ ℓ = ignored K₀ ℓ :=
  (blup_unique hK (perMat_mulVec_injective hyr) ℓ 0 _
    (by rw [perMat_transpose_mulVec]; exact funext h)
    (ignored_optimal ℓ 0 hK (sum_yearOut ℓ hK hyr))).symm

omit hK hyr [Nonempty n] in
variable (yr K₀) in
/-- The border `ω_b² = (M₀(Pᶠ) - M₀(P⁰)) / (Σ_t (p_t⁰)² - 1/T)`. -/
noncomputable def border : ℝ :=
  (predMse K₀ ℓ v (yearOut yr K₀ ℓ) - predMse K₀ ℓ v (ignored K₀ ℓ))
    / (∑ t, yearTotal yr (ignored K₀ ℓ) t ^ 2 - 1 / (Fintype.card T : ℝ))

variable (hne : ¬ ∀ t, yearTotal yr (ignored K₀ ℓ) t = 1 / (Fintype.card T : ℝ))
include hne

omit hyr in
/-- The denominator of the border is positive when the year totals are not equal. -/
lemma border_denom_pos :
    0 < ∑ t, yearTotal yr (ignored K₀ ℓ) t ^ 2 - 1 / (Fintype.card T : ℝ) := by
  have : Nonempty T := ‹Nonempty n›.map yr
  exact sub_pos.2 (lt_of_le_of_ne (le_sum_sq_yearTotal (sum_ignored ℓ hK)) fun h =>
    hne ((sum_sq_yearTotal_eq_iff (sum_ignored ℓ hK)).1 h.symm))

/-- **The border is positive** (book, `cor:border`) when the year totals of `P⁰` are not equal. -/
theorem border_pos : 0 < border yr K₀ ℓ v := by
  refine div_pos (sub_pos.2 (lt_of_not_ge fun h => hne fun t => ?_))
    (border_denom_pos ℓ hK hne)
  have : yearOut yr K₀ ℓ = ignored K₀ ℓ :=
    blup_unique hK replicateCol_one_mulVec_injective ℓ v 1 (one_tr.2 (sum_yearOut ℓ hK hyr)) h
  rw [← this, yearTotal_yearOut ℓ hK hyr]

/-- `MSE(P⁰) - MSE(Pᶠ) = (ω² - ω_b²)(Σ_t (p_t⁰)² - 1/T)`. -/
lemma predMse_ignored_sub_yearOut : predMse (shockCov yr K₀ ω2) ℓ v (ignored K₀ ℓ)
      - predMse (shockCov yr K₀ ω2) ℓ v (yearOut yr K₀ ℓ)
    = (ω2 - border yr K₀ ℓ v)
        * (∑ t, yearTotal yr (ignored K₀ ℓ) t ^ 2 - 1 / (Fintype.card T : ℝ)) := by
  rw [sub_mul, border, div_mul_cancel₀ _ (border_denom_pos ℓ hK hne).ne',
    predMse_yearOut ℓ v hK hyr, predMse_shockCov]
  ring

/-- **The border** (book, `cor:border`): when the year totals of `P⁰` are not equal, ignoring the
shock is better than taking the year out iff `ω²` is below the border. -/
theorem ignored_lt_yearOut_iff : predMse (shockCov yr K₀ ω2) ℓ v (ignored K₀ ℓ)
      < predMse (shockCov yr K₀ ω2) ℓ v (yearOut yr K₀ ℓ) ↔ ω2 < border yr K₀ ℓ v := by
  rw [← sub_neg, predMse_ignored_sub_yearOut ℓ v hK hyr hne,
    ← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right (border_denom_pos ℓ hK hne), neg_pos, sub_neg]

/-- …and at the border the two are equally good. -/
theorem ignored_eq_yearOut_at_border :
    predMse (shockCov yr K₀ (border yr K₀ ℓ v)) ℓ v (ignored K₀ ℓ)
      = predMse (shockCov yr K₀ (border yr K₀ ℓ v)) ℓ v (yearOut yr K₀ ℓ) := by
  rw [← sub_eq_zero, predMse_ignored_sub_yearOut ℓ v hK hyr hne, sub_self, zero_mul]

end Rules

end Credibility.EqualShock
