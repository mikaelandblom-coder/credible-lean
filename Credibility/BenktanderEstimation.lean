import Credibility.BenktanderCells
import Credibility.FactorHenderson

/-!
# A plug-in best CL weight for a paid triangle (Finding 76, estimation)

`BenktanderCells.lean` gives the best weight of chain ladder against Bornhuetter–Ferguson in the
cell model, `Z* = p · seenᵀℓ / ((1 - p) · seenᵀK seen)` (`Factor.benktander_bestZ`), from known
second moments. Both moments are fixed linear combinations of entries of the covariance table:

* `seenᵀK seen = Σₚ,q seenₚ seen_q cov(X_{c p}, X_{c q})` (`seen_KL_seen_eq`),
* `seenᵀℓ = Σₚ,ₜ seenₚ bₜ cov(X_{c p}, X_{j₀t})` (`seen_ellL_eq`),

with `ℓ` reaching into the future cells `(j₀, t)`. So any unbiased estimator of the table's
parameters gives unbiased estimates of both, by plugging in: for a table linear in its parameters,
`Σᵢ aᵢ table(xᵢ, yᵢ)` evaluated at Henderson III / MINQUE's `θ̂` is unbiased for its true value,
whatever the fixed effects (`Model.henderson_plugIn_unbiased`). Henderson III reads only the cells
its forms touch (`Model.henderson_eq_of_support`): with forms supported on the observed cells the
estimate is a function of the triangle alone, even though the target needs the table on future
cells (the model carries it there).

**The factor model given its shape** `Γ = γΓ₀` (per-cohort loadings, `henderson_factor_unbiased`):
`seenCovHat`, `seenVarHat` are unbiased for `seenᵀℓ` and `seenᵀK seen`, and the plug-in
`ZHat = p · seenCovHat / ((1 - p) · seenVarHat)` is `Z*` with each moment replaced by an
unbiased estimate (`benktander_bestZ_plugIn`). The ratio itself is not unbiased, and its
denominator can be `≤ 0` on a given triangle; nothing here bounds its error.
Distribution-free throughout.
-/

open Finset Matrix

namespace Credibility

namespace Model

section PlugIn

variable {J T L B : Type*} [Fintype J] [Fintype T] [Fintype L] [DecidableEq L] [Fintype B]

/-- **A linear combination of table entries, plugged in, is unbiased**: for a table
`ΣₗθₗVₗ`, invariant forms and a nonsingular Henderson system, `Σᵢ aᵢ table_θ̂(xᵢ, yᵢ)` is unbiased
for `Σᵢ aᵢ table_θ(xᵢ, yᵢ)`, for every `θ` and every fixed effect. -/
theorem henderson_plugIn_unbiased {ι : Type*} [Fintype ι] {Q V : L → Matrix (J × T) (J × T) ℝ}
    {D : Matrix (J × T) B ℝ} (hQ : ∀ k, Q k * D = 0) (hH : IsUnit (hendersonMat Q V).det)
    (θ : L → ℝ) (a : ι → ℝ) (x y : ι → J × T) :
    UnbiasedMean (linTable V θ) D
      (fun X => ∑ i, a i * linTable V (henderson Q V X) (x i) (y i))
      (∑ i, a i * linTable V θ (x i) (y i)) := by
  refine (UnbiasedMean.sum univ fun i _ =>
    (UnbiasedMean.sum univ fun l _ =>
      (henderson_unbiased hQ hH θ l).const_mul (a i * V l (x i) (y i)))).congr
    (fun X => ?_) ?_ <;>
  · refine sum_congr rfl fun i _ => ?_
    simp only [linTable, mul_sum]
    exact sum_congr rfl fun l _ => by ring

/-- **Henderson III reads only the cells its forms touch**: if every `Qₖ` vanishes outside the
observed cells (`Qₖ x y = 0` unless `obs x` and `obs y`), the estimate depends on the data only
through the observed cells. For a triangle: forms supported on the triangle give an estimate
from the triangle alone. -/
theorem henderson_eq_of_support {Q V : L → Matrix (J × T) (J × T) ℝ} {obs : J × T → Prop}
    (hQ : ∀ k x y, ¬ (obs x ∧ obs y) → Q k x y = 0) {X X' : J × T → ℝ}
    (hX : ∀ x, obs x → X x = X' x) : henderson Q V X = henderson Q V X' := by
  have h : (fun k => quad (Q k) X) = fun k => quad (Q k) X' := by
    funext k
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : obs x ∧ obs y
    · rw [hX x hxy.1, hX y hxy.2]
    · simp [hQ k x y hxy]
  simp only [henderson, h]

end PlugIn

end Model

namespace Factor

variable {J T n B : Type*} [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T]
  [Fintype n] [DecidableEq n] [Fintype B] (M : Factor J T) (c : n → J × T)

omit [Fintype J] [Fintype T] [DecidableEq n] in
/-- `Var R = seenᵀK seen` as a combination of table entries over pairs of observed cells. -/
theorem seen_KL_seen_eq (L : J → T → ℝ) (j₀ : J) :
    seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀)
      = ∑ pq : n × n, seen c j₀ pq.1 * seen c j₀ pq.2
          * M.obsCovL L (c pq.1).1 (c pq.2).1 (c pq.1).2 (c pq.2).2 := by
  simp only [dotProduct, mulVec, KL, of_apply, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

omit [Fintype J] [DecidableEq n] in
/-- `Cov(V, R) = seenᵀℓ` as a combination of table entries: observed cell against target cell. -/
theorem seen_ellL_eq (L : J → T → ℝ) (j₀ : J) (b : T → ℝ) :
    seen c j₀ ⬝ᵥ M.ellL c L j₀ b
      = ∑ pt : n × T, seen c j₀ pt.1 * b pt.2 * M.obsCovL L (c pt.1).1 j₀ (c pt.1).2 pt.2 := by
  simp only [dotProduct, ellL, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun t _ => by ring

omit [Fintype J] [Fintype T] in
/-- The per-cohort table `covG 0` is `obsCov`. -/
theorem covG_zero_apply (x y : J × T) : M.covG 0 x y = M.obsCov x.1 y.1 x.2 y.2 := by
  simp [covG, obsCovG]

variable (Γ₀ : Matrix T T ℝ) (Q : Par J → Matrix (J × T) (J × T) ℝ)

/-- The fitted table: `shapeTable` at Henderson III's estimates from the data `X`. -/
noncomputable def tableHat (X : J × T → ℝ) : J × T → J × T → ℝ :=
  Model.linTable (shapeBasis Γ₀ M.w) (Model.henderson Q (shapeBasis Γ₀ M.w) X)

/-- The plug-in `Var R`: `seenᵀK̂ seen` from the fitted table. -/
noncomputable def seenVarHat (j₀ : J) (X : J × T → ℝ) : ℝ :=
  ∑ pq : n × n, seen c j₀ pq.1 * seen c j₀ pq.2 * M.tableHat Γ₀ Q X (c pq.1) (c pq.2)

/-- The plug-in `Cov(V, R)`: `seenᵀℓ̂` from the fitted table, on observed and future cells. -/
noncomputable def seenCovHat (j₀ : J) (b : T → ℝ) (X : J × T → ℝ) : ℝ :=
  ∑ pt : n × T, seen c j₀ pt.1 * b pt.2 * M.tableHat Γ₀ Q X (c pt.1) (j₀, pt.2)

/-- **The plug-in best CL weight**: `Z*` with both moments replaced by their estimates. -/
noncomputable def benktanderZHat (j₀ : J) (b : T → ℝ) (p : ℝ) (X : J × T → ℝ) : ℝ :=
  p * M.seenCovHat c Γ₀ Q j₀ b X / ((1 - p) * M.seenVarHat c Γ₀ Q j₀ X)

/-- **A plug-in `Z*` for a paid triangle** (Finding 76, estimation). In the factor model given its
shape `Γ = γΓ₀`, with per-cohort loadings, invariant forms (`QₖD = 0`, `D` the design of the
means, e.g. the development pattern) and a nonsingular Henderson system:
`seenCovHat` is unbiased for `Cov(V, R) = seenᵀℓ`, `seenVarHat` for `Var R = seenᵀK seen`,
for every fixed effect; and `Z* = p · seenᵀℓ / ((1 - p) · seenᵀK seen)`
(`benktander_bestZ`). So `benktanderZHat` is `Z*` with each moment replaced by an unbiased
estimate (a ratio estimator: the ratio itself is not unbiased). -/
theorem benktander_bestZ_plugIn {γ : ℝ} (hΓ : M.Γ = γ • Γ₀) {D : Matrix (J × T) B ℝ}
    (hQ : ∀ k, Q k * D = 0) (hH : IsUnit (Model.hendersonMat Q (shapeBasis Γ₀ M.w)).det)
    (hc : Function.Injective c) {j₀ : J} (hrow : ∃ i, (c i).1 = j₀) (b : T → ℝ) {p : ℝ}
    (hp : p ≠ 0) (hp1 : p ≠ 1) :
    Model.UnbiasedMean (M.covG 0) D (M.seenCovHat c Γ₀ Q j₀ b)
        (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
      ∧ Model.UnbiasedMean (M.covG 0) D (M.seenVarHat c Γ₀ Q j₀)
        (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))
      ∧ (Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))
          (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
          (M.varL (fun j _ => M.load j) j₀ b)).bestZ
        = p * (seen c j₀ ⬝ᵥ M.ellL c (fun j _ => M.load j) j₀ b)
          / ((1 - p) * (seen c j₀ ⬝ᵥ (M.KL c (fun j _ => M.load j) *ᵥ seen c j₀))) := by
  have hT := M.covG_zero_eq_shapeTable hΓ
  rw [shapeTable_eq_linTable] at hT
  refine ⟨?_, ?_, M.benktander_bestZ (fun j _ => M.load j) hc hrow b hp hp1⟩
  · rw [hT]
    refine (Model.henderson_plugIn_unbiased hQ hH _ (fun pt : n × T => seen c j₀ pt.1 * b pt.2)
      (fun pt => c pt.1) (fun pt => (j₀, pt.2))).congr (fun X => rfl) ?_
    rw [seen_ellL_eq, ← hT]
    simp only [covG_zero_apply, obsCov_eq_obsCovL]
  · rw [hT]
    refine (Model.henderson_plugIn_unbiased hQ hH _
      (fun pq : n × n => seen c j₀ pq.1 * seen c j₀ pq.2)
      (fun pq => c pq.1) (fun pq => c pq.2)).congr (fun X => rfl) ?_
    rw [seen_KL_seen_eq, ← hT]
    simp only [covG_zero_apply, obsCov_eq_obsCovL]

omit [DecidableEq n] in
/-- **The plug-in reads only the triangle**: if every form `Qₖ` vanishes outside the observed
cells (`range c`), `benktanderZHat` is the same for any two data sets that agree on the observed
cells: a function of the paid triangle alone. -/
theorem benktanderZHat_eq_of_support
    (hQ : ∀ k x y, ¬ ((∃ i, c i = x) ∧ ∃ i, c i = y) → Q k x y = 0) (j₀ : J) (b : T → ℝ)
    (p : ℝ) {X X' : J × T → ℝ} (hX : ∀ i, X (c i) = X' (c i)) :
    M.benktanderZHat c Γ₀ Q j₀ b p X = M.benktanderZHat c Γ₀ Q j₀ b p X' := by
  have h : Model.henderson Q (shapeBasis Γ₀ M.w) X = Model.henderson Q (shapeBasis Γ₀ M.w) X' :=
    Model.henderson_eq_of_support hQ fun x ⟨i, hi⟩ => hi ▸ hX i
  simp only [benktanderZHat, seenCovHat, seenVarHat, tableHat, h]

end Factor

end Credibility
