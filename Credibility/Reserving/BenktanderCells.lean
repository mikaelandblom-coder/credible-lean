import Credibility.Reserving.BenktanderMoments
import Credibility.Moments.FactorMoments
/-!
# Benktander in the cell model: seen and unseen as sums of cells (Finding 76)

`Benktander.lean` works with one accident row's reported amount `R` and unseen part `V`
through `r = Var R`, `c = Cov(R, V)`, `v = Var V`. In `Factor`'s cell model (loadings per
cell, `Factor.obsCovL`) take `R` = the sum of row `j₀`'s observed cells (`seen`: the
indicator of those cells) and `V = Σₜ bₜ X_{j₀t}` its future cells. Then
`Var R = seenᵀ K seen`, `Cov(V, R) = seenᵀ ℓ`, `Var V = v`, with `K = KL`, `ℓ = ellL`,
`v = varL`, and the best CL weight is (`benktander_bestZ`, a corollary of
`Benktander.bestZ_eq`)

  `Z* = p · seenᵀℓ / ((1 - p) · seenᵀK seen)`.

`Var R > 0` comes from `K ≻ 0` (`KL_posDef`) once the row has an observed cell
(`seen_var_pos`). For random cells with these covariances (`Cells`, `FactorMoments.lean`)
the blend at `Z*` minimises the true mean squared error (`Cells.benktander_mse_optimal`).
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Factor

variable {J T n : Type*} (M : Factor J T) [DecidableEq J] [DecidableEq T] [Fintype T]
  [Fintype n] [DecidableEq n] [Fintype J] {c : n → J × T}

variable (c) in
/-- The seen part of row `j₀`: the indicator of its observed cells, so `R = Σₚ seenₚ xₚ` is the
row's reported amount. -/
def seen (j₀ : J) : n → ℝ := fun q => if (c q).1 = j₀ then 1 else 0

/-- `Var R = seenᵀ K seen > 0` as soon as row `j₀` has an observed cell. -/
theorem seen_var_pos (L : J → T → ℝ) (hc : Function.Injective c) {j₀ : J}
    (hrow : ∃ i, (c i).1 = j₀) : 0 < seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀) := by
  obtain ⟨i, hi⟩ := hrow
  have hne : seen c j₀ ≠ 0 := fun h => by simpa [seen, hi] using congrFun h i
  simpa using (M.KL_posDef hc L).dotProduct_mulVec_pos hne

/-- **The best CL weight in the cell model** (Finding 76, multi-cell form). Row `j₀`'s reported
amount `R` is the sum of its observed cells, the unseen part `V = Σₜ bₜ X_{j₀t}` its future
cells (`b` = indicator of the future months). Reading `Var R = seenᵀKseen`,
`Cov(V, R) = seenᵀℓ` and `Var V = v` off the cell model's `K = KL`, `ℓ = ellL`, `v = varL`
(`Benktander.bestZ_eq`):
`Z* = p · Cov(V, R) / ((1 - p) · Var R)`. -/
theorem benktander_bestZ (L : J → T → ℝ) (hc : Function.Injective c) {j₀ : J}
    (hrow : ∃ i, (c i).1 = j₀) (b : T → ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    (Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀)) (seen c j₀ ⬝ᵥ M.ellL c L j₀ b)
        (M.varL L j₀ b)).bestZ
      = p * (seen c j₀ ⬝ᵥ M.ellL c L j₀ b)
          / ((1 - p) * (seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀))) :=
  Benktander.bestZ_eq hp hp1 (M.seen_var_pos L hc hrow).ne' _ _

/-- **…and the blend at `Z*` has the smallest error** among blends of CL and BF
(`Benktander.bestZ_optimal`). -/
theorem benktander_bestZ_optimal (L : J → T → ℝ) (hc : Function.Injective c) {j₀ : J}
    (hrow : ∃ i, (c i).1 = j₀) (b : T → ℝ) {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (z : ℝ) :
    (Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀)) (seen c j₀ ⬝ᵥ M.ellL c L j₀ b)
        (M.varL L j₀ b)).errVar
      (Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀))
        (seen c j₀ ⬝ᵥ M.ellL c L j₀ b) (M.varL L j₀ b)).bestZ
      ≤ (Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀))
          (seen c j₀ ⬝ᵥ M.ellL c L j₀ b) (M.varL L j₀ b)).errVar z :=
  Benktander.bestZ_optimal hp hp1 (M.seen_var_pos L hc hrow) _ _ z

namespace Cells

variable {Ω : Type*} [MeasurableSpace Ω] {J T n q : Type*} [Fintype q]
  [DecidableEq J] [DecidableEq T] [Fintype J] [Fintype T] [Fintype n] [DecidableEq n]
  {D : Matrix (J × T) q ℝ} {β : q → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {M : Factor J T} {L : J → T → ℝ}

/-- **The best CL weight minimises the true mean squared error, multi-cell form**: for random
cells with the covariances of the cell model (`Factor.obsCovL`), row `j₀`'s reported amount
`R = Σ` of its observed cells and its unseen part `V = Σₜ bₜX_{j₀t}`, with
`E R = p μ`, `E V = (1 - p) μ`, the blend of CL `R / p` and BF `R + (1 - p) μ` at
`Z* = p · seenᵀℓ / ((1 - p) · seenᵀK seen)` (`benktander_bestZ`) has the smallest
`E(Z · CL + (1 - Z) · BF - (R + V))²` (`Benktander.bestZ_mse_optimal`). -/
theorem benktander_mse_optimal (C : Cells (M.obsCovL L) D β P) {c : n → J × T}
    (hc : Function.Injective c) {j₀ : J} (hrow : ∃ i, (c i).1 = j₀) (b : T → ℝ)
    {p μ : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1)
    (hRm : P[Core.portLin (fun q => C.X (c q)) (seen c j₀)] = p * μ)
    (hVm : P[C.target j₀ b] = (1 - p) * μ) (z : ℝ) :
    P[fun ω => ((Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀))
          (seen c j₀ ⬝ᵥ M.ellL c L j₀ b) (M.varL L j₀ b)).bestZ
          * Benktander.cl p (Core.portLin (fun q => C.X (c q)) (seen c j₀)) ω
        + (1 - (Benktander.moments p (seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀))
          (seen c j₀ ⬝ᵥ M.ellL c L j₀ b) (M.varL L j₀ b)).bestZ)
          * Benktander.bf p μ (Core.portLin (fun q => C.X (c q)) (seen c j₀)) ω
        - Benktander.ult (Core.portLin (fun q => C.X (c q)) (seen c j₀)) (C.target j₀ b) ω) ^ 2]
      ≤ P[fun ω => (z * Benktander.cl p (Core.portLin (fun q => C.X (c q)) (seen c j₀)) ω
          + (1 - z) * Benktander.bf p μ (Core.portLin (fun q => C.X (c q)) (seen c j₀)) ω
          - Benktander.ult (Core.portLin (fun q => C.X (c q)) (seen c j₀)) (C.target j₀ b) ω)
            ^ 2] := by
  set T := C.toTarget c j₀ b
  set R := Core.portLin (fun q => C.X (c q)) (seen c j₀)
  have hr : Var[R; P] = seen c j₀ ⬝ᵥ (M.KL c L *ᵥ seen c j₀) := T.variance_portLin _
  have hcv : cov[R, C.target j₀ b; P] = seen c j₀ ⬝ᵥ M.ellL c L j₀ b := T.cov_portLin_Y _
  have hv : Var[C.target j₀ b; P] = M.varL L j₀ b := T.var_Y
  exact Benktander.bestZ_mse_optimal μ (T.memLp_portLin _) T.Y_memLp hr hcv hv hp hRm hVm
    hp1 (M.seen_var_pos L hc hrow) z

end Cells

end Factor
end Credibility
