import Credibility.Fitting.BlupCrossTerm
import Credibility.Models.Shock
/-!
# The year-shock plug-in's cross term in closed form (parts E with D and G; U4c, Finding 109)

Cohort `j` in period `t` has the cell `yⱼₜ = xⱼₜᵀβ + uⱼ + ηₜ + eⱼₜ`: cohort levels `uⱼ` (variance
`τ²`), one **year shock** `ηₜ` per period shared by all cohorts (variance `c`), and cell noise `eⱼₜ`
(variance `s²/wⱼₜ`), all uncorrelated. So `K = c·V_η + τ²·V_u + s²·V_e` with
`V_η = [t = t']`, `V_u = [j = j']`, `V_e = diag(1/w)` (`V`, `par`, `K`): `Shock`'s covariance
with one common shock, `C = c·11ᵀ`, one `s²` (`K_apply`). The target is cohort `i`'s level
`x₀ᵀβ + uᵢ`: `cov(yⱼₜ, θᵢ) = τ²[j = i]` (`ℓ = τ²·row i`). All three components are fitted by any
Henderson III / MINQUE forms `Q₀, Q₁, Q₂` (symmetric, `QₖX = 0`, Henderson matrix `H` invertible).

* `load`, `c4`: the joint data–target vector (`Option (J × T)`, `θᵢ` at `none`) as loadings on the
  independent sources `uⱼ` (`inl j`), `ηₜ` (`inr (inl t)`) and `eⱼₜ` (`inr (inr (j, t))`), with
  fourth cumulants `c₄u` (common to the levels), `c₄η` (common to the shocks) and `c₄eⱼₜ`;
* `kappa4_sum_eq`: the fourth-cumulant sum of `Core.Target.crossTerm_blup` is then a sum over
  cohorts, periods and cells: `c₄u Σⱼ Q[j,j](dⱼ· − [j = i])gⱼ· + c₄η Σₜ Q[t,t]d·ₜg·ₜ +
  Σⱼₜ c₄eⱼₜ Qⱼₜ,ⱼₜ dⱼₜgⱼₜ`, with `Q[j,j]` the sum of `Q` over the cells of cohort `j`, `Q[t,t]` over
  those of period `t`, `dⱼ·`, `d·ₜ` the cohort and period sums of the weights;
* `crossTerm_yearShock`: **the exact first-order cross term for any design and any invariant
  forms**, `2E[AB] = 2 Σₗₖ (H⁻¹)ₗₖ (that sum for `Qₖ`, `gₗ`)`, `d*` the BLUP weights and
  `gₗ = ∂d*/∂θₗ` (`gₗ = blup K X (wₗ − Vₗd*) 0`, `w_τ = row i`, `w_c = w_s = 0`).

No distribution is assumed: only the sources' fourth cumulants enter; skewness does not.
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Credibility.YearShock

variable {J T q : Type*} [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
  [Fintype q] [DecidableEq q]

/-- The three variance tables: `V 0` the year shock (`[t = t']`), `V 1` the cohort level
(`[j = j']`), `V 2` the cell noise (`diag(1/w)`). -/
noncomputable def V (w : J → T → ℝ) : Fin 3 → Matrix (J × T) (J × T) ℝ :=
  ![of fun p p' => if p.2 = p'.2 then 1 else 0, of fun p p' => if p.1 = p'.1 then 1 else 0,
    of fun p p' => if p = p' then 1 / w p.1 p.2 else 0]

/-- The parameters `θ = (c, τ², s²)`. -/
def par (c τ2 s2 : ℝ) : Fin 3 → ℝ := ![c, τ2, s2]

/-- The cell covariance `K = c·V₀ + τ²·V₁ + s²·V₂`. -/
noncomputable def K (w : J → T → ℝ) (c τ2 s2 : ℝ) : Matrix (J × T) (J × T) ℝ :=
  ∑ l, par c τ2 s2 l • V w l

omit [Fintype J] [Fintype T] in
/-- `K` is `Shock`'s covariance with one common shock `C = c·11ᵀ` and one noise variance `s²`. -/
lemma K_apply (w : J → T → ℝ) (c τ2 s2 : ℝ) (p p' : J × T) :
    K w c τ2 s2 p p' = shockCov w (of fun _ _ => c) (fun _ => s2) τ2 p p' := by
  rcases p with ⟨j, t⟩; rcases p' with ⟨j', t'⟩
  simp only [K, V, par, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, shockCov,
    of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, smul_eq_mul, Prod.mk.injEq]
  by_cases ht : t = t' <;> by_cases hj : j = j' <;> simp [ht, hj]
  ring

/-- The target's covariance with the cells: `τ²` on cohort `i`'s cells. -/
def row (i : J) : J × T → ℝ := fun p => if p.1 = i then 1 else 0

/-- Loadings of the joint vector on the independent sources: the cell `(j, t)` loads on the
level `uⱼ` (`inl j`), the shock `ηₜ` (`inr (inl t)`) and its noise `eⱼₜ` (`inr (inr (j, t))`);
the target `θᵢ` (`none`) loads on `uᵢ` only. -/
def load (i : J) : Matrix (Option (J × T)) (J ⊕ T ⊕ (J × T)) ℝ := fun o s =>
  o.elim (s.elim (fun j => if j = i then 1 else 0) fun _ => 0)
    fun p => s.elim (fun j => if j = p.1 then 1 else 0)
      (Sum.elim (fun t => if t = p.2 then 1 else 0) fun p' => if p' = p then 1 else 0)

/-- The sources' fourth cumulants: `c₄u` for every level, `c₄η` for every shock, `c₄eⱼₜ` for
the cell noise. -/
def c4 (c₄u c₄η : ℝ) (c₄e : J × T → ℝ) : J ⊕ T ⊕ (J × T) → ℝ :=
  Sum.elim (fun _ => c₄u) (Sum.elim (fun _ => c₄η) c₄e)

/-- The fourth-cumulant sum of the cross term for the form `Q`, weights `d` and
direction `g`, summed by source (cohort levels, year shocks, cells). -/
def kappaSum (i : J) (c₄u c₄η : ℝ) (c₄e : J × T → ℝ) (Q : Matrix (J × T) (J × T) ℝ)
    (d g : J × T → ℝ) : ℝ :=
  c₄u * ∑ j, (∑ t, ∑ t', Q (j, t) (j, t')) * ((∑ t, d (j, t)) - if j = i then 1 else 0)
      * ∑ t, g (j, t)
    + c₄η * ∑ t, (∑ j, ∑ j', Q (j, t) (j', t)) * (∑ j, d (j, t)) * ∑ j, g (j, t)
    + ∑ p, c₄e p * Q p p * d p * g p

/-- **The fourth-cumulant sum of the BLUP's cross term, year-shock sources**: with the joint
table `κ₄ = Σₛ c₄ₛ BₛBₛBₛBₛ` of independent levels, year shocks and cell noise,
`Σ Q_ab aₒ g_c κ₄(a, b, o, c)` (`a = (d, −1)`) is
`c₄u Σⱼ Q[j,j](dⱼ· − [j = i])gⱼ· + c₄η Σₜ Q[t,t]d·ₜg·ₜ + Σⱼₜ c₄eⱼₜ Qⱼₜ,ⱼₜ dⱼₜgⱼₜ`. -/
lemma kappa4_sum_eq (i : J) (c₄u c₄η : ℝ) (c₄e : J × T → ℝ)
    (κ₄ : Option (J × T) → Option (J × T) → Option (J × T) → Option (J × T) → ℝ)
    (h₄ : ∀ o₁ o₂ o₃ o₄, κ₄ o₁ o₂ o₃ o₄
      = ∑ s, c4 c₄u c₄η c₄e s * load i o₁ s * load i o₂ s * load i o₃ s * load i o₄ s)
    (Q : Matrix (J × T) (J × T) ℝ) (d g : J × T → ℝ) :
    ∑ a, ∑ b, ∑ o, ∑ c, Q a b * Core.padVec d (-1) o * g c * κ₄ (some a) (some b) o (some c)
      = kappaSum i c₄u c₄η c₄e Q d g := by
  unfold kappaSum
  have hpad : ∑ a, ∑ b, ∑ o, ∑ c, Q a b * Core.padVec d (-1) o * g c * κ₄ (some a) (some b) o (some c)
      = ∑ o₁, ∑ o₂, ∑ o, ∑ c, Core.padMat Q o₁ o₂ * Core.padVec d (-1) o
          * Core.padVec g 0 c * κ₄ o₁ o₂ o c := by
    simp [Fintype.sum_option, Core.padMat, Core.padVec]
  rw [hpad, Cumulants.sum_kappa4_sources _ (load i) _ κ₄ h₄, Fintype.sum_sum_type,
    Fintype.sum_sum_type, add_assoc]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [c4, Sum.elim_inl, Matrix.mul_apply, transpose_apply, mulVec, dotProduct,
      Fintype.sum_option, load, Core.padMat, Core.padVec, Option.elim, Sum.elim_inl,
      Fintype.sum_prod_type]
    simp [ite_mul, mul_ite, sum_ite_eq, Finset.sum_mul, Finset.mul_sum]
    split_ifs <;> refine sum_congr rfl fun _ _ => ?_ <;> rw [Finset.sum_comm] <;>
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [c4, Sum.elim_inr, Sum.elim_inl, Matrix.mul_apply, transpose_apply, mulVec,
      dotProduct, Fintype.sum_option, load, Core.padMat, Core.padVec, Option.elim,
      Fintype.sum_prod_type]
    simp [ite_mul, mul_ite, sum_ite_eq, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine sum_congr rfl fun p _ => ?_
    simp only [c4, Sum.elim_inr, Matrix.mul_apply, transpose_apply, mulVec,
      dotProduct, Fintype.sum_option, load, Core.padMat, Core.padVec, Option.elim]
    simp [ite_mul, mul_ite, sum_ite_eq]

/-- The directions `wₗ = ∂ℓ/∂θₗ` of the target covariance `ℓ = τ²·row i`: `0`, `row i`, `0`. -/
def dir (i : J) : Fin 3 → J × T → ℝ := ![0, row i, 0]

/-- **The year-shock plug-in's first-order cross term, exact, for any design.** Cells `y` and
target `θᵢ` (`Core.Target`) in `L⁴` with `K = c·[t = t'] + τ²·[j = j'] + s²·diag(1/w)`,
`cov(y, θᵢ) = τ²·row i`; `θ̂ = (ĉ, τ̂², ŝ²) = H⁻¹(yᵀQₖy)ₖ` for any symmetric forms with `QₖX = 0`
and `H = (Σ Qₖ∘Vₗ)ₖₗ` invertible; the joint fourth cumulants are those of independent levels
(`c₄u`), year shocks (`c₄η`) and cell noise (`c₄eⱼₜ`). For the BLUP `d*`, error
`A = d*ᵀy − θᵢ`, and `B = Σₗ (θ̂ₗ − θₗ) gₗᵀy` with `gₗ = ∂d*/∂θₗ = blup K X (wₗ − Vₗd*) 0`,
`2E[AB] = 2 Σₗₖ (H⁻¹)ₗₖ kappaSum(Qₖ, d*, gₗ)`. -/
theorem crossTerm_yearShock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Matrix (J × T) q ℝ} {x₀ β : q → ℝ} (w : J → T → ℝ)
    (c τ2 s2 v : ℝ) (i : J)
    (Tg : Core.Target (K w c τ2 s2) (τ2 • row i) v X x₀ β P)
    (hx : ∀ p, MemLp (Tg.x p) 4 P) (hY : MemLp Tg.Y 4 P)
    (c₄u c₄η : ℝ) (c₄e : J × T → ℝ)
    (κ₄ : Option (J × T) → Option (J × T) → Option (J × T) → Option (J × T) → ℝ)
    (h4 : Cumulants.HasFourthCumulant Tg.joint (Core.jointMean X x₀ β)
      (Core.jointCov (K w c τ2 s2) (τ2 • row i) v) κ₄ P)
    (h₄ : ∀ o₁ o₂ o₃ o₄, κ₄ o₁ o₂ o₃ o₄
      = ∑ s, c4 c₄u c₄η c₄e s * load i o₁ s * load i o₂ s * load i o₃ s * load i o₄ s)
    {Q : Fin 3 → Matrix (J × T) (J × T) ℝ} (hQs : ∀ k a b, Q k b a = Q k a b)
    (hQX : ∀ k, Q k * X = 0) (hH : IsUnit (Core.hendersonMat Q (V w)).det)
    (hK : IsUnit (K w c τ2 s2).det) (hM : IsUnit (Xᵀ * (K w c τ2 s2)⁻¹ * X).det) :
    let d := Core.blup (K w c τ2 s2) X (τ2 • row i) x₀
    let g := fun l => Core.blupDeriv (K w c τ2 s2) (V w l) X (τ2 • row i) (dir i l) x₀
    2 * ∫ ω, (Core.portLin Tg.x d ω - Tg.Y ω)
        * ∑ l, (Core.hendersonKnown Q (V w) 0 (fun p => Tg.x p ω) l - par c τ2 s2 l)
          * Core.portLin Tg.x (g l) ω ∂P
      = 2 * ∑ l, ∑ k, (Core.hendersonMat Q (V w))⁻¹ l k * kappaSum i c₄u c₄η c₄e (Q k) d (g l) := by
  intro d g
  rw [Tg.crossTerm_blup_deriv hx hY κ₄ h4 hQs hQX hH 0 (par c τ2 s2) (by simp [K]) hK hM (dir i)]
  simp only [kappa4_sum_eq i c₄u c₄η c₄e κ₄ h₄]
  rfl

end Credibility.YearShock
