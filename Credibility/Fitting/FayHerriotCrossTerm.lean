import Credibility.Fitting.BlupCrossTerm
/-!
# The Fay–Herriot plug-in's cross term in closed form (parts E with D and G; U4c, Finding 109)

The Fay–Herriot model (small-area estimation): area `j` has the direct estimate
`yⱼ = xⱼᵀβ + vⱼ + eⱼ`, area effects `vⱼ` with variance `ψ` and sampling errors `eⱼ` with
*known* variances `Dⱼ`, all uncorrelated, so `K = diag D + ψ·1`. The target is the area mean
`θᵢ = x₀ᵀβ + vᵢ` (without `eᵢ`): `cov(yⱼ, θᵢ) = ψ[j = i]`, `Var θᵢ = ψ`. The variance `ψ` is
fitted by a Henderson form with the known part removed, Prasad–Rao's
`ψ̂ = (yᵀQy − tr(QD))/tr(Q)` (`Core.hendersonKnown` with one parameter, `V = 1`).

* `load`, `c4`: the joint data–target vector (`Option n`, `θᵢ` at `none`) as loadings on the
  independent sources `vⱼ` (`Sum.inl j`) and `eⱼ` (`Sum.inr j`), with fourth cumulants `c₄v`
  (common to the area effects) and `c₄eⱼ`; `kappa4_sum_eq`: the fourth-cumulant sum of
  `Core.Target.crossTerm_blup` is then `Σⱼ Qⱼⱼgⱼ(c₄v(d*ⱼ − [j = i]) + c₄eⱼd*ⱼ)`;
* `crossTerm_prasadRao`: **the exact first-order cross term for any design and any invariant
  symmetric `Q`**, `2E[AB] = (2/tr Q) Σⱼ Qⱼⱼ gⱼ (c₄v(d*ⱼ − [j = i]) + c₄eⱼ d*ⱼ)`, `d*` the BLUP
  weights and `g = ∂d*/∂ψ`;
* `crossTerm_prasadRao_known_mean`: with no fixed effects to estimate (`q` empty) and `Q = 1`,
  `d* = ψ/(ψ + Dᵢ) eᵢ`, `g = Dᵢ/(ψ + Dᵢ)² eᵢ`, and with `c₄v = κ_vψ²`, `c₄eᵢ = κ_eDᵢ²` (excess
  kurtoses) `2E[AB] = 2ψDᵢ²(Dᵢκ_e − ψκ_v)/(m(ψ + Dᵢ)³)`: exactly twice Chen, Lahiri & Rao's
  (2025) `g₄`, which enters their MSPE as `2g₄`. With a design, the difference is of order
  `m⁻²` (derivation in `FINDINGS.md`, Finding 109).

No distribution is assumed: only the sources' fourth cumulants enter.
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Credibility.FayHerriot

variable {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]

/-- Loadings of the joint vector on the independent sources: the direct estimate `yₐ`
(`some a`) loads on its area effect `vₐ` (`Sum.inl a`) and its sampling error `eₐ`
(`Sum.inr a`); the target `θᵢ` (`none`) loads on `vᵢ` only. -/
def load (i : n) : Matrix (Option n) (n ⊕ n) ℝ := fun o s =>
  o.elim (s.elim (fun j => if j = i then 1 else 0) fun _ => 0)
    fun a => s.elim (fun j => if j = a then 1 else 0) fun j => if j = a then 1 else 0

/-- The sources' fourth cumulants: `c₄v` for every area effect, `c₄eⱼ` for the sampling
errors. -/
def c4 (c₄v : ℝ) (c₄e : n → ℝ) : n ⊕ n → ℝ := Sum.elim (fun _ => c₄v) c₄e

/-- **The fourth-cumulant sum of the BLUP's cross term, Fay–Herriot sources**: with the joint
table `κ₄ = Σₛ c₄ₛ BₛBₛBₛBₛ` of independent area effects and sampling errors,
`Σ Qₐ_b aₒ g_c κ₄(a, b, o, c) = Σⱼ Qⱼⱼ gⱼ (c₄v(dⱼ − [j = i]) + c₄eⱼ dⱼ)`, `a = (d, −1)`. -/
lemma kappa4_sum_eq (i : n) (c₄v : ℝ) (c₄e : n → ℝ) (κ₄ : Option n → Option n → Option n → Option n → ℝ)
    (h₄ : ∀ o₁ o₂ o₃ o₄, κ₄ o₁ o₂ o₃ o₄
      = ∑ s, c4 c₄v c₄e s * load i o₁ s * load i o₂ s * load i o₃ s * load i o₄ s)
    (Q : Matrix n n ℝ) (d g : n → ℝ) :
    ∑ a, ∑ b, ∑ o, ∑ c, Q a b * Core.padVec d (-1) o * g c * κ₄ (some a) (some b) o (some c)
      = ∑ j, Q j j * g j * (c₄v * (d j - if j = i then 1 else 0) + c₄e j * d j) := by
  have hpad : ∑ a, ∑ b, ∑ o, ∑ c, Q a b * Core.padVec d (-1) o * g c * κ₄ (some a) (some b) o (some c)
      = ∑ o₁, ∑ o₂, ∑ o, ∑ c, Core.padMat Q o₁ o₂ * Core.padVec d (-1) o
          * Core.padVec g 0 c * κ₄ o₁ o₂ o c := by
    simp [Fintype.sum_option, Core.padMat, Core.padVec]
  rw [hpad, Cumulants.sum_kappa4_sources _ (load i) _ κ₄ h₄, Fintype.sum_sum_type, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp [c4, load, Core.padMat, Core.padVec, Matrix.mul_apply, mulVec, dotProduct,
    Fintype.sum_option, transpose_apply]
  split_ifs <;> ring

/-- The Henderson system of one form `Q` against `V = 1` is the `1 × 1` matrix `tr Q`. -/
lemma hendersonMat_one (Q : Matrix n n ℝ) :
    Core.hendersonMat (fun _ : Unit => Q) (fun _ => (1 : Matrix n n ℝ)) = of fun _ _ => trace Q := by
  classical
  ext; simp [Core.hendersonMat, Matrix.one_apply, trace]

lemma hendersonMat_one_inv (Q : Matrix n n ℝ) (hQ : trace Q ≠ 0) :
    (Core.hendersonMat (fun _ : Unit => Q) (fun _ => (1 : Matrix n n ℝ)))⁻¹
      = of fun _ _ => (trace Q)⁻¹ := by
  rw [hendersonMat_one]
  refine inv_eq_left_inv ?_
  ext; simp [Matrix.mul_apply, inv_mul_cancel₀ hQ]

/-- **The Fay–Herriot plug-in's first-order cross term, exact, for any design.** Direct
estimates `y` and target `θᵢ` (`Core.Target`) in `L⁴` with `K = diag D + ψ·1`, `cov(y, θᵢ) = ψeᵢ`,
`Var θᵢ = ψ`; `ψ̂ = (yᵀQy − tr(QD))/tr(Q)` for a symmetric `Q` with `QX = 0` and `tr Q ≠ 0`
(Prasad–Rao: `Q` the OLS residual projector); the joint fourth cumulants are those of
independent area effects (`c₄v`) and sampling errors (`c₄eⱼ`). For the BLUP `d*`, error
`A = d*ᵀy − θᵢ`, and `B = (ψ̂ − ψ) gᵀy` with `g = ∂d*/∂ψ = blup K X (eᵢ − d*) 0`,
`2E[AB] = (2/tr Q) Σⱼ Qⱼⱼ gⱼ (c₄v(d*ⱼ − [j = i]) + c₄eⱼ d*ⱼ)`. -/
theorem crossTerm_prasadRao {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Matrix n q ℝ} {x₀ β : q → ℝ} (D : n → ℝ) (ψ : ℝ) (i : n)
    (T : Core.Target (diagonal D + ψ • 1) (ψ • Pi.single i 1) ψ X x₀ β P)
    (hx : ∀ j, MemLp (T.x j) 4 P) (hY : MemLp T.Y 4 P)
    (c₄v : ℝ) (c₄e : n → ℝ) (κ₄ : Option n → Option n → Option n → Option n → ℝ)
    (h4 : Cumulants.HasFourthCumulant T.joint (Core.jointMean X x₀ β)
      (Core.jointCov (diagonal D + ψ • 1) (ψ • Pi.single i 1) ψ) κ₄ P)
    (h₄ : ∀ o₁ o₂ o₃ o₄, κ₄ o₁ o₂ o₃ o₄
      = ∑ s, c4 c₄v c₄e s * load i o₁ s * load i o₂ s * load i o₃ s * load i o₄ s)
    {Q : Matrix n n ℝ} (hQs : Qᵀ = Q) (hQX : Q * X = 0) (hQ : trace Q ≠ 0)
    (hK : IsUnit (diagonal D + ψ • 1).det) (hM : IsUnit (Xᵀ * (diagonal D + ψ • 1)⁻¹ * X).det) :
    let d := Core.blup (diagonal D + ψ • 1) X (ψ • Pi.single i 1) x₀
    let g := Core.blupDeriv (diagonal D + ψ • 1) 1 X (ψ • Pi.single i 1) (Pi.single i 1) x₀
    2 * ∫ ω, (Core.portLin T.x d ω - T.Y ω)
        * ((Core.hendersonKnown (fun _ : Unit => Q) (fun _ => 1) (diagonal D)
            (fun j => T.x j ω) () - ψ) * Core.portLin T.x g ω) ∂P
      = 2 / trace Q * ∑ j, Q j j * g j * (c₄v * (d j - if j = i then 1 else 0) + c₄e j * d j) := by
  intro d g
  have hH : IsUnit (Core.hendersonMat (fun _ : Unit => Q) (fun _ => (1 : Matrix n n ℝ))).det := by
    rw [hendersonMat_one, det_unique]; exact isUnit_iff_ne_zero.2 hQ
  have key := T.crossTerm_blup_deriv hx hY κ₄ h4 (Q := fun _ : Unit => Q)
    (V := fun _ => (1 : Matrix n n ℝ)) (fun _ a b => by simpa using congrFun (congrFun hQs a) b) (fun _ => hQX)
    hH (diagonal D) (fun _ => ψ) (by simp) hK hM (fun _ => Pi.single i 1)
  simp only [Fintype.univ_unit, sum_singleton, hendersonMat_one_inv Q hQ, of_apply,
    kappa4_sum_eq i c₄v c₄e κ₄ h₄] at key
  rw [key, div_eq_mul_inv]; ring

section KnownMean

variable [IsEmpty q]

omit [Fintype n] in
lemma diag_add_smul_one (D : n → ℝ) (ψ : ℝ) :
    diagonal D + ψ • (1 : Matrix n n ℝ) = diagonal fun j => D j + ψ := by
  ext a b; by_cases h : a = b <;> simp [h]

lemma isUnit_det_diag {D : n → ℝ} {ψ : ℝ} (hD : ∀ j, D j + ψ ≠ 0) :
    IsUnit (diagonal D + ψ • (1 : Matrix n n ℝ)).det := by
  rw [diag_add_smul_one, det_diagonal]
  exact isUnit_iff_ne_zero.2 (prod_ne_zero_iff.2 fun j _ => hD j)

lemma isUnit_det_empty (A : Matrix q q ℝ) : IsUnit A.det := by
  rw [det_isEmpty]; exact isUnit_one

/-- With no fixed effects to estimate and `K` diagonal, the BLUP of a target correlated with
area `i` only weights area `i`: `blup (diag D + ψ·1) X (c eᵢ) x₀ = c/(Dᵢ + ψ) eᵢ`. -/
lemma blup_single {D : n → ℝ} {ψ : ℝ} (hD : ∀ j, D j + ψ ≠ 0) (X : Matrix n q ℝ) (i : n) (c : ℝ)
    (x₀ : q → ℝ) :
    Core.blup (diagonal D + ψ • 1) X (Pi.single i c) x₀ = Pi.single i (c / (D i + ψ)) := by
  refine (Core.eq_blup_of_isUnit (isUnit_det_diag hD) (isUnit_det_empty _) (c := 0) ?_
    (funext fun b => isEmptyElim b)).symm
  rw [diag_add_smul_one, diagonal_mulVec_single, mulVec_zero, add_zero]
  congr 1; field_simp [hD i]

lemma blup_smul_single {D : n → ℝ} {ψ : ℝ} (hD : ∀ j, D j + ψ ≠ 0) (X : Matrix n q ℝ) (i : n)
    (x₀ : q → ℝ) :
    Core.blup (diagonal D + ψ • 1) X (ψ • Pi.single i 1) x₀ = Pi.single i (ψ / (D i + ψ)) := by
  rw [← Pi.single_smul', smul_eq_mul, mul_one, blup_single hD]

lemma blupDeriv_single {D : n → ℝ} {ψ : ℝ} (hD : ∀ j, D j + ψ ≠ 0) (X : Matrix n q ℝ) (i : n)
    (x₀ : q → ℝ) :
    Core.blupDeriv (diagonal D + ψ • 1) 1 X (ψ • Pi.single i 1) (Pi.single i 1) x₀
      = Pi.single i (D i / (D i + ψ) ^ 2) := by
  rw [Core.blupDeriv, blup_smul_single hD, one_mulVec, ← Pi.single_sub, blup_single hD]
  congr 1; field_simp [hD i]; ring

/-- **Chen, Lahiri & Rao's `g₄`, exactly, when the mean is known.** In `crossTerm_prasadRao`
with no fixed effects to estimate (`q` empty), `Q = 1` (`ψ̂ = (Σⱼ yⱼ² − Σⱼ Dⱼ)/m`), and the
sources' fourth cumulants written with excess kurtoses, `c₄v = κ_vψ²`, `c₄eⱼ = κ_eⱼDⱼ²`:
`2E[AB] = 2ψDᵢ²(Dᵢκ_eᵢ − ψκ_v)/(m(ψ + Dᵢ)³)`, twice their `g₄` (their MSPE has `2g₄`). -/
theorem crossTerm_prasadRao_known_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Matrix n q ℝ} {x₀ β : q → ℝ} (D : n → ℝ) (ψ : ℝ) (i : n)
    (hD : ∀ j, D j + ψ ≠ 0)
    (T : Core.Target (diagonal D + ψ • 1) (ψ • Pi.single i 1) ψ X x₀ β P)
    (hx : ∀ j, MemLp (T.x j) 4 P) (hY : MemLp T.Y 4 P)
    (κv : ℝ) (κe : n → ℝ) (κ₄ : Option n → Option n → Option n → Option n → ℝ)
    (h4 : Cumulants.HasFourthCumulant T.joint (Core.jointMean X x₀ β)
      (Core.jointCov (diagonal D + ψ • 1) (ψ • Pi.single i 1) ψ) κ₄ P)
    (h₄ : ∀ o₁ o₂ o₃ o₄, κ₄ o₁ o₂ o₃ o₄ = ∑ s, c4 (κv * ψ ^ 2) (fun j => κe j * D j ^ 2) s
      * load i o₁ s * load i o₂ s * load i o₃ s * load i o₄ s) :
    2 * ∫ ω, (Core.portLin T.x (Pi.single i (ψ / (D i + ψ))) ω - T.Y ω)
        * ((Core.hendersonKnown (fun _ : Unit => (1 : Matrix n n ℝ)) (fun _ => 1) (diagonal D)
            (fun j => T.x j ω) () - ψ) * Core.portLin T.x (Pi.single i (D i / (D i + ψ) ^ 2)) ω) ∂P
      = 2 * (ψ * D i ^ 2 / (Fintype.card n * (ψ + D i) ^ 3) * (D i * κe i - ψ * κv)) := by
  have : Nonempty n := ⟨i⟩
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key := crossTerm_prasadRao D ψ i T hx hY (κv * ψ ^ 2) (fun j => κe j * D j ^ 2) κ₄ h4 h₄
    (Q := 1) (by simp) (by ext a b; exact isEmptyElim b) (by simp)
    (isUnit_det_diag hD) (isUnit_det_empty _)
  simp only [blup_smul_single hD, blupDeriv_single hD] at key
  rw [key, trace_one]
  have hDi := hD i
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp only [one_apply_eq, Pi.single_eq_same, ite_true]
  rw [add_comm ψ (D i)]
  field_simp
  ring

end KnownMean

end Credibility.FayHerriot
