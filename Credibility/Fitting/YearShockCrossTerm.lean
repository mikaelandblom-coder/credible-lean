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
  `gₗ = ∂d*/∂θₗ` (`gₗ = blup K X (wₗ − Vₗd*) 0`, `w_τ = row i`, `w_c = w_s = 0`);
* `crossTerm_yearShock_balanced`: **the balanced closed form** (`wⱼₜ = w`, `X = 1`, the ANOVA
  forms `Qₖ = PVₖP`, `P = I − 11ᵀ/(JT)`, common `c₄e`): with `ν = s²/(wT)`, `z = τ²/(τ² + ν)`,
  `2E[AB] = −(2(J − 1)/J²) z²(1 − z) ν (c₄u/τ⁴ + c₄e w²/(s⁴T))`; the shock (`c`, `c₄η`) drops out.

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

/-! ### Balanced design: the closed form

Equal volumes `wⱼₜ = w`, one intercept (`ones`), the ANOVA forms `Qₖ = PVₖP` (`projQ`,
`P = I − 11ᵀ/(JT)`, `projP`). The BLUP is `dBal` (`blup_bal`), its derivatives are multiples of
`vBal` (`blupDeriv_bal0`–`2`, coefficients `gCoef`), the Henderson matrix is `hBal`
(`hendersonMat_bal`) with inverse `hBalInv`, and `kappaSum_bal` evaluates the per-source sum. -/

lemma V_mulVec (w : J → T → ℝ) (x : J × T → ℝ) (p : J × T) :
    (V w 0 *ᵥ x) p = ∑ j, x (j, p.2) ∧ (V w 1 *ᵥ x) p = ∑ t, x (p.1, t)
      ∧ (V w 2 *ᵥ x) p = x p / w p.1 p.2 := by
  obtain ⟨j, t⟩ := p
  refine ⟨?_, ?_, ?_⟩
  · simp [V, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, Prod.ext_iff, ite_and]
  · simp [V, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · simp [V, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, Prod.ext_iff, ite_and,
      div_eq_inv_mul]

lemma K_mulVec (w : J → T → ℝ) (c τ2 s2 : ℝ) (x : J × T → ℝ) (p : J × T) :
    (K w c τ2 s2 *ᵥ x) p = c * ∑ j, x (j, p.2) + τ2 * ∑ t, x (p.1, t) + s2 * (x p / w p.1 p.2) := by
  obtain ⟨h0, h1, h2⟩ := V_mulVec w x p
  simp only [K, par, Fin.sum_univ_three, add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]


/-- The design of one intercept. -/
def ones : Matrix (J × T) Unit ℝ := of fun _ _ => 1

variable (J T) in
/-- `|J|` and `|T|` as reals. -/
noncomputable abbrev nJ : ℝ := Fintype.card J
variable (J T) in
noncomputable abbrev nT : ℝ := Fintype.card T

/-- The indicator `[j = i]`. -/
def ind (i j : J) : ℝ := if j = i then 1 else 0

/-- The balanced BLUP weights: `(z[j = i] + (1 − z)/J)/T`. -/
noncomputable def dBal (i : J) (z : ℝ) (p : J × T) : ℝ :=
  (z * ind i p.1 + (1 - z) / nJ J) / nT T

/-- The direction `vⱼₜ = ([j = i] − 1/J)/T`. -/
noncomputable def vBal (i : J) (p : J × T) : ℝ :=
  (ind i p.1 - 1 / nJ J) / nT T

section sums
variable [Nonempty J] [Nonempty T]

omit [DecidableEq J] in
variable (J) in
lemma nJ_ne : nJ J ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
omit [DecidableEq T] in
variable (T) in
lemma nT_ne : nT T ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero

omit [DecidableEq T] in
lemma sum_dBal_t (i : J) (z : ℝ) (j : J) :
    ∑ t : T, dBal i z (j, t) = z * ind i j + (1 - z) / nJ J := by
  have := nT_ne T
  dsimp only [dBal]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq T] in
lemma sum_dBal_j (i : J) (z : ℝ) (t : T) : ∑ j, dBal i z (j, t) = 1 / nT T := by
  have := nJ_ne J
  simp only [dBal, ← sum_div, sum_add_distrib, ← mul_sum, ind, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

omit [DecidableEq T] in
lemma sum_vBal_t (i : J) (j : J) :
    ∑ t, vBal (T := T) i (j, t) = ind i j - 1 / nJ J := by
  have := nT_ne T
  dsimp only [vBal]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq T] in
lemma sum_vBal_j (i : J) (t : T) : ∑ j, vBal i (j, t) = 0 := by
  have := nJ_ne J
  simp only [vBal, ← sum_div, sum_sub_distrib, ind, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp; ring

omit [DecidableEq T] in
lemma sum_dBal (i : J) (z : ℝ) : ∑ p, dBal (T := T) i z p = 1 := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [sum_dBal_j, sum_const, card_univ, nsmul_eq_mul]
  field_simp [nT_ne T]

lemma blup_bal {w c τ2 s2 : ℝ} (hK : IsUnit (K (fun _ _ => w) c τ2 s2 : Matrix (J × T) _ ℝ).det)
    (hM : IsUnit ((ones (J := J) (T := T))ᵀ * (K (J := J) (T := T) (fun _ _ => w) c τ2 s2)⁻¹
      * ones (J := J) (T := T)).det)
    (i : J) (hden : τ2 + s2 / (w * nT T) ≠ 0) :
    Core.blup (K (fun _ _ => w) c τ2 s2) ones (τ2 • row i) 1
      = dBal (T := T) i (τ2 / (τ2 + s2 / (w * nT T))) := by
  have hn := nT_ne T
  have hm := nJ_ne J
  have hz : (τ2 + s2 / (w * nT T)) * (τ2 / (τ2 + s2 / (w * nT T))) = τ2 := by
    rw [mul_comm]; exact div_mul_cancel₀ τ2 hden
  generalize τ2 / (τ2 + s2 / (w * nT T)) = z at hz ⊢
  symm
  refine Core.eq_blup_of_isUnit hK hM (c := fun _ => c / nT T + s2 / (w * nT T) / nJ J) ?_ ?_
  · funext p
    rw [K_mulVec, sum_dBal_t, sum_dBal_j]
    obtain ⟨j, t⟩ := p
    simp only [dBal, ind, row, ones, mulVec, dotProduct, of_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, one_mul]
    split_ifs
    · linear_combination (1 - 1 / nJ J) * hz
    · linear_combination (-1 / nJ J) * hz
  · funext u
    simp [ones, mulVec, dotProduct, sum_dBal]

lemma K_mulVec_vBal (w c τ2 s2 a : ℝ) (i : J) (p : J × T) :
    (K (fun _ _ => w) c τ2 s2 *ᵥ (a • vBal i)) p
      = a * (τ2 + s2 / (w * nT T)) * (ind i p.1 - 1 / nJ J) := by
  have hn := nT_ne T
  rw [K_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_vBal_j, sum_vBal_t]
  simp only [vBal]
  field_simp
  ring

omit [DecidableEq T] in
lemma ones_transpose_mulVec_vBal (a : ℝ) (i : J) :
    (ones (J := J) (T := T))ᵀ *ᵥ (a • vBal i) = 0 := by
  funext u
  simp only [ones, mulVec, dotProduct, Fintype.sum_prod_type, transpose_apply, of_apply,
    Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
  rw [sum_comm]
  simp [← mul_sum, sum_vBal_j]

variable (T) in
/-- The derivatives' coefficients: `g_c = 0`, `g_τ² = (1 − z)/(τ² + ν) v`,
`g_s² = −z/(wT(τ² + ν)) v`. -/
noncomputable def gCoef (w τ2 s2 : ℝ) : Fin 3 → ℝ :=
  let ν := s2 / (w * nT T)
  ![0, (1 - τ2 / (τ2 + ν)) / (τ2 + ν), -(τ2 / (τ2 + ν)) / (w * nT T * (τ2 + ν))]

section deriv
variable {w c τ2 s2 : ℝ} (hK : IsUnit (K (fun _ _ => w) c τ2 s2 : Matrix (J × T) _ ℝ).det)
    (hM : IsUnit ((ones (J := J) (T := T))ᵀ * (K (J := J) (T := T) (fun _ _ => w) c τ2 s2)⁻¹
      * ones (J := J) (T := T)).det)
    (i : J) (hw : w ≠ 0) (hden : τ2 + s2 / (w * nT T) ≠ 0)
include hK hM hden

lemma blupDeriv_bal0 :
    Core.blupDeriv (K (fun _ _ => w) c τ2 s2) (V (J := J) (T := T) (fun _ _ => w) 0) ones
      (τ2 • row i) (dir i 0) 1 = gCoef T w τ2 s2 0 • vBal i := by
  rw [Core.blupDeriv, blup_bal hK hM i hden]
  refine (Core.eq_blup_of_isUnit hK hM (c := fun _ => 1 / nT T) ?_
      (ones_transpose_mulVec_vBal _ i)).symm
  funext p
  rw [Pi.add_apply, Pi.sub_apply, K_mulVec_vBal, (V_mulVec _ _ p).1, sum_dBal_j]
  simp [gCoef, dir, ones, mulVec, dotProduct]

lemma blupDeriv_bal1 :
    Core.blupDeriv (K (fun _ _ => w) c τ2 s2) (V (J := J) (T := T) (fun _ _ => w) 1) ones
      (τ2 • row i) (dir i 1) 1 = gCoef T w τ2 s2 1 • vBal i := by
  rw [Core.blupDeriv, blup_bal hK hM i hden]
  refine (Core.eq_blup_of_isUnit hK hM (c := fun _ => 0) ?_
      (ones_transpose_mulVec_vBal _ i)).symm
  funext p
  rw [Pi.add_apply, Pi.sub_apply, K_mulVec_vBal, (V_mulVec _ _ p).2.1, sum_dBal_t]
  have ha : (1 - τ2 / (τ2 + s2 / (w * nT T))) / (τ2 + s2 / (w * nT T))
      * (τ2 + s2 / (w * nT T)) = 1 - τ2 / (τ2 + s2 / (w * nT T)) := div_mul_cancel₀ _ hden
  simp only [gCoef, Matrix.cons_val_one, Matrix.cons_val_zero, dir, row, ind, ones, mulVec,
    dotProduct, of_apply, mul_zero, Finset.sum_const_zero, add_zero]
  split_ifs
  · linear_combination (1 - 1 / nJ J) * ha
  · linear_combination (-1 / nJ J) * ha
  
include hw in
lemma blupDeriv_bal2 :
    Core.blupDeriv (K (fun _ _ => w) c τ2 s2) (V (J := J) (T := T) (fun _ _ => w) 2) ones
      (τ2 • row i) (dir i 2) 1 = gCoef T w τ2 s2 2 • vBal i := by
  have hn := nT_ne T
  have hm := nJ_ne J
  rw [Core.blupDeriv, blup_bal hK hM i hden]
  refine (Core.eq_blup_of_isUnit hK hM (c := fun _ => 1 / (nJ J * nT T * w)) ?_
      (ones_transpose_mulVec_vBal _ i)).symm
  funext p
  rw [Pi.add_apply, Pi.sub_apply, K_mulVec_vBal, (V_mulVec _ _ p).2.2]
  have ha : -(τ2 / (τ2 + s2 / (w * nT T))) / (w * nT T * (τ2 + s2 / (w * nT T)))
      * (τ2 + s2 / (w * nT T)) = -(τ2 / (τ2 + s2 / (w * nT T))) / (w * nT T) := by
    field_simp
  simp only [gCoef, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, dir, dBal, ind, ones,
    mulVec, dotProduct, of_apply, Pi.zero_apply, zero_sub, Finset.univ_unique,
    Finset.sum_singleton, one_mul]
  rw [ha]
  generalize τ2 / (τ2 + s2 / (w * nT T)) = z
  field_simp
  split_ifs <;> ring

end deriv

end sums

variable (J T) in
/-- The centring projection `P = I − 11ᵀ/(JT)`. -/
noncomputable def projP : Matrix (J × T) (J × T) ℝ :=
  1 - (1 / (nJ J * nT T)) • of fun _ _ => 1

variable (J T) in
/-- The balanced Henderson forms `Qₖ = PVₖP` (ANOVA sums of squares). -/
noncomputable def projQ (w : ℝ) (k : Fin 3) : Matrix (J × T) (J × T) ℝ :=
  projP J T * V (fun _ _ => w) k * projP J T

lemma projP_mul_mul [Nonempty J] [Nonempty T] (A : Matrix (J × T) (J × T) ℝ) (r : ℝ)
    (hrow : ∀ p, ∑ p', A p p' = r) (hcol : ∀ p', ∑ p, A p p' = r) :
    projP J T * A * projP J T = A - (r / (nJ J * nT T)) • of fun _ _ => 1 := by
  have hN : nJ J * nT T ≠ 0 := mul_ne_zero (nJ_ne J) (nT_ne T)
  have hEA : (of fun _ _ => (1 : ℝ)) * A = r • of fun _ _ => 1 := by
    ext p p'; simp [Matrix.mul_apply, hcol]
  have hAE : A * (of fun _ _ => (1 : ℝ)) = r • of fun _ _ => 1 := by
    ext p p'; simp [Matrix.mul_apply, hrow]
  have hEE : (of fun _ _ => (1 : ℝ)) * (of fun (_ : J × T) (_ : J × T) => (1 : ℝ))
      = (nJ J * nT T) • of fun _ _ => 1 := by
    ext p p'; simp [Matrix.mul_apply, Fintype.card_prod]
  simp only [projP, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hEA, hAE,
    smul_smul, hEE]
  ext p p'
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  field_simp
  ring

section indSums
variable [Nonempty J] [Nonempty T]

lemma sum_ind_sub (i : J) : ∑ j, (ind i j - 1 / nJ J) = 0 := by
  have hm := nJ_ne J
  simp only [ind, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp; ring

lemma sum_ind_sub_sq (i : J) : ∑ j, (ind i j - 1 / nJ J) ^ 2 = (nJ J - 1) / nJ J := by
  have hm := nJ_ne J
  have h : ∀ j, (ind i j - 1 / nJ J) ^ 2 = (1 - 2 / nJ J) * ind i j + 1 / nJ J ^ 2 := by
    intro j; unfold ind; split_ifs <;> ring
  rw [sum_congr rfl fun j _ => h j]
  simp only [sum_add_distrib, ← mul_sum, ind, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul]
  field_simp; ring

omit [DecidableEq T] in
lemma sum_cohort_dBal_vBal (i : J) (z : ℝ) :
    ∑ j, ((∑ t, dBal (T := T) i z (j, t)) - ind i j) * ∑ t, vBal (T := T) i (j, t)
      = -(1 - z) * ((nJ J - 1) / nJ J) := by
  have h : ∀ j, ((∑ t, dBal (T := T) i z (j, t)) - ind i j) * ∑ t, vBal (T := T) i (j, t)
      = -(1 - z) * (ind i j - 1 / nJ J) ^ 2 := by
    intro j; rw [sum_dBal_t, sum_vBal_t]; ring
  rw [sum_congr rfl fun j _ => h j, ← mul_sum, sum_ind_sub_sq]

omit [DecidableEq T] in
lemma sum_dBal_mul_vBal (i : J) (z : ℝ) :
    ∑ p, dBal (T := T) i z p * vBal i p = z * ((nJ J - 1) / nJ J) / nT T := by
  have hn := nT_ne T
  have hm := nJ_ne J
  have h : ∀ j, ∑ t : T, dBal i z (j, t) * vBal i (j, t)
      = (z * (ind i j - 1 / nJ J) ^ 2 + 1 / nJ J * (ind i j - 1 / nJ J)) / nT T := by
    intro j
    dsimp only [dBal, vBal]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; ring
  rw [Fintype.sum_prod_type, sum_congr rfl fun j _ => h j, ← sum_div, sum_add_distrib, ← mul_sum,
    ← mul_sum, sum_ind_sub_sq, sum_ind_sub, mul_zero, add_zero]

end indSums

omit [DecidableEq T] in
lemma kappaSum_bal [Nonempty J] [Nonempty T] (i : J) (c₄u c₄η c₄e : ℝ)
    (Q : Matrix (J × T) (J × T) ℝ) (qc qd : ℝ)
    (hc : ∀ j, ∑ t, ∑ t', Q (j, t) (j, t') = qc) (hd : ∀ p, Q p p = qd) (z a : ℝ) :
    kappaSum i c₄u c₄η (fun _ => c₄e) Q (dBal i z) (a • vBal i)
      = a * ((nJ J - 1) / nJ J) * (-c₄u * (1 - z) * qc + c₄e * qd * z / nT T) := by
  have hn := nT_ne T
  have hm := nJ_ne J
  have h1 : ∑ j, (∑ t, ∑ t', Q (j, t) (j, t'))
      * ((∑ t : T, dBal i z (j, t)) - if j = i then 1 else 0)
      * ∑ t, (a • vBal (T := T) i) (j, t) = qc * a * (-(1 - z) * ((nJ J - 1) / nJ J)) := by
    rw [← sum_cohort_dBal_vBal (T := T) i z, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hc, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    unfold ind; ring
  have h3 : ∑ p, (fun _ => c₄e) p * Q p p * dBal i z p * (a • vBal i) p
      = c₄e * qd * a * (z * ((nJ J - 1) / nJ J) / nT T) := by
    rw [← sum_dBal_mul_vBal i z, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [hd, Pi.smul_apply, smul_eq_mul]; ring
  unfold kappaSum
  rw [h1, h3]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, sum_vBal_j, mul_zero, sum_const_zero,
    add_zero]
  ring

variable (J T) in
/-- Row sums of the balanced tables: `J`, `T`, `1/w`. -/
noncomputable def rV (w : ℝ) : Fin 3 → ℝ := ![nJ J, nT T, 1 / w]

omit [Fintype J] [Fintype T] in
lemma V_symm (w : ℝ) (k : Fin 3) (p p' : J × T) :
    V (fun _ _ => w) k p' p = V (fun _ _ => w) k p p' := by
  fin_cases k <;> simp [V, eq_comm]

lemma V_row (w : ℝ) (k : Fin 3) (p : J × T) : ∑ p', V (fun _ _ => w) k p p' = rV J T w k := by
  have h := V_mulVec (fun _ _ => w) (fun _ => (1 : ℝ)) p
  fin_cases k
  · simpa [rV, mulVec, dotProduct] using h.1
  · simpa [rV, mulVec, dotProduct] using h.2.1
  · simpa [rV, mulVec, dotProduct] using h.2.2

lemma projQ_eq [Nonempty J] [Nonempty T] (w : ℝ) (k : Fin 3) :
    projQ J T w k = V (fun _ _ => w) k - (rV J T w k / (nJ J * nT T)) • of fun _ _ => 1 :=
  projP_mul_mul _ _ (V_row w k) fun p' => by
    rw [sum_congr rfl fun p _ => V_symm w k p' p]; exact V_row w k p'

variable (T) in
/-- Cohort sums `Σₜₜ' (Vₖ)ⱼₜ,ⱼₜ'`: `T`, `T²`, `T/w`. -/
noncomputable def cV (w : ℝ) : Fin 3 → ℝ := ![nT T, nT T ^ 2, nT T / w]

/-- Diagonals of the tables: `1`, `1`, `1/w`. -/
noncomputable def dV (w : ℝ) : Fin 3 → ℝ := ![1, 1, 1 / w]

lemma projQ_cohort [Nonempty J] [Nonempty T] (w : ℝ) (k : Fin 3) (j : J) :
    ∑ t, ∑ t', projQ J T w k (j, t) (j, t')
      = cV T w k - nT T ^ 2 * (rV J T w k / (nJ J * nT T)) := by
  rw [projQ_eq]
  simp only [Matrix.sub_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_one, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul]
  fin_cases k <;> simp [V, cV] <;> ring

lemma projQ_diag [Nonempty J] [Nonempty T] (w : ℝ) (k : Fin 3) (p : J × T) :
    projQ J T w k p p = dV w k - rV J T w k / (nJ J * nT T) := by
  rw [projQ_eq]
  fin_cases k <;> simp [V, dV]

variable (J T) in
/-- The balanced Henderson matrix (rows and columns `c, τ², s²`). -/
noncomputable def hBal (w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![nJ J ^ 2 * (nT T - 1), 0, nJ J * (nT T - 1) / w;
    0, nT T ^ 2 * (nJ J - 1), nT T * (nJ J - 1) / w;
    nJ J * (nT T - 1) / w, nT T * (nJ J - 1) / w, (nJ J * nT T - 1) / w ^ 2]

lemma hendersonMat_bal [Nonempty J] [Nonempty T] (w : ℝ) :
    Core.hendersonMat (projQ J T w) (V (fun _ _ => w)) = hBal J T w := by
  have hm : (Fintype.card J : ℝ) ≠ 0 := nJ_ne J
  have hn : (Fintype.card T : ℝ) ≠ 0 := nT_ne T
  ext k l
  simp only [Core.hendersonMat, of_apply, projQ_eq, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, sub_mul, sum_sub_distrib, mul_one, ← mul_sum, V_row]
  fin_cases k <;> fin_cases l <;>
    simp [V, rV, hBal, Fintype.sum_prod_type, ite_and, Prod.ext_iff] <;> field_simp <;> ring

variable (J T) in
/-- The inverse of the balanced Henderson matrix, `D = (J − 1)(T − 1)`. -/
noncomputable def hBalInv (w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := (nJ J - 1) * (nT T - 1)
  !![1 / (nJ J * D), 1 / (nJ J * nT T * D), -w / (nJ J * D);
    1 / (nJ J * nT T * D), 1 / (nT T * D), -w / (nT T * D);
    -w / (nJ J * D), -w / (nT T * D), w ^ 2 / D]

omit [DecidableEq J] [DecidableEq T] in
lemma hBal_mul_hBalInv [Nonempty J] [Nonempty T] {w : ℝ} (hw : w ≠ 0) (hJ : nJ J ≠ 1)
    (hT : nT T ≠ 1) : hBal J T w * hBalInv J T w = 1 := by
  have hm := nJ_ne J
  have hn := nT_ne T
  have hJ' : nJ J - 1 ≠ 0 := sub_ne_zero.2 hJ
  have hT' : nT T - 1 ≠ 0 := sub_ne_zero.2 hT
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [hBal, hBalInv, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring

lemma V_posSemidef0 (w : ℝ) : (V (J := J) (T := T) (fun _ _ => w) 0).PosSemidef := by
  have h : V (J := J) (T := T) (fun _ _ => w) 0
      = ∑ t : T, vecMulVec (fun p : J × T => if p.2 = t then (1 : ℝ) else 0)
          (fun p => if p.2 = t then 1 else 0) := by
    ext p p'
    simp [V, Matrix.sum_apply, vecMulVec_apply, eq_comm]
  rw [h]
  exact posSemidef_sum _ fun _ _ => posSemidef_loadings _

lemma V_posSemidef1 (w : ℝ) : (V (J := J) (T := T) (fun _ _ => w) 1).PosSemidef := by
  have h : V (J := J) (T := T) (fun _ _ => w) 1
      = ∑ j : J, vecMulVec (fun p : J × T => if p.1 = j then (1 : ℝ) else 0)
          (fun p => if p.1 = j then 1 else 0) := by
    ext p p'
    simp [V, Matrix.sum_apply, vecMulVec_apply, eq_comm]
  rw [h]
  exact posSemidef_sum _ fun _ _ => posSemidef_loadings _

lemma K_posDef {w c τ2 s2 : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (hτ : 0 ≤ τ2) (hs : 0 < s2) :
    (K (J := J) (T := T) (fun _ _ => w) c τ2 s2).PosDef := by
  have h2 : V (J := J) (T := T) (fun _ _ => w) 2 = diagonal fun _ => 1 / w := by
    ext p p'; simp [V, diagonal]
  have hd : (V (J := J) (T := T) (fun _ _ => w) 2).PosDef := by
    rw [h2]; exact PosDef.diagonal fun _ => by positivity
  simp only [K, par, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact PosDef.posSemidef_add (((V_posSemidef0 w).smul hc).add ((V_posSemidef1 w).smul hτ))
    (hd.smul hs)

omit [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T] in
lemma ones_injective [Nonempty J] [Nonempty T] :
    Function.Injective (ones (J := J) (T := T)).mulVec := by
  intro x y h
  have := congrFun h (Classical.arbitrary _)
  funext u
  simpa [ones, mulVec, dotProduct] using this

lemma projQ_symm [Nonempty J] [Nonempty T] (w : ℝ) (k : Fin 3) (p p' : J × T) :
    projQ J T w k p' p = projQ J T w k p p' := by
  simp only [projQ_eq, Matrix.sub_apply, Matrix.smul_apply, of_apply, V_symm]

lemma projQ_mul_ones [Nonempty J] [Nonempty T] (w : ℝ) (k : Fin 3) :
    projQ J T w k * ones (J := J) (T := T) = 0 := by
  have hm := nJ_ne J
  have hn := nT_ne T
  ext p u
  simp only [projQ_eq, Matrix.mul_apply, ones, of_apply, mul_one, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, sum_sub_distrib, V_row, sum_const, card_univ,
    Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, Matrix.zero_apply]
  field_simp; ring

/-- **The year-shock cross term in closed form, balanced design.** In
`crossTerm_yearShock` with equal volumes `wⱼₜ = w`, one intercept (`X = 1`) and the ANOVA forms
`Qₖ = PVₖP`, `P = I − 11ᵀ/(JT)`: with `ν = s²/(wT)` (variance of a cohort's mean noise),
`z = τ²/(τ² + ν)`, and a common fourth cumulant `c₄e` of the cell noise,
`2E[AB] = −(2(J − 1)/J²) z²(1 − z) ν (κ_u + κ_e/T)`, `κ_u = c₄u/τ⁴`, `κ_e = c₄e w²/s⁴` the excess
kurtoses. Neither the shock variance `c` nor its cumulant `c₄η` enters. -/
theorem crossTerm_yearShock_balanced [Nonempty J] [Nonempty T] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : Unit → ℝ} {w c τ2 s2 v : ℝ} (hw : 0 < w)
    (hc : 0 ≤ c) (hτ : 0 < τ2) (hs : 0 < s2) (hJ : 2 ≤ Fintype.card J)
    (hT : 2 ≤ Fintype.card T) (i : J)
    (Tg : Core.Target (K (fun _ _ => w) c τ2 s2) (τ2 • row i) v ones 1 β P)
    (hx : ∀ p, MemLp (Tg.x p) 4 P) (hY : MemLp Tg.Y 4 P) (c₄u c₄η c₄e : ℝ)
    (κ₄ : Option (J × T) → Option (J × T) → Option (J × T) → Option (J × T) → ℝ)
    (h4 : Cumulants.HasFourthCumulant Tg.joint (Core.jointMean ones 1 β)
      (Core.jointCov (K (fun _ _ => w) c τ2 s2) (τ2 • row i) v) κ₄ P)
    (h₄ : ∀ o₁ o₂ o₃ o₄, κ₄ o₁ o₂ o₃ o₄ = ∑ s, c4 c₄u c₄η (fun _ => c₄e) s
      * load i o₁ s * load i o₂ s * load i o₃ s * load i o₄ s) :
    let ν := s2 / (w * nT T)
    let z := τ2 / (τ2 + ν)
    let d := Core.blup (K (fun _ _ => w) c τ2 s2) ones (τ2 • row i) 1
    let g := fun l => Core.blupDeriv (K (fun _ _ => w) c τ2 s2) (V (fun _ _ => w) l) ones
      (τ2 • row i) (dir i l) 1
    2 * ∫ ω, (Core.portLin Tg.x d ω - Tg.Y ω)
        * ∑ l, (Core.hendersonKnown (projQ J T w) (V (fun _ _ => w)) 0 (fun p => Tg.x p ω) l
          - par c τ2 s2 l) * Core.portLin Tg.x (g l) ω ∂P
      = -(2 * (nJ J - 1) / nJ J ^ 2) * z ^ 2 * (1 - z) * ν
          * (c₄u / τ2 ^ 2 + c₄e * w ^ 2 / s2 ^ 2 / nT T) := by
  intro ν z d g
  have hm := nJ_ne J
  have hn := nT_ne T
  have hm1 : nJ J ≠ 1 := by
    have : (2 : ℝ) ≤ nJ J := by exact_mod_cast hJ
    linarith
  have hn1 : nT T ≠ 1 := by
    have : (2 : ℝ) ≤ nT T := by exact_mod_cast hT
    linarith
  have hnpos : 0 < nT T := by positivity
  have hKpd := K_posDef (J := J) (T := T) hw hc hτ.le hs
  have hK : IsUnit (K (J := J) (T := T) (fun _ _ => w) c τ2 s2).det :=
    isUnit_iff_ne_zero.2 hKpd.det_pos.ne'
  have hM : IsUnit ((ones (J := J) (T := T))ᵀ * (K (J := J) (T := T) (fun _ _ => w) c τ2 s2)⁻¹
      * ones (J := J) (T := T)).det :=
    isUnit_iff_ne_zero.2 (Core.info_posDef hKpd ones_injective).det_pos.ne'
  have hν : 0 < ν := by positivity
  have hden : τ2 + s2 / (w * nT T) ≠ 0 := by positivity
  have hHinv := hBal_mul_hBalInv (J := J) (T := T) hw.ne' hm1 hn1
  have hH : IsUnit (Core.hendersonMat (projQ J T w) (V (fun _ _ => w))).det := by
    rw [hendersonMat_bal]; exact isUnit_det_of_right_inverse hHinv
  refine Eq.trans (crossTerm_yearShock (fun _ _ => w) c τ2 s2 v i Tg hx hY c₄u c₄η (fun _ => c₄e) κ₄ h4 h₄
    (projQ_symm w) (projQ_mul_ones w) hH hK hM) ?_
  rw [hendersonMat_bal, inv_eq_right_inv hHinv]
  simp only [Fin.sum_univ_three, blupDeriv_bal0 hK hM i hden,
    blupDeriv_bal1 hK hM i hden, blupDeriv_bal2 hK hM i hw.ne' hden,
    blup_bal hK hM i hden,
    kappaSum_bal i c₄u c₄η c₄e _ _ _ (projQ_cohort w _) (projQ_diag w _)]
  simp [hBalInv, gCoef, rV, cV, dV]
  simp only [z, ν]
  have hm1' : nJ J - 1 ≠ 0 := sub_ne_zero.2 hm1
  have hn1' : nT T - 1 ≠ 0 := sub_ne_zero.2 hn1
  have hD : (nJ J - 1) * (nT T - 1) ≠ 0 := mul_ne_zero hm1' hn1'
  field_simp
  ring

end Credibility.YearShock
