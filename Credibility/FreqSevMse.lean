import Credibility.FreqSev
import Credibility.CoreMoments

/-!
# The MSE of the pure premium `φ̂ψ̂` from separate predictions (extension of `FreqSev`)

Frequency `φⱼ` (claims per unit of exposure) and mean severity `ψⱼ`, each predicted by its own
linear predictor (`FreqSev.blupW_eq_separate`: with no cross-component covariance the joint BLUP is
the separate one), and the pure premium `φⱼψⱼ` predicted by the product `φ̂ⱼψ̂ⱼ`. Its bias is exact
(`FreqSev.prodBias_sepW_eq_zero`); this file gives its **MSE**, which needs more than second
moments of the two blocks unless the blocks are linked only through the severity volumes.

**Conditioning on the counts.** A severity cell `Ȳᵢₜ = Sᵢₜ/Nᵢₜ` has volume `Nᵢₜ`, the claim count:
random, and part of the frequency data. So the severity block is not independent of the frequency
block. What holds in the compound model is a *conditional* statement: given a σ-algebra `m` that
knows the frequency side (the counts `N`, the frequency levels `φ`), the severity cells and level
have conditional second moments

  `E[x̄ᵢx̄ₖ | m] = K(ω)ᵢₖ + m_Y²`, `E[x̄ᵢψⱼ | m] = Lⱼᵢ + m_Y²`, `E[ψⱼ² | m] = Lⱼⱼ + m_Y²`,

with a covariance `K(ω)` that depends on the counts (e.g. `σ²/Nᵢ` on the diagonal) and a level
covariance `L` that does not (severity levels independent of the frequency side). The severity
predictor `ψ̂ⱼ = Σᵢ aᵢ(ω)x̄ᵢ` has weights computed from the counts (`m`-measurable, e.g. the BLUP
of `K(ω)`), summing to one.

**Results.**
* `integral_sq_mul_sub_mul` (abstract): for `F̂`, `F` known to `m`, with the severity error's
  conditional moments `E[(Ŝ - S)² | m] = M`, `E[S(Ŝ - S) | m] = c`, `E[S² | m] = s`,

    `E(F̂Ŝ - FS)² = E[F̂² M] + 2 E[F̂(F̂ - F) c] + s E(F̂ - F)²`.

  Algebra: `F̂Ŝ - FS = F̂(Ŝ - S) + S(F̂ - F)`, then pull out what `m` knows.
* `condExp_sq_portLin_sub`, `condExp_mul_portLin_sub`: given the counts, the severity predictor
  has `Core`'s MSE at the counts' covariance, `M(ω) = predMse (K ω) (L j) (L j j) (a ω)`, and
  `c(ω) = aᵀLⱼ - Lⱼⱼ`.
* `mse_purePremium` (**the `Core`-level corollary**): with a frequency `Core.Estimates` (any
  linear unbiased frequency predictor, e.g. its BLUP), the pure premium's MSE is

    `E[φ̂² · predMse (K_Y(N)) L_Yⱼ L_Yⱼⱼ a(N)] + 2 E[φ̂(φ̂ - φ)(a(N)ᵀL_Yⱼ - τ_Y²)]
        + (τ_Y² + m_Y²) · predMse K_F L_Fⱼ L_Fⱼⱼ a_F`.

  For Bühlmann–Straub severity with a known collective (`ψ̂ = m_Y + z(N)(Ȳ - m_Y)`) the middle
  weight is `c = -M = -τ_Y²(1 - z(N))`, and the first two terms combine to
  `τ_Y² E[(1 - z_Y(N))(φ² - (φ̂ - φ)²)]` (`integral_sq_mul_sub_mul_of_c_eq_neg`).

The comparison with Bühlmann–Straub on the totals `S/w` (its MSE is `Core`'s with the totals'
`K`, level variance `Var(φψ)`) is a comparison of these two formulas: `notes/card-data.md`,
Finding 71. All moments are given numbers; distribution-free.
-/

open MeasureTheory ProbabilityTheory Finset Matrix

namespace Credibility
namespace FreqSev

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]

/-! ### Pulling out what the σ-algebra knows -/

/-- `E[f g] = E[f G]` for `f` known to `m` and `E[g | m] = G`. -/
lemma integral_mul_eq_of_condExp (hm : m ≤ mΩ) {f g G : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hfg : Integrable (fun ω => f ω * g ω) P) (hg : Integrable g P) (h : P[g | m] =ᵐ[P] G) :
    ∫ ω, f ω * g ω ∂P = ∫ ω, f ω * G ω ∂P := by
  rw [show (fun ω => f ω * g ω) = f * g from rfl, ← integral_condExp hm]
  refine integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hf hfg hg).trans ?_)
  filter_upwards [h] with ω hω
  simp [hω]

/-- **The MSE of a product of predictions, conditionally on the first factor's side.**
`F̂`, `F` are known to `m`; the second factor's error has conditional moments
`E[(Ŝ - S)² | m] = M`, `E[S(Ŝ - S) | m] = c`, `E[S² | m] = s`. Then
`E(F̂Ŝ - FS)² = E[F̂²M] + 2E[F̂(F̂ - F)c] + s E(F̂ - F)²`. -/
theorem integral_sq_mul_sub_mul (hm : m ≤ mΩ) {Fh F Sh S M c : Ω → ℝ} {s : ℝ}
    (hFh : StronglyMeasurable[m] Fh) (hF : StronglyMeasurable[m] F)
    (hSh : MemLp Sh 2 P) (hS : MemLp S 2 P)
    (hM : P[fun ω => (Sh ω - S ω) ^ 2 | m] =ᵐ[P] M)
    (hc : P[fun ω => S ω * (Sh ω - S ω) | m] =ᵐ[P] c)
    (hs : P[fun ω => S ω ^ 2 | m] =ᵐ[P] fun _ => s)
    (i1 : Integrable (fun ω => Fh ω ^ 2 * (Sh ω - S ω) ^ 2) P)
    (i2 : Integrable (fun ω => (Fh ω - F ω) ^ 2 * S ω ^ 2) P)
    (i3 : Integrable (fun ω => Fh ω * (Fh ω - F ω) * (S ω * (Sh ω - S ω))) P)
    (iM : Integrable (fun ω => Fh ω ^ 2 * M ω) P)
    (ic : Integrable (fun ω => Fh ω * (Fh ω - F ω) * c ω) P) :
    ∫ ω, (Fh ω * Sh ω - F ω * S ω) ^ 2 ∂P
      = ∫ ω, (Fh ω ^ 2 * M ω + 2 * (Fh ω * (Fh ω - F ω) * c ω)) ∂P
        + s * ∫ ω, (Fh ω - F ω) ^ 2 ∂P := by
  have hD : Integrable (fun ω => (Sh ω - S ω) ^ 2) P := (hSh.sub hS).integrable_sq
  have hS2 : Integrable (fun ω => S ω ^ 2) P := hS.integrable_sq
  have hSD : Integrable (fun ω => S ω * (Sh ω - S ω)) P := hS.integrable_mul (hSh.sub hS)
  have e1 := integral_mul_eq_of_condExp hm (hFh.pow 2) i1 hD hM
  have e2 := integral_mul_eq_of_condExp hm ((hFh.sub hF).pow 2) i2 hS2 hs
  have e3 := integral_mul_eq_of_condExp hm (hFh.mul (hFh.sub hF)) i3 hSD hc
  have key : ∀ ω, (Fh ω * Sh ω - F ω * S ω) ^ 2
      = (Fh ω ^ 2 * (Sh ω - S ω) ^ 2 + (Fh ω - F ω) ^ 2 * S ω ^ 2)
        + 2 * (Fh ω * (Fh ω - F ω) * (S ω * (Sh ω - S ω))) := fun ω => by ring
  simp only [key]
  have a1 : ∫ ω, ((Fh ω ^ 2 * (Sh ω - S ω) ^ 2 + (Fh ω - F ω) ^ 2 * S ω ^ 2)
        + 2 * (Fh ω * (Fh ω - F ω) * (S ω * (Sh ω - S ω)))) ∂P
      = (∫ ω, Fh ω ^ 2 * (Sh ω - S ω) ^ 2 ∂P + ∫ ω, (Fh ω - F ω) ^ 2 * S ω ^ 2 ∂P)
        + 2 * ∫ ω, Fh ω * (Fh ω - F ω) * (S ω * (Sh ω - S ω)) ∂P := by
    have i12 : Integrable (fun ω => Fh ω ^ 2 * (Sh ω - S ω) ^ 2 + (Fh ω - F ω) ^ 2 * S ω ^ 2) P :=
      i1.add i2
    rw [integral_add i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul]
  have a2 : ∫ ω, (Fh ω ^ 2 * M ω + 2 * (Fh ω * (Fh ω - F ω) * c ω)) ∂P
      = ∫ ω, Fh ω ^ 2 * M ω ∂P + 2 * ∫ ω, Fh ω * (Fh ω - F ω) * c ω ∂P := by
    rw [integral_add iM (ic.const_mul 2), integral_const_mul]
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply] at e1 e2 e3
  rw [a1, a2, e1, e2, e3, integral_mul_const]
  ring

/-! ### Given the counts, the severity predictor has `Core`'s MSE -/

/-- Pull bounded weights known to `m` out of a finite sum:
`E[Σₜ fₜgₜ | m] = Σₜ fₜ E[gₜ | m]`. -/
lemma condExp_sum_mul (hm : m ≤ mΩ) {ι : Type*} [Fintype ι] {f g G : ι → Ω → ℝ} {C : ℝ}
    (hf : ∀ t, StronglyMeasurable[m] (f t)) (hC : ∀ t ω, |f t ω| ≤ C)
    (hg : ∀ t, Integrable (g t) P) (hG : ∀ t, P[g t | m] =ᵐ[P] G t) :
    P[fun ω => ∑ t, f t ω * g t ω | m] =ᵐ[P] fun ω => ∑ t, f t ω * G t ω := by
  have hfg : ∀ t, Integrable (fun ω => f t ω * g t ω) P := fun t =>
    (hg t).bdd_mul ((hf t).mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC t ω)
  have hsum : (fun ω => ∑ t, f t ω * g t ω) = ∑ t, fun ω => f t ω * g t ω := by
    funext ω; simp [Finset.sum_apply]
  rw [hsum]
  refine (condExp_finsetSum (fun t _ => hfg t) m).trans ?_
  have hpull : ∀ t, P[fun ω => f t ω * g t ω | m] =ᵐ[P] fun ω => f t ω * G t ω := fun t => by
    refine (condExp_stronglyMeasurable_mul_of_bound hm (hf t) (hg t) C
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC t ω)).trans ?_
    filter_upwards [hG t] with ω hω
    simp [hω]
  have hall : ∀ᵐ ω ∂P, ∀ t, P[fun ω => f t ω * g t ω | m] ω = f t ω * G t ω :=
    ae_all_iff.2 hpull
  filter_upwards [hall] with ω hω
  simp only [Finset.sum_apply]
  exact sum_congr rfl fun t _ => hω t

variable {J : Type*} [Fintype J]

/-- **Given the counts, a severity predictor has `Core`'s MSE at the counts' covariance.**
Severity cells `xᵢ` and level `S = ψⱼ` with conditional raw moments given `m`
`E[xᵢxₖ | m] = K(ω)ᵢₖ + m_Y²`, `E[xᵢS | m] = Lⱼᵢ + m_Y²`, `E[S² | m] = Lⱼⱼ + m_Y²`;
bounded weights `aᵢ` known to `m` with `Σᵢ aᵢ = 1` (e.g. the BLUP of `K(ω)`). Then
`E[(Σᵢ aᵢxᵢ - S)² | m] = predMse (K ω) (L j) (L j j) (a ω)`. -/
theorem condExp_sq_portLin_sub (hm : m ≤ mΩ) {x a : J → Ω → ℝ} {S : Ω → ℝ}
    {K : Ω → Matrix J J ℝ} {L : Matrix J J ℝ} {mY C : ℝ} (j : J)
    (ha : ∀ i, StronglyMeasurable[m] (a i)) (haC : ∀ i ω, |a i ω| ≤ C)
    (ha1 : ∀ ω, ∑ i, a i ω = 1) (hx : ∀ i, MemLp (x i) 2 P) (hS : MemLp S 2 P)
    (hxx : ∀ i k, P[fun ω => x i ω * x k ω | m] =ᵐ[P] fun ω => K ω i k + mY ^ 2)
    (hxS : ∀ i, P[fun ω => x i ω * S ω | m] =ᵐ[P] fun _ => L j i + mY ^ 2)
    (hSS : P[fun ω => S ω ^ 2 | m] =ᵐ[P] fun _ => L j j + mY ^ 2) :
    P[fun ω => (∑ i, a i ω * x i ω - S ω) ^ 2 | m]
      =ᵐ[P] fun ω => Core.predMse (K ω) (L j) (L j j) fun i => a i ω := by
  have haC' : ∀ i ω, |a i ω| ≤ |C| := fun i ω => (haC i ω).trans (le_abs_self C)
  have key : ∀ ω, (∑ i, a i ω * x i ω - S ω) ^ 2
      = (∑ ik : J × J, (a ik.1 ω * a ik.2 ω) * (x ik.1 ω * x ik.2 ω)
        + ∑ i, (-2 * a i ω) * (x i ω * S ω)) + S ω ^ 2 := fun ω => by
    have hA : (∑ i, a i ω * x i ω) ^ 2 = ∑ i, ∑ k, a i ω * a k ω * (x i ω * x k ω) := by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have hB : ∑ i, (-2 * a i ω) * (x i ω * S ω) = -2 * (∑ i, a i ω * x i ω) * S ω := by
      simp only [mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [Fintype.sum_prod_type, ← hA, hB]; ring
  simp only [key]
  have hxxi : ∀ ik : J × J, Integrable (fun ω => x ik.1 ω * x ik.2 ω) P := fun ik =>
    (hx ik.1).integrable_mul (hx ik.2)
  have hxSi : ∀ i, Integrable (fun ω => x i ω * S ω) P := fun i => (hx i).integrable_mul hS
  have hS2 : Integrable (fun ω => S ω ^ 2) P := hS.integrable_sq
  have s1 := condExp_sum_mul (P := P) hm (f := fun ik : J × J => fun ω => a ik.1 ω * a ik.2 ω)
    (C := |C| * |C|) (fun ik => (ha ik.1).mul (ha ik.2))
    (fun ik ω => by rw [abs_mul]; exact mul_le_mul (haC' _ _) (haC' _ _) (abs_nonneg _) (abs_nonneg _))
    hxxi (fun ik => hxx ik.1 ik.2)
  have s2 := condExp_sum_mul (P := P) hm (f := fun i => fun ω => -2 * a i ω) (C := 2 * C)
    (fun i => (ha i).const_mul (-2))
    (fun i ω => by rw [abs_mul]; norm_num; exact haC i ω) hxSi hxS
  have bdd : ∀ {f : Ω → ℝ} {D : ℝ}, StronglyMeasurable[m] f → (∀ ω, |f ω| ≤ D) →
      ∀ {g : Ω → ℝ}, Integrable g P → Integrable (fun ω => f ω * g ω) P :=
    fun hf hD _ hg => hg.bdd_mul (hf.mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hD ω)
  have i1 : Integrable (fun ω => ∑ ik : J × J, (a ik.1 ω * a ik.2 ω) * (x ik.1 ω * x ik.2 ω)) P :=
    integrable_finsetSum _ fun ik _ => bdd (f := fun ω => a ik.1 ω * a ik.2 ω)
      ((ha ik.1).mul (ha ik.2)) (D := |C| * |C|)
      (fun ω => by rw [abs_mul]; exact mul_le_mul (haC' _ _) (haC' _ _) (abs_nonneg _) (abs_nonneg _))
      (hxxi ik)
  have i2 : Integrable (fun ω => ∑ i, (-2 * a i ω) * (x i ω * S ω)) P :=
    integrable_finsetSum _ fun i _ => bdd (f := fun ω => -2 * a i ω) ((ha i).const_mul (-2))
      (D := 2 * C)
      (fun ω => by rw [abs_mul]; norm_num; exact haC i ω) (hxSi i)
  have e := (condExp_add (i1.add i2) hS2 m).trans
    (((condExp_add i1 i2 m).trans (s1.add s2)).add hSS)
  refine e.trans (ae_of_all _ fun ω => ?_)
  simp only [Pi.add_apply, Core.predMse, dotProduct, mulVec, Fintype.sum_prod_type]
  have h1 := ha1 ω
  have hsq : ∑ i, ∑ k, a i ω * a k ω = 1 := by
    rw [← sum_mul_sum, h1, one_mul]
  have e1 : ∑ i, ∑ k, a i ω * a k ω * (K ω i k + mY ^ 2)
      = ∑ i, a i ω * ∑ k, K ω i k * a k ω + mY ^ 2 * ∑ i, ∑ k, a i ω * a k ω := by
    simp only [mul_sum, mul_add, sum_add_distrib]
    congr 1 <;> refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have e2 : ∑ i, -2 * a i ω * (L j i + mY ^ 2)
      = -2 * ∑ i, a i ω * L j i - 2 * mY ^ 2 * ∑ i, a i ω := by
    have : ∀ i, -2 * a i ω * (L j i + mY ^ 2) = -2 * (a i ω * L j i) + (-2 * mY ^ 2) * a i ω :=
      fun i => by ring
    simp only [this, sum_add_distrib, ← mul_sum]
    ring
  rw [e1, e2, hsq, h1]
  ring

/-- …and the covariance of the level with the error: `E[S(Σᵢ aᵢxᵢ - S) | m] = aᵀLⱼ - Lⱼⱼ`. -/
theorem condExp_mul_portLin_sub (hm : m ≤ mΩ) {x a : J → Ω → ℝ} {S : Ω → ℝ}
    {L : Matrix J J ℝ} {mY C : ℝ} (j : J)
    (ha : ∀ i, StronglyMeasurable[m] (a i)) (haC : ∀ i ω, |a i ω| ≤ C)
    (ha1 : ∀ ω, ∑ i, a i ω = 1) (hx : ∀ i, MemLp (x i) 2 P) (hS : MemLp S 2 P)
    (hxS : ∀ i, P[fun ω => x i ω * S ω | m] =ᵐ[P] fun _ => L j i + mY ^ 2)
    (hSS : P[fun ω => S ω ^ 2 | m] =ᵐ[P] fun _ => L j j + mY ^ 2) :
    P[fun ω => S ω * (∑ i, a i ω * x i ω - S ω) | m]
      =ᵐ[P] fun ω => (fun i => a i ω) ⬝ᵥ L j - L j j := by
  have key : ∀ ω, S ω * (∑ i, a i ω * x i ω - S ω)
      = ∑ i, a i ω * (x i ω * S ω) - S ω ^ 2 := fun ω => by
    rw [mul_sub, mul_sum]; congr 1
    · exact sum_congr rfl fun i _ => by ring
    · ring
  simp only [key]
  have hxSi : ∀ i, Integrable (fun ω => x i ω * S ω) P := fun i => (hx i).integrable_mul hS
  have s1 := condExp_sum_mul (P := P) hm ha haC hxSi hxS
  have i1 : Integrable (fun ω => ∑ i, a i ω * (x i ω * S ω)) P :=
    integrable_finsetSum _ fun i _ => (hxSi i).bdd_mul ((ha i).mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using haC i ω)
  refine ((condExp_sub i1 hS.integrable_sq m).trans (s1.sub hSS)).trans
    (ae_of_all _ fun ω => ?_)
  simp only [Pi.sub_apply, dotProduct, mul_add, sum_add_distrib, ← sum_mul, ha1 ω]
  ring

/-- A bounded-weight combination of square-integrable cells is square integrable. -/
lemma memLp_sum_mul (hm : m ≤ mΩ) {x a : J → Ω → ℝ} {C : ℝ}
    (ha : ∀ i, StronglyMeasurable[m] (a i)) (haC : ∀ i ω, |a i ω| ≤ C)
    (hx : ∀ i, MemLp (x i) 2 P) : MemLp (fun ω => ∑ i, a i ω * x i ω) 2 P := by
  refine memLp_finsetSum _ fun i _ => ?_
  have hat : MemLp (a i) ⊤ P := MemLp.of_bound ((ha i).mono hm).aestronglyMeasurable C
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using haC i ω)
  exact hat.mul (hx i)

/-! ### The pure premium -/

/-- **The MSE of the pure premium `φ̂ψ̂` from separate predictions, severity volumes given by the
counts** (the `Core`-level corollary). Frequency: cohort estimates with `K_F`, `L_F`, mean `m_F`
(`Core.Estimates`), predictor `φ̂ = Σᵢ a_Fᵢ φ̂ᵢ` (`Σ a_F = 1`, e.g. its BLUP) of `φⱼ`, both known to
`m` (the σ-algebra of the frequency side and the counts). Severity, given `m`: cells with
conditional covariance `K_Y(ω)` (depending on the counts), level covariance `L_Y`, mean `m_Y`;
predictor `ψ̂ = Σᵢ aᵢ(ω)x̄ᵢ` with bounded weights computed from the counts (`Σ a = 1`, e.g. the
BLUP of `K_Y(ω)`) of `ψⱼ`. Then

  `E(φ̂ψ̂ - φψ)² = E[φ̂² predMse(K_Y(ω), L_Yⱼ, L_Yⱼⱼ)(a(ω)) + 2φ̂(φ̂ - φ)(a(ω)ᵀL_Yⱼ - L_Yⱼⱼ)]
                  + (L_Yⱼⱼ + m_Y²) predMse(K_F, L_Fⱼ, L_Fⱼⱼ)(a_F)`.

The severity cost is weighted by `φ̂²` and depends on the counts through `K_Y`; the frequency
cost is weighted by `E ψⱼ² = τ_Y² + m_Y²`; the cross term vanishes only if `a(ω)ᵀL_Yⱼ = L_Yⱼⱼ`. -/
theorem mse_purePremium (hm : m ≤ mΩ) {KF LF : Matrix J J ℝ} {mF : ℝ}
    (EF : Core.Estimates KF LF mF P) (aF : J → ℝ) (haF : ∑ i, aF i = 1)
    {x a : J → Ω → ℝ} {S : Ω → ℝ} {KY : Ω → Matrix J J ℝ} {LY : Matrix J J ℝ} {mY C : ℝ}
    (j : J) (hFh : StronglyMeasurable[m] (EF.portLin aF))
    (hF : StronglyMeasurable[m] (EF.level j))
    (ha : ∀ i, StronglyMeasurable[m] (a i)) (haC : ∀ i ω, |a i ω| ≤ C)
    (ha1 : ∀ ω, ∑ i, a i ω = 1) (hx : ∀ i, MemLp (x i) 2 P) (hS : MemLp S 2 P)
    (hxx : ∀ i k, P[fun ω => x i ω * x k ω | m] =ᵐ[P] fun ω => KY ω i k + mY ^ 2)
    (hxS : ∀ i, P[fun ω => x i ω * S ω | m] =ᵐ[P] fun _ => LY j i + mY ^ 2)
    (hSS : P[fun ω => S ω ^ 2 | m] =ᵐ[P] fun _ => LY j j + mY ^ 2)
    (i1 : Integrable (fun ω => EF.portLin aF ω ^ 2 * (∑ i, a i ω * x i ω - S ω) ^ 2) P)
    (i2 : Integrable (fun ω => (EF.portLin aF ω - EF.level j ω) ^ 2 * S ω ^ 2) P)
    (i3 : Integrable (fun ω => EF.portLin aF ω * (EF.portLin aF ω - EF.level j ω)
      * (S ω * (∑ i, a i ω * x i ω - S ω))) P)
    (iM : Integrable (fun ω => EF.portLin aF ω ^ 2 * Core.predMse (KY ω) (LY j) (LY j j) (fun i => a i ω)) P)
    (ic : Integrable (fun ω => EF.portLin aF ω * (EF.portLin aF ω - EF.level j ω)
      * ((fun i => a i ω) ⬝ᵥ LY j - LY j j)) P) :
    ∫ ω, (EF.portLin aF ω * (∑ i, a i ω * x i ω) - EF.level j ω * S ω) ^ 2 ∂P
      = ∫ ω, (EF.portLin aF ω ^ 2 * Core.predMse (KY ω) (LY j) (LY j j) (fun i => a i ω)
          + 2 * (EF.portLin aF ω * (EF.portLin aF ω - EF.level j ω)
            * ((fun i => a i ω) ⬝ᵥ LY j - LY j j))) ∂P
        + (LY j j + mY ^ 2) * Core.predMse KF (LF j) (LF j j) aF := by
  rw [integral_sq_mul_sub_mul hm hFh hF (memLp_sum_mul hm ha haC hx) hS
    (condExp_sq_portLin_sub hm j ha haC ha1 hx hS hxx hxS hSS)
    (condExp_mul_portLin_sub hm j ha haC ha1 hx hS hxS hSS) hSS i1 i2 i3 iM ic,
    EF.mse_portLin j aF haF]

/-- **Known-collective form.** When the severity predictor's error is conditionally orthogonal
to the prediction (`c = -M`: `aᵀL_Yⱼ - L_Yⱼⱼ = -predMse`, as for `ψ̂ = m_Y + z(Ȳⱼ - m_Y)` with a
known collective, where both are `-τ_Y²(1 - z)`), the first two terms combine:
`E(φ̂ψ̂ - φψ)² = E[M(ω)(φ² - (φ̂ - φ)²)] + E[ψ²] E(φ̂ - φ)²`. -/
theorem integral_sq_mul_sub_mul_of_c_eq_neg (hm : m ≤ mΩ) {Fh F Sh S M : Ω → ℝ} {s : ℝ}
    (hFh : StronglyMeasurable[m] Fh) (hF : StronglyMeasurable[m] F)
    (hSh : MemLp Sh 2 P) (hS : MemLp S 2 P)
    (hM : P[fun ω => (Sh ω - S ω) ^ 2 | m] =ᵐ[P] M)
    (hc : P[fun ω => S ω * (Sh ω - S ω) | m] =ᵐ[P] fun ω => -M ω)
    (hs : P[fun ω => S ω ^ 2 | m] =ᵐ[P] fun _ => s)
    (i1 : Integrable (fun ω => Fh ω ^ 2 * (Sh ω - S ω) ^ 2) P)
    (i2 : Integrable (fun ω => (Fh ω - F ω) ^ 2 * S ω ^ 2) P)
    (i3 : Integrable (fun ω => Fh ω * (Fh ω - F ω) * (S ω * (Sh ω - S ω))) P)
    (iM : Integrable (fun ω => Fh ω ^ 2 * M ω) P)
    (ic : Integrable (fun ω => Fh ω * (Fh ω - F ω) * -M ω) P) :
    ∫ ω, (Fh ω * Sh ω - F ω * S ω) ^ 2 ∂P
      = ∫ ω, M ω * (F ω ^ 2 - (Fh ω - F ω) ^ 2) ∂P + s * ∫ ω, (Fh ω - F ω) ^ 2 ∂P := by
  rw [integral_sq_mul_sub_mul hm hFh hF hSh hS hM hc hs i1 i2 i3 iM ic]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

end FreqSev
end Credibility
