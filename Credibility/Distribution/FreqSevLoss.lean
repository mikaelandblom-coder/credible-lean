import Credibility.Distribution.FreqSevConjugate
/-!
# How much can split frequency × severity lose to Bühlmann–Straub on the totals?

Distribution layer (Finding 73, after Finding 72). One cohort, claim rate `F`, mean severity `S`,
claim count `N` (what the counts tell: the σ-algebra `n`), total claims `T`. Two pricers of `FS`:

* **split** `F̂Ŝ`: `F̂` the Bühlmann–Straub (best affine in `N`) frequency, `Ŝ = a + bT` a severity
  predictor with weights known to the counts (e.g. Bühlmann–Straub severity);
* **totals** `c₀ + c₁T`, any price affine in the total claims (Bühlmann–Straub on `T/W` included).

`FreqSevConjugate` shows the split pricer wins when `F̂ = E[F | N]` (conjugate frequency). Outside
conjugacy it can lose (Poisson counts with a two-point prior: ratio 1.028, Finding 72). This file
bounds the loss for **every** law of the counts (`split_le_totals_add`):

`E(F̂Ŝ - FS)² ≤ E(c₀ + c₁T - FS)² + E[(F̂ - F̄)²(Ŝ - m_Y)²]`, `F̄ = E[F | N]`.

The excess is the frequency credibility's miss of the Bayes frequency, weighted by the severity
predictor's spread around the collective mean. Two consequences: with conjugate frequency `F̂ = F̄`
the excess is zero (Finding 72); with homogeneous severity levels `Ŝ = m_Y` it is zero
(`bs_counts_lt_totals`, Finding 70). With Bühlmann–Straub severity `E[(Ŝ - m_Y)² | N] =
τ_Y² z_Y(N) ≤ τ_Y²` (`condExp_sq_bsSev`), so the excess is at most `τ_Y² E(F̂ - F̄)²`.

**Why.** Against the Bayes split `F̄Ŝ`, both pricers pay their distance to it
(`integral_sq_sub_eq_add_of_condMean`). The split's distance `E[(F̂ - F̄)²Ŝ²]` splits into
`m_Y² E(F̂ - F̄)²` and the excess; the totals' distance is at least that of its conditional mean
given the counts, `c₀ + c₁m_Y N - m_Y F̄`, which is `m_Y ×` an affine function of `N` minus `m_Y F̄`,
so at least `m_Y² E(F̂ - F̄)²`: the Bühlmann–Straub frequency is also the best affine predictor of
`F̄` (`integral_sq_sub_eq_add_condExp`).
-/

open MeasureTheory ProbabilityTheory

namespace Credibility
namespace FreqSev

variable {Ω : Type*} {n mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]

/-- `E[F̄ - F | n] = 0` for `F̄ = E[F | n]` known to `n`. -/
lemma condExp_sub_condExp_eq_zero (hn : n ≤ mΩ) {F Fb : Ω → ℝ} (hFb : StronglyMeasurable[n] Fb)
    (hpost : P[F | n] =ᵐ[P] Fb) (iF : Integrable F P) (iFb : Integrable Fb P) :
    P[fun ω => Fb ω - F ω | n] =ᵐ[P] 0 := by
  have e : (fun ω => Fb ω - F ω) = Fb - F := rfl
  rw [e]
  filter_upwards [condExp_sub iFb iF n, hpost] with ω e₁ e₂
  rw [e₁, Pi.sub_apply, e₂, condExp_of_stronglyMeasurable hn hFb iFb]
  simp

/-- **Pythagoras for the posterior mean**: for `g` known to `n` and `F̄ = E[F | n]`,
`E(g - F)² = E(g - F̄)² + E(F̄ - F)²`. -/
theorem integral_sq_sub_eq_add_condExp (hn : n ≤ mΩ) {F Fb g : Ω → ℝ}
    (hg : StronglyMeasurable[n] g) (hFb : StronglyMeasurable[n] Fb)
    (hpost : P[F | n] =ᵐ[P] Fb) (hF : MemLp F 2 P) (hFb2 : MemLp Fb 2 P) (hg2 : MemLp g 2 P) :
    ∫ ω, (g ω - F ω) ^ 2 ∂P = ∫ ω, (g ω - Fb ω) ^ 2 ∂P + ∫ ω, (Fb ω - F ω) ^ 2 ∂P := by
  have hd : MemLp (fun ω => g ω - Fb ω) 2 P := hg2.sub hFb2
  have he : MemLp (fun ω => Fb ω - F ω) 2 P := hFb2.sub hF
  have h0 := condExp_sub_condExp_eq_zero hn hFb hpost (hF.integrable one_le_two)
    (hFb2.integrable one_le_two)
  have ide : Integrable (fun ω => (g ω - Fb ω) * (Fb ω - F ω)) P := hd.integrable_mul he
  have cross := integral_mul_eq_zero_of_condExp hn (hg.sub hFb) ide
    (he.integrable one_le_two) h0
  simp only [Pi.sub_apply] at cross
  have hsq : ∀ ω, (g ω - F ω) ^ 2
      = (g ω - Fb ω) ^ 2 + (Fb ω - F ω) ^ 2 + 2 * ((g ω - Fb ω) * (Fb ω - F ω)) := fun ω => by
    ring
  simp only [hsq]
  have i1 : Integrable (fun ω => (g ω - Fb ω) ^ 2 + (Fb ω - F ω) ^ 2) P :=
    hd.integrable_sq.add he.integrable_sq
  rw [integral_add i1 (ide.const_mul 2),
    integral_add hd.integrable_sq he.integrable_sq, integral_const_mul, cross]
  ring

/-- **The best affine frequency is also the best affine predictor of the posterior mean**: if `F̂`
beats every `e₀ + e₁N` as a predictor of `F`, then `E(F̂ - F̄)² ≤ E(e₀ + e₁N - F̄)²`,
`F̄ = E[F | n]`, `N` known to `n`. -/
theorem integral_sq_sub_condExp_le_affine (hn : n ≤ mΩ) {F Fb Fh N : Ω → ℝ}
    (hFh : StronglyMeasurable[n] Fh) (hFb : StronglyMeasurable[n] Fb)
    (hN : StronglyMeasurable[n] N)
    (hBLP : ∀ e₀ e₁ : ℝ, ∫ ω, (Fh ω - F ω) ^ 2 ∂P ≤ ∫ ω, (e₀ + e₁ * N ω - F ω) ^ 2 ∂P)
    (hpost : P[F | n] =ᵐ[P] Fb) (hF : MemLp F 2 P) (hFb2 : MemLp Fb 2 P) (hFh2 : MemLp Fh 2 P)
    (hN2 : MemLp N 2 P) (e₀ e₁ : ℝ) :
    ∫ ω, (Fh ω - Fb ω) ^ 2 ∂P ≤ ∫ ω, (e₀ + e₁ * N ω - Fb ω) ^ 2 ∂P := by
  have h1 := integral_sq_sub_eq_add_condExp hn hFh hFb hpost hF hFb2 hFh2
  have h2 := integral_sq_sub_eq_add_condExp (g := fun ω => e₀ + e₁ * N ω) hn
    (stronglyMeasurable_const.add (stronglyMeasurable_const.mul hN)) hFb hpost hF hFb2
    ((memLp_const e₀).add (hN2.const_mul e₁))
  have := hBLP e₀ e₁
  linarith

/-- **The split pricer loses to the totals by at most the frequency's miss times the severity's
spread** (Finding 73). For any law of the counts: with `F̂` the best affine frequency in `N`,
`F̄ = E[F | n]`, and a severity predictor `Ŝ = a + bT` (weights known to the counts) satisfying its
normal equations given `n` and `E[Ŝ | n] = m`, with `E[T | n] = mN` and the rate uncorrelated with
the severity side given the counts (`hF₁`, `hF₂` with `F̄`),
`E(F̂Ŝ - FS)² ≤ E(c₀ + c₁T - FS)² + E[((F̂ - F̄)(Ŝ - m))²]` for every price `c₀ + c₁T`. -/
theorem split_le_totals_add (hn : n ≤ mΩ) {Fh Fb F S T N a b : Ω → ℝ} {m c₀ c₁ : ℝ}
    (hFh : StronglyMeasurable[n] Fh) (hFb : StronglyMeasurable[n] Fb)
    (hN : StronglyMeasurable[n] N) (ha : StronglyMeasurable[n] a)
    (hb : StronglyMeasurable[n] b)
    (hBLP : ∀ e₀ e₁ : ℝ, ∫ ω, (Fh ω - F ω) ^ 2 ∂P ≤ ∫ ω, (e₀ + e₁ * N ω - F ω) ^ 2 ∂P)
    (hpost : P[F | n] =ᵐ[P] Fb)
    (hS₁ : P[fun ω => a ω + b ω * T ω - S ω | n] =ᵐ[P] 0)
    (hS₂ : P[fun ω => T ω * (a ω + b ω * T ω - S ω) | n] =ᵐ[P] 0)
    (hF₁ : P[fun ω => S ω * (F ω - Fb ω) | n] =ᵐ[P] 0)
    (hF₂ : P[fun ω => T ω * (S ω * (F ω - Fb ω)) | n] =ᵐ[P] 0)
    (hTm : P[fun ω => T ω - m * N ω | n] =ᵐ[P] 0)
    (hSm : P[fun ω => a ω + b ω * T ω - m | n] =ᵐ[P] 0)
    (hF : MemLp F 2 P) (hFb2 : MemLp Fb 2 P) (hFh2 : MemLp Fh 2 P) (hN2 : MemLp N 2 P)
    (hE : MemLp (fun ω => Fb ω * (a ω + b ω * T ω) - F ω * S ω) 2 P)
    (hDS : MemLp (fun ω => (Fh ω - Fb ω) * (a ω + b ω * T ω)) 2 P)
    (hX : MemLp (fun ω => c₀ + c₁ * T ω - Fb ω * (a ω + b ω * T ω)) 2 P)
    (iTm : Integrable (fun ω => T ω - m * N ω) P)
    (iSm : Integrable (fun ω => a ω + b ω * T ω - m) P)
    (iFbS : Integrable (fun ω => Fb ω * (a ω + b ω * T ω - m)) P)
    (g₁ : Integrable (fun ω => a ω + b ω * T ω - S ω) P)
    (g₂ : Integrable (fun ω => T ω * (a ω + b ω * T ω - S ω)) P)
    (g₃ : Integrable (fun ω => S ω * (F ω - Fb ω)) P)
    (g₄ : Integrable (fun ω => T ω * (S ω * (F ω - Fb ω))) P)
    (j₁ : Integrable (fun ω => ((Fh ω * a ω - Fb ω * a ω) * Fb ω)
      * (a ω + b ω * T ω - S ω)) P)
    (j₂ : Integrable (fun ω => ((Fh ω * b ω - Fb ω * b ω) * Fb ω)
      * (T ω * (a ω + b ω * T ω - S ω))) P)
    (j₃ : Integrable (fun ω => (Fh ω * a ω - Fb ω * a ω) * (S ω * (F ω - Fb ω))) P)
    (j₄ : Integrable (fun ω => (Fh ω * b ω - Fb ω * b ω) * (T ω * (S ω * (F ω - Fb ω)))) P)
    (k₁ : Integrable (fun ω => ((c₀ - Fb ω * a ω) * Fb ω) * (a ω + b ω * T ω - S ω)) P)
    (k₂ : Integrable (fun ω => ((c₁ - Fb ω * b ω) * Fb ω)
      * (T ω * (a ω + b ω * T ω - S ω))) P)
    (k₃ : Integrable (fun ω => (c₀ - Fb ω * a ω) * (S ω * (F ω - Fb ω))) P)
    (k₄ : Integrable (fun ω => (c₁ - Fb ω * b ω) * (T ω * (S ω * (F ω - Fb ω)))) P) :
    ∫ ω, (Fh ω * (a ω + b ω * T ω) - F ω * S ω) ^ 2 ∂P
      ≤ ∫ ω, (c₀ + c₁ * T ω - F ω * S ω) ^ 2 ∂P
        + ∫ ω, ((Fh ω - Fb ω) * (a ω + b ω * T ω - m)) ^ 2 ∂P := by
  -- A: the split pays its distance to the Bayes split
  have eDS : (fun ω => Fh ω * a ω + Fh ω * b ω * T ω - Fb ω * (a ω + b ω * T ω))
      = fun ω => (Fh ω - Fb ω) * (a ω + b ω * T ω) := by funext ω; ring
  have hA := integral_sq_sub_eq_add_of_condMean (u := fun ω => Fh ω * a ω)
    (v := fun ω => Fh ω * b ω) hn hFb ha hb (hFh.mul ha) (hFh.mul hb) hS₁ hS₂ hF₁ hF₂ hE
    (by rw [eDS]; exact hDS) g₁ g₂ g₃ g₄ j₁ j₂ j₃ j₄
  -- B: so does the totals price
  have hB := integral_sq_sub_eq_add_of_condMean (u := fun _ => c₀) (v := fun _ => c₁) hn hFb ha
    hb stronglyMeasurable_const stronglyMeasurable_const hS₁ hS₂ hF₁ hF₂ hE hX g₁ g₂ g₃ g₄
    k₁ k₂ k₃ k₄
  have pDS : ∀ ω, Fh ω * a ω + Fh ω * b ω * T ω - Fb ω * (a ω + b ω * T ω)
      = (Fh ω - Fb ω) * (a ω + b ω * T ω) := fun ω => by ring
  have pA : ∀ ω, Fh ω * a ω + Fh ω * b ω * T ω - F ω * S ω
      = Fh ω * (a ω + b ω * T ω) - F ω * S ω := fun ω => by ring
  simp only [pDS, pA] at hA
  rw [hA, hB]
  set D : Ω → ℝ := fun ω => Fh ω - Fb ω with hDdef
  set Sh : Ω → ℝ := fun ω => a ω + b ω * T ω with hShdef
  have hDm : StronglyMeasurable[n] D := hFh.sub hFb
  have hD2 : MemLp D 2 P := hFh2.sub hFb2
  have eDm : (fun ω => D ω * (Sh ω - m)) = (fun ω => D ω * Sh ω) - fun ω => m * D ω := by
    funext ω; simp only [Pi.sub_apply]; ring
  have hDSm : MemLp (fun ω => D ω * (Sh ω - m)) 2 P := by
    rw [eDm]; exact hDS.sub (hD2.const_mul m)
  -- C: the split's distance to the Bayes split: `m² E D² + E(D(Ŝ - m))²`
  have iC : Integrable (fun ω => D ω ^ 2 * (Sh ω - m)) P := by
    refine (hD2.integrable_mul hDSm).congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  have cC := integral_mul_eq_zero_of_condExp hn (hDm.pow 2) iC iSm hSm
  simp only [Pi.pow_apply] at cC
  have iD2 : Integrable (fun ω => D ω ^ 2) P := hD2.integrable_sq
  have iDm2 : Integrable (fun ω => (D ω * (Sh ω - m)) ^ 2) P := hDSm.integrable_sq
  have hC : ∫ ω, (D ω * Sh ω) ^ 2 ∂P
      = m ^ 2 * ∫ ω, D ω ^ 2 ∂P + ∫ ω, (D ω * (Sh ω - m)) ^ 2 ∂P := by
    have pC : ∀ ω, (D ω * Sh ω) ^ 2
        = m ^ 2 * D ω ^ 2 + (D ω * (Sh ω - m)) ^ 2 + 2 * m * (D ω ^ 2 * (Sh ω - m)) :=
      fun ω => by ring
    simp only [pC]
    have i1 : Integrable (fun ω => m ^ 2 * D ω ^ 2 + (D ω * (Sh ω - m)) ^ 2) P :=
      (iD2.const_mul _).add iDm2
    rw [integral_add i1 (iC.const_mul _), integral_add (iD2.const_mul _) iDm2,
      integral_const_mul, integral_const_mul, cC]
    ring
  -- D: the totals' distance is at least that of its conditional mean `Y`
  set Y : Ω → ℝ := fun ω => c₀ + c₁ * m * N ω - m * Fb ω with hYdef
  have hYm : StronglyMeasurable[n] Y :=
    (stronglyMeasurable_const.add (stronglyMeasurable_const.mul hN)).sub
      (stronglyMeasurable_const.mul hFb)
  have hY2 : MemLp Y 2 P := ((memLp_const c₀).add (hN2.const_mul (c₁ * m))).sub
    (hFb2.const_mul m)
  have eXY : (fun ω => c₀ + c₁ * T ω - Fb ω * Sh ω - Y ω)
      = c₁ • (fun ω => T ω - m * N ω) - Fb * fun ω => a ω + b ω * T ω - m := by
    funext ω
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, Y, Sh]
    ring
  have hXY : MemLp (fun ω => c₀ + c₁ * T ω - Fb ω * Sh ω - Y ω) 2 P := hX.sub hY2
  have cXY : P[fun ω => c₀ + c₁ * T ω - Fb ω * Sh ω - Y ω | n] =ᵐ[P] 0 := by
    rw [eXY]
    filter_upwards [condExp_sub (iTm.smul c₁) (f := c₁ • fun ω => T ω - m * N ω)
        (g := Fb * fun ω => a ω + b ω * T ω - m) iFbS n,
      condExp_smul (μ := P) c₁ (fun ω => T ω - m * N ω) n, hTm,
      condExp_mul_of_stronglyMeasurable_left (g := fun ω => a ω + b ω * T ω - m) hFb iFbS iSm,
      hSm] with ω e₁ e₂ e₃ e₄ e₅
    rw [e₁, Pi.sub_apply, e₂, e₄]
    simp [e₃, e₅]
  have iYXY : Integrable (fun ω => Y ω * (c₀ + c₁ * T ω - Fb ω * Sh ω - Y ω)) P :=
    hY2.integrable_mul hXY
  have cD := integral_mul_eq_zero_of_condExp hn hYm iYXY (hXY.integrable one_le_two) cXY
  have hDin : ∫ ω, Y ω ^ 2 ∂P ≤ ∫ ω, (c₀ + c₁ * T ω - Fb ω * Sh ω) ^ 2 ∂P := by
    have pD : ∀ ω, (c₀ + c₁ * T ω - Fb ω * Sh ω) ^ 2 = Y ω ^ 2
        + (c₀ + c₁ * T ω - Fb ω * Sh ω - Y ω) ^ 2
        + 2 * (Y ω * (c₀ + c₁ * T ω - Fb ω * Sh ω - Y ω)) := fun ω => by ring
    simp only [pD]
    have i1 : Integrable (fun ω => Y ω ^ 2 + (c₀ + c₁ * T ω - Fb ω * Sh ω - Y ω) ^ 2) P :=
      hY2.integrable_sq.add hXY.integrable_sq
    rw [integral_add i1 (iYXY.const_mul 2), integral_add hY2.integrable_sq hXY.integrable_sq,
      integral_const_mul, cD]
    have := integral_nonneg (μ := P) fun ω => sq_nonneg (c₀ + c₁ * T ω - Fb ω * Sh ω - Y ω)
    linarith
  -- E: and at least `m² E D²`, since `F̂` is the best affine predictor of `F̄`
  have hE' : m ^ 2 * ∫ ω, D ω ^ 2 ∂P ≤ ∫ ω, Y ω ^ 2 ∂P := by
    by_cases hm : m = 0
    · simp only [hm]; simpa using integral_nonneg (μ := P) fun ω => sq_nonneg (Y ω)
    · have h := integral_sq_sub_condExp_le_affine hn hFh hFb hN hBLP hpost hF hFb2 hFh2 hN2
        (c₀ / m) c₁
      have pY : ∀ ω, Y ω ^ 2 = m ^ 2 * (c₀ / m + c₁ * N ω - Fb ω) ^ 2 := fun ω => by
        simp only [Y]; field_simp
      simp only [pY, integral_const_mul]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg m)
  simp only [D, Sh] at hC hDin hE' ⊢
  linarith

/-- **With Bühlmann–Straub severity the excess is at most `τ_Y² E(F̂ - F̄)²`**: for `D` known to the
counts, `E[(D(Ŝ - m_Y))²] = τ_Y² E[D² z_Y(N)] ≤ τ_Y² E D²`, with `Ŝ = (k m_Y + T)/(N + k)`,
`k = σ²/τ_Y²`, since `E[(Ŝ - m_Y)² | n] = τ_Y² N/(N + k)` (`condExp_sq_bsSev`, `condExp_bsSev`).
With `D = F̂ - F̄` it bounds the excess of `split_le_totals_add` (Finding 73). -/
theorem integral_sq_mul_bsSev_sub_le (hn : n ≤ mΩ) {T N D : Ω → ℝ} {m σ2 τ2 : ℝ} (hσ : 0 < σ2)
    (hτ : 0 < τ2) (hN : StronglyMeasurable[n] N) (hN0 : ∀ ω, 0 ≤ N ω) (hT : MemLp T 2 P)
    (h₁ : P[T | n] =ᵐ[P] fun ω => N ω * m)
    (h₂ : P[fun ω => T ω ^ 2 | n] =ᵐ[P] fun ω => N ω * σ2 + N ω ^ 2 * (m ^ 2 + τ2))
    (hD : StronglyMeasurable[n] D) (hD2 : MemLp D 2 P)
    (hDS : MemLp (fun ω => D ω * ((σ2 / τ2 * m + T ω) / (N ω + σ2 / τ2) - m)) 2 P) :
    ∫ ω, (D ω * ((σ2 / τ2 * m + T ω) / (N ω + σ2 / τ2) - m)) ^ 2 ∂P
      ≤ τ2 * ∫ ω, D ω ^ 2 ∂P := by
  have hS1 := condExp_bsSev hn hσ hτ hN hN0 hT h₁
  have hS2 := condExp_sq_bsSev hn hσ hτ hN hN0 hT h₁ h₂
  set k := σ2 / τ2 with hk
  have hk0 : 0 < k := div_pos hσ hτ
  have hq : ∀ ω, 0 < N ω + k := fun ω => by linarith [hN0 ω]
  set Sh : Ω → ℝ := fun ω => (k * m + T ω) / (N ω + k) with hSh
  have hc : StronglyMeasurable[n] (fun ω => (N ω + k)⁻¹) :=
    ((hN.measurable.add_const k).inv).stronglyMeasurable
  have hcb : ∀ ω, ‖(N ω + k)⁻¹‖ ≤ k⁻¹ := fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hq ω))]
    exact inv_anti₀ hk0 (by linarith [hN0 ω])
  have iA : Integrable (fun ω => k * m + T ω) P := (integrable_const _).add (hT.integrable one_le_two)
  have iSh : Integrable Sh P := by
    refine (iA.bdd_mul (hc.mono hn).aestronglyMeasurable (ae_of_all _ hcb)).congr
      (ae_of_all _ fun ω => ?_)
    simp only [Sh, div_eq_mul_inv]; ring
  have iSh2 : Integrable (fun ω => Sh ω ^ 2) P := by
    have hA2 : MemLp (fun ω => k * m + T ω) 2 P := (memLp_const _).add hT
    have hc2 : ∀ ω, ‖((N ω + k) ^ 2)⁻¹‖ ≤ (k ^ 2)⁻¹ := fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos (hq ω) 2))]
      exact inv_anti₀ (pow_pos hk0 2) (pow_le_pow_left₀ hk0.le (by linarith [hN0 ω]) 2)
    refine (hA2.integrable_sq.bdd_mul
      ((((hN.measurable.add_const k).pow_const 2).inv).stronglyMeasurable.mono hn).aestronglyMeasurable
      (ae_of_all _ hc2)).congr (ae_of_all _ fun ω => ?_)
    simp only [Sh, Pi.inv_apply]
    field_simp [(hq ω).ne']
  -- `E[(Ŝ - m)² | n] = τ² N/(N + k)`
  have eq : (fun ω => (Sh ω - m) ^ 2)
      = ((fun ω => Sh ω ^ 2) - (2 * m) • Sh) + fun _ => m ^ 2 := by
    funext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have iSm2 : Integrable (fun ω => (Sh ω - m) ^ 2) P := by
    rw [eq]; exact (iSh2.sub (iSh.smul _)).add (integrable_const _)
  have hcond : P[fun ω => (Sh ω - m) ^ 2 | n] =ᵐ[P] fun ω => τ2 * (N ω / (N ω + k)) := by
    rw [eq]
    filter_upwards [condExp_add (iSh2.sub (iSh.smul (2 * m))) (integrable_const (m ^ 2)) n,
      condExp_sub iSh2 (iSh.smul (2 * m)) n, condExp_smul (μ := P) (2 * m) Sh n, hS1, hS2]
      with ω e₁ e₂ e₃ e₄ e₅
    rw [e₁, Pi.add_apply, e₂, Pi.sub_apply, e₃, Pi.smul_apply, smul_eq_mul,
      condExp_const hn (m ^ 2)]
    simp only [Sh] at e₄ e₅
    rw [e₄, e₅]
    ring
  have iDS : Integrable (fun ω => D ω ^ 2 * (Sh ω - m) ^ 2) P := by
    refine hDS.integrable_sq.congr (ae_of_all _ fun ω => ?_)
    simp only [Sh]; ring
  have key := integral_mul_eq_of_condExp hn (hD.pow 2) iDS iSm2 hcond
  have hz : ∀ ω, |N ω / (N ω + k)| ≤ 1 := fun ω => by
    rw [abs_of_nonneg (div_nonneg (hN0 ω) (hq ω).le), div_le_one (hq ω)]
    linarith
  have iDz : Integrable (fun ω => D ω ^ 2 * (τ2 * (N ω / (N ω + k)))) P := by
    have hzm : StronglyMeasurable[n] (fun ω => τ2 * (N ω / (N ω + k))) :=
      stronglyMeasurable_const.mul (hN.div (hN.add stronglyMeasurable_const))
    refine (hD2.integrable_sq.bdd_mul (c := τ2) (hzm.mono hn).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)).congr (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hτ]
      exact mul_le_of_le_one_right hτ.le (hz ω)
    · simp only; ring
  have p1 : ∀ ω, (D ω * ((k * m + T ω) / (N ω + k) - m)) ^ 2
      = D ω ^ 2 * (Sh ω - m) ^ 2 := fun ω => by simp only [Sh]; ring
  simp only [p1]
  simp only [Pi.pow_apply] at key
  rw [key, ← integral_const_mul]
  refine integral_mono iDz (hD2.integrable_sq.const_mul τ2) fun ω => ?_
  have h1 : N ω / (N ω + k) ≤ 1 := (abs_le.1 (hz ω)).2
  have h0 : 0 ≤ D ω ^ 2 := sq_nonneg _
  show D ω ^ 2 * (τ2 * (N ω / (N ω + k))) ≤ τ2 * D ω ^ 2
  nlinarith [mul_nonneg h0 hτ.le]

end FreqSev
end Credibility
