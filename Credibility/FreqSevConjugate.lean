import Credibility.FreqSevMse
import Credibility.BlupMoments

/-!
# Split frequency × severity beats Bühlmann–Straub on the totals, under conjugate frequency

Distribution layer (Finding 72). One cohort with exposure `W`, claim rate `φ`, mean severity `ψ`,
claim count `N` and total claims `T = Σₖ≤N Yₖ`. Two pricers of the pure premium `φψ`:

* **split**: `φ̂ψ̂`, Bühlmann–Straub frequency `φ̂ = λ̄ + z_F(N/W - λ̄)` times Bühlmann–Straub severity
  `ψ̂ = m_Y + z_Y(N)(T/N - m_Y)`, with `z_Y(N) = Nτ_Y²/(Nτ_Y² + σ²)`;
* **totals**: Bühlmann–Straub on `T/W`, an affine function `c₀ + c₁T`.

Both are of the form `f(N) + g(N)·T` (weights known to the counts). The split pricer is the best
predictor in that whole class (`integral_sq_sub_eq_add_of_condMean`), hence never worse than the
totals pricer (`integral_sq_mul_sub_mul_le_affine`), and the gap is exactly `E(φ̂ψ̂ - c₀ - c₁T)²`.

**What is assumed, and where the distribution enters.** Given the counts `σ(N)` (the σ-algebra `n`):
* the severity predictor's normal equations, `E[ψ̂ - ψ | n] = 0`, `E[T(ψ̂ - ψ) | n] = 0`: the
  Bühlmann–Straub severity with `N` claims is the best affine predictor in `T` given `N`, true
  for any severity with these second moments (claims independent of the frequency side);
* `E[ψ(φ - φ̂) | n] = 0`, `E[Tψ(φ - φ̂) | n] = 0`: these hold when `φ̂ = E[φ | N]` and `φ` is
  conditionally independent of the severity side `(ψ, Y)` given `N`. The second is the
  compound model's; the first, **`φ̂ = E[φ | N]`, is where the distribution enters**.

**Conjugate frequency** (`split_le_affine_of_condExp_affine`). If the posterior mean is affine,
`E[φ | N] = α₀ + α₁N`, it is the Bühlmann–Straub frequency (`integral_sq_sub_le_affine_of_condExp`,
the case `S = 1`, `T = N`), and the split price beats every price affine in the totals. Diaconis &
Ylvisaker (1979): in a one-statistic exponential family the posterior mean of the mean parameter is
affine in the sufficient statistic exactly under the conjugate prior. Examples, `φ` the mean count
per unit exposure: Poisson–gamma (`(α + N)/(β + W)`, Jewell 1974), binomial–beta, negative binomial
with size proportional to exposure and a beta prior on `p`, COM-Poisson with `ν` known (Kadane et
al. 2006). Here the conjugacy is the hypothesis `hpost`; for Poisson–gamma it is proved in the
distribution layer `FreqSevPoissonGamma` (`condExp_rate_eq_affine_poissonGamma`), and the
uncorrelatedness of rate and severity given the counts is `hI₁`, `hI₂`.

Outside conjugacy the frequency credibility is not the posterior mean and the split pricer can lose:
a two-point prior, or negative binomial counts given `φ` with a non-conjugate gamma prior on `φ`
(Finding 72).

**Equality.** `φ̂ψ̂ = (α + N)/(β + W) · (k m_Y + T)/(N + k)` with `k = σ²/τ_Y²`, which is
`(α m_Y + T)/(β + W)`, affine in `T`, when `k = α`, i.e. `CV(ψ) = CV(φ) · (σ/m_Y)`. Then it is
the totals pricer (Finding 72; not formalized).

**A span containing both pricers** (`span_le_split_and_totals`, S119). When the frequency needs two
statistics `(N, Z)` (zero-inflated counts) the split price with affine frequency can lose to the
totals (S118). The best linear predictor in `{1, T, Ŝ, NŜ, ZŜ}` never does: it is a projection
(`Core.integral_sq_portLin_sub_le_of_normal`), so it beats the split price, the totals price and
every blend of the two, under second moments alone. With Bühlmann–Straub severity
`(N + k)Ŝ = k m_Y + T`, so `NŜ` is redundant (singular Gram matrix, allowed).
Its Gram matrix needs `E[TŜ | N] = N(m_Y² + τ_Y²)` (`condExp_mul_bsSev`): the severity predictor reproduces
`E[Tψ | N]`, from the first two conditional moments of `T` alone.

**Sufficiency (a distributional assumption, in `FreqSevSufficiency`).** Under zero-modified `(a, b, 1)`
counts of fixed shape, `(N, Z)` is sufficient for the rate (`postMean_eq_postMeanNZ`, finite priors),
so the span's count statistics lose no information. The span result does not assume this; it only
explains why those statistics suit that family.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace Credibility
namespace FreqSev

variable {Ω : Type*} {n mΩ : MeasurableSpace Ω} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]

/-- `E[f g] = 0` for `f` known to `n` and `E[g | n] = 0`. -/
lemma integral_mul_eq_zero_of_condExp (hn : n ≤ mΩ) {f g : Ω → ℝ} (hf : StronglyMeasurable[n] f)
    (hfg : Integrable (fun ω => f ω * g ω) P) (hg : Integrable g P) (h : P[g | n] =ᵐ[P] 0) :
    ∫ ω, f ω * g ω ∂P = 0 := by
  rw [integral_mul_eq_of_condExp hn hf hfg hg h]
  simp

/-- **The split pricer is the best predictor of the form `f(N) + g(N)·T`.**
`n` is what the counts tell. The severity predictor `Ŝ = a + bT` and the competitor `u + vT` have
weights `a, b, u, v` known to `n`; so does the frequency predictor `F̂`. Given `n`, the severity
error is orthogonal to `1` and `T`, and `S(F - F̂)` (the frequency error times the severity level)
has conditional mean zero, also after multiplying by `T`. Then
`E(u + vT - FS)² = E(F̂Ŝ - FS)² + E(u + vT - F̂Ŝ)²`. -/
theorem integral_sq_sub_eq_add_of_condMean (hn : n ≤ mΩ) {Fh F S T a b u v : Ω → ℝ}
    (hFh : StronglyMeasurable[n] Fh) (ha : StronglyMeasurable[n] a)
    (hb : StronglyMeasurable[n] b) (hu : StronglyMeasurable[n] u)
    (hv : StronglyMeasurable[n] v)
    (hS₁ : P[fun ω => a ω + b ω * T ω - S ω | n] =ᵐ[P] 0)
    (hS₂ : P[fun ω => T ω * (a ω + b ω * T ω - S ω) | n] =ᵐ[P] 0)
    (hF₁ : P[fun ω => S ω * (F ω - Fh ω) | n] =ᵐ[P] 0)
    (hF₂ : P[fun ω => T ω * (S ω * (F ω - Fh ω)) | n] =ᵐ[P] 0)
    (hE : MemLp (fun ω => Fh ω * (a ω + b ω * T ω) - F ω * S ω) 2 P)
    (hD : MemLp (fun ω => u ω + v ω * T ω - Fh ω * (a ω + b ω * T ω)) 2 P)
    (g₁ : Integrable (fun ω => a ω + b ω * T ω - S ω) P)
    (g₂ : Integrable (fun ω => T ω * (a ω + b ω * T ω - S ω)) P)
    (g₃ : Integrable (fun ω => S ω * (F ω - Fh ω)) P)
    (g₄ : Integrable (fun ω => T ω * (S ω * (F ω - Fh ω))) P)
    (j₁ : Integrable (fun ω => ((u ω - Fh ω * a ω) * Fh ω) * (a ω + b ω * T ω - S ω)) P)
    (j₂ : Integrable (fun ω => ((v ω - Fh ω * b ω) * Fh ω) * (T ω * (a ω + b ω * T ω - S ω))) P)
    (j₃ : Integrable (fun ω => (u ω - Fh ω * a ω) * (S ω * (F ω - Fh ω))) P)
    (j₄ : Integrable (fun ω => (v ω - Fh ω * b ω) * (T ω * (S ω * (F ω - Fh ω)))) P) :
    ∫ ω, (u ω + v ω * T ω - F ω * S ω) ^ 2 ∂P
      = ∫ ω, (Fh ω * (a ω + b ω * T ω) - F ω * S ω) ^ 2 ∂P
        + ∫ ω, (u ω + v ω * T ω - Fh ω * (a ω + b ω * T ω)) ^ 2 ∂P := by
  have hp : StronglyMeasurable[n] (fun ω => u ω - Fh ω * a ω) := hu.sub (hFh.mul ha)
  have hq : StronglyMeasurable[n] (fun ω => v ω - Fh ω * b ω) := hv.sub (hFh.mul hb)
  have e₁ := integral_mul_eq_zero_of_condExp hn (hp.mul hFh) j₁ g₁ hS₁
  have e₂ := integral_mul_eq_zero_of_condExp hn (hq.mul hFh) j₂ g₂ hS₂
  have e₃ := integral_mul_eq_zero_of_condExp hn hp j₃ g₃ hF₁
  have e₄ := integral_mul_eq_zero_of_condExp hn hq j₄ g₄ hF₂
  -- the cross term `E[D·E] = 0`, `D = p + qT`, `E = F̂(Ŝ - S) - S(F - F̂)`
  have cross : ∫ ω, (u ω + v ω * T ω - Fh ω * (a ω + b ω * T ω))
      * (Fh ω * (a ω + b ω * T ω) - F ω * S ω) ∂P = 0 := by
    have key : ∀ ω, (u ω + v ω * T ω - Fh ω * (a ω + b ω * T ω))
        * (Fh ω * (a ω + b ω * T ω) - F ω * S ω)
        = (((u ω - Fh ω * a ω) * Fh ω) * (a ω + b ω * T ω - S ω)
            + ((v ω - Fh ω * b ω) * Fh ω) * (T ω * (a ω + b ω * T ω - S ω)))
          - ((u ω - Fh ω * a ω) * (S ω * (F ω - Fh ω))
            + (v ω - Fh ω * b ω) * (T ω * (S ω * (F ω - Fh ω)))) := fun ω => by
      ring
    simp only [key]
    have i12 : Integrable (fun ω => ((u ω - Fh ω * a ω) * Fh ω) * (a ω + b ω * T ω - S ω)
        + ((v ω - Fh ω * b ω) * Fh ω) * (T ω * (a ω + b ω * T ω - S ω))) P := j₁.add j₂
    have i34 : Integrable (fun ω => (u ω - Fh ω * a ω) * (S ω * (F ω - Fh ω))
        + (v ω - Fh ω * b ω) * (T ω * (S ω * (F ω - Fh ω)))) P := j₃.add j₄
    simp only [Pi.mul_apply] at e₁ e₂
    rw [integral_sub i12 i34, integral_add j₁ j₂, integral_add j₃ j₄, e₁, e₂, e₃, e₄]
    simp
  have hsq : ∀ ω, (u ω + v ω * T ω - F ω * S ω) ^ 2
      = (Fh ω * (a ω + b ω * T ω) - F ω * S ω) ^ 2
        + (u ω + v ω * T ω - Fh ω * (a ω + b ω * T ω)) ^ 2
        + 2 * ((u ω + v ω * T ω - Fh ω * (a ω + b ω * T ω))
          * (Fh ω * (a ω + b ω * T ω) - F ω * S ω)) := fun ω => by ring
  simp only [hsq]
  have iDE : Integrable (fun ω => (u ω + v ω * T ω - Fh ω * (a ω + b ω * T ω))
      * (Fh ω * (a ω + b ω * T ω) - F ω * S ω)) P := hD.integrable_mul hE
  have iED : Integrable (fun ω => (Fh ω * (a ω + b ω * T ω) - F ω * S ω) ^ 2
      + (u ω + v ω * T ω - Fh ω * (a ω + b ω * T ω)) ^ 2) P :=
    hE.integrable_sq.add hD.integrable_sq
  rw [integral_add iED (iDE.const_mul 2),
    integral_add hE.integrable_sq hD.integrable_sq, integral_const_mul, cross]
  ring

/-- **Split frequency × severity beats any pricer affine in the total claims** (in particular
Bühlmann–Straub on the totals `c₀ + c₁T`), under the hypotheses of
`integral_sq_sub_eq_add_of_condMean`: `E(F̂Ŝ - FS)² ≤ E(c₀ + c₁T - FS)²`. Under conjugate frequency
`F̂ = E[F | N]` gives `hF₁`, `hF₂` (`split_le_affine_of_condExp_affine`). -/
theorem integral_sq_mul_sub_mul_le_affine (hn : n ≤ mΩ) {Fh F S T a b : Ω → ℝ} {c₀ c₁ : ℝ}
    (hFh : StronglyMeasurable[n] Fh) (ha : StronglyMeasurable[n] a)
    (hb : StronglyMeasurable[n] b)
    (hS₁ : P[fun ω => a ω + b ω * T ω - S ω | n] =ᵐ[P] 0)
    (hS₂ : P[fun ω => T ω * (a ω + b ω * T ω - S ω) | n] =ᵐ[P] 0)
    (hF₁ : P[fun ω => S ω * (F ω - Fh ω) | n] =ᵐ[P] 0)
    (hF₂ : P[fun ω => T ω * (S ω * (F ω - Fh ω)) | n] =ᵐ[P] 0)
    (hE : MemLp (fun ω => Fh ω * (a ω + b ω * T ω) - F ω * S ω) 2 P)
    (hD : MemLp (fun ω => c₀ + c₁ * T ω - Fh ω * (a ω + b ω * T ω)) 2 P)
    (g₁ : Integrable (fun ω => a ω + b ω * T ω - S ω) P)
    (g₂ : Integrable (fun ω => T ω * (a ω + b ω * T ω - S ω)) P)
    (g₃ : Integrable (fun ω => S ω * (F ω - Fh ω)) P)
    (g₄ : Integrable (fun ω => T ω * (S ω * (F ω - Fh ω))) P)
    (j₁ : Integrable (fun ω => ((c₀ - Fh ω * a ω) * Fh ω) * (a ω + b ω * T ω - S ω)) P)
    (j₂ : Integrable (fun ω => ((c₁ - Fh ω * b ω) * Fh ω) * (T ω * (a ω + b ω * T ω - S ω))) P)
    (j₃ : Integrable (fun ω => (c₀ - Fh ω * a ω) * (S ω * (F ω - Fh ω))) P)
    (j₄ : Integrable (fun ω => (c₁ - Fh ω * b ω) * (T ω * (S ω * (F ω - Fh ω)))) P) :
    ∫ ω, (Fh ω * (a ω + b ω * T ω) - F ω * S ω) ^ 2 ∂P
      ≤ ∫ ω, (c₀ + c₁ * T ω - F ω * S ω) ^ 2 ∂P := by
  rw [integral_sq_sub_eq_add_of_condMean (u := fun _ => c₀) (v := fun _ => c₁) hn hFh ha hb
    stronglyMeasurable_const stronglyMeasurable_const hS₁ hS₂ hF₁ hF₂ hE hD g₁ g₂ g₃ g₄
    j₁ j₂ j₃ j₄]
  exact le_add_of_nonneg_right (integral_nonneg fun ω => sq_nonneg _)

omit [IsProbabilityMeasure P] in
/-- `E[G(F - F̂) | n] = 0` when `F̂ = E[F | n]` and, given `n`, `G` and `F` are uncorrelated:
`E[GF | n] = E[G | n] E[F | n]` (e.g. `F` conditionally independent of `G` given `n`). -/
lemma condExp_mul_sub_eq_zero {G F Fh : Ω → ℝ} (hFh : StronglyMeasurable[n] Fh)
    (hpost : P[F | n] =ᵐ[P] Fh) (hI : P[fun ω => G ω * F ω | n] =ᵐ[P] P[G | n] * P[F | n])
    (iGF : Integrable (fun ω => G ω * F ω) P) (iFhG : Integrable (Fh * G) P)
    (iG : Integrable G P) :
    P[fun ω => G ω * (F ω - Fh ω) | n] =ᵐ[P] 0 := by
  have e : (fun ω => G ω * (F ω - Fh ω)) = (fun ω => G ω * F ω) - Fh * G := by
    funext ω; simp only [Pi.sub_apply, Pi.mul_apply]; ring
  rw [e]
  filter_upwards [condExp_sub iGF iFhG n, condExp_mul_of_stronglyMeasurable_left hFh iFhG iG,
    hI, hpost] with ω e₁ e₂ e₃ e₄
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at e₁ e₂ e₃ e₄ ⊢
  rw [e₁, e₂, e₃, e₄]
  ring

/-- **Bühlmann–Straub frequency is the posterior mean when the posterior mean is affine.**
If `E[F | n] = α₀ + α₁N` with `N` known to `n`, then `α₀ + α₁N` beats every predictor `c₀ + c₁N`
affine in the counts: it is the best affine (Bühlmann–Straub) frequency. The frequency-only case
(`S = 1`, `T = N`) of `integral_sq_mul_sub_mul_le_affine`. -/
theorem integral_sq_sub_le_affine_of_condExp (hn : n ≤ mΩ) {F N : Ω → ℝ} {α₀ α₁ c₀ c₁ : ℝ}
    (hN : StronglyMeasurable[n] N) (hpost : P[F | n] =ᵐ[P] fun ω => α₀ + α₁ * N ω)
    (hF : MemLp F 2 P) (hN2 : MemLp N 2 P) :
    ∫ ω, (α₀ + α₁ * N ω - F ω) ^ 2 ∂P ≤ ∫ ω, (c₀ + c₁ * N ω - F ω) ^ 2 ∂P := by
  set Fh : Ω → ℝ := fun ω => α₀ + α₁ * N ω with hFh_def
  have hFhm : StronglyMeasurable[n] Fh := stronglyMeasurable_const.add (stronglyMeasurable_const.mul hN)
  have hFh2 : MemLp Fh 2 P := (memLp_const α₀).add (hN2.const_mul α₁)
  have hd : MemLp (fun ω => F ω - Fh ω) 2 P := hF.sub hFh2
  have iF : Integrable F P := hF.integrable one_le_two
  have iFh : Integrable Fh P := hFh2.integrable one_le_two
  have hF0 : P[fun ω => F ω - Fh ω | n] =ᵐ[P] 0 := by
    have e : (fun ω => F ω - Fh ω) = F - Fh := rfl
    rw [e]
    filter_upwards [condExp_sub iF iFh n, hpost] with ω e₁ e₂
    rw [e₁, Pi.sub_apply, e₂, condExp_of_stronglyMeasurable hn hFhm iFh]
    simp [hFh_def]
  have iNd : Integrable (fun ω => N ω * (F ω - Fh ω)) P := hN2.integrable_mul hd
  have hF₂ : P[fun ω => N ω * (1 * (F ω - Fh ω)) | n] =ᵐ[P] 0 := by
    simp only [one_mul]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (g := fun ω => F ω - Fh ω) hN iNd
      (hd.integrable one_le_two), hF0] with ω e₁ e₂
    rw [show (fun ω => N ω * (F ω - Fh ω)) = N * fun ω => F ω - Fh ω from rfl, e₁, Pi.mul_apply,
      e₂]
    simp
  have z0 : P[fun _ : Ω => (0 : ℝ) | n] =ᵐ[P] 0 := by
    rw [show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, condExp_zero]
  have key := integral_sq_mul_sub_mul_le_affine (S := fun _ => 1) (T := N) (a := fun _ => 1)
    (b := fun _ => 0) (c₀ := c₀) (c₁ := c₁) hn hFhm stronglyMeasurable_const
    stronglyMeasurable_const (by simp only [zero_mul, add_zero, sub_self]; exact z0)
    (by simp only [zero_mul, add_zero, sub_self, mul_zero]; exact z0)
    (by simpa only [one_mul] using hF0) hF₂
    (by simp only [zero_mul, add_zero, mul_one]; exact hFh2.sub hF)
    (by simp only [zero_mul, add_zero, mul_one]; exact ((memLp_const c₀).add (hN2.const_mul c₁)).sub hFh2)
    (by simp) (by simp) (by simpa only [one_mul] using hd.integrable one_le_two)
    (by simpa only [one_mul] using iNd) (by simp) (by simp)
    (by simp only [mul_one, one_mul]; exact ((memLp_const c₀).sub hFh2).integrable_mul hd)
    (by simpa only [mul_zero, sub_zero, one_mul] using iNd.const_mul c₁)
  simpa only [mul_one, zero_mul, add_zero] using key

/-- **Conjugate frequency: split pricing beats every price affine in the totals** (Finding 72).
Suppose the posterior mean of the claim rate is affine in the count, `E[F | n] = α₀ + α₁N`
(Diaconis–Ylvisaker: a conjugate prior in any one-statistic exponential family, e.g. Poisson–gamma,
binomial–beta, negative binomial with a beta prior on `p`, COM-Poisson with known `ν`), and, given
the counts, the rate is uncorrelated with the severity side (`E[SF | n] = E[S | n]E[F | n]`, also
after multiplying by `T`). Then (i) `α₀ + α₁N` is the Bühlmann–Straub frequency (it beats every
`d₀ + d₁N`), and (ii) with the severity predictor `a + bT` satisfying its normal equations given
`n`, the split price `(α₀ + α₁N)(a + bT)` beats every price `c₀ + c₁T`, Bühlmann–Straub on the
totals included. A corollary of `integral_sq_mul_sub_mul_le_affine`. -/
theorem split_le_affine_of_condExp_affine (hn : n ≤ mΩ) {F N S T a b : Ω → ℝ}
    {α₀ α₁ c₀ c₁ : ℝ} (hN : StronglyMeasurable[n] N) (ha : StronglyMeasurable[n] a)
    (hb : StronglyMeasurable[n] b)
    (hpost : P[F | n] =ᵐ[P] fun ω => α₀ + α₁ * N ω)
    (hI₁ : P[fun ω => S ω * F ω | n] =ᵐ[P] P[S | n] * P[F | n])
    (hI₂ : P[fun ω => T ω * S ω * F ω | n] =ᵐ[P] P[fun ω => T ω * S ω | n] * P[F | n])
    (hS₁ : P[fun ω => a ω + b ω * T ω - S ω | n] =ᵐ[P] 0)
    (hS₂ : P[fun ω => T ω * (a ω + b ω * T ω - S ω) | n] =ᵐ[P] 0)
    (hF : MemLp F 2 P) (hN2 : MemLp N 2 P)
    (hE : MemLp (fun ω => (α₀ + α₁ * N ω) * (a ω + b ω * T ω) - F ω * S ω) 2 P)
    (hD : MemLp (fun ω => c₀ + c₁ * T ω - (α₀ + α₁ * N ω) * (a ω + b ω * T ω)) 2 P)
    (iS : Integrable S P) (iSF : Integrable (fun ω => S ω * F ω) P)
    (iNS : Integrable (fun ω => (α₀ + α₁ * N ω) * S ω) P)
    (iTS : Integrable (fun ω => T ω * S ω) P) (iTSF : Integrable (fun ω => T ω * S ω * F ω) P)
    (iNTS : Integrable (fun ω => (α₀ + α₁ * N ω) * (T ω * S ω)) P)
    (g₁ : Integrable (fun ω => a ω + b ω * T ω - S ω) P)
    (g₂ : Integrable (fun ω => T ω * (a ω + b ω * T ω - S ω)) P)
    (j₁ : Integrable (fun ω => ((c₀ - (α₀ + α₁ * N ω) * a ω) * (α₀ + α₁ * N ω))
      * (a ω + b ω * T ω - S ω)) P)
    (j₂ : Integrable (fun ω => ((c₁ - (α₀ + α₁ * N ω) * b ω) * (α₀ + α₁ * N ω))
      * (T ω * (a ω + b ω * T ω - S ω))) P)
    (j₃ : Integrable (fun ω => (c₀ - (α₀ + α₁ * N ω) * a ω)
      * (S ω * (F ω - (α₀ + α₁ * N ω)))) P)
    (j₄ : Integrable (fun ω => (c₁ - (α₀ + α₁ * N ω) * b ω)
      * (T ω * (S ω * (F ω - (α₀ + α₁ * N ω))))) P) :
    (∀ d₀ d₁ : ℝ, ∫ ω, (α₀ + α₁ * N ω - F ω) ^ 2 ∂P ≤ ∫ ω, (d₀ + d₁ * N ω - F ω) ^ 2 ∂P) ∧
      ∫ ω, ((α₀ + α₁ * N ω) * (a ω + b ω * T ω) - F ω * S ω) ^ 2 ∂P
        ≤ ∫ ω, (c₀ + c₁ * T ω - F ω * S ω) ^ 2 ∂P := by
  refine ⟨fun d₀ d₁ => integral_sq_sub_le_affine_of_condExp hn hN hpost hF hN2, ?_⟩
  have hFhm : StronglyMeasurable[n] (fun ω => α₀ + α₁ * N ω) :=
    stronglyMeasurable_const.add (stronglyMeasurable_const.mul hN)
  have hF₁ := condExp_mul_sub_eq_zero hFhm hpost hI₁ iSF iNS iS
  have hF₂' := condExp_mul_sub_eq_zero (G := fun ω => T ω * S ω) hFhm hpost
    (by simpa only [mul_assoc] using hI₂) (by simpa only [mul_assoc] using iTSF) iNTS iTS
  have eT : (fun ω => T ω * (S ω * (F ω - (α₀ + α₁ * N ω))))
      = fun ω => T ω * S ω * (F ω - (α₀ + α₁ * N ω)) := by
    funext ω; ring
  have g₃ : Integrable (fun ω => S ω * (F ω - (α₀ + α₁ * N ω))) P := by
    have := iSF.sub (iNS)
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  have g₄ : Integrable (fun ω => T ω * (S ω * (F ω - (α₀ + α₁ * N ω)))) P := by
    have := iTSF.sub iNTS
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  exact integral_sq_mul_sub_mul_le_affine hn hFhm ha hb hS₁ hS₂ hF₁ (by rw [eT]; exact hF₂')
    hE hD g₁ g₂ g₃ g₄ j₁ j₂ j₃ j₄

/-- **The Bühlmann–Straub severity reproduces `E[Tψ | N]`**: given the counts,
`E[T·Ŝ | n] = N(m_Y² + τ_Y²)`, with `Ŝ = (k m_Y + T)/(N + k)`, `k = σ²/τ_Y²`. Only the first two
conditional moments of the total claims enter: `E[T | n] = N m_Y`,
`E[T² | n] = Nσ² + N²(m_Y² + τ_Y²)` (`N` claims, given ψ independent with mean ψ and expected process
variance σ², ψ with mean `m_Y` and variance `τ_Y²`). It is the entry `E[T Ŝ]` of the span pricer's Gram
matrix, equal to its cross moment `E[T ψ]` (Finding 72). -/
theorem condExp_mul_bsSev (hn : n ≤ mΩ) {T N : Ω → ℝ} {m σ2 τ2 : ℝ} (hσ : 0 < σ2) (hτ : 0 < τ2)
    (hN : StronglyMeasurable[n] N) (hN0 : ∀ ω, 0 ≤ N ω) (hT : MemLp T 2 P)
    (h₁ : P[T | n] =ᵐ[P] fun ω => N ω * m)
    (h₂ : P[fun ω => T ω ^ 2 | n] =ᵐ[P] fun ω => N ω * σ2 + N ω ^ 2 * (m ^ 2 + τ2)) :
    P[fun ω => T ω * ((σ2 / τ2 * m + T ω) / (N ω + σ2 / τ2)) | n]
      =ᵐ[P] fun ω => N ω * (m ^ 2 + τ2) := by
  set k := σ2 / τ2 with hk
  have hk0 : 0 < k := div_pos hσ hτ
  have hq : ∀ ω, 0 < N ω + k := fun ω => by linarith [hN0 ω]
  have hcb : ∀ ω, |(N ω + k)⁻¹| ≤ k⁻¹ := fun ω => by
    rw [abs_of_pos (inv_pos.2 (hq ω))]
    exact inv_anti₀ hk0 (by linarith [hN0 ω])
  -- `TŜ = Σₜ fₜ gₜ`: weights `f = (k m/(N + k), 1/(N + k))`, known to the counts and bounded,
  -- times `g = (T, T²)`, whose conditional means are given
  have hc : StronglyMeasurable[n] (fun ω => (N ω + k)⁻¹) :=
    ((hN.measurable.add_const k).inv).stronglyMeasurable
  let f : Fin 2 → Ω → ℝ := ![fun ω => k * m * (N ω + k)⁻¹, fun ω => (N ω + k)⁻¹]
  let g : Fin 2 → Ω → ℝ := ![T, fun ω => T ω ^ 2]
  let G : Fin 2 → Ω → ℝ := ![fun ω => N ω * m, fun ω => N ω * σ2 + N ω ^ 2 * (m ^ 2 + τ2)]
  have hf : ∀ t, StronglyMeasurable[n] (f t) := by
    intro t; fin_cases t
    exacts [stronglyMeasurable_const.mul hc, hc]
  have hfC : ∀ t ω, |f t ω| ≤ (|k * m| + 1) * k⁻¹ := by
    intro t ω; fin_cases t
    · simp only [f, Fin.zero_eta, Matrix.cons_val_zero]
      rw [abs_mul]
      calc |k * m| * |(N ω + k)⁻¹| ≤ |k * m| * k⁻¹ :=
            mul_le_mul_of_nonneg_left (hcb ω) (abs_nonneg _)
        _ ≤ (|k * m| + 1) * k⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hk0.le)
    · simp only [f, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (hcb ω).trans (le_mul_of_one_le_left (inv_nonneg.2 hk0.le)
        (by linarith [abs_nonneg (k * m)]))
  have hg : ∀ t, Integrable (g t) P := by
    intro t; fin_cases t
    exacts [hT.integrable one_le_two, hT.integrable_sq]
  have hG : ∀ t, P[g t | n] =ᵐ[P] G t := by
    intro t; fin_cases t
    exacts [h₁, h₂]
  have key := condExp_sum_mul hn hf hfC hg hG
  have hfun : (fun ω => T ω * ((k * m + T ω) / (N ω + k)))
      = fun ω => ∑ t, f t ω * g t ω := by
    funext ω
    simp only [Fin.sum_univ_two, f, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [(hq ω).ne']
  rw [hfun]
  refine key.trans (ae_of_all _ fun ω => ?_)
  simp only [Fin.sum_univ_two, f, G, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hσk : σ2 = k * τ2 := by rw [hk]; field_simp
  rw [hσk]; field_simp [(hq ω).ne']; ring

/-- The regressors of the pricing span `{1, T, Ŝ, NŜ, ZŜ}`: an intercept, the total claims, and
the severity predictor times `1`, the count `N` and a second count statistic `Z` (e.g. the
claim-free policies). -/
def spanReg (T Sh N Z : Ω → ℝ) : Fin 5 → Ω → ℝ :=
  ![fun _ => 1, T, Sh, fun ω => N ω * Sh ω, fun ω => Z ω * Sh ω]

/-- **Credibility on a span that contains both pricers never loses to either** (Finding 72, S119).
The best linear predictor of `FS` in `{1, T, Ŝ, NŜ, ZŜ}` (weights `e` solving the normal
equations of the raw second moments) beats every blend `α·split + (1 - α)·totals` of the split
price `(a + b₁N + b₂Z)Ŝ`, frequency affine in `(N, Z)`, and the totals price `c₀ + c₁T`. No
conjugacy, no independence: only second moments (`Core.integral_sq_portLin_sub_le_of_normal`). -/
theorem span_le_blend {F S T Sh N Z : Ω → ℝ} {e : Fin 5 → ℝ} (hT : MemLp T 2 P)
    (hSh : MemLp Sh 2 P) (hNS : MemLp (fun ω => N ω * Sh ω) 2 P)
    (hZS : MemLp (fun ω => Z ω * Sh ω) 2 P) (hY : MemLp (fun ω => F ω * S ω) 2 P)
    (he : Core.gram (spanReg T Sh N Z) P *ᵥ e
      = Core.crossMom (spanReg T Sh N Z) (fun ω => F ω * S ω) P) (a b₁ b₂ c₀ c₁ α : ℝ) :
    ∫ ω, (Core.portLin (spanReg T Sh N Z) e ω - F ω * S ω) ^ 2 ∂P
      ≤ ∫ ω, (α * ((a + b₁ * N ω + b₂ * Z ω) * Sh ω) + (1 - α) * (c₀ + c₁ * T ω)
          - F ω * S ω) ^ 2 ∂P := by
  have hr : ∀ i, MemLp (spanReg T Sh N Z i) 2 P := by
    intro i
    fin_cases i
    exacts [memLp_const 1, hT, hSh, hNS, hZS]
  have key := Core.integral_sq_portLin_sub_le_of_normal hr hY he
    ![(1 - α) * c₀, (1 - α) * c₁, α * a, α * b₁, α * b₂]
  have hd : ∀ ω, Core.portLin (spanReg T Sh N Z)
      ![(1 - α) * c₀, (1 - α) * c₁, α * a, α * b₁, α * b₂] ω
      = α * ((a + b₁ * N ω + b₂ * Z ω) * Sh ω) + (1 - α) * (c₀ + c₁ * T ω) := fun ω => by
    simp only [Core.portLin, spanReg, Fin.sum_univ_five]
    simp
    ring
  simpa only [hd] using key

/-- **…in particular it beats the split price and the totals price** (the blend with `α = 1`
and `α = 0`). With a frequency affine in `(N, Z)` the split price can lose to the totals (S118,
zero-inflated Poisson); the span never loses to either. -/
theorem span_le_split_and_totals {F S T Sh N Z : Ω → ℝ} {e : Fin 5 → ℝ} (hT : MemLp T 2 P)
    (hSh : MemLp Sh 2 P) (hNS : MemLp (fun ω => N ω * Sh ω) 2 P)
    (hZS : MemLp (fun ω => Z ω * Sh ω) 2 P) (hY : MemLp (fun ω => F ω * S ω) 2 P)
    (he : Core.gram (spanReg T Sh N Z) P *ᵥ e
      = Core.crossMom (spanReg T Sh N Z) (fun ω => F ω * S ω) P) (a b₁ b₂ c₀ c₁ : ℝ) :
    ∫ ω, (Core.portLin (spanReg T Sh N Z) e ω - F ω * S ω) ^ 2 ∂P
        ≤ ∫ ω, ((a + b₁ * N ω + b₂ * Z ω) * Sh ω - F ω * S ω) ^ 2 ∂P ∧
      ∫ ω, (Core.portLin (spanReg T Sh N Z) e ω - F ω * S ω) ^ 2 ∂P
        ≤ ∫ ω, (c₀ + c₁ * T ω - F ω * S ω) ^ 2 ∂P := by
  constructor
  · simpa using span_le_blend hT hSh hNS hZS hY he a b₁ b₂ c₀ c₁ 1
  · simpa using span_le_blend hT hSh hNS hZS hY he a b₁ b₂ c₀ c₁ 0


/-- **The Bühlmann–Straub severity is conditionally unbiased**: given the counts,
`E[Ŝ | n] = m_Y`, with `Ŝ = (k m_Y + T)/(N + k)`, `k = σ²/τ_Y²`. Only `E[T | n] = N m_Y` enters: the
entry `E[Ŝ]` of the span pricer's moment matrix `M(N)` (Finding 72). -/
theorem condExp_bsSev (hn : n ≤ mΩ) {T N : Ω → ℝ} {m σ2 τ2 : ℝ} (hσ : 0 < σ2) (hτ : 0 < τ2)
    (hN : StronglyMeasurable[n] N) (hN0 : ∀ ω, 0 ≤ N ω) (hT : MemLp T 2 P)
    (h₁ : P[T | n] =ᵐ[P] fun ω => N ω * m) :
    P[fun ω => (σ2 / τ2 * m + T ω) / (N ω + σ2 / τ2) | n] =ᵐ[P] fun _ => m := by
  set k := σ2 / τ2 with hk
  have hk0 : 0 < k := div_pos hσ hτ
  have hq : ∀ ω, 0 < N ω + k := fun ω => by linarith [hN0 ω]
  have hcb : ∀ ω, |(N ω + k)⁻¹| ≤ k⁻¹ := fun ω => by
    rw [abs_of_pos (inv_pos.2 (hq ω))]
    exact inv_anti₀ hk0 (by linarith [hN0 ω])
  have hc : StronglyMeasurable[n] (fun ω => (N ω + k)⁻¹) :=
    ((hN.measurable.add_const k).inv).stronglyMeasurable
  let f : Fin 2 → Ω → ℝ := ![fun ω => k * m * (N ω + k)⁻¹, fun ω => (N ω + k)⁻¹]
  let g : Fin 2 → Ω → ℝ := ![fun _ => 1, T]
  let G : Fin 2 → Ω → ℝ := ![fun _ => 1, fun ω => N ω * m]
  have hf : ∀ t, StronglyMeasurable[n] (f t) := by
    intro t; fin_cases t
    exacts [stronglyMeasurable_const.mul hc, hc]
  have hfC : ∀ t ω, |f t ω| ≤ (|k * m| + 1) * k⁻¹ := by
    intro t ω; fin_cases t
    · simp only [f, Fin.zero_eta, Matrix.cons_val_zero]
      rw [abs_mul]
      calc |k * m| * |(N ω + k)⁻¹| ≤ |k * m| * k⁻¹ :=
            mul_le_mul_of_nonneg_left (hcb ω) (abs_nonneg _)
        _ ≤ (|k * m| + 1) * k⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hk0.le)
    · simp only [f, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (hcb ω).trans (le_mul_of_one_le_left (inv_nonneg.2 hk0.le)
        (by linarith [abs_nonneg (k * m)]))
  have hg : ∀ t, Integrable (g t) P := by
    intro t; fin_cases t
    exacts [integrable_const _, hT.integrable one_le_two]
  have hG : ∀ t, P[g t | n] =ᵐ[P] G t := by
    intro t; fin_cases t
    · exact condExp_const hn 1 |>.eventuallyEq
    · exact h₁
  have key := condExp_sum_mul hn hf hfC hg hG
  have hfun : (fun ω => (k * m + T ω) / (N ω + k)) = fun ω => ∑ t, f t ω * g t ω := by
    funext ω
    simp only [Fin.sum_univ_two, f, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [(hq ω).ne']
  rw [hfun]
  refine key.trans (ae_of_all _ fun ω => ?_)
  simp only [Fin.sum_univ_two, f, G, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(hq ω).ne']; ring

/-- **The Bühlmann–Straub severity's second moment**: given the counts,
`E[Ŝ² | n] = m_Y² + τ_Y² N/(N + k) = a(N)`, with `Ŝ = (k m_Y + T)/(N + k)`, `k = σ²/τ_Y²`. Same two
conditional moments of `T` as `condExp_mul_bsSev`; the entry `E[Ŝ²]` of the span pricer's moment
matrix `M(N)`, equal to `E[Ŝψ]` (Finding 72). -/
theorem condExp_sq_bsSev (hn : n ≤ mΩ) {T N : Ω → ℝ} {m σ2 τ2 : ℝ} (hσ : 0 < σ2) (hτ : 0 < τ2)
    (hN : StronglyMeasurable[n] N) (hN0 : ∀ ω, 0 ≤ N ω) (hT : MemLp T 2 P)
    (h₁ : P[T | n] =ᵐ[P] fun ω => N ω * m)
    (h₂ : P[fun ω => T ω ^ 2 | n] =ᵐ[P] fun ω => N ω * σ2 + N ω ^ 2 * (m ^ 2 + τ2)) :
    P[fun ω => ((σ2 / τ2 * m + T ω) / (N ω + σ2 / τ2)) ^ 2 | n]
      =ᵐ[P] fun ω => m ^ 2 + τ2 * (N ω / (N ω + σ2 / τ2)) := by
  set k := σ2 / τ2 with hk
  have hk0 : 0 < k := div_pos hσ hτ
  have hq : ∀ ω, 0 < N ω + k := fun ω => by linarith [hN0 ω]
  have hcb : ∀ ω, |((N ω + k) ^ 2)⁻¹| ≤ (k ^ 2)⁻¹ := fun ω => by
    rw [abs_of_pos (inv_pos.2 (pow_pos (hq ω) 2))]
    exact inv_anti₀ (pow_pos hk0 2) (pow_le_pow_left₀ hk0.le (by linarith [hN0 ω]) 2)
  have hc : StronglyMeasurable[n] (fun ω => ((N ω + k) ^ 2)⁻¹) :=
    (((hN.measurable.add_const k).pow_const 2).inv).stronglyMeasurable
  let f : Fin 3 → Ω → ℝ := ![fun ω => (k * m) ^ 2 * ((N ω + k) ^ 2)⁻¹,
    fun ω => 2 * (k * m) * ((N ω + k) ^ 2)⁻¹, fun ω => ((N ω + k) ^ 2)⁻¹]
  let g : Fin 3 → Ω → ℝ := ![fun _ => 1, T, fun ω => T ω ^ 2]
  let G : Fin 3 → Ω → ℝ := ![fun _ => 1, fun ω => N ω * m,
    fun ω => N ω * σ2 + N ω ^ 2 * (m ^ 2 + τ2)]
  have hf : ∀ t, StronglyMeasurable[n] (f t) := by
    intro t; fin_cases t
    exacts [stronglyMeasurable_const.mul hc, stronglyMeasurable_const.mul hc, hc]
  have hfC : ∀ t ω, |f t ω| ≤ ((k * m) ^ 2 + 2 * |k * m| + 1) * (k ^ 2)⁻¹ := by
    intro t ω
    have h0 : 0 ≤ (k ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg k)
    have hb := hcb ω
    have ha := abs_nonneg (k * m)
    fin_cases t
    · simp only [f, Fin.zero_eta, Matrix.cons_val_zero]
      rw [abs_mul, abs_of_nonneg (sq_nonneg (k * m))]
      calc (k * m) ^ 2 * |((N ω + k) ^ 2)⁻¹| ≤ (k * m) ^ 2 * (k ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h0
    · simp only [f, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [abs_mul, abs_mul, abs_two]
      calc 2 * |k * m| * |((N ω + k) ^ 2)⁻¹| ≤ 2 * |k * m| * (k ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (k * m)]) h0
    · simp only [f, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
      exact hb.trans (le_mul_of_one_le_left h0 (by nlinarith [sq_nonneg (k * m)]))
  have hg : ∀ t, Integrable (g t) P := by
    intro t; fin_cases t
    exacts [integrable_const _, hT.integrable one_le_two, hT.integrable_sq]
  have hG : ∀ t, P[g t | n] =ᵐ[P] G t := by
    intro t; fin_cases t
    · exact condExp_const hn 1 |>.eventuallyEq
    · exact h₁
    · exact h₂
  have key := condExp_sum_mul hn hf hfC hg hG
  have hfun : (fun ω => ((k * m + T ω) / (N ω + k)) ^ 2) = fun ω => ∑ t, f t ω * g t ω := by
    funext ω
    simp only [Fin.sum_univ_three, f, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [(hq ω).ne']
    ring
  rw [hfun]
  refine key.trans (ae_of_all _ fun ω => ?_)
  simp only [Fin.sum_univ_three, f, G, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hσk : σ2 = k * τ2 := by rw [hk]; field_simp
  rw [hσk]; field_simp [(hq ω).ne']; ring

/-- **The Bühlmann–Straub severity against the true severity level**: given the counts,
`E[Ŝ ψ | n] = m_Y² + τ_Y² N/(N + k) = a(N)`, with `Ŝ = (k m_Y + T)/(N + k)`, `k = σ²/τ_Y²`. Here `ψ`
is the (latent) severity level with `E[ψ | n] = m_Y` and `E[T ψ | n] = N(m_Y² + τ_Y²)`; the entry
`E[Ŝψ]` of the span pricer's moment matrix `M(N)`, equal to `E[Ŝ²]` (`condExp_sq_bsSev`, Finding 72).
The other `ψ` entry, `E[Tψ | n] = N(m_Y² + τ_Y²)`, is the hypothesis `h₄`. -/
theorem condExp_mul_psi_bsSev (hn : n ≤ mΩ) {T N ψ : Ω → ℝ} {m σ2 τ2 : ℝ} (hσ : 0 < σ2)
    (hτ : 0 < τ2) (hN : StronglyMeasurable[n] N) (hN0 : ∀ ω, 0 ≤ N ω)
    (hψ : Integrable ψ P) (hTψ : Integrable (fun ω => T ω * ψ ω) P)
    (h₃ : P[ψ | n] =ᵐ[P] fun _ => m)
    (h₄ : P[fun ω => T ω * ψ ω | n] =ᵐ[P] fun ω => N ω * (m ^ 2 + τ2)) :
    P[fun ω => ((σ2 / τ2 * m + T ω) / (N ω + σ2 / τ2)) * ψ ω | n]
      =ᵐ[P] fun ω => m ^ 2 + τ2 * (N ω / (N ω + σ2 / τ2)) := by
  set k := σ2 / τ2 with hk
  have hk0 : 0 < k := div_pos hσ hτ
  have hq : ∀ ω, 0 < N ω + k := fun ω => by linarith [hN0 ω]
  have hcb : ∀ ω, |(N ω + k)⁻¹| ≤ k⁻¹ := fun ω => by
    rw [abs_of_pos (inv_pos.2 (hq ω))]
    exact inv_anti₀ hk0 (by linarith [hN0 ω])
  have hc : StronglyMeasurable[n] (fun ω => (N ω + k)⁻¹) :=
    ((hN.measurable.add_const k).inv).stronglyMeasurable
  let f : Fin 2 → Ω → ℝ := ![fun ω => k * m * (N ω + k)⁻¹, fun ω => (N ω + k)⁻¹]
  let g : Fin 2 → Ω → ℝ := ![ψ, fun ω => T ω * ψ ω]
  let G : Fin 2 → Ω → ℝ := ![fun _ => m, fun ω => N ω * (m ^ 2 + τ2)]
  have hf : ∀ t, StronglyMeasurable[n] (f t) := by
    intro t; fin_cases t
    exacts [stronglyMeasurable_const.mul hc, hc]
  have hfC : ∀ t ω, |f t ω| ≤ (|k * m| + 1) * k⁻¹ := by
    intro t ω; fin_cases t
    · simp only [f, Fin.zero_eta, Matrix.cons_val_zero]
      rw [abs_mul]
      calc |k * m| * |(N ω + k)⁻¹| ≤ |k * m| * k⁻¹ :=
            mul_le_mul_of_nonneg_left (hcb ω) (abs_nonneg _)
        _ ≤ (|k * m| + 1) * k⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hk0.le)
    · simp only [f, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (hcb ω).trans (le_mul_of_one_le_left (inv_nonneg.2 hk0.le)
        (by linarith [abs_nonneg (k * m)]))
  have hg : ∀ t, Integrable (g t) P := by
    intro t; fin_cases t
    exacts [hψ, hTψ]
  have hG : ∀ t, P[g t | n] =ᵐ[P] G t := by
    intro t; fin_cases t
    · exact h₃
    · exact h₄
  have key := condExp_sum_mul hn hf hfC hg hG
  have hfun : (fun ω => ((k * m + T ω) / (N ω + k)) * ψ ω) = fun ω => ∑ t, f t ω * g t ω := by
    funext ω
    simp only [Fin.sum_univ_two, f, g, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [(hq ω).ne']
  rw [hfun]
  refine key.trans (ae_of_all _ fun ω => ?_)
  simp only [Fin.sum_univ_two, f, G, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(hq ω).ne']; ring

section CountAtoms

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'}

/-- **Conditional expectation given a count, from its atoms.** For a count `N : Ω → ℕ` and an
integrable `φ`, if `E[φ; N = k] = g(k) · P(N = k)` for every `k`, then `E[φ | N] = g(N)` almost
surely. Distribution-free: `σ(N)` is generated by the countably many atoms `{N = k}`, a
`σ(N)`-measurable function is constant on each, and almost every `ω` lies in an atom of positive
probability. The family-free step behind the conjugate posterior means of the distribution layer
(`FreqSevPoissonGamma`, `FreqSevConjugatePriors`). -/
theorem condExp_comap_nat_eq_of_setIntegral [IsFiniteMeasure Q] {N : Ω' → ℕ} {φ : Ω' → ℝ}
    (g : ℕ → ℝ) (hN : Measurable N) (hf : Integrable φ Q)
    (hk : ∀ k : ℕ, ∫ ω in {ω | N ω = k}, φ ω ∂Q = g k * Q.real {ω | N ω = k}) :
    Q[φ | MeasurableSpace.comap N ⊤] =ᵐ[Q] fun ω => g (N ω) := by
  have hm : MeasurableSpace.comap N ⊤ ≤ mΩ' := by
    rintro s ⟨A, -, rfl⟩
    exact hN (Set.to_countable A).measurableSet
  set h := Q[φ | MeasurableSpace.comap N ⊤] with hh_def
  have hhm : StronglyMeasurable[MeasurableSpace.comap N ⊤] h := stronglyMeasurable_condExp
  -- `h` is constant on each atom `{N = k}`
  have hconst : ∀ {ω₀ ω : Ω'}, N ω = N ω₀ → h ω = h ω₀ := by
    intro ω₀ ω hω
    obtain ⟨A, -, hA⟩ := hhm.measurable (measurableSet_singleton (h ω₀))
    have h₀ : ω₀ ∈ N ⁻¹' A := by rw [hA]; rfl
    have h₁ : ω ∈ N ⁻¹' A := by simpa [Set.mem_preimage, hω] using h₀
    rw [hA] at h₁
    exact h₁
  -- almost every `ω` lies in an atom of positive probability
  have hpos : ∀ᵐ ω ∂Q, Q {ω' | N ω' = N ω} ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    refine measure_mono_null (t := ⋃ k : {k : ℕ // Q {ω' | N ω' = k} = 0}, {ω | N ω = k.1})
      ?_ (measure_iUnion_null fun k => k.2)
    intro ω hω
    simp only [Set.mem_iUnion]
    exact ⟨⟨N ω, hω⟩, rfl⟩
  filter_upwards [hpos] with ω₀ hω₀
  set s := {ω | N ω = N ω₀}
  have hsP : 0 < Q.real s := ENNReal.toReal_pos hω₀ (measure_ne_top Q s)
  have hL : ∫ ω in s, h ω ∂Q = Q.real s * h ω₀ := by
    rw [setIntegral_congr_fun (s := s) (hN (measurableSet_singleton (N ω₀))) (g := fun _ => h ω₀)
      fun ω hω => hconst hω, setIntegral_const, smul_eq_mul]
  have hR : ∫ ω in s, h ω ∂Q = ∫ ω in s, φ ω ∂Q :=
    setIntegral_condExp hm hf ⟨{N ω₀}, trivial, rfl⟩
  rw [hL, hk (N ω₀)] at hR
  exact mul_left_cancel₀ hsP.ne' (hR.trans (mul_comm _ _))

end CountAtoms

end FreqSev
end Credibility
