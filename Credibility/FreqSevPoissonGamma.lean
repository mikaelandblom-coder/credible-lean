import Credibility.FreqSevMse

/-!
# Split frequency × severity beats Bühlmann–Straub on the totals, under Poisson–gamma frequency

Distribution layer (Finding 72). One cohort with exposure `W`, claim rate `φ`, mean severity `ψ`,
claim count `N` and total claims `T = Σₖ≤N Yₖ`. Two pricers of the pure premium `φψ`:

* **split**: `φ̂ψ̂`, Bühlmann–Straub frequency `φ̂ = λ̄ + z_F(N/W - λ̄)` times Bühlmann–Straub severity
  `ψ̂ = m_Y + z_Y(N)(T/N - m_Y)`, with `z_Y(N) = Nτ_Y²/(Nτ_Y² + σ²)`;
* **totals**: Bühlmann–Straub on `T/W`, an affine function `c₀ + c₁T`.

Both are of the form `f(N) + g(N)·T` (weights known to the counts). The split pricer is the best
predictor in that whole class (`integral_sq_sub_eq_add_of_condMean`), hence never worse than the
totals pricer (`integral_sq_mul_sub_mul_le_affine`), and the gap is exactly `E(φ̂ψ̂ - c₀ - c₁T)²`.

**What is assumed, and where Poisson–gamma enters.** Given the counts `σ(N)` (the σ-algebra `n`):
* the severity predictor's normal equations, `E[ψ̂ - ψ | n] = 0`, `E[T(ψ̂ - ψ) | n] = 0`: the
  Bühlmann–Straub severity with `N` claims is the best affine predictor in `T` given `N`, true
  for any severity with these second moments (claims independent of the frequency side);
* `E[ψ(φ - φ̂) | n] = 0`, `E[Tψ(φ - φ̂) | n] = 0`: these hold when `φ̂ = E[φ | N]` and `φ` is
  conditionally independent of the severity side `(ψ, Y)` given `N`. The second is the
  compound model's; the first, **`φ̂ = E[φ | N]`, is where Poisson–gamma enters**: for Poisson
  counts with a gamma prior the posterior mean `(α + N)/(β + W)` is affine in `N` and equals the
  Bühlmann–Straub frequency (Jewell 1974). The conjugacy itself is not formalized; it is the
  hypotheses `hF₁`, `hF₂`.

With another prior (e.g. two points) or overdispersed counts given `φ` (negative binomial), the
frequency credibility is not the posterior mean and the split pricer can lose (Finding 72).

**Equality.** `φ̂ψ̂ = (α + N)/(β + W) · (k m_Y + T)/(N + k)` with `k = σ²/τ_Y²`, which is
`(α m_Y + T)/(β + W)`, affine in `T`, when `k = α`, i.e. `CV(ψ) = CV(φ) · (σ/m_Y)`. Then it is
the totals pricer (Finding 72; not formalized).
-/

open MeasureTheory ProbabilityTheory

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
`integral_sq_sub_eq_add_of_condMean`: `E(F̂Ŝ - FS)² ≤ E(c₀ + c₁T - FS)²`. Under Poisson–gamma
frequency `F̂ = E[F | N]` gives `hF₁`, `hF₂` (module docstring). -/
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

end FreqSev
end Credibility
