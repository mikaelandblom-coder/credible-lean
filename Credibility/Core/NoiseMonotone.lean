import Credibility.Core.Blup
/-!
# More noise, less reliance on the noisy data: for the best rule of any class (Finding 154) [B]

The error of a rule `d` with noise level `s` is `f d + s · g d`: `f` the error from levels, years, the
average, `g d` its sensitivity to the noise (`dᵀVd`). Take any class of rules (all linear rules, blends,
one-parameter memory weights) and a best rule of the class at two noise levels `s₁ < s₂`.

* `le_of_isMinOn_of_lt`: the best rule at the higher noise is not more sensitive to noise.
* `param_le_of_isMinOn_of_lt`: so a parameter in which the sensitivity strictly falls does not fall
  when the noise rises. Example, by hand and not in Lean: the memory `λ` of weights proportional to
  *volume times* `λ^age` that sum to one; then the noisier of two cohorts with the same level process and
  the same year profile wants at least as long a memory. It fails for plain weights `λ^age` when the noise
  differs by year: noise `s` (recent) and `9s` (old), independent year effects of variance one, best
  `λ = (1 + s)/(1 + 9s)`.
* `predMse_smul_noise`: the BLUP's error has this form for `K = L + sV`.
-/

open Matrix

namespace Credibility
namespace Core

/-- **Exchange argument**: `d₁` best at noise `s₁`, `d₂` best at noise `s₂ > s₁`, both in `D`. Then
`g d₂ ≤ g d₁` (and `f d₁ ≤ f d₂` if `s₁ ≥ 0`). -/
theorem le_of_isMinOn_of_lt {ι : Type*} {D : Set ι} {f g : ι → ℝ} {s₁ s₂ : ℝ} (hs : s₁ < s₂)
    {d₁ d₂ : ι} (h₁ : d₁ ∈ D) (h₂ : d₂ ∈ D) (m₁ : IsMinOn (fun d => f d + s₁ * g d) D d₁)
    (m₂ : IsMinOn (fun d => f d + s₂ * g d) D d₂) :
    g d₂ ≤ g d₁ ∧ (0 ≤ s₁ → f d₁ ≤ f d₂) := by
  have a : f d₁ + s₁ * g d₁ ≤ f d₂ + s₁ * g d₂ := m₁ h₂
  have b : f d₂ + s₂ * g d₂ ≤ f d₁ + s₂ * g d₁ := m₂ h₁
  have hg : g d₂ ≤ g d₁ := by nlinarith
  exact ⟨hg, fun h0 => by nlinarith [mul_le_mul_of_nonneg_left hg h0]⟩

/-- **A parameter that lowers the noise sensitivity does not fall when the noise rises.** -/
theorem param_le_of_isMinOn_of_lt {D : Set ℝ} {f g : ℝ → ℝ} (hg : StrictAntiOn g D) {s₁ s₂ : ℝ}
    (hs : s₁ < s₂) {a₁ a₂ : ℝ} (h₁ : a₁ ∈ D) (h₂ : a₂ ∈ D)
    (m₁ : IsMinOn (fun a => f a + s₁ * g a) D a₁) (m₂ : IsMinOn (fun a => f a + s₂ * g a) D a₂) :
    a₁ ≤ a₂ := by
  by_contra h
  exact absurd (le_of_isMinOn_of_lt hs h₁ h₂ m₁ m₂).1 (not_le.2 (hg h₂ h₁ (not_le.1 h)))

/-- The error of fixed weights is linear in the noise level: `K = L + sV`. -/
theorem predMse_smul_noise {n : Type*} [Fintype n] (L V : Matrix n n ℝ) (ℓ : n → ℝ) (v s : ℝ)
    (d : n → ℝ) : predMse (L + s • V) ℓ v d = predMse L ℓ v d + s * (d ⬝ᵥ (V *ᵥ d)) := by
  simp only [predMse, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

end Core
end Credibility
