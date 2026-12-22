import Credibility.Moments.BlupMoments
/-!
# Random weights that do not see the data they multiply (extension, distribution-free)

A rule `S + Cᵀy` for a target `θ`: the weights `C` and the rest `S` are random (fitted), but jointly
independent of the data `y` they multiply and of `θ`. Nothing is asked about how `S` and `C` depend
on each other. Then, for every distribution (`integral_sq_add_lin_sub`),

`E(S + Cᵀy - θ)² = E S² + E[predMse(C)] + 2(Σᵢ E[S Cᵢ]E yᵢ - E S E θ)`,

the error for fixed weights averaged over `C`, with the raw second moments of `(y, θ)`. The last
term vanishes when `y` and `θ` are centred. So a comparison proved for every fixed `C` carries over
to such random `C`. `integral_sq_add_mul_sub` is the case of one data value.

What to put into `S` and `C` is the whole question when the factor is fitted on the same portfolio:
`Price/SafeFitFitted`.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P]
  {y C : n → Ω → ℝ} {S θ : Ω → ℝ}

/-- **Weights independent of the data, exactly.** `(S, C)` jointly independent of `(θ, y)`, all
square integrable. -/
theorem integral_sq_add_lin_sub (hy : ∀ i, MemLp (y i) 2 P) (hθ : MemLp θ 2 P)
    (hC : ∀ i, MemLp (C i) 2 P) (hS : MemLp S 2 P)
    (hind : IndepFun (fun ω => (S ω, fun i => C i ω)) (fun ω => (θ ω, fun i => y i ω)) P) :
    P[fun ω => (S ω + ∑ i, C i ω * y i ω - θ ω) ^ 2]
      = P[fun ω => S ω ^ 2]
        + P[fun ω => predMse (gram y P) (crossMom y θ P) P[fun ω => θ ω ^ 2] fun i => C i ω]
        + 2 * (∑ i, P[fun ω => S ω * C i ω] * P[y i] - P[S] * P[θ]) := by
  have isub : ∀ {f g : Ω → ℝ}, Integrable f P → Integrable g P →
      Integrable (fun ω => f ω - g ω) P := fun h h' => h.sub h'
  -- a function of `(S, C)` times a function of `(θ, y)`
  have key : ∀ (f : ℝ × (n → ℝ) → ℝ) (g : ℝ × (n → ℝ) → ℝ), Measurable f → Measurable g →
      Integrable (fun ω => f (S ω, fun i => C i ω)) P →
      Integrable (fun ω => g (θ ω, fun i => y i ω)) P →
      Integrable (fun ω => f (S ω, fun i => C i ω) * g (θ ω, fun i => y i ω)) P ∧
        ∫ ω, f (S ω, fun i => C i ω) * g (θ ω, fun i => y i ω) ∂P
          = (∫ ω, f (S ω, fun i => C i ω) ∂P) * ∫ ω, g (θ ω, fun i => y i ω) ∂P :=
    fun f g hf hg h1 h2 =>
      ⟨(hind.comp hf hg).integrable_mul h1 h2, (hind.comp hf hg).integral_fun_mul_eq_mul_integral
        h1.aestronglyMeasurable h2.aestronglyMeasurable⟩
  have iS := hS.integrable one_le_two
  have iθ := hθ.integrable one_le_two
  have iC := fun i => (hC i).integrable one_le_two
  have iy := fun i => (hy i).integrable one_le_two
  have k1 := fun i j => key (fun p => p.2 i * p.2 j) (fun p => p.2 i * p.2 j) (by fun_prop)
    (by fun_prop) ((hC i).integrable_mul (hC j)) ((hy i).integrable_mul (hy j))
  have k2 := fun i => key (fun p => p.2 i) (fun p => p.2 i * p.1) (by fun_prop) (by fun_prop) (iC i)
    ((hy i).integrable_mul hθ)
  have k3 := fun i => key (fun p => p.1 * p.2 i) (fun p => p.2 i) (by fun_prop) (by fun_prop)
    (hS.integrable_mul (hC i)) (iy i)
  have k4 := key (fun p => p.1) (fun p => p.1) (by fun_prop) (by fun_prop) iS iθ
  simp only at k1 k2 k3 k4
  have i1 := integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => (k1 i j).1
  have i2 := integrable_finsetSum univ fun i _ => (k2 i).1
  have i3 := integrable_finsetSum univ fun i _ => (k3 i).1
  have e : (fun ω => (S ω + ∑ i, C i ω * y i ω - θ ω) ^ 2) = fun ω =>
      S ω ^ 2 + (∑ i, ∑ j, C i ω * C j ω * (y i ω * y j ω) - 2 * ∑ i, C i ω * (y i ω * θ ω)
        + θ ω ^ 2) + 2 * (∑ i, S ω * C i ω * y i ω - S ω * θ ω) := funext fun ω => by
    have h1 : ∑ i, ∑ j, C i ω * C j ω * (y i ω * y j ω) = (∑ i, C i ω * y i ω) ^ 2 := by
      rw [sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, C i ω * (y i ω * θ ω) = (∑ i, C i ω * y i ω) * θ ω := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    have h3 : ∑ i, S ω * C i ω * y i ω = S ω * ∑ i, C i ω * y i ω := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h1, h2, h3]; ring
  have i4 := (isub i1 (i2.const_mul 2)).fun_add hθ.integrable_sq
  have hq : P[fun ω => predMse (gram y P) (crossMom y θ P) P[fun ω => θ ω ^ 2] fun i => C i ω]
      = ∑ i, ∑ j, P[fun ω => C i ω * C j ω] * P[fun ω => y i ω * y j ω]
        - 2 * ∑ i, P[C i] * P[fun ω => y i ω * θ ω] + P[fun ω => θ ω ^ 2] := by
    have j0 : ∀ i j, Integrable (fun ω => C i ω * C j ω * P[fun ω => y i ω * y j ω]) P :=
      fun i j => ((hC i).integrable_mul (hC j)).mul_const _
    have j1 := integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => j0 i j
    have j2 := integrable_finsetSum univ fun i _ => (iC i).mul_const P[fun ω => y i ω * θ ω]
    have e' : (fun ω => predMse (gram y P) (crossMom y θ P) P[fun ω => θ ω ^ 2] fun i => C i ω)
        = fun ω => ∑ i, ∑ j, C i ω * C j ω * P[fun ω => y i ω * y j ω]
          - 2 * ∑ i, C i ω * P[fun ω => y i ω * θ ω] + P[fun ω => θ ω ^ 2] := funext fun ω => by
      simp only [predMse, dotProduct, mulVec, gram, crossMom, mul_sum]
      congr 2
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e', integral_add (isub j1 (j2.const_mul 2)) (integrable_const _),
      integral_sub j1 (j2.const_mul 2), integral_const_mul, integral_const,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => j0 i j,
      integral_finsetSum _ fun i _ => (iC i).mul_const _]
    simp only [integral_mul_const, probReal_univ, one_smul]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => j0 i j]
    simp only [integral_mul_const]
  rw [e, integral_add (hS.integrable_sq.fun_add i4) ((isub i3 k4.1).const_mul 2),
    integral_add hS.integrable_sq i4, integral_add (isub i1 (i2.const_mul 2)) hθ.integrable_sq,
    integral_sub i1 (i2.const_mul 2), integral_const_mul, integral_const_mul,
    integral_sub i3 k4.1, integral_finsetSum _ fun i _ => (k2 i).1,
    integral_finsetSum _ fun i _ => (k3 i).1,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (k1 i j).1, hq, k4.2]
  simp only [fun i => integral_finsetSum univ fun j _ => (k1 i j).1, (k1 _ _).2, (k2 _).2,
    (k3 _).2]

/-- **One data value** `Y` with a random factor `c`: `(S, c)` independent of `(θ, Y)`, and either
nothing else in the rule (`S = 0`) or `Y`, `θ` centred. -/
theorem integral_sq_add_mul_sub {Y c : Ω → ℝ} (hY : MemLp Y 2 P) (hθ : MemLp θ 2 P)
    (hc : MemLp c 2 P) (hS : MemLp S 2 P)
    (hind : IndepFun (fun ω => (S ω, c ω)) (fun ω => (θ ω, Y ω)) P)
    (h0 : S = 0 ∨ P[Y] = 0 ∧ P[θ] = 0) :
    P[fun ω => (S ω + c ω * Y ω - θ ω) ^ 2]
      = P[fun ω => S ω ^ 2] + (P[fun ω => Y ω ^ 2] * P[fun ω => c ω ^ 2]
        - 2 * P[fun ω => Y ω * θ ω] * P[c] + P[fun ω => θ ω ^ 2]) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.1, fun _ : Unit => p.2) := by fun_prop
  have h := integral_sq_add_lin_sub (n := Unit) (y := fun _ => Y) (C := fun _ => c)
    (fun _ => hY) hθ (fun _ => hc) hS (hind.comp hm hm)
  have hz : P[fun ω => S ω * c ω] * P[Y] - P[S] * P[θ] = 0 := by
    rcases h0 with rfl | ⟨h1, h2⟩
    · simp
    · rw [h1, h2]; ring
  simp only [univ_unique, sum_singleton, hz, mul_zero, add_zero] at h
  rw [h]
  congr 1
  have e : (fun ω => predMse (gram (fun _ : Unit => Y) P) (crossMom (fun _ : Unit => Y) θ P)
      P[fun ω => θ ω ^ 2] fun _ => c ω)
      = fun ω => P[fun ω => Y ω ^ 2] * c ω ^ 2 - 2 * P[fun ω => Y ω * θ ω] * c ω
        + P[fun ω => θ ω ^ 2] := funext fun ω => by
    simp [predMse, dotProduct, mulVec, gram, crossMom, ← sq]; ring
  have isub : ∀ {f g : Ω → ℝ}, Integrable f P → Integrable g P →
      Integrable (fun ω => f ω - g ω) P := fun h h' => h.sub h'
  have ic := hc.integrable one_le_two
  rw [e, integral_add (isub (hc.integrable_sq.const_mul _) (ic.const_mul _)) (integrable_const _),
    integral_sub (hc.integrable_sq.const_mul _) (ic.const_mul _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- **The blend with a random factor**: `c` independent of the cohort's estimate `X`, the reference
`R` (a tariff, any average) and the target `T` jointly:
`E(cX + (1 - c)R - T)² = a E c² - 2t E c + E(R - T)²`, `a = E(X - R)²`, `t = E(X - R)(T - R)`. -/
theorem integral_sq_blend_sub_of_indep {X R T c : Ω → ℝ} (hX : MemLp X 2 P) (hR : MemLp R 2 P)
    (hT : MemLp T 2 P) (hc : MemLp c 2 P) (hind : IndepFun c (fun ω => (X ω, R ω, T ω)) P) :
    P[fun ω => (c ω * X ω + (1 - c ω) * R ω - T ω) ^ 2]
      = P[fun ω => (X ω - R ω) ^ 2] * P[fun ω => c ω ^ 2]
        - 2 * P[fun ω => (X ω - R ω) * (T ω - R ω)] * P[c] + P[fun ω => (R ω - T ω) ^ 2] := by
  have h := integral_sq_add_mul_sub (S := 0) (hX.sub hR) (hT.sub hR) hc MemLp.zero
    (hind.comp (φ := fun x : ℝ => ((0 : ℝ), x))
      (ψ := fun p : ℝ × ℝ × ℝ => (p.2.2 - p.2.1, p.1 - p.2.1)) (by fun_prop) (by fun_prop))
    (Or.inl rfl)
  simp only [Pi.zero_apply, Pi.sub_apply, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero] at h
  rw [show (fun ω => (c ω * X ω + (1 - c ω) * R ω - T ω) ^ 2)
      = fun ω => (c ω * (X ω - R ω) - (T ω - R ω)) ^ 2 from funext fun ω => by ring, h]
  simp only [fun ω => show (R ω - T ω) ^ 2 = (T ω - R ω) ^ 2 by ring]

end Core
end Credibility
