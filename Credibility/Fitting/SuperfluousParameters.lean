import Credibility.Fitting.MinqueOptimal
/-!
# A truly zero covariance parameter never pays against the best smaller fit (Finding 148) [E, D]

A richer covariance model `K = Σₐ θₐVₐ + Σ_b θ_bV_b` (a correlation per pair, a variance per cohort, a
group level, a year effect) contains the smaller one, `θ_b = 0`. When the smaller model is true, what
does it cost to fit the richer one? To first order a fitted BLUP pays
`g₃ = Σₗₘ Gₗₘ Cov(θ̂ₗ, θ̂ₘ)`, `Gₗₘ = gₗᵀKgₘ`, for its fit (Kackar & Harville 1984).

`g3_submodel_le`: **for every target, design, volumes and every unbiased invariant quadratic fit of
the richer model, `g₃` is at least that of the best quadratic fit of the smaller model** (MINQUE at the
true `K`). So the best achievable first-order price cannot fall by adding a zero parameter. **A given fit
of the smaller model can still lose**: with unequal volumes, volume-weighted variance components for the
small model often cost more than MINQUE with a superfluous year effect (Finding 148). The proof pads the small fit with zeros for `θ_b`: it is then a competitor under the
smaller model, where Finding 111 applies.

Needed: fourth cumulants zero (normal-type noise); then the cross term is zero as well (Finding 109)
and `g₃` is the whole first-order price. That the true `K` lies in the span of the smaller patterns is
what makes the small fit unbiased; the inequality itself does not use it. Not covered: a biased, damped,
shrunken or truncated fit of the richer model, MINQUE at an estimated `K`, a smaller model that is *wrong* (then its bias
stands against this price), the higher orders, truncation, and heavy tails (Finding 111 (ii): no fit
is best for every target).
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {n q A B : Type*} [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Truly zero covariance parameters never pay against the best fit without them** (first order,
zero fourth cumulants). `V` lists the
patterns of the richer model, `Sum.inl` those of the true smaller one. `E` is any symmetric invariant
unbiased quadratic fit of the richer model (`⟨Eₗ, Vₘ⟩ = [l = m]`), `G` any positive semidefinite table
of sensitivities. -/
theorem g3_submodel_le {K : Matrix n n ℝ} (hK : K.PosDef) (X : Matrix n q ℝ)
    (hW : IsUnit (Xᵀ * K⁻¹ * X).det) (V : A ⊕ B → Matrix n n ℝ) (hVs : ∀ k, (V k)ᵀ = V k)
    (hH : IsUnit (hendersonMat (fun a => residK K X * V (Sum.inl a) * residK K X)
      fun a => V (Sum.inl a)).det)
    {E : A ⊕ B → Matrix n n ℝ} (hEs : ∀ l, (E l)ᵀ = E l) (hEX : ∀ l, E l * X = 0)
    (hEV : hendersonMat E V = 1) {G : Matrix (A ⊕ B) (A ⊕ B) ℝ} (hG : G.PosSemidef) :
    ∑ a, ∑ a', G (Sum.inl a) (Sum.inl a') * Cumulants.invQuadCov
        (hendersonEst (fun a => residK K X * V (Sum.inl a) * residK K X) fun a => V (Sum.inl a)) K
        (fun _ _ _ _ => 0) a a'
      ≤ ∑ l, ∑ m, G l m * Cumulants.invQuadCov E K (fun _ _ _ _ => 0) l m := by
  have hKs : Kᵀ = K := hK.isHermitian.eq
  have hRs := residK_transpose hKs X
  set Q : A → Matrix n n ℝ := fun a => residK K X * V (Sum.inl a) * residK K X with hQ
  set M₀ := hendersonEst Q fun a => V (Sum.inl a) with hM₀
  -- the small fit, padded with zeros, against the patterns of the small model
  set M : A ⊕ B → Matrix n n ℝ := Sum.elim M₀ 0 with hM
  set V' : A ⊕ B → Matrix n n ℝ := Sum.elim (fun a => V (Sum.inl a)) 0 with hV'
  have hM₀V := hendersonMat_hendersonEst hH
  have hMs₀ : ∀ a, (M₀ a)ᵀ = M₀ a := fun a => by
    simp only [hM₀, hendersonEst, recombine, hQ, Matrix.transpose_sum, Matrix.transpose_smul,
      Matrix.transpose_mul, hRs, hVs, Matrix.mul_assoc]
  have hMX₀ : ∀ a, M₀ a * X = 0 := fun a => by
    simp only [hM₀, hendersonEst, recombine, hQ, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.mul_assoc, residK_mul_X X hW, Matrix.mul_zero, smul_zero, Finset.sum_const_zero]
  have key := minque_g3_min hK X V' (E := E) (M := M) hEs hEX
    (by rintro (a | b); exacts [hMs₀ a, by simp [hM]])
    (by rintro (a | b); exacts [hMX₀ a, by simp [hM]])
    (Matrix.fromBlocks (hendersonMat Q fun a => V (Sum.inl a))⁻¹ 0 0 0)
    (by
      rintro (a | b)
      · simp [hM, hV', hM₀, hendersonEst, recombine, hQ]
      · simp [hM, hV'])
    (by
      ext l m
      rcases m with a | b
      · have h1 := congrFun (congrFun hEV l) (Sum.inl a)
        rcases l with a' | b'
        · have h2 := congrFun (congrFun hM₀V a') a
          simp only [hendersonMat, Matrix.of_apply, Matrix.one_apply, Sum.inl.injEq] at h1 h2
          simp only [hendersonMat, Matrix.of_apply, hM, hV', Sum.elim_inl]
          exact h1.trans h2.symm
        · simpa [hendersonMat, hM, hV', Matrix.one_apply] using h1
      · simp [hendersonMat, hV'])
    hG
  refine le_of_eq_of_le ?_ key
  simp [Fintype.sum_sum_type, hM, Cumulants.invQuadCov_gaussian]

end Core
end Credibility
