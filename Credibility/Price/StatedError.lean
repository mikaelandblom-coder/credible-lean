import Credibility.Price.PlugIn
/-!
# The error a fitted rate states about itself is too small on average (Finding 144) [E]

A fitted rate comes with a stated error: the mean squared error computed as if the estimated moments
`K̂`, `ℓ̂`, `v̂` were the true ones. The smallest error `min_d dᵀKd − 2dᵀℓ + v` is a minimum of
functions *linear* in the moments, hence concave in them. So, for every design, target and law:

* `integral_stated_le`: let the weights `d̂` do at least as well as the fixed weights `d` on the
  working moments: `d̂` minimises the working error over a *fixed* class that contains `d`, e.g. the BLUP,
  or the blend with fixed average weights and its best `z`. If the working moments do not overstate the
  error of `d` on average, the stated error is on average at most the true error of `d`. With `d` the
  best rule of the class: **the stated error is on average at most the error of the best rule**. Not
  covered: a blend whose average is refitted on `K̂` while the cohorts are correlated, since the class
  then moves with the data; there the claim is false (Finding 144, three cohorts).
* `integral_stated_add_shortfall`: with unbiased moments the shortfall of the BLUP's stated error is
  exactly `E (d̂ − d*)ᵀK̂(d̂ − d*)`.
* `integral_sq_plugIn_sub_stated`: the true error of the fitted rate minus its mean stated error is
  exactly `E B² + 2E[AB] + E (d̂ − d*)ᵀK̂(d̂ − d*)`, `A` the best rule's error and `B` what the fit adds
  (`Target.integral_sq_plugIn`): **the price of fitting counts twice**. Heuristically the last term is
  close to `E B²` when `d̂` hardly depends on the data it multiplies, and this is the `2g₃` of Prasad &
  Rao (1990); that step is not proved here. The identity uses no expansion and no distribution.
* `integral_stated_le_sq_plugIn`: hence the stated error is too small on average whenever the cross
  term `2E[AB]` is not below `−E B²`, e.g. when it vanishes: data and target jointly normal and a
  translation-invariant fit from the same data vector the rule uses (`PlugInNormal`, Finding 126).
* `integral_predMse_sub_stated`: for weights that do not depend on the data they multiply, the
  difference is `E (d̂ − d*)ᵀ(K + K̂)(d̂ − d*)`.

**Needed.** `integral_stated_le` needs moments that do not overstate `d`'s error on average, the others
*unbiased* moments and `K̂ ≻ 0` for almost every data set. An untruncated `τ̂²` is unbiased but can be
negative, and then `K̂ ≻ 0` can fail with unequal volumes. An estimated level variance truncated at zero
is overstated, and then the claim can fail: with no level differences at all (`τ² = 0`, known mean) the
best rule has error `0`, while the stated error is positive whenever `τ̂² > 0`. Second moments only.

**Prior art.** The inequality is known without any distribution for the best linear unbiased
predictor in the spatial linear model with unbiased covariance estimates: Zimmerman & Cressie
(1992), Theorem 3.2, after Eaton (1985). Their Theorem 3.4, after Harville & Jeske (1992), shows
that the true error minus the mean stated error is exactly twice the price of fitting for normal
data, a complete sufficient unbiased fit and a covariance linear in its parameters.
-/

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Credibility
namespace Core

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n q : Type*} [Fintype n]

/-- The working error of fixed weights is linear in the moments. -/
lemma integrable_predMse_working {Kh : Ω → Matrix n n ℝ} {lh : Ω → n → ℝ} {vh : Ω → ℝ}
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (il : ∀ i, Integrable (fun ω => lh ω i) P)
    (iv : Integrable vh P) (d : n → ℝ) :
    Integrable (fun ω => predMse (Kh ω) (lh ω) (vh ω) d) P := by
  unfold predMse
  simp only [dotProduct, mulVec]
  refine ((integrable_finsetSum _ fun i _ => ?_).sub
    ((integrable_finsetSum _ fun i _ => (il i).const_mul (d i)).const_mul 2)).add iv
  exact (integrable_finsetSum _ fun j _ => (iK i j).mul_const (d j)).const_mul (d i)

/-- **The mean working error of fixed weights is their true error**, for unbiased moments. -/
lemma integral_predMse_working {Kh : Ω → Matrix n n ℝ} {lh : Ω → n → ℝ} {vh : Ω → ℝ}
    {K : Matrix n n ℝ} {ℓ : n → ℝ} {v : ℝ}
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (il : ∀ i, Integrable (fun ω => lh ω i) P)
    (iv : Integrable vh P) (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j)
    (ml : ∀ i, P[fun ω => lh ω i] = ℓ i) (mv : P[vh] = v) (d : n → ℝ) :
    P[fun ω => predMse (Kh ω) (lh ω) (vh ω) d] = predMse K ℓ v d := by
  unfold predMse
  simp only [dotProduct, mulVec]
  have i1 : ∀ i, Integrable (fun ω => d i * ∑ j, Kh ω i j * d j) P := fun i =>
    (integrable_finsetSum _ fun j _ => (iK i j).mul_const (d j)).const_mul (d i)
  have i2 : ∀ i, Integrable (fun ω => d i * lh ω i) P := fun i => (il i).const_mul (d i)
  have j1 := integrable_finsetSum univ fun i _ => i1 i
  have j2 := (integrable_finsetSum univ fun i _ => i2 i).const_mul 2
  have e1 := integral_add (j1.sub j2) iv
  have e2 := integral_sub j1 j2
  simp only [Pi.sub_apply] at e1 e2
  rw [e1, e2, integral_const_mul, integral_finsetSum _ fun i _ => i1 i,
    integral_finsetSum _ fun i _ => i2 i, mv]
  simp only [integral_const_mul, ml]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (iK i j).mul_const (d j)]
  simp only [integral_mul_const, mK]

/-- **The stated error of any fitted rule, against any fixed rule it could have been.** If the fitted
weights `d̂` do at least as well as the fixed `d` on the working moments, and these do not overstate
the error of `d` on average, then the mean stated error is at most the true error `M` of `d`.
(Measurability of the stated error is assumed through its integrability.) -/
theorem integral_stated_le {Kh : Ω → Matrix n n ℝ} {lh : Ω → n → ℝ} {vh : Ω → ℝ}
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (il : ∀ i, Integrable (fun ω => lh ω i) P)
    (iv : Integrable vh P) {dh : Ω → n → ℝ} {d : n → ℝ} {M : ℝ}
    (hmin : ∀ᵐ ω ∂P, predMse (Kh ω) (lh ω) (vh ω) (dh ω) ≤ predMse (Kh ω) (lh ω) (vh ω) d)
    (iS : Integrable (fun ω => predMse (Kh ω) (lh ω) (vh ω) (dh ω)) P)
    (hM : P[fun ω => predMse (Kh ω) (lh ω) (vh ω) d] ≤ M) :
    P[fun ω => predMse (Kh ω) (lh ω) (vh ω) (dh ω)] ≤ M :=
  (integral_mono_ae iS (integrable_predMse_working iK il iv d) hmin).trans hM

variable [Fintype q] [DecidableEq n] [DecidableEq q] {X : Matrix n q ℝ}

/-- **The shortfall of the stated error, exactly.** Unbiased moments, any design, target and law: the
BLUP's mean stated error plus `E (d̂ − d*)ᵀK̂(d̂ − d*)` is the error of the best rule `d*`. -/
theorem integral_stated_add_shortfall {Kh : Ω → Matrix n n ℝ} {lh : Ω → n → ℝ} {vh : Ω → ℝ}
    {K : Matrix n n ℝ} {ℓ : n → ℝ} {v : ℝ} (hK : K.PosDef) (hKh : ∀ᵐ ω ∂P, (Kh ω).PosDef)
    (hX : Function.Injective X.mulVec) (x₀ : q → ℝ)
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (il : ∀ i, Integrable (fun ω => lh ω i) P)
    (iv : Integrable vh P) (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j)
    (ml : ∀ i, P[fun ω => lh ω i] = ℓ i) (mv : P[vh] = v)
    (iS : Integrable (fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)) P) :
    P[fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)]
      + P[fun ω => (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀)
          ⬝ᵥ (Kh ω *ᵥ (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀))]
      = predMse K ℓ v (blup K X ℓ x₀) := by
  have iW := integrable_predMse_working iK il iv (blup K X ℓ x₀)
  have h : (fun ω => (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀)
        ⬝ᵥ (Kh ω *ᵥ (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀)))
      =ᵐ[P] fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup K X ℓ x₀)
        - predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀) := by
    filter_upwards [hKh] with ω hω
    have := predMse_eq_blup_add hω hX (lh ω) (vh ω) x₀ (transpose_mulVec_blup hK hX ℓ x₀)
    rw [← neg_sub (blup K X ℓ x₀), mulVec_neg, neg_dotProduct_neg]
    linarith
  rw [integral_congr_ae h, integral_sub iW iS, integral_predMse_working iK il iv mK ml mv]
  ring

/-- **The stated error is on average below the error of the best rule.** -/
theorem integral_stated_le_floor {Kh : Ω → Matrix n n ℝ} {lh : Ω → n → ℝ} {vh : Ω → ℝ}
    {K : Matrix n n ℝ} {ℓ : n → ℝ} {v : ℝ} (hK : K.PosDef) (hKh : ∀ᵐ ω ∂P, (Kh ω).PosDef)
    (hX : Function.Injective X.mulVec) (x₀ : q → ℝ)
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (il : ∀ i, Integrable (fun ω => lh ω i) P)
    (iv : Integrable vh P) (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j)
    (ml : ∀ i, P[fun ω => lh ω i] = ℓ i) (mv : P[vh] = v)
    (iS : Integrable (fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)) P) :
    P[fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)]
      ≤ predMse K ℓ v (blup K X ℓ x₀) :=
  integral_stated_le iK il iv (hKh.mono fun ω hω =>
      blup_optimal hω hX (lh ω) (vh ω) x₀ (transpose_mulVec_blup hK hX ℓ x₀)) iS
    (integral_predMse_working iK il iv mK ml mv _).le

/-- **Weights that do not see the data they multiply**: the mean true error minus the mean stated
error is `E Δᵀ(K + K̂)Δ`, `Δ = d̂ − d*`: once for missing the best rule, once for not saying so.
(`E predMse K ℓ v d̂` is the true error of such weights, `Core.integral_sq_add_lin_sub`.) -/
theorem integral_predMse_sub_stated [IsProbabilityMeasure P] {Kh : Ω → Matrix n n ℝ} {lh : Ω → n → ℝ} {vh : Ω → ℝ}
    {K : Matrix n n ℝ} {ℓ : n → ℝ} {v : ℝ} (hK : K.PosDef) (hKh : ∀ᵐ ω ∂P, (Kh ω).PosDef)
    (hX : Function.Injective X.mulVec) (x₀ : q → ℝ)
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (il : ∀ i, Integrable (fun ω => lh ω i) P)
    (iv : Integrable vh P) (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j)
    (ml : ∀ i, P[fun ω => lh ω i] = ℓ i) (mv : P[vh] = v)
    (iS : Integrable (fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)) P)
    (iT : Integrable (fun ω => predMse K ℓ v (blup (Kh ω) X (lh ω) x₀)) P) :
    P[fun ω => predMse K ℓ v (blup (Kh ω) X (lh ω) x₀)]
      - P[fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)]
      = P[fun ω => (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀)
          ⬝ᵥ ((K + Kh ω) *ᵥ (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀))] := by
  have iW := integrable_predMse_working iK il iv (blup K X ℓ x₀)
  have h : (fun ω => (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀)
        ⬝ᵥ ((K + Kh ω) *ᵥ (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀)))
      =ᵐ[P] fun ω => (predMse K ℓ v (blup (Kh ω) X (lh ω) x₀) - predMse K ℓ v (blup K X ℓ x₀))
        + (predMse (Kh ω) (lh ω) (vh ω) (blup K X ℓ x₀)
          - predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)) := by
    filter_upwards [hKh] with ω hω
    have h1 := predMse_eq_blup_add hω hX (lh ω) (vh ω) x₀ (transpose_mulVec_blup hK hX ℓ x₀)
    have h2 := predMse_eq_blup_add hK hX ℓ v x₀ (transpose_mulVec_blup hω hX (lh ω) x₀)
    rw [← neg_sub (blup (Kh ω) X (lh ω) x₀), mulVec_neg, neg_dotProduct_neg] at h1
    rw [add_mulVec, dotProduct_add]
    linarith
  have e1 := integral_add (iT.sub (integrable_const (predMse K ℓ v (blup K X ℓ x₀)))) (iW.sub iS)
  have e2 := integral_sub iT (integrable_const (μ := P) (predMse K ℓ v (blup K X ℓ x₀)))
  have e3 := integral_sub iW iS
  simp only [Pi.sub_apply] at e1 e2 e3
  rw [integral_congr_ae h, e1, e2, e3, integral_predMse_working iK il iv mK ml mv]
  simp

namespace Target

variable {K : Matrix n n ℝ} {ℓ : n → ℝ} {v : ℝ} {x₀ : q → ℝ} {β : q → ℝ}
  (T : Target K ℓ v X x₀ β P) [IsProbabilityMeasure P]

/-- **What the stated error leaves out, for any law and any dependence between fit and data**: the
fitted BLUP's true error minus its mean stated error is
`E B² + 2E[AB] + E (d̂ − d*)ᵀK̂(d̂ − d*)`, for unbiased moments. -/
theorem integral_sq_plugIn_sub_stated {Kh : Ω → Matrix n n ℝ} {lh : Ω → n → ℝ} {vh : Ω → ℝ}
    (hK : K.PosDef) (hKh : ∀ᵐ ω ∂P, (Kh ω).PosDef) (hX : Function.Injective X.mulVec)
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (il : ∀ i, Integrable (fun ω => lh ω i) P)
    (iv : Integrable vh P) (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j)
    (ml : ∀ i, P[fun ω => lh ω i] = ℓ i) (mv : P[vh] = v)
    (iS : Integrable (fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)) P)
    (hB : MemLp (fun ω => T.plugIn (fun ω => blup (Kh ω) X (lh ω) x₀) ω
      - portLin T.x (blup K X ℓ x₀) ω) 2 P) :
    P[fun ω => (T.plugIn (fun ω => blup (Kh ω) X (lh ω) x₀) ω - T.Y ω) ^ 2]
      - P[fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)]
      = P[fun ω => (T.plugIn (fun ω => blup (Kh ω) X (lh ω) x₀) ω
            - portLin T.x (blup K X ℓ x₀) ω) ^ 2]
        + 2 * P[fun ω => (portLin T.x (blup K X ℓ x₀) ω - T.Y ω)
            * (T.plugIn (fun ω => blup (Kh ω) X (lh ω) x₀) ω - portLin T.x (blup K X ℓ x₀) ω)]
        + P[fun ω => (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀)
          ⬝ᵥ (Kh ω *ᵥ (blup (Kh ω) X (lh ω) x₀ - blup K X ℓ x₀))] := by
  have h1 := integral_stated_add_shortfall hK hKh hX x₀ iK il iv mK ml mv iS
  rw [T.integral_sq_plugIn _ (transpose_mulVec_blup hK hX ℓ x₀) hB]
  linarith

/-- **The stated error is too small on average** as soon as the cross term does not outweigh the
price of fitting (`0 ≤ E B² + 2E[AB]`: the fitted rate is no better than the best rule), in
particular when the cross term is zero (jointly normal data and target, invariant fit). -/
theorem integral_stated_le_sq_plugIn {Kh : Ω → Matrix n n ℝ} {lh : Ω → n → ℝ} {vh : Ω → ℝ}
    (hK : K.PosDef) (hKh : ∀ᵐ ω ∂P, (Kh ω).PosDef) (hX : Function.Injective X.mulVec)
    (iK : ∀ i j, Integrable (fun ω => Kh ω i j) P) (il : ∀ i, Integrable (fun ω => lh ω i) P)
    (iv : Integrable vh P) (mK : ∀ i j, P[fun ω => Kh ω i j] = K i j)
    (ml : ∀ i, P[fun ω => lh ω i] = ℓ i) (mv : P[vh] = v)
    (iS : Integrable (fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)) P)
    (hB : MemLp (fun ω => T.plugIn (fun ω => blup (Kh ω) X (lh ω) x₀) ω
      - portLin T.x (blup K X ℓ x₀) ω) 2 P)
    (hAB : 0 ≤ P[fun ω => (T.plugIn (fun ω => blup (Kh ω) X (lh ω) x₀) ω
            - portLin T.x (blup K X ℓ x₀) ω) ^ 2]
        + 2 * P[fun ω => (portLin T.x (blup K X ℓ x₀) ω - T.Y ω)
            * (T.plugIn (fun ω => blup (Kh ω) X (lh ω) x₀) ω - portLin T.x (blup K X ℓ x₀) ω)]) :
    P[fun ω => predMse (Kh ω) (lh ω) (vh ω) (blup (Kh ω) X (lh ω) x₀)]
      ≤ P[fun ω => (T.plugIn (fun ω => blup (Kh ω) X (lh ω) x₀) ω - T.Y ω) ^ 2] := by
  have h := integral_stated_le_floor hK hKh hX x₀ iK il iv mK ml mv iS
  rw [T.integral_sq_plugIn _ (transpose_mulVec_blup hK hX ℓ x₀) hB]
  linarith

end Target
end Core
end Credibility
