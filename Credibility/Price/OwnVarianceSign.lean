import Credibility.Moments.WeightSign
import Credibility.Selection.TablePrice
import Credibility.ForMathlib.Probability.ChebyshevIntegral
/-!
# Own noise variances: what they take off the total, and when the rates come out low (extension, distribution-free)

* `total_sub_own`: in every draw, a fit's total minus own experience's is minus the covariance across cohorts of the noise variance
  used and the observed mean (weights `z`, divided by `τ²`). An identity: any fitted variances, any fitted `τ² > 0`, no correlation. 
* `balanced_rate_eq`: keeping the total (`KPrice.balanced`) adds exactly that covariance back, the same amount to every rate.
* `integral_rate_own_le`: own noise variances, `τ²` known, cohorts that meet `NoisyRunsHigh`: every cohort's rate is at or below `μ` on average.
* `integral_avg_rate_shrunk_le`: the same for the average rate when the variances are pulled towards their average, equal volumes.
* `noisyRunsHigh_of_indep_split`: the condition holds if the split of a cohort's claims over the years is independent of their mean (gamma years).

`τ²` is known in the two sign theorems; with `τ̂²` from the same claims the sign is not proved.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Credibility.WeightSign

variable {J : Type*} [Fintype J]

/-- The credibility factor `a/(a + x)`: `a = τ²w` (level variance times volume), `x` the noise variance used. -/
def cred {𝕜 : Type*} [Field 𝕜] (a x : 𝕜) : 𝕜 := a / (a + x)

/-- The fitted portfolio level: the credibility-weighted mean. -/
def level {𝕜 : Type*} [Field 𝕜] (z m : J → 𝕜) : 𝕜 := (∑ i, z i * m i) / ∑ i, z i

/-- The fitted rate of cohort `j`. -/
def rate {𝕜 : Type*} [Field 𝕜] (z m : J → 𝕜) (j : J) : 𝕜 := z j * m j + (1 - z j) * level z m

/-- **What a fit takes off the total, in every draw.** Cohorts with volumes `wⱼ`, level variance `τ² > 0` and noise variances
`σⱼ ≥ 0`, however fitted (own, shrunk, pooled; the same data or not), factors `zⱼ = τ²wⱼ/(τ²wⱼ + σⱼ)`. The volume-weighted
total of the rates minus own experience's is `-(1/τ²) Σⱼ zⱼ(σⱼ - c)(mⱼ - m̄)`, `m̄` the fitted level, for any `c`. With `c` the
`z`-weighted mean of `σ`: minus the covariance, across cohorts, of the noise variance used and the observed mean. -/
theorem total_sub_own (w σ m : J → ℝ) {τ2 : ℝ} (c : ℝ) (hτ : 0 < τ2) (hw : ∀ j, 0 < w j) (hσ : ∀ j, 0 ≤ σ j) :
    let z := fun j => cred (τ2 * w j) (σ j)
    ∑ j, w j * rate z m j - ∑ j, w j * m j = -(1 / τ2) * ∑ j, z j * (σ j - c) * (m j - level z m) := by
  intro z
  have hd : ∀ j, 0 < τ2 * w j + σ j := fun j => by have := hw j; have := hσ j; positivity
  have hz : ∀ j, 0 < z j := fun j => div_pos (mul_pos hτ (hw j)) (hd j)
  have h1 : ∀ j, w j * (1 - z j) = z j * σ j / τ2 := fun j => by
    have := (hd j).ne'; simp only [z, cred]; rw [one_sub_div this, eq_div_iff hτ.ne']; ring
  have h0 : ∑ j, z j * (m j - level z m) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rcases isEmpty_or_nonempty J with h | h
    · simp
    · have : (∑ i, z i) ≠ 0 := (sum_pos (fun i _ => hz i) univ_nonempty).ne'
      rw [level]; field_simp; ring
  have h2 : ∑ j, z j * (σ j - c) * (m j - level z m)
      = ∑ j, z j * σ j * (m j - level z m) - c * ∑ j, z j * (m j - level z m) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [h2, h0, ← sum_sub_distrib, mul_zero, sub_zero, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have : w j * rate z m j - w j * m j = -(w j * (1 - z j)) * (m j - level z m) := by rw [rate]; ring
  rw [this, h1]; ring

/-- **What keeping the total gives back.** One constant added to the rates so that they pay for own experience's total: the constant is the
covariance of `total_sub_own`, with its sign turned, per unit of volume. In every draw, for any fitted noise variances and `τ² > 0`. -/
theorem balanced_rate_eq (w σ m : J → ℝ) {τ2 : ℝ} (c : ℝ) (hτ : 0 < τ2) (hw : ∀ j, 0 < w j) (hσ : ∀ j, 0 ≤ σ j) (j : J) :
    let z := fun j => cred (τ2 * w j) (σ j)
    KPrice.balanced w m (rate z m) j
      = rate z m j + (1 / τ2) * (∑ i, z i * (σ i - c) * (m i - level z m)) / ∑ i, w i := by
  intro z
  have h := total_sub_own w σ m c hτ hw hσ
  simp only [KPrice.balanced, mul_sub, sum_sub_distrib] at h ⊢
  rw [← neg_sub, h]; ring

lemma cred_pos {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 < cred a x := by unfold cred; positivity

lemma cred_le_one {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : cred a x ≤ 1 := by
  unfold cred; rw [div_le_one (by positivity)]; linarith

section Shape
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Gamma-type claims: noisy records run high, for any yearly volumes.** The noise estimate is `m²V` with `V ≥ 0` a function of how
the claims split over the years; if the split is independent of the cohort's mean `m`, the condition holds. (Gamma years with
shape proportional to volume have this property, Lukacs 1955, whatever the law of the level; that step is not in Lean.) -/
theorem noisyRunsHigh_of_indep_split {m V : Ω → ℝ} (hm : Measurable m) (hV : Measurable V) (hm0 : ∀ ω, 0 ≤ m ω)
    (hV0 : ∀ ω, 0 ≤ V ω) (hind : IndepFun m V P) (hi : Integrable m P) :
    NoisyRunsHigh m (fun ω => m ω ^ 2 * V ω) (∫ ω, m ω ∂P) P := fun u => by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hV.aemeasurable).1 hind
  have split : ∀ k : ℝ → ℝ≥0∞, Measurable k →
      ∫⁻ ω, k (m ω) * ENNReal.ofReal (Real.exp (-(u * (m ω ^ 2 * V ω)))) ∂P
        = ∫⁻ ω', ∫⁻ ω, k (m ω) * ENNReal.ofReal (Real.exp (-(u * (m ω ^ 2 * V ω')))) ∂P ∂P := fun k hk => by
    have hF : Measurable fun p : ℝ × ℝ => k p.1 * ENNReal.ofReal (Real.exp (-(u * (p.1 ^ 2 * p.2)))) := by fun_prop
    rw [← lintegral_map (f := fun p : ℝ × ℝ => k p.1 * ENNReal.ofReal (Real.exp (-(u * (p.1 ^ 2 * p.2)))))
      hF (hm.prodMk hV), hmap, lintegral_prod_symm' _ hF, lintegral_map hF.lintegral_prod_left' hV]
    exact lintegral_congr fun ω' => lintegral_map (hF.comp (by fun_prop : Measurable fun q : ℝ => (q, V ω'))) hm
  have s1 := split ENNReal.ofReal (by fun_prop)
  have s2 := split (fun _ => 1) (by fun_prop)
  simp only [one_mul] at s2
  rw [s1, s2, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun ω' => ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hm0)]
  refine lintegral_mul_le_of_antivary (by fun_prop) (by fun_prop) fun x y => ?_
  have hle : ∀ x y, m x ≤ m y → ENNReal.ofReal (Real.exp (-(u * (m y ^ 2 * V ω'))))
      ≤ ENNReal.ofReal (Real.exp (-(u * (m x ^ 2 * V ω')))) := fun x y h => by
    have := hm0 x; have := hV0 ω'
    gcongr
  rcases le_total (m x) (m y) with h | h
  · exact rearrange (ENNReal.ofReal_le_ofReal h) (hle _ _ h)
  · rw [add_comm, add_comm (ENNReal.ofReal (m x) * _)]
    exact rearrange (ENNReal.ofReal_le_ofReal h) (hle _ _ h)

end Shape

variable [DecidableEq J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Own noise variances never over-price if noisy records run high.** Independent cohorts, `aᵢ = τ²wᵢ` known, each
cohort's factor from its own noise estimate. Then *every* cohort's rate is at or below the mean `μ` on average, whatever the
volumes; hence so is every weighted total. -/
theorem integral_rate_own_le {m s : J → Ω → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hm : ∀ i, Measurable (m i))
    (hs : ∀ i, Measurable (s i)) (hm0 : ∀ i ω, 0 ≤ m i ω) (hs0 : ∀ i ω, 0 ≤ s i ω)
    (hind : iIndepFun (fun i ω => (m i ω, s i ω)) P) (hN : ∀ i, NoisyRunsHigh (m i) (s i) μ P)
    (a : J → ℝ) (ha : ∀ i, 0 < a i) (j : J) :
    ∫ ω, rate (fun i => cred (a i) (s i ω)) (fun i => m i ω) j ∂P ≤ μ := by
  have hz : ∀ i (r : J → ℝ), (∀ l, 0 ≤ r l) → 0 < cred (a i) (r i) := fun i r hr => cred_pos (ha i) (hr i)
  have hZ : ∀ r : J → ℝ, (∀ l, 0 ≤ r l) → 0 < ∑ i, cred (a i) (r i) := fun r hr =>
    sum_pos (fun i _ => hz i r hr) ⟨j, mem_univ j⟩
  let W : J → (J → ℝ) → ℝ := fun i r => cred (a i) (r i) / (∑ l, cred (a l) (r l)) * (1 - cred (a j) (r j))
    + if i = j then cred (a j) (r j) else 0
  have hrate : ∀ ω, rate (fun i => cred (a i) (s i ω)) (fun i => m i ω) j = ∑ i, W i (fun l => s l ω) * m i ω := fun ω => by
    simp only [W, rate, level, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [add_comm, sum_div, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp_rw [hrate]
  refine integral_rate_le hμ hm hs hm0 hs0 hind hN W (fun i => ?_) (fun i r hr => ?_) (fun r hr => ?_) fun i r hr => ?_
  · simp only [W, cred]
    split_ifs <;> fun_prop
  · have := (hz i r hr).le; have := (hZ r hr).le; have := cred_le_one (ha j) (hr j); have := (hz j r hr).le
    simp only [W]
    have h1 : 0 ≤ 1 - cred (a j) (r j) := by linarith
    split_ifs <;> positivity
  · simp only [W, sum_add_distrib, ← sum_mul, ← sum_div, sum_ite_eq', mem_univ, ite_true]
    rw [div_self (hZ r hr).ne']; ring
  · set S := ∑ l ∈ univ.erase i, cred (a l) (r l)
    have hS : 0 ≤ S := sum_nonneg fun l _ => (hz l r hr).le
    have hsum : ∀ x, ∑ l, cred (a l) (Function.update r i x l) = cred (a i) x + S := fun x => by
      rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
      congr 1
      exact sum_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.1 hl).1]
    have hai := ha i
    by_cases hij : i = j
    · subst hij
      refine (LaplaceMix.div_affine (k := (1 + S) * a i) (C := a i * (1 + S)) (β := S)
        (by positivity) (by positivity) hS).congr fun x hx => ?_
      have : 0 < a i + x := by positivity
      simp only [W, hsum, Function.update_self, ite_true]
      congr 1
      rw [show cred (a i) x = a i / (a i + x) from rfl]
      have h2 : 0 < a i + S * (a i + x) := by positivity
      have h3 : a i / (a i + x) + S ≠ 0 := by positivity
      have h4 : a i * (1 + S) + S * x ≠ 0 := by positivity
      field_simp
      ring
    · have hj1 := cred_le_one (ha j) (hr j)
      refine (LaplaceMix.div_affine (k := (1 - cred (a j) (r j)) * a i) (C := a i * (1 + S)) (β := S)
        (mul_nonneg (by linarith) hai.le) (by positivity) hS).congr fun x hx => ?_
      have : 0 < a i + x := by positivity
      simp only [W, hsum, Function.update_self, hij, ite_false, add_zero, Function.update_of_ne (Ne.symm hij)]
      congr 1
      have h3 : cred (a i) x + S ≠ 0 := by have := cred_pos hai hx; positivity
      have h4 : a i * (1 + S) + S * x ≠ 0 := by positivity
      rw [show cred (a i) x = a i / (a i + x) from rfl] at h3 ⊢
      field_simp
      ring

/-- The weight a partly shrunk variance gives, as a function of the cohort's own estimate. -/
lemma LaplaceMix.one_div_one_add_sum {α : Type*} (S : Finset α) {A β γ : ℝ} (C : α → ℝ) (hA : 0 < A) (hβ : 0 ≤ β)
    (hγ : β ≤ γ) (hC : ∀ l ∈ S, A ≤ C l) :
    LaplaceMix fun x => ENNReal.ofReal (1 / (1 + ∑ l ∈ S, (A + γ * x) / (C l + β * x))) := by
  have hC0 : ∀ l ∈ S, 0 < C l := fun l hl => hA.trans_le (hC l hl)
  rcases hβ.eq_or_lt with rfl | hβ
  · have hi : 0 ≤ ∑ l ∈ S, 1 / C l := sum_nonneg fun l hl => (one_div_pos.2 (hC0 l hl)).le
    refine (LaplaceMix.div_affine (k := 1) (C := 1 + A * ∑ l ∈ S, 1 / C l) (β := γ * ∑ l ∈ S, 1 / C l) zero_le_one
      (by positivity) (by positivity)).congr fun x _ => ?_
    congr 2
    rw [add_assoc, mul_right_comm γ, ← add_mul, mul_sum]
    simp only [zero_mul, add_zero, mul_one_div]
  · set K := 1 + S.card * (γ / β)
    have hγ0 : 0 < γ := hβ.trans_le hγ
    have hK : 0 < K := by positivity
    set D : α → ℝ := fun l => γ * C l / β - A
    have hD : ∀ l ∈ S, 0 ≤ D l := fun l hl => by
      have h1 := hC l hl
      have : C l ≤ γ * C l / β := by rw [le_div_iff₀ hβ]; nlinarith [hC0 l hl]
      simp only [D]; linarith
    have hterm : ∀ l ∈ S, LaplaceMix fun x => ENNReal.ofReal (D l / K / (C l + β * x)) := fun l hl =>
      LaplaceMix.div_affine (div_nonneg (hD l hl) hK.le) (hC0 l hl) hβ.le
    refine ((LaplaceMix.const (ENNReal.ofReal (1 / K)) (by simp)).mul
      (LaplaceMix.tsum _ fun n => (LaplaceMix.sum S _ hterm).pow n)).congr fun x hx => ?_
    have hcx : ∀ l ∈ S, 0 < C l + β * x := fun l hl => by have := hC0 l hl; positivity
    have ht0 : ∀ l ∈ S, 0 ≤ D l / K / (C l + β * x) := fun l hl =>
      div_nonneg (div_nonneg (hD l hl) hK.le) (hcx l hl).le
    have hR : 1 + ∑ l ∈ S, (A + γ * x) / (C l + β * x) = K * (1 - ∑ l ∈ S, D l / K / (C l + β * x)) := by
      have e : ∀ l ∈ S, (A + γ * x) / (C l + β * x) = γ / β - K * (D l / K / (C l + β * x)) := fun l hl => by
        have h0 := (hcx l hl).ne'
        rw [show K * (D l / K / (C l + β * x)) = D l / (C l + β * x) by field_simp, eq_sub_iff_add_eq, ← add_div,
          div_eq_iff h0]
        simp only [D]; field_simp; ring
      rw [sum_congr rfl e, sum_sub_distrib, sum_const, ← mul_sum, nsmul_eq_mul]
      simp only [K]; ring
    have hpos : 0 < 1 + ∑ l ∈ S, (A + γ * x) / (C l + β * x) := by
      have : 0 ≤ ∑ l ∈ S, (A + γ * x) / (C l + β * x) := sum_nonneg fun l hl => div_nonneg (by positivity) (hcx l hl).le
      linarith
    have h1 : 0 < 1 - ∑ l ∈ S, D l / K / (C l + β * x) := by
      rw [hR] at hpos; exact (mul_pos_iff_of_pos_left hK).1 hpos
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_sum_of_nonneg ht0, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (sum_nonneg ht0), ← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_mul (by positivity), hR]
    congr 1
    field_simp

/-- **Shrunk noise variances, equal volumes: the same sign.** Every cohort's noise variance is pulled towards the average
one, `σ̃ᵢ² = ζsᵢ + (1 - ζ)s̄` with one `ζ ∈ [0, 1]`, all from the same claims; `a = τ²w` known. The average rate is at or below
`μ` on average. `ζ = 0` (one pooled variance) gives `μ` exactly, `ζ = 1` own variances. -/
theorem integral_avg_rate_shrunk_le {m s : J → Ω → ℝ} {μ : ℝ} (hμ : 0 ≤ μ) (hm : ∀ i, Measurable (m i))
    (hs : ∀ i, Measurable (s i)) (hm0 : ∀ i ω, 0 ≤ m i ω) (hs0 : ∀ i ω, 0 ≤ s i ω)
    (hind : iIndepFun (fun i ω => (m i ω, s i ω)) P) (hN : ∀ i, NoisyRunsHigh (m i) (s i) μ P)
    {a ζ : ℝ} (ha : 0 < a) (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1) [Nonempty J] :
    ∫ ω, (∑ j, rate (fun i => cred a (ζ * s i ω + (1 - ζ) * ((∑ l, s l ω) / Fintype.card J))) (fun i => m i ω) j)
      / Fintype.card J ∂P ≤ μ := by
  let n : ℝ := Fintype.card J
  have hn : 0 < n := by simp only [n]; positivity
  have h1ζ : 0 ≤ 1 - ζ := by linarith
  let v : J → (J → ℝ) → ℝ := fun i r => ζ * r i + (1 - ζ) * ((∑ l, r l) / n)
  have hv : ∀ i r, (∀ l, 0 ≤ r l) → 0 ≤ v i r := fun i r hr => by
    have := hr i; have : 0 ≤ ∑ l, r l := sum_nonneg fun l _ => hr l
    simp only [v]; positivity
  let W : J → (J → ℝ) → ℝ := fun i r => cred a (v i r) / ∑ l, cred a (v l r)
  have hz : ∀ i (r : J → ℝ), (∀ l, 0 ≤ r l) → 0 < cred a (v i r) := fun i r hr => cred_pos ha (hv i r hr)
  have hZ : ∀ r : J → ℝ, (∀ l, 0 ≤ r l) → 0 < ∑ i, cred a (v i r) := fun r hr =>
    sum_pos (fun i _ => hz i r hr) univ_nonempty
  have hrate : ∀ ω, (∑ j, rate (fun i => cred a (ζ * s i ω + (1 - ζ) * ((∑ l, s l ω) / Fintype.card J))) (fun i => m i ω) j)
      / Fintype.card J = ∑ i, W i (fun l => s l ω) * m i ω := fun ω => by
    have hZ' := (hZ (fun l => s l ω) fun l => hs0 l ω).ne'
    have hs' : ∀ z x : J → ℝ, ∑ i, z i ≠ 0 → (∑ j, rate z x j) / n = ∑ i, z i / (∑ l, z l) * x i := fun z x h => by
      have : ∑ j, rate z x j = n * level z x := by
        simp only [rate, sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
        rw [sub_mul, level, mul_div_cancel₀ _ h]; simp only [n]; ring
      rw [this, mul_div_cancel_left₀ _ hn.ne', level, sum_div]
      exact sum_congr rfl fun i _ => by ring
    exact hs' _ _ hZ'
  simp_rw [hrate]
  refine integral_rate_le hμ hm hs hm0 hs0 hind hN W (fun i => ?_) (fun i r hr => ?_) (fun r hr => ?_) fun i r hr => ?_
  · simp only [W, cred, v]; fun_prop
  · exact div_nonneg (hz i r hr).le (hZ r hr).le
  · simp only [W, ← sum_div]; exact div_self (hZ r hr).ne'
  · set R := ∑ l ∈ univ.erase i, r l
    have hR : 0 ≤ R := sum_nonneg fun l _ => hr l
    have hsum : ∀ x, ∑ l, Function.update r i x l = x + R := fun x => by
      rw [← add_sum_erase _ _ (mem_univ i), Function.update_self]
      congr 1
      exact sum_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.1 hl).1]
    refine (LaplaceMix.one_div_one_add_sum (univ.erase i) (A := a + (1 - ζ) * (R / n)) (β := (1 - ζ) / n)
      (γ := (1 - ζ) / n + ζ) (fun l => a + (1 - ζ) * (R / n) + ζ * r l) (by positivity) (by positivity) (by linarith)
      fun l _ => by have := hr l; nlinarith [mul_nonneg hζ (hr l)]).congr fun x hx => ?_
    have hr' : ∀ l, 0 ≤ Function.update r i x l := fun l => by
      by_cases h : l = i
      · subst h; simpa using hx
      · simpa [h] using hr l
    have hvp : ∀ l, 0 < a + v l (Function.update r i x) := fun l => add_pos_of_pos_of_nonneg ha (hv l _ hr')
    congr 1
    have e : (∑ l, cred a (v l (Function.update r i x))) / cred a (v i (Function.update r i x))
        = 1 + ∑ l ∈ univ.erase i, (a + (1 - ζ) * (R / n) + ((1 - ζ) / n + ζ) * x)
            / (a + (1 - ζ) * (R / n) + ζ * r l + (1 - ζ) / n * x) := by
      rw [← add_sum_erase _ _ (mem_univ i), add_div, div_self (hz i _ hr').ne', sum_div]
      congr 1
      refine sum_congr rfl fun l hl => ?_
      have hli := (mem_erase.1 hl).1
      have e1 : a + v i (Function.update r i x) = a + (1 - ζ) * (R / n) + ((1 - ζ) / n + ζ) * x := by
        simp only [v, hsum, Function.update_self]; ring
      have e2 : a + v l (Function.update r i x) = a + (1 - ζ) * (R / n) + ζ * r l + (1 - ζ) / n * x := by
        simp only [v, hsum, Function.update_of_ne hli]; ring
      have p1 := (hvp i).ne'; have p2 := (hvp l).ne'
      rw [← e1, ← e2, cred, cred]
      field_simp
    rw [← e, one_div_div]

end Credibility.WeightSign
