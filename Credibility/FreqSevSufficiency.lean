import Mathlib

/-!
# Sufficiency of `(N, Z)` under zero-modified counts of fixed shape

Distribution layer (Finding 72): **under zero-modified `(a, b, 1)` counts of fixed shape**. Nothing in
the core depends on this file; the span theorem (`FreqSevConjugate`, `span_le_split_and_totals`)
is distribution-free and only uses second moments. This file says why its count statistics
`N` (claims) and `Z` (claim-free policies) lose no information for this family.

**The count law** (`zmPmf`). A zero-modified law with `P(0) = p₀ᴹ` and, for `k ≥ 1`,
`P(k) = (1 - p₀ᴹ) c(k) θᵏ / B(θ)`, with `B(θ) = Σ_{k≥1} c(k) θᵏ`. With the shape fixed, every
zero-modified `(a, b, 1)` law has this form: Poisson (`a = 0`, `c(k) = 1/k!`, `θ = λ`), negative
binomial and ETNB of fixed size `r` (`c(k) = Γ(k + r)/(Γ(r) k!)`, `θ = a`), binomial of fixed `m`
(`c(k) = C(m, k)`, `θ = p/(1 - p)`), logarithmic (`c(k) = 1/k`). The sufficiency results never use
that `B` is the sum of the series, so `B` is any function here. The unmodified law is the case
`p₀ᴹ = 1/(1 + B(θ))` (`zmPmf_powerSeries`); `zmPmf_poisson`, `zmPmf_negBinomial` and
`zmPmf_binomial` check the three classical cases.

**Factorization** (`prod_zmPmf_eq`). For `W` policies with iid counts `x i`, `N = Σ x i` and
`Z = #{i : x i = 0}`, the likelihood is
`(p₀ᴹ)^Z · ((1 - p₀ᴹ)/B(θ))^(W - Z) · θ^N · Π_{x i ≠ 0} c(x i)`.

**Sufficiency** (`postMean_eq_postMeanNZ`, `postMean_eq_of_stats_eq`). The prior is a finite
weighted set of parameter points `q` (any carrier type `Θ`, parameters `p₀ᴹ(q)`, `θ(q)`; weights
of any sign, no measure theory). If `c(k) ≠ 0` for `k ≥ 1`, the posterior mean of every `φ(q)`
given the full count vector is a function of `(N, Z)` alone (`postMeanNZ`), so two count vectors
with equal `(N, Z)` get equal posterior means.

**Uncertain shape** (`postMean_ne_of_uncertain_shape`). If the shape is a parameter too, `(N, Z)`
is not sufficient: the factor `Π c_r(x i)` depends on `r` (a third statistic, e.g.
`Σ log Γ(x i + r)`). Negative binomial with `θ = 1/2` and `r ∈ {1, 2}` equally likely: the counts
`(1, 3)` and `(2, 2)` share `N = 4`, `Z = 0`, but the posterior means of `r` are `5/3` and `22/13`.
-/

open Finset

namespace Credibility
namespace FreqSev

/-- **Zero-modified count law** with positive part `c(k)θᵏ`: `P(0) = p₀ᴹ`,
`P(k) = (1 - p₀ᴹ) c(k) θᵏ / B(θ)` for `k ≥ 1`. -/
noncomputable def zmPmf (c : ℕ → ℝ) (B : ℝ → ℝ) (p0 t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then p0 else (1 - p0) * c k * t ^ k / B t

/-- Claim count of a cohort: `N = Σ x i`. -/
def claimCount {ι : Type*} [Fintype ι] (x : ι → ℕ) : ℕ := ∑ i, x i

/-- Number of claim-free policies: `Z = #{i : x i = 0}`. -/
def zeroCount {ι : Type*} [Fintype ι] (x : ι → ℕ) : ℕ := (univ.filter fun i => x i = 0).card

/-- The part of the likelihood free of the parameters: `Π_{x i ≠ 0} c(x i)`. -/
noncomputable def shapeFactor {ι : Type*} [Fintype ι] (c : ℕ → ℝ) (x : ι → ℕ) : ℝ :=
  ∏ i, if x i = 0 then 1 else c (x i)

/-- The part of the likelihood that carries the parameters, a function of `(N, Z)`:
`(p₀ᴹ)^Z ((1 - p₀ᴹ)/B(θ))^(W - Z) θ^N`. -/
noncomputable def statFactor (W : ℕ) (B : ℝ → ℝ) (p0 t : ℝ) (n z : ℕ) : ℝ :=
  p0 ^ z * ((1 - p0) / B t) ^ (W - z) * t ^ n

lemma zmPmf_eq (c : ℕ → ℝ) (B : ℝ → ℝ) (p0 t : ℝ) (k : ℕ) :
    zmPmf c B p0 t k =
      (if k = 0 then p0 else (1 - p0) / B t) * t ^ k * (if k = 0 then 1 else c k) := by
  unfold zmPmf
  split_ifs with h
  · simp [h]
  · ring

/-- **Factorization of the likelihood.** For iid zero-modified counts, the likelihood is
`(p₀ᴹ)^Z ((1 - p₀ᴹ)/B(θ))^(W - Z) θ^N · Π_{x i ≠ 0} c(x i)`. -/
theorem prod_zmPmf_eq {ι : Type*} [Fintype ι] (c : ℕ → ℝ) (B : ℝ → ℝ) (p0 t : ℝ) (x : ι → ℕ) :
    ∏ i, zmPmf c B p0 t (x i) =
      statFactor (Fintype.card ι) B p0 t (claimCount x) (zeroCount x) * shapeFactor c x := by
  have hZ : (univ.filter fun i => ¬ x i = 0).card = Fintype.card ι - zeroCount x := by
    rw [zeroCount, ← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
      (s := univ) (fun i => x i = 0)]
    omega
  simp_rw [zmPmf_eq, Finset.prod_mul_distrib]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hZ, Finset.prod_pow_eq_pow_sum]
  simp only [statFactor, shapeFactor, claimCount, zeroCount]

/-- **Posterior mean** of `φ` given the counts `x`, for a prior that puts weight `w q` on finitely
many parameter points `q ∈ s`, each with zero probability `p₀ᴹ(q)` and rate parameter `θ(q)`. -/
noncomputable def postMean {Θ ι : Type*} [Fintype ι] (s : Finset Θ) (w : Θ → ℝ) (c : ℕ → ℝ)
    (B : ℝ → ℝ) (p0 θ φ : Θ → ℝ) (x : ι → ℕ) : ℝ :=
  (∑ q ∈ s, w q * (∏ i, zmPmf c B (p0 q) (θ q) (x i)) * φ q) /
    ∑ q ∈ s, w q * ∏ i, zmPmf c B (p0 q) (θ q) (x i)

/-- The posterior mean as a function of `(N, Z)` (and the number of policies `W`) alone. -/
noncomputable def postMeanNZ {Θ : Type*} (W : ℕ) (s : Finset Θ) (w : Θ → ℝ) (B : ℝ → ℝ)
    (p0 θ φ : Θ → ℝ) (n z : ℕ) : ℝ :=
  (∑ q ∈ s, w q * statFactor W B (p0 q) (θ q) n z * φ q) /
    ∑ q ∈ s, w q * statFactor W B (p0 q) (θ q) n z

lemma shapeFactor_ne_zero {ι : Type*} [Fintype ι] {c : ℕ → ℝ} (hc : ∀ k, k ≠ 0 → c k ≠ 0)
    (x : ι → ℕ) : shapeFactor c x ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  split_ifs with h
  · exact one_ne_zero
  · exact hc _ h

/-- **`(N, Z)` is sufficient** under zero-modified counts of fixed shape: for every finite prior
and every `φ`, the posterior mean given the full count vector equals `postMeanNZ` at `(N, Z)`. -/
theorem postMean_eq_postMeanNZ {Θ ι : Type*} [Fintype ι] (s : Finset Θ) (w : Θ → ℝ)
    {c : ℕ → ℝ} (hc : ∀ k, k ≠ 0 → c k ≠ 0) (B : ℝ → ℝ) (p0 θ φ : Θ → ℝ) (x : ι → ℕ) :
    postMean s w c B p0 θ φ x =
      postMeanNZ (Fintype.card ι) s w B p0 θ φ (claimCount x) (zeroCount x) := by
  unfold postMean postMeanNZ
  simp_rw [prod_zmPmf_eq]
  have hnum : ∀ q ∈ s, w q * (statFactor (Fintype.card ι) B (p0 q) (θ q) (claimCount x)
      (zeroCount x) * shapeFactor c x) * φ q = shapeFactor c x * (w q * statFactor
      (Fintype.card ι) B (p0 q) (θ q) (claimCount x) (zeroCount x) * φ q) := fun _ _ => by ring
  have hden : ∀ q ∈ s, w q * (statFactor (Fintype.card ι) B (p0 q) (θ q) (claimCount x)
      (zeroCount x) * shapeFactor c x) = shapeFactor c x * (w q * statFactor
      (Fintype.card ι) B (p0 q) (θ q) (claimCount x) (zeroCount x)) := fun _ _ => by ring
  rw [Finset.sum_congr rfl hnum, Finset.sum_congr rfl hden, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_div_mul_left _ _ (shapeFactor_ne_zero hc x)]

/-- **Equal `(N, Z)`, equal posterior means**, for every finite prior and every `φ(p₀ᴹ, θ)`. -/
theorem postMean_eq_of_stats_eq {Θ ι : Type*} [Fintype ι] (s : Finset Θ) (w : Θ → ℝ)
    {c : ℕ → ℝ} (hc : ∀ k, k ≠ 0 → c k ≠ 0) (B : ℝ → ℝ) (p0 θ φ : Θ → ℝ) {x y : ι → ℕ}
    (hN : claimCount x = claimCount y) (hZ : zeroCount x = zeroCount y) :
    postMean s w c B p0 θ φ x = postMean s w c B p0 θ φ y := by
  rw [postMean_eq_postMeanNZ s w hc, postMean_eq_postMeanNZ s w hc, hN, hZ]

/-- **The unmodified power-series law is a special case**: with `A = 1 + B` and
`p₀ᴹ = 1/A(θ)`, the zero-modified law is `c(k)θᵏ/A(θ)` (with `c(0) = 1`). -/
lemma zmPmf_powerSeries (c : ℕ → ℝ) (A : ℝ → ℝ) {t : ℝ} (hA : A t ≠ 0) (hA1 : A t ≠ 1) (k : ℕ) :
    zmPmf c (fun t => A t - 1) (1 / A t) t k = (if k = 0 then 1 else c k) * t ^ k / A t := by
  have hA1' : A t - 1 ≠ 0 := sub_ne_zero.mpr hA1
  unfold zmPmf
  split_ifs with h
  · simp [h]
  · field_simp

/-- **Poisson**: `c(k) = 1/k!`, `B(λ) = e^λ - 1`, `p₀ᴹ = e^{-λ}` give `e^{-λ}λᵏ/k!`. -/
lemma zmPmf_poisson (l : ℝ) (k : ℕ) :
    zmPmf (fun k => 1 / (k.factorial : ℝ)) (fun t => Real.exp t - 1) (Real.exp (-l)) l k =
      Real.exp (-l) * l ^ k / k.factorial := by
  by_cases hl : l = 0
  · subst hl
    unfold zmPmf
    split_ifs with h <;> simp [h]
  · have hA1 : Real.exp l ≠ 1 := by simpa using hl
    have h := zmPmf_powerSeries (fun k => 1 / (k.factorial : ℝ)) Real.exp (Real.exp_pos l).ne'
      hA1 k
    rw [Real.exp_neg, ← one_div]
    rw [h]
    split_ifs with hk
    · subst hk; simp
    · field_simp

/-- **Negative binomial of fixed size `r`**: `c(k) = C(k + r - 1, k)`,
`B(θ) = (1 - θ)^{-r} - 1`, `p₀ᴹ = (1 - θ)^r` give `C(k + r - 1, k) θᵏ (1 - θ)^r`. -/
lemma zmPmf_negBinomial {r : ℕ} (hr : r ≠ 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k : ℕ) :
    zmPmf (fun k => ((k + r - 1).choose k : ℝ)) (fun t => ((1 - t) ^ r)⁻¹ - 1) ((1 - t) ^ r) t k =
      ((k + r - 1).choose k : ℝ) * t ^ k * (1 - t) ^ r := by
  have hq : 0 < (1 - t) ^ r := pow_pos (by linarith) r
  have hq1 : (1 - t) ^ r < 1 := pow_lt_one₀ (by linarith) (by linarith) hr
  have hA1 : ((1 - t) ^ r)⁻¹ ≠ 1 := by
    intro h; rw [inv_eq_one] at h; linarith
  have h := zmPmf_powerSeries (fun k => ((k + r - 1).choose k : ℝ)) (fun t => ((1 - t) ^ r)⁻¹)
    (inv_ne_zero hq.ne') hA1 k
  simp only [one_div, inv_inv] at h
  rw [h]
  split_ifs with hk
  · subst hk; simp
  · field_simp

/-- **Binomial of fixed `m`**: with `θ = p/(1 - p)`, `c(k) = C(m, k)`, `B(θ) = (1 + θ)^m - 1`,
`p₀ᴹ = (1 + θ)^{-m}` give `C(m, k) θᵏ (1 + θ)^{-m}`, which is `C(m, k) pᵏ(1 - p)^{m - k}`. -/
lemma zmPmf_binomial {m : ℕ} (hm : m ≠ 0) {t : ℝ} (ht0 : 0 < t) (k : ℕ) :
    zmPmf (fun k => (m.choose k : ℝ)) (fun t => (1 + t) ^ m - 1) (1 / (1 + t) ^ m) t k =
      (m.choose k : ℝ) * t ^ k / (1 + t) ^ m := by
  have hA : (1 + t) ^ m ≠ 0 := (pow_pos (by linarith) m).ne'
  have hA1 : (1 + t) ^ m ≠ 1 := (one_lt_pow₀ (by linarith) hm).ne'
  rw [zmPmf_powerSeries (fun k => (m.choose k : ℝ)) (fun t => (1 + t) ^ m) hA hA1 k]
  split_ifs with hk
  · subst hk; simp
  · rfl

/-- **Uncertain shape: `(N, Z)` is not sufficient.** Negative binomial counts with `θ = 1/2` and
size `r ∈ {1, 2}` equally likely (`false ↦ 1`, `true ↦ 2`), written as zero-modified laws with
`p₀ᴹ = (1/2)^r`, `B = 2^r - 1`. The counts `(1, 3)` and `(2, 2)` have the same `N = 4` and
`Z = 0`, but the posterior means of `r` differ (`5/3` and `22/13`): the factor `Π c_r(x i)`
depends on `r`. -/
theorem postMean_ne_of_uncertain_shape :
    let r : Bool → ℕ := fun b => if b then 2 else 1
    let L : Bool → (Fin 2 → ℕ) → ℝ := fun b x => ∏ i, zmPmf
      (fun k => ((k + r b - 1).choose k : ℝ)) (fun _ => (2 : ℝ) ^ r b - 1) ((1 / 2) ^ r b) (1 / 2)
      (x i)
    let pm : (Fin 2 → ℕ) → ℝ := fun x =>
      (∑ b, L b x * (r b : ℝ)) / ∑ b, L b x
    claimCount ![1, 3] = claimCount ![2, 2] ∧ zeroCount ![1, 3] = zeroCount ![2, 2] ∧
      pm ![1, 3] ≠ pm ![2, 2] := by
  intro r L pm
  refine ⟨by decide, by decide, ?_⟩
  simp only [pm, L, r, Fintype.sum_bool, Fin.prod_univ_two, zmPmf]
  norm_num [Nat.choose]

end FreqSev
end Credibility
