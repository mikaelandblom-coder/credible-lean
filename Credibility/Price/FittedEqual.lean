import Credibility.Price.FittedAgainstBest
/-!
# Correlated cohorts of equal volume: the portfolio's error with the random `τ̂²` (Finding 195) [E]

Any number `J ≥ 2` of cohorts, one noise variance `v`, one correlation `0 ≤ ρ ≤ 1`, all cohorts' errors added.

* `equal_fitted_le`: at most own experience's total or twice the best rules', whichever is larger; hence at most `max(2, 1/ρ)` times the best (`equal_fitted_le_inv`).
* `equal_fitted_le_kurtosis`: at most `1 + κ + ρ` times the best, when `q = Σ(yⱼ − ȳ)²` has `E q² ≤ ((J − 1)² + κ(J − 1))(τ² + (1 − ρ)v)²`,
  and `σ²` is known. Normal claims: `κ = 2` (`Distribution/FittedBestNormal`).

Beyond second moments both need `Regression` (for any claims law: `FittedAnyLaw`). The bounds are for the total, not for each cohort, and the constants are not sharp.
-/

open Finset Matrix MeasureTheory
open Credibility.SpreadPrice

namespace Credibility.FittedBest

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Any number of cohorts of equal volume, one common correlation -/

section Equal

/-- Noise covariance of cohorts with one noise variance `v` and one correlation `ρ`. -/
def equiNoise (v ρ : ℝ) (i j : J) : ℝ := v * ((if i = j then 1 - ρ else 0) + ρ)

lemma sum_equiNoise (v ρ : ℝ) (b d : J → ℝ) :
    ∑ i, ∑ j, b i * d j * equiNoise v ρ i j = v * ((1 - ρ) * ∑ i, b i * d i + ρ * ((∑ i, b i) * ∑ i, d i)) := by
  have h : ∀ i j, b i * d j * equiNoise v ρ i j = (if i = j then v * (1 - ρ) * (b i * d j) else 0) + v * ρ * (b i * d j) := fun i j => by
    simp only [equiNoise]; split_ifs <;> ring
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, sum_mul_sum]
  ring

/-- Weights of `yⱼ − ȳ`. -/
noncomputable def devW (j i : J) : ℝ := (if i = j then 1 else 0) - (Fintype.card J : ℝ)⁻¹

omit [DecidableEq J] in
lemma sum_dev [Nonempty J] (y : J → ℝ) : ∑ j, dev y j = 0 := by
  have : (Fintype.card J : ℝ) ≠ 0 := by positivity
  simp only [dev, sum_sub_distrib, avg, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring

lemma sum_devW [Nonempty J] (j : J) : ∑ i, devW j i = 0 := by
  have : (Fintype.card J : ℝ) ≠ 0 := by positivity
  simp only [devW, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]; field_simp; ring

lemma sum_devW_mul (j : J) (b : J → ℝ) : ∑ i, devW j i * b i = dev b j := by
  simp only [devW, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ← mul_sum, dev, avg]
  rw [div_eq_inv_mul]

lemma sum_devW_mul_devW [Nonempty J] (i j : J) : ∑ l, devW i l * devW j l = devW j i := by
  rw [sum_devW_mul, dev, avg, sum_devW, zero_div, sub_zero]

variable {P : Measure Ω} [IsProbabilityMeasure P] {m τ2 v ρ σ2 : ℝ} {L e : J → Ω → ℝ} {s : Ω → ℝ} {W : ℝ}

/-- No linear rule does better than this for one cohort. -/
lemma equal_rule_ge [Nonempty J] (H : World P m τ2 (equiNoise v ρ) L e) (hM : 0 < τ2 + v * (1 - ρ)) {d : J → ℝ} (hd : ∑ i, d i = 1) (j : J) :
    v - (1 - (Fintype.card J : ℝ)⁻¹) * (v * (1 - ρ)) ^ 2 / (τ2 + v * (1 - ρ))
      ≤ ∫ x, (∑ i, d i * (L i x + e i x) - L j x) ^ 2 ∂P := by
  rw [H.integral_rule hd, sum_equiNoise, hd]
  set h : J → ℝ := fun i => d i - if i = j then 1 else 0 with hh
  have hh0 : ∑ i, h i = 0 := by simp [hh, sum_sub_distrib, hd]
  have hd2 : ∑ i, d i * d i = 1 + 2 * h j + ∑ i, h i ^ 2 := by
    have h1 : ∀ i, d i * d i = h i ^ 2 + 2 * (if i = j then h i else 0) + if i = j then 1 else 0 := fun i => by
      simp only [hh]; split_ifs <;> ring
    simp only [h1, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]; ring
  have hcs : h j ^ 2 ≤ (1 - (Fintype.card J : ℝ)⁻¹) * ∑ i, h i ^ 2 := by
    have h1 := sum_mul_sq_le_sq_mul_sq univ (devW j) h
    have h2 : ∑ i, devW j i ^ 2 = 1 - (Fintype.card J : ℝ)⁻¹ := by
      simp only [sq]; rw [sum_devW_mul_devW]; simp [devW]
    rwa [sum_devW_mul, dev, avg, hh0, zero_div, sub_zero, h2] at h1
  set M := τ2 + v * (1 - ρ) with hMd
  set c := 1 - (Fintype.card J : ℝ)⁻¹ with hcd
  set S := ∑ i, h i ^ 2 with hS
  have c0 : 0 ≤ c := by rw [hcd, sub_nonneg]; exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos)
  have S0 : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  rw [hd2]
  have goal' : v - c * (v * (1 - ρ)) ^ 2 / M ≤ v + 2 * (v * (1 - ρ)) * h j + M * S := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hM]
    set g := v * (1 - ρ)
    -- `c g² + 2 g M h + M² S ≥ 0`, from `h² ≤ c S`
    have : 0 ≤ c * g ^ 2 + 2 * g * M * h j + M ^ 2 * S := by
      rcases c0.eq_or_lt with h0 | h0
      · rw [← h0, zero_mul] at hcs
        have : h j = 0 := by simpa using le_antisymm hcs (sq_nonneg _)
        rw [this, ← h0]; nlinarith [mul_nonneg (sq_nonneg M) S0]
      · have h3 : c * (c * g ^ 2 + 2 * g * M * h j + M ^ 2 * S) = (c * g + M * h j) ^ 2 + M ^ 2 * (c * S - h j ^ 2) := by ring
        refine nonneg_of_mul_nonneg_right (a := c) ?_ h0
        rw [h3]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))
    nlinarith
  refine goal'.trans (le_of_eq ?_)
  rw [hMd]; ring

/-- All cohorts together: no table of weights does better than this. -/
lemma equal_rules_ge [Nonempty J] (H : World P m τ2 (equiNoise v ρ) L e) (hM : 0 < τ2 + v * (1 - ρ)) {d : J → J → ℝ} (hd : ∀ j, ∑ i, d j i = 1) :
    Fintype.card J * v - (Fintype.card J - 1) * (v * (1 - ρ)) * (v * (1 - ρ) / (τ2 + v * (1 - ρ)))
      ≤ ∑ j, ∫ x, (∑ i, d j i * (L i x + e i x) - L j x) ^ 2 ∂P := by
  have hJ : (Fintype.card J : ℝ) ≠ 0 := by positivity
  refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ => equal_rule_ge H hM (hd j) j)
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- What the claims' law must give beyond second moments, equal volumes: given the differences between the cohorts and `s`, the best rule's error in those
differences has mean zero. True for normal claims (`Distribution/FittedBestNormal`). -/
def Regression (P : Measure Ω) (β : ℝ) (L e : J → Ω → ℝ) (s : Ω → ℝ) : Prop :=
  ∀ j, P[fun x => dev (fun i => e i x) j - β * dev (fun i => L i x + e i x) j |
    MeasurableSpace.comap (fun x => (dev (fun i => L i x + e i x), s x)) inferInstance] =ᵐ[P] 0

/-- The total loss of the fitted rate, exactly, as own experience's loss and what the random factor adds. -/
lemma equal_loss [Nonempty J] (hJ : 2 ≤ Fintype.card J) (H : World P m τ2 (equiNoise v ρ) L e) (hW : 0 < W) (hσ : 0 < σ2) (hv : v = σ2 / W)
    (ms : Measurable s) (hs : ∀ x, 0 ≤ s x) {β : ℝ} (hreg : Regression P β L e s) :
    let φ : Ω → ℝ := fun x => s x / σ2 * ((Fintype.card J - 1) * v)
      / max (∑ i, dev (fun i => L i x + e i x) i ^ 2) (s x / σ2 * ((Fintype.card J - 1) * v))
    let C : Ω → ℝ := fun x => ∑ j, dev (fun i => e i x) j * dev (fun i => L i x + e i x) j
    let S : Ω → ℝ := fun x => ∑ i, dev (fun i => L i x + e i x) i ^ 2
    Integrable C P ∧ Integrable S P ∧ Measurable S ∧ ∫ x, S x ∂P = (Fintype.card J - 1) * (τ2 + v * (1 - ρ)) ∧
    Integrable (fun x => ∑ j, e j x ^ 2) P ∧ ∫ x, ∑ j, e j x ^ 2 ∂P = Fintype.card J * v ∧
    ∫ x, φ x * C x ∂P = β * ∫ x, φ x * S x ∂P ∧
    ∑ j, ∫ x, (fitted (fun _ => W) (s x) (fun i => L i x + e i x) j - L j x) ^ 2 ∂P
      = ∫ x, (∑ j, e j x ^ 2 - 2 * φ x * C x + φ x ^ 2 * S x) ∂P := by
  intro φ C S
  have hn : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have hv0 : 0 < v := hv ▸ div_pos hσ hW
  set n : ℝ := Fintype.card J - 1 with hnd
  have hnv : 0 < n * v := mul_pos (by rw [hnd]; linarith) hv0
  let Y : J → Ω → ℝ := fun j x => dev (fun i => L i x + e i x) j
  let R : J → Ω → ℝ := fun j x => dev (fun i => e i x) j
  have eY : ∀ j, Y j = World.lin m L e (devW j) (devW j) := fun j => by
    funext x
    have h1 : ∑ i, devW j i * (L i x - m) = ∑ i, devW j i * L i x := by simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_devW, zero_mul, sub_zero]
    simp only [Y, World.lin, h1, ← sum_add_distrib, ← mul_add]; exact (sum_devW_mul j _).symm
  have eR : ∀ j, R j = World.lin m L e 0 (devW j) := fun j => by
    funext x; simp only [R, World.lin, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, sum_devW_mul]
  have mY : ∀ j, MemLp (Y j) 2 P := fun j => eY j ▸ H.memLp_lin _ _
  have mR : ∀ j, MemLp (R j) 2 P := fun j => eR j ▸ H.memLp_lin _ _
  have measY : ∀ j, Measurable (Y j) := fun j => eY j ▸ H.measurable_lin _ _
  have iC : Integrable C P := integrable_finsetSum _ fun j _ => (mR j).integrable_mul (mY j)
  have iS : Integrable S P := integrable_finsetSum _ fun j _ => (mY j).integrable_sq
  have mS : Measurable S := Finset.measurable_sum _ fun j _ => (measY j).pow_const 2
  have mφ : Measurable φ := ((ms.div_const _).mul_const _).div (mS.max ((ms.div_const _).mul_const _))
  have S0 : ∀ x, 0 ≤ S x := fun x => sum_nonneg fun i _ => sq_nonneg _
  have bφ : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
    have := phi_mem hnv.le hnv (div_nonneg (hs x) hσ.le) (S0 x)
    rw [div_self hnv.ne'] at this
    rw [Real.norm_of_nonneg this.1]; exact this.2
  refine ⟨iC, iS, mS, ?_, integrable_finsetSum _ fun j _ => (H.meme j).integrable_sq, ?_, ?_, ?_⟩
  · have h1 : ∀ j, ∫ x, Y j x ^ 2 ∂P = (τ2 + v * (1 - ρ)) * devW j j := fun j => by
      simp only [sq, eY]; rw [H.integral_lin_lin, sum_equiNoise, sum_devW_mul_devW, sum_devW]; ring
    change ∫ x, ∑ i, Y i x ^ 2 ∂P = _
    rw [integral_finsetSum _ fun j _ => (mY j).integrable_sq]
    simp only [h1, devW, ite_true, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have : (Fintype.card J : ℝ) ≠ 0 := by positivity
    rw [hnd]; field_simp
  · rw [integral_finsetSum _ fun j _ => (H.meme j).integrable_sq]
    have h1 : ∀ j, ∫ x, e j x ^ 2 ∂P = v := fun j => by simp only [sq]; rw [H.cove, equiNoise, ite_eq_left rfl]; ring
    simp only [h1, sum_const, card_univ, nsmul_eq_mul]
  · -- the regression, cohort by cohort
    have i1 : ∀ j, Integrable (fun x => φ x * (R j x * Y j x)) P := fun j =>
      ((mR j).integrable_mul (mY j)).bdd_mul mφ.aestronglyMeasurable (.of_forall bφ)
    have i2 : ∀ j, Integrable (fun x => φ x * Y j x ^ 2) P := fun j => (mY j).integrable_sq.bdd_mul mφ.aestronglyMeasurable (.of_forall bφ)
    have h0 : ∀ j, ∫ x, φ x * (R j x * Y j x) ∂P = β * ∫ x, φ x * Y j x ^ 2 ∂P := fun j => by
      let h : (J → ℝ) × ℝ → ℝ := fun z => z.2 / σ2 * (n * v) / max (∑ i, z.1 i ^ 2) (z.2 / σ2 * (n * v)) * z.1 j
      have mh : Measurable h := by fun_prop
      have e1 : ∀ x, h (fun i => Y i x, s x) * (R j x - β * Y j x) = φ x * (R j x * Y j x) - β * (φ x * Y j x ^ 2) := fun x => by
        simp only [h, φ, Y]; ring
      have := integral_comp_mul_eq_zero ((Measurable.of_eval measY : Measurable fun x i => Y i x).prodMk ms) (hreg j)
        (((mR j).integrable one_le_two).sub (((mY j).integrable one_le_two).const_mul _)) mh
        (by
          change Integrable (fun x => h (fun i => Y i x, s x) * (R j x - β * Y j x)) P
          simp only [e1]; exact (i1 j).sub ((i2 j).const_mul _))
      change ∫ x, h (fun i => Y i x, s x) * (R j x - β * Y j x) ∂P = 0 at this
      simp only [e1] at this
      rw [integral_sub (i1 j) ((i2 j).const_mul _), integral_const_mul] at this
      linarith
    have e1 : ∀ x, φ x * C x = ∑ j, φ x * (R j x * Y j x) := fun x => mul_sum _ _ _
    have e2 : ∀ x, φ x * S x = ∑ j, φ x * Y j x ^ 2 := fun x => mul_sum _ _ _
    simp only [e1, e2]
    rw [integral_finsetSum _ fun j _ => i1 j, integral_finsetSum _ fun j _ => i2 j, mul_sum]
    exact sum_congr rfl fun j _ => h0 j
  · have e1 : ∀ j x, fitted (fun _ => W) (s x) (fun i => L i x + e i x) j - L j x = e j x - φ x * Y j x := fun j x => by
      rw [fitted_equal hJ hW (hs x)]
      have f1 : (Fintype.card J - 1 : ℝ) * (s x / W) = s x / σ2 * (n * v) := by rw [hv, hnd]; field_simp
      rw [f1]; simp only [φ, Y]; ring
    have m1 : ∀ j, MemLp (fun x => e j x - φ x * Y j x) 2 P := fun j =>
      (H.meme j).sub ((mY j).of_le (mφ.mul (measY j)).aestronglyMeasurable (.of_forall fun x => by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (bφ x)))
    simp only [e1]
    rw [← integral_finsetSum _ fun j _ => (m1 j).integrable_sq]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h1 : C x = ∑ j, e j x * Y j x := by
      simp only [C, dev, sub_mul, sum_sub_distrib, ← mul_sum]
      have := sum_dev fun i => L i x + e i x
      simp only [dev, sum_sub_distrib] at this
      rw [this, mul_zero, sub_zero]
      exact sum_congr rfl fun j _ => rfl
    change ∑ j, (e j x - φ x * Y j x) ^ 2 = ∑ j, e j x ^ 2 - 2 * φ x * C x + φ x ^ 2 * ∑ j, Y j x ^ 2
    rw [h1, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring

/-- **Any number of correlated cohorts of equal volume: the portfolio's error with the random `τ̂²` is at most own experience's or twice the best
rules', whichever is larger.** One noise variance `v = σ²/W`, one correlation `0 ≤ ρ ≤ 1`, `s` with mean at most `σ²`. `d` is any table of weights. -/
theorem equal_fitted_le [Nonempty J] (hJ : 2 ≤ Fintype.card J) (H : World P m τ2 (equiNoise v ρ) L e) (hW : 0 < W) (hσ : 0 < σ2) (hv : v = σ2 / W)
    (hτ : 0 < τ2) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ms : Measurable s) (hs : ∀ x, 0 ≤ s x) (is : Integrable s P) (hsσ : ∫ x, s x ∂P ≤ σ2)
    (hreg : Regression P (v * (1 - ρ) / (τ2 + v * (1 - ρ))) L e s) {d : J → J → ℝ} (hd : ∀ j, ∑ i, d j i = 1) :
    ∑ j, ∫ x, (fitted (fun _ => W) (s x) (fun i => L i x + e i x) j - L j x) ^ 2 ∂P
      ≤ max (Fintype.card J * v) (2 * ∑ j, ∫ x, (∑ i, d j i * (L i x + e i x) - L j x) ^ 2 ∂P) := by
  obtain ⟨iC, iS, mS, -, iO, hO, hC, hE⟩ := equal_loss hJ H hW hσ hv ms hs hreg
  have hn : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have hv0 : 0 < v := hv ▸ div_pos hσ hW
  have hn1 : 0 < (Fintype.card J : ℝ) - 1 := by linarith
  have hnv : 0 < ((Fintype.card J : ℝ) - 1) * v := mul_pos hn1 hv0
  have hg : 0 ≤ v * (1 - ρ) := mul_nonneg hv0.le (by linarith)
  have hM : 0 < τ2 + v * (1 - ρ) := by linarith
  rw [hE]
  refine (integral_shrink_loss_le hnv.le hnv (fun x => div_nonneg (hs x) hσ.le) (fun x => sum_nonneg fun i _ => sq_nonneg _) (ms.div_const _) mS iO iC iS
    (is.div_const _) (by rw [integral_div]; exact div_le_one_of_le₀ hsσ hσ.le) hC).trans ?_
  rw [hO]
  set β := v * (1 - ρ) / (τ2 + v * (1 - ρ)) with hβ
  have β0 : 0 ≤ β := div_nonneg hg hM.le
  have hB := equal_rules_ge H hM hd
  rw [← hβ] at hB
  have e1 : (((Fintype.card J : ℝ) - 1) * v) ^ 2 / (((Fintype.card J : ℝ) - 1) * v) = ((Fintype.card J : ℝ) - 1) * v := by field_simp
  rw [e1]
  rcases le_total (((Fintype.card J : ℝ) - 1) * v - 2 * (((Fintype.card J : ℝ) - 1) * v) * β) 0 with h | h
  · rw [max_eq_left h, add_zero]; exact le_max_left _ _
  · rw [max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    have h2 : 0 ≤ ((Fintype.card J : ℝ) - 1) * v * β * ρ := by positivity
    nlinarith

/-- **So with a correlation `ρ > 0` the portfolio's error is at most `max(2, 1/ρ)` times the best rules', for any number of cohorts.** -/
theorem equal_fitted_le_inv [Nonempty J] (hJ : 2 ≤ Fintype.card J) (H : World P m τ2 (equiNoise v ρ) L e) (hW : 0 < W) (hσ : 0 < σ2) (hv : v = σ2 / W)
    (hτ : 0 < τ2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ms : Measurable s) (hs : ∀ x, 0 ≤ s x) (is : Integrable s P) (hsσ : ∫ x, s x ∂P ≤ σ2)
    (hreg : Regression P (v * (1 - ρ) / (τ2 + v * (1 - ρ))) L e s) {d : J → J → ℝ} (hd : ∀ j, ∑ i, d j i = 1) :
    ∑ j, ∫ x, (fitted (fun _ => W) (s x) (fun i => L i x + e i x) j - L j x) ^ 2 ∂P
      ≤ max 2 (1 / ρ) * ∑ j, ∫ x, (∑ i, d j i * (L i x + e i x) - L j x) ^ 2 ∂P := by
  have hn : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have hv0 : 0 < v := hv ▸ div_pos hσ hW
  have hg : 0 ≤ v * (1 - ρ) := mul_nonneg hv0.le (by linarith)
  have hM : 0 < τ2 + v * (1 - ρ) := by linarith
  have hB := equal_rules_ge H hM hd
  have hβ1 : v * (1 - ρ) / (τ2 + v * (1 - ρ)) ≤ 1 := div_le_one_of_le₀ (by linarith) hM.le
  refine (equal_fitted_le hJ H hW hσ hv hτ hρ.le hρ1 ms hs is hsσ hreg hd).trans ?_
  set B := ∑ j, ∫ x, (∑ i, d j i * (L i x + e i x) - L j x) ^ 2 ∂P with hBd
  have B0 : 0 ≤ B := sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  refine max_le ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) B0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) B0)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hρ]
  have h1 := mul_le_mul_of_nonneg_left hβ1 (mul_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card J - 1) hg)
  have h2 : 0 ≤ v * (1 - ρ) := hg
  nlinarith

/-- Pointwise: the random factor `φ = nv/max(q, nv)` against the best one `(1 − ρ)v/M`. -/
lemma factor_dist {n v M ρ κ q : ℝ} (hn : 0 < n) (hv : 0 < v) (hM : 0 < M) (hρ : 0 ≤ ρ) (hgM : (1 - ρ) * v ≤ M) (hκ : 0 < κ)
    (hq : 0 ≤ q) (hρ1 : ρ ≤ 1) :
    q * (n * v / max q (n * v) - (1 - ρ) * v / M) ^ 2
      ≤ (κ + ρ) / κ * (v / n) * (q / M - n) ^ 2 + (κ + ρ) * ρ * v * (q / M) := by
  obtain ⟨p, hp⟩ : ∃ p, p = v / M := ⟨_, rfl⟩
  have p0 : 0 < p := hp ▸ div_pos hv hM
  have hvp : v = p * M := by rw [hp]; field_simp
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = q / M := ⟨_, rfl⟩
  rw [← hQd]
  have Q0 : 0 ≤ Q := hQd ▸ div_nonneg hq hM.le
  have hqQ : q = Q * M := by rw [hQd]; field_simp
  set φ := n * v / max q (n * v) with hφd
  have hφ : φ = n * p / max Q (n * p) := by
    rw [hφd, hqQ, hvp, show n * (p * M) = n * p * M by ring, ← max_mul_of_nonneg _ _ hM.le, mul_div_mul_right _ _ hM.ne']
  have hβ : (1 - ρ) * v / M = (1 - ρ) * p := by rw [hp]; ring
  have hgp : (1 - ρ) * p ≤ 1 := by rw [← hβ]; exact div_le_one_of_le₀ hgM hM.le
  rw [hβ]
  set φ0 := min 1 p with hφ0
  have hnp : 0 < n * p := mul_pos hn p0
  have A : Q * (φ - φ0) ^ 2 ≤ p / n * (Q - n) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn, hφ, hφ0]
    rcases le_total Q (n * p) with h | h <;> rcases le_total p 1 with h1 | h1
    · rw [max_eq_right h, div_self hnp.ne', min_eq_right h1]
      have h2 : n * (1 - p) ≤ n - Q := by linarith
      have h3 : (n * (1 - p)) ^ 2 ≤ (n - Q) ^ 2 := pow_le_pow_left₀ (mul_nonneg hn.le (by linarith)) h2 2
      have h4 := mul_le_mul_of_nonneg_left h3 p0.le
      have h5 := mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg (1 - p)) hn.le)
      nlinarith
    · rw [max_eq_right h, div_self hnp.ne', min_eq_left h1]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]; positivity
    · have Qp : 0 < Q := hnp.trans_le h
      rw [max_eq_left h, min_eq_right h1]
      have : Q * (n * p / Q - p) ^ 2 * n = p * (Q - n) ^ 2 * (n * p / Q) := by field_simp; ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ h Qp.le)
    · have Qp : 0 < Q := hnp.trans_le h
      rw [max_eq_left h, min_eq_left h1]
      have : Q * (n * p / Q - 1) ^ 2 * n = (Q - n * p) ^ 2 * (n / Q) := by field_simp; ring
      rw [this]
      have h2 : n ≤ n * p := le_mul_of_one_le_right hn.le h1
      have h3 : (Q - n * p) ^ 2 ≤ (Q - n) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h4 : n / Q ≤ 1 := div_le_one_of_le₀ (by linarith) Qp.le
      calc _ ≤ (Q - n) ^ 2 * p := mul_le_mul h3 (h4.trans h1) (by positivity) (sq_nonneg _)
        _ = _ := by ring
  have B : (φ0 - (1 - ρ) * p) ^ 2 ≤ ρ ^ 2 * p := by
    rcases le_total p 1 with h1 | h1
    · rw [hφ0, min_eq_right h1]
      have : (p - (1 - ρ) * p) ^ 2 = ρ ^ 2 * p * p := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) h1
    · rw [hφ0, min_eq_left h1]
      have h2 : 1 - (1 - ρ) * p ≤ ρ := by nlinarith
      calc _ ≤ ρ ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
        _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) h1
  have C : (φ - (1 - ρ) * p) ^ 2 ≤ (κ + ρ) / κ * (φ - φ0) ^ 2 + (κ + ρ) * ρ * p := by
    set x := φ - φ0
    set y := φ0 - (1 - ρ) * p
    have h1 : φ - (1 - ρ) * p = x + y := by simp only [x, y]; ring
    rw [h1]
    rcases hρ.eq_or_lt with h0 | h0
    · have : y = 0 := by
        have hy : y ^ 2 ≤ ρ ^ 2 * p := B
        rw [← h0] at hy
        have h1 : y ^ 2 = 0 := le_antisymm (by linarith [show (0 : ℝ) ^ 2 * p = 0 by ring]) (sq_nonneg _)
        exact pow_eq_zero_iff two_ne_zero |>.1 h1
      rw [this, ← h0]; simp [hκ.ne']
    · have h2 : (κ + ρ) / κ * x ^ 2 + (κ + ρ) / ρ * y ^ 2 - (x + y) ^ 2 = (ρ * x - κ * y) ^ 2 / (κ * ρ) := by field_simp; ring
      have h3 : 0 ≤ (ρ * x - κ * y) ^ 2 / (κ * ρ) := by positivity
      have h4 : (κ + ρ) / ρ * y ^ 2 ≤ (κ + ρ) / ρ * (ρ ^ 2 * p) := mul_le_mul_of_nonneg_left B (by positivity)
      have h5 : (κ + ρ) / ρ * (ρ ^ 2 * p) = (κ + ρ) * ρ * p := by field_simp
      linarith
  have h1 := mul_le_mul_of_nonneg_left C Q0
  have h2 := mul_le_mul_of_nonneg_left A (by positivity : 0 ≤ (κ + ρ) / κ)
  have h3 := mul_le_mul_of_nonneg_left (show Q * (φ - (1 - ρ) * p) ^ 2 ≤ (κ + ρ) / κ * (p / n * (Q - n) ^ 2) + (κ + ρ) * ρ * p * Q by nlinarith) hM.le
  rw [hqQ]
  calc _ = M * (Q * (φ - (1 - ρ) * p) ^ 2) := by ring
    _ ≤ _ := h3
    _ = _ := by rw [hvp]; ring

/-- **With a spread that is not too heavy-tailed the factor is the same for any number of cohorts, uncorrelated ones too**: if the mean square of
`q = Σ(yⱼ − ȳ)²` is at most `(J − 1)² + κ(J − 1)` times `(τ² + (1 − ρ)v)²` (normal claims: `κ = 2`), the portfolio's error is at most `1 + κ + ρ` times the
best rules'. Noise variance known. -/
theorem equal_fitted_le_kurtosis [Nonempty J] (hJ : 2 ≤ Fintype.card J) (H : World P m τ2 (equiNoise v ρ) L e) (hW : 0 < W) (hσ : 0 < σ2)
    (hv : v = σ2 / W) (hτ : 0 < τ2) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {κ : ℝ} (hκ : 0 < κ)
    (iq : Integrable (fun x => (∑ i, dev (fun i => L i x + e i x) i ^ 2) ^ 2) P)
    (hq : ∫ x, (∑ i, dev (fun i => L i x + e i x) i ^ 2) ^ 2 ∂P
      ≤ (((Fintype.card J : ℝ) - 1) ^ 2 + κ * (Fintype.card J - 1)) * (τ2 + v * (1 - ρ)) ^ 2)
    (hreg : Regression P (v * (1 - ρ) / (τ2 + v * (1 - ρ))) L e fun _ => σ2) {d : J → J → ℝ} (hd : ∀ j, ∑ i, d j i = 1) :
    ∑ j, ∫ x, (fitted (fun _ => W) σ2 (fun i => L i x + e i x) j - L j x) ^ 2 ∂P
      ≤ (1 + κ + ρ) * ∑ j, ∫ x, (∑ i, d j i * (L i x + e i x) - L j x) ^ 2 ∂P := by
  obtain ⟨iC, iS, mS, hS, iO, hO, hC, hE⟩ := equal_loss hJ H hW hσ hv (measurable_const (a := σ2)) (fun _ => hσ.le) hreg
  have hn : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have hv0 : 0 < v := hv ▸ div_pos hσ hW
  have hg : 0 ≤ v * (1 - ρ) := mul_nonneg hv0.le (by linarith)
  have hM : 0 < τ2 + v * (1 - ρ) := by linarith
  have hB := equal_rules_ge H hM hd
  rw [hE]
  simp only [div_self hσ.ne', one_mul] at hC hE ⊢
  set S : Ω → ℝ := fun x => ∑ i, dev (fun i => L i x + e i x) i ^ 2 with hSd
  set C : Ω → ℝ := fun x => ∑ j, dev (fun i => e i x) j * dev (fun i => L i x + e i x) j with hCd
  set M := τ2 + v * (1 - ρ) with hMd
  set β := v * (1 - ρ) / M with hβ
  have hJn : (Fintype.card J : ℝ) = (Fintype.card J - 1) + 1 := by ring
  set n : ℝ := Fintype.card J - 1 with hnd
  have hn0 : 0 < n := by rw [hnd]; linarith
  have hnv : 0 < n * v := mul_pos hn0 hv0
  have hβ1 : β ≤ 1 := div_le_one_of_le₀ (by linarith) hM.le
  set φ : Ω → ℝ := fun x => n * v / max (S x) (n * v) with hφd
  have S0 : ∀ x, 0 ≤ S x := fun x => sum_nonneg fun i _ => sq_nonneg _
  have mφ : Measurable φ := measurable_const.div (mS.max measurable_const)
  have bφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => by
    have := phi_mem hnv.le hnv zero_le_one (S0 x)
    simpa [div_self hnv.ne'] using this
  have nφ : ∀ x, ‖φ x‖ ≤ 1 := fun x => by rw [Real.norm_of_nonneg (bφ x).1]; exact (bφ x).2
  have i1 : Integrable (fun x => φ x * C x) P := iC.bdd_mul mφ.aestronglyMeasurable (.of_forall nφ)
  have i2 : Integrable (fun x => φ x * S x) P := iS.bdd_mul mφ.aestronglyMeasurable (.of_forall nφ)
  have i3 : Integrable (fun x => φ x ^ 2 * S x) P := iS.bdd_mul (c := 1) (mφ.pow_const 2).aestronglyMeasurable (.of_forall fun x => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (nφ x))
  -- the loss is the best rules' plus the price of the random factor
  have e1 : ∫ x, (∑ j, e j x ^ 2 - 2 * φ x * C x + φ x ^ 2 * S x) ∂P
      = Fintype.card J * v - β ^ 2 * (n * M) + ∫ x, S x * (φ x - (1 - ρ) * v / M) ^ 2 ∂P := by
    have a1 : ∀ x, ∑ j, e j x ^ 2 - 2 * φ x * C x + φ x ^ 2 * S x = ∑ j, e j x ^ 2 + (φ x ^ 2 * S x - 2 * (φ x * C x)) := fun x => by ring
    have a2 : ∀ x, S x * (φ x - (1 - ρ) * v / M) ^ 2 = β ^ 2 * S x + (φ x ^ 2 * S x - 2 * β * (φ x * S x)) := fun x => by rw [hβ]; ring
    simp only [a1, a2]
    have b1 : Integrable (fun x => φ x ^ 2 * S x - 2 * (φ x * C x)) P := i3.sub (i1.const_mul 2)
    have b2 : Integrable (fun x => φ x ^ 2 * S x - 2 * β * (φ x * S x)) P := i3.sub (i2.const_mul _)
    rw [integral_add iO b1, integral_sub i3 (i1.const_mul 2), integral_add (iS.const_mul _) b2, integral_sub i3 (i2.const_mul _)]
    simp only [integral_const_mul]
    rw [hO, hS, hC]; ring
  rw [e1]
  have i4 : Integrable (fun x => (S x / M - n) ^ 2) P := by
    have : ∀ x, (S x / M - n) ^ 2 = S x ^ 2 / M ^ 2 - 2 * n / M * S x + n ^ 2 := fun x => by ring_nf
    simp only [this]; exact ((iq.div_const _).sub (iS.const_mul _)).add (integrable_const _)
  have h4 : ∫ x, (S x / M - n) ^ 2 ∂P ≤ κ * n := by
    have : ∀ x, (S x / M - n) ^ 2 = (S x ^ 2 / M ^ 2 - 2 * n / M * S x) + n ^ 2 := fun x => by ring_nf
    simp only [this]
    have b1 : Integrable (fun x => S x ^ 2 / M ^ 2 - 2 * n / M * S x) P := (iq.div_const _).sub (iS.const_mul _)
    rw [integral_add b1 (integrable_const _), integral_sub (iq.div_const _) (iS.const_mul _), integral_div, integral_const_mul, hS]
    simp only [integral_const, probReal_univ, one_smul]
    have : (∫ x, S x ^ 2 ∂P) / M ^ 2 ≤ n ^ 2 + κ * n := by rw [div_le_iff₀ (by positivity)]; exact hq
    have e : 2 * n / M * (n * M) = 2 * n ^ 2 := by field_simp
    linarith
  have h5 : ∫ x, S x * (φ x - (1 - ρ) * v / M) ^ 2 ∂P ≤ (κ + ρ) * (v * (1 + n * ρ)) := by
    have c1 : Integrable (fun x => (κ + ρ) / κ * (v / n) * (S x / M - n) ^ 2) P := i4.const_mul _
    have c2 : Integrable (fun x => (κ + ρ) * ρ * v * (S x / M)) P := (iS.div_const _).const_mul _
    refine (integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (S0 x) (sq_nonneg _)) (c1.add c2) (.of_forall fun x =>
      factor_dist hn0 hv0 hM hρ (by rw [hMd]; linarith) hκ (S0 x) hρ1)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add c1 c2, integral_const_mul, integral_const_mul, integral_div, hS]
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (κ + ρ) / κ * (v / n))
    have e2 : (κ + ρ) / κ * (v / n) * (κ * n) = (κ + ρ) * v := by field_simp
    have e3 : (κ + ρ) * ρ * v * (n * M / M) = (κ + ρ) * ρ * v * n := by field_simp
    rw [e3]; rw [e2] at h6; linarith
  have e4 : β ^ 2 * (n * M) = n * (v * (1 - ρ)) * β := by rw [hβ]; field_simp
  rw [e4]
  set B := ∑ j, ∫ x, (∑ i, d j i * (L i x + e i x) - L j x) ^ 2 ∂P
  have h7 : v * (1 + n * ρ) ≤ B := by
    have := mul_le_mul_of_nonneg_left hβ1 (mul_nonneg hn0.le hg)
    rw [hJn] at hB
    nlinarith
  have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ κ + ρ)
  linarith

end Equal

end Credibility.FittedBest
