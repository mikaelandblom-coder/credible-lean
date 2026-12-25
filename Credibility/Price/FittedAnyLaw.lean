import Credibility.Price.FittedTwo
import Credibility.Price.FittedEqual
/-!
# The random `τ̂²` for any claims law with a variance (Finding 195) [E]

`two_fitted_le` and `equal_fitted_le` need an assumption (`hreg`) that normal claims meet and independent right-skewed claims do not. Without it, first and
second moments only (`s` may depend on the claims in any way):

* `two_fitted_le_anyLaw`: two cohorts, any volumes and any noise covariance: at most `2(1 + w₂/(w₁ + w₂)) < 4` times own experience's error.
* `equal_fitted_le_anyLaw`: equal volumes, any `J` and any noise covariances: the portfolio's error is at most `2(2J − 1)v < 4Jv`.
* `equal_fitted_le_anyLaw_inv`: with one correlation `ρ > 0`: less than `4/ρ` times the best rules'. Useful only when `ρ` is not small.
-/

open Finset Matrix MeasureTheory
open Credibility.SpreadPrice

namespace Credibility.FittedBest

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m τ2 σ2 : ℝ} {N : J → J → ℝ} {L e : J → Ω → ℝ} {s : Ω → ℝ}

/-- The fit never moves the rates by more than a set part of the estimated noise. -/
lemma moved_le {A S : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) : (A / max S A) ^ 2 * S ≤ A := by
  rcases hA.eq_or_lt with rfl | h
  · simp
  have hm : 0 < max S A := lt_max_of_lt_right h
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 : S * A ≤ max S A ^ 2 := by nlinarith [le_max_left S A, le_max_right S A]
  nlinarith

/-- **Two cohorts, any claims law with a variance, any volumes and noise covariance**: Bühlmann–Straub with its own random `τ̂²` has at most
`2(1 + w₂/(w₁ + w₂)) < 4` times own experience's error `σ²/w₁`. -/
theorem two_fitted_le_anyLaw {i k : J} {w : J → ℝ} (H : World P m τ2 N L e) (hik : i ≠ k) (hU : (univ : Finset J) = {i, k}) (hw : ∀ j, 0 < w j)
    (ha : N i i = σ2 / w i) (hs : ∀ x, 0 ≤ s x) (is : Integrable s P) (hsσ : ∫ x, s x ∂P ≤ σ2) :
    ∫ x, (fitted w (s x) (fun j => L j x + e j x) i - L i x) ^ 2 ∂P ≤ 2 * (1 + w k / (w i + w k)) * (σ2 / w i) := by
  have hi := hw i
  have hk := hw k
  have hp : ∀ x, (fitted w (s x) (fun j => L j x + e j x) i - L i x) ^ 2 ≤ 2 * e i x ^ 2 + 2 * (w k / (w i + w k) / w i) * s x := fun x => by
    rw [fitted_two hik hU hw (hs x)]
    set D := L i x + e i x - (L k x + e k x)
    have hA : 0 ≤ s x / w i + s x / w k := add_nonneg (div_nonneg (hs x) hi.le) (div_nonneg (hs x) hk.le)
    have h1 := moved_le hA (sq_nonneg D)
    have e1 : s x / w i = w k / (w i + w k) * (s x / w i + s x / w k) := by field_simp; ring
    set A := s x / w i + s x / w k with hAd
    set r := w k / (w i + w k) with hr
    have e3 : r / w i * s x = r * (r * A) := by rw [← e1]; ring
    rw [e1, mul_assoc 2, e3]
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
    have e2 : L i x + e i x - r * A / max (D ^ 2) A * D - L i x = e i x - r * (A / max (D ^ 2) A) * D := by ring
    rw [e2]
    nlinarith [sq_nonneg (e i x + r * (A / max (D ^ 2) A) * D)]
  have i1 : Integrable (fun x => 2 * e i x ^ 2) P := (H.meme i).integrable_sq.const_mul 2
  refine (integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) (i1.add (is.const_mul (2 * (w k / (w i + w k) / w i)))) (.of_forall hp)).trans ?_
  have hO : ∫ x, e i x ^ 2 ∂P = σ2 / w i := by simp only [sq]; rw [H.cove, ha]
  simp only [Pi.add_apply]
  rw [integral_add i1 (is.const_mul _), integral_const_mul, integral_const_mul, hO]
  have := mul_le_mul_of_nonneg_left hsσ (by positivity : 0 ≤ 2 * (w k / (w i + w k) / w i))
  refine (add_le_add_right this _).trans (le_of_eq ?_)
  ring

/-- **Equal volumes, any number of cohorts, any claims law with a variance and any noise covariances**: the portfolio's error with the random `τ̂²` is
at most `2(2J − 1)v < 4Jv`, four times own experience's. -/
theorem equal_fitted_le_anyLaw {W v : ℝ} (hJ : 2 ≤ Fintype.card J) (H : World P m τ2 N L e) (hN : ∀ j, N j j = v) (hW : 0 < W)
    (hv : v = σ2 / W) (ms : Measurable s) (hs : ∀ x, 0 ≤ s x) (is : Integrable s P) (hsσ : ∫ x, s x ∂P ≤ σ2) :
    ∑ j, ∫ x, (fitted (fun _ => W) (s x) (fun i => L i x + e i x) j - L j x) ^ 2 ∂P ≤ 2 * (2 * Fintype.card J - 1) * v := by
  have hn : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  set n : ℝ := Fintype.card J - 1 with hnd
  have hn0 : 0 ≤ n := by rw [hnd]; linarith
  let f : J → Ω → ℝ := fun j x => fitted (fun _ => W) (s x) (fun i => L i x + e i x) j - L j x
  let g : Ω → ℝ := fun x => 2 * ∑ j, e j x ^ 2 + 2 * (n / W) * s x
  have hA : ∀ x, 0 ≤ n * (s x / W) := fun x => mul_nonneg hn0 (div_nonneg (hs x) hW.le)
  have hf : ∀ j x, f j x = e j x - n * (s x / W) / max (∑ i, dev (fun i => L i x + e i x) i ^ 2) (n * (s x / W)) * dev (fun i => L i x + e i x) j :=
    fun j x => by simp only [f]; rw [fitted_equal hJ hW (hs x)]; ring
  have hp : ∀ x, ∑ j, f j x ^ 2 ≤ g x := fun x => by
    have h1 := moved_le (hA x) (sum_nonneg fun i _ => sq_nonneg (dev (fun i => L i x + e i x) i) : 0 ≤ ∑ i, dev (fun i => L i x + e i x) i ^ 2)
    simp only [hf]
    set φ := n * (s x / W) / max (∑ i, dev (fun i => L i x + e i x) i ^ 2) (n * (s x / W))
    have h2 : ∑ j, (e j x - φ * dev (fun i => L i x + e i x) j) ^ 2 ≤ ∑ j, (2 * e j x ^ 2 + 2 * (φ ^ 2 * dev (fun i => L i x + e i x) j ^ 2)) :=
      sum_le_sum fun j _ => by nlinarith [sq_nonneg (e j x + φ * dev (fun i => L i x + e i x) j)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h2
    have e1 : 2 * (n / W) * s x = 2 * (n * (s x / W)) := by ring
    simp only [g]; rw [e1]; linarith
  have iO : Integrable (fun x => 2 * ∑ j, e j x ^ 2) P := (integrable_finsetSum _ fun j _ => (H.meme j).integrable_sq).const_mul 2
  have ig : Integrable g P := iO.add (is.const_mul _)
  have mf : ∀ j, Measurable (f j) := fun j => by
    have mL := H.measL
    have me := H.mease
    have : f j = fun x => _ := funext (hf j)
    rw [this]; simp only [dev, avg]; fun_prop
  have i1 : ∀ j, Integrable (fun x => f j x ^ 2) P := fun j =>
    ig.mono' ((mf j).pow_const 2).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (single_le_sum (f := fun j => f j x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans (hp x))
  change ∑ j, ∫ x, f j x ^ 2 ∂P ≤ _
  rw [← integral_finsetSum _ fun j _ => i1 j]
  refine (integral_mono (integrable_finsetSum _ fun j _ => i1 j) ig hp).trans ?_
  have hO : ∫ x, ∑ j, e j x ^ 2 ∂P = Fintype.card J * v := by
    rw [integral_finsetSum _ fun j _ => (H.meme j).integrable_sq]
    have h1 : ∀ j, ∫ x, e j x ^ 2 ∂P = v := fun j => by simp only [sq]; rw [H.cove, hN]
    simp only [h1, sum_const, card_univ, nsmul_eq_mul]
  simp only [g]
  rw [integral_add iO (is.const_mul _), integral_const_mul, integral_const_mul, hO]
  have := mul_le_mul_of_nonneg_left hsσ (by positivity : 0 ≤ 2 * (n / W))
  refine (add_le_add_right this _).trans (le_of_eq ?_)
  rw [hv, hnd]; ring

/-- **Equal volumes, one correlation `ρ > 0`, any claims law with a variance: at most `4/ρ` times the best rules' error**, any number of cohorts. -/
theorem equal_fitted_le_anyLaw_inv [Nonempty J] {W v ρ : ℝ} (hJ : 2 ≤ Fintype.card J) (H : World P m τ2 (equiNoise v ρ) L e) (hW : 0 < W) (hσ : 0 < σ2)
    (hv : v = σ2 / W) (hτ : 0 < τ2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ms : Measurable s) (hs : ∀ x, 0 ≤ s x) (is : Integrable s P)
    (hsσ : ∫ x, s x ∂P ≤ σ2) {d : J → J → ℝ} (hd : ∀ j, ∑ i, d j i = 1) :
    ∑ j, ∫ x, (fitted (fun _ => W) (s x) (fun i => L i x + e i x) j - L j x) ^ 2 ∂P
      ≤ 4 / ρ * ∑ j, ∫ x, (∑ i, d j i * (L i x + e i x) - L j x) ^ 2 ∂P := by
  have hn : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hJ
  have hv0 : 0 < v := hv ▸ div_pos hσ hW
  have hg : 0 ≤ v * (1 - ρ) := mul_nonneg hv0.le (by linarith)
  have hM : 0 < τ2 + v * (1 - ρ) := by linarith
  have hB := equal_rules_ge H hM hd
  have hβ1 : v * (1 - ρ) / (τ2 + v * (1 - ρ)) ≤ 1 := div_le_one_of_le₀ (by linarith) hM.le
  refine (equal_fitted_le_anyLaw hJ H (fun j => by simp [equiNoise]) hW hv ms hs is hsσ).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
  have h1 := mul_le_mul_of_nonneg_left hβ1 (mul_nonneg (by linarith : (0 : ℝ) ≤ Fintype.card J - 1) hg)
  have h3 : 0 ≤ v * ρ := by positivity
  nlinarith

end Credibility.FittedBest
