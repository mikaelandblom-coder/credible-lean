import Credibility.Models.YearTotals
/-!
# A shock with loadings: when it is an equal one, and when it can be removed [B]

Book, `book/chapters/ch06.tex`, Proposition `prop:loadings`. The setting of `Models/YearTotals.lean`, but
observation `i` is hit by `λᵢ` times the shock of its year (the loading of its cohort):
`K = K₀ + ω²λᵢλⱼ·[same year]` (`loadCov`). What matters in year `t` is `Σ_{i in year t} λᵢdᵢ`, the year
total of the weights times their loadings.

* `predMse_loadCov`: `MSE(d) = M₀(d) + ω² Σ_t (Σ_{i in year t} λᵢdᵢ)²`.
* `loadCov_const`: with one loading `λ` for all it is the equal shock with variance `λ²ω²`, so every
  theorem about `EqualShock.shockCov` holds with that variance.
* `exists_unreached_iff`: weights with sum one that no shock reaches exist iff some observation has
  loading zero or two of the same year have different loadings; `unreached_iff`: no shock reaches them
  means that the error is the one without the shock.

Short steps; credit in the book's chapter 6. Second moments are numbers.
-/

open Finset Matrix

namespace Credibility.EqualShock

open Credibility.Core

variable {n T : Type*} [Fintype n] [Fintype T] [DecidableEq T]
variable (yr : n → T) (K₀ : Matrix n n ℝ) (lam : n → ℝ) (ℓ : n → ℝ) (v ω2 : ℝ)

/-- The covariances with a shock that hits observation `i` by `λᵢ`: `ω²λᵢλⱼ` more for two
observations of the same year. -/
noncomputable def loadCov : Matrix n n ℝ :=
  K₀ + of fun i j => if yr i = yr j then ω2 * (lam i * lam j) else 0

variable {yr K₀ lam ω2}

/-- **Loadings** (book, `prop:loadings` (a)): `MSE(d) = M₀(d) + ω² Σ_t (Σ_{i in year t} λᵢdᵢ)²`, for
any weights. -/
theorem predMse_loadCov (d : n → ℝ) :
    predMse (loadCov yr K₀ lam ω2) ℓ v d
      = predMse K₀ ℓ v d + ω2 * ∑ t, yearTotal yr (fun i => lam i * d i) t ^ 2 := by
  have h : loadCov yr K₀ lam ω2 = K₀ + (of fun i t => if yr i = t then lam i else 0)
      * (ω2 • (1 : Matrix T T ℝ)) * (of fun i t => if yr i = t then lam i else 0)ᵀ := by
    ext i j
    simp only [loadCov, Matrix.add_apply, of_apply, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, smul_eq_mul, ite_mul,
      zero_mul, sum_ite_eq, mem_univ, ite_true]
    by_cases hij : yr i = yr j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hT : (of fun i t => if yr i = t then lam i else 0)ᵀ *ᵥ d
      = yearTotal yr fun i => lam i * d i := by
    funext t
    simp [yearTotal, mulVec, dotProduct]
  rw [h, predMse_add_sandwich, hT, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, sq]

omit [Fintype n] [Fintype T] in
/-- **Equal loadings are an equal shock** (book, `prop:loadings` (b)): with the loading `λ` for all
observations the covariances are those of an equal shock with variance `λ²ω²`. So every theorem about
`shockCov` holds with `λ²ω²` for `ω²`; it is positive when `λ ≠ 0` and `ω² > 0`. -/
theorem loadCov_const {c : ℝ} (h : ∀ i, lam i = c) :
    loadCov yr K₀ lam ω2 = shockCov yr K₀ (c ^ 2 * ω2) := by
  ext i j
  simp only [loadCov, shockCov, Model.sameGroup, Matrix.add_apply, Matrix.smul_apply, of_apply, h,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 2
  ring

/-- No shock reaches the weights `d` (`Σ_{i in year t} λᵢdᵢ = 0` in every year) iff their error is
the one without the shock. -/
theorem unreached_iff (hω : 0 < ω2) (d : n → ℝ) :
    (∀ t, yearTotal yr (fun i => lam i * d i) t = 0)
      ↔ predMse (loadCov yr K₀ lam ω2) ℓ v d = predMse K₀ ℓ v d := by
  rw [predMse_loadCov, add_eq_left, mul_eq_zero, or_iff_right hω.ne',
    sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  simp

omit [Fintype T] in
variable (yr lam) in
/-- **When a shock can be removed completely** (book, `prop:loadings` (c)): weights with sum one and
`Σ_{i in year t} λᵢdᵢ = 0` in every year exist iff some observation has loading zero, or two
observations of the same year have different loadings. -/
theorem exists_unreached_iff :
    (∃ d : n → ℝ, ∑ i, d i = 1 ∧ ∀ t, yearTotal yr (fun i => lam i * d i) t = 0)
      ↔ (∃ i, lam i = 0) ∨ ∃ i j, yr i = yr j ∧ lam i ≠ lam j := by
  classical
  constructor
  · rintro ⟨d, hd, h⟩
    by_contra! hc
    obtain ⟨h0, hsame⟩ := hc
    -- in each year one loading, not zero: the year total is zero, so all of them are
    have hy : ∀ t, ∑ i with yr i = t, d i = 0 := fun t => by
      have ht := h t
      rw [yearTotal, ← sum_filter] at ht
      rcases (univ.filter fun i => yr i = t).eq_empty_or_nonempty with he | ⟨k, hk⟩
      · rw [he, sum_empty]
      · have hk' := (mem_filter.1 hk).2
        rw [sum_congr rfl fun i hi => by
          rw [hsame i k ((mem_filter.1 hi).2.trans hk'.symm)], ← mul_sum] at ht
        exact (mul_eq_zero.1 ht).resolve_left (h0 k)
    have : ∑ i, d i = 0 := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image yr) (g := yr)
        fun i _ => mem_image_of_mem yr (mem_univ i)]
      exact sum_eq_zero fun t _ => hy t
    linarith
  · rintro (⟨i, hi⟩ | ⟨i, j, hij, hl⟩)
    · refine ⟨Pi.single i 1, by simp, fun t => ?_⟩
      refine sum_eq_zero fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp [hi]
      · simp [hk]
    · have hne : lam j - lam i ≠ 0 := sub_ne_zero.2 hl.symm
      refine ⟨Pi.single i (lam j / (lam j - lam i)) + Pi.single j (-lam i / (lam j - lam i)), ?_,
        fun t => ?_⟩
      · simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
        field_simp
        ring
      · have e : ∀ k, (if yr k = t then lam k * ((Pi.single i (lam j / (lam j - lam i))
              + Pi.single j (-lam i / (lam j - lam i)) : n → ℝ) k) else 0)
            = (Pi.single i (if yr i = t then lam i * (lam j / (lam j - lam i)) else 0) : n → ℝ) k
              + (Pi.single j (if yr j = t then lam j * (-lam i / (lam j - lam i)) else 0) : n → ℝ) k :=
          fun k => by
            simp only [Pi.add_apply, Pi.single_apply]
            by_cases h1 : k = i <;> by_cases h2 : k = j <;> by_cases h3 : yr k = t <;> simp_all
        rw [yearTotal, sum_congr rfl fun k _ => e k]
        simp only [sum_add_distrib, sum_pi_single', mem_univ, ite_true, hij]
        split_ifs
        · ring
        · simp

end Credibility.EqualShock
