import Credibility.Core.Core
/-!
# Nonnegative portfolio weights and the sign of `z` (Finding 93)

The portfolio `μ̂ = bᵀμ̂` of the blend need not use the GLS weights. Constraining them to
`b ≥ 0`, `Σ b = 1` (the minimiser of `bᵀKb` on the simplex, "nonnegative GLS") is sometimes
proposed against negative `z`. With uncorrelated levels of variance `τ²` (`L = τ²I`) the best `z`
of cohort `j` for these `b` is eq. (7) with `Var μ̂ = bᵀKb`, `cov(μ̂ⱼ, μ̂) = (Kb)ⱼ`,
`cov(μ̂, μⱼ) = bⱼτ²` (`portMoments`).

* `portMoments_bestZ_eq`: `zⱼ = (τ²(1 − bⱼ) − λⱼ)/g`, `λⱼ = (Kb)ⱼ − bᵀKb`,
  `g = (eⱼ − b)ᵀK(eⱼ − b) = Var(μ̂ⱼ − μ̂)`.
* `bᵀKb_le_mulVec_of_isMinOn`, `mulVec_eq_of_isMinOn`: the KKT conditions of the minimiser,
  `λ ≥ 0` and `λⱼ = 0` where `bⱼ > 0`, from the variational inequality along `b → eᵢ`.
* `exists_isMinOn_nnSimplex`: the minimiser exists (the simplex is compact).
* **`bestZ_nonneg_of_nnGLS`**: `zⱼ ≥ 0` for every kept cohort (`bⱼ > 0`).
* `bestZ_neg_iff_of_nnGLS`: `zⱼ < 0` iff `bⱼ = 0` and `λⱼ > τ²`: the constraint does not remove
  negative `z`, it confines it to the excluded cohorts.
-/

open Finset Matrix

namespace Credibility
namespace Core

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Matrix J J ℝ}

/-- The probability simplex `{b | b ≥ 0, Σ b = 1}`. -/
def nnSimplex (J : Type*) [Fintype J] : Set (J → ℝ) := {b | (∀ i, 0 ≤ b i) ∧ ∑ i, b i = 1}

/-- The moments of the blend of cohort `j` with the portfolio `bᵀμ̂` of any weights `b`, levels
uncorrelated with variance `τ²`: `Var μ̂ⱼ = Kⱼⱼ`, `Var μ̂ = bᵀKb`, `cov(μ̂ⱼ, μ̂) = (Kb)ⱼ`,
`cov(μ̂ⱼ, μⱼ) = τ²`, `cov(μ̂, μⱼ) = bⱼτ²`. -/
def portMoments (K : Matrix J J ℝ) (τ2 : ℝ) (b : J → ℝ) (j : J) : BlendMoments where
  varCohort := K j j
  varPortfolio := b ⬝ᵥ (K *ᵥ b)
  varTarget := τ2
  covEst := (K *ᵥ b) j
  covCohortTarget := τ2
  covPortfolioTarget := b j * τ2

/-- The curvature `g = Var(μ̂ⱼ − μ̂) = (eⱼ − b)ᵀK(eⱼ − b)` for symmetric `K`. -/
theorem portMoments_gap (hK : K.IsHermitian) (τ2 : ℝ) (b : J → ℝ) (j : J) :
    (portMoments K τ2 b j).gap = (Pi.single j 1 - b) ⬝ᵥ (K *ᵥ (Pi.single j 1 - b)) := by
  have hs : (Pi.single j 1 : J → ℝ) ⬝ᵥ (K *ᵥ b) = b ⬝ᵥ (K *ᵥ Pi.single j 1) :=
    dotProduct_mulVec_comm_of_isHermitian hK _ _
  simp only [BlendMoments.gap, portMoments, mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [← hs]
  simp only [single_dotProduct, one_mul, mulVec_single]
  simp [Matrix.col]
  ring

omit [DecidableEq J] in
/-- **Eq. (7) for any portfolio weights**: with `Σ b = 1`,
`zⱼ = (τ²(1 − bⱼ) − λⱼ)/g`, `λⱼ = (Kb)ⱼ − bᵀKb`. -/
theorem portMoments_bestZ_eq (τ2 : ℝ) (b : J → ℝ) (j : J) :
    (portMoments K τ2 b j).bestZ
      = (τ2 * (1 - b j) - ((K *ᵥ b) j - b ⬝ᵥ (K *ᵥ b))) / (portMoments K τ2 b j).gap := by
  simp only [BlendMoments.bestZ, portMoments]
  ring_nf

omit [DecidableEq J] in
lemma single_mem_nnSimplex [DecidableEq J] (i : J) : (Pi.single i 1 : J → ℝ) ∈ nnSimplex J :=
  ⟨fun k => by by_cases h : k = i <;> simp [h], by simp⟩

omit [DecidableEq J] in
lemma mem_nnSimplex_segment {b c : J → ℝ} (hb : b ∈ nnSimplex J) (hc : c ∈ nnSimplex J) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : b + t • (c - b) ∈ nnSimplex J := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    nlinarith [hb.1 i, hc.1 i]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum, sum_sub_distrib, hb.2, hc.2]
    ring

/-- **The variational inequality on the simplex**: if `b` minimises `xᵀKx` on the simplex
(`K` symmetric positive semidefinite), then `bᵀKb ≤ (Kb)ᵢ` for every `i`, i.e. `λ ≥ 0`. -/
theorem dotProduct_mulVec_le_of_isMinOn (hK : K.PosSemidef) {b : J → ℝ} (hb : b ∈ nnSimplex J)
    (hmin : IsMinOn (fun x => x ⬝ᵥ (K *ᵥ x)) (nnSimplex J) b) (i : J) :
    b ⬝ᵥ (K *ᵥ b) ≤ (K *ᵥ b) i := by
  set u : J → ℝ := Pi.single i 1 - b with hu
  have hsym : ∀ x y : J → ℝ, x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) :=
    dotProduct_mulVec_comm_of_isHermitian hK.isHermitian
  have hq : 0 ≤ u ⬝ᵥ (K *ᵥ u) := by simpa using hK.dotProduct_mulVec_nonneg u
  have ha : u ⬝ᵥ (K *ᵥ b) = (K *ᵥ b) i - b ⬝ᵥ (K *ᵥ b) := by
    simp [hu, sub_dotProduct]
  have hexp : ∀ t : ℝ, (b + t • u) ⬝ᵥ (K *ᵥ (b + t • u))
      = b ⬝ᵥ (K *ᵥ b) + 2 * t * (u ⬝ᵥ (K *ᵥ b)) + t ^ 2 * (u ⬝ᵥ (K *ᵥ u)) := fun t => by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym b u]
    ring
  have key : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ 2 * t * (u ⬝ᵥ (K *ᵥ b)) + t ^ 2 * (u ⬝ᵥ (K *ᵥ u)) := by
    intro t h0 h1
    have := hmin (mem_nnSimplex_segment hb (single_mem_nnSimplex i) h0 h1)
    change b ⬝ᵥ (K *ᵥ b) ≤ (b + t • u) ⬝ᵥ (K *ᵥ (b + t • u)) at this
    rw [hexp] at this
    linarith
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  set a := u ⬝ᵥ (K *ᵥ b)
  set q := u ⬝ᵥ (K *ᵥ u)
  have ha0 : a < 0 := by rw [ha]; linarith
  have hqa : 0 < q - a := by linarith
  set t := -a / (q - a)
  have ht0 : 0 < t := div_pos (by linarith) hqa
  have ht1 : t ≤ 1 := by rw [div_le_one hqa]; linarith
  have h := key t ht0.le ht1
  have e : 2 * t * a + t ^ 2 * q = t * (a * (q - 2 * a) / (q - a)) := by
    simp only [t]; field_simp; ring
  rw [e] at h
  have : a * (q - 2 * a) / (q - a) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha0 (by linarith)) hqa
  nlinarith

/-- **Complementary slackness**: at the minimiser, `λⱼ = (Kb)ⱼ − bᵀKb = 0` wherever `bⱼ > 0`. -/
theorem mulVec_eq_of_isMinOn (hK : K.PosSemidef) {b : J → ℝ} (hb : b ∈ nnSimplex J)
    (hmin : IsMinOn (fun x => x ⬝ᵥ (K *ᵥ x)) (nnSimplex J) b) {j : J} (hbj : 0 < b j) :
    (K *ᵥ b) j = b ⬝ᵥ (K *ᵥ b) := by
  have hle := dotProduct_mulVec_le_of_isMinOn hK hb hmin
  have hsum : ∑ i, b i * ((K *ᵥ b) i - b ⬝ᵥ (K *ᵥ b)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hb.2, one_mul]
    simp [dotProduct]
  have hz := (sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (hb.1 i) (sub_nonneg.2 (hle i))).1 hsum j (mem_univ j)
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd h hbj.ne'
  · linarith

omit [DecidableEq J] in
/-- The simplex is compact, so the minimiser of `bᵀKb` on it exists. -/
theorem exists_isMinOn_nnSimplex [Nonempty J] (K : Matrix J J ℝ) :
    ∃ b ∈ nnSimplex J, IsMinOn (fun x => x ⬝ᵥ (K *ᵥ x)) (nnSimplex J) b := by
  classical
  have hsub : nnSimplex J ⊆ Set.Icc 0 1 := fun b hb =>
    ⟨fun i => hb.1 i, fun i => by
      have := single_le_sum (fun k _ => hb.1 k) (mem_univ i)
      simpa [hb.2] using this⟩
  have hcl : IsClosed (nnSimplex J) := by
    have : nnSimplex J = (⋂ i, {b : J → ℝ | 0 ≤ b i}) ∩ {b | ∑ i, b i = 1} := by
      ext b; simp [nnSimplex]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hc : IsCompact (nnSimplex J) := isCompact_Icc.of_isClosed_subset hcl hsub
  obtain ⟨i⟩ := ‹Nonempty J›
  have hne : (nnSimplex J).Nonempty := ⟨Pi.single i 1, single_mem_nnSimplex i⟩
  have hcont : Continuous fun x : J → ℝ => x ⬝ᵥ (K *ᵥ x) := by
    simp only [dotProduct, mulVec]
    fun_prop
  exact hc.exists_isMinOn hne hcont.continuousOn

/-- **Finding 93: nonnegative GLS weights keep `z ≥ 0` on the kept cohorts.** For `K ≻ 0`,
`τ² ≥ 0` and `b` the minimiser of `bᵀKb` on `{b ≥ 0, Σ b = 1}`, the best `zⱼ` for these
portfolio weights is `≥ 0` whenever `bⱼ > 0`: there `λⱼ = 0` and
`zⱼ = τ²(1 − bⱼ)/Var(μ̂ⱼ − μ̂)`. -/
theorem bestZ_nonneg_of_nnGLS (hK : K.PosDef) {τ2 : ℝ} (hτ : 0 ≤ τ2) {b : J → ℝ}
    (hb : b ∈ nnSimplex J) (hmin : IsMinOn (fun x => x ⬝ᵥ (K *ᵥ x)) (nnSimplex J) b) {j : J}
    (hbj : 0 < b j) : 0 ≤ (portMoments K τ2 b j).bestZ := by
  rw [portMoments_bestZ_eq, mulVec_eq_of_isMinOn hK.posSemidef hb hmin hbj, sub_self, sub_zero,
    portMoments_gap hK.isHermitian]
  have hb1 : b j ≤ 1 := by
    have := single_le_sum (fun k _ => hb.1 k) (mem_univ j)
    simpa [hb.2] using this
  exact div_nonneg (mul_nonneg hτ (by linarith))
    (by have := hK.posSemidef.dotProduct_mulVec_nonneg (Pi.single j 1 - b); simpa using this)

/-- **…and negative `z` sits on the excluded cohorts**: at the minimiser, `zⱼ < 0` iff `bⱼ = 0`
and `λⱼ = (Kb)ⱼ − bᵀKb > τ²`. -/
theorem bestZ_neg_iff_of_nnGLS (hK : K.PosDef) {τ2 : ℝ} (hτ : 0 ≤ τ2) {b : J → ℝ}
    (hb : b ∈ nnSimplex J) (hmin : IsMinOn (fun x => x ⬝ᵥ (K *ᵥ x)) (nnSimplex J) b) (j : J) :
    (portMoments K τ2 b j).bestZ < 0 ↔ b j = 0 ∧ τ2 < (K *ᵥ b) j - b ⬝ᵥ (K *ᵥ b) := by
  constructor
  · intro h
    have hbj : b j = 0 := by
      rcases (hb.1 j).lt_or_eq with h' | h'
      · exact absurd h (not_lt.2 (bestZ_nonneg_of_nnGLS hK hτ hb hmin h'))
      · exact h'.symm
    refine ⟨hbj, ?_⟩
    rw [portMoments_bestZ_eq, hbj] at h
    by_contra hc
    replace hc := le_of_not_gt hc
    refine absurd h (not_lt.2 (div_nonneg (by linarith) ?_))
    rw [portMoments_gap hK.isHermitian]
    have := hK.posSemidef.dotProduct_mulVec_nonneg (Pi.single j 1 - b); simpa using this
  · rintro ⟨hbj, hlt⟩
    rw [portMoments_bestZ_eq, hbj, portMoments_gap hK.isHermitian]
    have hne : Pi.single j 1 - b ≠ 0 := fun h => by
      have := congrFun h j
      simp [hbj] at this
    exact div_neg_of_neg_of_pos (by linarith) (hK.dotProduct_mulVec_pos hne)

end Core
end Credibility
