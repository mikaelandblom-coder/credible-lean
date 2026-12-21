import Credibility.Core.Blup

/-!
# A pooled development pattern only tilts the volume rule (Finding 91 (vii))

Article 3 (Proposition 5.1) enters each young accident year of company `k` as its chain-ladder
ultimate, a credibility observation with volume `W = w p`: the covariance of company `k`'s cells is
the Bühlmann–Straub block `τ²11ᵀ + diag(ν/W)` (`bsCov`). A pattern pooled over the companies and
fitted adds a shared period term `AGAᵀ` (`A = perMat`, cell → period; `G = m²Γ`, Finding 91 (i)).
Its price is the Core identity `Core.isGreatest_predMse_sub_blup_add_sandwich`; here its effect on
the weights: the best weights keep the form "volume times (company constant − period tilt)", with
one tilt `δ` shared by every company (`blup_pooledPattern`). So the pattern cannot break the
volume rule `w p`, only multiply it, period by period. Cells need not form a full grid (a
triangle is fine). With a mean per period instead of one common mean, the term does not move the
weights at all (`blup_add_perMat`, Finding 124). Second moments are given numbers; nothing distributional.
-/

open Matrix

namespace Credibility.PooledPattern

variable {n ι m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [DecidableEq ι]

/-- Bühlmann–Straub blocks: `τ²` between two cells of the same company, plus the noise `ν/W` on
the diagonal (`W = w p`, the volume of a young year's chain-ladder ultimate). -/
noncomputable def bsCov (co : n → ι) (τ2 ν : ℝ) (W : n → ℝ) : Matrix n n ℝ :=
  τ2 • (of fun i j => if co i = co j then (1 : ℝ) else 0) + diagonal fun i => ν / W i

/-- The aggregation cell → period: `(Aᵀd)_t` is the total weight of period `t`. -/
def perMat (per : n → m) : Matrix n m ℝ := of fun i s => if per i = s then (1 : ℝ) else 0

/-- One common mean. -/
def oneDesign : Matrix n Unit ℝ := of fun _ _ => (1 : ℝ)

omit [Fintype n] [DecidableEq n] in
/-- `(Aδ)_i = δ_{per i}`. -/
theorem perMat_mulVec (per : n → m) (u : m → ℝ) (i : n) : (perMat per *ᵥ u) i = u (per i) := by
  simp [perMat, mulVec, dotProduct]

omit [Fintype n] [DecidableEq n] in
/-- With every period observed, a mean per period is a design of full column rank. -/
theorem perMat_mulVec_injective {per : n → m} (hper : Function.Surjective per) :
    Function.Injective (perMat per).mulVec := fun x y h => funext fun s => by
  obtain ⟨i, rfl⟩ := hper s
  simpa only [perMat_mulVec] using congrFun h i

/-- **A mean per period makes any shared period term harmless to the weights** (Finding 124):
with one mean per (observed) period, a term `perMat·G·perMatᵀ` common to the cells of a period (a
common accident-year effect, a market cycle; any `G` with `K' ≻ 0`, autocorrelated or not) leaves
the best predictor unchanged, whatever `K` and the cells, and raises its error by `x₀ᵀGx₀`. The
target mean `x₀ᵀβ` is a combination of the observed periods' means. -/
theorem blup_add_perMat {per : n → m} (hper : Function.Surjective per) {K : Matrix n n ℝ}
    (hK : K.PosDef) {G : Matrix m m ℝ} (hK' : (K + perMat per * G * (perMat per)ᵀ).PosDef)
    (ℓ : n → ℝ) (v : ℝ) (x₀ : m → ℝ) :
    Core.blup (K + perMat per * G * (perMat per)ᵀ) (perMat per) ℓ x₀
        = Core.blup K (perMat per) ℓ x₀ ∧
      Core.predMse (K + perMat per * G * (perMat per)ᵀ) ℓ v
          (Core.blup (K + perMat per * G * (perMat per)ᵀ) (perMat per) ℓ x₀)
        = Core.predMse K ℓ v (Core.blup K (perMat per) ℓ x₀) + x₀ ⬝ᵥ (G *ᵥ x₀) :=
  ⟨Core.blup_add_of_mem_range hK (perMat_mulVec_injective hper) hK' ℓ x₀,
    Core.predMse_blup_add_of_mem_range hK (perMat_mulVec_injective hper) hK' ℓ v x₀⟩

/-- **A pooled pattern only tilts the volume rule** (Finding 91 (vii), Lean target (2)): with
Bühlmann–Straub blocks, a target whose covariance with the cells is constant on each company's
cells, one common mean, and any shared period term `AGAᵀ` (`K'` positive definite, no sign
condition on `G`), the best weights are `W_i/ν · (κ_{co i} - δ_{per i})` for some company constants
`κ`, with **one tilt `δ = G Aᵀd'*` for all companies**. -/
theorem blup_pooledPattern (co : n → ι) (per : n → m) {τ2 ν : ℝ} {W : n → ℝ} {G : Matrix m m ℝ}
    (hK' : (bsCov co τ2 ν W + perMat per * G * (perMat per)ᵀ).PosDef) (hν : ν ≠ 0)
    (hW : ∀ i, W i ≠ 0) (L : ι → ℝ) (x₀ : ℝ) :
    ∃ κ : ι → ℝ, ∀ i,
      Core.blup (bsCov co τ2 ν W + perMat per * G * (perMat per)ᵀ) oneDesign
          (fun i => L (co i)) (fun _ => x₀) i
        = W i / ν * (κ (co i) - (G *ᵥ ((perMat per)ᵀ *ᵥ
            Core.blup (bsCov co τ2 ν W + perMat per * G * (perMat per)ᵀ) oneDesign
              (fun i => L (co i)) (fun _ => x₀))) (per i)) := by
  set K' := bsCov co τ2 ν W + perMat per * G * (perMat per)ᵀ
  set d := Core.blup K' oneDesign (fun i => L (co i)) (fun _ => x₀)
  obtain ⟨c, key⟩ : ∃ c : Unit → ℝ, K' *ᵥ d - (fun i => L (co i)) = (oneDesign : Matrix n Unit ℝ) *ᵥ c :=
    ⟨_, Core.mulVec_blup hK' _ _ _⟩
  refine ⟨fun k => L k + c () - τ2 * ∑ j, if k = co j then d j else 0, fun i => ?_⟩
  have hi := congrFun key i
  have hK : (K' *ᵥ d) i = τ2 * (∑ j, if co i = co j then d j else 0) + ν / W i * d i
      + (G *ᵥ ((perMat per)ᵀ *ᵥ d)) (per i) := by
    simp only [K', bsCov, add_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.smul_apply,
      perMat_mulVec, mulVec_diagonal, smul_eq_mul]
    congr 2
    simp [mulVec, dotProduct]
  have hX : ∀ u : Unit → ℝ, ((oneDesign : Matrix n Unit ℝ) *ᵥ u) i = u () := by
    intro u; simp [oneDesign, mulVec, dotProduct]
  rw [Pi.sub_apply, hK, hX] at hi
  field_simp
  have hWi := hW i
  field_simp at hi
  linear_combination hi

end Credibility.PooledPattern
