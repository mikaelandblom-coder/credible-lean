# The book's results and Lean

Two lists, kept outside the book on purpose (`notes/book-plan.md` §5). The names were looked up by reading the files, not by running Lean: a Lean chat should
confirm them when it takes up the second list. "Paper" means proved in the book, on paper only.

## 1. Result → Lean

### Chapter 2, Error terms and the best rule
| Book result | Lean (namespace `Core`, `Credibility/Core/Blup.lean` unless said) | Not covered by Lean |
|---|---|---|
| Prop. `prop:add`, covariances add | none looked for beyond the moment layer | all: paper |
| Thm `thm:price`, best premium and price, any class closed under mixing | none; the matrix form for a given `K` is `predMse_eq_add_of_orthogonal` | all: paper |
| Thm `thm:linear` (a) | `unbiased_iff` | closed under mixing (one line) |
| (b) "if", and (d) `eq:pricequad` | `predMse_eq_add_of_normal` (any symmetric `K`, any `X`) | "only if" for singular `K` |
| (b) "only if", (c), invertible `K` | `mulVec_blup`, `eq_blup_of_normal`, `blup_optimal`, `blup_unique`, `predMse_eq_blup_add` | existence and uniqueness for singular `K` |
| (d) `eq:msebest` | for the closed form: `predMse_blup` | singular `K` |
| Cor. `cor:formula` | the definition of `blup`, `predMse_blup` | the premium form `x₀ᵀβ̂ + ℓᵀK⁻¹(y − Xβ̂)` |
| Prop. `prop:targets` (a) | `blup_smul_add` (two targets) | `r` targets; singular `K` |
| (b) next year's outcome | none | all: paper |
| Prop. `prop:means` | `blup_cells_eq_aggMat_mulVec_blupWeight` (`Core/CohortMeans.lean`): uncorrelated levels, same years for all, one cohort as target | unequal histories, correlated levels, general targets |

## 2. What Lean should prove
In order of use to the book. Each is a known fact or a short proof that the book prints; nothing here is claimed as new.

1. **The price theorem for square-integrable premiums** (backs `thm:price`, on which everything else rests). For `m`, and a set `𝒫` of functions in L² with `P + t(Q − P) ∈ 𝒫` for all real `t`:
   `P*` minimises `E(P − m)²` over `𝒫` iff `E[(P* − m)(P − P*)] = 0` for all `P ∈ 𝒫`; then `E(P − m)² = E(P* − m)² + E(P − P*)²`; the minimiser is a.e. unique. Mathlib has the projection onto a subspace; check whether an affine-subspace version is there first.
2. **The best unbiased linear rule for singular `K`** (backs `thm:linear` (b)–(d)). `K` positive semidefinite, `ℓ` in the range that comes from actual moments (hypothesis: the block matrix `[K ℓ; ℓᵀ v]` is positive semidefinite), `x₀` in the range of `Xᵀ`:
   a solution of the bordered system exists; every solution is a minimiser and the reverse; minimisers differ by `h` with `Xᵀh = 0`, `Kh = 0`; `MSE = v − ℓᵀd* + x₀ᵀλ`. With the counterexample `K = 0`, `ℓ = (1,0)` when the block matrix is not positive semidefinite.
3. **Volume-weighted means lose nothing, general form** (backs `prop:means`): unequal histories, any covariances of the levels, any target that is a combination of the levels.
4. **Any finite number of targets, and next year's outcome** (backs `prop:targets`).
5. **The premium form of the best rule** (backs the last line of `cor:formula`).
