# credible-lean

[![Blueprint](https://github.com/mikaelandblom-coder/credible-lean/actions/workflows/blueprint.yml/badge.svg?branch=main)](https://github.com/mikaelandblom-coder/credible-lean/actions/workflows/blueprint.yml?query=branch%3Amain)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24054631.svg)](https://doi.org/10.5281/zenodo.24054631)

Credibility theory for data that are correlated across cohorts, from first
and second moments only, with every result machine-checked in Lean 4 +
Mathlib. The main document is the book
**[*Credibility from error terms*](https://mikaelandblom-coder.github.io/credible-lean/latest/?book)**, still an early draft
(Part I only). Moving the material over will take a while; until then the paper
**[*Credibility for correlated data: one covariance matrix from pricing to reserving, checked in Lean*](https://mikaelandblom-coder.github.io/credible-lean/paper/)**
covers far more. The paper is no longer extended, only corrected.
The project grew out of the master thesis *Generalized Bühlmann–Straub
credibility theory for correlated data* (M. Andblom, actuarial mathematics,
Stockholm University, 2023:2;
[published version](https://urn.kb.se/resolve?urn=urn:nbn:se:su:diva-219872)),
formalizes it, and extends it.

Cohorts observed in the same period are often correlated (a storm, an
inflation shock, a surge in demand). The credibility blend
`zⱼ μ̂ⱼ + (1 − zⱼ) μ̂` stays optimal anyway: the portfolio mean `μ̂` uses GLS
weights `b = K⁻¹1 / 1ᵀK⁻¹1`, and

    zⱼ = (1 − bⱼ) τ² / (τ² + σⱼⱼ² − s²),

which reduces to Bühlmann–Straub when the correlations vanish. Everything is
read off one matrix, the covariance `K` of the cohort estimates; each new
situation is a new `K` for the same machinery.

## Main results

- **Correlation can push `z` above one, or below zero.** For two cohorts,
  `z₁ > 1` exactly when `σ₁ < σ₂ρ`, whatever `τ²`, and nothing has gone
  wrong (findings 3, 17).
- **Distribution-free, for real.** Any random variables with the assumed
  first and second moments give these covariances, and `zⱼ` minimises the
  actual mean squared error (finding 11).
- **The cost of ignoring correlation is bounded.** Bühlmann–Straub on
  correlated cohorts costs at most a factor `1/(1 − δ²)` in mean squared
  error when the variances are known (finding 20). With the between-cohort
  variance fitted from the same data there are bounds for two cohorts and for
  equal volumes, but no such constant for very unequal volumes (finding 195).
- **Fitting without hand-set parameters, and its price.** The models are
  fitted from the data alone; what fitting from the same data costs is
  proved exactly and to first order, also for skewed and heavy-tailed
  claims (findings 35, 38, 39, 45, 57, 58).
- **Any target, any `K`.** The best linear unbiased predictor of any target
  with fixed effects; a tariff first, then experience, is the joint BLUP
  (finding 55).
- **More situations, same machinery.** Unequal histories, shared group
  levels, crossed levels (country × car type), monthly card data with a
  season and a persistent demand factor, frequency × severity, a known
  trend.
- **Claim-size layers.** The matrix blend over a cohort's layer vector beats
  split and unsplit credibility when the moments are known; with fitted
  moments its price and its break-even against split are in closed form
  (findings 52–54, 59, 61–63).
- **Choosing cohorts.** Optimal pooled cohorts are intervals of the sorted
  levels (finding 14), and held-out years rarely choose between two good
  fits (finding 60).
- **Reserving and pricing with one covariance matrix.** Benktander, Bornhuetter–Ferguson
  and chain-ladder weights as best linear predictors, their plug-in and pooled fits, and
  ultimates entering the pricing blend (findings 76–91; plan in `studies/PLAN-ultimates.md`).
- **When is a fitted rate safe?** Some usual fits, the app's default among
  them, have no guarantee against a cohort's own experience (findings 164,
  186). Scaling the adjustments back to a budget keeps the mean total error
  within four times own experience's, for any fit, any correlation between
  cohorts and any claims law with a variance, if the budget is on average at
  most own experience's error (finding 170). This caps a loss for the total,
  not for each cohort, and does not show a gain. What the data can
  show about a gain, and what they cannot, is in findings 173, 174, 179, 180
  and 185.
- **Public data.** The paper fits four data sets: Hachemeister's states,
  workers' compensation classes, the Wisconsin local government property fund
  and US crop insurance. On the crop data, noise shared by neighbouring counties
  triples the squared error of a total over them, but modelling it does not
  improve next year's rate for a county. A further comparison asks how well the
  credibility constant `k` is known in seven public portfolios.

This is a selection. All findings, including where the thesis needed an extra
hypothesis, are in **[FINDINGS.md](FINDINGS.md)**, each marked as proved, partly
proved, numerical or a remark.

## Where to read

| | For | |
|---|---|---|
| **[Book](https://mikaelandblom-coder.github.io/credible-lean/latest/?book)** | the main document. *Credibility from error terms*: the theory built up from the start, with proofs and one worked data set (early draft, Part I only; no human has reviewed it yet) | `book/` |
| **[Paper](https://mikaelandblom-coder.github.io/credible-lean/paper/)** ([pdf](https://mikaelandblom-coder.github.io/credible-lean/latest/?paper)) | understanding: concepts and key formulas, from the 2023 thesis on, far more than the book so far (draft, only corrected now; [changelog](paper/CHANGELOG.md)) | `paper/` |
| **[Handbook](https://mikaelandblom-coder.github.io/credible-lean/latest/?handbook)** | using: the formulas, with notes on when to use them (draft) | `handbook/` |
| **[The 2023 thesis, formalized](https://mikaelandblom-coder.github.io/credible-lean/latest/?formalized)** | the original thesis against Lean: corrections and sharpenings, and each thesis equation mapped to its handbook result and Lean name (frozen companion to the paper) | `thesis/formalized/` |
| **[App](https://mikaelandblom-coder.github.io/credible-lean/app/)** | seeing: pick a world, draw data, compare fitted models with the best blend (preview) | `app/` |
| **[Thesis proposal](https://mikaelandblom-coder.github.io/credible-lean/latest/?thesis-proposal)** | a master thesis: extensions of the 2023 thesis to derive, review and test on card data (draft for discussion) | `studies/thesis-topics/` |
| **[Blueprint](https://mikaelandblom-coder.github.io/credible-lean/)** ([pdf](https://mikaelandblom-coder.github.io/credible-lean/latest/?blueprint)) | checking: every statement linked to its Lean proof, with a dependency graph and an [interactive theory map](https://mikaelandblom-coder.github.io/credible-lean/map/) | `blueprint/` |

One short self-contained article is split off from the paper: article 1, *Factor,
efficiency and balance*, is posted on SSRN, and a second version is being prepared. The other
article drafts are retired; their material goes to the book. The list with PDFs is on
the page below; the sources are in [`paper/journal/`](paper/journal/README.md).

All PDFs, always the newest version: [latest/](https://mikaelandblom-coder.github.io/credible-lean/latest/) (bookmark it rather than a PDF, which browsers and phone viewers cache).

The handbook and paper link each result to its Lean proof.

## Is a result new, or already known?

"Proved" means that Lean checked it. It says nothing about who was first. To look up the credit:

- **By result, theorem name, topic or author:**
  [Prior work, result by result](https://mikaelandblom-coder.github.io/credible-lean/prior-work/) lists every finding with its
  Lean theorems and what we have recorded about earlier work.
- **By topic:** the section "Related work" of the [paper](https://mikaelandblom-coder.github.io/credible-lean/paper/) credits
  the classical results we build on and compares the paper's main claims with the closest work found.
- **The sources behind both:** [`studies/novelty.md`](studies/novelty.md), one row per claim of novelty, and
  [`studies/literature.md`](studies/literature.md), what we read and how ([index by author](studies/literature-index.md)).

| Label | Meaning |
|---|---|
| Searched, no earlier source found | A report on our search, not a claim that the result is new. The label says whether the closest work was read in full, in part or only as abstracts; for most claims it was not read in full. |
| Short step from a named source | Not seen in print as stated, but a few lines from the source named. |
| Known, in print | Cite the source named. |
| Not assessed | We have recorded no judgement. The result may well be known. |

This record is incomplete: many findings are not assessed yet, and theorems outside the findings (textbook facts and helper
steps among them) are not listed one by one. If you know an earlier source, please
[open an issue](https://github.com/mikaelandblom-coder/credible-lean/issues/new/choose).

## Status

Every theorem in the Lean library is proved, with no `sorry`. Some findings also
rest on exact computation, simulation or data; `FINDINGS.md` marks which.
**[PROGRESS.md](PROGRESS.md)** lists each theorem (regenerate it with `python3 scripts/progress.py`). CI
checks that no proved result depends on `sorry` or on axioms beyond Lean's
standard three.

Next steps: [`notes/roadmap.md`](notes/roadmap.md), the one document for open
threads (it points to the detailed plans, including the app's `studies/PLAN.md`).

## Repository

| Path | Contents |
|---|---|
| `Credibility/` | the Lean files: the thesis §2.1–2.9, then the extensions (which file holds which topic: [`notes/layout.md`](notes/layout.md)) |
| `FINDINGS.md` | gaps in the thesis and new results, a dated log |
| `book/`, `python/` | the book, and the Python library that computes its examples ([how to use it](python/README.md)) |
| `paper/`, `handbook/`, `blueprint/` | the paper (with the articles in `paper/journal/`), handbook and blueprint (LaTeX) |
| `app/` | the app (`engine.js`, Node tests, `index.html`) |
| `notes/` | working notes on extensions, and the roadmap |
| `studies/` | the app plan, simulation studies, literature |
| `thesis/` | the original thesis source, R code and slides ([README](thesis/README.md)) |
| `scripts/` | progress and consistency checks used by CI |

Results are proved once at the level of a positive definite covariance
matrix `K` (`Core`), and each model (the thesis model, unequal lengths,
group levels) supplies only its `K`. The thesis statements are kept as
corollaries with their equation numbers.

**Thesis source.** The published PDF is on DiVA (link in `thesis/README.md`);
`thesis/original/main.tex` is the final LaTeX source: it matches the
published PDF in text and equation numbering, and adds one identity from the
defence slides, `b₁ = z₁/(z₁ + z₂)` (§2.7.1). All equation numbers here refer
to it. One change of notation: the cohort effect in eq. (15) is written `ηⱼ`
(`μⱼ = μ + τ ηⱼ`) instead of `εⱼ`, so that it is not confused with the noise
`εⱼₜ`.

## Building

Lean and Mathlib are pinned (`lean-toolchain`, `lakefile.toml`,
`lake-manifest.json`):

    lake exe cache get   # download prebuilt Mathlib
    lake build

Blueprint and checks (needs graphviz and a TeX install with xelatex):

    pip install leanblueprint
    cd blueprint && leanblueprint pdf && leanblueprint web && cd ..
    python3 scripts/blueprint_check.py
    lake env lean --run scripts/CheckDecls.lean blueprint/lean_decls

App tests: `node --test app/*.test.js`.

Step-by-step for each part (app, studies, Lean, scripts, PDFs), e.g. from the Zenodo zip: [`notes/local-setup.md`](notes/local-setup.md).

CI (`.github/workflows/blueprint.yml`) checks the Lean proofs, builds the documents
above and the articles, tests the app, and deploys them to GitHub Pages on every push to
`main`. The **lean** cloud environment runs `scripts/fetch_mathlib.sh --build`
(installs elan, fetches the Mathlib cache, builds the project);
`setup-script.sh` is a reference copy of that setup script. [`CLAUDE.md`](CLAUDE.md)
has the working rules.

## Using it as a library

Add the package to your `lakefile.toml`, pinned to a release:

    [[require]]
    name = "credibility"
    git = "https://github.com/mikaelandblom-coder/credible-lean"
    rev = "v4.1.0"

A Lake project has one Mathlib. Ours is pinned in `lake-manifest.json`
(Lean `lean-toolchain`); use the same Mathlib commit and toolchain, or expect
to fix breakage after a Mathlib bump. Then `lake exe cache get && lake build`.

Declaration names are not frozen: the project favours one general statement
over old forms, so a theorem may be renamed, moved or merged between releases
(each thesis result keeps its equation number in the docstring). Pin a tag and
expect to update names when you move to the next one. The steadiest entry
points are the `Core` results below and the Mathlib-style lemmas in
`Credibility/ForMathlib/`.

The general results need only a positive definite covariance matrix and are
not specific to insurance (they hold for any finite set of correlated
estimates, e.g. small-area estimation):

    import Credibility

    open Credibility
    #check @glsWeight_optimal          -- GLS weights minimise bᵀKb subject to Σ b = 1
    #check @BlendMoments.bestZ_optimal -- the best credibility factor of a blend
    #check @Core.bestZ_eq              -- that factor from K, τ² and v (thesis eq. 26)
    #check @Core.blup_optimal          -- BLUP of a general target with fixed effects

Each file's module docstring says what it proves; the
[blueprint](https://mikaelandblom-coder.github.io/credible-lean/) links each
statement to its source line. Second moments are given numbers in the core;
the moment files (`*Moments.lean`) prove they are the covariances of any
random variables with those moments. Files ending in `Normal` assume normal
noise; nothing else depends on them. Field-neutral lemmas (matrix spectra,
covariance of sums, sums over pairs) live in `Credibility/ForMathlib/` under
Mathlib-style names (`Matrix.…`, `Finset.…`, `ProbabilityTheory.…`).

Before building your own model on a structure (`Model`, `Unequal`, `Shock`, `Factor`,
`Kalman`, `FreqSev`): [`notes/definitions-audit.md`](notes/definitions-audit.md) lists which of
its fields are assumptions, which thesis equation each comes from, and which `Core` theorems
take `K.PosDef` as a hypothesis.

## Contributing

Contributions, AI-assisted ones included, are welcome as pull requests from a fork,
reviewed by hand one by one; see [`CONTRIBUTING.md`](CONTRIBUTING.md) and, for
Claude Code in the cloud, [`notes/contributor-environments.md`](notes/contributor-environments.md).

## Citing

Please cite the paper, *Credibility for correlated data: one covariance matrix from pricing to reserving, checked in Lean*
(GitHub's "Cite this repository" gives it, from
[`CITATION.cff`](CITATION.cff)). To cite the code, use the Zenodo concept DOI
[10.5281/zenodo.24054631](https://doi.org/10.5281/zenodo.24054631), which
always resolves to the latest release. The 2023 thesis is the original
source of the correlated model.

## How it was made

The mathematics is Mikael Andblom's: the thesis, which statements to
formalize, the extensions, and the judgement on what the findings mean.
The Lean proofs, blueprint text and scripts were written by Claude Code
(Anthropic) in conversation with the author. Correctness doesn't rest on trusting
that: Lean checks every proof, and CI checks that no proof depends on
`sorry` or extra axioms.

## License

Apache-2.0 (see [LICENSE](LICENSE)), the same as Mathlib. This covers the
Lean code, blueprint, notes and scripts. The thesis source and slides in
`thesis/` are © Mikael Andblom and not covered by it (see
[`thesis/LICENSE`](thesis/LICENSE)).
