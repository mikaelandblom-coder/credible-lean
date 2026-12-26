# Loose parts of the framework: which bridges exist, which are missing (2026-12-26)

Owner's question on the theory map (`notes/theory-map.md`): do the loose statements mean work not yet connected?
"Loose" = rests on none of the three centres (data, best rule, estimates) and is not used by a statement that does.
`python3 scripts/blueprint_map.py --loose` lists them: 187 of 1,371. *Exploration*: no proof was attempted; what follows was read
in the sources and `FINDINGS.md`, not checked in Lean.

**Correction.** The owner was told that 32 loose statements are about "tapering and damping". That is the chapter's title. By
content 20 of them are the tariff variance and the tariff-credibility loop, 5 are statistics per year, 7 are damping and tapering.
The two bridges then proposed as missing (held-out score of the fitted best rule; loss of a tapered or projected `K̂`) partly exist:

| Loose part | Bridge that exists | What is not connected |
|---|---|---|
| Damping, `Fitting/Damping.lean`, `OffDiagonal.lean` (chapter 15) | Rates: Findings 132, 149, 196; `Price/DampedTable.lean`, `DampedBlend.lean`, `Fitting/DampingTarget.lean` | Two definitions, `Core.dampedCov` and `shrinkOffDiag`, agree when the variances do (`shrinkOffDiag_eq`). Finding 149: the table's error cannot tell what the rates lose |
| Distance taper (chapter 15) | None found by name | What a tapered table costs the rates |
| Projection on valid tables, `Fitting/ConeProjection.lean` (chapter 16, all 7 loose) | None found: no other Lean file names its two main theorems. `app/engine.js` (`projectPSD`) uses the projection | Closer to the truth in the `H`-norm is proved; nothing says the rates get better |
| Held-out scores, `Selection/CrossFit.lean` (chapter 21) | Finding 65: BLUP against Bühlmann-Straub, with Finding 19's ratio, but joined in prose (`rem` after `lem:one_sub_inv_kantorovich`), not in one theorem | One statement about the held-out score of the best rule |
| Tariff-credibility loop (chapter 15) | Tariff first, then experience, is the joint BLUP (`thm:tariffThenExperience`, linear case) | How the loop's fixed point relates to it |

Also open: the label `thm:ShrinkBorder` stands on two theorems in chapter 24 (`notes/theory-map.md`, last paragraph).
