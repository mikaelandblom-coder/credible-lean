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
| Projection on valid tables, `Fitting/ConeProjection.lean` (chapter 16) | **Built 2026-12-26**, Finding 200, `Price/ProjectedTable.lean`: `Core.volLoss_le_of_proj` (nearer to the truth and no worse rates: known tariff, equal noise), `Core.volLoss_le_of_isPosPart` (any design and volumes, contrasts in units of the noise) | The plain projection can hurt with a fitted mean or unequal noise (proved). Open: damping after it; unbalanced tables from the same data |
| Held-out scores, `Selection/CrossFit.lean` (chapter 21) | **Built 2026-12-26**: `CrossFit.heldOut_blup_bs` joins Findings 65 and 19 in one theorem on the best rule | Fitted moments: their price is not in the bound |
| Tariff-credibility loop (chapter 15) | Tariff first, then experience, is the joint BLUP (`thm:tariffThenExperience`, linear case) | How the loop's fixed point relates to it |

**After the chat of 2026-12-26:** 181 loose of 1,387 (before: 187 of 1,371). Five of chapter 16's seven are no longer loose; the other two are leaves that nothing on rates needs.
The new `thm:IsPosPart_proj` is used; `thm:sameData_proj` is loose because it compares with any rule `C ⪰ 0`, without naming the best one. No link was added that is not a reference in the Lean proof.
The double label is gone: the second theorem is `thm:ShrinkBorder_pool`. Both rest on one expansion, `lem:shrink_mix` (`NoiseMisstated.integral_sq_mix`), so no island. The remark on Finding 155 means the first theorem, that on Finding 163 both.
