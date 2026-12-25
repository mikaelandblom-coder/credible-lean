# Trial of lean-lsp-mcp: baseline and plan (2026-12-25)

Tool: <https://github.com/oOo0oOo/lean-lsp-mcp> (MIT, "beta" per its README). Nothing installed yet.

## Baseline: one Lean chat (roadmap 2q, Finding 191; transcript session_01XPXm16KyuuMErL7XdRw2mG)

Threshold set before counting: builds plus lemma searches at least 25 % of usage
(token cost per model call where recorded).

| Measure | Lean runs | Declaration searches | Whole chat |
|---|---|---|---|
| Tool calls | 14 (26 `lake` runs) | 6 | 59 |
| Time | at most 323 s | not separated | 1,489 s |
| Tool output, characters | about 21,000 (split by hand) | at most 62,000 | 373,000 |
| Usage of the issuing model calls | 52 % | 12 % | 35 calls |

- By the threshold as set: 64 % (61 to 66 % over other price weights), so a trial.
- Post hoc: that overstates what the tool can change, since those calls also write proofs and documents.
  Write-compile-fix calls: 33 % of usage, about 17 % being re-read history. Lean and search output
  with re-reading: about 4 %. Searches seen were greps of this repo, none of Mathlib.
- Weights (assumed usual ratios, not checked for the model): cache read 0.1, one-hour write 2,
  five-minute write 1.25, output 5. Output tokens are recorded only as a total and were spread by
  the length each call wrote.

## Trial (proposed)

1. Setup chat (lean): add it through `.mcp.json`, version pinned, remote search tools off
   (`LEAN_MCP_DISABLED_TOOLS=lean_leansearch,lean_loogle,lean_leanfinder,lean_hammer_premise`).
   Its README asks for `uv`, a finished `lake build` before the server starts, and `rg` for local search.
2. The next real Lean task, in a new chat, is the trial.
3. Proposed bar, set before the trial: keep it if write-compile-fix calls (builds and the tool's own
   calls together) take under 17 % of usage, half the baseline; otherwise remove it. One chat against
   one chat, on different tasks, shows only a large difference.
