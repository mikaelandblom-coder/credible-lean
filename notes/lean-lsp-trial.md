# Trial of lean-lsp-mcp: baseline and plan (2026-12-25)

Tool: <https://github.com/oOo0oOo/lean-lsp-mcp> (MIT, "beta" per its README). Set up 2026-12-25 (step 1 below); not yet tried on a task.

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

## Step 1 done (2026-12-25, a chat in lean; no `.lean` file changed)

- `.mcp.json` starts `scripts/lean_mcp.sh`, which runs `uvx` with `lean-lsp-mcp==0.33.0` and
  `--exclude-newer 2026-12-25` (holds its dependencies too). Four remote search tools off.
  Tool time limit 600 s (this cloud session sets `MCP_TOOL_TIMEOUT` to 60 s).
- Without `lake` or a built Mathlib the script exits at once, so a Default chat should only show a
  failed server, and no Mathlib is fetched (the Python client would run `cache get` otherwise).
- The script does not wait for `lake build`. The server starts `lake serve` at the first file
  tool call, so run `lake build` and let it finish before that call.
- Run here, by an MCP client of my own with the `.mcp.json` command (not by Claude Code): start
  and tool list 2.5 s with an empty `uv` cache; 18 tools, none of the four; first
  `lean_diagnostic_messages` 35 s, a second file 14 s, no errors reported; `lean_local_search`
  found a repo lemma. The two Default-like cases (no `lake`, no built Mathlib) exit 1 as intended.
- From the Claude Code docs (not tried): a cloud session loads a repo's `.mcp.json` without asking
  for approval, only when it has a single repository and is not a project thread; a server that
  fails to start leaves the session running without its tools.

Still to check in fresh chats:
- lean: `lean-lsp` is connected (`/mcp`, or its tools turn up in ToolSearch), a call works, the
  four search tools are absent, and whether tool calls ask for permission on the phone.
- Default: the chat starts and works as before, with the server only reported as failed.
- Whether the first call right after start is slow or fails when the snapshot is behind `main`.
- Memory with several files open (not measured; 15 GB machine).

The script runs for anyone who opens the repo in Claude Code and approves the server. Lean code
passed to `lean_run_code` or `lean_multi_attempt` runs on the machine outside the Bash
permission rules.
