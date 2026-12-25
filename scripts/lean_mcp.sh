#!/bin/bash
# Starts the lean-lsp MCP server named in .mcp.json (trial, notes/lean-lsp-trial.md).
# The arguments go to `uvx`; the version pin is in .mcp.json.
#
# Where Lean is not set up (the Default environment) it exits at once: the chat
# then runs without the server, and nothing tries to fetch Mathlib.
# It does not wait for `lake build` (that would hit the MCP start timeout);
# `lake serve` starts only at the first tool call, so run `lake build` before it.
set -u
cd "$(dirname "$0")/.." || exit 1
export PATH="$HOME/.elan/bin:$PATH"   # not on PATH for MCP servers

if ! command -v lake >/dev/null 2>&1 || [ ! -d .lake/packages/mathlib/.lake/build ]; then
  echo "lean_mcp: Lean or the Mathlib cache is missing (not the lean environment); server not started." >&2
  exit 1
fi
command -v uvx >/dev/null 2>&1 || { echo "lean_mcp: uvx not found (install uv)." >&2; exit 1; }

export LEAN_PROJECT_PATH="$PWD"
exec uvx "$@"
