#!/bin/bash
# `lake build`, one at a time: waits for a build already running through this script
# (the one SessionStart starts in the background) instead of running beside it.
# Two builds at once remove each other's files: "no such file or directory" (2026-12-31).
#   bash scripts/build.sh [targets]     same arguments and exit code as `lake build`
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.." || exit 1
mkdir -p .lake
command -v flock >/dev/null 2>&1 || exec lake build "$@"   # e.g. macOS
flock -n .lake/build.lock true || echo "build.sh: waiting for the build that is running" >&2
# -o: lake's children do not inherit the lock, so it ends with the build.
exec flock -o .lake/build.lock lake build "$@"
