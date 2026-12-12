#!/bin/bash
# Copy of the "lean" cloud environment's setup script (kept here for reference;
# the environment runs its own stored copy, from the directory holding the checkout).
# Installs elan/Lean, fetches the Mathlib cache and builds the project, so the
# environment snapshot has all of it on disk. A new chat then rebuilds only the
# files changed since the snapshot.
# mathlib pin: 7a77fffb (Lean v4.37.0-rc2, 2026-12-12); a bump chat updates this line to rebuild the snapshot.
if [ -d credible-lean ]; then bash credible-lean/scripts/fetch_mathlib.sh --build; fi
