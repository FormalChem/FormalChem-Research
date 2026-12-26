#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export PYTHONDONTWRITEBYTECODE=1
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
# The registered audit builds the library and all audit targets together.
scripts/verify_axioms.sh --all-registered
lake --wfail -q --no-build build FormalChemResearch
