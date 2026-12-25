#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export PYTHONDONTWRITEBYTECODE=1
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
lake build FormalChemResearch
