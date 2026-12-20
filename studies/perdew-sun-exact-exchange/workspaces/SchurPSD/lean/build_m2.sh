#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$(git -C "$SCRIPT_DIR" rev-parse --show-toplevel)"
src="$SCRIPT_DIR/PerdewSunSchurPSD"
out=.lake/build/lib/lean/PerdewSunSchurPSD
mkdir -p "$out"
for module in SchurPSDDuality M2RationalCertificate M2UniformCertified; do
  ./scripts/build_queue.sh lake env lean -o "$out/$module.olean" "$src/$module.lean"
  mapfile -t thms < <(awk '/^theorem / {print "PerdewSunSchurPSD." $2}' "$src/$module.lean")
  ./scripts/verify_axioms.sh "PerdewSunSchurPSD.$module" "${thms[@]}"
done
