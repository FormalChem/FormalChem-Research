#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export CRNT_BUILD_SLOTS="${CRNT_BUILD_SLOTS:-8}"
export CRNT_LAKE_JOBS="${CRNT_LAKE_JOBS:-1}"
export CRNT_LEAN_THREADS="${CRNT_LEAN_THREADS:-2}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../../.." && pwd)"
EVIDENCE_SCHUR="$REPO_ROOT/studies/perdew-sun-exact-exchange/evidence/SchurPSD"
cd "$REPO_ROOT"
AUDIT_PATTERNS="$EVIDENCE_SCHUR/lean_audit_patterns.txt"
LEAN_DIR="$SCRIPT_DIR/PerdewSunSchurPSD"
BUILD_DIR=".lake/build/lib/lean/PerdewSunSchurPSD"
LOG="$LEAN_DIR/FullAxiomAudit.log"
if [[ "${1:-}" == "--log" && -n "${2:-}" ]]; then
  LOG="$2"
fi

modules=(
  SchurPSDDuality M2RationalCertificate M2UniformCertified M3NonSphericalN2
  M1AllDensityMaster M1CertData M1AllDensityCertified StructuralObstructions
  M1MellinAPI M1ContactBridge
  M1MellinCertDataCore M1MellinCertDataExp M1MellinCertDataTrig M1MellinCertDataRadial
  M1MellinInterval M1MellinCertDataAPI M1MellinCertDataLow M1MellinShardActive
  M1MellinCertDataGaussian M1MellinCertDataGaussianReal M1MellinCertified
  M2ContrastData M2ContrastRadial SchurPSDL2Cost M2LowContrast
  TwoCellCompression TwoDropletMoments TwoDropletObstruction
  ConstantContactProjection ConstantContactBubble ConstantContactSharp
  CoreTangent TwoDropletUpper LocalizedAngularDual
)
declare -A expected=(
  [SchurPSDDuality]=27 [M2RationalCertificate]=1 [M2UniformCertified]=28 [M3NonSphericalN2]=27
  [M1AllDensityMaster]=20 [M1CertData]=29 [M1AllDensityCertified]=10 [StructuralObstructions]=45
  [M1MellinAPI]=9 [M1ContactBridge]=12
  [M1MellinCertDataCore]=39 [M1MellinCertDataExp]=10 [M1MellinCertDataTrig]=6 [M1MellinCertDataRadial]=9
  [M1MellinInterval]=8 [M1MellinCertDataAPI]=11 [M1MellinCertDataLow]=0 [M1MellinShardActive]=2
  [M1MellinCertDataGaussian]=28 [M1MellinCertDataGaussianReal]=6 [M1MellinCertified]=2
  [M2ContrastData]=2 [M2ContrastRadial]=5 [SchurPSDL2Cost]=3 [M2LowContrast]=2
  [TwoCellCompression]=1 [TwoDropletMoments]=16 [TwoDropletObstruction]=2
  [ConstantContactProjection]=4 [ConstantContactBubble]=8 [ConstantContactSharp]=3
  [CoreTangent]=7 [TwoDropletUpper]=10 [LocalizedAngularDual]=10
)
scan_lean_file() {
  python3 -B - "$1" "$AUDIT_PATTERNS" <<'PY'
import re, sys
from pathlib import Path

path = Path(sys.argv[1])
raw = path.read_text()
raw_lines = raw.splitlines()
CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^'\n]|')|[^\\\n'])'")
RAW_START = re.compile(r'r(#*)"')

def is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"

out = []
i, n, depth = 0, len(raw), 0
in_str = False
while i < n:
    c = raw[i]
    nxt = raw[i + 1] if i + 1 < n else ""
    if depth > 0:
        if c == "/" and nxt == "-":
            depth += 1; out.extend("  "); i += 2
        elif c == "-" and nxt == "/":
            depth -= 1; out.extend("  "); i += 2
        else:
            out.append("\n" if c == "\n" else " "); i += 1
    elif in_str:
        if c == "\\" and i + 1 < n:
            out.append(" "); out.append("\n" if nxt == "\n" else " "); i += 2
        elif c == '"':
            in_str = False; out.append(" "); i += 1
        else:
            out.append("\n" if c == "\n" else " "); i += 1
    else:
        if c == "-" and nxt == "-":
            while i < n and raw[i] != "\n":
                out.append(" "); i += 1
        elif c == "/" and nxt == "-":
            depth = 1; out.extend("  "); i += 2
        elif c == "«":
            end_pos = raw.find("»", i + 1)
            if end_pos != -1:
                stop = end_pos + 1
                for ch in raw[i:stop]:
                    out.append("\n" if ch == "\n" else " ")
                i = stop
            else:
                out.append(c); i += 1
        elif c == "r" and not (i > 0 and is_ident_char(raw[i - 1])):
            m_raw = RAW_START.match(raw, i)
            if m_raw:
                end_tok = '"' + m_raw.group(1)
                j = m_raw.end()
                end_pos = raw.find(end_tok, j)
                stop = n if end_pos == -1 else end_pos + len(end_tok)
                for ch in raw[i:stop]:
                    out.append("\n" if ch == "\n" else " ")
                i = stop
            else:
                out.append(c); i += 1
        elif c == "'" and not (i > 0 and is_ident_char(raw[i - 1])):
            m_ch = CHAR_LIT.match(raw, i)
            if m_ch:
                out.extend(" " * (m_ch.end() - i))
                i = m_ch.end()
            else:
                out.append(c); i += 1
        elif c == '"':
            in_str = True; out.append(" "); i += 1
        else:
            out.append(c); i += 1
clean = "".join(out)

common, bridge = Path(sys.argv[2]).read_text().splitlines()
kw = re.compile(common)
ext = re.compile(r"@\[[^\]]*\bextern\b[^\]]*\]", re.DOTALL)
hits = []
for m in kw.finditer(clean):
    ln = clean.count("\n", 0, m.start()) + 1
    line = raw_lines[ln - 1]
    if (
        path.name == "M1AllDensityMaster.lean"
        and ln == 796
        and m.group(0) == "macro"
        and line == 'local macro "scalar_interval_cert" l:term:max r:term:max : tactic =>'
    ):
        continue
    hits.append(f"{path.name}:{ln}:{m.group(0)}: {line.strip()}")
for m in ext.finditer(clean):
    ln = clean.count("\n", 0, m.start()) + 1
    hits.append(f"{path.name}:{ln}:@[extern]: {raw_lines[ln - 1].strip()}")
if hits:
    sys.stderr.write("\n".join(hits) + "\n")
    sys.exit(1)
PY
}

if [[ "${1:-}" == "--scan-only" && -n "${2:-}" ]]; then
  scan_lean_file "$2"
  exit $?
fi

TMP_LOG="$(mktemp)"
cleanup() { rm -f "$TMP_LOG"; }
trap cleanup EXIT
fail() { printf 'FAIL: %s\n' "$*" >&2; exit 1; }

# 0. Verify every .lean source in $LEAN_DIR is registered in modules.
for src in "$LEAN_DIR"/*.lean; do
  mod="$(basename "$src" .lean)"
  [[ -n "${expected[$mod]+x}" ]] || fail "unregistered Lean module on disk: $src"
done

# 1. Verify source freshness, no forbidden constructs (lexical scan), and upstream dependency timestamps.
for mod in "${modules[@]}"; do
  src="$LEAN_DIR/$mod.lean"
  obj="$BUILD_DIR/$mod.olean"
  [[ -f "$src" ]] || fail "missing $src"
  [[ -f "$obj" ]] || fail "missing $obj"
  [[ "$obj" -nt "$src" ]] || fail "$obj must be newer than $src"
  if ! forbidden_hits=$(scan_lean_file "$src" 2>&1); then
    fail "$src contains forbidden construct: $forbidden_hits"
  fi
  while IFS= read -r dep; do
    dep_obj="$BUILD_DIR/$dep.olean"
    [[ -f "$dep_obj" ]] || fail "$mod imports missing dependency $dep_obj"
    [[ ! "$dep_obj" -nt "$obj" ]] || fail "$obj is older than upstream dependency $dep_obj"
  done < <(awk '$1 == "import" && $2 ~ /^PerdewSunSchurPSD\./ {sub(/^PerdewSunSchurPSD\./, "", $2); print $2}' "$src")
done

# 2. Audit every explicit public theorem across all 31 modules.
total=0
summary=()
for mod in "${modules[@]}"; do
  ns=PerdewSunSchurPSD
  case "$mod" in
    M1CertData) ns+=.M1Interval ;;
    StructuralObstructions) ns+=.StructuralObstructions ;;
    M1MellinCertDataCore|M1MellinCertDataExp|M1MellinCertDataTrig|M1MellinCertDataRadial|M1MellinInterval|M1MellinCertDataAPI) ns+=.MellinInterval ;;
    M1MellinCertDataLow|M1MellinShardActive) ns+=.MellinInterval.Low ;;
    M1MellinCertDataGaussian) ns+=.GaussianData ;;
    M1MellinCertDataGaussianReal) ns+=.GaussianFallback ;;
    TwoCellCompression|TwoDropletMoments|TwoDropletUpper) ns+=.TwoDroplet ;;
    ConstantContactProjection|ConstantContactBubble|ConstantContactSharp) ns+=.ConstantContact ;;
  esac
  mapfile -t decls < <(awk -v ns="$ns" '$1 == "theorem" {print ns "." $2} /^@\[[^]]*\][[:space:]]+theorem[[:space:]]+/ {sub(/^@\[[^]]*\][[:space:]]+theorem[[:space:]]+/, ""); sub(/[^[:alnum:]_.'\''].*$/, ""); print ns "." $0}' "$LEAN_DIR/$mod.lean")
  count=${#decls[@]}
  [[ "$count" == "${expected[$mod]}" ]] || fail "$mod: expected ${expected[$mod]} public theorems, found $count"
  if (( count == 0 )); then
    printf '=== Auditing PerdewSunSchurPSD.%s (0 public theorems; data-only module, .olean & upstream checks passed) ===\n' "$mod" | tee -a "$TMP_LOG"
    summary+=("PASS: $mod 0/0 (data-only)")
    continue
  fi
  printf '=== Auditing PerdewSunSchurPSD.%s ===\n' "$mod" | tee -a "$TMP_LOG"
  for ((offset=0; offset<count; offset+=45)); do
    ./scripts/verify_axioms.sh "PerdewSunSchurPSD.$mod" "${decls[@]:offset:45}" 2>&1 | tee -a "$TMP_LOG"
  done
  summary+=("PASS: $mod $count/$count")
  total=$((total + count))
done
printf '%s\n' "${summary[@]}" "PASS: total $total/$total across ${#modules[@]} modules" | tee -a "$TMP_LOG"
chmod 0644 "$TMP_LOG"
mv -f "$TMP_LOG" "$LOG"
