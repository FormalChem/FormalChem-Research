#!/usr/bin/env bash
# Stage 6 bridge audit: PerdewSunSchurPSD6 continuous-analysis modules.
#
# Fail-closed audit of the 14 additive Lean 4.34.1 modules that make up the continuous-analysis
# bridge.  Every check below is falsifiable:
#
#  * module registration and symlink discovery;
#  * a Lean-aware lexical scan of every module source;
#  * `.olean` freshness including upstream dependencies, with a conditional aggregate PASS;
#  * DCT-I constant parity against the Stage 5 continuum verifier, matched on sources whose Lean
#    comments/strings and C++ comments have been stripped first, so a value hidden in a comment can
#    never satisfy the check;
#  * an exact `--standard` CLI branch assertion on the C++ verifier;
#  * public-theorem enumeration taken from the **compiled Lean environment** rather than from the
#    source text, so indentation and multi-line declarations cannot hide or forge a declaration;
#  * the axiom audit of every enumerated public declaration;
#  * the measured build metrics, cross-checked field by field against the sources, the `.olean`s on
#    disk and the environment enumeration, under a strict RFC 8259 parser that rejects duplicate
#    keys and booleans masquerading as numbers;
#  * the frozen-baseline immutability check.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export CRNT_BUILD_SLOTS="${CRNT_BUILD_SLOTS:-8}"
export CRNT_LAKE_JOBS="${CRNT_LAKE_JOBS:-1}"
export CRNT_LEAN_THREADS="${CRNT_LEAN_THREADS:-2}"
AUDIT_PATTERNS="$(cd "$(dirname "$0")/.." && pwd -P)/lean_audit_patterns.txt"
ROOT="$(cd "$(dirname "$0")/../../../.." && pwd -P)"
cd "$ROOT"
LEAN_DIR="attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD6"
FROZEN_DIR="attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD"
BUILD_DIR=".lake/build/lib/lean/PerdewSunSchurPSD6"
FROZEN_BUILD_DIR=".lake/build/lib/lean/PerdewSunSchurPSD"
LOG="$LEAN_DIR/STAGE6_BRIDGE_AUDIT.log"
METRICS="$LEAN_DIR/BUILD_METRICS.json"
CPP_VERIFIER="attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5a_push/verify_m1_laguerre.cpp"
BASELINE=1d9ba43c086435671125f7d092ada29fff314f7b

# Topological order of the real import DAG (verified against the compiled `.olean` module headers
# in §3): every `PerdewSunSchurPSD6.*` import of an entry must appear strictly earlier in this list.
expected_modules=(S6Phase S6Laguerre S6GaussianMoment S6HankelPair S6ComplexGram S6SlowRay
  S6ComplexSchur S6TruncationSet S6YukawaUniform S6TailSlab S6SmallScale S6ChebyshevLobatto
  S6CompactInterior S6Assembly)

# Exact public-theorem counts, as enumerated from the *compiled* environment of each module
# (`ConstantInfo.thmInfo`, module-local, non-private, non-internal).  These are immune to
# indentation, `protected`/`noncomputable` prefixes and multi-line declarations.
#
# Re-measured on the frozen modules after the Stage 6 additions, `S6Assembly` included once the
# remaining additions (`complexScaledSmoothResidual_holomorphic_envelope` and the `dct_witness_*`
# family) were frozen.
declare -A expected_theorems=(
  [S6Phase]=11 [S6Laguerre]=18 [S6GaussianMoment]=9 [S6HankelPair]=14 [S6ComplexGram]=48
  [S6SlowRay]=23 [S6ComplexSchur]=4 [S6TruncationSet]=3 [S6YukawaUniform]=26
  [S6TailSlab]=54 [S6SmallScale]=34 [S6ChebyshevLobatto]=161 [S6CompactInterior]=129
  [S6Assembly]=196
)

fail=0
note() { printf '%s\n' "$*" | tee -a "$LOG"; }
ok() { printf 'PASS  %s\n' "$*" | tee -a "$LOG"; }
bad() { printf 'FAIL  %s\n' "$*" | tee -a "$LOG"; fail=1; }

WORK="$(mktemp -d "${TMPDIR:-/tmp}/crnt-stage6.XXXXXXXX")"
trap 'rm -rf -- "$WORK"' EXIT

: > "$LOG"
note "== PerdewSunSchurPSD6 Stage 6 bridge audit =="
note "commit $(git rev-parse HEAD 2>/dev/null || echo unknown)"
note "toolchain $(cat lean-toolchain)"

# ---------------------------------------------------------------------------------------------
# 1. Module registration: exactly the 14 expected sources, nothing missing, nothing extra, no
#    duplicate entry in the module list, and no symlinked `.lean` silently shadowing a real source.
# ---------------------------------------------------------------------------------------------
mapfile -t sources < <(find "$LEAN_DIR" -name '*.lean' | sort)
note "discovered ${#sources[@]} .lean source file(s)"
dups=$(printf '%s\n' "${expected_modules[@]}" | sort | uniq -d | tr '\n' ' ')
if [[ -n "${dups// }" ]]; then
  bad "duplicate module names in expected_modules: ${dups}"
else
  ok "no duplicate module names in expected_modules"
fi
absent=()
for m in "${expected_modules[@]}"; do
  [[ -f "$LEAN_DIR/$m.lean" ]] || absent+=("$m")
done
if ((${#absent[@]})); then
  bad "missing module source(s) (${#absent[@]}/14): ${absent[*]}"
else
  ok "all 14 module sources present"
fi
extra=()
symlinked=()
for s in "${sources[@]}"; do
  base=$(basename "$s" .lean)
  [[ " ${expected_modules[*]} " == *" $base "* ]] || extra+=("$s")
  [[ -L "$s" ]] && symlinked+=("$s")
done
if ((${#extra[@]})); then
  bad "unregistered .lean source(s): ${extra[*]}"
else
  ok "no unregistered .lean sources"
fi
if ((${#symlinked[@]})); then
  bad "symlinked .lean source(s) discovered: ${symlinked[*]}"
else
  ok "no symlinked .lean sources"
fi
if ((${#sources[@]} != 14)); then
  bad "expected exactly 14 .lean sources, found ${#sources[@]}"
fi

# ---------------------------------------------------------------------------------------------
# 2. Lean-aware lexical forbidden-construct scan (comments, strings, raw strings, char literals
#    stripped exactly as in lean/verify_all.sh), plus the Stage 6 compiler-trust rule.
#
#    String interpolation is code, not prose.  `s!"{1 + 2}"` is real Lean, so a scanner
#    that blanks the whole interpolated literal would let it through.  The shared lexer below keeps
#    every `{ ... }` antiquotation — with nested strings, comments and braces — verbatim and blanks
#    only the literal prose between antiquotations, so an interpolated keyword is caught.  Both
#    introducer forms are recognised regardless of the whitespace or comments sitting between the
#    introducer and the opening quote: `<ident>!` (`s!`, `m!`, `f!`, ...) and `dbg_trace`.
# ---------------------------------------------------------------------------------------------
cat > "$WORK/lean_lex.py" <<'PY'
import re

CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^'\n]|')|[^\\\n'])'")
RAW_START = re.compile(r'r(#*)"')
IDENT_BANG = re.compile(r"[A-Za-z_À-\U0010ffff][A-Za-z0-9_'!?.]*!$")
DBG_TRACE = re.compile(r"(?<![A-Za-z0-9_'])dbg_trace$")
# Longest identifier prefix inspected when deciding whether a `"` is interpolated; long enough for
# any real `<ident>!`/`dbg_trace` introducer, and a truncated window can only add matches (which
# fails closed), never remove them.
INTERP_WINDOW = 128


def is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'"


def _opens_interpolation(raw: str, sig_end: int) -> bool:
    """True when the significant code ending at `sig_end` introduces an interpolated string.

    Lean interpolation is `<ident>!"` (`s!`, `m!`, `f!`, ...) or `dbg_trace "..."`, and arbitrary
    whitespace — or a comment — may sit between the introducer and the `"`.  `sig_end` is the
    offset just past the last *significant* code character of the enclosing code frame, so comments
    and whitespace have already been skipped and cannot hide the introducer.
    """
    if sig_end <= 0:
        return False
    window = raw[max(0, sig_end - INTERP_WINDOW):sig_end]
    if IDENT_BANG.search(window) is not None:
        return True
    return DBG_TRACE.search(window) is not None


def strip_text(raw: str) -> str:
    """Blank comments/literals, preserving newlines and every string-antiquotation body."""
    out = []
    n = len(raw)
    # Frames: {'kind': 'code', 'brace': None | int, 'last_sig': int}
    #         | {'kind': 'block', 'depth': int} | {'kind': 'string', 'interp': bool}
    # `last_sig` is the offset just past the last significant code character of the frame: comments
    # and whitespace do not advance it, so a `"` can still see the `<ident>!`/`dbg_trace` introducer
    # that precedes it.
    frames = [{"kind": "code", "brace": None, "last_sig": 0}]
    i = 0
    while i < n:
        frame = frames[-1]
        c = raw[i]
        nxt = raw[i + 1] if i + 1 < n else ""
        kind = frame["kind"]
        if kind == "code":
            if c == "/" and nxt == "-":
                frames.append({"kind": "block", "depth": 1})
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "-":
                while i < n and raw[i] != "\n":
                    out.append(" ")
                    i += 1
            elif c == "«":  # «quoted identifier»
                end = raw.find("»", i + 1)
                if end == -1:
                    out.append(c)
                    frame["last_sig"] = i + 1
                    i += 1
                else:
                    for ch in raw[i:end + 1]:
                        out.append("\n" if ch == "\n" else " ")
                    frame["last_sig"] = end + 1
                    i = end + 1
            elif c == "r" and not (i > 0 and is_ident_char(raw[i - 1])):
                m_raw = RAW_START.match(raw, i)
                if m_raw:
                    end_tok = '"' + m_raw.group(1)
                    end_pos = raw.find(end_tok, m_raw.end())
                    stop = n if end_pos == -1 else end_pos + len(end_tok)
                    for ch in raw[i:stop]:
                        out.append("\n" if ch == "\n" else " ")
                    frame["last_sig"] = stop
                    i = stop
                else:
                    out.append(c)
                    frame["last_sig"] = i + 1
                    i += 1
            elif c == "'" and not (i > 0 and is_ident_char(raw[i - 1])):
                m_ch = CHAR_LIT.match(raw, i)
                if m_ch:
                    out.extend(" " * (m_ch.end() - i))
                    frame["last_sig"] = m_ch.end()
                    i = m_ch.end()
                else:
                    out.append(c)
                    frame["last_sig"] = i + 1
                    i += 1
            elif c == '"':
                out.append(" ")
                frames.append(
                    {"kind": "string", "interp": _opens_interpolation(raw, frame["last_sig"])}
                )
                i += 1
            elif frame["brace"] is not None and c == "{":
                frame["brace"] += 1
                frame["last_sig"] = i + 1
                out.append(c)
                i += 1
            elif frame["brace"] is not None and c == "}":
                if frame["brace"] == 0:
                    frames.pop()
                else:
                    frame["brace"] -= 1
                out.append(c)
                i += 1
            else:
                out.append(c)
                if not c.isspace():
                    frame["last_sig"] = i + 1
                i += 1
        elif kind == "block":
            if c == "/" and nxt == "-":
                frame["depth"] += 1
                out.append("  ")
                i += 2
            elif c == "-" and nxt == "/":
                frame["depth"] -= 1
                out.append("  ")
                i += 2
                if frame["depth"] == 0:
                    frames.pop()
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        else:  # string
            if c == "\\" and i + 1 < n:
                out.append(" ")
                out.append("\n" if nxt == "\n" else " ")
                i += 2
            elif c == '"':
                frames.pop()
                out.append(" ")
                i += 1
            elif frame["interp"] and c == "{":
                out.append("{")
                frames.append({"kind": "code", "brace": 0, "last_sig": i + 1})
                i += 1
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
    return "".join(out)
PY

# The scanner itself.  It imports the shared lexer so §2 and §4 cannot drift apart.
SCANNER="$WORK/lean_source_scan.py"
cat > "$SCANNER" <<'PY'
import importlib.util, re, sys
from pathlib import Path

spec = importlib.util.spec_from_file_location("lean_lex", Path(sys.argv[2]) / "lean_lex.py")
lean_lex = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lean_lex)

path = Path(sys.argv[1])
raw = path.read_text()
raw_lines = raw.splitlines()
clean = lean_lex.strip_text(raw)
if clean.count("\n") != raw.count("\n"):
    sys.stderr.write(f"{path.name}: lexer changed the line count\n")
    sys.exit(1)

common, bridge = Path(sys.argv[3]).read_text().splitlines()
kw = re.compile(common + "|" + bridge)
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

for s in "${sources[@]}"; do
  if out=$(python3 -B "$SCANNER" "$s" "$WORK" "$AUDIT_PATTERNS" 2>&1); then
    ok "lexical scan $(basename "$s")"
  else
    bad "lexical scan $(basename "$s")"
    printf '%s\n' "$out" | tee -a "$LOG"
  fi
done

# ---------------------------------------------------------------------------------------------
# 3. `.olean` existence and freshness, the direct-import DAG, and upstream dependency timestamps.
#
#    The direct-import edges come from two independent sources that must agree:
#      (a) the compiled `.olean` module header, read with `Lean.readModuleDataParts` over the
#          environment's topological module list — what the compiler really imported;
#      (b) the module source, scanned whitespace-tolerantly (`^[[:space:]]*import[[:space:]]+`), so
#          an indented `  import PerdewSunSchurPSD6.S6Assembly` cannot slip past.
#    Both lists are projected onto the project module namespaces (`PerdewSunSchurPSD6.*` bridge and
#    `PerdewSunSchurPSD.*` frozen) and compared as sets, so a one-sided edge fails.  Non-project
#    imports — the implicit `Init` and external dependencies such as `Mathlib.*` — are excluded on
#    both sides, since they are not bridge-DAG edges (a stale `.olean` after any source change is
#    still caught by the timestamp check below).  `expected_modules` is the real topological order,
#    so every `PerdewSunSchurPSD6.*` import must appear strictly earlier in it, which also rules out
#    import cycles.  The aggregate PASS is emitted only when nothing failed.
# ---------------------------------------------------------------------------------------------
declare -A mod_pos=()
for i in "${!expected_modules[@]}"; do mod_pos[${expected_modules[$i]}]=$i; done

# One probe reads every module header in a single Lean invocation.  Because it imports all 14
# modules, `env.header.moduleNames` is a topological prefix of the whole closure, which is exactly
# the order `readModuleDataParts` needs to deserialise each header safely.
HEADER_PROBE="$WORK/module_headers.lean"
HEADER_BODY="$WORK/module_headers.body"
cat > "$HEADER_BODY" <<'LEANHDR'

open Lean

-- Print `S6IMPORT <module> <direct import>` for every direct import of the bridge modules.
run_cmd do
  let env ← getEnv
  let targets : List Name := [__TARGETS__]
  let mut fnames : Array System.FilePath := #[]
  let mut kept : Array Name := #[]
  for mn in env.header.moduleNames.toList do
    if let some f ← (try (some <$> findOLean mn) catch _ => pure none) then
      fnames := fnames.push f
      kept := kept.push mn
  let parts ← Lean.readModuleDataParts fnames
  for (mn, (md, _)) in kept.zip parts do
    if targets.contains mn then
      for (imp : Lean.Import) in md.imports.toList do
        IO.println s!"S6IMPORT {mn} {imp.module}"
LEANHDR
targets_lean=$(printf '`PerdewSunSchurPSD6.%s, ' "${expected_modules[@]}")
targets_lean="${targets_lean%, }"
{
  printf 'import PerdewSunSchurPSD6.%s\n' "${expected_modules[@]}"
  sed "s/__TARGETS__/${targets_lean}/" "$HEADER_BODY"
} > "$HEADER_PROBE"

fresh_fail=0
declare -A header_deps=()
if ./scripts/build_queue.sh lake env lean "$HEADER_PROBE" > "$WORK/module_headers.out" \
     2> "$WORK/module_headers.err"; then
  while read -r tag mod dep; do
    [[ "$tag" == "S6IMPORT" ]] || continue
    header_deps["$mod"]+="$dep "
  done < "$WORK/module_headers.out"
  ok "compiled .olean module headers enumerated ($(grep -c '^S6IMPORT' "$WORK/module_headers.out" || true) direct import edge(s))"
else
  bad "compiled .olean module-header enumeration failed"
  printf '%s\n' "$(cat "$WORK/module_headers.err")" | tee -a "$LOG"
  fresh_fail=1
fi

for m in "${expected_modules[@]}"; do
  src="$LEAN_DIR/$m.lean"; ole="$BUILD_DIR/$m.olean"
  [[ -f "$src" ]] || continue
  if [[ ! -f "$ole" ]]; then bad "missing .olean $m"; fresh_fail=1; continue; fi
  if [[ ! "$ole" -nt "$src" ]]; then
    bad "stale .olean $m (not newer than its source)"; fresh_fail=1
  fi

  # (a) compiled module header: the authoritative direct-import list of this module.
  hdr_proj=()
  read -r -a hdr_all <<< "${header_deps[PerdewSunSchurPSD6.$m]:-}"
  if ((${#hdr_all[@]})); then
    for d in "${hdr_all[@]}"; do
      case "$d" in
        PerdewSunSchurPSD6.*|PerdewSunSchurPSD.*) hdr_proj+=("$d") ;;
        *) : ;;  # non-project imports (implicit `Init`, external `Mathlib.*`); not bridge DAG edges
      esac
    done
  fi

  # (b) module source, whitespace-tolerant and `import all`-aware.
  src_proj=()
  while read -r d; do
    [[ -n "$d" ]] || continue
    case "$d" in
      PerdewSunSchurPSD6.*|PerdewSunSchurPSD.*) src_proj+=("$d") ;;
      *) : ;;  # non-project imports (implicit `Init`, external `Mathlib.*`); not bridge DAG edges
    esac
  done < <(grep -E '^[[:space:]]*import[[:space:]]+' "$src" \
             | awk '{ if ($2 == "all") print $3; else print $2 }')

  sig_src=""
  if ((${#src_proj[@]})); then
    sig_src=$(printf '%s\n' "${src_proj[@]}" | LC_ALL=C sort -u)
  fi
  sig_hdr=""
  if ((${#hdr_proj[@]})); then
    sig_hdr=$(printf '%s\n' "${hdr_proj[@]}" | LC_ALL=C sort -u)
  fi
  if [[ "$sig_src" != "$sig_hdr" ]]; then
    bad "$m: source imports [${sig_src//$'\n'/ }] and .olean header imports [${sig_hdr//$'\n'/ }] disagree"
    fresh_fail=1
  fi

  deps_all=()
  if ((${#hdr_proj[@]})); then deps_all+=("${hdr_proj[@]}"); fi
  if ((${#src_proj[@]})); then deps_all+=("${src_proj[@]}"); fi
  dep_list=()
  if ((${#deps_all[@]})); then
    mapfile -t dep_list < <(printf '%s\n' "${deps_all[@]}" | LC_ALL=C sort -u)
  fi
  for d in ${dep_list[@]+"${dep_list[@]}"}; do
    case "$d" in
      PerdewSunSchurPSD6.*)
        dm=${d#PerdewSunSchurPSD6.}
        if [[ -z "${mod_pos[$dm]:-}" ]]; then
          bad "$m: import $d is not a registered bridge module"; fresh_fail=1; continue
        fi
        if ((mod_pos[$dm] >= mod_pos[$m])); then
          bad "$m: import $d violates the topological order of expected_modules"; fresh_fail=1
        fi
        dole="$BUILD_DIR/$dm.olean"
        if [[ ! -f "$dole" ]]; then bad "$m: missing dependency .olean $dm"; fresh_fail=1
        elif [[ "$dole" -nt "$ole" ]]; then
          bad "$m: dependency .olean $dm is newer than $m.olean"; fresh_fail=1
        fi
        ;;
      PerdewSunSchurPSD.*)
        dm=${d#PerdewSunSchurPSD.}
        dole="$FROZEN_BUILD_DIR/$dm.olean"
        if [[ ! -f "$dole" ]]; then
          bad "$m: missing frozen dependency .olean PerdewSunSchurPSD/$dm"; fresh_fail=1
        elif [[ "$dole" -nt "$ole" ]]; then
          bad "$m: frozen dependency $dm is newer than $m.olean"; fresh_fail=1
        fi
        ;;
      *) bad "$m: unexpected import $d"; fresh_fail=1 ;;
    esac
  done
done
if [[ "$fresh_fail" -eq 0 ]]; then
  ok "olean freshness, module-header import DAG and topological order verified for all 14 modules"
else
  bad "olean freshness / import DAG scan incomplete (${fresh_fail} failing check(s))"
fi

# ---------------------------------------------------------------------------------------------
# 4. Falsifiable named-declaration DCT-I parity check against the Stage 5 continuum verifier.
#
#    Both sides are matched after comment removal.  On the C++ side `//` and `/* ... */` comments are
#    stripped; on the Lean side the same comment/string blanking as in §2 is applied.  Consequently
#    a value hidden in a comment can never satisfy a check: a mutant that writes `a / 20` in the real
#    declaration while leaving `a / 2` in a `/- ... -/` comment MUST fail.  The exact `--standard`
#    CLI branch (`conservative=false`) is asserted too, so mutating it to keep `conservative=true`
#    fails here as well.
# ---------------------------------------------------------------------------------------------
CHEB="$LEAN_DIR/S6ChebyshevLobatto.lean"
dct_fail=0
CPP_CLEAN="$WORK/verify_m1_laguerre.clean.cpp"
if ! python3 -B - "$CPP_VERIFIER" "$CPP_CLEAN" <<'PY'
import sys
from pathlib import Path

src = Path(sys.argv[1]).read_text()
out = []
i, n = 0, len(src)
while i < n:
    c = src[i]
    nxt = src[i + 1] if i + 1 < n else ""
    if c == "/" and nxt == "/":
        while i < n and src[i] != "\n":
            i += 1
    elif c == "/" and nxt == "*":
        i += 2
        while i < n and not (src[i] == "*" and i + 1 < n and src[i + 1] == "/"):
            if src[i] == "\n":
                out.append("\n")
            i += 1
        i += 2
    elif c == '"' or c == "'":
        quote = c
        out.append(c); i += 1
        while i < n:
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i]); out.append(src[i + 1]); i += 2
            elif src[i] == quote:
                out.append(src[i]); i += 1; break
            else:
                out.append(src[i]); i += 1
    else:
        out.append(c); i += 1
Path(sys.argv[2]).write_text("".join(out))
PY
then
  bad "DCT parity: could not strip C++ comments from $(basename "$CPP_VERIFIER")"; dct_fail=1
fi

declare -A cpp_pat=(
  [rt]='I rt=I\(b\.a\)/2;'
  [ru]='double ru=std::max\(r0,\(I\(b\.c\)/\(conservative\?4:2\)\)\.lo\);'
  [rem]='I et=4\*M\*power\(dt/\(4\*rt\),17\),eu=\(conservative\?136:24\)\*M\*power\(du/\(4\*I\(ru\)\),17\);'
  [node]='\(et\+eu\+2\*root\(uncertainty\)\)'
)
for key in rt ru rem node; do
  if grep -Eq "${cpp_pat[$key]}" "$CPP_CLEAN"; then
    ok "DCT parity: C++ $key pattern present (comment-stripped source)"
  else
    bad "DCT parity: C++ $key pattern missing in $(basename "$CPP_VERIFIER")"; dct_fail=1
  fi
done

# Exact mode-tag line of the Stage 5 verifier: `main` prints the remainder mode it is running in.
CPP_MODE_LINE='std::cout<<(conservative?"DCT conservative c/4 136":"DCT standard c/2 24")<<'"'"'\n'"'"';'
# Exact `--standard` CLI branch: it must switch the remainder to the standard `c/2 / 24` mode.
CPP_STD_LINE='if(argc==2 && std::string(argv[1])=="--standard")conservative=false;'
for want in "$CPP_MODE_LINE" "$CPP_STD_LINE"; do
  if python3 -B - "$CPP_CLEAN" "$want" <<'PY'
import sys
from pathlib import Path
lines = [l.strip() for l in Path(sys.argv[1]).read_text().splitlines()]
sys.exit(0 if sys.argv[2] in lines else 1)
PY
  then
    ok "DCT parity: C++ exact line present ($want)"
  else
    bad "DCT parity: C++ exact line missing or reworded in $(basename "$CPP_VERIFIER"): $want"
    dct_fail=1
  fi
done

# Lean side: comment/string-stripped, then exact trimmed full-line matches.
CHEB_CLEAN="$WORK/S6ChebyshevLobatto.clean.lean"
if ! python3 -B - "$CHEB" "$CHEB_CLEAN" <<'PY'
import re, sys
from pathlib import Path

raw = Path(sys.argv[1]).read_text()
CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^'\n]|')|[^\\\n'])'")
RAW_START = re.compile(r'r(#*)"')

def is_ident_char(ch):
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
Path(sys.argv[2]).write_text("".join(out))
PY
then
  bad "DCT parity: could not strip Lean comments from $(basename "$CHEB")"; dct_fail=1
fi

lean_line=(
  'def s6DctTAxis : ℚ := 4'
  'def s6DctKuCons : ℕ := 136'
  'def s6DctKuStd : ℕ := 24'
  'def s6DctPower : ℕ := 17'
  'def s6DctNodeCoeff : ℚ := 2'
  'def s6DctRt (a : ℝ) : ℝ := a / 2'
  'def s6DctRu (conservative : Bool) (r0 c : ℝ) : ℝ :='
  'max r0 (c / (if conservative then (4 : ℝ) else 2))'
  'theorem s6DctRu_cons (r0 c : ℝ) : s6DctRu true r0 c = max r0 (c / 4) := rfl'
  'theorem s6DctRu_std (r0 c : ℝ) : s6DctRu false r0 c = max r0 (c / 2) := rfl'
  'def s6DctRemainder (conservative : Bool) (M wt rt wu ru unc : ℝ) : ℝ :='
  's6DctRemainder true M wt rt wu ru unc'
  '= 4 * M * (wt / (4 * rt)) ^ 17 + 136 * M * (wu / (4 * ru)) ^ 17 + 2 * Real.sqrt unc :='
  's6DctRemainder false M wt rt wu ru unc'
  '= 4 * M * (wt / (4 * rt)) ^ 17 + 24 * M * (wu / (4 * ru)) ^ 17 + 2 * Real.sqrt unc :='
)
for pat in "${lean_line[@]}"; do
  if python3 -B - "$CHEB_CLEAN" "$pat" <<'PY'
import sys
from pathlib import Path
lines = [l.strip() for l in Path(sys.argv[1]).read_text().splitlines()]
sys.exit(0 if sys.argv[2] in lines else 1)
PY
  then
    ok "DCT parity: Lean exact line (comment-stripped) ${pat}"
  else
    bad "DCT parity: Lean exact line missing outside comments: ${pat}"; dct_fail=1
  fi
done

# Compiled-environment parity: these assertions are stated over the *fully qualified* names inside
# the imported environment, so a shadow `def s6DctRt` in another namespace (which the comment-strip
# text scan above cannot distinguish) is useless — mutating `PerdewSunSchurPSD6.s6DctRt` itself makes
# the definitional equality fail.  The remainder equalities are the exported theorems themselves,
# so their statements, not just their proofs, are pinned.
PARITY="$WORK/parity_S6ChebyshevLobatto.lean"
cat > "$PARITY" <<'LEANPARITY'
import PerdewSunSchurPSD6.S6ChebyshevLobatto

example : PerdewSunSchurPSD6.s6DctTAxis = 4 := rfl
example : PerdewSunSchurPSD6.s6DctKuCons = 136 := rfl
example : PerdewSunSchurPSD6.s6DctKuStd = 24 := rfl
example : PerdewSunSchurPSD6.s6DctPower = 17 := rfl
example : PerdewSunSchurPSD6.s6DctNodeCoeff = 2 := rfl
example (a : ℝ) : PerdewSunSchurPSD6.s6DctRt a = a / 2 := rfl
example : PerdewSunSchurPSD6.s6DctRt = fun (a : ℝ) => a / 2 := rfl
example : PerdewSunSchurPSD6.s6DctRu = fun (conservative : Bool) (r0 c : ℝ) =>
  max r0 (c / (if conservative then (4 : ℝ) else 2)) := rfl
example (M wt rt wu ru unc : ℝ) :
  PerdewSunSchurPSD6.s6DctRemainder true M wt rt wu ru unc
    = 4 * M * (wt / (4 * rt)) ^ 17 + 136 * M * (wu / (4 * ru)) ^ 17 + 2 * Real.sqrt unc :=
  PerdewSunSchurPSD6.s6DctRemainder_cons M wt rt wu ru unc
example (M wt rt wu ru unc : ℝ) :
  PerdewSunSchurPSD6.s6DctRemainder false M wt rt wu ru unc
    = 4 * M * (wt / (4 * rt)) ^ 17 + 24 * M * (wu / (4 * ru)) ^ 17 + 2 * Real.sqrt unc :=
  PerdewSunSchurPSD6.s6DctRemainder_std M wt rt wu ru unc
LEANPARITY
if ./scripts/build_queue.sh lake env lean --stdin < "$PARITY" > "$WORK/parity.out" 2>&1; then
  ok "DCT parity: compiled-environment definitional equalities (4 / 136 / 24 / 17 / 2, a/2, c/4 vs c/2)"
else
  bad "DCT parity: compiled-environment definitional equalities failed on PerdewSunSchurPSD6.s6Dct*"
  tee -a "$LOG" < "$WORK/parity.out"
  dct_fail=1
fi

if [[ "$dct_fail" -eq 0 ]]; then
  ok "falsifiable named-declaration DCT-I parity check (4 / 136 / 24 / 17 / 2, a/2, c/4 vs c/2, --standard)"
fi

# ---------------------------------------------------------------------------------------------
# 5. Compiled-environment declaration audit: module-local constants, axiom dependencies, and the
#    public-theorem enumeration.
#
#    The text of a `.lean` file is *not* authoritative: an indented or multi-line `protected
#    theorem`, or a declaration hidden behind a comment-like construct, can be miscounted by any
#    regex.  Everything below therefore happens inside Lean, on the imported environment:
#
#      (a) enumerate every module-local constant (`env.getModuleIdxFor? n == some modIdx`) over
#          `env.constants.map₁ ++ env.constants.map₂` and fail on ANY `.axiomInfo`, `.opaqueInfo` or
#          `ci.isUnsafe` declaration, private/compiler-internal ones included;
#      (b) run `Lean.collectAxioms` in Lean on EVERY module-local constant — private, compiler-
#          internal and internal-detail ones included, theorems and definitions alike, Unicode names
#          included — and fail on any axiom outside `propext`, `Classical.choice`, `Quot.sound`;
#      (c) print every module-local non-private, non-internal `thmInfo` name verbatim behind the
#          `S6PUBTHM ` prefix, and the exact total behind `S6PUBCOUNT`;
#      (d) the bash side then rejects, instead of silently dropping, any printed name that lies
#          outside `PerdewSunSchurPSD6.` or outside the `scripts/verify_axioms.sh` identifier
#          grammar, asserts the printed total against `expected_theorems`, and re-audits every
#          surviving theorem through `verify_axioms.sh` in batches of ≤ 45.
# ---------------------------------------------------------------------------------------------
PROBE="$WORK/probe_template.lean"
cat > "$PROBE" <<'LEANPROBE'
import PerdewSunSchurPSD6.__MOD__
open Lean

-- Module-local constant audit and public-theorem enumeration for one bridge module.
run_cmd do
  let env ← getEnv
  let target := `PerdewSunSchurPSD6.__MOD__
  let some modIdx := env.header.moduleNames.idxOf? target
    | throwError "module {target} is not in the imported environment"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nlocals := 0
  let mut thms : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList ++ env.constants.map₂.toList do
    unless env.getModuleIdxFor? n == some modIdx do continue
    nlocals := nlocals + 1
    match ci with
    | .axiomInfo _ => throwError "forbidden axiom declaration in {target}: {n}"
    | .opaqueInfo _ => throwError "forbidden opaque declaration in {target}: {n}"
    | _ => pure ()
    if ci.isUnsafe then
      throwError "declaration marked as non-safe in {target}: {n}"
    -- The axiom audit covers **every** module-local constant, private and compiler-internal ones
    -- included: compiler-dependent evaluation behind `private`, or inside an internal
    -- auxiliary proof, is still an axiom dependency of the compiled module.  Visibility only
    -- decides which declarations are exported public theorems, below.
    for a in (← Lean.collectAxioms n) do
      unless allowed.contains a do
        throwError "declaration {n} depends on forbidden axiom {a}"
    unless isPrivateName n || n.isInternal || n.isInternalDetail do
      if let .thmInfo _ := ci then
        thms := thms.push n
  IO.println s!"S6LOCALS {target} {nlocals}"
  for n in thms.qsort (fun a b => a.toString < b.toString) do
    IO.println s!"S6PUBTHM {n}"
  IO.println s!"S6PUBCOUNT {thms.size}"
LEANPROBE

# The strict identifier grammar `scripts/verify_axioms.sh` accepts (`[A-Za-z_][A-Za-z0-9_']*`,
# dot-separated).  Anything outside it — e.g. a Unicode name such as `PerdewSunSchurPSD6.θbound` —
# cannot be audited by that script, so it must fail the audit instead of being dropped here.
DECL_RE="^PerdewSunSchurPSD6\.[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*\$"
# Every module-local public theorem must also *live in* the bridge namespace, and must be pure
# ASCII.  A theorem compiled into the module from another namespace (`θextra`, `Different.outer`)
# is a real public declaration of that module, so it has to fail the audit — never be dropped by a
# `^PerdewSunSchurPSD6\.` pre-filter applied to the probe output.
PUB_RE="^PerdewSunSchurPSD6\.[A-Za-z_][A-Za-z0-9_.']*\$"

count_fail=0
axiom_fail=0
declare -A module_decls=()
for m in "${expected_modules[@]}"; do
  modname="PerdewSunSchurPSD6.$m"
  src="$LEAN_DIR/$m.lean"
  [[ -f "$src" ]] || continue
  probe_m="$WORK/probe_$m.lean"
  sed "s/__MOD__/$m/g" "$PROBE" > "$probe_m"
  enumerate_out="$WORK/$m.names.verbose"
  err_out="$WORK/$m.names.err"
  if ! ./scripts/build_queue.sh lake env lean --stdin < "$probe_m" > "$enumerate_out" 2> "$err_out"; then
    bad "compiled-environment declaration audit $modname failed"
    printf '%s\n' "$(cat "$err_out")" | tee -a "$LOG"
    count_fail=1; axiom_fail=1
    : > "$WORK/$m.names"; : > "$WORK/$m.names.all"; : > "$WORK/$m.pub.raw"
    continue
  fi
  # (a) module-local constant count.  A missing or non-positive value is a probe/parser failure, not
  # a cosmetic `?` in the log: it would silently weaken every statement printed on that line.
  locals=$(awk -v want="$modname" '$1 == "S6LOCALS" && $2 == want && NF == 3 { print $3 }' "$enumerate_out")
  if [[ ! "$locals" =~ ^[1-9][0-9]*$ ]]; then
    bad "$m: S6LOCALS module-local constant count is missing or not a positive integer (${locals:-<empty>})"
    count_fail=1
  fi
  note "compiled environment $m: ${locals:-?} module-local constant(s), all declarations safe, no axioms or opaque declarations"

  # (c)/(d) Enumerate every module-local public theorem verbatim, with NO namespace pre-filter, then
  # refuse to drop any of them: the probe's own total must equal the number of lines printed, every
  # line must be a `PerdewSunSchurPSD6.` name in the audit grammar, and the total must be the frozen
  # per-module count.
  grep -E '^S6PUBTHM ' "$enumerate_out" | sed -e 's/^S6PUBTHM //' > "$WORK/$m.pub.raw" || true
  pub_count=$(awk '$1 == "S6PUBCOUNT" && NF == 2 { print $2 }' "$enumerate_out")
  n_pub=$(grep -c . "$WORK/$m.pub.raw" || true)
  if [[ ! "$pub_count" =~ ^(0|[1-9][0-9]*)$ ]]; then
    bad "$m: S6PUBCOUNT is missing or not a non-negative integer (${pub_count:-<empty>})"
    count_fail=1
  elif [[ "$n_pub" -ne "$pub_count" ]]; then
    bad "$m: $n_pub S6PUBTHM line(s) enumerated but the probe reported S6PUBCOUNT $pub_count"
    count_fail=1
  fi
  grep -vE "$PUB_RE" "$WORK/$m.pub.raw" > "$WORK/$m.pub.outside" || true
  if [[ -s "$WORK/$m.pub.outside" ]]; then
    outside=$(tr '\n' ' ' < "$WORK/$m.pub.outside")
    bad "$m: public theorem(s) outside PerdewSunSchurPSD6. or outside the audit grammar: ${outside}"
    count_fail=1
  fi
  LC_ALL=C sort -u "$WORK/$m.pub.raw" > "$WORK/$m.names.all"
  grep -E "$DECL_RE" "$WORK/$m.names.all" | LC_ALL=C sort -u > "$WORK/$m.names" || true
  n_all=$(grep -c . "$WORK/$m.names.all" || true)
  got=$(grep -c . "$WORK/$m.names" || true)
  if [[ "$n_all" -ne "$got" ]]; then
    rejected=$(LC_ALL=C comm -13 "$WORK/$m.names" "$WORK/$m.names.all" | tr '\n' ' ')
    bad "$m: $((n_all - got)) declared name(s) outside the verify_axioms.sh identifier grammar: ${rejected}"
    count_fail=1
  fi
  module_decls[$m]="$(tr '\n' ' ' < "$WORK/$m.names")"
  want=${expected_theorems[$m]}
  if [[ "$got" -ne "$want" ]]; then
    bad "public theorem count $m: environment has $got, expected $want"; count_fail=1
  fi
  # The enumeration must be duplicate-free by construction (`sort -u`); assert it anyway.
  dupnames=$(LC_ALL=C sort "$WORK/$m.names" | uniq -d | tr '\n' ' ')
  if [[ -n "${dupnames// }" ]]; then
    bad "duplicate declarations enumerated for $m: $dupnames"; count_fail=1
  fi
  note "public theorems $m: $got (compiled environment)"
done
[[ "$count_fail" -eq 0 ]] && ok "exact public-theorem counts match for all 14 modules (compiled environment)"

# Batched axiom audit: one module per call, at most 45 full qualified declarations per batch.
# Defence in depth over the in-Lean `collectAxioms` sweep above, and it also re-checks each
# theorem's origin module and definitional statement.
for m in "${expected_modules[@]}"; do
  read -r -a names <<< "${module_decls[$m]:-}"
  modname="PerdewSunSchurPSD6.$m"
  n_total=${#names[@]}
  if [[ "$n_total" -eq 0 ]]; then
    bad "axioms $modname: no public declarations found"
    axiom_fail=1
    continue
  fi
  idx=0
  while ((idx < n_total)); do
    chunk=("${names[@]:idx:45}")
    if ./scripts/verify_axioms.sh "$modname" "${chunk[@]}" >> "$LOG" 2>&1; then
      ok "axioms $modname (${#chunk[@]} of $n_total declarations)"
    else
      bad "axioms $modname (batch ${#chunk[@]} of $n_total declarations)"
      axiom_fail=1
    fi
    idx=$((idx + 45))
  done
done
# The DCT-I `rfl` lemmas must appear in the audited declaration set.
for n in s6DctTAxis_eq s6DctKuCons_eq s6DctKuStd_eq s6DctPower_eq s6DctRu_cons s6DctRu_std \
         s6DctRemainder_cons s6DctRemainder_std; do
  if [[ " ${module_decls[S6ChebyshevLobatto]:-} " == *" PerdewSunSchurPSD6.$n "* ]]; then
    ok "DCT parity: $n audited by verify_axioms.sh"
  else
    bad "DCT parity: $n missing from the axiom audit"; dct_fail=1
  fi
done

# ---------------------------------------------------------------------------------------------
# 6. Measured build metrics.
#
#    Parsed with a duplicate-key-rejecting `object_pairs_hook` and a strict constant rejection, so
#    `NaN`/`Infinity` and silently duplicated keys cannot pass.  `totals` must be an object, every
#    numeric field of every module and of `totals` must be a number and not a boolean, and every
#    total is recomputed from the per-module entries and from the sources/`.olean`s/environment
#    enumeration.
# ---------------------------------------------------------------------------------------------
mkdir -p "$WORK/decls"
for m in "${expected_modules[@]}"; do
  cp "$WORK/$m.names" "$WORK/decls/$m" 2>/dev/null || : > "$WORK/decls/$m"
done
if python3 -B - "$METRICS" "$LEAN_DIR" "$BUILD_DIR" "$WORK/decls" "${expected_modules[@]}" <<'PY' | tee -a "$LOG"
import json, math, sys
from pathlib import Path

metrics_path, lean_dir, build_dir, decls_dir, *mods = sys.argv[1:]
raw = Path(metrics_path).read_text()

def no_dup_keys(pairs):
    seen = {}
    for k, v in pairs:
        if k in seen:
            raise ValueError(f"duplicate JSON object key {k!r}")
        seen[k] = v
    return seen

def no_constants(tok):
    raise ValueError(f"non-RFC-8259 JSON constant {tok!r}")

try:
    data = json.loads(raw, object_pairs_hook=no_dup_keys, parse_constant=no_constants)
except ValueError as exc:
    print(f"FAIL  BUILD_METRICS.json is not strict RFC 8259 JSON: {exc}")
    sys.exit(1)

if "/home/" in raw or "/mnt/" in raw or "\\home\\" in raw:
    print("FAIL  BUILD_METRICS.json contains a personal absolute path")
    sys.exit(1)

def is_num(v):
    return isinstance(v, (int, float)) and not isinstance(v, bool)

def is_finite_num(v):
    """A JSON number that is not `true`/`false` and not `inf`/`-inf`/`nan` (e.g. `1e999`)."""
    if not is_num(v):
        return False
    return isinstance(v, int) or math.isfinite(v)

bad = 0

def fail(msg):
    global bad
    print(f"FAIL  {msg}")
    bad = 1

# --- top-level scalar validation
# `internal_worker_cap` is the build-queue worker cap actually used: a small JSON integer, never a
# boolean, never a float, and within the 1..4 range this bridge was measured under.
cap = data.get("internal_worker_cap")
if not isinstance(cap, int) or isinstance(cap, bool):
    fail(f"BUILD_METRICS.json: internal_worker_cap is not an int ({cap!r})")
elif not 1 <= cap <= 4:
    fail(f"BUILD_METRICS.json: internal_worker_cap {cap} is outside 1..4")

entries = data.get("modules")
if not isinstance(entries, dict):
    fail("BUILD_METRICS.json: `modules` is not an object")
    sys.exit(1)

totals = data.get("totals")
if not isinstance(totals, dict):
    fail(f"BUILD_METRICS.json: `totals` is missing or not an object ({totals!r})")
    totals = {}

limit = 4194304
tot_wall = 0.0
tot_olean = 0
peak_rss = 0
tot_thm = 0
tot_lines = 0
sum_wall = 0.0

for m in mods:
    e = entries.get(m)
    if not isinstance(e, dict):
        fail(f"BUILD_METRICS.json: module {m} missing")
        continue
    wall = e.get("wall_seconds")
    rss = e.get("rss_anon_peak_kib")
    ob = e.get("olean_bytes")
    pc = e.get("public_theorem_count")
    sl = e.get("source_lines")
    ax = e.get("axioms_passed")
    built = e.get("built")

    numeric_ok = True
    for name, val in (("wall_seconds", wall), ("rss_anon_peak_kib", rss),
                      ("olean_bytes", ob), ("public_theorem_count", pc),
                      ("source_lines", sl)):
        if not is_finite_num(val):
            fail(f"BUILD_METRICS.json: {m} {name} is not a finite number ({val!r})")
            numeric_ok = False
    if not numeric_ok:
        continue
    if wall <= 0:
        fail(f"BUILD_METRICS.json: {m} wall_seconds is non-positive ({wall!r})")
    if not isinstance(rss, int) or isinstance(rss, bool) or rss <= 0:
        fail(f"BUILD_METRICS.json: {m} rss_anon_peak_kib is an invalid integer ({rss!r})")
    elif rss >= limit:
        fail(f"BUILD_METRICS.json: {m} RssAnon {rss} KiB >= 4 GiB")
    if not isinstance(ob, int) or isinstance(ob, bool) or ob <= 0:
        fail(f"BUILD_METRICS.json: {m} olean_bytes is an invalid integer ({ob!r})")
    if not isinstance(pc, int) or isinstance(pc, bool) or pc <= 0:
        fail(f"BUILD_METRICS.json: {m} public_theorem_count is an invalid integer ({pc!r})")
    if not isinstance(sl, int) or isinstance(sl, bool) or sl <= 0:
        fail(f"BUILD_METRICS.json: {m} source_lines is an invalid integer ({sl!r})")
    if built is not True:
        fail(f"BUILD_METRICS.json: {m} built is not true ({built!r})")
    if ax is not True:
        fail(f"BUILD_METRICS.json: {m} axioms_passed is not true")

    src = Path(lean_dir) / f"{m}.lean"
    olean = Path(build_dir) / f"{m}.olean"
    if not src.is_file():
        fail(f"BUILD_METRICS.json: source {m}.lean missing"); continue
    if not olean.is_file():
        fail(f"BUILD_METRICS.json: .olean {m}.olean missing"); continue

    actual_lines = len(src.read_text().splitlines())
    actual_olean = olean.stat().st_size
    names_file = Path(decls_dir) / m
    actual_thm = sum(1 for line in names_file.read_text().splitlines() if line.strip()) \
        if names_file.is_file() else -1

    if sl != actual_lines:
        fail(f"BUILD_METRICS.json: {m} source_lines {sl} != live {actual_lines}")
    if ob != actual_olean:
        fail(f"BUILD_METRICS.json: {m} olean_bytes {ob} != on-disk {actual_olean}")
    if actual_thm < 0:
        fail(f"BUILD_METRICS.json: {m} environment enumeration unavailable")
    elif pc != actual_thm:
        fail(f"BUILD_METRICS.json: {m} public_theorem_count {pc} != environment {actual_thm}")

    tot_wall += wall
    tot_olean += ob
    peak_rss = max(peak_rss, rss)
    tot_thm += pc
    tot_lines += sl

    print(f"metrics {m}: wall={wall}s rss_anon={rss} KiB ({rss/1024:.2f} MiB) "
          f"olean={ob} B public_theorem_count={pc} source_lines={sl}")

if len(entries) != len(mods):
    fail(f"BUILD_METRICS.json: {len(entries)} module entries, expected {len(mods)}")

# --- totals: every field recomputed, and no booleans in disguise.
for key in ("modules_present", "modules_expected", "public_theorem_count", "olean_bytes",
            "source_lines", "rss_anon_peak_kib", "wall_seconds"):
    if key not in totals:
        fail(f"BUILD_METRICS.json: totals.{key} missing")
for key, want in (("modules_present", len(mods)), ("modules_expected", len(mods)),
                  ("public_theorem_count", tot_thm), ("olean_bytes", tot_olean),
                  ("source_lines", tot_lines), ("rss_anon_peak_kib", peak_rss)):
    got = totals.get(key)
    if not is_finite_num(got):
        fail(f"BUILD_METRICS.json: totals.{key} is not a finite number ({got!r})")
    elif got != want:
        fail(f"BUILD_METRICS.json: totals.{key} {got!r} != {want}")
tw = totals.get("wall_seconds")
if not is_finite_num(tw):
    fail(f"BUILD_METRICS.json: totals.wall_seconds is not a finite number ({tw!r})")
elif abs(tw - tot_wall) > 0.05:
    fail(f"BUILD_METRICS.json: totals.wall_seconds {tw} != {tot_wall:.2f}")

if not bad:
    print(f"PASS  BUILD_METRICS.json: 14/14 modules, total wall {tot_wall:.2f}s, "
          f"peak RssAnon {peak_rss} KiB ({peak_rss/1024:.1f} MiB), total olean {tot_olean} B, "
          f"total public theorems {tot_thm}, total source lines {tot_lines}")
sys.exit(bad)
PY
then :; else bad "BUILD_METRICS.json validation"; fi

# ---------------------------------------------------------------------------------------------
# 7. Baseline immutability (§1.1): isolated log, quoted pathspecs, frozen commit.
# ---------------------------------------------------------------------------------------------
if bash attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_all.sh \
     --log "$WORK/verify_all_baseline.log" >> "$LOG" 2>&1; then
  ok "baseline verify_all.sh (402/402 across 34 modules)"
else
  bad "baseline verify_all.sh"
fi
if git diff --exit-code "$BASELINE" -- \
     attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD \
     attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_all.sh \
     lakefile.toml lean-toolchain scripts/verify_axioms.sh scripts/build_queue.sh \
     attempts/Conjectures/W4_PerdewSunNewTools/m1_all_density \
     attempts/Conjectures/W4_PerdewSunNewTools/m1_beyond \
     attempts/Conjectures/W4_PerdewSunNewTools/m1_cert_10938 \
     attempts/Conjectures/W4_PerdewSunNewTools/m1_push_1174 \
     attempts/Conjectures/W4_PerdewSunNewTools/m2_ueg \
     attempts/Conjectures/W4_PerdewSunNewTools/m3_n2 \
     attempts/Conjectures/W4_PerdewSunNewTools/track_a_proj_wigner \
     'attempts/Conjectures/W4_PerdewSunNewTools/stage3_*' \
     'attempts/Conjectures/W4_PerdewSunNewTools/stage4_*' \
     'attempts/Conjectures/W4_PerdewSunNewTools/stage5_*' >> "$LOG" 2>&1; then
  ok "baseline git diff exit 0 (frozen paths identical to $BASELINE)"
else
  bad "baseline git diff"
fi

note "== summary: $((14 - ${#absent[@]}))/14 modules present, fail=$fail =="
exit "$fail"
