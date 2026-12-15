#!/usr/bin/env bash
set -euo pipefail
# --- repository location and harness preflight (cwd-independent) ---
_self_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
_root="$(git -C "$_self_dir" rev-parse --show-toplevel 2>/dev/null || (cd "$_self_dir/../../.." && pwd -P))"
if [ ! -f "$_root/scripts/build_queue.sh" ]; then
  echo "error: this standalone verification workspace requires scripts/build_queue.sh, which is not bundled in this archive; see README.md ('Repository layout and build scope')." >&2
  exit 2
fi
if [ ! -f "$_root/scripts/verify_axioms.sh" ]; then
  echo "error: this standalone verification workspace requires scripts/verify_axioms.sh, which is not bundled in this archive; see README.md ('Repository layout and build scope')." >&2
  exit 2
fi
cd "$(git rev-parse --show-toplevel)"
base="$PWD/Conjectures/RefinedBMV"
src="$base/lean_alln_box"
obj="$src/.olean_box"
if [[ ${1:-} == --parallel-drain ]]; then
  exec python3 -B "$src/parallel_queue.py" w1
fi
mkdir -p "$obj"
export TMPDIR="$obj" CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1 CRNT_BUILD_SLOTS=2
if [[ -n ${BOX_PARALLEL_JOB:-} ]]; then export CRNT_BUILD_SLOTS=8; fi
export LEAN_NAT_MAX_SIZE=1073741824 PYTHONDONTWRITEBYTECODE=1
export LEAN_PATH="$obj:$base/lean_alln_interior_core/.olean_icore:$base/lean_alln_finite/.olean_finite:$base/lean_alln/.olean_alln:$base/lean/.olean_ew"
if [[ ${1:-} == --large-imports ]]; then
  export BOX_LARGE_IMPORTS=1
  shift
fi
parallel_rss_mib=7200
if [[ ${1:-} != --inside && ${1:-} != --queued && ${1:-} != --queued-recheck ]]; then
  mathlib=$(realpath .lake/packages/mathlib/.lake/build/lib/lean/Mathlib)
  cache="$obj/import-cache/Mathlib"
  if [[ ! -f "$obj/import-cache/ready" ]]; then
    [[ -z ${BOX_PARALLEL_JOB:-} ]] || { echo "Shared import cache is not ready" >&2; exit 2; }
    mkdir -p "$cache"
    # Use distinct inodes so the build memory cgroup can reclaim imported pages.
    rsync -rt --include='*/' --include='*.olean*' --include='*.ir*' --exclude='*' "$mathlib/" "$cache/"
    touch "$obj/import-cache/ready"
  fi
  # These final plan barriers run alone, so no other box import is in flight.
  if [[ -z ${BOX_PARALLEL_JOB:-} || ${BOX_PARALLEL_JOB:-} == 040-05-z-band-proof ||
        ${BOX_PARALLEL_JOB:-} == 041-phase4a-box-final-build ||
        ${BOX_PARALLEL_JOB:-} == 042-phase4a-box-final-audit ]]; then
    python3 -B - "$cache" <<'COLD'
import os, sys
for directory, _, names in os.walk(sys.argv[1]):
    for name in names:
        with open(os.path.join(directory, name), "rb") as f:
            os.posix_fadvise(f.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
COLD
  fi
  memory_limit=4650M
  if [[ ${BOX_LARGE_IMPORTS:-0} == 1 ]]; then memory_limit=3400M; fi
  # These batches use both local mapped objects and anonymous kernel data.
  # Keep room for the latter while the separate RSS guard counts both.
  case ${BOX_PARALLEL_JOB:-} in
    040-05-z-band-proof)
      export BOX_LARGE_IMPORTS=1
      memory_limit=3000M ;;
    041-phase4a-box-final-build|042-phase4a-box-final-audit)
      # The small-file fallback and the full declaration graph need heap space.
      export BOX_LARGE_IMPORTS=1
      memory_limit=4100M ;;
    040-04-zz-shared-*-z-proof|040-05-c-*-stage)
      export BOX_LARGE_IMPORTS=1
      memory_limit=3350M ;;
    040-04-zz-shared-*|040-05-a-*-factors|rss-recheck)
      export BOX_LARGE_IMPORTS=1
      memory_limit=5350M ;;
  esac
  if [[ ${BOX_LARGE_IMPORTS:-0} == 1 ]]; then
    # Let the importing scope account for the clean pages of these local objects.
    python3 -B - "$obj" "$src" "${@:2}" <<'LOCAL_COLD'
import os, sys
from pathlib import Path
obj, src = map(Path, sys.argv[1:3])
pending = list(sys.argv[3:]) or [p.stem for p in src.glob("*.lean")]
seen = set()
while pending:
    name = pending.pop()
    source = src/(name+".lean")
    if name in seen or not source.is_file():
        continue
    seen.add(name)
    with source.open() as lines:
        for line in lines:
            if line.startswith("namespace "):
                break
            if line.startswith("import "):
                pending.append(line.split()[1])
    target = obj/(name+".olean")
    if target.is_file():
        with target.open("rb") as stream:
            os.posix_fadvise(stream.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)
LOCAL_COLD
  fi
  export BOX_SCOPE_MEMORY_MAX="$memory_limit"
  guard=()
  scope=()
  affinity=()
  sandbox=(bwrap)
  case ${BOX_PARALLEL_JOB:-} in
    040-04-zz-shared-149To198-z-proof|041-phase4a-box-final-build|042-phase4a-box-final-audit)
      sandbox=(python3 -B "$src/small_imports.py") ;;
  esac
  if [[ -n ${BOX_PARALLEL_JOB:-} ]]; then
    # Include Lake, Lean and their wrappers in one RSS sample. Leave memory
    # for the scheduler and the process sampling this tree.
    guard=(python3 -B "$base/lean_alln_finite/limit_rss.py" "$parallel_rss_mib")
    # Narrow the initial CPU pool before build_queue assigns a single CPU.
    # Never change that assignment or the shared slot count.
    pool=$(python3 -B -c 'import os; print(",".join(map(str, sorted(os.sched_getaffinity(0))[-8:])))')
    affinity=(taskset -c "$pool")
    scope=(--unit="lean-box-build-$BOX_WORKER" -p CPUQuota=100%)
  fi
  exec systemd-run --user --scope "${scope[@]}" -q -p "MemoryMax=$memory_limit" -p MemorySwapMax=0 \
    "${affinity[@]}" "${guard[@]}" "${sandbox[@]}" --dev-bind / / --ro-bind "$cache" "$mathlib" bash "$src/verify.sh" --inside "$@"
fi
if [[ $1 == --queued || $1 == --queued-recheck ]]; then
  entry=$1
  shift
  module_guard=(python3 -B "$base/lean_alln_finite/limit_rss.py" 6080)
  outdir="$obj"
  if [[ -n ${BOX_PARALLEL_JOB:-} ]]; then
    python3 -B "$src/parallel_queue.py" pin
    state="$obj/build-requests/parallel"
    # The outer guard measures this entire batch. A second limit_rss process
    # would put Lean in another session, outside the outer guard's killpg.
    module_guard=()
    if [[ $entry == --queued-recheck ]]; then
      # A diagnostic compile must never publish over an existing queue output.
      outdir="$state/evidence/recheck-$BOX_WORKER"
    else
      outdir="$state/objects-$BOX_WORKER"
      python3 -B - "$state/$BOX_PARALLEL_JOB.outputs" "$@" <<'PERMITTED'
from pathlib import Path
import sys
unexpected = set(sys.argv[2:]) - set(Path(sys.argv[1]).read_text().splitlines())
if unexpected:
    sys.exit("Unreserved output modules: " + ", ".join(sorted(unexpected)))
PERMITTED
    fi
    mkdir -p "$outdir"
  elif [[ $entry == --queued-recheck ]]; then
    echo "A recheck requires a parallel worker scope" >&2
    exit 2
  fi
  full=$(lake env printenv LEAN_PATH)
  lean --version
  failed=0
  declare -A failed_modules=()
  for m in "$@"; do
    missing=
    while read -r dep; do
      if [[ -n ${failed_modules[$dep]:-} ]]; then missing=$dep; break; fi
    done < <(sed -nE 's/^import ([A-Za-z_][A-Za-z0-9_]*).*$/\1/p' "$src/$m.lean")
    if [[ -n $missing ]]; then
      echo "skip $m because $missing failed in this build"
      failed_modules[$m]=1
      continue
    fi
    if [[ -n ${BOX_PARALLEL_JOB:-} ]] && (( $(df -B1 --output=avail "$obj" | tail -1) < 506 * 1024**3 )); then
      echo "NVMe free space near 500 GiB floor" >&2
      exit 2
    fi
    echo "build $m"
    LEAN_PATH="$full" "${module_guard[@]}" /usr/bin/time -f 'wall_s=%e rss_KiB=%M exit=%x user_s=%U sys_s=%S' \
      lean -Dprofiler=true -o "$outdir/$m.olean" "$src/$m.lean" || {
        rc=$?
        echo "[box build] module=$m status=failed exit=$rc"
        failed=1
        failed_modules[$m]=1
        continue
      }
    if [[ $entry == --queued && "$outdir" != "$obj" ]]; then mv -T "$outdir/$m.olean" "$obj/$m.olean"; fi
  done
  exit "$failed"
fi
shift
source Conjectures/RefinedBMV/lean_alln_master/verify_source.sh
exec > >(relative_log -a "$src/verification.log") 2>&1
scan_lean_sources "$src"
if [[ ${BOX_LARGE_IMPORTS:-0} == 1 ]]; then
  echo "[box build] large imports: POSIX_FADV_DONTNEED requested for local objects, scope MemoryMax=$BOX_SCOPE_MEMORY_MAX"
fi
mode=${1:-}
case "$mode" in
  --recheck|--compile|--audit|--audit-closure|--resume) shift;;
  *) mode=--verify;;
esac
if [[ $mode == --recheck ]]; then
  [[ -n ${BOX_PARALLEL_JOB:-} && $# -gt 0 ]] || { echo "Expected a parallel worker and named modules" >&2; exit 2; }
  for m in "$@"; do
    [[ $m =~ ^[A-Za-z_][A-Za-z_0-9]*$ && -f "$src/$m.lean" ]] || { echo "Unknown local module: $m" >&2; exit 2; }
  done
  exec ./scripts/build_queue.sh bash "$src/verify.sh" --queued-recheck "$@"
fi
if (( $# == 0 )); then
  mapfile -t all < <(python3 -B - "$src" <<'DEPS'
from graphlib import TopologicalSorter
from pathlib import Path
import sys
files = {p.stem:p for p in sorted(Path(sys.argv[1]).glob("*.lean"))}
order = TopologicalSorter()
for name,p in files.items():
    deps = []
    with p.open() as lines:
        for line in lines:
            if line.startswith("namespace "):
                break
            if line.startswith("import "):
                deps.append(line.split()[1])
    order.add(name, *(v for v in deps if v in files))
print(*order.static_order(), sep="\n")
DEPS
)
  set -- "${all[@]}"
fi
if [[ "$mode" == --resume || "$mode" == --audit-closure ]]; then
  selected_text=$(python3 -B - "$src" "$obj" "$mode" "$@" <<'PENDING'
from graphlib import TopologicalSorter
from pathlib import Path
import sys
src, obj = map(Path,sys.argv[1:3])
files = {p.stem:p for p in src.glob("*.lean")}
parents = {}
def visit(name):
    if name not in parents:
        parents[name] = []
        with files[name].open() as lines:
            for line in lines:
                if line.startswith("namespace "):
                    break
                if line.startswith("import "):
                    dependency = line.split()[1]
                    if dependency in files:
                        parents[name].append(dependency)
        for p in parents[name]:
            visit(p)
for name in sys.argv[4:]:
    visit(name)
if sys.argv[3] == "--audit-closure":
    print(*TopologicalSorter(parents).static_order(), sep="\n")
    sys.exit(0)
source_times = {}
pending = set()
for name in TopologicalSorter(parents).static_order():
    source_times[name] = max([files[name].stat().st_mtime_ns,
                              *(source_times[p] for p in parents[name])])
    target = obj/(name+".olean")
    if (not target.exists() or target.stat().st_mtime_ns < source_times[name] or
        any(p in pending for p in parents[name])):
        pending.add(name)
        print(name)
PENDING
)
  [[ -n "$selected_text" ]] || exit 0
  mapfile -t selected <<< "$selected_text"
  set -- "${selected[@]}"
  if [[ "$mode" == --audit-closure ]]; then mode=--audit; fi
fi
if [[ "$mode" != --audit ]]; then
  printf '[box build] queue entry %s modules=%s first=%s last=%s\n' "$(date -u +%FT%TZ)" "$#" "$1" "${!#}"
  ./scripts/build_queue.sh bash "$src/verify.sh" --queued "$@"
fi
if [[ "$mode" == --compile || "$mode" == --resume ]]; then exit 0; fi
mkdir -p "$obj/audited"
for m in "$@"; do
  ns=RefinedBMV.AllNCubic.Interior
  if [[ $m == BoxSeries ]]; then ns+=.BoxExpr; fi
  mapfile -t names < <(sed -nE "s/^theorem ([A-Za-z_][A-Za-z0-9_]*).*/$ns.\1/p" "$src/$m.lean")
  if (( ${#names[@]} )); then
    if [[ ! -f "$obj/$m.olean" || "$src/$m.lean" -nt "$obj/$m.olean" ]]; then
      echo "audit requires a current compiled module: $m" >&2
      exit 1
    fi
    stamp="$obj/audited/$m"
    if [[ -e "$stamp" && -e "$obj/$m.olean" && ! "$obj/$m.olean" -nt "$stamp" && ! "$src/$m.lean" -nt "$stamp" ]]; then
      continue
    fi
    printf '[box audit] queue entry %s module=%s declarations=%s\n' "$(date -u +%FT%TZ)" "$m" "${#names[@]}"
    python3 -B "$src/audit_rss.py" /usr/bin/time -f 'audit wall_s=%e rss_KiB=%M exit=%x' ./scripts/verify_axioms.sh "$m" "${names[@]}"
    touch "$stamp"
  fi
done
