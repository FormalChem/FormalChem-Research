#!/usr/bin/env bash
# Convergent serial drain for lean_alln_box .olean_box/build-requests/*.json.
#
# One verify.sh job at a time, in lexicographic order of the .json marker name.
# After every job it re-scans the directory, so a marker I re-queue
# (.failed -> .json) is picked up again at its sorted position. A .failed
# marker is never auto-retried: I diagnose, fix, then rename it back to .json.
#
# Idempotent and safe to (re)start: the --resume/--compile/--audit modes in
# verify.sh are incremental. Orphaned *.running markers are only recovered when
# no lean_alln_box build scope is currently active, so a crash mid-job never
# spawns a duplicate build.
set -u

src=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
root=$(git -C "$src" rev-parse --show-toplevel 2>/dev/null) || {
  printf '[drain] cannot resolve git toplevel\n' >&2
  exit 2
}
cd "$root" || exit 2
src="$PWD/studies/refined-bmv-d3-m5/workspaces/lean_alln_box"
req="$src/.olean_box/build-requests"
log="$src/drain.log"
mkdir -p "$req"

if [[ -f "$req/parallel/enabled" && ! -f "$req/parallel/complete" ]]; then
  python3 -B "$src/parallel_queue.py" w1 || exit $?
fi

say() { printf '[drain %s] %s\n' "$(date -u +%FT%TZ)" "$*" | tee -a "$log"; }

# True (0) if a lean_alln_box verify.sh scope is currently active on this host.
box_job_active() {
  local u p cmd
  for u in $(systemctl --user list-units --type=scope --no-legend --no-pager 2>/dev/null | awk '{print $1}'); do
    p=$(systemctl --user show "$u" -p MainPID --value 2>/dev/null)
    [[ -n "$p" && "$p" != "0" ]] || continue
    cmd=$(tr '\0' ' ' < "/proc/$p/cmdline" 2>/dev/null)
    case "$cmd" in
      *lean_alln_box*) return 0 ;;
    esac
  done
  return 1
}

next_json() { (cd "$req" && compgen -G '*.json' | sort | head -1); }

while :; do
  next=$(next_json)
  if [[ -z "$next" ]]; then
    orphan=$( (cd "$req" && compgen -G '*.running' | sort | head -1) )
    if [[ -z "$orphan" ]]; then
      say "no *.json and no *.running remain - drain complete"
      break
    fi
    if box_job_active; then
      say "orphan $orphan present but a box build scope is still active; waiting 30s"
      sleep 30
      continue
    fi
    say "recovering orphaned marker $orphan -> .json"
    mv "$req/$orphan" "$req/${orphan%.running}.json"
    continue
  fi
  base=${next%.json}
  json="$req/$next"
  running="$req/$base.running"
  mv "$json" "$running"
  mapfile -t args < <(python3 -B -c 'import json,sys; print("\n".join(json.load(open(sys.argv[1]))))' "$running") || {
    say "ERROR cannot parse args in $next - marking failed"
    mv "$running" "$req/$base.failed"
    continue
  }
  if (( ${#args[@]} == 0 )); then
    say "ERROR empty args in $next - marking failed"
    mv "$running" "$req/$base.failed"
    continue
  fi
  say "START $base : ${args[*]}"
  if bash "$src/verify.sh" "${args[@]}"; then
    mv "$running" "$req/$base.pass"
    say "PASS $base"
  else
    rc=$?
    mv "$running" "$req/$base.failed"
    say "FAIL $base (exit=$rc)"
  fi
done
say "EXIT drain loop"
