#!/usr/bin/env bash
# Run from the worktree root after compiling the indicated modules.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
obj=$src/.olean_alln
export LEAN_PATH="$obj:$src/../lean/.olean_ew"
export TMPDIR="$obj" CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
for module in "$@"; do
  input="$src/$module.lean"
  if [[ ! -f $input ]]; then input="$obj/$module.lean"; fi
  mapfile -t names < <(python3 -B - "$input" <<'PY'
import re,sys
from pathlib import Path
ns=[]
for line in Path(sys.argv[1]).read_text().splitlines():
    if m:=re.match(r'^namespace (\S+)',line): ns.append(m[1])
    if m:=re.match(r'^end (\S+)',line):
        if ns and ns[-1]==m[1]: ns.pop()
    if m:=re.match(r'^theorem ([A-Za-z0-9_]+)\b',line):print('.'.join([*ns,m[1]]))
PY
  )
  [[ ${#names[@]} -gt 0 ]]
  for ((i=0;i<${#names[@]};i+=12)); do
    group=("${names[@]:i:12}")
    echo "+ ./scripts/verify_axioms.sh $module ${group[*]}"
    ./scripts/verify_axioms.sh "$module" "${group[@]}"
  done
done
