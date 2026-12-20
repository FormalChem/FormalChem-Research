# Shared by the four Phase 4A drivers, invoked from the repository root.
scan_lean_sources() (
  cd -- "$1"
  local pattern='sorry|admit|axiom|native_decide|partial|unsafe|opaque|implemented_by|extern|ofReduceBool|ofReduceNat|debug\.skipKernelTC|skipKernelTC'
  local expected='' actual rc=0
  # Compare entire matching lines, including the file and line number. These
  # two recursive routines construct literals inside Lean term elaborators.
  if [[ ${PWD##*/} == lean_alln_box ]]; then
    expected=$(cat <<'ALLOW'
./BoxFlatRowLiteral.lean:6:private partial def assemble (bits : Nat) (entries : Array (Nat × Int)) (lo hi : Nat) : Nat × Int := Id.run do
./BoxRowLiteral.lean:7:private partial def literalBlocks (bits : Nat) (xs : Array (Nat × Int)) (lo hi : Nat) :
ALLOW
)
  fi
  # Build products contain transient audit programs and diagnostic experiments.
  if command -v rg >/dev/null 2>&1; then
    actual=$(rg --no-config --hidden --no-ignore -g '*.lean' -g '!.olean_*' \
      --sort path --no-heading --color never -nHw -e "$pattern" .) || rc=$?
    if (( rc > 1 )); then exit "$rc"; fi
  else
    actual=$(python3 -B - "$pattern" <<'PY'
import os, re, sys
pat = re.compile(r"\b(?:" + sys.argv[1] + r")\b")
paths = []
for root, dirs, files in os.walk("."):
    dirs[:] = sorted(d for d in dirs if not d.startswith(".olean_"))
    for f in sorted(files):
        if f.endswith(".lean"):
            paths.append(os.path.join(root, f))
paths.sort()
for p in paths:
    with open(p, "r", encoding="utf-8", errors="replace") as fh:
        for i, line in enumerate(fh, 1):
            if pat.search(line):
                sys.stdout.write(f"{p}:{i}:{line.rstrip(chr(10))}\n")
PY
)
  fi
  if [[ "$actual" != "$expected" ]]; then
    echo "Unexpected forbidden constructs or changed elaborator exceptions in $1" >&2
    diff -u <(printf '%s\n' "$expected") <(printf '%s\n' "$actual") >&2 || :
    exit 1
  fi
  echo "[${PWD##*/}] forbidden symbols outside allowlist: 0"
)

relative_log() {
  # Keep absolute paths for Lean, bwrap and Lake. Normalize only their output.
  python3 -B -u -c '
import os, sys
root = os.getcwd()
packages = os.path.realpath(".lake/packages")
for line in sys.stdin:
    sys.stdout.write(line.replace(root + "/", "./").replace(packages + "/", "./.lake/packages/"))
' | tee "$@"
}
