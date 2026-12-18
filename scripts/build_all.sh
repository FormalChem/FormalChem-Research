#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export PYTHONDONTWRITEBYTECODE=1
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
lake build GACPersistence Papers ComparatorChallenges Conjectures
python3 -B - <<'PY'
import json
from pathlib import Path
catalog = json.loads(Path("registry/workspaces.json").read_text())
for section in ("workspaces", "rooted_verifiers", "external_archives"):
    print(f"\n{section} (not run)")
    for entry in catalog[section]:
        print(f"{entry['name']} [{entry['build_mode']}]  {entry['path']}")
        for key in ("requires", "full_replay_archives", "stage6_baseline_commit"):
            if key in entry:
                value = entry[key]
                print(f"  {key} = {', '.join(value) if isinstance(value, list) else value}")
        for command in entry["commands"]:
            print(f"  {command}")
PY
