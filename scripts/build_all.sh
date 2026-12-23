#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export PYTHONDONTWRITEBYTECODE=1
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi
lake build GACPersistence Papers ComparatorChallenges Conjectures
python3 -B - <<'PY'
import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path("scripts").resolve()))
from verify import check_archive
catalog = json.loads(Path("registry/workspaces.json").read_text())


def show_archive(entry):
    target = Path(entry["path"])
    if not target.exists():
        state = "not restored"
    else:
        problem = check_archive(entry)
        state = "restored (complete)" if problem is None else f"INCOMPLETE/INVALID: {problem.splitlines()[0]}"
    print(f"  archive_status = archived_in_tag ({state})")
    print(f"  archive_tag = {entry.get('archive_tag')}  files = {entry.get('archive_expected_file_count')}")
    print(f"  archive_pointer = {entry.get('archive_pointer')}")
    print(f"  restore: {entry.get('archive_restore_cmd')}")


for section in ("workspaces", "rooted_verifiers", "external_archives"):
    print(f"\n{section} (not run)")
    for entry in catalog[section]:
        print(f"{entry['name']} [{entry['build_mode']}]  {entry['path']}")
        if entry.get("archive_status") == "archived_in_tag":
            show_archive(entry)
        for archived in entry.get("archived_paths", []):
            print(f"  archived_path: {archived['path']}")
            show_archive(archived)
        for key in ("requires", "full_replay_archives", "stage6_baseline_commit"):
            if key in entry:
                value = entry[key]
                print(f"  {key} = {', '.join(value) if isinstance(value, list) else value}")
        for command in entry["commands"]:
            print(f"  {command}")
PY
