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


def show_archive(entry):
    state = "restored" if Path(entry["path"]).exists() else "not restored"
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
