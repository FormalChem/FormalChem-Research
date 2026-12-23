#!/usr/bin/env python3
"""List and verify the 23 self-contained research studies under studies/<slug>/.

Every study is described in ``registry/studies.json``. This helper gives a
uniform entry point for readers:

    python3 -B scripts/verify.py --list
    python3 -B scripts/verify.py <study-slug> --dry-run
    python3 -B scripts/verify.py <study-slug>

``--list`` prints all 23 studies grouped by the official FormalChem/chemlib
domain names together with their verification commands. ``--dry-run`` prints
the exact command(s) without executing them. Without ``--dry-run`` the
commands are executed from the repository root and the exit status is
propagated. Only the Python standard library is used.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "registry" / "studies.json"

# Canonical ordering of the official chemlib domain names used in this archive.
DOMAIN_ORDER = [
    "QuantumChemistry",
    "MaterialsAndSolidState",
    "Structure",
    "Kinetics",
    "Electrochemistry",
    "StatisticalMechanics",
    "Thermodynamics",
    "OrganicAndInorganic",
]


def load_studies() -> list[dict]:
    data = json.loads(REGISTRY.read_text(encoding="utf-8"))
    studies = data["studies"]
    if len(studies) != 23:
        raise SystemExit(f"error: expected 23 studies in {REGISTRY}, found {len(studies)}")
    return studies


def commands_for(study: dict) -> list[str]:
    cmds = study.get("verify_commands") or [study["workspace_verify_cmd"]]
    return list(cmds)


def cmd_list(studies: list[dict]) -> int:
    by_domain: dict[str, list[dict]] = {}
    for study in studies:
        by_domain.setdefault(study["domain"], []).append(study)
    domains = [d for d in DOMAIN_ORDER if d in by_domain] + sorted(
        d for d in by_domain if d not in DOMAIN_ORDER
    )
    print(f"FormalChem-Research studies ({len(studies)}) — grouped by chemlib domain")
    for domain in domains:
        print(f"\n## {domain} ({len(by_domain[domain])})")
        for study in sorted(by_domain[domain], key=lambda s: s["slug"]):
            print(f"  {study['slug']}")
            print(f"    title:      {study['title']}")
            print(f"    verify:     {study['verification_level']}")
            print(f"    pdf:        {study['paper_pdf']}")
            print(f"    zh guide:   {study['zh_guide']}")
            for cmd in commands_for(study):
                print(f"    command:    {cmd}")
    print("\nRun one study with: python3 -B scripts/verify.py <study-slug>")
    return 0


def find_study(studies: list[dict], slug: str) -> dict:
    for study in studies:
        if study["slug"] == slug:
            return study
    known = ", ".join(sorted(s["slug"] for s in studies))
    raise SystemExit(f"error: unknown study slug {slug!r}\nknown slugs: {known}")


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("slug", nargs="?", help="study slug (see --list)")
    parser.add_argument("--list", action="store_true", help="list all studies grouped by domain")
    parser.add_argument("--dry-run", action="store_true", help="print commands without running them")
    args = parser.parse_args()

    studies = load_studies()
    if args.list:
        return cmd_list(studies)
    if not args.slug:
        parser.error("expected a study slug (or --list)")
    study = find_study(studies, args.slug)
    commands = commands_for(study)

    if args.dry_run:
        print(f"# {study['slug']} — {study['title']}")
        print(f"# domain: {study['domain']} | verification: {study['verification_level']}")
        for cmd in commands:
            print(cmd)
        return 0

    for cmd in commands:
        print(f"$ {cmd}", flush=True)
        result = subprocess.run(cmd, shell=True, cwd=ROOT)
        if result.returncode != 0:
            print(f"error: verification command failed with exit code {result.returncode}", file=sys.stderr)
            return result.returncode
    print(f"PASS: {study['slug']} verification commands completed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
