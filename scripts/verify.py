#!/usr/bin/env python3
"""List and verify the 19 native FormalChemResearch studies.

    python3 -B scripts/verify.py --list
    python3 -B scripts/verify.py <study-slug> [--dry-run] [--in-tree-only]
    python3 -B scripts/verify.py morse8-global-optimality --full-replay

Commands run at the repository root. Full replay also checks the registered
archives and external directories before starting the first command.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shlex
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = ROOT / "registry" / "studies.json"
ARCHIVE_STATUS = "archived_in_tag"
PATH_PREFIXES = ("lean/", "studies/", "docs/", "scripts/")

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
    if len(studies) != 19:
        raise SystemExit(f"error: expected 19 studies in {REGISTRY}, found {len(studies)}")
    return studies


def in_tree_commands(study: dict) -> list[str]:
    return list(study.get("verify_commands") or [study["verify_cmd"]])


def audit_results(output: str, sources: list[Path]) -> dict[tuple[str, int], set[str]]:
    """Match each Lean report to its directive, including imported audit shards."""
    expected = {}
    for path in sources:
        for no, line in enumerate(path.read_text().splitlines(), 1):
            if match := re.match(r"\s*#print\s+axioms\s+(\S+)", line):
                expected[path.relative_to(ROOT).as_posix(), no] = match[1]
    if not expected:
        raise SystemExit("empty axiom audit")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    reports = {}
    # Lean wraps longer dependency lists across multiple lines.
    pattern = (r"^info: (lean/[^:\n]+\.lean):(\d+):\d+: '(.+?)' "
               r"(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$")
    for path, line, decl, deps in re.findall(pattern, output, re.MULTILINE):
        key = (path, int(line))
        axioms = {a.strip() for a in deps.split(",") if a.strip()}
        if axioms - allowed:
            raise SystemExit(f"{path}:{line}: {decl} uses nonstandard axioms {sorted(axioms - allowed)}")
        if key not in expected:
            continue  # A single study may import other studies.
        if key in reports or not ("." + decl).endswith("." + expected[key]):
            raise SystemExit(f"{path}:{line}: unexpected or duplicate report for {decl}")
        reports[key] = axioms
    missing = expected.keys() - reports.keys()
    if missing:
        raise SystemExit(f"missing {len(missing)} axiom reports, including {sorted(missing)[:3]}")
    return reports


def build_and_audit(command: list[str], sources: list[Path]) -> int:
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, file=sys.stderr, end="")
        return result.returncode
    reports = audit_results(result.stdout, sources)
    free = sum(not axioms for axioms in reports.values())
    print(f"{len(reports)} axiom reports verified ({free} axiom-free, "
          f"{len(reports) - free} standard only)")
    return 0


def archived_commands(study: dict) -> list[str]:
    return list(study.get("archived_verify_commands", []))


def full_replay_commands(study: dict) -> list[str]:
    return list(study.get("full_replay_commands", []))


def archive_entries(study: dict) -> list[dict]:
    entries = []
    for key in ("archived_lean_targets", "archived_paths"):
        for entry in study.get(key, []):
            if not isinstance(entry, dict) or entry.get("archive_status") != ARCHIVE_STATUS:
                bad = entry.get("archive_status") if isinstance(entry, dict) else type(entry).__name__
                raise SystemExit(
                    f"error: {study.get('slug')}: {key} entry has invalid archive_status {bad!r} "
                    f"(expected {ARCHIVE_STATUS!r})"
                )
            entries.append(entry)
    return entries


def tag_exists(tag: str) -> bool:
    result = subprocess.run(["git", "rev-parse", "--verify", "--quiet", f"{tag}^{{commit}}"],
                            cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return result.returncode == 0


def tag_file_set(tag: str, path: str) -> set[str] | None:
    try:
        listing = subprocess.check_output(
            ["git", "ls-tree", "-r", "--name-only", tag, "--", path],
            cwd=ROOT, text=True, stderr=subprocess.DEVNULL,
        )
    except (OSError, subprocess.CalledProcessError):
        return None
    prefix = path.rstrip("/") + "/"
    return {line[len(prefix):] for line in listing.splitlines() if line.startswith(prefix)}


def check_archive(entry: dict) -> str | None:
    """Return a problem string if the archive is missing/partial, else None."""
    path = entry["path"]
    restore = entry.get("archive_restore_cmd", f"git checkout {entry.get('archive_tag')} -- {path} && git restore --staged {path}")
    target = ROOT / path
    if not target.exists():
        return f"archived directory not restored: {path}\n  restore: {restore}"
    if not target.is_dir():
        return f"archived path is not a directory: {path}"
    actual = {p.relative_to(target).as_posix() for p in target.rglob("*") if p.is_file()}
    tag = entry.get("archive_tag", "")
    expected = tag_file_set(tag, path) if tag and tag_exists(tag) else None
    expected_count = entry.get("archive_expected_file_count")
    if expected is None:
        sentinels = entry.get("archive_sentinel_files", [])
        missing = [s for s in sentinels if not (ROOT / s).is_file()]
        if missing:
            return (f"partial restore error: {path}: missing sentinel(s) {missing[:3]}\n"
                    f"  restore: {restore}")
        if expected_count is not None and len(actual) != expected_count:
            return (f"partial restore error: {path}: found {len(actual)} files, "
                    f"expected {expected_count}\n  restore: {restore}")
        return None
    if expected_count is not None and len(expected) != expected_count:
        return (f"archive metadata mismatch: {path}: registry expects {expected_count} files, "
                f"but tag {tag} has {len(expected)}")
    missing = sorted(expected - actual)
    extra = sorted(actual - expected)
    if missing:
        return (f"partial restore error: {path}: missing {len(missing)} of {len(expected)} "
                f"archived files (e.g. {missing[:3]})\n  restore: {restore}")
    if extra:
        return (f"unexpected files in restored archive {path}: {len(extra)} extra file(s) "
                f"(e.g. {extra[:3]})\n  restore: {restore}")
    return None


def describe_archive(entry: dict) -> list[str]:
    lines = [f"    archive:    {entry['path']} ({entry.get('archive_expected_file_count')} files, "
             f"tag {entry.get('archive_tag')})"]
    if entry.get("archive_pointer"):
        lines.append(f"    pointer:    {entry['archive_pointer']}")
    if entry.get("archive_restore_cmd"):
        lines.append(f"    restore:    {entry['archive_restore_cmd']}")
    return lines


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
            for cmd in in_tree_commands(study):
                print(f"    command:    {cmd}")
            for cmd in archived_commands(study):
                print(f"    archived:   {cmd}")
            for cmd in full_replay_commands(study):
                print(f"    full-replay:{cmd}")
            for entry in archive_entries(study):
                for line in describe_archive(entry):
                    print(line)
    print("\nRun one study with: python3 -B scripts/verify.py <study-slug>")
    print("Archived directories are stored in git tag v3.0-pre-overhaul-archive; "
          "restore with the command printed above (or use --in-tree-only / --dry-run).")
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
    parser.add_argument("--dry-run", action="store_true", help="print commands and archive requirements without running them")
    parser.add_argument("--in-tree-only", action="store_true",
                        help="run only in-tree verification commands (skip archived dependencies)")
    parser.add_argument("--full-replay", action="store_true",
                        help="run the registered full replay commands (e.g. morse8 orbits + external archives)")
    args = parser.parse_args()
    if args.in_tree_only and args.full_replay:
        parser.error("--in-tree-only and --full-replay are mutually exclusive")

    os.environ["PATH"] += os.pathsep + str(Path.home() / ".elan/bin")
    studies = load_studies()
    if args.list:
        return cmd_list(studies)
    if not args.slug:
        parser.error("expected a study slug (or --list)")
    study = find_study(studies, args.slug)
    entries = archive_entries(study)
    tree_cmds = in_tree_commands(study)
    arch_cmds = archived_commands(study)
    replay_cmds = full_replay_commands(study)

    if args.full_replay:
        if not replay_cmds:
            print(f"error: {study['slug']} has no registered full_replay_commands", file=sys.stderr)
            return 2
        commands = replay_cmds
        required_archives = entries
        required_env = list(study.get("full_replay_requires_env", []))
    elif args.in_tree_only:
        commands = tree_cmds
        required_archives = []
        required_env = []
    else:
        commands = tree_cmds + arch_cmds
        required_archives = entries if arch_cmds else []
        required_env = []

    if args.dry_run:
        print(f"# {study['slug']} — {study['title']}")
        print(f"# domain: {study['domain']} | verification: {study['verification_level']}")
        if args.full_replay:
            print("# mode: full replay")
        elif args.in_tree_only:
            print("# mode: in-tree only")
        else:
            print("# mode: default")
        for cmd in commands:
            print(cmd)
        for entry in required_archives:
            print(f"# requires archived directory: {entry['path']} "
                  f"({entry.get('archive_expected_file_count')} files, tag {entry.get('archive_tag')})")
            print(f"#   pointer: {entry.get('archive_pointer')}")
            print(f"#   restore: {entry.get('archive_restore_cmd')}")
        if required_env:
            print(f"# requires environment variables: {', '.join(required_env)}")
        return 0

    # Pre-check every required archived directory and environment variable before
    # running the first command: never run a partial sequence or print PASS.
    precheck_failures = []
    if arch_cmds and not args.in_tree_only and not args.full_replay:
        prefixes = [e["path"].rstrip("/") + "/" for e in required_archives]
        for cmd in arch_cmds:
            cmd_paths = [a for a in shlex.split(cmd) if a.startswith(PATH_PREFIXES)]
            if not prefixes or not cmd_paths or not any(
                any(a == p.rstrip("/") or a.startswith(p) for p in prefixes) for a in cmd_paths
            ):
                precheck_failures.append(
                    f"archived_verify_commands entry lacks a matching archived_in_tag declaration: {cmd}"
                )
    for entry in required_archives:
        problem = check_archive(entry)
        if problem:
            precheck_failures.append(problem)
    for name in required_env:
        value = os.environ.get(name, "").strip()
        if not value:
            precheck_failures.append(
                f"required environment variable {name} is not set for --full-replay of {study['slug']}"
            )
            continue
        raw_path = Path(value).expanduser()
        resolved = raw_path if raw_path.is_absolute() else (ROOT / raw_path)
        if not resolved.is_dir():
            precheck_failures.append(
                f"environment variable {name}={value!r} (resolved to {resolved}) is not an existing directory"
            )
    if precheck_failures:
        print(f"error: {study['slug']} cannot start verification:", file=sys.stderr)
        for failure in precheck_failures:
            print(f"  - {failure}", file=sys.stderr)
        return 1

    for cmd in commands:
        print(f"$ {cmd}", flush=True)
        if cmd == study["verify_cmd"]:
            sources = [p for target in study["lean_targets"] for p in (ROOT / target).rglob("*.lean")]
            status = build_and_audit(shlex.split(cmd), sources)
        else:
            status = subprocess.call(cmd, shell=True, cwd=ROOT)
        if status:
            print(f"error: verification command failed with exit code {status}", file=sys.stderr)
            return status
    print(f"PASS: {study['slug']} verification commands completed")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
