#!/usr/bin/env python3
"""Check the tracked layout, registries, studies and live Lean declarations."""
import argparse
from html import unescape
import json
from pathlib import Path, PurePosixPath
import re
import shlex
import shutil
import subprocess
import sys
from urllib.parse import unquote, urlsplit

import yaml
try:
    import tomllib
except ImportError:  # Python 3.10
    try:
        import tomli as tomllib
    except ImportError:
        from pip._vendor import tomli as tomllib

ROOT = Path(__file__).resolve().parents[1]
LINK_FILES = (
    "README*.md",
    "studies/README.md",
    "studies/*/README*.md",
    "docs/*.md",
    "lean/FormalChemResearch/**/README*.md",
    "lean/FormalChemResearch/**/DERIVATION.md",
)
TEX_SUFFIXES = (".aux", ".bbl", ".blg", ".log", ".fls", ".fdb_latexmk", ".out", ".toc",
                ".synctex.gz", ".lof", ".lot", ".bcf", ".run.xml", ".nav", ".snm", ".vrb")
PATH_PREFIXES = ("lean/", "studies/", "docs/", "scripts/")
ARCHIVE_STATUS = "archived_in_tag"
ALLOWED_ARCHIVE_STATUSES = {"in_tree", ARCHIVE_STATUS}
ARCHIVE_FIELDS = ("path", "archive_status", "archive_tag", "archive_pointer",
                  "archive_restore_cmd", "archive_expected_file_count", "archive_sentinel_files")


def is_archive_entry(node):
    return isinstance(node, dict) and node.get("archive_status") == ARCHIVE_STATUS


def unknown_archive_statuses(node, prefix=""):
    if isinstance(node, dict):
        status = node.get("archive_status")
        if "archive_status" in node and status not in ALLOWED_ARCHIVE_STATUSES:
            label = node.get("path") or node.get("name") or prefix or "<entry>"
            yield f"{label}: unknown archive_status {status!r} (expected one of {sorted(ALLOWED_ARCHIVE_STATUSES)})"
        elif status == "in_tree":
            stray = sorted(k for k in node if k.startswith("archive_") and k != "archive_status")
            if stray:
                label = node.get("path") or node.get("name") or prefix or "<entry>"
                yield f"{label}: archive_status='in_tree' must not carry archive metadata fields {stray}"
        for key, value in node.items():
            yield from unknown_archive_statuses(value, f"{prefix}.{key}" if prefix else key)
    elif isinstance(node, list):
        for idx, item in enumerate(node):
            yield from unknown_archive_statuses(item, f"{prefix}[{idx}]")


def registry_paths(node):
    if isinstance(node, dict):
        archived = is_archive_entry(node)
        for key, value in node.items():
            if archived and key in ("path", "commands", "archive_pointer",
                                    "archive_sentinel_files", "archive_restore_cmd"):
                continue
            if key == "path" or key.endswith("_path"):
                yield value
            elif key == "commands":
                for command in value:
                    for arg in shlex.split(command):
                        if arg.startswith(PATH_PREFIXES):
                            yield arg
            else:
                yield from registry_paths(value)
    elif isinstance(node, list):
        for item in node:
            yield from registry_paths(item)


def archive_entries(node):
    if isinstance(node, dict):
        if is_archive_entry(node):
            yield node
        else:
            for value in node.values():
                yield from archive_entries(value)
    elif isinstance(node, list):
        for item in node:
            yield from archive_entries(item)


def command_paths(command):
    for arg in shlex.split(command):
        if arg.startswith(PATH_PREFIXES):
            yield arg


def collisions():
    files = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")[:-1]
    seen = {}
    for path in files:
        # Check directory spellings too (Papers/ and papers/ can have disjoint files).
        file = Path(path)
        for item in (file, *file.parents):
            name = str(item)
            prior = seen.setdefault(name.casefold(), name)
            if name != prior:
                yield f"{prior} / {name}"


def tracked_cache_files():
    files = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")[:-1]
    for path in files:
        parts = Path(path).parts
        if "__pycache__" in parts or path.endswith((".pyc", ".pyo")):
            yield path


def link_targets(text):
    # Inline links and images, reference definitions, and embedded HTML links.
    text = re.sub(r"(?ms)^ {0,3}(`{3,}|~{3,})[^\n]*\n.*?^ {0,3}\1[ \t]*$", "", text)
    text = re.sub(r"<!--.*?-->|(`+)[^`\n]*?\1", "", text, flags=re.S)
    for match in re.finditer(
        r"(?:\]\(\s*|^ {0,3}\[[^\]\n]+\]:\s*)(?:<([^>\n]+)>|((?:\\.|[^\s()\\]|\([^()\n]*\))+))"
        r"""|<[^>]*?\b(?:src|href)\s*=\s*["']([^"']+)["']""", text, re.M | re.I
    ):
        yield unescape(next(x for x in match.groups() if x)).replace("\\(", "(").replace("\\)", ")")


def broken_links():
    for pattern in LINK_FILES:
        for doc in sorted(ROOT.glob(pattern)):
            for target in link_targets(doc.read_text(encoding="utf-8")):
                url = urlsplit(target)
                if url.scheme or url.netloc or not url.path or url.path.startswith("/"):
                    continue
                path = doc.parent / unquote(url.path)
                # git mv can leave empty parent directories in the current checkout.
                if not path.exists() or (path.is_dir() and not any(p.is_file() for p in path.rglob("*"))):
                    yield f"{doc.relative_to(ROOT)} -> {target}"


def tag_exists(tag):
    result = subprocess.run(["git", "rev-parse", "--verify", "--quiet", f"{tag}^{{commit}}"],
                            cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return result.returncode == 0


def tag_file_set(tag, path):
    try:
        listing = subprocess.check_output(
            ["git", "ls-tree", "-r", "--name-only", tag, "--", path],
            cwd=ROOT, text=True, stderr=subprocess.DEVNULL,
        )
    except (OSError, subprocess.CalledProcessError):
        return None
    prefix = path.rstrip("/") + "/"
    return {line[len(prefix):] for line in listing.splitlines() if line.startswith(prefix)}


def archive_problems(entry):
    """Validate one archived_in_tag entry (pointer, tag metadata, restore state)."""
    problems = []
    label = entry.get("path", "<missing path>")
    for key in ARCHIVE_FIELDS:
        if key not in entry or entry[key] in (None, "", []):
            problems.append(f"{label}: archive entry missing field {key}")
    if problems:
        return problems
    path = entry["path"]
    tag = entry["archive_tag"]
    pointer = entry["archive_pointer"]
    restore_cmd = entry["archive_restore_cmd"]
    expected_count = entry["archive_expected_file_count"]
    sentinels = entry["archive_sentinel_files"]
    target = ROOT / path
    if pointer != f"{path.rstrip('/')}.ARCHIVE.md":
        problems.append(f"{label}: archive_pointer must be the sibling {path.rstrip('/')}.ARCHIVE.md, got {pointer}")
    pointer_path = ROOT / pointer
    if not pointer_path.is_file():
        problems.append(f"{label}: archive_pointer missing: {pointer}")
    else:
        text = pointer_path.read_text(encoding="utf-8")
        if tag not in text:
            problems.append(f"{label}: archive_pointer {pointer} does not mention archive_tag {tag}")
        if restore_cmd not in text:
            problems.append(f"{label}: archive_pointer {pointer} does not contain the restore command")
    if not isinstance(expected_count, int) or expected_count <= 0:
        problems.append(f"{label}: archive_expected_file_count must be a positive integer")
    if not isinstance(sentinels, list) or not sentinels:
        problems.append(f"{label}: archive_sentinel_files must be a non-empty list")
    elif not all(str(s).startswith(path.rstrip("/") + "/") for s in sentinels):
        problems.append(f"{label}: archive_sentinel_files must lie under {path}")
    if not target.exists():
        return problems  # legal un-restored state
    # Target exists: it must be a complete restore of the archived file set.
    if not target.is_dir():
        return problems + [f"{label}: archive path exists but is not a directory"]
    actual = {p.relative_to(target).as_posix() for p in target.rglob("*") if p.is_file()}
    expected = tag_file_set(tag, path) if tag_exists(tag) else None
    if expected is None:
        for sentinel in sentinels:
            if not (ROOT / sentinel).is_file():
                problems.append(f"partial restore error: {label}: missing sentinel {sentinel}")
        if len(actual) != expected_count:
            problems.append(
                f"partial restore error: {label}: found {len(actual)} files, expected {expected_count}"
            )
    else:
        if len(expected) != expected_count:
            problems.append(
                f"{label}: archive_expected_file_count={expected_count} disagrees with tag {tag} ({len(expected)} files)"
            )
        missing = sorted(expected - actual)
        extra = sorted(actual - expected)
        if missing:
            problems.append(
                f"partial restore error: {label}: missing {len(missing)} of {len(expected)} archived files "
                f"(e.g. {missing[:3]})"
            )
        if extra:
            problems.append(
                f"unexpected files in restored archive {label}: {len(extra)} extra file(s) "
                f"(e.g. {extra[:3]})"
            )
        for sentinel in sentinels:
            rel = str(sentinel)[len(path.rstrip("/")) + 1:]
            if rel not in actual:
                problems.append(f"partial restore error: {label}: missing sentinel {sentinel}")
    return problems


def study_registry_problems(studies):
    problems = []
    if len(studies) != 19:
        problems.append(f"expected 19 studies in registry/studies.json, found {len(studies)}")
    slugs = [s.get("slug") for s in studies]
    if len(set(slugs)) != len(slugs):
        problems.append("duplicate slug in registry/studies.json")
    for study in studies:
        slug = study.get("slug")
        for key in ("slug", "title", "domain", "tier", "verification_level", "paper_pdf",
                    "zh_guide", "lean_targets", "workspace_verify_cmd"):
            if not study.get(key):
                problems.append(f"{slug}: missing field {key}")
        for key in ("paper_pdf", "zh_guide"):
            value = study.get(key)
            if isinstance(value, str) and not (ROOT / value).is_file():
                problems.append(f"{slug}: {key} path missing: {value}")
        if "paper_pages" not in study:
            problems.append(f"{slug}: missing field paper_pages")
        else:
            pages = study.get("paper_pages")
            if not isinstance(pages, int) or isinstance(pages, bool) or pages <= 0:
                problems.append(f"{slug}: paper_pages must be a positive integer, got {pages!r}")
        if "tools_paths" in study:
            tools_paths = study.get("tools_paths")
            if not isinstance(tools_paths, list) or not all(isinstance(p, str) for p in tools_paths):
                problems.append(f"{slug}: tools_paths must be a list of strings, got {tools_paths!r}")
            else:
                seen_tools = set()
                base = f"studies/{slug}/tools"
                for value in tools_paths:
                    if value in seen_tools:
                        problems.append(f"{slug}: duplicate tools_path: {value}")
                        continue
                    seen_tools.add(value)
                    parts = PurePosixPath(value).parts
                    if (value.startswith("/") or ".." in parts
                            or not (value == base or value.startswith(base + "/"))
                            or parts[:3] != ("studies", slug, "tools")):
                        problems.append(f"{slug}: tools_path must lie under {base}: {value}")
                    elif not (ROOT / value).is_dir():
                        problems.append(f"{slug}: tools_path missing: {value}")
        for target in study.get("lean_targets", []):
            if not (ROOT / target).exists():
                problems.append(f"{slug}: lean_target missing: {target}")
        archived_prefixes = []
        for key in ("archived_lean_targets", "archived_paths"):
            for entry in study.get(key, []):
                if not isinstance(entry, dict) or entry.get("archive_status") != ARCHIVE_STATUS:
                    problems.append(
                        f"{slug}: {key} entry must declare archive_status={ARCHIVE_STATUS!r}, "
                        f"got {entry.get('archive_status') if isinstance(entry, dict) else type(entry).__name__!r}"
                    )
                else:
                    archived_prefixes.append(entry["path"].rstrip("/") + "/")
                problems.extend(f"{slug}: {issue}" for issue in archive_problems(entry))
        commands = study.get("verify_commands") or [study.get("workspace_verify_cmd", "")]
        for command in commands:
            for arg in command_paths(command):
                if not (ROOT / arg).exists():
                    problems.append(f"{slug}: verify command path missing: {arg}")
        for command in study.get("full_replay_commands", []):
            for arg in command_paths(command):
                if not (ROOT / arg).exists():
                    problems.append(f"{slug}: full_replay_commands path missing: {arg}")
        for command in study.get("archived_verify_commands", []):
            cmd_paths = list(command_paths(command))
            if not archived_prefixes or not cmd_paths or not any(
                any(arg == pref.rstrip("/") or arg.startswith(pref) for pref in archived_prefixes)
                for arg in cmd_paths
            ):
                problems.append(
                    f"{slug}: archived_verify_commands entry lacks a matching archived_in_tag declaration: {command}"
                )
    registered_tools = {
        value
        for study in studies
        if isinstance(study.get("tools_paths"), list)
        for value in study.get("tools_paths")
        if isinstance(value, str)
    }
    disk_tools = sorted(
        p.relative_to(ROOT).as_posix() for p in (ROOT / "studies").glob("*/tools") if p.is_dir()
    )
    for rel in disk_tools:
        if rel not in registered_tools:
            slug = PurePosixPath(rel).parts[1]
            problems.append(f"{slug}: unregistered tools directory on disk: {rel}")
    return problems


def native_registry_problems(studies, workspaces, catalog, lock):
    """Cross-check Lake targets, study commands, audit modules and the entry lock."""
    root = ROOT / "lean/FormalChemResearch"
    expected = {"upstream-audit": "FormalChemResearch.UpstreamAudit",
                "common": "FormalChemResearch.Common.Audit"}
    mains = set()
    verifiers = {row["manuscript_slug"]: row for row in workspaces["rooted_verifiers"]}
    if len(verifiers) != len(workspaces["rooted_verifiers"]) or set(verifiers) != {s["slug"] for s in studies}:
        yield "expected one rooted verifier per study"
    for study in studies:
        slug = study["slug"]
        main = study.get("lean_root", "")
        if not re.fullmatch(r"FormalChemResearch\.[A-Za-z0-9_]+\.Main", main):
            yield f"{slug}: invalid lean_root {main!r}"
            continue
        base = main.removesuffix(".Main")
        path = "lean/" + base.replace(".", "/")
        audit = base + ".Audit"
        expected[slug] = audit
        mains.add(path + "/Main.lean")
        cmd = f"lake build {main} {audit}"
        if study.get("lean_targets") != [path] or study.get("audit_module") != audit:
            yield f"{slug}: inconsistent Lean targets"
        commands = study.get("verify_commands", [])
        if (study.get("verify_cmd") != cmd or study.get("workspace_verify_cmd") != cmd
                or commands[:1] != [cmd]):
            yield f"{slug}: expected {cmd}"
        verifier = verifiers.get(slug, {})
        if verifier.get("path") != path or verifier.get("commands") != commands:
            yield f"{slug}: workspace verifier mismatch"
    disk = {p.relative_to(ROOT).as_posix() for p in root.glob("*/Main.lean") if p.parent.name != "Common"}
    if len(mains) != len(studies) or mains != disk or mains != set(lock):
        yield "study Main modules, source directories and entry-point lock disagree"
    entries = catalog["entries"]
    if len(entries) != len(expected) or {e["id"]: e["audit_module"] for e in entries} != expected:
        yield "audit catalog must cover UpstreamAudit, Common and every study"
    for entry in entries:
        path = "lean/" + entry["audit_module"].replace(".", "/") + ".lean"
        if entry.get("path") != path or entry.get("axioms") != "standard_only":
            yield f"{entry['id']}: incorrect audit path or profile"
    imports = re.findall(r"^public import (\S+)", root.with_suffix(".lean").read_text(), re.M)
    required = ["FormalChemResearch.UpstreamAudit", "FormalChemResearch.Common.Main"]
    required.extend(sorted(s.get("lean_root", "") for s in studies))
    if imports != required:
        yield "root public imports disagree with the study registry"


def v3_paper_problems(studies):
    problems = []
    template = ROOT / "templates" / "formalchem-paper.sty"
    template_bytes = template.read_bytes() if template.is_file() else None
    if template_bytes is None:
        problems.append("templates/formalchem-paper.sty missing")
    pdfinfo = shutil.which("pdfinfo")
    if pdfinfo is None:
        problems.append("pdfinfo not found in PATH (install poppler-utils)")
    for study in studies:
        slug = study["slug"]
        if "paper_pages" not in study:
            problems.append(f"{slug}: missing paper_pages in registry/studies.json")
        paper = ROOT / "studies" / slug / "paper"
        sty = paper / "formalchem-paper.sty"
        if not sty.is_file():
            problems.append(f"{slug}: missing paper/formalchem-paper.sty")
        elif template_bytes is not None and sty.read_bytes() != template_bytes:
            problems.append(f"{slug}: paper/formalchem-paper.sty differs from templates/formalchem-paper.sty")
        pdf = paper / "main.pdf"
        if not pdf.is_file():
            problems.append(f"{slug}: missing paper/main.pdf")
            continue
        if pdfinfo is None:
            continue
        proc = subprocess.run([pdfinfo, str(pdf)], capture_output=True, text=True)
        if proc.returncode != 0:
            problems.append(f"{slug}: pdfinfo failed on paper/main.pdf: {proc.stderr.strip()[:120]}")
            continue
        meta = {}
        for line in proc.stdout.splitlines():
            key, sep, value = line.partition(":")
            if sep and key.strip() in ("Title", "Author"):
                meta[key.strip()] = value.strip()
        if not meta.get("Title"):
            problems.append(f"{slug}: paper/main.pdf has empty PDF Title metadata")
        if "FormalChem Collaboration" not in meta.get("Author", ""):
            problems.append(f"{slug}: paper/main.pdf Author lacks 'FormalChem Collaboration'")
        if "paper_pages" in study:
            page_line = next((ln for ln in proc.stdout.splitlines() if ln.startswith("Pages:")), "")
            actual_pages = page_line.partition(":")[2].strip()
            if actual_pages != str(study["paper_pages"]):
                problems.append(
                    f"{slug}: paper_pages={study['paper_pages']} disagrees with pdfinfo ({actual_pages or 'unknown'})"
                )
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-axioms", action="store_true")
    parser.add_argument("--skip-links", action="store_true")
    parser.add_argument("--require-v3-papers", action="store_true",
                        help="deprecated compatibility no-op; the 19 v3 paper style copies "
                             "and PDF metadata are checked by default")
    parser.add_argument("--skip-v3-papers", action="store_true",
                        help="skip the 19 v3 paper style copies and PDF metadata checks "
                             "(debugging only)")
    args = parser.parse_args()
    errors = []

    def check(label, problems):
        issues = sorted(set(problems))
        print(f"{label}: {len(issues)} errors", flush=True)
        errors.extend(f"{label}: {issue}" for issue in issues)

    lock = json.loads((ROOT / "registry/statement_hashes.json").read_text())
    if len(lock) != 19:
        errors.append(f"expected 19 locked entry points, found {len(lock)}")
    if subprocess.call([sys.executable, "-B", "scripts/check_statement_hashes.py"], cwd=ROOT):
        errors.append("entry-point lock verification failed")

    catalog = yaml.safe_load((ROOT / "registry/formalization.yaml").read_text())
    workspaces = json.loads((ROOT / "registry/workspaces.json").read_text())
    studies_doc = json.loads((ROOT / "registry/studies.json").read_text())
    studies = studies_doc["studies"]
    paths = registry_paths([catalog, workspaces])
    check("registry paths", (str(p) for p in paths if not isinstance(p, str) or not p
                             or not (ROOT / p).resolve().is_relative_to(ROOT) or not (ROOT / p).exists()))
    archive_issues = list(unknown_archive_statuses([workspaces, studies_doc]))
    for entry in archive_entries([workspaces, studies_doc]):
        archive_issues.extend(archive_problems(entry))
    check("archived paths", archive_issues)
    check("study registry", study_registry_problems(studies))
    check("native modules", native_registry_problems(studies, workspaces, catalog, lock))
    check("case collisions", collisions())
    check("tracked cache files", tracked_cache_files())
    if not args.skip_links:
        check("broken relative links", broken_links())
    if not args.skip_v3_papers:
        check("v3 papers", v3_paper_problems(studies))

    study_dirs = sorted(p for p in (ROOT / "studies").iterdir() if p.is_dir())
    papers = [p for p in study_dirs if (p / "paper").is_dir()]
    pdfs = [p for p in papers if (p / "paper" / "main.pdf").is_file()]
    en_readmes = [p for p in study_dirs if (p / "README.md").is_file()]
    zh_readmes = [p for p in study_dirs if (p / "README.zh-CN.md").is_file()]
    print(f"studies: {len(study_dirs)} directories, {len(pdfs)}/19 PDFs, "
          f"{len(en_readmes)}/19 English READMEs, {len(zh_readmes)}/19 Chinese READMEs", flush=True)
    if len(study_dirs) != 19 or len(pdfs) != 19 or len(en_readmes) != 19 or len(zh_readmes) != 19:
        errors.append(f"expected 19 study directories each with paper/main.pdf, README.md and README.zh-CN.md; "
                      f"found {len(study_dirs)} directories, {len(pdfs)} PDFs, "
                      f"{len(en_readmes)} English READMEs, {len(zh_readmes)} Chinese READMEs")
    for old in ("manuscripts", "workspaces", "evidence", "tools"):
        if (ROOT / old).exists():
            errors.append(f"legacy top-level directory still present: {old}/")
    check("TeX intermediates", (str(p.relative_to(ROOT)) for paper in papers for p in (paper / "paper").rglob("*")
                                if p.is_file() and p.name.endswith(TEX_SUFFIXES)))

    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    src_dirs = [config.get("srcDir", ".")]
    src_dirs.extend(lib.get("srcDir", ".") for lib in config["lean_lib"])
    check("Lake srcDir", (p for p in src_dirs if not (ROOT / p).is_dir()))
    if not args.skip_axioms and subprocess.call(["scripts/verify_axioms.sh", "--all-registered"], cwd=ROOT):
        errors.append("registered axiom audit failed")
    for error in errors:
        print(error, file=sys.stderr)
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())
