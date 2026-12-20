#!/usr/bin/env python3
"""Check the tracked layout, registries, studies and live Lean declarations."""
import argparse
from html import unescape
import json
from pathlib import Path
import re
import shlex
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
    "lean/Conjectures/README*.md",
    "lean/Conjectures/*/README*.md",
    "lean/Conjectures/*/DERIVATION.md",
    "lean/Papers/*/README*.md",
    "lean/ComparatorChallenges/README*.md",
)
FROZEN_DOCS = {"docs/AUDIT_ARCHIVE.md"}
TEX_SUFFIXES = (".aux", ".bbl", ".blg", ".log", ".fls", ".fdb_latexmk", ".out", ".toc",
                ".synctex.gz", ".lof", ".lot", ".bcf", ".run.xml", ".nav", ".snm", ".vrb")
PATH_PREFIXES = ("lean/", "studies/", "docs/", "scripts/")


def registry_paths(node):
    if isinstance(node, dict):
        for key, value in node.items():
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
            if str(doc.relative_to(ROOT)) in FROZEN_DOCS:
                continue
            for target in link_targets(doc.read_text(encoding="utf-8")):
                url = urlsplit(target)
                if url.scheme or url.netloc or not url.path or url.path.startswith("/"):
                    continue
                path = doc.parent / unquote(url.path)
                # git mv can leave empty parent directories in the current checkout.
                if not path.exists() or (path.is_dir() and not any(p.is_file() for p in path.rglob("*"))):
                    yield f"{doc.relative_to(ROOT)} -> {target}"


def study_registry_problems(studies):
    problems = []
    if len(studies) != 21:
        problems.append(f"expected 21 studies in registry/studies.json, found {len(studies)}")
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
        for target in study.get("lean_targets", []):
            if not (ROOT / target).exists():
                problems.append(f"{slug}: lean_target missing: {target}")
        commands = study.get("verify_commands") or [study.get("workspace_verify_cmd", "")]
        for command in commands:
            for arg in command_paths(command):
                if not (ROOT / arg).exists():
                    problems.append(f"{slug}: verify command path missing: {arg}")
    return problems


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-axioms", action="store_true")
    parser.add_argument("--skip-links", action="store_true")
    args = parser.parse_args()
    errors = []

    def check(label, problems):
        issues = sorted(set(problems))
        print(f"{label}: {len(issues)} errors", flush=True)
        errors.extend(f"{label}: {issue}" for issue in issues)

    lock = json.loads((ROOT / "registry/statement_hashes.json").read_text())
    if len(lock) != 19:
        errors.append(f"expected 19 locked statements, found {len(lock)}")
    if subprocess.call([sys.executable, "-B", "scripts/check_statement_hashes.py"], cwd=ROOT):
        errors.append("statement lock verification failed")

    catalog = yaml.safe_load((ROOT / "registry/formalization.yaml").read_text())
    workspaces = json.loads((ROOT / "registry/workspaces.json").read_text())
    studies_doc = json.loads((ROOT / "registry/studies.json").read_text())
    studies = studies_doc["studies"]
    paths = registry_paths([catalog, workspaces])
    check("registry paths", (str(p) for p in paths if not isinstance(p, str) or not p
                             or not (ROOT / p).resolve().is_relative_to(ROOT) or not (ROOT / p).exists()))
    check("study registry", study_registry_problems(studies))
    check("case collisions", collisions())
    if not args.skip_links:
        check("broken relative links", broken_links())

    study_dirs = sorted(p for p in (ROOT / "studies").iterdir() if p.is_dir())
    papers = [p for p in study_dirs if (p / "paper").is_dir()]
    pdfs = [p for p in papers if (p / "paper" / "main.pdf").is_file()]
    en_readmes = [p for p in study_dirs if (p / "README.md").is_file()]
    zh_readmes = [p for p in study_dirs if (p / "README.zh-CN.md").is_file()]
    print(f"studies: {len(study_dirs)} directories, {len(pdfs)}/21 PDFs, "
          f"{len(en_readmes)}/21 English READMEs, {len(zh_readmes)}/21 Chinese READMEs", flush=True)
    if len(study_dirs) != 21 or len(pdfs) != 21 or len(en_readmes) != 21 or len(zh_readmes) != 21:
        errors.append(f"expected 21 study directories each with paper/main.pdf, README.md and README.zh-CN.md; "
                      f"found {len(study_dirs)} directories, {len(pdfs)} PDFs, "
                      f"{len(en_readmes)} English READMEs, {len(zh_readmes)} Chinese READMEs")
    for old in ("manuscripts", "workspaces", "evidence"):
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
