# Repository Architecture

**FormalChem-Research** v4.0.0 organizes formalized Lean 4 sources, self-contained research studies, publication templates, machine-readable registries, verification scripts, and documentation into six top-level directories with explicit build and trust boundaries:

```text
studies/    19 self-contained research studies (paper/, README.md, README.zh-CN.md, evidence/, tools/)
lean/       Single root Lake library FormalChemResearch (srcDir = "lean")
templates/  v3.0 publication standard: formalchem-paper.sty, formalchem_figstyle.py, README.md
docs/       Reader and contributor documentation
registry/   Machine-readable catalogs and entry-point locks (schema v2)
scripts/    Verification, build, cache-linking, and repository-integrity scripts
```

Toolchain and pinned dependencies (recorded in [`lean-toolchain`](../lean-toolchain) and [`lake-manifest.json`](../lake-manifest.json)):

- **Lean**: `v4.36.0` (`leanprover/lean4:v4.36.0`)
- **Mathlib**: `v4.36.0` (`fc4f59e5`)
- **chemlib**: `v0.29.0` (`cffec9b3`, [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib))
- **FormalChem**: `v0.6.3` (`f8c2089a`, [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem))

---

## Directory Layout

| Layer | Path | Role | Footprint |
|---|---|---|---|
| **1. Research studies** | [`studies/`](../studies/) | One directory per study: compiled paper (`paper/`, with a byte-identical `formalchem-paper.sty` copy), English landing page (`README.md`), Chinese guide (`README.zh-CN.md`), and — where present — `evidence/` and study-scoped `tools/`. Indexed by [`registry/studies.json`](../registry/studies.json). | 19 studies, 19 PDFs (643 pages), 566 tracked files / 39.5 MB (Git tracked blob size). |
| **2. Root Lean library** | [`lean/`](../lean/) | Single root Lake library `FormalChemResearch`, built through [`lakefile.toml`](../lakefile.toml) (`srcDir = "lean"`, `roots = ["FormalChemResearch"]`, `globs = ["FormalChemResearch.*"]`). | 6,823 modules / 931,552 lines: root aggregator [`FormalChemResearch.lean`](../lean/FormalChemResearch.lean) (1 module, 23 lines), [`UpstreamAudit.lean`](../lean/FormalChemResearch/UpstreamAudit.lean) (1 module, 29 lines, 14 audit directives), [`Common/`](../lean/FormalChemResearch/Common/) (19 modules, 4,351 lines, 307 theorems, 69 audit directives), and 19 study trees (6,802 modules). |
| **3. Publication templates** | [`templates/`](../templates/) | Single source of truth for the v3.0 paper style and figure palette: [`formalchem-paper.sty`](../templates/formalchem-paper.sty), [`formalchem_figstyle.py`](../templates/formalchem_figstyle.py), and the operator manual [`README.md`](../templates/README.md). Each `studies/<slug>/paper/` carries a byte-identical copy of the `.sty`. | 3 files. |
| **4. Documentation** | [`docs/`](../docs/) | Getting-started guide, unified catalog, architecture, and reproducibility guide. | [`GETTING_STARTED.md`](GETTING_STARTED.md), [`CATALOG.md`](CATALOG.md), [`ARCHITECTURE.md`](ARCHITECTURE.md), [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md). |
| **5. Registries** | [`registry/`](../registry/) | Authoritative catalogs and cryptographic entry-point locks consumed by the verification scripts. | 4 files, schema v2: [`studies.json`](../registry/studies.json), [`workspaces.json`](../registry/workspaces.json), [`formalization.yaml`](../registry/formalization.yaml), [`statement_hashes.json`](../registry/statement_hashes.json). |
| **6. Scripts** | [`scripts/`](../scripts/) | Study verification, repository integrity, entry-point-lock, axiom-audit, build, and cache-linking scripts. | 7 scripts: [`verify.py`](../scripts/verify.py), [`check_repo.py`](../scripts/check_repo.py), [`check_statement_hashes.py`](../scripts/check_statement_hashes.py), [`verify_axioms.sh`](../scripts/verify_axioms.sh), [`build_all.sh`](../scripts/build_all.sh), [`build_queue.sh`](../scripts/build_queue.sh), [`v4_link_cache.sh`](../scripts/v4_link_cache.sh). |

In total the repository tracks **7,438 files** (Git tracked blob size 211.2 MB), including **6,827 `.lean` files**: **6,823** under `lean/` (the complete root Lake library) and **4** generator sources under `studies/morse8-global-optimality/evidence/m8_engine/Lean/`. There is no `vendor/` directory: all proof code lives under `FormalChemResearch.*`, with `chemlib` and `FormalChem` consumed as pinned Lake dependencies.

---

## Why `lean/` Uses `srcDir = "lean"`

In [`lakefile.toml`](../lakefile.toml), the single in-house library `FormalChemResearch` declares `srcDir = "lean"`. This design preserves three invariants:

1. **Case-insensitive filesystem safety.** Lean sources live only under `lean/`, while papers live under `studies/<slug>/paper/`. No directory names collide on case-insensitive filesystems, enforced by `scripts/check_repo.py` (`case collisions: 0 errors`).
2. **Zero disruption to Lean module names and imports.** Lake resolves module names relative to the library's `srcDir`, so every `FormalChemResearch.*` import is unchanged, and [`FormalChemResearch.lean`](../lean/FormalChemResearch.lean) re-exports every study `Main` module together with `UpstreamAudit` and `Common.Main`.
3. **Byte-identical preservation of all 19 entry points.** Every `Main.lean` pinned in [`registry/statement_hashes.json`](../registry/statement_hashes.json) retains its exact SHA-256 digest; `scripts/check_statement_hashes.py` reports `19/19 entry-point hashes matched`.

---

## Key Architectural Boundaries

### 1. Single Root Lake Library vs. Legacy Standalone Workspaces

- **Root Lake library (`lakefile.toml`, 6,823 modules):**
  - `FormalChemResearch` (`srcDir = "lean"`, `roots = ["FormalChemResearch"]`, `globs = ["FormalChemResearch.*"]`).
  - `defaultTargets = ["FormalChemResearch"]`, so `lake build FormalChemResearch` (and a bare `lake build`) builds the whole library; `bash scripts/build_all.sh` first runs `scripts/verify_axioms.sh --all-registered` and then `lake --wfail -q --no-build build FormalChemResearch`.
  - Project-wide `autoImplicit = false`, `relaxedAutoImplicit = false`, `platformIndependent = true`, and per-library `warningAsError = true` with `weak.linter.unusedVariables = true`.
  - Every study under `lean/FormalChemResearch/<Study>/` provides a `Main.lean` (public entry point) and an `Audit.lean` (`#print axioms` directives); `Common/` provides shared infrastructure including the shared cluster proofs in [`Common/Clusters/`](../lean/FormalChemResearch/Common/Clusters/); `UpstreamAudit.lean` audits the consumed upstream declarations from `chemlib` and `FormalChem`.
  - No `vendor/`, no `allowNonModules`, and no `Conjectures.*` namespace exist in the library. Every module passes header and forbidden-token checks (`0` errors; `0` files over 800 lines; longest file 787 lines).
  - The default integrity and CI path (`scripts/check_repo.py --skip-axioms`) validates the v3 paper standard: all 19 `paper/formalchem-paper.sty` copies must match `templates/formalchem-paper.sty` byte-for-byte and all 19 `paper/main.pdf` files must have non-empty `Title` and a `FormalChem Collaboration` `Author` in `pdfinfo` metadata. `--require-v3-papers` is a compatibility no-op; `--skip-v3-papers` is for debugging only.

- **Legacy v3 workspaces are Git-tag archives, not live paths:**
  - The v3 tree with per-study `workspaces/` directories (including `Morse8Lean/`, `PerdewSunFx` `Stage8Universal/` / `Stage8N2Sharp/` / `SchurPSD/`, `Phase7D3M5AllN/`, and `Pure3DLJ8Replay/`), `lean/Papers/`, `lean/ComparatorChallenges/`, `lean/Conjectures/`, and `vendor/openai-math-persistence/` is preserved losslessly in the immutable tag **`v3.2-legacy-archive`** (`953dd5fb`). Recover any path with `git checkout v3.2-legacy-archive -- <path>`.
  - Three heavy non-root directories remain archived in **`v3.0-pre-overhaul-archive`** (`cf85a86c`) because they are not part of the v4 library: `studies/morse8-global-optimality/evidence/morse8_data/orbits/` (385 files), `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/` (3,768 files; v3 `D=128` / `D=512` verifiers), and `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` (5,101 files). Restore with `git checkout v3.0-pre-overhaul-archive -- <path> && git restore --staged <path>`.
  - The v4 tree retains the JSON coefficient summaries, manifests, replay scripts, and verification records needed for the in-tree verification and external-replay boundaries; see [`docs/REPRODUCIBILITY.md`](REPRODUCIBILITY.md).

### 2. Studies: Papers, Guides, Evidence, and Tools

- Each `studies/<slug>/` directory is self-contained:
  - `paper/` — a self-contained LaTeX source bundle (`main.tex`, bibliography, figure/data sources, and a byte-identical `formalchem-paper.sty` copy) and a compiled `main.pdf`; free of TeX build intermediates. All 19 papers follow the v3.0 standard in [`templates/README.md`](../templates/README.md): unified style, `\fcPaperMeta` metadata, `formalchem_figstyle.py` vector figures, layer-B mathematical proofs in the body, and declaration-to-theorem mapping tables in the back matter.
  - `README.md` — a short English landing page; `README.zh-CN.md` — a Chinese deep-dive guide.
  - `evidence/` — verification artifacts, certificate manifests, replay scripts, audit logs, and derivation notes, where present.
  - `tools/` — study-scoped Python tooling in 3 studies: `electrocatalysis-limits` (including the absorbed `dynamic_electrocatalysis` and `mechanism_falsify` tools), `fancher-horowitz-tur`, and `mlip-mechanism-faithfulness`; there is no top-level `tools/` directory.
- Superseded drafts, exploratory probes, and earlier proof stages are preserved in the immutable tag `v2.0-pre-cleanup-archive`, never in the live tree; cite the compiled papers under `studies/*/paper/`.

### 3. Registries (schema v2) and Immutable Archive Tags

- **Study catalog ([`registry/studies.json`](../registry/studies.json)):** `schema_version: 2`; all 19 studies with `slug`, `title`, official `chemlib` `domain`, `tier`, `verification_level`, `paper_pdf`, `paper_pages`, `zh_guide`, `tools_paths` (where present), `lean_targets`, `lean_root`, `audit_module`, `verify_commands`, and — for `morse8-global-optimality` — `full_replay_commands`, `full_replay_requires_env`, and `archived_paths`. Drives [`scripts/verify.py`](../scripts/verify.py) and is validated by [`scripts/check_repo.py`](../scripts/check_repo.py).
- **Formalization catalog ([`registry/formalization.yaml`](../registry/formalization.yaml)):** `schema_version: 2`, `source_project: FormalChemResearch`; **21 entries** (`upstream-audit`, `common`, and the 19 studies), each recording `id`, `path`, `audit_module`, and `axioms: standard_only`. The 20 audit targets yield 15,141 registered `#print axioms` reports across the library.
- **Workspace and verifier catalog ([`registry/workspaces.json`](../registry/workspaces.json)):** `schema_version: 2`; the single `root_libraries` entry (`FormalChemResearch`), an empty `workspaces` list, 19 `rooted_verifiers` (one per study, each pointing at `lean/FormalChemResearch/<Study>/` with its `lake build` command), and 3 `external_archives` (`morse3d`, `lj2d`, `lj8`).
- **Entry-point lock ([`registry/statement_hashes.json`](../registry/statement_hashes.json)):** SHA-256 digests for the 19 `lean/FormalChemResearch/<Study>/Main.lean` entry points, checked by `scripts/check_statement_hashes.py`.
- **Immutable archive tags:**
  - `v1.0-chemlib-v0.5.0-archive` (`4e203377`) — historical snapshot predating `chemlib@v0.9.0`.
  - `v2.0-pre-cleanup-archive` (`7fd55d6f`) — complete pre-cleanup snapshot retaining historical exploratory workspaces, earlier proof stages, `paper_archive/` drafts, and the frozen audit archive; recover any path with `git checkout v2.0-pre-cleanup-archive -- <path>`.
  - `v3.0-pre-overhaul-archive` (`cf85a86c`) — pre-slim-down v3.0 tree retaining the three archived heavy directories listed above.
  - `v3.1-pre-consolidation-archive` (`e5212f93`) — complete pre-consolidation snapshot of all 26 individual studies, including the 7 study directories absorbed by the 5 unified flagship monographs; recover any directory with `git checkout v3.1-pre-consolidation-archive -- studies/<slug>`.
  - `v3.2-legacy-archive` (`953dd5fb`) — the last v3 tree before the v4 native rewrite, retaining `lean/Papers/`, `lean/ComparatorChallenges/`, `lean/Conjectures/`, `vendor/openai-math-persistence/`, and all per-study `workspaces/` directories.
- **Permanent external archives (Zenodo):** `10.5281/zenodo.25580820` (`morse8` certificates, 10,710,694,065 bytes), `10.5281/zenodo.25583006` (`lj8`), `10.5281/zenodo.25597237` (`lj9`), and `10.5281/zenodo.25580806` (`lj2d` clusters).

---

## Continuous Integration

- **CI ([`.github/workflows/ci.yml`](../.github/workflows/ci.yml)):** runs on every push to `main` and every pull request targeting `main` (Python 3.12 with `pyyaml` and `poppler-utils`). It runs `scripts/check_statement_hashes.py`, `scripts/check_repo.py --skip-axioms`, and `scripts/verify.py --list`, validating the 19 entry-point digests, registry paths, archived paths, the 19 study directories (PDFs, English and Chinese READMEs), the default-on v3 paper checks (19/19 byte-identical `formalchem-paper.sty` copies and 19/19 `Title`/`Author` PDF metadata), zero broken relative links, zero case collisions, zero TeX intermediates, and the Lake `srcDir` entries. The live axiom audit (`scripts/verify_axioms.sh --all-registered`) remains a separate local step.
- **Public portal ([`formalchem.github.io`](https://formalchem.github.io/)):** a separate companion research archive publishing the catalog entries and open-conjecture list.

---

## Related Guides

- Five-minute quickstart: [`docs/GETTING_STARTED.md`](GETTING_STARTED.md)
- Unified catalog grouped by `chemlib` domain: [`docs/CATALOG.md`](CATALOG.md)
- Step-by-step build, axiom audit, replay, and external-archive commands: [`docs/REPRODUCIBILITY.md`](REPRODUCIBILITY.md)
- Repository overview: [`README.md`](../README.md) · [`README.zh-CN.md`](../README.zh-CN.md)
