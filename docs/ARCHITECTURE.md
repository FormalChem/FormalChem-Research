# Repository Architecture

**FormalChem-Research** organizes formalized Lean 4 sources, self-contained research studies, publication templates, machine-readable registries, verification scripts, and documentation into seven top-level directories with explicit build and trust boundaries:

```text
studies/    19 self-contained research studies (paper/, README.md, README.zh-CN.md, evidence/, workspaces/, tools/)
lean/       Root-namespaced Lean 4 libraries (Papers, ComparatorChallenges, Conjectures)
templates/  v3.0 publication standard: formalchem-paper.sty, formalchem_figstyle.py, README.md
docs/       Reader and contributor documentation
registry/   Machine-readable catalogs and statement locks
scripts/    Verification, build, and repository-integrity scripts
vendor/     Read-only third-party Lean 4 proof base (Apache-2.0)
```

Toolchain and pinned dependencies (recorded in [`lean-toolchain`](../lean-toolchain) and [`lake-manifest.json`](../lake-manifest.json)):

- **Lean**: `v4.36.0` (`leanprover/lean4:v4.36.0`)
- **Mathlib**: `v4.36.0` (`fc4f59e5`)
- **chemlib**: `v0.20.0` (`ac0b7dfe`, [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib))

---

## Directory Layout

| Layer | Path | Role | Footprint |
|---|---|---|---|
| **1. Research studies** | [`studies/`](../studies/) | One directory per study: compiled paper (`paper/`, with a byte-identical `formalchem-paper.sty` copy), English landing page (`README.md`), Chinese guide (`README.zh-CN.md`), and — where present — `workspaces/`, `evidence/`, and study-scoped `tools/`. Indexed by [`registry/studies.json`](../registry/studies.json). | 19 studies, 19 PDFs (643 pages), 748 tracked files / 42.9 MB (Git tracked blob size); 154 `.lean` files in bundled workspaces and 4 `.lean` files in evidence (158 total). |
| **2. Root Lean sources** | [`lean/`](../lean/) | Root-namespaced Lean 4 libraries (`Papers.*`, `ComparatorChallenges.*`, `Conjectures.*`), built through [`lakefile.toml`](../lakefile.toml) (`srcDir = "lean"`). | 2,452 `.lean` files: `Papers` (66), `ComparatorChallenges` (8), `Conjectures` (2,378). |
| **3. Publication templates** | [`templates/`](../templates/) | Single source of truth for the v3.0 paper style and figure palette: [`formalchem-paper.sty`](../templates/formalchem-paper.sty), [`formalchem_figstyle.py`](../templates/formalchem_figstyle.py), and the operator manual [`README.md`](../templates/README.md). Each `studies/<slug>/paper/` carries a byte-identical copy of the `.sty`. | 3 files. |
| **4. Documentation** | [`docs/`](../docs/) | Getting-started guide, unified catalog, architecture, and reproducibility guide. | [`GETTING_STARTED.md`](GETTING_STARTED.md), [`CATALOG.md`](CATALOG.md), [`ARCHITECTURE.md`](ARCHITECTURE.md), [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md). |
| **5. Registries** | [`registry/`](../registry/) | Authoritative catalogs and cryptographic statement locks consumed by the verification scripts. | 4 files: [`studies.json`](../registry/studies.json), [`workspaces.json`](../registry/workspaces.json), [`formalization.yaml`](../registry/formalization.yaml), [`statement_hashes.json`](../registry/statement_hashes.json). |
| **6. Scripts** | [`scripts/`](../scripts/) | Study verification, repository integrity, statement-lock, axiom-audit, and build scripts. | 6 scripts: [`verify.py`](../scripts/verify.py), [`check_repo.py`](../scripts/check_repo.py), [`check_statement_hashes.py`](../scripts/check_statement_hashes.py), [`verify_axioms.sh`](../scripts/verify_axioms.sh), [`build_all.sh`](../scripts/build_all.sh), [`build_queue.sh`](../scripts/build_queue.sh). |
| **7. Vendored code** | [`vendor/`](../vendor/) | Read-only third-party Lean 4 proof base retaining upstream Apache-2.0 licensing and attribution. | [`vendor/openai-math-persistence/`](../vendor/openai-math-persistence/) (71 `.lean` modules compiled as `GACPersistence`). |

In total the repository tracks **3,358 files**, of which **2,610 are in-house `.lean` files** (2,452 under `lean/` and 158 under `studies/`), plus **71 vendored `.lean` modules** (**2,681 `.lean` files** and **2,523 root Lake modules**). Relative to `v3.0-pre-overhaul-archive` (`cf85a86c`), tracked files fell from 11,628 to 3,358 (`-71.1%`) and `studies/` from 9,900 files / 442.7 MB to 748 files / 42.9 MB by Git tracked blob byte count (`1 MB = 10^6 bytes`; `-92.4%` files, `-90.3%` volume).

---

## Why `lean/` Uses `srcDir = "lean"`

In [`lakefile.toml`](../lakefile.toml), the three in-house libraries `Papers`, `Conjectures`, and `ComparatorChallenges` each declare `srcDir = "lean"`, while `GACPersistence` declares `srcDir = "vendor/openai-math-persistence/lean"`. This design preserves three invariants:

1. **Case-insensitive filesystem safety.** Lean sources live only under `lean/`, while papers live under `studies/<slug>/paper/`. No directory names collide on case-insensitive filesystems, enforced by `scripts/check_repo.py` (`case collisions: 0 errors`).
2. **Zero disruption to Lean module names and imports.** Lake resolves module names relative to each library's `srcDir`, so every `Papers.*`, `Conjectures.*`, and `ComparatorChallenges.*` import is unchanged.
3. **Byte-identical preservation of all 19 statement-locked files.** Every audited statement file pinned in [`registry/statement_hashes.json`](../registry/statement_hashes.json) retains its exact SHA-256 digest; `scripts/check_statement_hashes.py` reports `19/19 statement hashes matched`.

---

## Key Architectural Boundaries

### 1. Root Lake Libraries vs. Standalone Workspaces

- **Root Lake libraries (`lakefile.toml`, 2,523 modules):**
  - `GACPersistence` (`vendor/openai-math-persistence/lean`, 71 modules)
  - `Papers` (`lean/Papers`, 66 modules across 8 paper suites)
  - `ComparatorChallenges` (`lean/ComparatorChallenges`, 8 minimal-import challenge files)
  - `Conjectures` (`lean/Conjectures`, 2,378 modules under the `Conjectures.*` namespaces)
  - `defaultTargets = []`, so a bare `lake build` is a no-op; build a specific module or run `bash scripts/build_all.sh`.
  - Project-wide `autoImplicit = false`, `relaxedAutoImplicit = false`, and `platformIndependent = true`.
  - The default integrity and CI path (`scripts/check_repo.py --skip-axioms`) validates the v3 paper standard: all 19 `paper/formalchem-paper.sty` copies must match `templates/formalchem-paper.sty` byte-for-byte and all 19 `paper/main.pdf` files must have non-empty `Title` and a `FormalChem Collaboration` `Author` in `pdfinfo` metadata. `--require-v3-papers` is a compatibility no-op; `--skip-v3-papers` is for debugging only.

- **Standalone workspaces (`studies/<slug>/workspaces/`, 154 `.lean` files in tree):**
  - These developments declare unprefixed module tops and compile with isolated `LEAN_PATH`s. They are bundled with the studies they belong to and cataloged in [`registry/workspaces.json`](../registry/workspaces.json):
    - `studies/morse8-global-optimality/workspaces/Morse8Lean/`: 83 hand-written core modules and the `verify.py` shard generator.
    - `studies/perdew-sun-exact-exchange/workspaces/`: `SchurPSD/lean/` (48 modules), `Stage8N2Sharp/` (19 audited modules; exact $C_2 = C_1$), and `Stage7CClosure/TraceClass.lean` (1 module; the full 5,237-module closure is archived under tag `v2.0-pre-cleanup-archive`). `Stage8Universal/` ($D=128$ via `verify.py`, 204 Stage 8 modules; $D=512$ via `verify_d512.py`, 3,585-module closure with 248,610 audited declarations) is archived in `v3.0-pre-overhaul-archive` (3,768 files; pointer `Stage8Universal.ARCHIVE.md`); its verification records `Verification.txt` and `Verification.D512.txt` remain in `studies/perdew-sun-exact-exchange/evidence/Stage8Universal/`.
    - `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` (5,100-module all-$n$ development and `verify.py`) is archived in `v3.0-pre-overhaul-archive` (5,101 files; pointer `Phase7D3M5AllN.ARCHIVE.md`); root-Lake companion modules in `lean/Conjectures/RefinedBMV/` remain in tree.
  - `studies/morse8-global-optimality/evidence/morse8_data/orbits/` (385 files, 286 MB) is likewise archived in `v3.0-pre-overhaul-archive` (pointer `orbits.ARCHIVE.md`); the core coefficient JSON files and Lean sources remain in tree.
  - Superseded version-1 workspace layouts, exploratory stages, and design directories are preserved only in the immutable tag `v2.0-pre-cleanup-archive` (see below).

### 2. Studies: Papers, Guides, Evidence, and Workspaces

- Each `studies/<slug>/` directory is self-contained:
  - `paper/` — a self-contained LaTeX source bundle (`main.tex`, bibliography, figure/data sources, and a byte-identical `formalchem-paper.sty` copy) and a compiled `main.pdf`; free of TeX build intermediates. All 19 papers follow the v3.0 standard in [`templates/README.md`](../templates/README.md): unified style, `\fcPaperMeta` metadata, `formalchem_figstyle.py` vector figures, layer-B mathematical proofs in the body for papers that previously mixed Lean into proofs, and declaration-to-theorem mapping tables in the back matter.
  - `README.md` — a short English landing page; `README.zh-CN.md` — a Chinese deep-dive guide.
  - `evidence/` — verification artifacts, certificate manifests, replay scripts, audit logs, and derivation notes.
  - `workspaces/` — standalone Lean developments, where the study has them.
  - `tools/` — study-scoped Python tooling in 3 studies: `electrocatalysis-limits` (including the absorbed `dynamic_electrocatalysis` and `mechanism_falsify` tools), `fancher-horowitz-tur`, and `mlip-mechanism-faithfulness`; there is no top-level `tools/` directory.
- Superseded drafts, exploratory probes, and earlier proof stages are preserved in the immutable tag `v2.0-pre-cleanup-archive`, never in the live tree; cite the compiled papers under `studies/*/paper/`.

### 3. Statement Locks, Registries, and Immutable Archive Tags

- **Study catalog ([`registry/studies.json`](../registry/studies.json)):** all 19 studies with `slug`, `title`, official `chemlib` `domain`, `tier`, `verification_level`, `paper_pdf`, `paper_pages`, `zh_guide`, `tools_paths` (where present), `lean_targets`, and `workspace_verify_cmd`. Drives [`scripts/verify.py`](../scripts/verify.py) and is validated by [`scripts/check_repo.py`](../scripts/check_repo.py).
- **Formalization catalog ([`registry/formalization.yaml`](../registry/formalization.yaml)):** 31 entries (8 `paper`, 15 `conjecture`, 8 `comparator`), recording domain, status (`proved` or `statement_audited`), axiom profile, and exact declaration lists (1,118 `verified_declarations` across 108 module groups in 23 `proved` entries; 18 `audited_declarations` across 8 module groups in 8 `statement_audited` entries).
- **Workspace & verifier catalog ([`registry/workspaces.json`](../registry/workspaces.json)):** the 4 root Lake libraries, 4 standalone workspaces, 4 rooted verifiers (`Morse8Lean`, `Stage9Unconditional67`, `LJCrystallization`, `CoupledCluster`), and 3 external certificate archives (`morse3d`, `lj2d`, `lj8`).
- **Statement lock ([`registry/statement_hashes.json`](../registry/statement_hashes.json)):** SHA-256 digests for 19 audited statement files (8 `ComparatorChallenges`, 3 `Conjectures`, 8 `Papers`), checked by `scripts/check_statement_hashes.py`.
- **Immutable archive tags:**
  - `v1.0-chemlib-v0.5.0-archive` — historical snapshot predating `chemlib@v0.9.0`.
  - `v2.0-pre-cleanup-archive` — complete pre-cleanup snapshot retaining historical exploratory workspaces, earlier proof stages, `paper_archive/` drafts, and the frozen audit archive; recover any path with `git checkout v2.0-pre-cleanup-archive -- <path>`.
  - `v3.0-pre-overhaul-archive` (`cf85a86c`) — pre-slim-down v3.0 tree retaining three heavy non-root directories that are archived losslessly with sibling `.ARCHIVE.md` pointers: `studies/morse8-global-optimality/evidence/morse8_data/orbits/` (385 files), `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/` (3,768 files), and `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` (5,101 files). Restore one with `git checkout v3.0-pre-overhaul-archive -- <path> && git restore --staged <path>`; `scripts/check_repo.py` and `scripts/verify.py` reject partial restores.
  - `v3.1-pre-consolidation-archive` (`e5212f93`) — complete pre-consolidation snapshot of all 26 individual studies, including the 7 study directories absorbed by the 5 unified flagship monographs; recover any directory with `git checkout v3.1-pre-consolidation-archive -- studies/<slug>`.

---

## Continuous Integration

- **CI ([`.github/workflows/ci.yml`](../.github/workflows/ci.yml)):** runs on every push to `main` and every pull request targeting `main` (Python 3.12 with `pyyaml` and `poppler-utils`). It runs `scripts/check_statement_hashes.py`, `scripts/check_repo.py --skip-axioms`, and `scripts/verify.py --list`, validating the 19 statement-lock digests, registry paths, the 19 study directories (PDFs, English and Chinese READMEs), the default-on v3 paper checks (19/19 byte-identical `formalchem-paper.sty` copies and 19/19 `Title`/`Author` PDF metadata), zero broken relative links, zero case collisions, zero TeX intermediates, and the Lake `srcDir` entries. The live axiom audit (`scripts/verify_axioms.sh --all-registered`) remains a separate local step.
- **Public portal ([`formalchem.github.io`](https://formalchem.github.io/)):** a separate companion research archive publishing the catalog entries and open-conjecture list.

---

## Related Guides

- Five-minute quickstart: [`docs/GETTING_STARTED.md`](GETTING_STARTED.md)
- Unified catalog grouped by `chemlib` domain: [`docs/CATALOG.md`](CATALOG.md)
- Step-by-step build, axiom audit, workspace replay, and external-archive commands: [`docs/REPRODUCIBILITY.md`](REPRODUCIBILITY.md)
- Repository overview: [`README.md`](../README.md) · [`README.zh-CN.md`](../README.zh-CN.md)
