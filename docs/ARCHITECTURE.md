# Repository Architecture

**FormalChem-Research** organizes formalized Lean 4 sources, self-contained research studies, machine-readable registries, verification scripts, and documentation into six top-level directories with explicit build and trust boundaries:

```text
studies/    21 self-contained research studies (paper/, README.md, README.zh-CN.md, evidence/, workspaces/)
lean/       Root-namespaced Lean 4 libraries (Papers, ComparatorChallenges, Conjectures)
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
| **1. Research studies** | [`studies/`](../studies/) | One directory per study: compiled paper (`paper/`), English landing page (`README.md`), Chinese guide (`README.zh-CN.md`), and — where present — `workspaces/` and `evidence/`. Indexed by [`registry/studies.json`](../registry/studies.json). | 21 studies, 21 PDFs (444 pages), 9,010 `.lean` files in bundled workspaces and 4 `.lean` files in evidence (9,014 total). |
| **2. Root Lean sources** | [`lean/`](../lean/) | Root-namespaced Lean 4 libraries (`Papers.*`, `ComparatorChallenges.*`, `Conjectures.*`), built through [`lakefile.toml`](../lakefile.toml) (`srcDir = "lean"`). | 1,503 `.lean` files: `Papers` (66), `ComparatorChallenges` (8), `Conjectures` (1,429). |
| **3. Documentation** | [`docs/`](../docs/) | Getting-started guide, unified catalog, architecture, and reproducibility guide. | [`GETTING_STARTED.md`](GETTING_STARTED.md), [`CATALOG.md`](CATALOG.md), [`ARCHITECTURE.md`](ARCHITECTURE.md), [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md). |
| **4. Registries** | [`registry/`](../registry/) | Authoritative catalogs and cryptographic statement locks consumed by the verification scripts. | 4 files: [`studies.json`](../registry/studies.json), [`workspaces.json`](../registry/workspaces.json), [`formalization.yaml`](../registry/formalization.yaml), [`statement_hashes.json`](../registry/statement_hashes.json). |
| **5. Scripts** | [`scripts/`](../scripts/) | Study verification, repository integrity, statement-lock, axiom-audit, and build scripts. | 6 scripts: [`verify.py`](../scripts/verify.py), [`check_repo.py`](../scripts/check_repo.py), [`check_statement_hashes.py`](../scripts/check_statement_hashes.py), [`verify_axioms.sh`](../scripts/verify_axioms.sh), [`build_all.sh`](../scripts/build_all.sh), [`build_queue.sh`](../scripts/build_queue.sh). |
| **6. Vendored code** | [`vendor/`](../vendor/) | Read-only third-party Lean 4 proof base retaining upstream Apache-2.0 licensing and attribution. | [`vendor/openai-math-persistence/`](../vendor/openai-math-persistence/) (71 `.lean` modules compiled as `GACPersistence`). |

In total the repository tracks **10,517 in-house Lean 4 files** (1,503 under `lean/` and 9,014 under `studies/`), plus **71 vendored modules** (**1,574 root Lake modules**).

---

## Why `lean/` Uses `srcDir = "lean"`

In [`lakefile.toml`](../lakefile.toml), the three in-house libraries `Papers`, `Conjectures`, and `ComparatorChallenges` each declare `srcDir = "lean"`, while `GACPersistence` declares `srcDir = "vendor/openai-math-persistence/lean"`. This design preserves three invariants:

1. **Case-insensitive filesystem safety.** Lean sources live only under `lean/`, while papers live under `studies/<slug>/paper/`. No directory names collide on case-insensitive filesystems, enforced by `scripts/check_repo.py` (`case collisions: 0 errors`).
2. **Zero disruption to Lean module names and imports.** Lake resolves module names relative to each library's `srcDir`, so every `Papers.*`, `Conjectures.*`, and `ComparatorChallenges.*` import is unchanged.
3. **Byte-identical preservation of all 19 statement-locked files.** Every audited statement file pinned in [`registry/statement_hashes.json`](../registry/statement_hashes.json) retains its exact SHA-256 digest; `scripts/check_statement_hashes.py` reports `19/19 statement hashes matched`.

---

## Key Architectural Boundaries

### 1. Root Lake Libraries vs. Standalone Workspaces

- **Root Lake libraries (`lakefile.toml`, 1,574 modules):**
  - `GACPersistence` (`vendor/openai-math-persistence/lean`, 71 modules)
  - `Papers` (`lean/Papers`, 66 modules across 8 paper suites)
  - `ComparatorChallenges` (`lean/ComparatorChallenges`, 8 minimal-import challenge files)
  - `Conjectures` (`lean/Conjectures`, 1,429 modules under the `Conjectures.*` namespaces)
  - `defaultTargets = []`, so a bare `lake build` is a no-op; build a specific module or run `bash scripts/build_all.sh`.
  - Project-wide `autoImplicit = false`, `relaxedAutoImplicit = false`, and `platformIndependent = true`.

- **Standalone workspaces (`studies/<slug>/workspaces/`, 9,010 `.lean` files):**
  - These developments declare unprefixed module tops and compile with isolated `LEAN_PATH`s. They are bundled with the studies they belong to and cataloged in [`registry/workspaces.json`](../registry/workspaces.json):
    - `studies/morse8-global-optimality/workspaces/Morse8Lean/`: 83 hand-written core modules and the `verify.py` shard generator.
    - `studies/perdew-sun-exact-exchange/workspaces/`: `SchurPSD/lean/` (48 modules), `Stage7CClosure/TraceClass.lean` (the full 5,237-module closure is archived under tag `v2.0-pre-cleanup-archive`), `Stage8N2Sharp/` (19 audited modules; exact $C_2 = C_1$), and `Stage8Universal/` ($D=128$ via `verify.py`, 204 Stage 8 modules; $D=512$ via `verify_d512.py`, 3,585-module closure with 248,610 audited declarations; verification records `Verification.txt` and `Verification.D512.txt`).
    - `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/`: the 5,100-module all-$n$ development and its `verify.py` runner.
  - Superseded version-1 workspace layouts, exploratory stages, and design directories are preserved only in the immutable tag `v2.0-pre-cleanup-archive` (see below).

### 2. Studies: Papers, Guides, Evidence, and Workspaces

- Each `studies/<slug>/` directory is self-contained:
  - `paper/` — a self-contained LaTeX source bundle (`main.tex`, bibliography, figure/data sources) and a compiled `main.pdf`; free of TeX build intermediates.
  - `README.md` — a short English landing page; `README.zh-CN.md` — a Chinese deep-dive guide.
  - `evidence/` — verification artifacts, certificate manifests, replay scripts, audit logs, and derivation notes.
  - `workspaces/` — standalone Lean developments, where the study has them.
- Superseded drafts, exploratory probes, and earlier proof stages are preserved in the immutable tag `v2.0-pre-cleanup-archive`, never in the live tree; cite the compiled papers under `studies/*/paper/`.

### 3. Statement Locks, Registries, and Immutable Archive Tags

- **Study catalog ([`registry/studies.json`](../registry/studies.json)):** all 21 studies with `slug`, `title`, official `chemlib` `domain`, `tier`, `verification_level`, `paper_pdf`, `zh_guide`, `lean_targets`, and `workspace_verify_cmd`. Drives [`scripts/verify.py`](../scripts/verify.py) and is validated by [`scripts/check_repo.py`](../scripts/check_repo.py).
- **Formalization catalog ([`registry/formalization.yaml`](../registry/formalization.yaml)):** 31 entries (8 `paper`, 15 `conjecture`, 8 `comparator`), recording domain, status (`proved` or `statement_audited`), axiom profile, and exact declaration lists (1,118 `verified_declarations` across 108 module groups in 23 `proved` entries; 18 `audited_declarations` across 8 module groups in 8 `statement_audited` entries).
- **Workspace & verifier catalog ([`registry/workspaces.json`](../registry/workspaces.json)):** the 4 root Lake libraries, 4 standalone workspaces, 4 rooted verifiers (`Morse8Lean`, `Stage9Unconditional67`, `LJCrystallization`, `CoupledCluster`), and 3 external certificate archives (`morse3d`, `lj2d`, `lj8`).
- **Statement lock ([`registry/statement_hashes.json`](../registry/statement_hashes.json)):** SHA-256 digests for 19 audited statement files (8 `ComparatorChallenges`, 3 `Conjectures`, 8 `Papers`), checked by `scripts/check_statement_hashes.py`.
- **Immutable archive tags:**
  - `v1.0-chemlib-v0.5.0-archive` — historical snapshot predating `chemlib@v0.9.0`.
  - `v2.0-pre-cleanup-archive` — complete pre-cleanup snapshot retaining historical exploratory workspaces, earlier proof stages, `paper_archive/` drafts, and the frozen audit archive; recover any path with `git checkout v2.0-pre-cleanup-archive -- <path>`.

---

## Continuous Integration

- **CI ([`.github/workflows/ci.yml`](../.github/workflows/ci.yml)):** runs on every push to `main` and every pull request targeting `main` (Python 3.12 with `pyyaml`). It runs `scripts/check_statement_hashes.py`, `scripts/check_repo.py --skip-axioms`, and `scripts/verify.py --list`, validating the 19 statement-lock digests, registry paths, the 21 study directories (PDFs, English and Chinese READMEs), zero broken relative links, zero case collisions, zero TeX intermediates, and the Lake `srcDir` entries. The live axiom audit (`scripts/verify_axioms.sh --all-registered`) remains a separate local step.
- **Public portal ([`formalchem.github.io`](https://formalchem.github.io/)):** a separate companion research archive publishing the catalog entries and open-conjecture list.

---

## Related Guides

- Five-minute quickstart: [`docs/GETTING_STARTED.md`](GETTING_STARTED.md)
- Unified catalog grouped by `chemlib` domain: [`docs/CATALOG.md`](CATALOG.md)
- Step-by-step build, axiom audit, workspace replay, and external-archive commands: [`docs/REPRODUCIBILITY.md`](REPRODUCIBILITY.md)
- Repository overview: [`README.md`](../README.md) · [`README.zh-CN.md`](../README.zh-CN.md)
