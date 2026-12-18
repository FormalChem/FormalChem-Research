# Repository Architecture

**FormalChem-Research** organizes formalized Lean 4 sources, standalone proof workspaces, compiled arXiv manuscripts, verification evidence, machine-readable registries, and verification scripts into eight top-level directories with explicit build and trust boundaries.

Toolchain and pinned upstream dependencies (recorded in [`lean-toolchain`](../lean-toolchain) and [`lake-manifest.json`](../lake-manifest.json)):

- **Lean**: `v4.36.0` (`leanprover/lean4:v4.36.0`)
- **Mathlib**: `v4.36.0` (`fc4f59e5`)
- **chemlib**: `v0.5.0` (`bfd1d9fc`, [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib))

This archive is a historical research snapshot: [`lakefile.toml`](../lakefile.toml) remains locked
to `FormalChem/chemlib@v0.5.0` and Lean `v4.36.0` so the archived conjectures and papers reproduce
unchanged. The active core dual-repository stack ([`FormalChem/chemlib`](https://github.com/FormalChem/chemlib)
and [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)) has since advanced to
`chemlib@v0.9.0`; concurrent human and AI work follows
[`COORDINATION.md`](https://github.com/FormalChem/FormalChem/blob/main/COORDINATION.md) in
`FormalChem/FormalChem`, where tasks from
[`roadmap/open_tasks.yaml`](https://github.com/FormalChem/FormalChem/blob/main/roadmap/open_tasks.yaml)
are claimed by commenting on the corresponding open issue (`#102`–`#126`) or with the built-in
[`tools/worker/`](https://github.com/FormalChem/FormalChem/tree/main/tools/worker) CLI
(`uv tool install "git+https://github.com/FormalChem/FormalChem.git#subdirectory=tools/worker"`,
then `formalchem claim acquire TASK-01`).

---

## Eight-Layer Directory Layout

| Layer | Path | Role | Current Footprint (on disk) |
|---|---|---|---|
| **1. Root Lean sources** | [`lean/`](../lean/) | Root-namespaced Lean 4 libraries (`Papers.*`, `ComparatorChallenges.*`, `Conjectures.*`), built through [`lakefile.toml`](../lakefile.toml) (`srcDir = "lean"`). | 1,862 `.lean` files total: `Papers` (66), `ComparatorChallenges` (8), `Conjectures` (1,511 root-buildable + 277 stage 1–9 `CoupledCluster/CC*.lean` modules). |
| **2. Standalone workspaces** | [`workspaces/`](../workspaces/) | Self-contained, bare-module Lean 4 developments with isolated `LEAN_PATH`s (not compiled through root `lakefile.toml`), plus design-only skeletons. | 12,286 `.lean` files across 18 cataloged workspaces under `PerdewSunFx/` (5,263), `RefinedBMV/` (7,020), and `CoupledCluster/stage10_design/` (3). |
| **3. Polished manuscripts** | [`manuscripts/`](../manuscripts/) | Self-contained arXiv submission packages (`main.tex`, bibliography, figures/data, compiled `main.pdf`, and `README.zh-CN.md`), free of TeX intermediates. | 21 manuscript directories (`*-arxiv/`), 21 compiled PDFs (437 pages total), indexed in [`manuscripts/README.md`](../manuscripts/README.md). |
| **4. Evidence and archives** | [`evidence/`](../evidence/) | Verification artifacts, certificate manifests, replay scripts, audit logs, auxiliary verification engines, historical `paper_archive/` drafts, pre-refactor baseline snapshots, and 71 archived/exploratory `.lean` files excluded from Lake globs. | 19 subdirectories covering conjecture suites, 2 paper-suite archives, and `evidence/registry/453b87f/`. |
| **5. Machine-readable registries** | [`registry/`](../registry/) | Authoritative catalogs and cryptographic statement locks consumed by repository verification scripts. | 3 files: [`formalization.yaml`](../registry/formalization.yaml), [`workspaces.json`](../registry/workspaces.json), [`statement_hashes.json`](../registry/statement_hashes.json). |
| **6. Verification scripts** | [`scripts/`](../scripts/) | Executable repository-level build, concurrency-throttling, statement-lock, axiom-audit, and structural integrity scripts. | 5 scripts: [`build_all.sh`](../scripts/build_all.sh), [`build_queue.sh`](../scripts/build_queue.sh), [`check_repo.py`](../scripts/check_repo.py), [`check_statement_hashes.py`](../scripts/check_statement_hashes.py), [`verify_axioms.sh`](../scripts/verify_axioms.sh). |
| **7. Documentation** | [`docs/`](../docs/) | Architecture, reproducibility guide, and the frozen historical semantic-audit archive. | [`ARCHITECTURE.md`](ARCHITECTURE.md), [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md), and frozen [`AUDIT_ARCHIVE.md`](AUDIT_ARCHIVE.md). |
| **8. Vendored third-party code** | [`vendor/`](../vendor/) | Read-only third-party Lean 4 proof base retaining upstream Apache-2.0 licensing and attribution. | [`vendor/openai-math-persistence/`](../vendor/openai-math-persistence/) (71 `.lean` modules compiled as `GACPersistence`). |

---

## Why `lakefile.toml` Uses `srcDir = "lean"`

In [`lakefile.toml`](../lakefile.toml), the three in-house libraries `Papers`, `Conjectures`, and `ComparatorChallenges` each declare `srcDir = "lean"`, while `GACPersistence` declares `srcDir = "vendor/openai-math-persistence/lean"`. This design accomplishes three invariants simultaneously:

1. **Case-insensitive filesystem safety.** Earlier layouts placed Lean paper suites in `Papers/` alongside compiled LaTeX manuscripts in `papers/`. On case-insensitive filesystems (default APFS on macOS and NTFS on Windows), `Papers/` and `papers/` collide and corrupt Git checkouts. Separating Lean sources into `lean/Papers/` and compiled manuscripts into `manuscripts/` eliminates all case collisions across the tracked tree — enforced continuously by `scripts/check_repo.py` (`case collisions: 0 errors`).
2. **Zero disruption to Lean module names and imports.** Because Lake resolves module names relative to each library's `srcDir`, moving `Papers/`, `Conjectures/`, and `ComparatorChallenges/` under `lean/` preserves every Lean module name verbatim (`Papers.*`, `Conjectures.*`, `ComparatorChallenges.*`) without editing a single `import` statement.
3. **Byte-identical preservation of all 19 statement-locked files.** Every audited statement file pinned in [`registry/statement_hashes.json`](../registry/statement_hashes.json) retains the exact same SHA-256 digest as in the pre-refactor baseline snapshot archived at [`evidence/registry/453b87f/statement_hashes.json`](../evidence/registry/453b87f/statement_hashes.json), with only the path prefix updated to `lean/...`.

---

## Key Architectural Boundaries

### 1. Root Lake Libraries vs. Standalone Bare-Module Workspaces

The repository draws a strict boundary between modules built via the root Lake configuration and standalone workspaces that require isolated `LEAN_PATH`s:

- **Root Lake libraries (`lakefile.toml`, 1,656 modules):**
  - `GACPersistence` (`vendor/openai-math-persistence/lean`, 71 modules)
  - `Papers` (`lean/Papers`, 66 modules across 8 paper suites)
  - `ComparatorChallenges` (`lean/ComparatorChallenges`, 8 minimal-import challenge files)
  - `Conjectures` (`lean/Conjectures`, 1,511 modules enumerated explicitly in `lakefile.toml`'s `globs` array)
  - `defaultTargets = []`, so a bare `lake build` is a no-op; callers either build a specific module (`lake build <Module>`) or build all four libraries via `bash scripts/build_all.sh`.
  - Project-wide `autoImplicit = false`, `relaxedAutoImplicit = false`, and `platformIndependent = true`.

- **Root-namespaced modules outside the `Conjectures` glob (277 modules):**
  - The 277 top-level `lean/Conjectures/CoupledCluster/CC*.lean` modules (Stages 1–9) use the `Conjectures.CoupledCluster.*` namespace but are intentionally excluded from the root `Conjectures` glob to keep `lake build Conjectures` bounded. They are built and axiom-audited incrementally via [`evidence/CoupledCluster/scripts/verify_all.sh`](../evidence/CoupledCluster/scripts/verify_all.sh).

- **Standalone bare-module workspaces (`workspaces/`, 12,286 `.lean` files):**
  - These developments declare unprefixed module tops (such as `AllN`, `Stage7CClosure.*`, `PerdewSunSchurPSD`, `Foundation`, `AllNCubicCore`) and would collide with one another or with root libraries if placed on a shared `LEAN_PATH`.
  - They live under three top-level workspace families, all cataloged in [`registry/workspaces.json`](../registry/workspaces.json):
    - [`workspaces/PerdewSunFx/`](../workspaces/PerdewSunFx/): `SchurPSD/lean/` (48 modules), `Stage7BridgeRepair/` (3 analytic bridge modules + `replay_record.py`), and `Stage7CClosure/` (5,212 Stage 7C modules + 25 prerequisite modules = 5,237 verified modules).
    - [`workspaces/RefinedBMV/`](../workspaces/RefinedBMV/): `Phase7D3M5AllN/` (5,100 modules, mutually exclusive `LEAN_PATH` with the sibling `lean*` trees), the `lean/` through `lean_phase5_r5/` workspaces driven by [`workspaces/RefinedBMV/verify.py`](../workspaces/RefinedBMV/verify.py), and design directories (`phase4a_design/`, `phase5_design/`).
    - [`workspaces/CoupledCluster/stage10_design/`](../workspaces/CoupledCluster/stage10_design/): 3 design-only Lean skeleton files (`lean_skeletons/`, containing intentional `sorry` placeholders; not part of the verified closure in `lean/Conjectures/CoupledCluster/Stage10Closure/`).

### 2. Polished arXiv Manuscripts vs. Historical Archived Drafts

- **Polished manuscripts ([`manuscripts/`](../manuscripts/)):**
  - Contains **21** `*-arxiv/` directories (437 pages total), each holding a self-contained LaTeX source bundle, a compiled `main.pdf` produced cleanly by `tectonic`, and a companion Chinese guide (`README.zh-CN.md`).
  - Verified by `scripts/check_repo.py` to contain all `21/21` `main.pdf` files and zero TeX build intermediates (`.aux`, `.bbl`, `.log`, `.fls`, `.synctex.gz`, etc.).
- **Historical archived drafts (`evidence/**/paper_archive/`):**
  - Preserves **21** earlier working drafts moved out of the Lean source trees during architectural separation (17 directly under `evidence/<Suite>/paper_archive/`, 2 nested under `evidence/PerdewSunFx/SchurPSD/paper_archive/` and `evidence/UniversalIonization/Stage7/paper_archive/`, and 2 under `evidence/Papers/*/paper_archive/`; 20 contain `main.tex`).
  - Kept strictly for provenance and historical comparison; readers should cite and read the polished manuscripts under `manuscripts/`.

### 3. Statement Locks, Machine-Readable Registries, and Frozen Audit Records

- **Statement lock ([`registry/statement_hashes.json`](../registry/statement_hashes.json)):**
  - Pins exact SHA-256 digests for **19** independently audited statement files (8 `lean/ComparatorChallenges/*.lean`, 3 `lean/Conjectures/` statements, and 8 `lean/Papers/*/Statement.lean`).
  - Checked byte-for-byte with zero third-party dependencies by [`scripts/check_statement_hashes.py`](../scripts/check_statement_hashes.py).
  - The pre-refactor baseline snapshot at commit `453b87f` is retained in [`evidence/registry/453b87f/statement_hashes.json`](../evidence/registry/453b87f/statement_hashes.json) so reviewers can verify digest identity across the path migration.
- **Formalization catalog ([`registry/formalization.yaml`](../registry/formalization.yaml)):**
  - Indexes **31** formalization entries (8 `paper`, 15 `conjecture`, 8 `comparator`), recording domain, status (`proved` or `statement_audited`), axiom profile (`standard_only` or `pending_proof`), and exact declaration lists (**1,118** `verified_declarations` across 23 `proved` entries and **18** `audited_declarations` across 8 `statement_audited` entries).
  - Directly drives `scripts/verify_axioms.sh --all-registered` and path checks in `scripts/check_repo.py`.
- **Workspace & verifier catalog ([`registry/workspaces.json`](../registry/workspaces.json)):**
  - Machine-readable inventory of the **4** root Lake libraries, **18** standalone workspaces, **4** heavy rooted verifiers (`Morse8Lean`, `Stage9Unconditional67`, `LJCrystallization`, `CoupledCluster`), and **3** external certificate archives (`morse3d`, `lj2d`, `lj8`).
  - Every path and command referenced in `registry/workspaces.json` is validated for existence by `scripts/check_repo.py`.
- **Frozen audit archive ([`docs/AUDIT_ARCHIVE.md`](AUDIT_ARCHIVE.md)):**
  - Read-only historical log of dual-blind semantic-audit verdicts. Because it is frozen verbatim, `scripts/check_repo.py` excludes it from live relative-link validation (`FROZEN_DOCS`).

---

## Continuous Integration and Public Portal

- **CI ([`.github/workflows/ci.yml`](../.github/workflows/ci.yml)):** runs on every push to `main`
  and every pull request targeting `main` (Python 3.12 with `pyyaml`). It executes
  `python3 -B scripts/check_statement_hashes.py` and
  `python3 -B scripts/check_repo.py --skip-axioms`, verifying the 19 statement-lock digests, the
  registry-referenced paths for all 31 catalog entries and the standalone workspaces, the 21
  manuscript PDFs with zero TeX intermediates, case collisions, relative links, and the Lake
  `srcDir` entries. The live axiom audit (`scripts/verify_axioms.sh --all-registered`) remains a
  separate local step.
- **Public portal ([`formalchem.github.io`](https://formalchem.github.io/)):** all 31 research
  entries in this archive — 8 companion papers, 15 frontier conjectures, and 8 classical comparator
  challenges (23 `proved`, 8 `statement_audited`, carrying 1,118 registered kernel-verified
  declarations) — and the open-conjecture list in
  [`lean/Conjectures/README.md`](../lean/Conjectures/README.md) are published as a separate
  companion research archive.

---

## Related Guides

- Step-by-step build, axiom audit, workspace replay, and external-archive commands: [`docs/REPRODUCIBILITY.md`](REPRODUCIBILITY.md)
- Curated 4-tier showcase of all 21 arXiv-ready manuscripts: [`manuscripts/README.md`](../manuscripts/README.md)
- Repository overview: [`README.md`](../README.md) · [`README.zh-CN.md`](../README.zh-CN.md)
