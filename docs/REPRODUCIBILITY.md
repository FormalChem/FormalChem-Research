# Reproducibility and Verification Guide

This document lists the exact, repository-local commands to reproduce kernel builds, axiom audits, statement-lock checks, standalone workspace verifications, heavy rooted verifiers, and manuscript PDF compilations. All commands are intended to be run from the repository root unless otherwise noted.

---

## 1. Prerequisites and Toolchain Setup

- **Lean toolchain:** `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](../lean-toolchain), managed via `elan`).
- **Lean dependencies:** `mathlib@v4.36.0` (`fc4f59e5`) and `chemlib@v0.20.0` (`ac0b7dfe`), pinned in [`lake-manifest.json`](../lake-manifest.json).
- **Python:** Python 3.10+ (`PyYAML` required for `scripts/check_repo.py` and `scripts/verify_axioms.sh --all-registered`; Python 3.10 also requires `tomli`, while Python 3.11+ uses stdlib `tomllib`). Use `PYTHONDONTWRITEBYTECODE=1 python3 -B` to keep the checkout free of `__pycache__`.
- **PDF metadata checks:** `pdfinfo` from `poppler-utils` (required by the default-on v3 paper checks in `scripts/check_repo.py`).
- **Optional PDF builds:** `tectonic` (tested with `0.15.0`); the v3.0 publication standard lives in [`templates/`](../templates/) (`formalchem-paper.sty`, `formalchem_figstyle.py`, and [`templates/README.md`](../templates/README.md)).

Fetch pinned Lean dependencies (and prebuilt Mathlib `.olean` cache, if available) on a fresh checkout:

```bash
lake exe cache get
```

---

## 2. Fast Integrity and Statement-Lock Checks

### Statement-lock verification (Python stdlib only)

Recomputes SHA-256 digests for all **19** audited statement files pinned in [`registry/statement_hashes.json`](../registry/statement_hashes.json):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py
```

Exits `0` only when all `19/19` digests match byte-for-byte. Pass `--manifest <path>` to verify against an alternate lock file.

### Repository structural integrity check

Verifies the 19 statement hashes, every path in [`registry/studies.json`](../registry/studies.json), [`registry/formalization.yaml`](../registry/formalization.yaml) and [`registry/workspaces.json`](../registry/workspaces.json), the 19 study directories (`paper/main.pdf`, `README.md`, `README.zh-CN.md`), the **default-on v3 paper checks** (19/19 `paper/formalchem-paper.sty` copies byte-identical to [`templates/formalchem-paper.sty`](../templates/formalchem-paper.sty), and 19/19 `paper/main.pdf` files with non-empty `Title` and a `FormalChem Collaboration` `Author` from `pdfinfo`; `paper_pages` in `registry/studies.json` is cross-checked against `pdfinfo` page counts), zero case-insensitive path collisions across `git ls-files`, zero broken relative links in live documentation, zero TeX intermediates, valid `srcDir` entries in [`lakefile.toml`](../lakefile.toml), and (unless `--skip-axioms` is passed) the live `--all-registered` Lean axiom audit:

```bash
# Structural checks only (no Lean invocation; fast; includes v3 paper checks)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms

# Full check including live Lean axiom audit of all 1,118 verified_declarations (108 groups; 18 audited_declarations in 8 groups cataloged separately)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py
```

The v3 paper checks require `pdfinfo` (from `poppler-utils`) in `PATH`. `--require-v3-papers` is accepted as a compatibility no-op (the checks are on by default); `--skip-v3-papers` skips only the paper-style/metadata checks for debugging; `--skip-links` omits Markdown relative-link checking.

### Per-study verification entry point

[`scripts/verify.py`](../scripts/verify.py) reads [`registry/studies.json`](../registry/studies.json) and exposes every study's verification command(s) uniformly:

```bash
python3 -B scripts/verify.py --list                               # all 19 studies grouped by chemlib domain
python3 -B scripts/verify.py lj2d-crystallization --dry-run       # print the exact command(s)
python3 -B scripts/verify.py lj2d-crystallization                 # run the verification
```

---

## 3. Root Lake Builds and Concurrency Control

[`lakefile.toml`](../lakefile.toml) sets `defaultTargets = []`, so a bare `lake build` does nothing.

### Build all four root libraries

```bash
bash scripts/build_all.sh
```

This builds `GACPersistence`, `Papers`, `ComparatorChallenges`, and `Conjectures` (2,523 root-buildable Lean modules in total), then prints the catalog of non-root `workspaces`, `rooted_verifiers`, and `external_archives` from [`registry/workspaces.json`](../registry/workspaces.json) that are not run by `build_all.sh`.

### Build an individual library or module

```bash
lake build Papers
lake build ComparatorChallenges
lake build Conjectures.CoupledCluster.Stage10Closure.CCGeneralClassificationComplete
lake build Papers.DeficiencyTheory.Statement
lake build ComparatorChallenges.ComplexBalancedGAC
```

### Bounded concurrency wrapper

To cap concurrent Lean/Lake jobs across parallel shells via file locks in `.lake/build-slots`:

```bash
CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2 \
  scripts/build_queue.sh lake build Conjectures.Mohar.General.MoharAllD
```

---

## 4. Live Axiom and Statement-Equivalence Audit

[`scripts/verify_axioms.sh`](../scripts/verify_axioms.sh) (automatically throttled through [`scripts/build_queue.sh`](../scripts/build_queue.sh)) imports compiled `.olean`s into `lake env lean --stdin`, checks that every requested declaration is owned by its stated module, rejects `axiom`, `unsafe`, and `partial` declarations, and verifies via `Lean.collectAxioms` that transitive dependencies lie strictly inside `{propext, Classical.choice, Quot.sound}`.

### Audit specific declarations in a module

```bash
scripts/verify_axioms.sh --profile standard_only \
  Papers.DeficiencyTheory.Statement \
  Papers.DeficiencyTheory.dzt_weaklyReversible_existsUnique_complexBalanced
```

### Audit declarations with definitional type equality against a statement module

Use `--statement-module <SpecModule>` to additionally verify `isDefEq` (at `.all` transparency, matching universe parameter arity) between each target declaration and its specification declaration (`TargetDecl=SpecDecl`, or `Decl` when both share the same name):

```bash
scripts/verify_axioms.sh --profile standard_only \
  --statement-module Papers.ComplexBalancedGAC.Statement \
  Papers.ComplexBalancedGAC.GeneralGAC \
  Papers.ComplexBalancedGAC.GeneralGAC.general_complex_balanced_gac=Papers.ComplexBalancedGAC.general_complex_balanced_gac
```

### Audit all registered declarations from `registry/formalization.yaml`

Audits all **1,118** `verified_declarations` (across 108 module groups) in the 23 `proved` entries of [`registry/formalization.yaml`](../registry/formalization.yaml); the 8 `statement_audited` entries catalog **18** `audited_declarations` across 8 module groups (requires the root libraries to be built first):

```bash
scripts/verify_axioms.sh --all-registered
```

---

## 5. Standalone Workspaces (`studies/<slug>/workspaces/`)

Standalone workspaces declare bare (unprefixed) module tops and compile with isolated `LEAN_PATH`s. They are bundled inside the studies they belong to and cataloged in [`registry/workspaces.json`](../registry/workspaces.json).

### Perdew–Sun Exact-Exchange Workspaces (`studies/perdew-sun-exact-exchange/workspaces/`)

- **Sharp two-electron bound (`Stage8N2Sharp`, in tree)**:

  ```bash
  # Exact two-electron sharp constant C2 = C1 > 1.091817185 (19 audited modules, 476 declarations):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8N2Sharp/verify.py .lake/packages
  ```

- **Stage 8 universal $D=128$ and $D=512$ certificates (`Stage8Universal`, archived)**: the workspace is archived in the immutable tag `v3.0-pre-overhaul-archive` (3,768 files) with the sibling pointer [`studies/perdew-sun-exact-exchange/workspaces/Stage8Universal.ARCHIVE.md`](../studies/perdew-sun-exact-exchange/workspaces/Stage8Universal.ARCHIVE.md); the verification records remain in tree at `studies/perdew-sun-exact-exchange/evidence/Stage8Universal/Verification.txt` (D=128) and `Verification.D512.txt` (D=512). Restore first (in place; see the pointer for an isolated temporary-worktree recipe):

  ```bash
  git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal
  ```

  Then run:

  ```bash
  # Universal D=128 certificate: C < 1.091996806736, C/2^(1/3) < 0.866718439880, F_x < 1.173526710847
  # (204 Stage 8 modules, 21,498 audited declarations; record in evidence/Stage8Universal/Verification.txt):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify.py .lake/packages

  # Universal D=512 certificate: C < 1.091839549855 < 1.091840, C/2^(1/3) < 0.866593625011, F_x < 1.173357712963
  # (3,585-module closure: 3,555 D=512 modules + 30 shared prerequisites; 248,610 audited declarations;
  # record in evidence/Stage8Universal/Verification.D512.txt):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify_d512.py .lake/packages -j 6
  ```

  The `Stage8Universal/verify.py` driver accepts `-j 1..32` (default 8); `verify_d512.py` accepts `-j 1..12` (default 8) and an optional `--work-dir` for a persistent build cache. Both report `errors=0`, `warnings=0`, `nonstandard=0`, and standard axioms only.

  The `D=128` record (`Verification.txt`) is a full end-to-end cold build and audit run (cold-build worker-wall 16,445.7 s; full verification run wall time 1,120.50 s at 24 workers). The `D=512` record (`Verification.D512.txt`) was produced in staged cached batches (`LeavesD512 + AllBases`, `ProfileD512 + AllProfiles`, remaining `Analytic + Main`) followed by a cached full verification and axiom audit (`build_worker_wall_s=0.000`, wall time 21.55 s, `nonstandard=0`), not a single end-to-end cold build. The full Stage 7C closure and its verifier are preserved in the immutable tag `v2.0-pre-cleanup-archive`; only `Stage7CClosure/TraceClass.lean` is retained in the live tree.

- **SchurPSD 48-module workspace** (34-module baseline + 14-module continuous-analysis bridge; prebuilt-olean audit):

  ```bash
  bash studies/perdew-sun-exact-exchange/workspaces/SchurPSD/lean/verify_all.sh --log .lake/schur-audit.log
  ```

### Refined BMV Workspace (`studies/refined-bmv-d3-m5/workspaces/`)

- **Phase 7 unconditional $d=3, m=5$, all $n \ge 1$ and continuum limit** (5,100 modules, 36,844 declarations, 42/42 boundary charts; uses its own isolated temporary `LEAN_PATH`): the workspace is archived in the immutable tag `v3.0-pre-overhaul-archive` (5,101 files) with the sibling pointer [`studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN.ARCHIVE.md`](../studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN.ARCHIVE.md). Restore first (in place; see the pointer for an isolated temporary-worktree recipe):

  ```bash
  git checkout v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN && git restore --staged studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN
  ```

  Then run:

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/verify.py .lake/packages
  # Optional positional worker count (default 10):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/verify.py .lake/packages 10
  ```

  Earlier `lean*` workspaces, the unified stage runner, and design-only directories are preserved in the immutable tag `v2.0-pre-cleanup-archive`. The root-Lake companion modules in `lean/Conjectures/RefinedBMV/` remain in tree.

- **Morse 8-particle workspace (`studies/morse8-global-optimality/workspaces/Morse8Lean/`):** see [Section 6](#6-heavy-rooted-verifiers).

---

## 6. Heavy Rooted Verifiers

These four suites provide dedicated build-and-audit drivers listed under `rooted_verifiers` in [`registry/workspaces.json`](../registry/workspaces.json):

### 1. Morse 8-Particle Global Optimality (`Morse8Lean`)

- **In-repository verification** (compiles the archived core modules plus dynamically generated separation and projection covers, then runs full `Lean.collectAxioms` audit):

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py .lake/packages
  # Optional worker count (-j 1..16, default 1):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py .lake/packages -j 8
  ```

- **Full 9,280-module regeneration** (requires the archived orbit data `studies/morse8-global-optimality/evidence/morse8_data/orbits/` — restore with `git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits`, see [`orbits.ARCHIVE.md`](../studies/morse8-global-optimality/evidence/morse8_data/orbits.ARCHIVE.md) — plus the external `morse3d` archive; see [Section 8](#8-external-certificate-archives-not-bundled-in-git)):

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py \
    .lake/packages --archives "$MORSE8_ARCHIVES" --clusters "$MORSE3D_ROOT"
  ```

### 2. Universal Ionization Stage 9 Unconditional Bound ($N_c(Z) \le Z + 160\,Z^{6/7}$)

Compiles Stage 9 together with its read-only Stage 7 / Stage 8 dependencies in a temporary directory under `.lake/` and audits every declaration in `Conjectures.UniversalIonization.*`:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B lean/Conjectures/UniversalIonization/Stage9Unconditional67/verify.py .
# Optional worker count (--jobs N, default 4):
PYTHONDONTWRITEBYTECODE=1 python3 -B lean/Conjectures/UniversalIonization/Stage9Unconditional67/verify.py . --jobs 4
```

### 3. Coupled-Cluster Closure (`CoupledCluster`, 33 Stage10Closure modules)

Builds stale or missing modules among the 33 `lean/Conjectures/CoupledCluster/Stage10Closure/` modules and runs an environment-level transitive axiom audit:

```bash
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh
# Force clean rebuild of all Stage10Closure modules + audit:
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh --rebuild
# Audit existing compiled oleans without recompiling:
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh --audit-only
```

(Stages 11 and 12 — `Stage11CCSD` and `Stage12CCdeg` — are part of the root `Conjectures` Lake library and build directly via `lake build`. The superseded Stages 1–9 `CC*.lean` modules are preserved in the tag `v2.0-pre-cleanup-archive`.)

### 4. 2D Lennard–Jones Crystallization (`LJCrystallization`, 33 production modules)

Runs static forbidden-token scanning, optional clean compilation with `-DwarningAsError=true`, and full Lean environment `.thmInfo` axiom enumeration:

```bash
# Clean rebuild of all 33 production modules + full audit:
bash studies/lj2d-crystallization/evidence/scripts/verify_all.sh --rebuild
# Audit already-compiled oleans only:
bash studies/lj2d-crystallization/evidence/scripts/verify_all.sh
# Rebuild Stage 4 modules only + full audit:
bash studies/lj2d-crystallization/evidence/scripts/verify_all.sh --rebuild-stage4
```

---

## 7. Rebuilding Manuscript PDFs

Every study's `paper/` directory under [`studies/<slug>/paper/`](../studies/) is a self-contained LaTeX package independent of the Lean toolchain. All 19 papers follow the v3.0 publication standard documented in [`templates/README.md`](../templates/README.md): each carries a byte-identical copy of [`templates/formalchem-paper.sty`](../templates/formalchem-paper.sty), uses `\fcPaperMeta` for PDF `Title`/`Author` metadata, and draws figures with the shared [`templates/formalchem_figstyle.py`](../templates/formalchem_figstyle.py) palette and TikZ styles.

```bash
cd studies/<slug>/paper
tectonic -X compile main.tex
```

After rebuilding, check the PDF metadata and style-copy invariant:

```bash
pdfinfo studies/<slug>/paper/main.pdf | grep -E '^(Title|Author|Pages):'
cmp studies/<slug>/paper/formalchem-paper.sty templates/formalchem-paper.sty
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

The last command verifies by default that all 19 `formalchem-paper.sty` copies are byte-identical to the template and that all 19 PDFs have non-empty `Title` and a `FormalChem Collaboration` `Author`. A new or migrated study copies the template into its own `paper/` directory (`cp templates/formalchem-paper.sty studies/<slug>/paper/formalchem-paper.sty`); never edit `templates/` for a single paper. For the full list of all 19 studies and their Lean mappings, see [`studies/README.md`](../studies/README.md) and [`docs/CATALOG.md`](CATALOG.md).

---

## 8. External Certificate Archives (Not Bundled in Git)

Three research suites rely on large external certificate archives that exceed Git repository limits and are **not bundled** in this repository. All corresponding metadata manifests, soundness kernels, and audit logs are archived in-tree under `lean/` and `studies/*/evidence/`, and all three external dependencies are explicitly declared under `external_archives` in [`registry/workspaces.json`](../registry/workspaces.json):

| Archive | Manuscript | What IS in Git | What is EXTERNAL (not in Git) | Replay Command (once external archive is unpacked) |
|---|---|---|---|---|
| **`morse3d`** | [`studies/morse8-global-optimality/paper`](../studies/morse8-global-optimality/paper/) | 86 hand-written core Lean modules (3 shared foundation modules in `lean/Conjectures/MorseAnd2DLJ/` + 83 in `studies/morse8-global-optimality/workspaces/Morse8Lean/`), Python shard generators (`studies/morse8-global-optimality/workspaces/Morse8Lean/`), core coefficient JSON files (`studies/morse8-global-optimality/evidence/morse8_data/`, retained in tree while the 385-file `orbits/` shard directory is archived in `v3.0-pre-overhaul-archive`), and full kernel audit log (`studies/morse8-global-optimality/evidence/logs/phase15_kernel.log`). | Raw `morse3d` cluster and branch-and-bound certificate archives (`MORSE8_ARCHIVES`, `MORSE3D_ROOT`) needed to regenerate all 9,194 generated Lean shard modules (totaling 9,280 modules). | `PYTHONDONTWRITEBYTECODE=1 python3 -B studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py .lake/packages --archives "$MORSE8_ARCHIVES" --clusters "$MORSE3D_ROOT"` |
| **`lj2d`** | [`studies/lj2d-crystallization/paper`](../studies/lj2d-crystallization/paper/) (2D LJ clusters and surface energy were merged into `lj2d-crystallization`; pre-consolidation snapshot in `v3.1-pre-consolidation-archive`) | Lean soundness, rigidity, separation, and witness modules (`lean/Conjectures/MorseAnd2DLJ/`), SHA-256 certificate manifest (`studies/morse8-global-optimality/evidence/certificates/manifest.json`), and master report (`studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json`). | Raw `.json.gz` certificate bodies (`N4`–`N7`) and the external certifier binary/replay bundle. | External replay against `studies/morse8-global-optimality/evidence/certificates/manifest.json` (requires `certificate_bodies` and `external_certifier`). |
| **`lj8`** | [`studies/lj8-global-optimality/paper`](../studies/lj8-global-optimality/paper/) | Lean abstract soundness, separation, sparse-graph exclusion, and global-uniqueness assembly (`lean/Conjectures/LJ8GlobalMin/`), reference manifests (`studies/lj8-global-optimality/evidence/manifest/`), and solver-free exact-rational replay script (`studies/lj8-global-optimality/evidence/scripts/verify_all_non_cs.py`). | Unpacked certificate archive directory (`LJ8_ARCHIVE_ROOT`, containing `lj8_stage2` … `lj8_stage5` and `lj8_cs_localize_v5`), plus Python ≥ 3.11 with `numpy` and `scipy`. | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 nice -n 10 python3 -B studies/lj8-global-optimality/evidence/scripts/verify_all_non_cs.py --workers 8 --include-cs "$LJ8_ARCHIVE_ROOT/lj8_cs_localize_v5"` |
