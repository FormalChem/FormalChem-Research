# Reproducibility and Verification Guide

This document lists the exact, repository-local commands to reproduce kernel builds, axiom audits, statement-lock checks, standalone workspace verifications, heavy rooted verifiers, and manuscript PDF compilations. All commands are intended to be run from the repository root unless otherwise noted.

---

## 1. Prerequisites and Toolchain Setup

- **Lean toolchain:** `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](../lean-toolchain), managed via `elan`).
- **Lean dependencies:** `mathlib@v4.36.0` (`fc4f59e5`) and `chemlib@v0.19.0` (`edecf69b`), pinned in [`lake-manifest.json`](../lake-manifest.json).
- **Python:** Python 3.10+ (`PyYAML` required for `scripts/check_repo.py` and `scripts/verify_axioms.sh --all-registered`; Python 3.10 also requires `tomli`, while Python 3.11+ uses stdlib `tomllib`). Use `PYTHONDONTWRITEBYTECODE=1 python3 -B` to keep the checkout free of `__pycache__`.
- **Optional PDF builds:** `tectonic` (tested with `0.15.0`).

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

Verifies the 19 statement hashes, every path in [`registry/studies.json`](../registry/studies.json), [`registry/formalization.yaml`](../registry/formalization.yaml) and [`registry/workspaces.json`](../registry/workspaces.json), the 21 study directories (`paper/main.pdf`, `README.md`, `README.zh-CN.md`), zero case-insensitive path collisions across `git ls-files`, zero broken relative links in live documentation, zero TeX intermediates, valid `srcDir` entries in [`lakefile.toml`](../lakefile.toml), and (unless `--skip-axioms` is passed) the live `--all-registered` Lean axiom audit:

```bash
# Structural checks only (no Lean invocation; fast)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms

# Full check including live Lean axiom audit of all 1,118 registered declarations
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py
```

`--skip-links` is also supported to omit Markdown relative-link checking.

### Per-study verification entry point

[`scripts/verify.py`](../scripts/verify.py) reads [`registry/studies.json`](../registry/studies.json) and exposes every study's verification command(s) uniformly:

```bash
python3 -B scripts/verify.py --list                               # all 21 studies grouped by chemlib domain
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

This builds `GACPersistence`, `Papers`, `ComparatorChallenges`, and `Conjectures` (1,657 root-buildable Lean modules in total), then prints the catalog of non-root `workspaces`, `rooted_verifiers`, and `external_archives` from [`registry/workspaces.json`](../registry/workspaces.json) that are not run by `build_all.sh`.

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

Audits all **1,118** `verified_declarations` across the 23 `proved` entries in [`registry/formalization.yaml`](../registry/formalization.yaml) (requires the root libraries to be built first):

```bash
scripts/verify_axioms.sh --all-registered
```

---

## 5. Standalone Workspaces (`studies/<slug>/workspaces/`)

Standalone workspaces declare bare (unprefixed) module tops and compile with isolated `LEAN_PATH`s. They are bundled inside the studies they belong to and cataloged in [`registry/workspaces.json`](../registry/workspaces.json).

### Perdew–Sun Exact-Exchange Workspaces (`studies/perdew-sun-exact-exchange/workspaces/`)

- **Stage 8 universal $D=128$ and $D=512$ certificates (`Stage8Universal`) and sharp two-electron bound (`Stage8N2Sharp`)**:

  ```bash
  # Exact two-electron sharp constant C2 = C1 > 1.091817185 (19 audited modules, 476 declarations):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8N2Sharp/verify.py .lake/packages

  # Universal D=128 certificate: C < 1.091996806736, C/2^(1/3) < 0.866718439880, F_x < 1.173526710847
  # (204 Stage 8 modules, 21,498 audited declarations; record: Stage8Universal/Verification.txt):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify.py .lake/packages

  # Universal D=512 certificate: C < 1.091839549855 < 1.091840, C/2^(1/3) < 0.866593625011, F_x < 1.173357712963
  # (3,585-module closure: 3,555 D=512 modules + 30 shared prerequisites; 248,610 audited declarations;
  # record: Stage8Universal/Verification.D512.txt):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify_d512.py .lake/packages -j 6
  ```

  The `Stage8Universal/verify.py` driver accepts `-j 1..32` (default 8); `verify_d512.py` accepts `-j 1..12` (default 8) and an optional `--work-dir` for a persistent build cache. Both report `errors=0`, `warnings=0`, `nonstandard=0`, and standard axioms only.

  The `D=128` record (`Stage8Universal/Verification.txt`) is a full end-to-end cold build and audit run (cold-build worker-wall 16,445.7 s; full verification run wall time 1,120.50 s at 24 workers). The `D=512` record (`Stage8Universal/Verification.D512.txt`) was produced in staged cached batches (`LeavesD512 + AllBases`, `ProfileD512 + AllProfiles`, remaining `Analytic + Main`) followed by a cached full verification and axiom audit (`build_worker_wall_s=0.000`, wall time 21.55 s, `nonstandard=0`), not a single end-to-end cold build. `Stage7CClosure/` has no `Verification.txt` record; its verification is driven by `Stage7CClosure/verify.py`.

- **Stage 7C unconditional closure** (5,237 Lean 4.36.0 modules = 25 prerequisites + 5,212 Stage 7C modules, 122,460 audited declarations, `-DwarningAsError=true`; earlier all-rank and compact-operator bound $C < 1.09235112$, superseded numerically by Stage 8):

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/verify.py .lake/packages
  # Optional worker count (-j 1..32, default 12):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/verify.py .lake/packages -j 12
  ```

- **SchurPSD 48-module workspace** (34-module baseline + 14-module continuous-analysis bridge; prebuilt-olean audit & stage-6 scripts):

  ```bash
  bash studies/perdew-sun-exact-exchange/workspaces/SchurPSD/lean/verify_all.sh --log .lake/schur-audit.log
  bash studies/perdew-sun-exact-exchange/workspaces/SchurPSD/lean/verify_stage6_bridge.sh
  bash studies/perdew-sun-exact-exchange/workspaces/SchurPSD/lean/verify_stage6_cert.sh
  ```

- **Stage 7 bridge integer certificate replay**:

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage7BridgeRepair/replay_record.py \
    studies/perdew-sun-exact-exchange/evidence/SchurPSD/stage6_track_6a_break_0867/record_cert_0867.json
  ```

### Refined BMV Workspaces (`studies/refined-bmv-d3-m5/workspaces/`)

- **Phase 7 unconditional $d=3, m=5$, all $n \ge 1$ and continuum limit** (5,100 modules, 36,844 declarations, 42/42 boundary charts; uses its own isolated temporary `LEAN_PATH`, mutually exclusive with `studies/refined-bmv-d3-m5/workspaces/lean*`):

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/verify.py .lake/packages
  # Optional positional worker count (default 10):
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/verify.py .lake/packages 10
  ```

- **Unified runner for the `lean*` workspaces** (`core`, `r3`, `r5-sample`, `r5`, `alln`; optional `-j N`, default `2`):

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/verify.py core
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/verify.py r3
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/verify.py r5-sample
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/verify.py r5
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/verify.py alln
  ```

  Notes from `studies/refined-bmv-d3-m5/workspaces/verify.py`:
  - The `alln` profile requires `python-flint 0.9.0` and writes generated certificate modules under `.lake/bmv/generated/`.
  - On Linux hosts with `/proc/sys/vm/max_map_count < 75000`, install `bubblewrap` (`bwrap`) so large `alln` imports can run through `lean_alln_box/small_imports.py`.
  - Individual per-subdirectory `verify.sh` / `build.sh` entry points are also recorded in [`registry/workspaces.json`](../registry/workspaces.json).

- **Design-only / prototype directories (not production proofs):**
  - `studies/refined-bmv-d3-m5/workspaces/phase4a_design/` (`bash studies/refined-bmv-d3-m5/workspaces/phase4a_design/run_lean.sh PackedIdentity`)
  - `studies/refined-bmv-d3-m5/workspaces/phase5_design/` (`source_only`)
  - `studies/coupled-cluster-ccd/workspaces/stage10_design/` (`design_only`; `lean_skeletons/` contains intentional `sorry` placeholders)

---

## 6. Heavy Rooted Verifiers

These four suites live under `lean/Conjectures/` (root-namespaced) and provide dedicated build-and-audit drivers listed under `rooted_verifiers` in [`registry/workspaces.json`](../registry/workspaces.json):

### 1. Morse 8-Particle Global Optimality (`Morse8Lean`)

- **In-repository verification** (compiles the archived core modules plus dynamically generated separation and projection covers, then runs full `Lean.collectAxioms` audit):

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B lean/Conjectures/MorseAnd2DLJ/Morse8Lean/verify.py .lake/packages
  # Optional worker count (-j 1..16, default 1):
  PYTHONDONTWRITEBYTECODE=1 python3 -B lean/Conjectures/MorseAnd2DLJ/Morse8Lean/verify.py .lake/packages -j 8
  ```

- **Full 9,280-module regeneration** (requires external `morse3d` archive; see [Section 8](#8-external-certificate-archives-not-bundled-in-git)):

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B lean/Conjectures/MorseAnd2DLJ/Morse8Lean/verify.py \
    .lake/packages --archives "$MORSE8_ARCHIVES" --clusters "$MORSE3D_ROOT"
  ```

### 2. Universal Ionization Stage 9 Unconditional Bound ($N_c(Z) \le Z + 160\,Z^{6/7}$)

Compiles Stage 9 together with its read-only Stage 7 / Stage 8 dependencies in a temporary directory under `.lake/` and audits every declaration in `Conjectures.UniversalIonization.*`:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B lean/Conjectures/UniversalIonization/Stage9Unconditional67/verify.py .
# Optional worker count (--jobs N, default 4):
PYTHONDONTWRITEBYTECODE=1 python3 -B lean/Conjectures/UniversalIonization/Stage9Unconditional67/verify.py . --jobs 4
```

### 3. Coupled-Cluster Stages 1–9 (`CoupledCluster`, 277 modules)

Builds stale or missing modules among the 277 top-level `lean/Conjectures/CoupledCluster/CC*.lean` files (Stages 1–9) and runs an environment-level transitive axiom audit:

```bash
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh
# Force clean rebuild of all 277 modules + audit:
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh --rebuild
# Audit existing compiled oleans without recompiling:
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh --audit-only
```

(Stages 10, 11, and 12 — `Stage10Closure`, `Stage11CCSD`, `Stage12CCdeg` — are part of the root `Conjectures` Lake library and build directly via `lake build`.)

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

Every study's `paper/` directory under [`studies/<slug>/paper/`](../studies/) is a self-contained LaTeX package independent of the Lean toolchain:

```bash
cd studies/<slug>/paper
tectonic -X compile main.tex
```

For the full list of all 21 studies and their Lean mappings, see [`studies/README.md`](../studies/README.md).

---

## 8. External Certificate Archives (Not Bundled in Git)

Three research suites rely on large external certificate archives that exceed Git repository limits and are **not bundled** in this repository. All corresponding metadata manifests, soundness kernels, and audit logs are archived in-tree under `lean/` and `studies/*/evidence/`, and all three external dependencies are explicitly declared under `external_archives` in [`registry/workspaces.json`](../registry/workspaces.json):

| Archive | Manuscript | What IS in Git | What is EXTERNAL (not in Git) | Replay Command (once external archive is unpacked) |
|---|---|---|---|---|
| **`morse3d`** | [`studies/morse8-global-optimality/paper`](../studies/morse8-global-optimality/paper/) | 86 hand-written core Lean modules (3 shared foundation modules in `lean/Conjectures/MorseAnd2DLJ/` + 83 in `Morse8Lean/`), Python shard generators (`lean/Conjectures/MorseAnd2DLJ/Morse8Lean/`), 388 JSON summaries (`studies/morse8-global-optimality/evidence/morse8_data/`), and full kernel audit log (`studies/morse8-global-optimality/evidence/logs/phase15_kernel.log`). | Raw `morse3d` cluster and branch-and-bound certificate archives (`MORSE8_ARCHIVES`, `MORSE3D_ROOT`) needed to regenerate all 9,194 generated Lean shard modules (totaling 9,280 modules). | `PYTHONDONTWRITEBYTECODE=1 python3 -B lean/Conjectures/MorseAnd2DLJ/Morse8Lean/verify.py .lake/packages --archives "$MORSE8_ARCHIVES" --clusters "$MORSE3D_ROOT"` |
| **`lj2d`** | [`studies/lj2d-clusters-and-morse/paper`](../studies/lj2d-clusters-and-morse/paper/) | Lean soundness, rigidity, separation, and witness modules (`lean/Conjectures/MorseAnd2DLJ/`), SHA-256 certificate manifest (`studies/morse8-global-optimality/evidence/certificates/manifest.json`), and master report (`studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json`). | Raw `.json.gz` certificate bodies (`N4`–`N7`) and the external certifier binary/replay bundle. | External replay against `studies/morse8-global-optimality/evidence/certificates/manifest.json` (requires `certificate_bodies` and `external_certifier`). |
| **`lj8`** | [`studies/lj8-global-optimality/paper`](../studies/lj8-global-optimality/paper/) | Lean abstract soundness, separation, sparse-graph exclusion, and global-uniqueness assembly (`lean/Conjectures/LJ8GlobalMin/`), reference manifests (`studies/lj8-global-optimality/evidence/manifest/`), and solver-free exact-rational replay script (`studies/lj8-global-optimality/evidence/scripts/verify_all_non_cs.py`). | Unpacked certificate archive directory (`LJ8_ARCHIVE_ROOT`, containing `lj8_stage2` … `lj8_stage5` and `lj8_cs_localize_v5`), plus Python ≥ 3.11 with `numpy` and `scipy`. | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 nice -n 10 python3 -B studies/lj8-global-optimality/evidence/scripts/verify_all_non_cs.py --workers 8 --include-cs "$LJ8_ARCHIVE_ROOT/lj8_cs_localize_v5"` |
