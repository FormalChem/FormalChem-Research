# Reproducibility and Verification Guide

This document lists the exact, repository-local commands to reproduce kernel builds, axiom audits, entry-point-lock checks, per-study verifications, heavy replays, external certificate archives, and manuscript PDF compilations. All commands are intended to be run from the repository root unless otherwise noted.

---

## 1. Prerequisites and Toolchain Setup

- **Lean toolchain:** `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](../lean-toolchain), managed via `elan`).
- **Lean dependencies:** `mathlib@v4.36.0` (`fc4f59e5`), `chemlib@v0.29.0` (`cffec9b3`, [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib)), and `FormalChem@v0.6.3` (`f8c2089a`, [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)), pinned in [`lake-manifest.json`](../lake-manifest.json) and [`lakefile.toml`](../lakefile.toml).
- **Python:** Python 3.10+ (`PyYAML` required for `scripts/check_repo.py` and `scripts/verify_axioms.sh --all-registered`; Python 3.10 also requires `tomli`, while Python 3.11+ uses stdlib `tomllib`). Use `PYTHONDONTWRITEBYTECODE=1 python3 -B` to keep the checkout free of `__pycache__`.
- **PDF metadata checks:** `pdfinfo` from `poppler-utils` (required by the default-on v3 paper checks in `scripts/check_repo.py`).
- **Optional PDF builds:** `tectonic` (tested with `0.15.0`); the v3.0 publication standard lives in [`templates/`](../templates/) (`formalchem-paper.sty`, `formalchem_figstyle.py`, and [`templates/README.md`](../templates/README.md)).

Fetch pinned Lean dependencies (and the prebuilt Mathlib `.olean` cache, if available) on a fresh checkout:

```bash
lake exe cache get
```

On a build host that keeps a shared prebuilt dependency cache, the optional helper [`scripts/v4_link_cache.sh`](../scripts/v4_link_cache.sh) links a worktree-local `.lake/packages` to the shared store (`FORMALCHEM_V4_CACHE`, defaulting to the host's shared `v4_shared_packages_v029` directory). It checks that the store contains `chemlib`, `formalchem`, and `mathlib` `.olean` trees, refuses to link a store located inside the repository itself, and requires `.lake` and `.lake/build` to be real worktree-local directories. It is not needed for a fresh checkout using `lake exe cache get`.

---

## 2. Fast Integrity and Entry-Point-Lock Checks

### Entry-point lock verification (Python stdlib only)

Recomputes SHA-256 digests for all **19** `Main.lean` entry points pinned in [`registry/statement_hashes.json`](../registry/statement_hashes.json):

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py
```

Exits `0` only when all `19/19` digests match byte-for-byte. Pass `--manifest <path>` to verify against an alternate lock file.

### Repository structural integrity check

Verifies the 19 entry-point hashes, every path in [`registry/studies.json`](../registry/studies.json), [`registry/formalization.yaml`](../registry/formalization.yaml) and [`registry/workspaces.json`](../registry/workspaces.json), archived-path declarations, the 19 study directories (`paper/main.pdf`, `README.md`, `README.zh-CN.md`), the native module mapping (`Main.lean` / `Audit.lean` per study), the **default-on v3 paper checks** (19/19 `paper/formalchem-paper.sty` copies byte-identical to [`templates/formalchem-paper.sty`](../templates/formalchem-paper.sty), and 19/19 `paper/main.pdf` files with non-empty `Title` and a `FormalChem Collaboration` `Author` from `pdfinfo`; `paper_pages` in `registry/studies.json` is cross-checked against `pdfinfo` page counts), zero case-insensitive path collisions across `git ls-files`, zero tracked cache files, zero broken relative links in live documentation, zero TeX intermediates, valid `srcDir` entries in [`lakefile.toml`](../lakefile.toml), and (unless `--skip-axioms` is passed) the live `--all-registered` Lean axiom audit:

```bash
# Structural checks only (no Lean invocation; fast; includes v3 paper checks)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms

# Full check including the live Lean axiom audit of all 21 registered entries
# (schema v2: upstream-audit, common, and the 19 studies; 20 audit targets)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py
```

The v3 paper checks require `pdfinfo` (from `poppler-utils`) in `PATH`. `--require-v3-papers` is accepted as a compatibility no-op (the checks are on by default); `--skip-v3-papers` skips only the paper-style/metadata checks for debugging; `--skip-links` omits Markdown relative-link checking.

### Per-study verification entry point

[`scripts/verify.py`](../scripts/verify.py) reads [`registry/studies.json`](../registry/studies.json) (schema v2) and exposes every study's verification command(s) uniformly:

```bash
python3 -B scripts/verify.py --list                                     # all 19 studies grouped by chemlib domain
python3 -B scripts/verify.py lj2d-crystallization --dry-run             # print the exact command(s)
python3 -B scripts/verify.py lj2d-crystallization --in-tree-only        # run the in-tree verification
python3 -B scripts/verify.py morse8-global-optimality --full-replay     # full replay (checks archives/env first)
```

- `--in-tree-only` runs only the in-tree verification commands (skipping archived dependencies).
- `--full-replay` runs the registered `full_replay_commands`; it pre-checks every required archived directory and environment variable before starting the first command, and never reports partial success.
- `--in-tree-only` and `--full-replay` are mutually exclusive.
- Without flags, the script runs the in-tree commands plus any registered `archived_verify_commands`.

---

## 3. Root Lake Builds and Concurrency Control

[`lakefile.toml`](../lakefile.toml) declares version `4.0.0` and one root library `FormalChemResearch` (`srcDir = "lean"`, `roots = ["FormalChemResearch"]`, `globs = ["FormalChemResearch.*"]`, `defaultTargets = ["FormalChemResearch"]`), with `warningAsError = true`, `autoImplicit = false`, `relaxedAutoImplicit = false`, and `platformIndependent = true`.

### Build the whole library

```bash
lake build FormalChemResearch
```

This builds the complete 6,823-module library (root aggregator, `UpstreamAudit`, `Common/`, and the 19 study trees).

### Build and audit in one step

```bash
bash scripts/build_all.sh
```

This first runs `scripts/verify_axioms.sh --all-registered` (which builds `FormalChemResearch` together with all registered audit modules and checks every `#print axioms` report) and then runs `lake --wfail -q --no-build build FormalChemResearch`.

### Build an individual study or module

```bash
lake build FormalChemResearch.LJ2DCrystallization.Main FormalChemResearch.LJ2DCrystallization.Audit
lake build FormalChemResearch.PerdewSunFx.Main FormalChemResearch.PerdewSunFx.Audit
lake build FormalChemResearch.Common.Main
```

### Bounded concurrency wrapper

To cap concurrent Lean/Lake jobs across parallel shells via file locks in `.lake/build-slots`:

```bash
CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2 \
  scripts/build_queue.sh lake build FormalChemResearch.MoharMedians.Main
```

[`scripts/verify_axioms.sh`](../scripts/verify_axioms.sh) automatically routes itself through `scripts/build_queue.sh`.

---

## 4. Live Axiom and Statement-Equivalence Audit

[`scripts/verify_axioms.sh`](../scripts/verify_axioms.sh) imports compiled `.olean`s into `lake env lean --stdin`, checks that every requested declaration is owned by its stated module, rejects `axiom`, `unsafe`, and `partial` declarations, and verifies via `Lean.collectAxioms` that transitive dependencies lie strictly inside `{propext, Classical.choice, Quot.sound}`.

### Audit all registered declarations from `registry/formalization.yaml`

Audits all **21** schema-v2 entries (`upstream-audit`, `common`, and the 19 studies) through their registered `audit_module`s (`FormalChemResearch.UpstreamAudit`, `FormalChemResearch.Common.Audit`, and `FormalChemResearch.<Study>.Audit`). The 20 audit targets yield 15,141 registered `#print axioms` reports; the library as a whole contains 15,155 `#print axioms` directives (238 axiom-free, 14,917 standard only). The root library must be built first:

```bash
scripts/verify_axioms.sh --all-registered
```

### Audit specific declarations in a module

```bash
scripts/verify_axioms.sh --profile standard_only \
  FormalChemResearch.Common.Main \
  FormalChemResearch.Common.Main.<declaration>
```

### Audit declarations with definitional type equality against a statement module

Use `--statement-module <SpecModule>` to additionally verify `isDefEq` (at `.all` transparency, matching universe parameter arity) between each target declaration and its specification declaration (`TargetDecl=SpecDecl`, or `Decl` when both share the same name):

```bash
scripts/verify_axioms.sh --profile standard_only \
  --statement-module <SpecModule> <TargetModule> <TargetDecl>=<SpecDecl>
```

---

## 5. Per-Study Native Verification

All 19 studies are native modules of the root library; there are no standalone in-tree workspaces. Every study provides `lean/FormalChemResearch/<Study>/Main.lean` (public entry point) and `lean/FormalChemResearch/<Study>/Audit.lean` (`#print axioms` directives). The per-study command is:

```bash
lake build FormalChemResearch.<Study>.Main FormalChemResearch.<Study>.Audit
```

[`scripts/verify.py`](../scripts/verify.py) runs the same command and additionally parses the `#print axioms` reports in the build output against the study's `lean_targets`, rejecting any nonstandard axiom or missing report. For `morse8-global-optimality`, the in-tree verification also runs `python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py`. See [`docs/CATALOG.md`](CATALOG.md) for the exact module name, scale, and command of each study.

---

## 6. Heavy Replays and Archived Workspaces

### 1. Morse 8-Particle Global Optimality (`Morse8GlobalMin`)

- **In-tree verification** (default; compiles the in-tree 111-module core plus generated separation/Gram/fine covers and the 45 in-tree projection coefficient groups, then audits):

  ```bash
  lake build FormalChemResearch.Morse8GlobalMin.Main FormalChemResearch.Morse8GlobalMin.Audit
  PYTHONDONTWRITEBYTECODE=1 python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py
  # Optional worker count (-j/--jobs, default 8):
  PYTHONDONTWRITEBYTECODE=1 python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py --jobs 8
  ```

  In v4 this in-tree path has been verified with 113 generated dynamic cover shards and with the archived orbit shard samples `7_0.json` (19 modules) and `8_390.json` (chunked subtree `Orbit8_390_RRRLLLLLR`), which were compiled and audited. `--sample-orbit PATH` emits and compiles one archived orbit JSON as a semantic exclusion shard.

- **Full 9,280-module regeneration (`--full-replay`):** rebuilds `Morse8.unique_unconditional` end to end in the Lean kernel (all 9,194 shards regenerated; 9,280 modules in total). **Execution status in v4: `not_run`** — the full 10.7 GB Zenodo dataset replay (`doi:10.5281/zenodo.25580820`) has not been rerun in this v4 release; the original full replay record is retained in the v3 archive, and no end-to-end `unique_unconditional` claim is made for v4. The v4 replay entry point is implemented and pre-checks its inputs. It requires:
  1. The open-access (CC-BY-4.0) Zenodo dataset **`10.5281/zenodo.25580820`**, `morse8_certificates_v1.tar.zst` (10,710,694,065 bytes, about 10.7 GB; 1,093 files: 545 M8 certificate archives, 48 cluster files, the 385 orbit files, sources, and generators);
  2. The archived orbit directory `studies/morse8-global-optimality/evidence/morse8_data/orbits/` (385 files), restored from the immutable tag `v3.0-pre-overhaul-archive`:

     ```bash
     git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits
     ```

  3. The environment variables `MORSE8_ARCHIVES` and `MORSE3D_ROOT` pointing into the unpacked dataset.

  Then run either the repository driver or the study script directly:

  ```bash
  export MORSE3D_ROOT="$M/morse3d" MORSE8_ARCHIVES="$M/morse3d/results_m8_rho3/archives"
  PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verify.py morse8-global-optimality --full-replay

  PYTHONDONTWRITEBYTECODE=1 python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py \
    --full-replay --archives "$MORSE8_ARCHIVES" --clusters "$MORSE3D_ROOT" --jobs 8
  ```

  `--partial-m8-only` explicitly allows an M8-only partial replay and never reports it as complete. Without `orbits/`, the in-tree driver reports the missing directory and its restore command.

### 2. Lennard-Jones LJ8 / LJ9 (`LJ8GlobalMin`)

- **In-tree verification:** `lake build FormalChemResearch.LJ8GlobalMin.Main FormalChemResearch.LJ8GlobalMin.Audit` builds the full LJ8 kernel development (`Pure3DLJ8`) and the LJ9 conditional soundness assembly. Part II (`LJ9`) takes an explicit `Replay` hypothesis; no `Replay` term is constructed in the kernel. The top-level `LJ9.lean` imports Part I's `Assembly` and `SubclusterFloors` (transitively `UnconditionalSubclusters`) and discharges the deletion bound in Lean (`lj9_l8_floor`, `deletion_bound_with_lj8`, and `lj9_deletion_bound_v4_unconditional` in `Replay/Unconditional.lean.in`), whereas the five-file `Unconditional/LJ9/` layer does not import Part I.

- **Part I independent 1,055-tree replay (`Replay/verify.py`):** the untrusted generator emits Lean proof terms from the public CC-BY-4.0 Zenodo archive **`10.5281/zenodo.25583006`** (`lj8_certificates_v2.tar.gz`, 177,329,224 bytes, 1,080 files including `README.md`, `LICENSE`, and `SHA256SUMS.txt`), and the real Lean 4.36.0 kernel re-checks every generated row, scalar bound, residual, split, and leaf. **In v4 this replay has been run end to end and passed:** coverage **1,055/1,055** trees (8,597 nodes, 4,826 leaves, 3,771 splits), 2,034 source modules in the clean replay root (1,636 tree shards plus batches, `AllNonCandidate`, `Unconditional`, and `Audit`), and an incremental audit of the combined v4 entries reports **2,061 modules / 166,688 declarations** with standard axioms only (`{propext, Classical.choice, Quot.sound}`) and zero runtime dependencies. This is Part I (3D LJ8) only and is kept strictly separate from Part II. Requires Python 3.10+, NumPy, SciPy, and Lean `v4.36.0`:

  ```bash
  PYTHONDONTWRITEBYTECODE=1 python3 -B lean/FormalChemResearch/LJ8GlobalMin/Replay/verify.py \
    /path/to/lj8_certificates_v2 /fresh/external/path \
    --packages /path/to/checkout/.lake/packages -j 16
  # Use --sample to stop after the sample trees, skipping the final assembly and audit.
  ```

  The reference independent cross-check on the unpacked Zenodo archive uses `python3 -B -I -S verify_lj8_all.py` (pure Python standard library; 434.69 s with 16 workers, 0 failures, 0 open leaves).

- **Part II LJ9 pure-stdlib exact-rational replay:** Part II remains a separate tier. The Lean `LJ9.lean` theorem `lj9_global_optimality_and_uniqueness` explicitly takes the `Replay` interface as its premise; no `Replay` term is constructed in the kernel. The dense exact-rational certificates are checked outside the kernel by the public Zenodo archive **`10.5281/zenodo.25597237`** (`lj9_certificates_v1.tar.gz`, 7,614,244,977 bytes, about 7.09 GiB, distributed as 29 parts of 256 MiB plus a SHA-256 file; 27,382 extracted files; 109,176 certificates), discharged by `verify_lj9.py`, which requires only Python 3.10+ on a Unix-like system with assertions enabled (no NumPy, SciPy, Clarabel, GPU, or network access):

  ```bash
  env -i CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -B -I -S verify_lj9.py --workers 32
  ```

- **Registered external replay entry:** `studies/lj8-global-optimality/evidence/scripts/verify_all_non_cs.py` and `verify_cs_v5.py` are listed under `external_archives` in [`registry/workspaces.json`](../registry/workspaces.json):

  ```bash
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 nice -n 10 \
    python3 -B studies/lj8-global-optimality/evidence/scripts/verify_all_non_cs.py \
    --workers 8 --include-cs "$LJ8_ARCHIVE_ROOT/lj8_cs_localize_v5"
  ```

  Reference manifests and archived reports remain in tree under `studies/lj8-global-optimality/evidence/manifest/`.

### 3. Perdew–Sun Exact-Exchange (`PerdewSunFx`)

- **In-tree verification:** the v4 `FormalChemResearch.PerdewSunFx` tree contains 1,235 modules (87,134 lines, 6,905 theorems, 6,781 `#print axioms` reports, 9 axiom-free). The v4 root-library unconditional result is the **$D=128$** bound: $C < 1.091996806736$, $C/2^{1/3} < 0.866718439880 < 0.867$, $F_x < 1.173526710847 < 1.174$, together with the exact two-electron sharp constant $C_2 = C_1 > 1.091817185$:

  ```bash
  lake build FormalChemResearch.PerdewSunFx.Main FormalChemResearch.PerdewSunFx.Audit
  ```

- **Archived v3 `Stage8Universal` workspace (tighter $D=512$ companion):** the tighter $D=512$ constants ($C < 1.091839549855$, $F_x < 1.173357712963$) are the v3 high-resolution companion, archived in the immutable tag `v3.0-pre-overhaul-archive` (3,585-module closure, 3,768 files / 92 MB; the archived D512 module set is 3,555 modules) and **not replayed in v4** (`v4_replay: not_run`). The verification records remain in tree at `studies/perdew-sun-exact-exchange/evidence/Stage8Universal/Verification.txt` (`D=128`) and `Verification.D512.txt` (`D=512`). Restore first if replaying the v3 workspace:

  ```bash
  git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify.py .lake/packages
  PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify_d512.py .lake/packages -j 6
  ```

  The v3 `SchurPSD`, `Stage8N2Sharp`, and `Stage7CClosure` workspaces are preserved in the immutable tag `v3.2-legacy-archive`.

### 4. Refined BMV Workspace (`refined-bmv-d3-m5`)

The v3 Phase 7 unconditional $d=3, m=5$ workspace (`Phase7D3M5AllN`, 5,100 modules, 42/42 boundary charts) is archived in the immutable tag `v3.0-pre-overhaul-archive` (5,101 files / 33 MB). The v4 study is verified natively through `lake build FormalChemResearch.RefinedBMV.Main FormalChemResearch.RefinedBMV.Audit`. To replay the v3 workspace:

```bash
git checkout v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN && git restore --staged studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN
PYTHONDONTWRITEBYTECODE=1 python3 -B studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/verify.py .lake/packages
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

Three research suites rely on large external certificate archives that exceed Git repository limits and are **not bundled** in this repository. All corresponding metadata manifests, soundness kernels, and audit logs are archived in-tree under `lean/FormalChemResearch/` and `studies/*/evidence/`, and all three external dependencies are explicitly declared under `external_archives` in [`registry/workspaces.json`](../registry/workspaces.json):

| Archive | Manuscript | What IS in Git | What is EXTERNAL (not in Git) | Replay Command (once external archive is unpacked) |
|---|---|---|---|---|
| **`morse3d`** | [`studies/morse8-global-optimality/paper`](../studies/morse8-global-optimality/paper/) | 111 native modules under `lean/FormalChemResearch/Morse8GlobalMin/` (including `Main.lean`, `Audit.lean`, `Full/`, and the `scripts/` generators), core coefficient JSON files (`studies/morse8-global-optimality/evidence/morse8_data/`), certificate manifests (`studies/morse8-global-optimality/evidence/certificates/`), and kernel audit logs (`studies/morse8-global-optimality/evidence/logs/`). The 385-file `orbits/` directory is archived in `v3.0-pre-overhaul-archive`. | The open-access (CC-BY-4.0) Zenodo dataset `10.5281/zenodo.25580820` (`morse8_certificates_v1.tar.zst`, 10,710,694,065 bytes, about 10.7 GB; 545 M8 certificate archives, 48 cluster files, 385 orbit files), needed to regenerate all 9,194 generated Lean shard modules (9,280 modules in total). | `PYTHONDONTWRITEBYTECODE=1 python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py --full-replay --archives "$MORSE8_ARCHIVES" --clusters "$MORSE3D_ROOT" --jobs 8` (or `python3 -B scripts/verify.py morse8-global-optimality --full-replay`) |
| **`lj2d`** | [`studies/lj2d-crystallization/paper`](../studies/lj2d-crystallization/paper/) (2D LJ clusters and surface energy were merged into `lj2d-crystallization`; pre-consolidation snapshot in `v3.1-pre-consolidation-archive`) | 760 native modules under `lean/FormalChemResearch/LJ2DCrystallization/` (including `Main.lean`, `Audit.lean`), SHA-256 certificate manifest (`studies/morse8-global-optimality/evidence/certificates/manifest.json`), and master report (`studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json`); Zenodo `10.5281/zenodo.25580806` is retained as an independent cross-check. | Raw `.json.gz` certificate bodies (`N4`–`N7`) and the external certifier binary/replay bundle. | External replay against `studies/morse8-global-optimality/evidence/certificates/manifest.json` (requires `certificate_bodies` and `external_certifier`). |
| **`lj8`** | [`studies/lj8-global-optimality/paper`](../studies/lj8-global-optimality/paper/) | 465 native modules under `lean/FormalChemResearch/LJ8GlobalMin/` (including `Main.lean`, `Audit.lean`, `Unconditional/`, and `Replay/` with `verify.py`), reference manifests (`studies/lj8-global-optimality/evidence/manifest/`), and replay scripts (`studies/lj8-global-optimality/evidence/scripts/verify_all_non_cs.py`, `verify_cs_v5.py`). | Unpacked certificate archive directories (`LJ8_ARCHIVE_ROOT` with `lj8_stage2` … `lj8_stage5` and `lj8_cs_localize_v5`; Zenodo `10.5281/zenodo.25583006`, CC-BY-4.0 `lj8_certificates_v2.tar.gz`, 177,329,224 bytes; and the LJ9 archive `10.5281/zenodo.25597237`, 7,614,244,977 bytes), plus Python ≥ 3.11 with `numpy` and `scipy` for the non-CS/CS replay driver. | `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 nice -n 10 python3 -B studies/lj8-global-optimality/evidence/scripts/verify_all_non_cs.py --workers 8 --include-cs "$LJ8_ARCHIVE_ROOT/lj8_cs_localize_v5"`; for the 1,055-tree Lean replay see Section 6.2 (`lean/FormalChemResearch/LJ8GlobalMin/Replay/verify.py`). |
