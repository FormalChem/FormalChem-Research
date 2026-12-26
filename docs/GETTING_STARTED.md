# Getting Started

A five-minute path from opening the repository to verifying a result.

## 1. Read a study

Each directory under [`studies/`](../studies/) is one self-contained research study:

- `paper/main.pdf` — the compiled manuscript (643 pages across all 19 studies; each paper uses the unified `templates/formalchem-paper.sty` template).
- `README.md` — a one-page English landing page with the key result and verification command.
- `README.zh-CN.md` — a Chinese deep-dive guide.
- `evidence/` and `tools/` — verification artifacts and study-scoped Python tools, where present.

Start with the index in [`studies/README.md`](../studies/README.md), or with the highlighted
results on the [home page](../README.md#featured-highlights). For the full list including each
study's native Lean tree under `lean/FormalChemResearch/<Study>/`, measured scale, and verification
command, see [`docs/CATALOG.md`](CATALOG.md).

## 2. Verify one study

The uniform entry point is [`scripts/verify.py`](../scripts/verify.py), driven by
[`registry/studies.json`](../registry/studies.json) (schema v2):

```bash
python3 -B scripts/verify.py --list                      # all 19 studies grouped by chemlib domain
python3 -B scripts/verify.py lj2d-crystallization --dry-run
python3 -B scripts/verify.py perdew-sun-exact-exchange --dry-run
```

Without `--dry-run` the script runs the study's verification command(s) from the repository root.
Every study is a native module of the single root Lake library `FormalChemResearch`, so the
in-tree verification is a `lake build` of its `Main` and `Audit` modules plus a `#print axioms`
check:

```bash
python3 -B scripts/verify.py lj2d-crystallization --in-tree-only
python3 -B scripts/verify.py perdew-sun-exact-exchange --in-tree-only
python3 -B scripts/verify.py morse8-global-optimality --in-tree-only   # build + scripts/verify.py
```

`morse8-global-optimality` also registers a full 9,280-module replay (`--full-replay`), which
requires the ~10.7 GB Zenodo dataset `10.5281/zenodo.25580820`, the archived `orbits/` directory
(restored from tag `v3.0-pre-overhaul-archive`), and the environment variables `MORSE8_ARCHIVES`
and `MORSE3D_ROOT`.

Full Lean builds require the pinned toolchain (`leanprover/lean4:v4.36.0`) and prebuilt dependencies:

```bash
lake exe cache get
```

See [`docs/REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for every individual command, worker-count
option, archived workspace, and external certificate archive.

## 3. Check repository integrity (fast, no Lean)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py   # 19/19 Main.lean entry points
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms # layout, registries, links
```

`check_repo.py --skip-axioms` validates the 19 entry-point digests, every path in the
registries, archived-path declarations, the 19 study directories (PDFs, English and Chinese
READMEs), the native module mapping, the v3 paper checks that are **on by default** (19/19
`paper/formalchem-paper.sty` copies byte-identical to `templates/formalchem-paper.sty`, and 19/19
`paper/main.pdf` files with non-empty `Title` and a `FormalChem Collaboration` `Author` from
`pdfinfo`, which requires `poppler-utils`), zero broken relative links, zero case collisions,
zero tracked cache files, and zero TeX intermediates. `--require-v3-papers` is accepted as a
compatibility no-op; `--skip-v3-papers` skips the paper checks for debugging. Drop
`--skip-axioms` to also run the live Lean axiom audit of all 21 registered schema-v2 entries
(`upstream-audit`, `common`, and the 19 studies; 20 audit targets, 15,141 registered reports).

## 4. Build Lean libraries directly

[`lakefile.toml`](../lakefile.toml) declares one library `FormalChemResearch` with
`defaultTargets = ["FormalChemResearch"]`:

```bash
lake build FormalChemResearch                                  # build the whole 6,823-module library
lake build FormalChemResearch.MoharMedians.Main FormalChemResearch.MoharMedians.Audit
lake build FormalChemResearch.Common.Main
bash scripts/build_all.sh                                      # verify_axioms.sh --all-registered + no-build check
```

`bash scripts/build_all.sh` runs `scripts/verify_axioms.sh --all-registered` and then
`lake --wfail -q --no-build build FormalChemResearch`. Optional helpers:
`scripts/build_queue.sh` (bounded concurrency via `.lake/build-slots`) and
`scripts/v4_link_cache.sh` (links a worktree-local `.lake/packages` to a shared prebuilt
dependency cache when one is available).

## 5. Where things live

```text
studies/    19 self-contained studies (paper/, README.md, README.zh-CN.md, evidence/, tools/ in 3 studies)
lean/       Single root Lake library FormalChemResearch (6,823 modules: root aggregator, UpstreamAudit, Common/, 19 study trees)
templates/  formalchem-paper.sty, formalchem_figstyle.py, README.md (v3.0 publication standard)
docs/       This guide, CATALOG.md, ARCHITECTURE.md, REPRODUCIBILITY.md
registry/   studies.json, workspaces.json, formalization.yaml, statement_hashes.json (schema v2)
scripts/    verify.py, check_repo.py, check_statement_hashes.py, verify_axioms.sh, build_all.sh, build_queue.sh, v4_link_cache.sh
```

Every formalized result is checked with zero `sorry` and the standard axiom set
`{propext, Classical.choice, Quot.sound}` (or no axioms at all); each paper states its own trust
boundary (what is kernel-checked, what is certified by exact-arithmetic replay, and what is
proved analytically).

The repository tracks 7,438 files in total; `studies/` holds 566 files / 39.5 MB (Git tracked blob
size), and the tree contains 6,827 `.lean` files (6,823 under `lean/` and 4 generator sources under
`studies/morse8-global-optimality/evidence/m8_engine/Lean/`). The v3 tree with the former
`lean/Papers/`, `lean/ComparatorChallenges/`, `lean/Conjectures/`, `vendor/`, and per-study
`workspaces/` directories is preserved in the immutable tag `v3.2-legacy-archive` (`953dd5fb`);
three heavy non-root directories are archived in `v3.0-pre-overhaul-archive` (`cf85a86c`):
`studies/morse8-global-optimality/evidence/morse8_data/orbits/` (385 files),
`studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/` (3,768 files), and
`studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` (5,101 files); restore any one with
`git checkout <tag> -- <path> && git restore --staged <path>`. The complete pre-consolidation
snapshot of all 26 individual studies (including the 7 study directories absorbed by the 5
unified flagship monographs) is preserved in the immutable tag `v3.1-pre-consolidation-archive`
(`e5212f93`); recover any directory with
`git checkout v3.1-pre-consolidation-archive -- studies/<slug>`. Superseded drafts, exploratory
workspaces, and the historical audit archive are preserved in `v2.0-pre-cleanup-archive`
(`git checkout v2.0-pre-cleanup-archive -- <path>`); `v1.0-chemlib-v0.5.0-archive` holds the
pre-`chemlib@v0.9.0` snapshot. External certificate archives remain permanently available on
Zenodo (`10.5281/zenodo.25580820`, `10.5281/zenodo.25583006`, `10.5281/zenodo.25597237`, and
`10.5281/zenodo.25580806`).
