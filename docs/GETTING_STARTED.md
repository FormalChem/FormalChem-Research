# Getting Started

A five-minute path from opening the repository to verifying a result.

## 1. Read a study

Each directory under [`studies/`](../studies/) is one self-contained research study:

- `paper/main.pdf` — the compiled manuscript (643 pages across all 19 studies; each paper uses the unified `templates/formalchem-paper.sty` template).
- `README.md` — a one-page English landing page with the key result and verification command.
- `README.zh-CN.md` — a Chinese deep-dive guide.
- `evidence/`, `workspaces/`, and `tools/` — verification artifacts, standalone Lean developments, and study-scoped Python tools, where present.

Start with the index in [`studies/README.md`](../studies/README.md), or with the highlighted
results on the [home page](../README.md#featured-highlights). For the full list including the 8 foundational
`lean/Papers/` suites and the 8 `lean/ComparatorChallenges/`, see [`docs/CATALOG.md`](CATALOG.md).

## 2. Verify one study

The uniform entry point is [`scripts/verify.py`](../scripts/verify.py), driven by
[`registry/studies.json`](../registry/studies.json):

```bash
python3 -B scripts/verify.py --list                      # all 19 studies grouped by chemlib domain
python3 -B scripts/verify.py lj2d-crystallization --dry-run
python3 -B scripts/verify.py perdew-sun-exact-exchange --dry-run
```

Without `--dry-run` the script runs the study's verification command(s) from the repository root:

```bash
python3 -B scripts/verify.py lj2d-crystallization        # rooted verifier (Lean rebuild + axiom audit)
python3 -B scripts/verify.py perdew-sun-exact-exchange   # Stage 8 universal D=128 / D=512 and two-electron sharp-constant verifiers
python3 -B scripts/verify.py morse8-global-optimality    # Morse8Lean workspace verifier + audit
```

Full Lean builds require the pinned toolchain (`leanprover/lean4:v4.36.0`) and prebuilt dependencies:

```bash
lake exe cache get
```

See [`docs/REPRODUCIBILITY.md`](REPRODUCIBILITY.md) for every individual command, worker-count
option, and external certificate archive.

## 3. Check repository integrity (fast, no Lean)

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py   # 19/19 locked statements
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms # layout, registries, links
```

`check_repo.py --skip-axioms` validates the 19 statement-lock digests, every path in the
registries, the 19 study directories (PDFs, English and Chinese READMEs), the v3 paper checks
that are **on by default** (19/19 `paper/formalchem-paper.sty` copies byte-identical to
`templates/formalchem-paper.sty`, and 19/19 `paper/main.pdf` files with non-empty `Title` and a
`FormalChem Collaboration` `Author` from `pdfinfo`, which requires `poppler-utils`), zero broken
relative links, zero case collisions, and zero TeX intermediates. `--require-v3-papers` is accepted
as a compatibility no-op; `--skip-v3-papers` skips the paper checks for debugging. Drop
`--skip-axioms` to also run the live Lean axiom audit of all 1,118 registered
`verified_declarations` across 108 module groups (with 18 `audited_declarations` across 8 module
groups cataloged separately for the `statement_audited` entries).

## 4. Build Lean libraries directly

[`lakefile.toml`](../lakefile.toml) sets `defaultTargets = []`, so a bare `lake build` is a no-op.
Build explicit targets instead:

```bash
lake build Papers
lake build Conjectures.Mohar.General.MoharAllD
lake build ComparatorChallenges.ComplexBalancedGAC
bash scripts/build_all.sh          # GACPersistence + Papers + ComparatorChallenges + Conjectures
```

Standalone workspaces bundled inside studies use isolated `LEAN_PATH`s and their own runners; the
exact command for each is in `registry/studies.json` and printed by `scripts/verify.py --list`.

## 5. Where things live

```text
studies/    19 self-contained studies (paper/, README.md, README.zh-CN.md, evidence/, workspaces/, tools/)
lean/       Lean 4 sources: Papers/ (8), ComparatorChallenges/ (8), Conjectures/ (root library)
templates/  formalchem-paper.sty, formalchem_figstyle.py, README.md (v3.0 publication standard)
docs/       This guide, CATALOG.md, ARCHITECTURE.md, REPRODUCIBILITY.md
registry/   studies.json, workspaces.json, formalization.yaml, statement_hashes.json
scripts/    verify.py, check_repo.py, check_statement_hashes.py, verify_axioms.sh, build_all.sh, build_queue.sh
vendor/     Read-only third-party proof base (openai-math-persistence, Apache-2.0)
```

Every formalized result is checked with zero `sorry` and the standard axiom set
`{propext, Classical.choice, Quot.sound}`; each paper states its own trust boundary (what is
kernel-checked, what is certified by exact-arithmetic replay, and what is proved analytically).

The repository tracks 3,358 files in total; `studies/` holds 748 files / 42.9 MB (Git tracked blob size), and the tree
contains 2,681 `.lean` files (2,452 under `lean/`, 158 under `studies/`, 71 under `vendor/`).
Three heavy non-root directories are archived losslessly in the immutable tag
`v3.0-pre-overhaul-archive` (`cf85a86c`) with sibling `.ARCHIVE.md` pointers:
`studies/morse8-global-optimality/evidence/morse8_data/orbits/` (385 files),
`studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/` (3,768 files), and
`studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` (5,101 files); restore any one with
`git checkout v3.0-pre-overhaul-archive -- <path> && git restore --staged <path>` (see the
pointer for an isolated temporary-worktree recipe). The complete pre-consolidation snapshot of all
26 individual studies (including the 7 study directories absorbed by the 5 unified flagship
monographs) is preserved in the immutable tag `v3.1-pre-consolidation-archive` (`e5212f93`);
recover any directory with `git checkout v3.1-pre-consolidation-archive -- studies/<slug>`.
Superseded drafts, exploratory workspaces,
and the historical audit archive are preserved in `v2.0-pre-cleanup-archive`
(`git checkout v2.0-pre-cleanup-archive -- <path>`); `v1.0-chemlib-v0.5.0-archive` holds the
pre-`chemlib@v0.9.0` snapshot.
