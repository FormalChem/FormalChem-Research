# Research Studies (19)

`studies/` hosts the 19 self-contained research studies of FormalChem-Research — **748 tracked files / 42.9 MB** (Git tracked blob size), **643 compiled paper pages** in total. Each `studies/<slug>/` directory bundles a compiled paper (`paper/main.pdf`, on the unified `templates/formalchem-paper.sty` template), an English landing page (`README.md`), a Chinese deep-dive guide (`README.zh-CN.md`), and — where present — verification `evidence/`, standalone Lean `workspaces/`, and study-scoped Python `tools/` (3 studies: `electrocatalysis-limits` — including the absorbed `dynamic_electrocatalysis` and `mechanism_falsify` tools — `fancher-horowitz-tur`, and `mlip-mechanism-faithfulness`).

The 19 studies are the refined result of consolidating 26 prior studies through 5 unified flagship monographs. The complete pre-consolidation snapshot of all 26 individual studies (including the 7 absorbed study directories) is preserved losslessly in the immutable tag `v3.1-pre-consolidation-archive` (`e5212f93`); recover any directory with `git checkout v3.1-pre-consolidation-archive -- studies/<slug>`.

- **Browse all 19 studies by `chemlib` domain:** see the tables on the repository
  [home page](../README.md#research-studies-19) and the
  [Chinese home page](../README.zh-CN.md#research-studies-19).
- **Full catalog** (studies, foundational `lean/Papers/` suites, `lean/ComparatorChallenges/`
  statement targets, and open targets): [`docs/CATALOG.md`](../docs/CATALOG.md).
- **Publication standard and figure conventions:** [`templates/README.md`](../templates/README.md)
  (`templates/formalchem-paper.sty`, `templates/formalchem_figstyle.py`).
- **Per-study verification commands:** `python3 -B scripts/verify.py --list`.
- **Getting started:** [`docs/GETTING_STARTED.md`](../docs/GETTING_STARTED.md).
- **Integrity checks:** `scripts/check_repo.py` validates by default that all 19
  `paper/formalchem-paper.sty` copies are byte-identical to `templates/formalchem-paper.sty`
  and that all 19 `paper/main.pdf` files carry non-empty `Title` and a `FormalChem Collaboration`
  `Author` in `pdfinfo` metadata (`--require-v3-papers` remains a compatibility no-op;
  `--skip-v3-papers` skips the check for debugging).
- **Archived heavy directories:** three non-root directories are preserved losslessly in the
  immutable tag `v3.0-pre-overhaul-archive` with sibling `.ARCHIVE.md` pointers:
  `morse8-global-optimality/evidence/morse8_data/orbits/`,
  `perdew-sun-exact-exchange/workspaces/Stage8Universal/`, and
  `refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/`. Restore any of them with
  `git checkout v3.0-pre-overhaul-archive -- <path> && git restore --staged <path>`; see each
  pointer for the exact command and an isolated temporary-worktree alternative.
- **Consolidation archive:** the 7 study directories absorbed by the 5 flagship monographs
  (`ccsd-complete-intersection`, `dynamic-electrocatalysis`, `fancher-horowitz-conjecture-c`,
  `lj2d-clusters-and-morse`, `lj2d-surface-energy`, `lj9-global-optimality`,
  `mechanism-falsification`) are preserved losslessly in the immutable tag
  `v3.1-pre-consolidation-archive` (`e5212f93`); restore any of them with
  `git checkout v3.1-pre-consolidation-archive -- studies/<slug> && git restore --staged studies/<slug>`.
