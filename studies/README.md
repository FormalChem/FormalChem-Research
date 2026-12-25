# Research Studies (26)

`studies/` hosts the 26 self-contained research studies of FormalChem-Research — **772 tracked files / 43.7 MB** (Git tracked blob size), **633 compiled paper pages** in total. Each `studies/<slug>/` directory bundles a compiled paper (`paper/main.pdf`, on the unified `templates/formalchem-paper.sty` template), an English landing page (`README.md`), a Chinese deep-dive guide (`README.zh-CN.md`), and — where present — verification `evidence/`, standalone Lean `workspaces/`, and study-scoped Python `tools/` (`dynamic-electrocatalysis`, `fancher-horowitz-tur`, `mechanism-falsification`, `mlip-mechanism-faithfulness`).

- **Browse all 26 studies by `chemlib` domain:** see the tables on the repository
  [home page](../README.md#research-studies-26) and the
  [Chinese home page](../README.zh-CN.md#research-studies-26).
- **Full catalog** (studies, foundational `lean/Papers/` suites, `lean/ComparatorChallenges/`
  statement targets, and open targets): [`docs/CATALOG.md`](../docs/CATALOG.md).
- **Publication standard and figure conventions:** [`templates/README.md`](../templates/README.md)
  (`templates/formalchem-paper.sty`, `templates/formalchem_figstyle.py`).
- **Per-study verification commands:** `python3 -B scripts/verify.py --list`.
- **Getting started:** [`docs/GETTING_STARTED.md`](../docs/GETTING_STARTED.md).
- **Integrity checks:** `scripts/check_repo.py` validates by default that all 26
  `paper/formalchem-paper.sty` copies are byte-identical to `templates/formalchem-paper.sty`
  and that all 26 `paper/main.pdf` files carry non-empty `Title` and a `FormalChem Collaboration`
  `Author` in `pdfinfo` metadata (`--require-v3-papers` remains a compatibility no-op;
  `--skip-v3-papers` skips the check for debugging).
- **Archived heavy directories:** three non-root directories are preserved losslessly in the
  immutable tag `v3.0-pre-overhaul-archive` with sibling `.ARCHIVE.md` pointers:
  `morse8-global-optimality/evidence/morse8_data/orbits/`,
  `perdew-sun-exact-exchange/workspaces/Stage8Universal/`, and
  `refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/`. Restore any of them with
  `git checkout v3.0-pre-overhaul-archive -- <path> && git restore --staged <path>`; see each
  pointer for the exact command and an isolated temporary-worktree alternative.
