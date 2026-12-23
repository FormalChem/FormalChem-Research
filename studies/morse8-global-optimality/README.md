# Unconditional Machine-Checked Proof of Global Optimality and Uniqueness for the Eight-Particle Three-Dimensional Morse Cluster at rho = 3

Unconditional machine-checked proof of global optimality and uniqueness for the eight-particle three-dimensional Morse cluster at $\rho = 3$. `Morse8.unique_unconditional` identifies the unique global minimizer modulo $\mathrm{E}(3) \times S_8$ as the $D_{2d}$-symmetric snub disphenoid.

- **Domain (chemlib):** `Structure`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`workspaces/Morse8Lean/`](workspaces/Morse8Lean/) · [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/)
- **Archived data:** `evidence/morse8_data/orbits/` (385 files, 286 MB) is archived in the tag `v3.0-pre-overhaul-archive`; see [`evidence/morse8_data/orbits.ARCHIVE.md`](evidence/morse8_data/orbits.ARCHIVE.md) for restore commands.
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The full in-kernel verification spans 9,280 modules (2,253,101 declarations, 336,127 exported theorems) with standard axioms only and zero external replay. Git archives the 86 hand-written core modules, generators, 388 JSON summaries and audit logs; full 9,280-module regeneration requires the external `morse3d` archive.

## Verify

Core-only verification (does not generate `CombinedResult` and does not check `unique_unconditional`; it checks the hand-written core modules and the separation/Gram covers):

```bash
python3 -B studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py .lake/packages
```

Full verification of `Morse8.unique_unconditional` requires the orbit data
`evidence/morse8_data/orbits/` (385 files, 286 MB; archived in tag
`v3.0-pre-overhaul-archive`, see [`evidence/morse8_data/orbits.ARCHIVE.md`](evidence/morse8_data/orbits.ARCHIVE.md))
and the external `morse3d` archive directories. Restore the orbit data first:

```bash
git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits
```

The archived layout recorded in `evidence/logs/phase15_kernel.log` is `wave49/results_m8_rho3/archives`
for `--archives` and `frozen_morse3d/results_base,results_m7_rho3` for `--clusters`:

```bash
python3 -B studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py .lake/packages \
  --archives /path/to/results_m8_rho3/archives \
  --clusters /path/to/morse3d \
  -j 8
```

`scripts/verify.py morse8-global-optimality` runs only the in-tree core command;
`--full-replay` checks the complete 385-file orbit set and the
`$MORSE8_ARCHIVES` / `$MORSE3D_ROOT` environment paths before running the full
replay. Without `orbits/`, `Morse8Lean/orbit_data.py` raises a
`FileNotFoundError` with the restore command.

## Contents

- `paper/` — 23-page manuscript source, bibliography and compiled `main.pdf`.
- `workspaces/Morse8Lean/` — 83 hand-written core Lean modules and the `verify.py` shard generator.
- `evidence/` — `m8_engine/` generators, `morse8_data/` JSON summaries (`cell_coefficients.json`, `orbit_coefficients.json`, `projection_coefficients.json` in tree; the 385-file `orbits/` shard set, 286 MB, is archived in tag `v3.0-pre-overhaul-archive` with sibling pointer `evidence/morse8_data/orbits.ARCHIVE.md`), `certificates/` and `logs/`; superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`workspaces/Morse8Lean/`](workspaces/Morse8Lean/) and [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/). The 2D cluster companion study is [`../lj2d-clusters-and-morse/`](../lj2d-clusters-and-morse/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
