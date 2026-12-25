# Unconditional Machine-Checked Proof of Global Optimality and Uniqueness for the Eight-Particle Three-Dimensional Morse Cluster at rho = 3

Unconditional machine-checked proof of global optimality and uniqueness for the eight-particle three-dimensional Morse cluster at $\rho = 3$. `Morse8.unique_unconditional` identifies the unique global minimizer modulo $\mathrm{E}(3) \times S_8$ as the $D_{2d}$-symmetric snub disphenoid.

- **Domain (chemlib):** `Structure`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`workspaces/Morse8Lean/`](workspaces/Morse8Lean/) · [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/)
- **Archived data:** `evidence/morse8_data/orbits/` (385 files, 286 MB) is archived in the tag `v3.0-pre-overhaul-archive`; see [`evidence/morse8_data/orbits.ARCHIVE.md`](evidence/morse8_data/orbits.ARCHIVE.md) for restore commands.
- **Certificate archive (Zenodo):** [doi:10.5281/zenodo.25580820](https://doi.org/10.5281/zenodo.25580820), `morse8_certificates_v1.tar.zst` (10,710,694,065 bytes; 545 M8 certificate archives and 385 orbit files), needed only for `--full-replay`; see [Verify](#verify).
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The full in-kernel verification spans 9,280 modules (2,253,101 declarations, 336,127 exported theorems) with standard axioms only and zero external replay. The proof uses 56,487 distinct projected-force quadratic certificates: 56,426 in the orbit-tree census (55,908 octamer, 518 septet), plus 33 octamer root-level certificates, 14 quadratic cells for $G_{8752}$, and 12 root-level plus 2 cell septet certificates. Git archives the 86 hand-written core modules, generators, 388 JSON summaries and audit logs; the certificate data for full 9,280-module regeneration are deposited at Zenodo ([doi:10.5281/zenodo.25580820](https://doi.org/10.5281/zenodo.25580820)).

## Verify

Default core-only verification (does not generate `CombinedResult` and does not check `unique_unconditional`; it checks the hand-written core modules and the separation/Gram covers):

```bash
python3 -B studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py .lake/packages
```

Full verification (`--full-replay`) rebuilds `Morse8.unique_unconditional` end to end in the Lean kernel (all 9,194 shards regenerated; 9,280 modules in total). It needs the certificate data deposited as the open-access (CC-BY-4.0) Zenodo dataset [doi:10.5281/zenodo.25580820](https://doi.org/10.5281/zenodo.25580820) (<https://zenodo.org/records/25580820>):

| Item | Value |
|---|---|
| File | `morse8_certificates_v1.tar.zst` (single file) |
| Size | 10,710,694,065 bytes |
| MD5 | `96781ffd452b1d91c9654d0de53bd26f` |
| SHA-256 | `da911b217d50b2851963f2eafb29759274853c1891b28d0eb40d7f46dfb80fae` |
| Contents | 1,093 files: 545 M8 certificate archives (`morse3d/results_m8_rho3/archives/`, 10,492,616,750 bytes); 48 cluster files for the critical boxes and seven-point census (`morse3d/results_base/` 3, `morse3d/results_m7_rho3/` 45); 385 orbit files (byte-identical to tag `v3.0-pre-overhaul-archive`); `Morse8Lean/` sources and generators; 3 shared foundation modules; `m8_engine/` sources; 3 coefficient JSON files; `lean-toolchain` and `lake-manifest.json`; `SHA256SUMS.txt` |

Run from the root of a clean checkout with prebuilt Mathlib in `.lake/packages`:

```bash
Z=$HOME/morse8-zenodo; F=morse8_certificates_v1.tar.zst; mkdir -p "$Z"
H=da911b217d50b2851963f2eafb29759274853c1891b28d0eb40d7f46dfb80fae
curl -fL -o "$Z/$F" \
  "https://zenodo.org/api/records/25580820/files/$F/content"
echo "$H  $Z/$F" | sha256sum -c -
tar --zstd -xf "$Z/$F" -C "$Z"
(cd "$Z/morse8_certificates_v1" && sha256sum --quiet -c SHA256SUMS.txt)
O=studies/morse8-global-optimality/evidence/morse8_data/orbits
git checkout v3.0-pre-overhaul-archive -- "$O" && git restore --staged "$O"
M=$Z/morse8_certificates_v1/morse3d
export MORSE3D_ROOT="$M" MORSE8_ARCHIVES="$M/results_m8_rho3/archives"
python3 -B scripts/verify.py morse8-global-optimality --full-replay
```

`scripts/verify.py morse8-global-optimality` without flags runs only the in-tree core command; `--full-replay` first checks the complete 385-file orbit set and the `$MORSE8_ARCHIVES` / `$MORSE3D_ROOT` paths, then runs `verify.py .lake/packages --archives "$MORSE8_ARCHIVES" --clusters "$MORSE3D_ROOT" -j 8`. Without `orbits/`, `Morse8Lean/orbit_data.py` raises a `FileNotFoundError` with the restore command.

The unpacked archive contains all required study sources and certificate/orbit data (only the prebuilt Mathlib `.lake/packages` comes from a local Lean checkout); the command in the Zenodo record runs from the unpacked directory:

```bash
cd "$HOME/morse8-zenodo/morse8_certificates_v1"
python3.12 -B studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py \
  /path/to/FormalChem-Research/.lake/packages \
  --archives morse3d/results_m8_rho3/archives --clusters morse3d -j 1
```

## Contents

- `paper/` — 24-page manuscript source, bibliography and compiled `main.pdf`.
- `workspaces/Morse8Lean/` — 83 hand-written core Lean modules and the `verify.py` shard generator.
- `evidence/` — `m8_engine/` generators, `morse8_data/` JSON summaries (`cell_coefficients.json`, `orbit_coefficients.json`, `projection_coefficients.json` in tree; the 385-file `orbits/` shard set, 286 MB, is archived in tag `v3.0-pre-overhaul-archive` with sibling pointer `evidence/morse8_data/orbits.ARCHIVE.md`), `certificates/` and `logs/`; superseded `paper_archive/` drafts are preserved in the tag `v2.0-pre-cleanup-archive`.

## See also

Lean sources: [`workspaces/Morse8Lean/`](workspaces/Morse8Lean/) and [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/). The 2D cluster companion material is integrated into the consolidated [`../lj2d-crystallization/`](../lj2d-crystallization/) study (2D LJ clusters $N = 4..7$ merged into `lj2d-crystallization`; pre-consolidation snapshot in `v3.1-pre-consolidation-archive`).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
