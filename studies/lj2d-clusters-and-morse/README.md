# Rigorous Global Optimality and Uniqueness of Two-Dimensional Untruncated Lennard-Jones Clusters for N = 5, 6, 7 via Exact Spectral Gram Relaxations

Existence and uniqueness (modulo E(2) × S_N) of the global minimizer of planar untruncated (12,6) Lennard-Jones clusters for N = 4, 5, 6, 7 are proved in the Lean 4.36.0 kernel without conditions. The eight top-level theorems `MorseAnd2DLJ.ljN_global_minimizer_exists` and `MorseAnd2DLJ.ljN_global_minimizer_unique` (N = 4, 5, 6, 7) have no hypotheses beyond their statements and depend only on `[propext, Classical.choice, Quot.sound]`: no `sorry`, no `native_decide`, no external replay. The 198 exact-rational replay certificates are public on Zenodo ([10.5281/zenodo.25580806](https://doi.org/10.5281/zenodo.25580806); 198/198 matched, 0 failures) and serve as an independent cross-check outside the trusted base.

- **Domain (chemlib):** `Structure`
- **Verification:** Lean kernel (unconditional); archived exact-rational replay as independent cross-check
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/)
- **Certificate archive:** Zenodo DOI [10.5281/zenodo.25580806](https://doi.org/10.5281/zenodo.25580806), `lj2d_certificates_v1.tar.gz` (215 files, 40,963,937 B; SHA-256 `7cd5e61626ab40ca848be9c693b0005a4722b25c5e2f00c24ef79e19eb101839`)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

For each N ∈ {4, 5, 6, 7} the kernel proves, in namespace `MorseAnd2DLJ`:

- `ljN_global_minimizer_exists`: some collision-free configuration X is a global minimizer of `ljEnergy 2 N` and satisfies E_N(X) ≤ U_N;
- `ljN_global_minimizer_unique`: any two global minimizers are `congruent` (a relabeling of the particles followed by a rigid motion of the plane).

Minimality is quantified over `CollisionFree` configurations, because Mathlib sets 0⁻¹ = 0. For N = 7 the kernel also proves `lj7_global_minimizer_shape` (every global minimizer is congruent to the centered regular hexagon `Seven.reference`), `lj7_hexagon_energy` (E_7* = −149827467/11952857 at the hexagon) and `lj7_energy_lower_bound`.

The priority claim is restricted to N = 5, 6, 7. N = 4 was proved by Luo (arXiv:2611.16990) and is re-proved here only to keep the lower-bound chain L_3 → L_4 → L_5 → L_6 → L_7 free of external constants. For N = 5, 6 the C_s label describes the numerical reference geometry. The 160-bit Krawczyk widths 5.70 × 10⁻²⁴ (N = 5) and 3.65 × 10⁻²¹ (N = 6) come from the archive replay; Lean proves the rational enclosures in the table below.

| Quantity (paper Table 5) | N = 4 | N = 5 | N = 6 | N = 7 |
|---|---|---|---|---|
| Module of `_exists` / `_unique` | `LJ4Complete` / same | `LJ5Complete.Attainment` / `LJ5Unique` | `LJ6Complete.Attainment` / `LJ6Complete` | `LJ7Complete.Attainment` / `LJ7Complete` |
| Weak-graph classes / after deletion | 2 / 2 | 8 / 7 | 54 / 42 | 374 / 143 |
| Exclusions proved in Lean | 1 | 6 | 41 | 142 |
| Candidate weak graph | pairs {(0,1)} | mask 21 | mask 685 | mask 43,868 |
| Rigid-slice dimension 2N − 3 | 5 | 7 | 9 | 11 (`Seven.slice_dimension`) |
| Lower bound on E_N | −5073420859/10⁹ | −1435604751/(2·10⁸) | −187165487/(2·10⁷) | −149827467/11952857 (exact) |
| Witness ceiling U_N | −101468417169/(2·10¹⁰) | −717802375449/10¹¹ | −935827434899/10¹¹ | −1253486651767/10¹¹ |
| Modules in closure / new | 27 / 27 | 84 / 57 | 213 / 129 | 584 / 371 |
| Lines in closure / new | 11,430 / 11,430 | 16,096 / 4,666 | 62,951 / 46,855 | 125,116 / 62,165 |

The lower bound holds for every collision-free configuration and the ceiling for the minimizer returned by `ljN_global_minimizer_exists`. Module and line counts cover the `Conjectures.MorseAnd2DLJ` modules in the import closure of the four top-level modules (Mathlib excluded; the three foundation modules are counted under N = 4). The rigid-slice dimension is a Lean theorem only for N = 7.

All 190 non-candidate weak graphs are excluded in the kernel. 171 exclusions (N = 4: 1; N = 5: masks 0, 1, 3; N = 6: 25; N = 7: 142) state the archived branch-and-bound trees (and, where used, the archived row weights) as Lean literals, prove every row they use valid, and close each leaf with `decide`, `norm_num` and `linarith`. The other 19 (N = 5: masks 19, 20, 28; N = 6: 16 graphs) are direct inequalities that use no archive data. The Lean proof does not read the archive.

Separation and diameter: the paper's Lemma 5 is stated for every stationary point of the sublevel set and is replayed by the archive. Lean proves r_min ≥ 2237/2500 and diameter ≤ 443/256 for every collision-free X with E_4(X) ≤ U_4 (`lj4_sublevel_bounds`); for N = 5, 6, 7 it proves r_min ≥ 2237/2500 only for global minimizers (`GlobalMinimizer`), with diameter ≤ 589/256, 1373/512 and 12/5 (`lj5_global_minimizer_bounds`, `lj6_global_minimizer_bounds`, `Seven.diameter_bound`; the archive value for N = 7 is 1225/512). The candidate masks 1, 21, 685, 43,868 have 1, 3, 6, 9 weak edges.

The companion Morse module `MorseSeparationAndTransition.lean` in the same directory is not in the import closure of the four top-level modules. None of the Lean results above concerns three-dimensional Morse clusters; the paper mentions them only in its outlook.

## Verify

From the repository root (paper §5):

```bash
lake build Conjectures.MorseAnd2DLJ.LJ4Complete \
  Conjectures.MorseAnd2DLJ.LJ5Unique \
  Conjectures.MorseAnd2DLJ.LJ6Complete \
  Conjectures.MorseAnd2DLJ.LJ7Complete
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ4Complete \
  MorseAnd2DLJ.lj4_global_minimizer_exists \
  MorseAnd2DLJ.lj4_global_minimizer_unique
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ5Complete.Attainment \
  MorseAnd2DLJ.lj5_global_minimizer_exists
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ5Unique \
  MorseAnd2DLJ.lj5_global_minimizer_unique
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ6Complete.Attainment \
  MorseAnd2DLJ.lj6_global_minimizer_exists
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ6Complete \
  MorseAnd2DLJ.lj6_global_minimizer_unique
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ7Complete.Attainment \
  MorseAnd2DLJ.lj7_global_minimizer_exists
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ7Complete \
  MorseAnd2DLJ.lj7_global_minimizer_unique
```

Each `verify_axioms.sh` call names the module that defines the listed declarations. `lake build Conjectures.MorseAnd2DLJ.Main` does not cover these theorems: `Main` imports only the three foundation modules and the Morse module.

Independent cross-check from the Zenodo archive (Python 3.12 only, no third-party packages or numerical solver; commands from the archive's `README.md`, with `-S` added so that no third-party `site-packages` can be imported):

```bash
sha256sum lj2d_certificates_v1.tar.gz
tar -xzf lj2d_certificates_v1.tar.gz
cd lj2d_certificates_v1
sha256sum -c SHA256SUMS.txt
python3.12 -B -S -m Conjectures.MorseAnd2DLJ.m8_engine.lj2d.verify_lj2d_4_7 \
  --through 4 --workers 1
python3.12 -B -S -m Conjectures.MorseAnd2DLJ.m8_engine.lj2d.verify_lj2d_4_7 \
  --workers 4
```

The first replay stops after N = 4; the second replays N = 4–7 and took 443.15 s with four workers in the recorded run. The replay script is also in this repository at [`../morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py`](../morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py).

## Contents

- `paper/` — 19-page manuscript source, bibliography and compiled `main.pdf`.

## Page guide (19-page PDF)

| Content | Page |
|---|---|
| Abstract | 1–2 |
| Trust-boundary box and Section 1 (introduction, priority and trust statement) | 2–3 |
| Section 2 (Theorem 1, Proposition 2); Figure 1; Tables 1–2 | 3–6 |
| Section 3.1–3.2 (witness, Lemma 3, Theorem 4; separation and attainment, Lemma 5, Proposition 6); Figure 2 | 5–9 |
| Section 3.3–3.5 (weak-graph census, spectral Gram relaxations, localization; Lemmas 7–9); Table 3 | 10–13 |
| Section 4 (Lean statements, trust boundary, formalization details); Table 4 (trust layers), Table 5 (per-N Lean statistics) | 13–16 |
| Section 4.1 (independent Python replay, finite audits, row-family validity); Table 6 | 13–16 |
| Section 5 (Zenodo archive, build and audit commands, archive replay commands); Table 7 | 16–17 |
| Section 6 (discussion) and AI declaration | 17–18 |
| References | 18–19 |

## See also

Certificate manifests and the `m8_engine/` replay engine live in [`../morse8-global-optimality/evidence/`](../morse8-global-optimality/evidence/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
