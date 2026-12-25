# Exact Global Optimality and Uniqueness of the Eight-Particle Three-Dimensional Lennard–Jones Cluster: An Unconditional Lean 4 Proof (v4)

The collision-free global minimisers are exactly the orbit of the $C_s$-symmetric capped pentagonal bipyramid under Euclidean isometries (including reflections) and particle relabelling. The minimum is near $-19.8214891921547606$ and is enclosed in a closed interval of width exactly $2\times10^{-48}$, namely
\[
[-19.821489192154760636229140601244399040831505628955,\;-19.821489192154760636229140601244399040831505628953].
\]
The entire theorem is proved unconditionally inside the Lean 4.36.0 kernel, with zero external mathematical premises, zero `sorry`, zero `native_decide`, no custom axioms, and only the standard three axioms. The claim is about global minimisers, not the entire energy sublevel.

[Paper (PDF)](paper/main.pdf) (19 pages) · [TeX source](paper/main.tex) · [中文导读](README.zh-CN.md) · [Lean sources](../../lean/Conjectures/LJ8GlobalMin/) · [Catalogue](../../docs/CATALOG.md)

## What is verified

The in-repository Lean development consists of:

- **4 registered core modules** (`LJ8SoundnessKernel`, `LJ8UpperAndSeparation`, `LJ8SparseGraphExclusion`, `LJ8RigidityUniqueness`), 3,634 lines, exporting 78 kernel-verified theorems.
- **85 unconditional 3D subcluster modules** (`Pure3DSubclusters` 15 / 1,271 lines, `Pure3DLJ6` 14 / 1,789 lines, `Pure3DLJ7` 56 / 8,344 lines; 11,404 lines total; 0.703 CPUh) plus `UnconditionalSubclusters.lean` (66 lines), proving $L_5,L_6,L_7$ and the sublevel separation bounds inside the kernel.
- **118 core `Pure3DLJ8` modules**, 125,722 lines: `Diameter`, `Attainment`, `StationarySeparation` and six companion modules, `Deletion`, `Rigidity` (16 modules), `Census` (16), `OutsideRow`, `CandidateFull` (35), `Assembly`, and shared replay infrastructure.

The non-candidate trees are replayed as Lean proof terms generated from the public Zenodo v2 certificate archive by the untrusted script `studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/verify.py`. The generator is **not** trusted: the real Lean 4.36.0 kernel compiles and re-checks every generated row, scalar bound, residual, split, and leaf.

| Verification item | v4 result |
|---|---|
| In-repository Lean modules | 4 core + 85 subcluster + 1 export + 118 `Pure3DLJ8` = 208 modules, 140,826 lines |
| Generated replay closure | 1,636 tree-shard modules + 27 batches; 1,779 modules compiled in total; 584,050 lines |
| Full clean build | **19.021 CPUh**, 16 cores, wall **1 h 31 min 24 s** (5,483.58 s), **0 GPU** |
| Peak memory / artifacts | tree-shard peak RSS **8.04 GiB**, audit peak **8.84 GiB**, `.olean` **2.09 GiB** |
| Audit | 156,995 declarations; 155,026 project dependencies; **runtime dependencies 0**; **nonstandard axioms 0** |
| Tree coverage | **1,055/1,055** trees; 8,597 nodes; 4,826 leaves = 4,785 dual + 22 Farkas + 19 order contradictions |
| End-to-end theorem | `Unconditional.lj8_global_optimality_and_uniqueness_unconditional`; exit 0; axioms `[propext, Classical.choice, Quot.sound]` |
| External mathematical premises | **none** |

## Layer-by-layer kernel results

| Layer | v4 kernel result |
|---|---|
| 1. Witness and rigidity | 160-bit Krawczyk enclosure and Banach contraction on a $10^{-102}$ squared-Frobenius ball; unique stationary point in the certified box; $C_s$ symmetry; radius $R=1/25$ slice strict growth; exact energy interval of width $2\times10^{-48}$, tightened by a factor $465.5$ from the v3 interval. |
| 2. Separation and diameter | $r_{\min}>9013/10000$ at stationary sublevel points by a four-particle axial force-balance proof in 7 modules (57.03 CPU-s; no interval-box replay); $D_8<24827/10000$ for all sublevel points by a 24-segment rational two-centre partition (25 grid points, minimum slack $2.2445\times10^{-8}$, contradiction margin $6.94\times10^{-6}$, 7.64 CPU-s); attainment 6.00 CPU-s. |
| 3. Weak-graph census | 24,821,333 labelled weak graphs; 1,501 isomorphism classes checked by edge-augmentation witnesses; incident filters $4,7,9$ remove 445 classes, leaving 1,056 survivors (candidate `153240326` / canonical `304679` + 1,055 non-candidates). |
| 4. Non-candidate exclusion | All 1,055 trees kernel-checked: 8,597 nodes, 4,826 leaves (4,785 dual, 22 Farkas, 19 order contradictions), 3,771 splits; minimum dual gap $\approx1.087\times10^{-5}$ (reported by the independent Python cross-check on the same data). |
| 5. Candidate exterior | 248 splits and 249/249 exterior leaves closed; 1.27 CPUh including rigidity, census, and the 249 leaves. |
| Assembly | `Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate` + `AllNonCandidate.all_1055_non_candidate_excluded` give the zero-premise theorem. |

## Trust boundary and public archive

The trusted computing base is the Lean 4.36.0 kernel, Mathlib v4.36.0, and the in-repository Lean sources; the generated tree shards are compiled and checked by the same kernel. The certificate generator and the Zenodo archive are outside the trust base.

The public [Zenodo dataset DOI **10.5281/zenodo.25583006**](https://zenodo.org/records/25583006) is retained as the certificate input dataset and as an independent Python cross-check. The archive `lj8_certificates_v2.tar.gz` is 177,329,224 bytes, contains 1,080 files including `README.md`, `LICENSE`, and `SHA256SUMS.txt`, and has SHA-256 `7e1bc530502327071de34ba51d2da3676941ec10b3c13644518374b3c3c8eee4`. Extracting it and running

```bash
python3 -B -I -S verify_lj8_all.py
```

took **434.69 seconds** with 16 CPU workers, **0 failures**, and **0 open leaves** (9,094 nodes, 5,075 leaves), using only the Python standard library. This cross-check is independent evidence, not a premise of the Lean proof.

Prior work of Li (2026, arXiv:2611.37098v1) on the subcluster bounds and the diameter endpoint method is acknowledged as inspiration; in v4 all of $L_5,L_6,L_7$, $D_8<24827/10000$, separation, rigidity, census, and exclusion are proved inside the Lean kernel with no external mathematical premise.

## Reproduction

```bash
# In-repository Lean build
lake build Conjectures.LJ8GlobalMin.Main
lake build Conjectures.LJ8GlobalMin.Pure3DLJ8.Assembly

# Full replay closure (untrusted generator + real Lean 4.36.0 kernel + audit)
python3 -B -u studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/verify.py \
  /path/to/lj8_certificates_v2 /fresh/external/path \
  --packages /path/to/checkout/.lake/packages --core-jobs 2 -j 16

# Independent Python cross-check from the unpacked Zenodo archive
python3 -B -I -S verify_lj8_all.py
```

The replay workspace contains only lightweight driver, generator, and audit scripts (ten files, 1,235 lines, plus the end-to-end entry module `Unconditional.lean`); no certificate bodies are committed.
