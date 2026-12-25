# Exact Global Optimality and Uniqueness of the Eight-Particle Three-Dimensional Lennard–Jones Cluster: An Unconditional Lean 4 Proof (v4)

The collision-free global minimisers are exactly the orbit of the $C_s$-symmetric capped pentagonal bipyramid under Euclidean isometries (including reflections) and particle relabelling. The minimum is near $-19.8214891921547606$ and is enclosed in a closed interval of width exactly $2\times10^{-48}$, namely
\[
[-19.821489192154760636229140601244399040831505628955,\;-19.821489192154760636229140601244399040831505628953].
\]
The entire theorem is proved unconditionally inside the Lean 4.36.0 kernel, with zero external mathematical premises, zero `sorry`, zero `native_decide`, no custom axioms, and only the standard three axioms. The claim is about global minimisers, not the entire energy sublevel.

[Paper (PDF)](paper/main.pdf) (21 pages) · [TeX source](paper/main.tex) · [中文导读](README.zh-CN.md) · [Lean sources](../../lean/Conjectures/LJ8GlobalMin/) · [Catalogue](../../docs/CATALOG.md)

## What is verified

The in-repository source inventory is 208 modules / 140,826 lines:

- **4 registered core modules** (`LJ8SoundnessKernel`, `LJ8UpperAndSeparation`, `LJ8SparseGraphExclusion`, `LJ8RigidityUniqueness`), 3,634 lines, exporting 78 kernel-verified theorems.
- **85 unconditional 3D subcluster modules** (`Pure3DSubclusters` 15 / 1,271 lines, `Pure3DLJ6` 14 / 1,789 lines, `Pure3DLJ7` 56 / 8,344 lines; 11,404 lines total; 0.703 CPUh) plus `UnconditionalSubclusters.lean` (66 lines), proving $L_5,L_6,L_7$ and the sublevel separation bounds inside the kernel.
- **118 core `Pure3DLJ8` modules**, 125,722 lines: `Diameter`, `Attainment`, `StationarySeparation` and six companion modules, `Deletion`, `Rigidity` (16 modules), `Census` (16), `OutsideRow`, `CandidateFull` (35), `Assembly`, and shared replay infrastructure.

The `Pure3DLJ8.Assembly` import closure contains **90 `Pure3DLJ8` modules** and **186 `Conjectures` modules in total**: it adds the four core modules, the 85 subcluster modules, the export module, and six `MorseAnd2DLJ` support modules. The remaining `Pure3DLJ8` source modules are the in-tree pilot trees and shared replay infrastructure not imported by the assembly.

The non-candidate trees are replayed as Lean proof terms generated from the public Zenodo v2 certificate archive by the untrusted script `studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/verify.py`. The generator is **not** trusted: the real Lean 4.36.0 kernel compiles and re-checks every generated row, scalar bound, residual, split, and leaf. The generator may filter, re-quantize, absorb residuals, and refit archived weights; the archived $2^{-44}$ and $2^{-88}$ scalings are generator conventions, not kernel constants. The candidate exterior uses a fixed outward-rounded rational row proved valid in Lean for every configuration with reference error at least $D_{\max}$.

Two audit configurations are reported separately and their numbers are not interchangeable.

**Full 1,055-tree independent compile (commit `c9133c97`):**

| Verification item | Result |
|---|---|
| Source modules compiled | 1,779 (1,636 tree shards, 27 batches, 116 shared/summary); audit covers 1,778 |
| Source lines | 584,050 total (560,530 tree lines, 563,628 generated) |
| Lean CPU / wall / GPU | **19.021 CPUh** / **1 h 31 min 24 s** (5,483.58 s, 16 cores) / **0** |
| Peak RSS / `.olean` | 8.04 GiB tree shards, 8.84 GiB audit / 2.09 GiB |
| Tree coverage | **1,055/1,055** trees; 8,597 nodes; 4,826 leaves = 4,785 dual + 22 Farkas + 19 order contradictions |
| Declarations audited | 156,995 |
| Non-candidate theorem dependencies | 155,026 (transitive); runtime dependencies **0** |
| Non-standard axioms / forbidden hits | **0** / **0** |
| Audit axiom line | `Lean.collectAxioms modules=1778 declarations=156995 trees=1055 axioms=#[propext, Classical.choice, Quot.sound] nonstandard=0` |

**Mainline unconditional-entry audit (commit `126a6621`):**

| Verification item | Result |
|---|---|
| Workspace | `Pure3DLJ8Replay/` has **11 files / 1,285 lines**, including the 22-line `Unconditional.lean` |
| Closure staged | `Assembly` import closure: 90 `Pure3DLJ8` modules, 186 `Conjectures` modules in total |
| Reused artifacts | Existing tree `.olean` files and `Assembly` cache; compile `Unconditional.lean` 4.35 s, run audit 67.95 s |
| Modules audited / declarations | **1,854** / **165,310** |
| Theorem dependencies | non-candidate theorem **155,026**; unconditional theorem **163,187** |
| Trees / runtime deps / non-standard axioms | 1,055 / **0** / **0** |
| End-to-end theorem | `Unconditional.lj8_global_optimality_and_uniqueness_unconditional`; axioms `[propext, Classical.choice, Quot.sound]` |
| External mathematical premises | **none** |

## Layer-by-layer kernel results

| Layer | v4 kernel result |
|---|---|
| 1. Witness and rigidity | 160-bit Krawczyk enclosure around the refined dyadic centre (distinct from the archived reference point) and Banach contraction on a $10^{-102}$ squared-Frobenius ball; unique stationary point in the archived box; $C_s$ symmetry (mirror involution $(0\ 1)(2\ 4)$ fixing the coplanar particles $3,5,6,7$); radius $R=1/25$ slice strict growth via pairwise quadratic supports and an exact square completion; exact energy interval of width $2\times10^{-48}$, tightened by a factor $465.5$ from the v3 interval. |
| 2. Separation and diameter | $r_{\min}>9013/10000$ at stationary sublevel points by a four-particle axial force-balance proof in 7 modules (57.03 CPU-s; no interval-box replay); $D_8<24827/10000$ for all sublevel points by a 24-segment rational two-centre partition on $[1,D/2]$ (25 grid points, minimum slack $2.2445\times10^{-8}$, contradiction margin $6.94\times10^{-6}$, 7.64 CPU-s); attainment 6.00 CPU-s. |
| 3. Weak-graph census | 24,821,333 labelled weak graphs; 1,501 isomorphism classes = union of levels 0–10 (level 10 alone has 663 classes); incident filters $4,7,9$ (deleted-set formulation; retained pairs 21/15/10, incident pairs 7/13/18) remove 445 classes, leaving 1,056 survivors (candidate `153240326` / canonical `304679` + 1,055 non-candidates). |
| 4. Non-candidate exclusion | All 1,055 trees kernel-checked: 8,597 nodes, 4,826 leaves (4,785 dual, 22 Farkas, 19 order contradictions), 3,771 splits; minimum dual gap $\approx1.087\times10^{-5}$ (reported by the independent Python cross-check on the same data). |
| 5. Candidate exterior | 248 splits and 249/249 exterior leaves closed; 1.27 CPUh including rigidity, census, and the 249 leaves. |
| Assembly | `Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate` + `AllNonCandidate.all_1055_non_candidate_excluded` give the zero-premise theorem. |

## Trust boundary and public archive

The trusted computing base is the Lean 4.36.0 kernel, Mathlib v4.36.0, and the in-repository Lean sources; the generated tree shards are compiled and checked by the same kernel. The certificate generator and the Zenodo archive are outside the trust base. In particular, the generator's filtering, re-quantization, residual absorption, and LP refitting of archived weights are untrusted preprocessing; only the emitted Lean terms checked by the kernel matter. The candidate exterior row is fixed and outward-rounded, with its validity proved directly in Lean.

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

The replay workspace contains only lightweight driver, generator, and audit scripts plus the end-to-end entry module `Unconditional.lean` (eleven files, 1,285 lines at mainline commit `126a6621`); no certificate bodies are committed.
