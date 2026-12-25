# Exact Global Optimality and Uniqueness of the Eight-Particle Three-Dimensional Lennard-Jones Cluster

This directory contains a Lean 4.36.0 formalization suite (entry `Conjecture-LJ8-GlobalOptimality`, domain `Structure`, status `proved`) for the ground state of eight particles interacting through the three-dimensional Lennard-Jones potential, together with the unconditional three-dimensional subcluster developments for $\mathrm{LJ}_{5}$, $\mathrm{LJ}_{6}$ and $\mathrm{LJ}_{7}$ and the companion manuscript sources under `studies/lj8-global-optimality/paper/`. Version 4 proves the full eight-particle theorem unconditionally inside the Lean kernel, with zero external mathematical premises, zero `sorry`, zero `native_decide`, no custom axioms, and only the standard three axioms.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):**
> **(i) Registered LJ8 core suite:** **4 Lean 4 modules** exporting **78 kernel-verified theorem declarations** (`28 + 14 + 8 + 28`), all registered in [`formalization.yaml`](../../../registry/formalization.yaml) and audited under the `standard_only` axiom profile (`{propext, Classical.choice, Quot.sound}`), with **zero `sorry`**, **zero `native_decide`** and no axiom declarations.
> **(ii) Unconditional 3D subcluster layer:** `Pure3DSubclusters` (**15 modules / 1,271 lines**, 3D $\mathrm{LJ}_{2..5}$), `Pure3DLJ6` (**14 modules / 1,789 lines**, 3D $\mathrm{LJ}_6$), `Pure3DLJ7` (**56 modules / 8,344 lines**, 3D $\mathrm{LJ}_7$), and `UnconditionalSubclusters.lean` (66 lines); **85 modules / 11,404 lines** in the three subpackages, 0.703 CPUh on the development machine, zero `sorry`, zero `native_decide`, no axiom declarations; they discharge $L_5,L_6,L_7$ and the LJ8 sublevel separation bounds inside the kernel.
> **(iii) Core `Pure3DLJ8` layer:** **118 modules / 125,722 lines** (`Diameter`, `Attainment`, `StationarySeparation` and six companion modules, `Deletion`, `Rigidity` 16 modules, `Census` 16 modules, `OutsideRow`, `CandidateFull` 35 modules, `Assembly`, shared replay infrastructure, and in-tree pilot trees); zero `sorry`, zero `native_decide`, no axiom declarations. This layer proves the $160$-bit stationary enclosure, the energy interval of width $2\times10^{-48}$, $C_s$ symmetry, the radius-$1/25$ rigidity ball, $r_{\min}>9013/10000$, $D_8<24827/10000$, the $1{,}501\to1{,}056$ census, the incident filters, the $249$ candidate-exterior leaves, and the final assembly.
> **(iv) Full 1,055-tree independent compile (commit `c9133c97`):** `studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/` contains the untrusted generator/audit workspace. Its script `verify.py` generates **1,636 tree-shard modules + 27 batches** from the public Zenodo v2 archive and compiles the full closure (**1,779 modules** including the audit module; **1,778 modules audited**, 584,050 lines) with the real Lean 4.36.0 kernel. Clean full build: **19.021 CPUh**, 16 cores, wall **1 h 31 min 24 s**, **0 GPU**; tree-shard peak RSS **8.04 GiB**, audit peak **8.84 GiB**, `.olean` **2.09 GiB**; **156,995 declarations audited**, **155,026 project dependencies** for the non-candidate theorem, **runtime dependencies 0**, **nonstandard axioms 0**, **1,055/1,055 trees**, **4,826 leaves** (4,785 dual + 22 Farkas + 19 order contradictions), 8,597 nodes.
> **(v) Mainline unconditional-entry audit (commit `126a6621`):** the mainline workspace has **11 files / 1,285 lines**, including the 22-line `Unconditional.lean`, and stages the `Assembly` import closure (**90 `Pure3DLJ8` modules**, **186 `Conjectures` modules** in total). Reusing the existing tree `.olean` files and `Assembly` cache, compiling `Unconditional.lean` took 4.35 s and running the audit 67.95 s. The audit reports **1,854 modules audited**, **165,310 declarations**, **155,026** dependencies for the non-candidate theorem and **163,187** for the unconditional theorem, **1,055 trees**, **0 runtime dependencies**, **0 non-standard axioms**, and axioms exactly `[propext, Classical.choice, Quot.sound]`. The end-to-end theorem `Unconditional.lj8_global_optimality_and_uniqueness_unconditional` exits 0.
> **(vi) Public archive:** Zenodo DOI [`10.5281/zenodo.25583006`](https://doi.org/10.5281/zenodo.25583006) is retained as the certificate input dataset and as an independent Python cross-check (434.69 s, 0 failures, 0 open leaves), not as a proof premise.

---

## The Problem and the Result

For $N$ identical particles at positions $X = (x_1, \dots, x_N) \in (\mathbb{R}^3)^N$, the Lennard-Jones energy is

$$E_N(X) = \sum_{i<j} \Bigl(|x_i - x_j|^{-12} - 2\,|x_i - x_j|^{-6}\Bigr),$$

the standard neutral non-polar pair potential, repulsive at short range and attractive at long range, with pair minimum $-1$ at unit separation. The ground-state problem is to minimise $E_N$ over collision-free configurations.

**Main theorem.** Let $X \in (\mathbb{R}^3)^8$ be collision-free and globally minimal for $E_8$. Then:

1. **Existence.** A collision-free global minimiser exists (the potential diverges at collisions and the configuration space is not compact, so this is not automatic).
2. **Uniqueness.** Every collision-free global minimiser is congruent to the $C_s$-symmetric capped pentagonal bipyramid $Y_{C_s}$ under the full Euclidean group (orientation-reversing isometries included) composed with a relabelling of the eight particles.
3. **Value.** The ground-state energy lies in the exact closed interval

   $$[-19.821489192154760636229140601244399040831505628955,\;-19.821489192154760636229140601244399040831505628953],$$

   of width $2 \times 10^{-48}$. This interval is strictly contained in the Version 3 interval of width $9.31 \times 10^{-46}$, a tightening by the factor $465.5$.

The global minimum $(-19.821489\ldots)$ has been the accepted putative value for decades, obtained by basin-hopping search; the contribution here is a proof, not a better value.

The threshold used throughout is the exact rational

$$U_8 = -\frac{396429783843}{20000000000} = -\frac{1982148919215}{100000000000} = -19.82148919215,$$

a strict upper bound for $E_8(Y_{C_s})$. The stored witness record reports the margin below $U_8$ as $4.760636229140602 \times 10^{-12}$ at the rational witness point; this witness margin is separate from the width of the energy interval in the main theorem.

---

## Formalized Content

### Registered core suite (78 theorems)

The registered LJ8 core suite is organised as four modules. Each count below is the number of public theorem declarations in that module, and each is registered in [`formalization.yaml`](../../../registry/formalization.yaml) and passed to the axiom audit.

| Module | Contents | Theorems |
|---|---|---:|
| [`LJ8SoundnessKernel.lean`](LJ8SoundnessKernel.lean) | Pair-potential algebra and the exact pair lower bounds ($-1$, and $-1/4$ for weak pairs); dilation formula, virial identity and energy shift; collision-freeness as pair positivity; traceless-tensor Gram PSD and the lifted tensor cut; centred Gram PSD, trace and moment identities; the rank-three distance moment inequality (also at $N = 7, 8$); abstract soundness of LP duality and of vertex deletion; the zero-long-pair stationary exclusion | 28 |
| [`LJ8UpperAndSeparation.lean`](LJ8UpperAndSeparation.lean) | The explicit rational $C_s$ and $D_{2d}$ witnesses and their upper bounds; the strong/weak dichotomy for squared distances; short-pair elimination given $r_{\min} > 9013/10000$; the energy-only sublevel bounds $r_{\min} > 0.83647$, $0.8364$ and $5/6$; single-particle translation derivative and the axial force balance at a stationary point | 14 |
| [`LJ8SparseGraphExclusion.lean`](LJ8SparseGraphExclusion.lean) | Soundness of the traceless-tensor, centred-Gram and RLT cut families and of rational dual and Farkas lower-bound certificates; exact exclusion of the zero-weak-edge and one-weak-edge configurations by rational trapezoid/slab certificates (masks $0$ and $134217728$) | 8 |
| [`LJ8RigidityUniqueness.lean`](LJ8RigidityUniqueness.lean) | Weak-edge energy counting and the at-most-ten-weak-edges bound; Frobenius and Procrustes estimates (projector contraction, cross-Gram and midpoint bounds, displacement and rigid-motion orthogonality); Taylor's theorem with integral remainder and its coercivity form; Gershgorin positivity; the sliced-Hessian strict-minimum theorem; the certificate constant checks; distance-error reduction and the existence of an orthogonal Procrustes alignment; the global assembly theorem | 28 |
| **Total** | | **78** |

### Unconditional 3D subcluster layer

The merged 3D subcluster developments prove the exact three-dimensional $\mathrm{LJ}_{2..5}$, $\mathrm{LJ}_{6}$ and $\mathrm{LJ}_{7}$ bounds inside Lean and expose them through [`UnconditionalSubclusters.lean`](UnconditionalSubclusters.lean).

| Module(s) | Contents | Size |
|---|---|---:|
| [`Pure3DSubclusters.lean`](Pure3DSubclusters.lean), [`Pure3DSubclusters/`](Pure3DSubclusters/) | 3D $\mathrm{LJ}_{2..5}$: pair and simplex bounds, bipyramid geometry and rigidity, exact energy interval around $-910385241572/10^{11}$ for $\mathrm{LJ}_5$, global minimiser existence and uniqueness, and strict positivity on the rigid slice | 15 modules / 1,271 lines |
| [`Pure3DLJ6.lean`](Pure3DLJ6.lean), [`Pure3DLJ6/`](Pure3DLJ6/) | 3D $\mathrm{LJ}_6$: exact minimum energy $E_{\min} = -3267/257$, $O_h$ regular-octahedron rigidity and uniqueness up to Euclidean isometry and relabelling, and positive definiteness on the 12-dimensional slice | 14 modules / 1,789 lines |
| [`Pure3DLJ7.lean`](Pure3DLJ7.lean), [`Pure3DLJ7/`](Pure3DLJ7/) | 3D $\mathrm{LJ}_7$: universal lower bound $-165053841681/10000000000$, $D_{5h}$ pentagonal-bipyramid classification and uniqueness, and strict positivity on the 15-dimensional slice; main theorem `Pure3DLJ7.lj3d_n7_main` | 56 modules / 8,344 lines |
| [`UnconditionalSubclusters.lean`](UnconditionalSubclusters.lean) | Exports `Pure3DLJ6.lj3d_n6_main`, `UnconditionalSubclusters.lj3d_n5_energy_lower_bound`, `UnconditionalSubclusters.lj3d_n6_energy_lower_bound`, `UnconditionalSubclusters.lj3d_n7_energy_lower_bound`, and the zero-premise sublevel separation bounds `LJ8UpperAndSeparation.lj8_sublevel_rmin_83647_unconditional`, `LJ8UpperAndSeparation.lj8_sublevel_rmin_8364_unconditional`, `LJ8UpperAndSeparation.lj8_sublevel_rmin_5_6_unconditional` | 66 lines |

The $\mathrm{LJ}_7$ development contains 60 certificate-related theorems: 24 leaf theorems (`leaf*`), 19 exclusion theorems (`exclude*`), 16 outside-region theorems (`outside*`), and `Pure3DLJ7.Replay.pentagon_support`. On the development machine a clean full build of the 3D subcluster layer takes about 0.703 CPUh with peak RSS 7.76 GiB; rebuilding from cache with `LEAN_NUM_THREADS=4` takes about 12.43 s.

### Core `Pure3DLJ8` layer (118 modules / 125,722 lines)

The `Pure3DLJ8` development is unconditional and self-contained: it consumes the 3D subcluster bounds above and the core soundness lemmas, and leaves only the $1{,}055$ non-candidate tree exclusions as an explicit hypothesis of the final assembly theorem. The source inventory is 118 `Pure3DLJ8` modules / 125,722 lines; the `Pure3DLJ8.Assembly` import closure contains **90 `Pure3DLJ8` modules** and **186 `Conjectures` modules** in total (adding 4 core modules, 85 subcluster modules, 1 export module, and 6 `MorseAnd2DLJ` support modules). The remaining `Pure3DLJ8` source modules are the in-tree pilot trees and shared replay infrastructure not imported by the assembly.

| Module(s) | Contents | Size |
|---|---|---:|
| [`Pure3DLJ8/Diameter.lean`](Pure3DLJ8/Diameter.lean) | 24-segment rational two-centre partition on $[1,D/2]$ (25 grid points, minimum margin $2.24\times10^{-8}$, contradiction margin $6.94\times10^{-6}$); unconditional $D_8 < 24827/10000$ for every sublevel point (7.64 CPU-s); `Pure3DLJ8.lj8_sublevel_diameter_bound` | 153 lines |
| [`Pure3DLJ8/Attainment.lean`](Pure3DLJ8/Attainment.lean) | Unconditional existence of a collision-free global minimiser; `Pure3DLJ8.attainment`, `Pure3DLJ8.lj8_global_minimizer_exists` (6.00 CPU-s) | 80 lines |
| [`Pure3DLJ8/StationarySeparation.lean`](Pure3DLJ8/StationarySeparation.lean) + `Core`, `RowSemantics`, `Separation`, `Star`, `AxialBounds`, `ContactForce` | Four-particle axial force-balance proof of $r_{\min} > 9013/10000$ at stationary sublevel points; `Pure3DLJ8.lj8_stationary_rmin_9013`, `Pure3DLJ8.lj8_minimizer_rmin_9013`; 7 modules, 57.03 CPU-s; no 2,464-box replay | 7 modules |
| [`Pure3DLJ8/Deletion.lean`](Pure3DLJ8/Deletion.lean) | Vertex-deletion lower bound and incident filters $4,7,9$; `Pure3DLJ8.lj8_sublevel_incident_filters`, `Pure3DLJ8.lj8_minimizer_filters` | 96 lines |
| [`Pure3DLJ8/Rigidity/`](Pure3DLJ8/Rigidity/) + [`Rigidity.lean`](Pure3DLJ8/Rigidity.lean) | Banach contraction ($10^{-102}$ squared-Frobenius ball), 160-bit Krawczyk enclosure, unique stationary point in the archived box, $C_s$ symmetry, exact energy interval of width $2\times10^{-48}$, Gram floor, reference error, and radius-$1/25$ strict growth; 16 modules | 15 files + entry |
| [`Pure3DLJ8/Census/`](Pure3DLJ8/Census/) + [`Census.lean`](Pure3DLJ8/Census.lean) | Kernel-checked coverage of all 1,501 weak-graph isomorphism classes (union of levels 0–10; level 10 alone has 663 classes), 445 removed by deletion, 1,056 survivors: candidate `153240326` + 1,055 non-candidate masks in census order; `Pure3DLJ8.lj8_sublevel_census`; 16 modules | 15 files + entry |
| [`Pure3DLJ8/OutsideRow.lean`](Pure3DLJ8/OutsideRow.lean) + [`Pure3DLJ8/CandidateFull.lean`](Pure3DLJ8/CandidateFull.lean) + `CandidateFull/` | Candidate exterior row, 248 splits, all 249/249 exterior leaves closed; 35 modules | 34 files + entry |
| [`Pure3DLJ8/Assembly.lean`](Pure3DLJ8/Assembly.lean) | `Pure3DLJ8.lj8_candidate_exterior`, `Pure3DLJ8.lj8_candidate_unique`, `Pure3DLJ8.lj8_candidate_minimizer`, `Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate` | 75 lines |

The remaining `Pure3DLJ8` modules supply the shared lift/box/Gram/tensor/check infrastructure (`Lift`, `Gram`, `Tensor`, `Check`, `Boxes`, `TreeReplay`, `MaskBridge`, `Procrustes`, `Pilot`, `Candidate`, `Candidate123`, `Order398`, `Symmetry398`) and the in-tree pilot trees (`Tree0`, `Tree1`, `Tree26029`, `Tree398` with its 20 leaf shards, `Tree4221397`).

### Generated non-candidate replay closure

The $1{,}055$ non-candidate trees are not committed as source; they are regenerated from the Zenodo v2 archive and compiled by the real Lean kernel. The workspace `studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/` contains `audit.py`, `build.py`, `CompactReplay.lean`, `generate.py`, `geometry.py`, `lakefile.toml`, `lean-toolchain`, `refit.py`, `Unconditional.lean`, `verify.py`, `Weights.lean`: **11 files / 1,285 lines** at mainline commit `126a6621`, including the 22-line `Unconditional.lean`. The generator is untrusted: it may filter, re-quantize, absorb residuals, and refit archived weights; the archived $2^{-44}$ and $2^{-88}$ scalings are generator conventions, not kernel constants. The candidate exterior uses a fixed outward-rounded rational row proved valid in Lean for every configuration with reference error at least $D_{\max}$.

**Full 1,055-tree independent compile (commit `c9133c97`):**

| Generated artifact | Value |
|---|---:|
| tree-shard modules | 1,636 |
| summary batches | 27 |
| source modules compiled in total | 1,779 (1,778 audited) |
| source lines in total | 584,050 (560,530 tree lines; 563,628 generated) |
| tree roots / nodes / leaves | 1,055 / 8,597 / 4,826 |
| leaf types | 4,785 dual, 22 Farkas, 19 order contradictions |
| CPU / wall / GPU | 19.021 CPUh / 1 h 31 min 24 s (16 cores) / 0 |
| peak RSS / `.olean` | 8.04 GiB tree shards, 8.84 GiB audit / 2.09 GiB |
| audited declarations / non-candidate theorem dependencies / runtime dependencies | 156,995 / 155,026 / 0 |
| nonstandard axioms / forbidden hits | 0 / 0 |
| audit axiom line | `Lean.collectAxioms modules=1778 declarations=156995 trees=1055 axioms=#[propext, Classical.choice, Quot.sound] nonstandard=0` |

**Mainline unconditional-entry audit (commit `126a6621`):**

| Verification item | Value |
|---|---:|
| `Assembly` import closure | 90 `Pure3DLJ8` modules; 186 `Conjectures` modules total |
| reused artifacts | existing tree `.olean` files and `Assembly` cache; compile `Unconditional.lean` 4.35 s, audit 67.95 s |
| modules audited / declarations | 1,854 / 165,310 |
| dependencies | non-candidate theorem 155,026; unconditional theorem 163,187 |
| trees / runtime dependencies / nonstandard axioms | 1,055 / 0 / 0 |
| axioms | `[propext, Classical.choice, Quot.sound]` |

The end-to-end theorem is
`Unconditional.lj8_global_optimality_and_uniqueness_unconditional` in
`studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/Unconditional.lean`:
it states existence of a collision-free global minimiser $Y$, uniqueness of all global minimisers up to congruence, and `exactEnergyLower ≤ ljEnergy Y ≤ exactEnergyUpper`, with no hypotheses and axioms exactly `[propext, Classical.choice, Quot.sound]`.

---

## Trust Boundary

The result is computer-assisted and its verification is now entirely inside the Lean 4 kernel.

**(A) Verified unconditionally by the Lean 4 kernel.** All in-repository modules and all generated tree-shard modules are compiled by Lean 4.36.0 and audited to depend only on `propext`, `Classical.choice` and `Quot.sound`. The kernel checks: the pair-bound and virial algebra; the Gram, tensor and moment inequalities; the 3D subcluster bounds $L_5,L_6,L_7$ and the sublevel separation bounds; the diameter bound $D_8<24827/10000$; stationary separation $r_{\min}>9013/10000$; the 160-bit stationary enclosure around the refined dyadic centre (distinct from the archived reference point), the energy interval, $C_s$ symmetry (mirror involution `(0 1)(2 4)` fixing the coplanar particles 3,5,6,7), Gram floor, reference error, and radius-$1/25$ strict growth via pairwise quadratic supports and an exact square completion; the weak-graph census (union of levels 0–10) and incident filters; every row, scalar bound, residual, split, and leaf of the 1,055 non-candidate trees and the 249 candidate-exterior leaves; and the final assembly. The kernel also checks the exact list equality `AllNonCandidate.nonCandidateMasks = Pure3DLJ8.nonCandidateMasks` and the type of the end-to-end theorem. The two audit sets are distinct: the full compile audits 1,778 modules / 156,995 declarations for the non-candidate theorem; the mainline audit audits 1,854 modules / 165,310 declarations for both the non-candidate and unconditional theorems.

**(B) Public archive and untrusted generator.** The Python generator `verify.py` (with `generate.py`, `geometry.py`, `refit.py`) reads the Zenodo v2 archive and emits Lean proof terms. It may filter small factors, re-quantize to integers, absorb mixed residuals with centered squares, and refit multipliers by a floating-point LP; the archived $2^{-44}$ and $2^{-88}$ scalings are generator bookkeeping. The generator is not trusted: any wrong certificate or missing leaf makes Lean compilation fail. The candidate exterior uses a fixed outward-rounded rational row proved valid in Lean. The public Zenodo DOI [`10.5281/zenodo.25583006`](https://doi.org/10.5281/zenodo.25583006) (`lj8_certificates_v2.tar.gz`, 177,329,224 bytes, 1,080 files, SHA-256 `7e1bc530502327071de34ba51d2da3676941ec10b3c13644518374b3c3c8eee4`) is retained as the certificate input dataset and as an independent standard-library Python cross-check: `python3 -B -I -S verify_lj8_all.py` took 434.69 seconds with 16 CPU workers, 0 failures, and 0 open leaves (9,094 nodes, 5,075 leaves). This cross-check is independent evidence, not a premise of the Lean proof.

**(C) Prior work.** Li (2026, arXiv:2611.37098) is acknowledged for the subcluster method and the diameter endpoint method that inspired this development. Version 4 imports no mathematical premise from Li or from any other source: $L_5,L_6,L_7$, $D_8<24827/10000$, separation, rigidity, census, and exclusion are all proved afresh inside the Lean kernel.

---

## Directory Layout

| Path | Contents |
|---|---|
| `LJ8SoundnessKernel.lean`, `LJ8UpperAndSeparation.lean`, `LJ8SparseGraphExclusion.lean`, `LJ8RigidityUniqueness.lean` | The four registered modules (78 public theorems) |
| `Main.lean` | Import entry point for the core suite and the unconditional 3D subcluster layer |
| `Pure3DSubclusters.lean`, `Pure3DSubclusters/` | Unconditional 3D $\mathrm{LJ}_{2..5}$ development (15 modules / 1,271 lines) |
| `Pure3DLJ6.lean`, `Pure3DLJ6/` | Unconditional 3D $\mathrm{LJ}_6$ development (14 modules / 1,789 lines) |
| `Pure3DLJ7.lean`, `Pure3DLJ7/` | Unconditional 3D $\mathrm{LJ}_7$ development (56 modules / 8,344 lines) |
| `UnconditionalSubclusters.lean` | Exports `Pure3DLJ6.lj3d_n6_main`, the three subcluster lower bounds, and the zero-premise LJ8 sublevel separation bounds |
| `Pure3DLJ8.lean`, `Pure3DLJ8/` | Core LJ8 development: 118 modules / 125,722 lines (diameter, attainment, stationary separation, deletion, rigidity, census, candidate exterior, assembly, shared replay infrastructure, pilot trees) |
| [`../../../studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/`](../../../studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/) | Lightweight untrusted generator/audit workspace and end-to-end entry module `Unconditional.lean` |
| [`../../../studies/lj8-global-optimality/paper/main.tex`](../../../studies/lj8-global-optimality/paper/main.tex), [`references.bib`](../../../studies/lj8-global-optimality/paper/references.bib) | Companion manuscript (Version 4) |
| Zenodo DOI [`10.5281/zenodo.25583006`](https://doi.org/10.5281/zenodo.25583006) | Public v2 certificate input archive and independent Python cross-check (`lj8_certificates_v2.tar.gz`, 1,080 files) |

---

## Reproduction and Verification

```bash
# Compile the registered four modules and the unconditional 3D subcluster layer
LEAN_NUM_THREADS=4 lake build Conjectures.LJ8GlobalMin.Main

# Compile the Assembly import closure (90 Pure3DLJ8 modules; 186 Conjectures modules total)
LEAN_NUM_THREADS=4 lake build Conjectures.LJ8GlobalMin.Pure3DLJ8.Assembly

# Axiom audit of the assembly theorem and certificate constant checks
bash scripts/verify_axioms.sh --profile standard_only \
     Conjectures.LJ8GlobalMin.LJ8RigidityUniqueness \
     LJ8RigidityUniqueness.lj8_global_uniqueness_assembly \
     LJ8RigidityUniqueness.certificate_gram_error_margin

# Whole-repository catalog audit, including the 78 registered declarations
python3 -B scripts/check_repo.py
```

For the full Version 4 closure, download `lj8_certificates_v2.tar.gz` from Zenodo DOI [`10.5281/zenodo.25583006`](https://doi.org/10.5281/zenodo.25583006) (177,329,224 bytes, 1,080 files, SHA-256 `7e1bc530502327071de34ba51d2da3676941ec10b3c13644518374b3c3c8eee4`), extract it, and run from the repository root with a fresh output directory outside the repository and the archive:

```bash
python3 -B -u studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/verify.py \
  /path/to/lj8_certificates_v2 /fresh/external/path \
  --packages /path/to/checkout/.lake/packages --core-jobs 2 -j 16
```

This requires Python 3.10+ with NumPy and SciPy for the untrusted generator, Lean 4.36.0 via `elan`, and the prebuilt Mathlib v4.36.0 package tree. It stages the shared research modules and the `Assembly` closure, generates the tree-shard and batch sources, compiles the closure with the real Lean kernel, audits both the non-candidate theorem and the unconditional theorem, and writes `full_build_report.json`.

The full 1,055-tree independent compile (commit `c9133c97`) reports `status = passed`, coverage `1055/1055`, 1,779 modules compiled (1,778 audited), 156,995 declarations, 155,026 non-candidate dependencies, 19.021 CPUh, wall 5,483.58 s, `nonstandard = 0`, `runtime_dependencies = 0`, and the axiom line `Lean.collectAxioms modules=1778 declarations=156995 trees=1055 axioms=#[propext, Classical.choice, Quot.sound] nonstandard=0`. The mainline unconditional-entry audit (commit `126a6621`) reuses the tree and `Assembly` cache and reports 1,854 modules audited, 165,310 declarations, 155,026 non-candidate dependencies, 163,187 unconditional-theorem dependencies, 1,055 trees, `runtime_dependencies = 0`, `nonstandard = 0`, and the same three axioms; compiling `Unconditional.lean` took 4.35 s and the audit 67.95 s.

For the independent Python cross-check, extract the archive and run from the directory containing the verifier with Python 3.10+ on a Unix-like system (only the Python standard library is required):

```bash
python3 -B -I -S verify_lj8_all.py
```

The v2 reference run took 434.69 seconds with 16 CPU workers and reports **0 failures** and **0 open leaves** across 9,094 nodes and 5,075 leaves.

---

## Prior Work and Context

- J. E. Lennard-Jones (1924), the pair potential itself.
- D. J. Wales and J. P. K. Doye (1997), basin-hopping putative global minima for Lennard-Jones clusters up to $110$ atoms; the $N = 8$ value has been stable since.
- C. D. Maranas and C. A. Floudas (1994), deterministic global optimisation for small molecules; deterministic certificates were previously available only up to $N \le 6$ and only to floating-point tolerance.
- X. Li (2026, arXiv:2611.37098), exact global optimality and uniqueness for the six- and seven-particle problems by distance-graph reduction, rational Bernstein supports, centred Gram relaxations and interval Newton contraction; acknowledged as inspiration for the subcluster bounds and the diameter endpoint method, while all statements used here are proved afresh inside Lean.
- L. Shen (2026, arXiv:2611.09925), an independent graph-geometric proof for seven particles.

Methods used here: Burnside counting of weak distance graphs, exact rational linear and semidefinite dual certificates with Farkas alternatives (after Sherali–Adams RLT cuts and Lasserre-type relaxations), Krawczyk-operator certification of the stationary point, a rational two-centre partition for the diameter, an analytic axial force-balance proof for stationary separation, and a Taylor-integrated Procrustes–rigidity-ball for the unique $C_s$ case; all formalised in Lean 4.36.0.

## License

Released under the [Apache-2.0](../../../LICENSE) license as part of `FormalChem`.
