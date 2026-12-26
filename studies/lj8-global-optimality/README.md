# Exact Global Optimality and Uniqueness of the Three-Dimensional Lennard–Jones Clusters LJ8 and LJ9: An Unconditional Lean 4 Kernel Proof and a Certified Whole-Box Replay (Consolidated Edition, v4.0.0)

The collision-free global minimisers of the three-dimensional Lennard–Jones energy are characterised exactly for $N=8$ and $N=9$ in one unified five-layer verification architecture:

- **Part I — $\mathrm{LJ}_8$ (100 % Full Lean Kernel).** The global minimisers are exactly the orbit of the $C_s$-symmetric capped pentagonal bipyramid under Euclidean isometries (including reflections) and particle relabelling. The minimum lies in the exact closed interval of width $2\times10^{-48}$, namely
  \[
  [-19.821489192154760636229140601244399040831505628955,\;-19.821489192154760636229140601244399040831505628953].
  \]
  The entire theorem is proved unconditionally inside the Lean 4.36.0 kernel, with zero external mathematical premises, zero `sorry`, zero `native_decide`, no custom axioms, and only the standard three axioms. The claim is about global minimisers, not the entire energy sublevel.
- **Part II — $\mathrm{LJ}_9$ (Lean 4.36 soundness assembly + public pure-Python stdlib exact-rational five-layer replay).** The global minimisers are exactly the orbit of the $C_{2v}$-symmetric tricapped trigonal prism under $\mathrm{E}(3)$ (reflections included) and $S_9$. The minimum lies in the exact rational interval of width $795/2^{157}\approx 4.3517\times10^{-45}$,
  \[
  \left[-\frac{35241715755325566388987067308714664768102783122191}{2^{160}},\;-\frac{35241715755325566388987067308714664768102783115831}{2^{160}}\right]
  \]
  around $-24.113360433647181097\ldots$. The Lean suite is a conditional soundness assembly: its main theorem takes an explicit `Replay Y R K basis` hypothesis and constructs no `Replay` term in the kernel. The five numerical layers are discharged by a public, solver-free, pure-Python standard-library exact-rational whole-box replay (`verify_lj9.py`) over a Zenodo archive.

**Consolidation highlight.** In the standalone $\mathrm{LJ}_9$ preprint the unique upstream mathematical premise was the conservative bound $L_8\ge -19821489193/10^9$. In this consolidated monograph the 100 % pure-Lean $\mathrm{LJ}_8$ theorem of Part I (energy lower bound $-19.821489192154760636\ldots>-19.821489193$) eliminates that premise, together with the already pure-Lean bounds $L_5,L_6,L_7$. Both clusters therefore have **zero external mathematical premises**. This closure is layered: the five-file migrated `Unconditional/LJ9/` layer (namespace `LJ9GlobalMin`) imports no Part I module and its `deletion_bound` still takes the floor as an explicit hypothesis `hl`; the top-level `LJ9.lean` (namespace `FormalChemResearch.LJ9GlobalMin`) imports Part I's `Assembly` and `SubclusterFloors` (transitively `UnconditionalSubclusters`), derives `lj9_l8_floor` from `lj8_floor_of_assembly`, and uses Part I's $|S|=1,2,3$ bounds in `deletion_bound_with_lj8` to discharge `hl`. The template entry `Replay/Unconditional.lean.in` then closes the deletion caps $4,8,10$ unconditionally inside Lean via `lj9_deletion_bound_v4_unconditional`, whose `hLJ8` argument is supplied by `lj8_global_optimality_and_uniqueness_v4_unconditional`. Beyond the deletion bound, the $N=9$ candidate and replay layers keep the explicit `Replay` interface, and no `Replay` term is constructed in the kernel. The two verification tiers remain strictly separated and must not be conflated: Part I is a full kernel proof, whereas Part II is a Lean conditional assembly coupled to an exact-rational replay that is not embedded in the kernel.

[Paper (PDF)](paper/main.pdf) (58 pages) · [TeX source](paper/main.tex) · [中文导读](README.zh-CN.md) · [v4 Lean sources](../../lean/FormalChemResearch/LJ8GlobalMin/) (LJ8 and LJ9 in one package: 465 modules, 150,043 lines, 1,860 theorems, 89 `#print axioms` entries; `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0`) · [LJ9 modules](../../lean/FormalChemResearch/LJ8GlobalMin/Unconditional/LJ9/) · [Catalogue](../../docs/CATALOG.md)

## Provenance

This monograph consolidates, extends, and supersedes two standalone preprints:

1. *Exact Global Optimality and Uniqueness of the Eight-Particle Three-Dimensional Lennard–Jones Cluster: An Unconditional Lean 4 Proof*, aiXiv **2612.09670v4** (native Part I).
2. *Exact Global Optimality and Uniqueness of the Nine-Particle Three-Dimensional Lennard–Jones Cluster: A Computer-Assisted Proof*, aiXiv **2612.10218v1** (native Part II).

The pre-consolidation snapshot of both standalone studies is preserved at git tag `v3.1-pre-consolidation-archive` (commit `e5212f93`). Relative to the standalone papers, the substantive new contribution is the logical closure of $L_8$: Part I's unconditional kernel proof removes the former sole upstream mathematical premise of Part II.

## Part I: $\mathrm{LJ}_8$ — what is verified (100 % Full Lean Kernel)

The v4 in-repository package `lean/FormalChemResearch/LJ8GlobalMin/` contains **465 modules / 150,043 lines / 1,860 theorem/lemma declarations**, built against `chemlib@v0.29.0`, `FormalChem@v0.6.3`, `mathlib@v4.36.0` and Lean 4.36.0; its `Audit.lean` carries **89 `#print axioms` entries** (all standard axioms only). The shared foundation `FormalChemResearch.Common.Clusters` (9 modules / 3,593 lines / 243 theorems) is shared with the LJ2D and Morse8 studies.

- **17 Stage 1 modules at the package root** (`Model`, `PairBounds`, `Forces`, `Cuts`, `Lift`, `Scalar`, `Graph`, `Witness`, `Sublevel`, `Checker`, `Rigidity`, `Assembly`, `SubclusterFloors`, `Bridge`, `LJ9`, `Main`, `Audit`), 4,510 lines, 216 theorems.
- **444 migrated unconditional modules under `Unconditional/`**, 145,057 lines, 1,579 theorems: `Pure3DSubclusters` (14 / 1,297 / 81), `Pure3DLJ6` (13 / 1,812 / 110), `Pure3DLJ7` (57 / 8,563 / 202), `Pure3DLJ8` (331 / 128,904 / 876), `LJ8SoundnessKernel`, `LJ8UpperAndSeparation`, `LJ8SparseGraphExclusion`, `LJ8RigidityUniqueness`, `UnconditionalSubclusters`, `Support`, `LJ9` and top-level exports.
- **3 replay-framework modules under `Replay/`**, 461 lines, 65 theorems (`CompactReplay`, `OrderRows`, `Weights`), the template `Unconditional.lean.in`, and six Python scripts (`verify.py`, `generate.py`, `geometry.py`, `refit.py`, `build.py`, `audit.py`); plus one pilot module under `tools/` (15 lines).

The non-candidate trees are replayed as Lean proof terms generated from the public Zenodo v2 certificate archive by the untrusted script `lean/FormalChemResearch/LJ8GlobalMin/Replay/verify.py`. The generator is **not** trusted: the real Lean 4.36.0 kernel compiles and re-checks every generated row, scalar bound, residual, split, and leaf. The generator may filter, re-quantize, absorb residuals, and refit archived weights; the archived $2^{-44}$ and $2^{-88}$ scalings are generator conventions, not kernel constants. The candidate exterior uses a fixed outward-rounded rational row proved valid in Lean for every configuration with reference error at least $D_{\max}$.

**v4 end-to-end 1,055-tree replay (`Replay/verify.py`):** the v4 replay driver was run end to end from a clean external replay root: **1,055/1,055** archived trees regenerated and kernel-checked (8,597 nodes, 4,826 leaves = 4,785 dual + 22 Farkas + 19 order contradictions, 3,771 splits; 0 forbidden constructs, 0 non-standard axioms, 0 runtime dependencies; 26.33 CPU hours, wall 6,580 s at 32 jobs). The combined v4 audit covered **2,061 modules / 166,688 declarations**, and all four targets (`AllNonCandidate.all_1055_non_candidate_excluded`, `Unconditional.lj8_global_optimality_and_uniqueness_unconditional`, `Unconditional.lj8_global_optimality_and_uniqueness_v4_unconditional`, `Unconditional.lj9_deletion_bound_v4_unconditional`) report `trees=1055`, `runtime_dependencies=0`, `nonstandard=0` and axioms `[propext, Classical.choice, Quot.sound]`.

Two earlier v3 audit configurations are retained as provenance; their numbers are not interchangeable with the v4 figures above.

**v3 full 1,055-tree independent compile (commit `c9133c97`):**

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

**v3 mainline unconditional-entry audit (commit `126a6621`):**

| Verification item | Result |
|---|---|
| Workspace | `Pure3DLJ8Replay/` has **11 files / 1,285 lines**, including the 22-line `Unconditional.lean` |
| Closure staged | v3 `Assembly` import closure: 90 `Pure3DLJ8` modules, 186 modules in total |
| Reused artifacts | Existing tree `.olean` files and `Assembly` cache; compile `Unconditional.lean` 4.35 s, run audit 67.95 s |
| Modules audited / declarations | **1,854** / **165,310** |
| Theorem dependencies | non-candidate theorem **155,026**; unconditional theorem **163,187** |
| Trees / runtime deps / non-standard axioms | 1,055 / **0** / **0** |
| End-to-end theorem | `Unconditional.lj8_global_optimality_and_uniqueness_unconditional`; axioms `[propext, Classical.choice, Quot.sound]` |
| External mathematical premises | **none** |

### Layer-by-layer $\mathrm{LJ}_8$ kernel results

| Layer | v4 kernel result |
|---|---|
| 1. Witness and rigidity | 160-bit Krawczyk enclosure around the refined dyadic centre (distinct from the archived reference point) and Banach contraction on a $10^{-102}$ squared-Frobenius ball; unique stationary point in the archived box; $C_s$ symmetry (mirror involution $(0\ 1)(2\ 4)$ fixing the coplanar particles $3,5,6,7$); radius $R=1/25$ slice strict growth via pairwise quadratic supports and an exact square completion; exact energy interval of width $2\times10^{-48}$, tightened by a factor $465.5$ from the v3 interval. |
| 2. Separation and diameter | $r_{\min}>9013/10000$ at stationary sublevel points by a four-particle axial force-balance proof in 7 modules (57.03 CPU-s; no interval-box replay); $D_8<24827/10000$ for all sublevel points by a 24-segment rational two-centre partition on $[1,D/2]$ (25 grid points, minimum slack $2.2445\times10^{-8}$, contradiction margin $6.94\times10^{-6}$, 7.64 CPU-s); attainment 6.00 CPU-s. |
| 3. Weak-graph census | 24,821,333 labelled weak graphs; 1,501 isomorphism classes = union of levels 0–10 (level 10 alone has 663 classes); incident filters $4,7,9$ (deleted-set formulation; retained pairs 21/15/10, incident pairs 7/13/18) remove 445 classes, leaving 1,056 survivors (candidate `153240326` / canonical `304679` + 1,055 non-candidates). |
| 4. Non-candidate exclusion | All 1,055 trees kernel-checked: 8,597 nodes, 4,826 leaves (4,785 dual, 22 Farkas, 19 order contradictions), 3,771 splits; minimum dual gap $\approx1.087\times10^{-5}$ (reported by the independent Python cross-check on the same data). |
| 5. Candidate exterior | 248 splits and 249/249 exterior leaves closed; 1.27 CPUh including rigidity, census, and the 249 leaves. |
| Assembly | `Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate` + `AllNonCandidate.all_1055_non_candidate_excluded` give the zero-premise theorem. |

### $\mathrm{LJ}_8$ trust boundary and public archive

The trusted computing base is the Lean 4.36.0 kernel, Mathlib v4.36.0, and the in-repository Lean sources; the generated tree shards are compiled and checked by the same kernel. The certificate generator and the Zenodo archive are outside the trust base. In particular, the generator's filtering, re-quantization, residual absorption, and LP refitting of archived weights are untrusted preprocessing; only the emitted Lean terms checked by the kernel matter. The candidate exterior row is fixed and outward-rounded, with its validity proved directly in Lean.

The public [Zenodo dataset DOI **10.5281/zenodo.25583006**](https://zenodo.org/records/25583006) is retained as the certificate input dataset and as an independent Python cross-check. The archive `lj8_certificates_v2.tar.gz` is 177,329,224 bytes, contains 1,080 files including `README.md`, `LICENSE`, and `SHA256SUMS.txt`, and has SHA-256 `7e1bc530502327071de34ba51d2da3676941ec10b3c13644518374b3c3c8eee4`. Extracting it and running `python3 -B -I -S verify_lj8_all.py` took **434.69 seconds** with 16 CPU workers, **0 failures**, and **0 open leaves** (9,094 nodes, 5,075 leaves), using only the Python standard library. This cross-check is independent evidence, not a premise of the Lean proof.

Prior work of Li (2026, arXiv:2611.37098v1) on the subcluster bounds and the diameter endpoint method is acknowledged as inspiration; in v4 all of $L_5,L_6,L_7$, $D_8<24827/10000$, separation, rigidity, census, and exclusion are proved inside the Lean kernel with no external mathematical premise.

## Part II: $\mathrm{LJ}_9$ — what is verified (Lean 4.36 soundness assembly + pure-Python stdlib exact-rational replay)

The rational cutoff is $U_9=-24113360433/10^9=-24.113360433$. The rational witness `c2vConfig` is collision-free with $E_9(\texttt{c2vConfig})=-24.113360433646457023\ldots<U_9$ (margin about $6.46457\times10^{-10}$). It is **not** stationary (virial sum $\approx-2.88677\times10^{-7}$); the true stationary point $Y$ is the unique stationary point enclosed by the 160-bit Krawczyk ball, and the uniqueness theorem refers to this true stationary minimiser. Translation conventions: the paper uses centroid-zero gauge $\sum_i x_i=0$, while Lean's `sublevel` uses origin-pinned gauge $X_0=0$; the map $X\mapsto(x_i-x_0)_{i=0}^8$ preserves all squared distances and energy.

### Lean 4.36 soundness assembly

The v4 Part II Lean suite lives inside the `FormalChemResearch.LJ8GlobalMin` package: the top-level `LJ9.lean` (350 lines, 14 theorems, namespace `FormalChemResearch.LJ9GlobalMin`) and the migrated `Unconditional/LJ9/` layer (5 modules, 760 lines, 49 theorems, namespace `LJ9GlobalMin`): `LJ9UpperAndWitness.lean` (89 lines, 6 theorems), `RouteS2Separation.lean` (414 lines, 28 theorems), `LJ9WeakGraph.lean` (141 lines, 11 theorems), `LJ9AttainmentAndAssembly.lean` (108 lines, 4 theorems), `Main.lean` (8 lines, 0 theorems). The source contains no `sorry`, `native_decide`, or axiom declarations; the package `Audit.lean` carries 89 `#print axioms` entries (including 6 for the top-level `LJ9.lean` headlines and 12 for the migrated `Unconditional/LJ9/` headlines) and requires every declaration to depend only on `{propext, Classical.choice, Quot.sound}`. Build and audit the whole package with `lake build FormalChemResearch.LJ8GlobalMin.Main FormalChemResearch.LJ8GlobalMin.Audit` or `python3 -B scripts/verify.py lj8-global-optimality --in-tree-only`.

**Strict scope boundaries (do not overstate):**

- The main theorem `lj9_global_optimality_and_uniqueness` is of the form `Replay Y R K basis → …`; **no `Replay` term is constructed inside the Lean kernel**. The independent pure-Python stdlib verifier checks the mathematical certificates that discharge its fields; the kernel checks the implication.
- The five-file migrated `Unconditional/LJ9/` layer (namespace `LJ9GlobalMin`) imports no Part I module; its weak-graph deletion theorem `deletion_bound` remains conditional on an explicit floor hypothesis `hl`, and `deletion_bound_with_lj8` discharges `hl` from the migrated Part I subcluster bounds while taking the Part I assembly conclusion as an explicit argument `hLJ8`. The top-level `LJ9.lean` (namespace `FormalChemResearch.LJ9GlobalMin`) imports Part I's `Assembly` and `SubclusterFloors` (transitively `UnconditionalSubclusters`), derives `lj9_l8_floor` from `lj8_floor_of_assembly`, and discharges `hl` in `deletion_bound_with_lj8`; the template entry `Replay/Unconditional.lean.in` closes the deletion caps $4,8,10$ unconditionally in Lean via `lj9_deletion_bound_v4_unconditional`. Beyond the deletion bound, the concrete floors $L_5,L_6,L_7,L_8$ are also used by the mathematical argument and the Python replay.
- `Bounds` quantifies over the entire origin-pinned (equivalently centred) collision-free sublevel set, not only over stationary points. For compactness one may use the energy-only uniform separation $q_{ij}>1/2$ and energy-only diameter $D_9=623/256$. The sharper stationary separation $r_{\min}=4479/5000$ is a Layer 1 stationary result used in the exclusion layers, not a sublevel-wide bound.
- The region energy lower bounds $-24.103360433662242\ldots$ (separation-exclusion branches) and $-24.11310786046397\ldots$ (diameter-violation region) are lower bounds on configurations in the violated regions, not global lower bounds on $E_9$; each exceeds $U_9$ and therefore excludes that region.
- The point group of the true stationary point $Y$ is certified independently of the witness coordinates: the four graph automorphisms (generated by $\sigma_1=(0\,1)(2\,3)(6\,7)$ and $\sigma_2=(0\,2)(1\,3)(4\,5)$) pass the ordered-action containment check of `core/localization.py` against the Krawczyk box of half-width $2^{-40}$ around the 160-bit centre; their fixed triples $\{4,5,8\}$ and $\{6,7,8\}$ are noncollinear and $|\operatorname{Aut}(G)|=4$, so the point group is exactly $C_{2v}$ of order 4.

### Public pure-Python stdlib five-layer replay

The release archive is published on Zenodo at DOI **10.5281/zenodo.25597237** ([https://doi.org/10.5281/zenodo.25597237](https://doi.org/10.5281/zenodo.25597237); record: [https://zenodo.org/records/25597237](https://zenodo.org/records/25597237)) as `lj9_certificates_v1.tar.gz` (7,614,244,977 bytes, about 7.09 GiB), distributed as 29 parts of 256 MiB `lj9_certificates_v1.tar.gz.part00`–`part28` plus `lj9_certificates_v1.tar.gz.sha256` (30 files in total). The merged archive SHA-256 is `9e10ff9733a9f85c64130da71ba2d68fdbe43eed488fe1d82762ea3d34d751b6`. The extracted `lj9_certificates_v1` directory contains 27,382 files; `manifest_sha256.json` locks 27,377 core proof inputs and scripts, and `SHA256SUMS.txt` has 27,381 lines. Reference `verify_summary.json`: `sha256_verified=true`, `files_verified=27377`, `workers=32`, `excluded=8863`, `certificates=109176`, `failures=0`, `open_leaves=0`, `clarabel_imported=false`, `wall_ms=1714798` (1,714.798 s; 28 min 34.8 s), `cpu_ms=54175670` (15.049 CPU hours).

| Layer | Final reference replay result |
|---|---|
| 1. Separation and diameter | $r_{\min}=4479/5000=0.8958$ and $D_9=623/256=2.43359375$ at weak threshold $\tau=1/8$; 111 tasks, 808 branches, 69,519 boxes, 101 diameter leaves; region energy lower bounds $-24.103360433662242\ldots$ and $-24.11310786046397\ldots$, each strictly above $U_9$; 1.764 s. |
| 2. Weak-graph census | 59,924 nine-vertex graph classes (at most 15 edges) → 22,376 classes at the weak-edge cap 13 → 8,864 orbits = 8,863 non-candidate classes + the unique candidate `78223701` (`aut=4`, 13 weak edges); 7.269 s. |
| 3. Candidate rigidity and exterior exclusion | Krawczyk stationary enclosure below $U_9$; 160-bit intervals, 32 slices; outer rigidity ball $R=1/32$, inner gluing ball $R=49/2048$; 41-node exterior tree (20 splits, 20 energy leaves, 1 glue leaf, 0 open); 3.326 s. |
| 4. Individual-graph exclusion rounds 1–9 | 8,790 / 8,863 non-candidate graphs excluded with 87,392 exact rational certificates; per-round certificates 7,126 / 26 / 0 / 3,396 / 263 / 2,705 / 692 / 5,929 / 67,255; 1,475.028 s. |
| 5. Threshold refinement | Last 73 dense non-candidate graphs closed via 16,793 threshold subproblems, 18,559 packets (16,793 shards + 1,766 parts), 21,784 certificates; 73/73 excluded, 0 failures, 0 open leaves; 218.280 s. |
| Total | 8,863 / 8,863 non-candidate graphs excluded; 109,176 certificates; 0 failures; 0 open leaves; 32 CPU workers, 0 GPU. |

Whole-box checking is used throughout: every split is interior, every terminal box is checked by exact rational arithmetic, and no sampling or floating-point decision enters the proof inequalities. The threshold table has 16 entries $T_0,\ldots,T_{15}$ ($T_0$ the lower sentinel, $T_{15}=17/8$ the upper sentinel) and uses the 15 adjacent brackets $[T_k,T_{k+1}]$, $0\le k\le14$. Threshold refinement is a non-candidate coverage layer: a partial weak-edge set is accepted only when it has at most 7 edges and is a canonical subgraph of the downward closure of the 73 residual non-candidate weak graphs; leaf boxes may cover extra configurations, and the certificate is valid on the entire box. The candidate weak graph `78223701` (13 weak edges) is not handled by this non-candidate path; its uniqueness is established by Layer 3 (Krawczyk rigidity ball and local uniqueness). The integer `78223701` also labels a $k=13$ threshold graph; its threshold subtree contains 109 certificate leaves, counted within the 21,784 certificates of Layer 5 and within the total 109,176 non-candidate-replay certificates (109,067 pure non-candidate-mask certificates plus the 109 threshold-subtree certificates), separate from the Layer 3 rigidity certificates.

### $\mathrm{LJ}_9$ trust boundary and the $L_8$ closure

The three subcluster lower bounds are kernel-verified unconditionally in pure Lean in `FormalChemResearch.LJ8GlobalMin` (Part I, `Unconditional/` layer): $L_5\ge-71123847/7812500$ (`Pure3DSubclusters.lj3d_n5_energy_lower_bound`), $L_6=-3267/257$ (`Pure3DLJ6.lj3d_n6_energy_lower_bound`), and $L_7\ge-165053841681/10^{10}$ (`Pure3DLJ7.lj3d_n7_energy_lower_bound`), re-exported by `UnconditionalSubclusters`. No Li (2026) subcluster constant is used. In the standalone $\mathrm{LJ}_9$ paper the sole upstream premise was $L_8\ge-19821489193/10^9$. In this consolidated monograph that premise is **eliminated by Part I's pure-Lean theorem**: the certified $\mathrm{LJ}_8$ lower endpoint $-19.821489192154760636229140601244399040831505628955$ exceeds $L_8=-19.821489193$ by $8.45239\times10^{-10}$ (Theorem 2.1 of the consolidated paper). Hence both clusters have zero external mathematical premises. The top-level `LJ9.lean` imports Part I's `Assembly` and `SubclusterFloors` (transitively `UnconditionalSubclusters`) and closes the deletion caps $4,8,10$ in Lean (`lj9_l8_floor`, `deletion_bound_with_lj8`, and `lj9_deletion_bound_v4_unconditional` in `Replay/Unconditional.lean.in`); the five-file `Unconditional/LJ9/` layer does not import Part I and keeps `deletion_bound` conditional on `hl`. No `Replay` term is constructed in the kernel; the Part II trust boundary remains the Lean 4.36 conditional assembly plus the exact-rational replay.

## Contents

- `paper/main.tex` — consolidated manuscript source (58 pages); `paper/main.pdf` — compiled PDF; `paper/references.bib` — merged, deduplicated bibliography.
- `paper/formalchem-paper.sty` — byte-identical copy of `templates/formalchem-paper.sty`.
- `paper/figures/` — all figure sources merged from both papers: `fig_unified_architecture.tex` (unified five-layer architecture), `fig_lj8_architecture.tex` (Part I architecture), `fig_lj9_architecture.tex` (Part II architecture, with $L_8$ marked as proved by Part I and discharged in Lean by top-level `LJ9.lean` via `lj9_l8_floor` and `lj9_deletion_bound_v4_unconditional`; the main theorem is shown as the combined Lean conditional assembly plus Python replay).
- `README.md`, `README.zh-CN.md` — this guide and its Chinese deep-dive.
- [`../../lean/FormalChemResearch/LJ8GlobalMin/`](../../lean/FormalChemResearch/LJ8GlobalMin/) — the v4 Lean package (Stage 1 root, `Unconditional/`, `Replay/`, `tools/`, `Audit.lean`).
- [`../../lean/FormalChemResearch/LJ8GlobalMin/LJ9.lean`](../../lean/FormalChemResearch/LJ8GlobalMin/LJ9.lean) and [`Unconditional/LJ9/`](../../lean/FormalChemResearch/LJ8GlobalMin/Unconditional/LJ9/) — Part II Lean modules (`LJ9.lean`, `LJ9UpperAndWitness.lean`, `RouteS2Separation.lean`, `LJ9WeakGraph.lean`, `LJ9AttainmentAndAssembly.lean`, `Main.lean`).

## Reading guide by section

Page bounds measured from the final compiled PDF (58 pages).

- §1 Introduction and consolidated results (Theorem 1.1; unified architecture Figure 1, p. 8; Tables 1–2, pp. 9–10; §1.3 $L_8$ closure): pp. 6–11; provenance and roadmap pp. 9–11.
- **Part I — $\mathrm{LJ}_8$**: part summary and §2 Main theorem and proof architecture (Figure 2, p. 14): pp. 12–15; §3 Setting, existence, formal assembly: pp. 15–16; §4 Layer 1 witness, rigidity, exact energy (Table 3, p. 17): pp. 16–20; §5 Layer 2 separation and diameter: pp. 20–23; §6 Layer 3 census: p. 23; §7 Layer 4 non-candidate exclusion (Table 4, p. 25): pp. 24–26; §8 Layer 5 candidate exterior and assembly: p. 26; §9 Formal verification, trust boundary, audits, reproduction (Tables 5–7, pp. 27–29): pp. 26–31; §10 Discussion: p. 31.
- **Part II — $\mathrm{LJ}_9$**: part summary and §11 Main theorem and proof architecture (Figure 3, p. 35): pp. 32–35; §12 Setting, existence, Lean assembly interface: pp. 35–38; §13 Verification summary and trust boundary (Tables 8–9, pp. 38–40): pp. 38–39; §14 Layer 1 separation and diameter (Table 10, p. 41): pp. 39–41; §15 Layer 2 weak-graph census (Table 11, p. 42): pp. 41–42; §16 Layer 3 candidate localisation, Krawczyk interval, 21-dimensional rigid slice and gluing (Tables 12–13, pp. 43–44): pp. 42–45; §17 Layers L4–L5 exact exclusion and threshold refinement (Tables 14–15, pp. 46–47): pp. 45–47; §18 Formal verification in Lean 4 (Table 16, p. 48): pp. 47–49; §19 Reproduction, archival package, discussion: pp. 49–50.
- Appendices: A exact rational data for $\mathrm{LJ}_8$ p. 51; B Lean declaration inventory for $\mathrm{LJ}_8$ pp. 51–53; C exact rational data for $\mathrm{LJ}_9$ p. 53; D source-directory and replay mapping for $\mathrm{LJ}_9$ pp. 53–55 (Table 17, p. 54); E Lean declaration inventory for $\mathrm{LJ}_9$ pp. 55–56; references pp. 56–57.

## Reproduction

```bash
# v4 package: in-repository Lean build and axiom audit (chemlib@v0.29.0 + FormalChem@v0.6.3 + Lean 4.36.0)
lake build FormalChemResearch.LJ8GlobalMin.Main FormalChemResearch.LJ8GlobalMin.Audit
python3 -B scripts/verify.py lj8-global-optimality --in-tree-only

# Part I: full replay closure (untrusted generator + real Lean 4.36.0 kernel + audit)
python3 -B -u lean/FormalChemResearch/LJ8GlobalMin/Replay/verify.py \
  /path/to/lj8_certificates_v2 /fresh/external/path \
  --packages /path/to/checkout/.lake/packages --core-jobs 2 -j 16

# Part I: independent Python cross-check from the unpacked Zenodo archive
python3 -B -I -S verify_lj8_all.py

# Part II: release archive (merge parts, verify, extract, then replay)
cat lj9_certificates_v1.tar.gz.part* > lj9_certificates_v1.tar.gz
sha256sum -c lj9_certificates_v1.tar.gz.sha256
tar -xzf lj9_certificates_v1.tar.gz
cd lj9_certificates_v1
sha256sum --quiet -c SHA256SUMS.txt
env -i CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -B -I -S verify_lj9.py --workers 32
```

The v4 replay framework lives in `lean/FormalChemResearch/LJ8GlobalMin/Replay/` (three Lean modules, the template `Unconditional.lean.in`, six Python scripts); no certificate bodies are committed. Part II's `verify_lj9.py` requires only Python 3.10+ on a Unix-like system with assertions enabled (no NumPy, SciPy, Clarabel, GPU, or network access).

## Prior work and context

- Lennard-Jones (1924), the pair potential.
- Hoare & Pal (1971); Northby (1987); Wales & Doye (1997), basin-hopping and the Cambridge Cluster Database, where the nine-particle $C_{2v}$ tricapped trigonal prism appears near $-24.113360$; Wales (2003).
- Maranas & Floudas (1994); Locatelli & Schoen (2002); Kuznetsov & Sahinidis (2025), deterministic global optimisation bounds and formulations for Lennard-Jones clusters.
- Li (2026, arXiv:2611.37098v1) and Shen (2026, arXiv:2611.09925v1), exact six- and seven-particle results and graph-geometric methods.
- FormalChem Collaboration: the two source preprints aiXiv:2612.09670v4 and aiXiv:2612.10218v1 (snapshot tag `v3.1-pre-consolidation-archive`), planar $\mathrm{LJ}_4$–$\mathrm{LJ}_7$ (Zenodo DOI 10.5281/zenodo.25580806), and the three-dimensional eight-particle Morse cluster (Zenodo DOI 10.5281/zenodo.25580820).
- Blanc & Lewin (2015); Bétermin & Zhang (2015); Bétermin (2023), crystallization and lattice-optimality context for the infinite-volume potential.
