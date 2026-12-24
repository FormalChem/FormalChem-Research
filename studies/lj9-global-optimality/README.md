# Exact Global Optimality and Uniqueness of the Nine-Particle Three-Dimensional Lennard–Jones Cluster: A Computer-Assisted Proof

The collision-free global minimisers are exactly the orbit of the $C_{2v}$-symmetric tricapped trigonal prism under Euclidean isometries (including reflections) and particle relabelling. The minimum is enclosed in the exact rational interval of width $795/2^{157}\approx 4.3517\times10^{-45}$ around $-24.113360433647181097\ldots$. The claim is about global minimisers, not the entire energy sublevel.

[Paper (PDF)](paper/main.pdf) (20 pages) · [TeX source](paper/main.tex) · [Bibliography](paper/refs.bib) · [中文导读](README.zh-CN.md) · [Lean sources](../../lean/Conjectures/LJ9GlobalMin/) · [Catalogue](../../docs/CATALOG.md)

## Main result

For the untruncated Lennard–Jones pair potential $v_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6}$ and $E_9(X)=\sum_{1\le i<j\le 9}v_{\mathrm{LJ}}(|x_i-x_j|)$, every collision-free global minimiser $X\in(\mathbb R^3)^9$ equals $g\cdot Y_{C_{2v}}\cdot\sigma$ for some $g\in\mathrm{E}(3)$ (possibly orientation-reversing) and $\sigma\in S_9$. The energy satisfies
$$
E_9(Y_{C_{2v}})\in\left[-\frac{35241715755325566388987067308714664768102783122191}{2^{160}},
-\frac{35241715755325566388987067308714664768102783115831}{2^{160}}\right],
\qquad \text{width}=\frac{795}{2^{157}}.
$$
The rational cutoff is $U_9=-24113360433/10^9=-24.113360433$. The Lean rational witness `c2vConfig` is collision-free with $E_9(\texttt{c2vConfig})=-24.113360433646457023\ldots<U_9=-24.113360433$ (margin about $6.46457\times10^{-10}$). It is **not** stationary (its virial sum is $\approx-2.89\times10^{-7}$); the true stationary point $Y$ is the unique stationary point enclosed by the 160-bit Krawczyk ball, and the uniqueness theorem refers to this true stationary global minimiser. The Krawczyk dyadic centre and the rational witness are distinct objects.

## Replay the archive

The completed release archive is `lj9_certificates_v1` (27,382 files, about 7.09 GiB; `manifest_sha256.json` locks 27,377 core proof inputs and scripts; `SHA256SUMS.txt` has 27,381 lines). Its Zenodo upload is pending, so this initial draft uses the placeholder DOI **10.5281/zenodo.[PENDING_LJ9_DOI]**; the minted DOI and outer archive SHA-256 will be bound here after upload.

Extract the archive, change to the directory containing `verify_lj9.py`, and run the checksum check and the isolated replay:

```bash
sha256sum --quiet -c SHA256SUMS.txt
env -i CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -B -I -S verify_lj9.py --workers 32
```

Use Python 3.10+ on a Unix-like system with assertions enabled. Only the Python standard library is required: no NumPy, SciPy, Clarabel, GPU, or network access. The reference run recorded in `verify_summary.json` reported `sha256_verified=true`, `files_verified=27377`, `workers=32`, `excluded=8863`, `certificates=109176`, `failures=0`, `open_leaves=0`, `clarabel_imported=false`, `wall_ms=1714798` (1,714.798 s; 28 min 34.8 s), and `cpu_ms=54175670` (15.049 CPU hours).

| Layer | Final reference replay result |
|---|---|
| 1. Separation and diameter | $r_{\min}=4479/5000=0.8958$ and $D_9=623/256=2.43359375$ at weak threshold $\tau=1/8$; 111 tasks, 808 branches, 69,519 boxes, 101 diameter leaves; region energy lower bounds $-24.103360433662242\ldots$ and $-24.11310786046397\ldots$, each strictly above $U_9$; 1.764 s. |
| 2. Weak-graph census | 59,924 nine-vertex graph classes (at most 15 edges) → 22,376 classes at the weak-edge cap 13 → 8,864 orbits = 8,863 non-candidate classes + the unique candidate `78223701` (`aut=4`, 13 weak edges); 7.269 s. |
| 3. Candidate rigidity and exterior exclusion | Krawczyk stationary enclosure below $U_9$; 160-bit intervals, 32 slices; outer rigidity ball $R=1/32$, inner gluing ball $R=49/2048$; 41-node exterior tree (20 splits, 20 energy leaves, 1 glue leaf, 0 open); 3.326 s. |
| 4. Individual-graph exclusion rounds 1–9 | 8,790 / 8,863 non-candidate graphs excluded with 87,392 exact rational certificates; per-round certificates 7,126 / 26 / 0 / 3,396 / 263 / 2,705 / 692 / 5,929 / 67,255; 1,475.028 s. |
| 5. Threshold refinement | Last 73 dense non-candidate graphs closed via 16,793 threshold subproblems, 18,559 packets (16,793 shards + 1,766 parts), 21,784 certificates; 73/73 excluded, 0 failures, 0 open leaves; 218.280 s. |
| Total | 8,863 / 8,863 non-candidate graphs excluded; 109,176 certificates; 0 failures; 0 open leaves; 32 CPU workers, 0 GPU. |

Whole-box checking is used throughout: every split is interior, every terminal box is checked by exact rational arithmetic, and no sampling or floating-point decision enters the proof inequalities. The threshold partition uses 15 ordered squared-distance thresholds; the candidate mask `78223701` also appears as a $k=13$ threshold graph, but the residual-subgraph filter (all 73 residual weak graphs have at most 7 edges) forces edge 16 strong ($q_{16}\le 2553/1024=2.4931640625$) while the candidate witness has $q_{16}=2.6344825420\ldots$; thus that threshold tree never touches the candidate weak-graph domain.

## What Lean checks

From the repository root, `lake build Conjectures.LJ9GlobalMin.Main` builds the six-module suite (782 lines, 38 public theorem declarations plus 12 private lemmas). `Audit.lean` is configured to reject any declaration depending on axioms outside `{propext, Classical.choice, Quot.sound}`. The source contains no `sorry`, `native_decide`, or axiom declarations.

The kernel checks: the rational witness `c2vConfig` (`c2v_witness`); `lj9_diff`, which proves `DifferentiableAt` of the energy at every collision-free configuration; symmetry invariance (`lj9_invariant`); existence and compactness (`sublevel_nonempty`, `sublevel_compact`, `attain`) conditional on a `Bounds` witness; stationary force/virial, dilation and shifted-floor algebra (`RouteS2Separation.lean`); weak-graph equivariance, canonicalisation, the weak-edge cap 13, and vertex-deletion caps 4/8/10 conditional on the subcluster floors (`LJ9WeakGraph.lean`); and the conditional assembly `lj9_global_optimality_and_uniqueness`.

Important scope boundaries:

- `lj9_global_optimality_and_uniqueness` takes an explicit `Replay Y R K basis` structure as a hypothesis. No `Replay` term is constructed inside the Lean kernel; the independent Python stdlib verifier checks the mathematical certificates that discharge its fields.
- `Bounds` quantifies over the entire centred collision-free sublevel set, not only over stationary points. For compactness one may use the energy-only uniform separation $q_{ij}>1/2$ and the energy-only diameter bound $D_9=623/256$. The sharper stationary separation $r_{\min}=4479/5000$ is a Layer 1 stationary result used in the exclusion layers, not a sublevel-wide bound.
- The region energy lower bounds $-24.103360433662242\ldots$ (separation-exclusion branches) and $-24.11310786046397\ldots$ (diameter-violation region) are lower bounds on the energy of configurations in the respective violated regions, not global lower bounds on $E_9$; they exceed $U_9$ and therefore exclude those regions.

The three subcluster lower bounds are kernel-verified unconditionally in pure Lean in the companion `Conjectures.LJ8GlobalMin` development: `Pure3DSubclusters.lj3d_n5_energy_lower_bound` ($L_5=-71123847/7812500$), `Pure3DLJ6.lj3d_n6_energy_lower_bound` ($L_6=-3267/257$), and `Pure3DLJ7.lj3d_n7_energy_lower_bound` ($L_7=-165053841681/10000000000$), re-exported by `UnconditionalSubclusters`. No Li (2026) subcluster constant is used. The sole upstream numerical premise is $L_8\ge -19821489193/10^9$, conservative by $8.45239\times10^{-10}$ from the published $\mathrm{LJ}_8$ lower endpoint $-19.821489192154760636229140601244399040831505629415$ (aiXiv:2612.09670v3; Zenodo dataset DOI 10.5281/zenodo.25583006).

## Contents

- `paper/` — 20-page manuscript source, bibliography, and compiled `main.pdf`.
- `README.md` — this guide.
- `README.zh-CN.md` — Chinese deep-dive guide.
- `../../lean/Conjectures/LJ9GlobalMin/` — the six Lean 4 modules: `LJ9UpperAndWitness.lean`, `RouteS2Separation.lean`, `LJ9WeakGraph.lean`, `LJ9AttainmentAndAssembly.lean`, `Main.lean`, `Audit.lean`, plus [module README](../../lean/Conjectures/LJ9GlobalMin/README.md).
- Archive (pending upload): `lj9_certificates_v1` — `verify_lj9.py`, `verify_summary.json`, `manifest_sha256.json`, `SHA256SUMS.txt`, `README.md`, `LICENSE`, and the certificate trees. Placeholder DOI: `10.5281/zenodo.[PENDING_LJ9_DOI]`.

## Verification commands

```bash
# Lean suite and axiom audit
lake build Conjectures.LJ9GlobalMin.Main
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.LJ9GlobalMin.LJ9AttainmentAndAssembly \
  LJ9GlobalMin.lj9_global_optimality_and_uniqueness

# Release archive (after extraction)
sha256sum --quiet -c SHA256SUMS.txt
env -i CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -B -I -S verify_lj9.py --workers 32
```

## Prior work and context

- Lennard-Jones (1924), the pair potential.
- Hoare & Pal (1971); Northby (1987); Wales & Doye (1997), basin-hopping and the Cambridge Cluster Database, where the nine-particle $C_{2v}$ tricapped trigonal prism appears near $-24.113360$; Wales (2003).
- Maranas & Floudas (1994); Locatelli & Schoen (2002); Kuznetsov & Sahinidis (2025), deterministic global optimisation bounds and formulations for Lennard-Jones clusters.
- Li (2026, arXiv:2611.37098v1) and Shen (2026, arXiv:2611.09925v1), exact six- and seven-particle results and graph-geometric methods.
- FormalChem Collaboration, three-dimensional $\mathrm{LJ}_8$ (aiXiv:2612.09670v3; Zenodo DOI 10.5281/zenodo.25583006), planar $\mathrm{LJ}_4$–$\mathrm{LJ}_7$ (Zenodo DOI 10.5281/zenodo.25580806), and the three-dimensional eight-particle Morse cluster (Zenodo DOI 10.5281/zenodo.25580820).
- Blanc & Lewin (2015); Bétermin & Zhang (2015); Bétermin (2023), crystallization and lattice-optimality context for the infinite-volume potential.
