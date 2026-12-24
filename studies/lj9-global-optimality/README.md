# Exact Global Optimality and Uniqueness of the Nine-Particle Three-Dimensional Lennard–Jones Cluster: A Computer-Assisted Proof

The collision-free global minimisers are exactly the orbit of the $C_{2v}$-symmetric tricapped trigonal prism under Euclidean isometries (including reflections) and particle relabelling. The minimum is enclosed in the exact rational interval of width $795/2^{157}\approx 4.3517\times10^{-45}$ around $-24.113360433647181097\ldots$. The claim is about global minimisers, not the entire energy sublevel.

[Paper (PDF)](paper/main.pdf) (22 pages) · [TeX source](paper/main.tex) · [Bibliography](paper/refs.bib) · [中文导读](README.zh-CN.md) · [Lean sources](../../lean/Conjectures/LJ9GlobalMin/) · [Catalogue](../../docs/CATALOG.md)

## Main result

For the untruncated Lennard–Jones pair potential $v_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6}$ and $E_9(X)=\sum_{1\le i<j\le 9}v_{\mathrm{LJ}}(|x_i-x_j|)$, every collision-free global minimiser $X\in(\mathbb R^3)^9$ equals $g\cdot Y_{C_{2v}}\cdot\sigma$ for some $g\in\mathrm{E}(3)$ (possibly orientation-reversing) and $\sigma\in S_9$. The energy satisfies
$$
E_9(Y_{C_{2v}})\in\left[-\frac{35241715755325566388987067308714664768102783122191}{2^{160}},
-\frac{35241715755325566388987067308714664768102783115831}{2^{160}}\right],
\qquad \text{width}=\frac{795}{2^{157}}.
$$
The rational cutoff is $U_9=-24113360433/10^9=-24.113360433$. The Lean rational witness `c2vConfig` is collision-free with $E_9(\texttt{c2vConfig})=-24.113360433646457023\ldots<U_9=-24.113360433$ (margin about $6.46457\times10^{-10}$). It is **not** stationary (its virial sum is $\approx-2.88677\times10^{-7}$); the true stationary point $Y$ is the unique stationary point enclosed by the 160-bit Krawczyk ball, and the uniqueness theorem refers to this true stationary global minimiser. The Krawczyk dyadic centre and the rational witness are distinct objects.

**Translation conventions.** The paper uses the centroid-zero gauge $\sum_i x_i=0$; Lean's `sublevel` uses the origin-pinned gauge $X_0=0$. The map $X\mapsto(x_i-x_0)_{i=0}^8$ is a bijection between the two gauges and preserves every pairwise squared distance and the energy. The rational witness `c2vConfig` itself is origin-pinned ($X_0=0$); translating it to centroid zero changes no distance or energy.

## Replay the archive

The release archive is published on Zenodo at DOI **10.5281/zenodo.25597237** ([https://doi.org/10.5281/zenodo.25597237](https://doi.org/10.5281/zenodo.25597237); record: [https://zenodo.org/records/25597237](https://zenodo.org/records/25597237)) as `lj9_certificates_v1.tar.gz` (7,614,244,977 bytes, about 7.09 GiB). To keep downloads reliable it is distributed as 29 parts of 256 MiB, `lj9_certificates_v1.tar.gz.part00`–`part28`, plus `lj9_certificates_v1.tar.gz.sha256` (30 files in total). The merged archive SHA-256 is `9e10ff9733a9f85c64130da71ba2d68fdbe43eed488fe1d82762ea3d34d751b6`. The extracted `lj9_certificates_v1` directory contains 27,382 files; `manifest_sha256.json` locks 27,377 core proof inputs and scripts, and `SHA256SUMS.txt` has 27,381 lines.

Merge the parts, verify the archive checksum, extract, and then run the inner checksum check and isolated replay:

```bash
cat lj9_certificates_v1.tar.gz.part* > lj9_certificates_v1.tar.gz
sha256sum -c lj9_certificates_v1.tar.gz.sha256
tar -xzf lj9_certificates_v1.tar.gz
cd lj9_certificates_v1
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

Whole-box checking is used throughout: every split is interior, every terminal box is checked by exact rational arithmetic, and no sampling or floating-point decision enters the proof inequalities. The threshold table has 16 entries $T_0,\ldots,T_{15}$ (with $T_0$ the lower sentinel and $T_{15}=17/8$ the upper sentinel) and uses the 15 adjacent brackets $[T_k,T_{k+1}]$, $0\le k\le14$. The threshold refinement is a non-candidate coverage layer: a partial weak-edge set is accepted only when it has at most 7 edges and is a canonical subgraph of the downward closure of the 73 residual non-candidate weak graphs; leaf boxes may cover extra configurations, and the certificate is valid on the entire box. The candidate weak graph `78223701` (13 weak edges) is not handled by this non-candidate path; its uniqueness is established by Layer 3 (Krawczyk rigidity ball and local uniqueness). The integer `78223701` also labels a $k=13$ threshold graph; its threshold subtree contains 109 certificate leaves, counted within the 21,784 certificates of Layer 5 and within the total 109,176 non-candidate-replay certificates (109,067 pure non-candidate-mask certificates plus the 109 threshold-subtree certificates), separate from the Layer 3 rigidity certificates.

## What Lean checks

From the repository root, `lake build Conjectures.LJ9GlobalMin.Main` builds the five core modules (all modules except `Audit`); `Audit.lean` imports `Main` and is built with `lake build Conjectures.LJ9GlobalMin.Audit` to audit all six modules (782 lines, 38 public theorem declarations plus 12 private lemmas). `Audit.lean` is configured to reject any declaration depending on axioms outside `{propext, Classical.choice, Quot.sound}`. The source contains no `sorry`, `native_decide`, or axiom declarations.

The kernel checks: the rational witness `c2vConfig` (`c2v_witness`); `lj9_diff`, which proves `DifferentiableAt` of the energy at every collision-free configuration; symmetry invariance (`lj9_invariant`); existence and compactness (`sublevel_nonempty`, `sublevel_compact`, `attain`) conditional on a `Bounds` witness; stationary force/virial, dilation and shifted-floor algebra (`RouteS2Separation.lean`); weak-graph equivariance, canonicalisation, the weak-edge cap 13, and vertex-deletion caps 4/8/10 conditional on the subcluster floors (`LJ9WeakGraph.lean`); and the conditional assembly `lj9_global_optimality_and_uniqueness`.

Important scope boundaries:

- `lj9_global_optimality_and_uniqueness` takes an explicit `Replay Y R K basis` structure as a hypothesis. No `Replay` term is constructed inside the Lean kernel; the independent Python stdlib verifier checks the mathematical certificates that discharge its fields.
- `Bounds` quantifies over the entire origin-pinned (equivalently centred) collision-free sublevel set, not only over stationary points. For compactness one may use the energy-only uniform separation $q_{ij}>1/2$ and the energy-only diameter bound $D_9=623/256$. The sharper stationary separation $r_{\min}=4479/5000$ is a Layer 1 stationary result used in the exclusion layers, not a sublevel-wide bound.
- The region energy lower bounds $-24.103360433662242\ldots$ (separation-exclusion branches) and $-24.11310786046397\ldots$ (diameter-violation region) are lower bounds on the energy of configurations in the respective violated regions, not global lower bounds on $E_9$; they exceed $U_9$ and therefore exclude those regions.

- The point group of the true stationary point $Y$ is certified independently of the witness coordinates. In the canonical labelling of mask `78223701`, the four graph automorphisms generated by $\sigma_1=(0\,1)(2\,3)(6\,7)$ and $\sigma_2=(0\,2)(1\,3)(4\,5)$ all pass the ordered-action containment check of `core/localization.py`: the permuted distance interval lies in the Krawczyk box of half-width $2^{-40}$ around the 160-bit centre, which contains a unique stationary point. Hence every pairwise distance of $Y$ is invariant under $\sigma_1,\sigma_2$; their fixed triples $\{4,5,8\}$ and $\{6,7,8\}$ are noncollinear, so the corresponding isometries are reflections, and $|\operatorname{Aut}(G)|=4$ gives the upper bound. Thus the point group is exactly $C_{2v}$ of order 4.

The three subcluster lower bounds are kernel-verified unconditionally in pure Lean in the companion `Conjectures.LJ8GlobalMin` development: `Pure3DSubclusters.lj3d_n5_energy_lower_bound` ($L_5=-71123847/7812500$), `Pure3DLJ6.lj3d_n6_energy_lower_bound` ($L_6=-3267/257$), and `Pure3DLJ7.lj3d_n7_energy_lower_bound` ($L_7=-165053841681/10000000000$), re-exported by `UnconditionalSubclusters`. No Li (2026) subcluster constant is used. The sole upstream numerical premise is $L_8\ge -19821489193/10^9$, conservative by $8.45239\times10^{-10}$ from the published $\mathrm{LJ}_8$ lower endpoint $-19.821489192154760636229140601244399040831505629415$ (aiXiv:2612.09670v3; Zenodo dataset DOI 10.5281/zenodo.25583006).

## Contents

- `paper/` — manuscript source, bibliography, and compiled `main.pdf` (22 pages).
- `README.md` — this guide.
- `README.zh-CN.md` — Chinese deep-dive guide.
- `../../lean/Conjectures/LJ9GlobalMin/` — the six Lean 4 modules: `LJ9UpperAndWitness.lean`, `RouteS2Separation.lean`, `LJ9WeakGraph.lean`, `LJ9AttainmentAndAssembly.lean`, `Main.lean`, `Audit.lean`, plus [module README](../../lean/Conjectures/LJ9GlobalMin/README.md).
- Archive (published): [`lj9_certificates_v1.tar.gz`](https://doi.org/10.5281/zenodo.25597237) — DOI `10.5281/zenodo.25597237`, 29 parts of 256 MiB plus `lj9_certificates_v1.tar.gz.sha256`, merged SHA-256 `9e10ff9733a9f85c64130da71ba2d68fdbe43eed488fe1d82762ea3d34d751b6`. Extracted contents: `verify_lj9.py`, `verify_summary.json`, `manifest_sha256.json`, `SHA256SUMS.txt`, `README.md`, `LICENSE`, and the certificate trees.

## Verification commands

```bash
# Lean suite and axiom audit
lake build Conjectures.LJ9GlobalMin.Main
lake build Conjectures.LJ9GlobalMin.Audit
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.LJ9GlobalMin.LJ9AttainmentAndAssembly \
  LJ9GlobalMin.lj9_global_optimality_and_uniqueness

# Release archive: merge parts, verify, extract, then replay
cat lj9_certificates_v1.tar.gz.part* > lj9_certificates_v1.tar.gz
sha256sum -c lj9_certificates_v1.tar.gz.sha256
tar -xzf lj9_certificates_v1.tar.gz
cd lj9_certificates_v1
sha256sum --quiet -c SHA256SUMS.txt
env -i CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -B -I -S verify_lj9.py --workers 32
```

## Reading guide by section

Page bounds measured from the final compiled PDF (22 pages).

- §1 Introduction and main theorem: pp. 2–4; Figure 1 proof architecture: p. 4.
- §2 Setting, existence, and formal assembly interface: pp. 4–7.
- §3 Proof architecture, verification summary, trust boundary (Tables 1–2): pp. 7–9.
- §4 Layer 1 separation and diameter: pp. 9–10 (Table 3).
- §5 Layer 2 weak-graph census: pp. 10–11 (Table 4).
- §6 Layer 3 candidate localisation, rational witness, Krawczyk interval, 21-dimensional rigid slice and gluing: pp. 11–14 (Tables 5–6).
- §7 Layers L4–L5 exact exclusion and threshold refinement: pp. 14–16 (Table 7 on p. 14, Table 8 on p. 16).
- §8 Formal verification in Lean 4: pp. 16–17 (Table 9).
- §9 Reproduction, archival package, and discussion: pp. 17–19.
- Appendix A exact rational data (p. 19), Appendix B archive path mapping (pp. 19–20, Table 10), Appendix C Lean declaration inventory (pp. 20–21); references pp. 21–22.

## Prior work and context

- Lennard-Jones (1924), the pair potential.
- Hoare & Pal (1971); Northby (1987); Wales & Doye (1997), basin-hopping and the Cambridge Cluster Database, where the nine-particle $C_{2v}$ tricapped trigonal prism appears near $-24.113360$; Wales (2003).
- Maranas & Floudas (1994); Locatelli & Schoen (2002); Kuznetsov & Sahinidis (2025), deterministic global optimisation bounds and formulations for Lennard-Jones clusters.
- Li (2026, arXiv:2611.37098v1) and Shen (2026, arXiv:2611.09925v1), exact six- and seven-particle results and graph-geometric methods.
- FormalChem Collaboration, three-dimensional $\mathrm{LJ}_8$ (aiXiv:2612.09670v3; Zenodo DOI 10.5281/zenodo.25583006), planar $\mathrm{LJ}_4$–$\mathrm{LJ}_7$ (Zenodo DOI 10.5281/zenodo.25580806), and the three-dimensional eight-particle Morse cluster (Zenodo DOI 10.5281/zenodo.25580820).
- Blanc & Lewin (2015); Bétermin & Zhang (2015); Bétermin (2023), crystallization and lattice-optimality context for the infinite-volume potential.
