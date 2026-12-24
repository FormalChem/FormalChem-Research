# Exact Global Optimality and Uniqueness of the Nine-Particle Three-Dimensional Lennard-Jones Cluster (Lean 4 suite)

This directory contains the Lean 4.36.0 formalization suite for the global optimality and uniqueness of the nine-particle three-dimensional Lennard-Jones cluster at the $C_{2v}$-symmetric tricapped trigonal prism, together with the companion manuscript sources under `studies/lj9-global-optimality/paper/`.

> **Verification status (Lean 4.36.0 / Mathlib v4.36.0).** **6 Lean 4 modules**, **782 lines**, **38 public theorem declarations** plus **12 private lemmas**, with **zero `sorry`**, **zero `native_decide`** and no axiom declarations. `Audit.lean` is configured to reject any declaration depending on axioms outside the standard set `{propext, Classical.choice, Quot.sound}`. The assembly is conditional on an explicit `Replay` structure; no `Replay` term is constructed inside the Lean kernel. The three subcluster bounds $L_5,L_6,L_7$ are proved unconditionally in pure Lean in the companion `Conjectures.LJ8GlobalMin` development. The replay archive is published on Zenodo at DOI `10.5281/zenodo.25597237` (https://doi.org/10.5281/zenodo.25597237).

---

## The Problem and the Result

For $N$ identical particles at positions $X=(x_1,\dots,x_N)\in(\mathbb R^3)^N$, the Lennard-Jones energy is
$$E_N(X)=\sum_{1\le i<j\le N}\bigl(|x_i-x_j|^{-12}-2|x_i-x_j|^{-6}\bigr).$$
The rational cutoff used throughout is
$$U_9=-\frac{24113360433}{10^9}=-24.113360433.$$
The main result (Theorem 1.1 of the companion manuscript) states that every collision-free global minimiser $X\in(\mathbb R^3)^9$ is congruent under $\mathrm{E}(3)$ (including orientation-reversing isometries) and particle relabelling $S_9$ to the $C_{2v}$-symmetric tricapped trigonal prism $Y_{C_{2v}}$, and that
$$E_9(Y_{C_{2v}})\in\left[-\frac{35241715755325566388987067308714664768102783122191}{2^{160}},
-\frac{35241715755325566388987067308714664768102783115831}{2^{160}}\right],$$
an exact rational interval of width $795/2^{157}\approx 4.3517\times10^{-45}$ around $-24.113360433647181097\ldots$.

### Three distinct configurations

1. **Lean rational witness `c2vConfig`** (module `LJ9UpperAndWitness.lean`): exact rational coordinates with denominator $10^7$; collision-free and $E_9(\texttt{c2vConfig})=-24.113360433646457023\ldots<U_9$ (margin about $6.46457\times10^{-10}$). It is **not stationary**: its virial sum is $\approx-2.88677\times10^{-7}$.
2. **Krawczyk dyadic centre $c$**: a 160-bit point in the reduced gauge chart; its energy upper bound is recorded in the certificate, but $c$ is not asserted to be stationary.
3. **True stationary point $Y$**: the unique stationary point enclosed by the certified Krawczyk ball; the exact energy interval above encloses $E_9(Y)$. The global optimality and uniqueness theorem refers to $Y$ and its $\mathrm{E}(3)\times S_9$ orbit, not to `c2vConfig` or to the dyadic centre $c$.

## Modules and declaration inventory

| Module | Lines | Content and public theorems |
|---|---:|---|
| `LJ9UpperAndWitness.lean` | 84 | `U9`, rational witness `c2vConfig`; `c2v_witness`, `energy_half_sum`, `lj9_invariant`, `lj9_diff` (4). Private: `sqDist_comm`, `two_mul_sum_unordered`. |
| `RouteS2Separation.lean` | 416 | `virialTerm`, `shiftedLjPair`, `shiftedLjEnergy`, `translateParticle`, `factor`, `dilation`, `Group9`, `bond`, `crossSum`, `block`; public theorems `ljEnergy_hasDerivAt_translateParticle_zero`, `stationary_force`, `stationary_force_vector`, `stationary_virial_zero`, `stationary_shift`, `dilation_pair`, `shifted_floor`, `short_root`, `weak_long`, `axial_split`, `unit_axis`, `axial_transverse_balance`, `transverse_projection`, `contact_direction`, `schur_distance`, `block_energy`, `block_floor`, `dual_seven`, `seven_bounds` (19). |
| `LJ9WeakGraph.lean` | 136 | `Cloud`, `Perm9`, `radial`, `tauWeakGraph`, `permEdge`, `orbit`, `canonical`, `deletionFloor`; public theorems `radial_pair`, `radial_energy`, `mem_weak`, `weak_equivariant`, `orbit_relabel`, `canonical_mem`, `canonical_relabel`, `weak_card`, `weak_max`, `retained_floor`, `deletion_bound` (11). |
| `LJ9AttainmentAndAssembly.lean` | 103 | `sublevel`, `Bounds`, `Replay`; public theorems `sublevel_nonempty`, `sublevel_compact`, `attain`, `lj9_global_optimality_and_uniqueness` (4). |
| `Main.lean` | 2 | Import entry point for `RouteS2Separation` and `LJ9AttainmentAndAssembly`. |
| `Audit.lean` | 41 | `run_cmd` axiom audit: checks all five suite modules are imported and every declaration in the namespace depends only on `{propext, Classical.choice, Quot.sound}`; reports declaration and public theorem counts. |

Total: 782 lines; 38 public theorem declarations and 12 private lemmas.

## What the kernel checks, and what it does not

### Checked by the Lean 4 kernel

- **Rational witness.** `c2v_witness` proves `CollisionFree c2vConfig` and
  `ljEnergy 3 9 c2vConfig < U9`, where `U9 = -24113360433 / 10^9`.
- **Differentiability and invariance.** `lj9_diff` proves `DifferentiableAt` of `ljEnergy 3 9` at every collision-free configuration (differentiability, not differentiability on the whole space); `lj9_invariant` proves invariance under the symmetry action used by the assembly.
- **Existence and compactness.** Lean's `sublevel` uses the origin-pinned gauge $X_0=0$; the paper's centroid-zero gauge $\sum_i x_i=0$ is bijective to it by translation, which preserves all squared distances and the energy. `sublevel_nonempty` exhibits the rational witness in this (origin-pinned) sublevel set. Given a `Bounds` witness, `sublevel_compact` proves compactness of the sublevel set and `attain` proves existence of a global minimiser.
  The `Bounds` fields quantify over the entire origin-pinned (equivalently centred) collision-free **sublevel** set, not only over stationary points. For compactness one may take the energy-only uniform separation $q_{ij}>1/2$ and the energy-only diameter bound $D_9=623/256$; the sharper stationary separation $r_{\min}=4479/5000$ is a Layer 1 stationary result used in the exclusion layers and is not a sublevel-wide bound.
- **Stationary force, virial and separation algebra.** `RouteS2Separation.lean` proves the translation derivative, the stationary force identities, the virial identity, the virial shift, dilation/shifted-subcluster floors, short-root/weak-long inequalities at cutoff $8958/10000$, axial/transverse balance, Schur distance bounds, and seven-point block bounds.
- **Weak graph and deletion.** `LJ9WeakGraph.lean` proves radial/square-distance energy equality, weak-graph equivariance and canonicalisation, `weak_max` (at most 13 weak edges for $E_9\le U_9$), `retained_floor`, and `deletion_bound` with caps 4, 8 and 10 conditional on the subcluster floor hypothesis `hl`. `deletionFloor` returns $L_8=-19821489193/10^9$ for $k=1$, $L_7=-165053841681/10^{10}$ for $k=2$, and $L_6=-3267/257$ for $k=3$.
- **Conditional assembly.** `lj9_global_optimality_and_uniqueness` is
  `Replay Y R K basis -> ...`: it takes the `Replay` structure as an explicit hypothesis and returns global optimality of $Y$ and uniqueness up to congruence of every global minimiser. No `Replay` term is constructed inside the Lean kernel.
- **Point group of the true stationary point.** The $C_{2v}$ identification of the true stationary point $Y$ is certified in the replay, not in Lean: in `candidate.py`/`core/localization.py`, all four automorphisms of mask `78223701` (generated by $\sigma_1=(0\,1)(2\,3)(6\,7)$ and $\sigma_2=(0\,2)(1\,3)(4\,5)$) pass the exact interval containment of the permuted distance chart into the Krawczyk box of half-width $2^{-40}$, which contains a unique stationary point; the noncollinear fixed triples yield two reflections, and $|\operatorname{Aut}(G)|=4$ gives the upper bound.

### Not checked by Lean (checked by the independent exact-rational verifier)

The kernel does **not** evaluate the Krawczyk/Hessian interval arithmetic, construct the stationary point, run the weak-graph census, or check the 109,176 exclusion certificates. Those are checked by the independent Python standard-library verifier `verify_lj9.py` in the release archive `lj9_certificates_v1` (Zenodo DOI `10.5281/zenodo.25597237`; archive `lj9_certificates_v1.tar.gz`, 7,614,244,977 bytes, distributed as 29 parts of 256 MiB plus `lj9_certificates_v1.tar.gz.sha256`; merged SHA-256 `9e10ff9733a9f85c64130da71ba2d68fdbe43eed488fe1d82762ea3d34d751b6`; 27,382 files, about 7.09 GiB; `manifest_sha256.json` covers 27,377 core proof inputs and scripts; reference run 1,714.798 s, 15.049 CPU hours, 32 workers, 0 GPU, `clarabel_imported=false`, `sha256_verified=true`, 0 failures, 0 open leaves, 109,176 certificates). The verifier checks the mathematical certificates that discharge the `Replay` fields.

### Upstream premises and region lower bounds

- **$N\le7$: zero external preprint premises.** $L_5=-71123847/7812500$, $L_6=-3267/257$, and $L_7=-165053841681/10000000000$ are proved unconditionally in pure Lean in `Conjectures.LJ8GlobalMin` (`Pure3DSubclusters`, `Pure3DLJ6`, `Pure3DLJ7`, re-exported by `UnconditionalSubclusters.lj3d_n5_energy_lower_bound`, `lj3d_n6_energy_lower_bound`, `lj3d_n7_energy_lower_bound`), using only `{propext, Classical.choice, Quot.sound}`. No Li (2026) subcluster constant is used.
- **$N=8$: the sole upstream numerical premise.** $L_8\ge -19821489193/10^9$, conservative by $8.45239\times10^{-10}$ from the published $\mathrm{LJ}_8$ lower endpoint $-19.821489192154760636229140601244399040831505629415$ (aiXiv:2612.09670v3; Zenodo dataset DOI 10.5281/zenodo.25583006).
- **Region energy lower bounds.** The separation replay's $-24.103360433662242\ldots$ (separation-exclusion branches) and $-24.11310786046397\ldots$ (diameter-violation region) are lower bounds on the energy of configurations in the respective violated/excluded regions, not global lower bounds on $E_9$; both strictly exceed $U_9$.

## Directory layout

| Path | Contents |
|---|---|
| `LJ9UpperAndWitness.lean` | `U9`, rational witness `c2vConfig`, differentiability and invariance |
| `RouteS2Separation.lean` | Stationary force/virial, dilation, axial/transverse and block algebra |
| `LJ9WeakGraph.lean` | Weak graph, canonicalization, weak-edge cap, deletion bounds |
| `LJ9AttainmentAndAssembly.lean` | `sublevel`, `Bounds`, `Replay`, compactness, attainment, assembly |
| `Main.lean` | Import entry point |
| `Audit.lean` | Standard-axiom audit |
| `../../../studies/lj9-global-optimality/` | Companion paper, bibliography, English and Chinese guides |
| Archive `lj9_certificates_v1` (published on Zenodo; DOI `10.5281/zenodo.25597237`; `lj9_certificates_v1.tar.gz` in 29 parts plus SHA-256 file) | `verify_lj9.py`, `verify_summary.json`, `manifest_sha256.json`, `SHA256SUMS.txt`, certificate trees |

## Reproduction and verification

From the repository root:

```bash
# Compile the five core modules and the audit module (which imports Main)
lake build Conjectures.LJ9GlobalMin.Main
lake build Conjectures.LJ9GlobalMin.Audit

# Axiom audit of the assembly theorem
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.LJ9GlobalMin.LJ9AttainmentAndAssembly \
  LJ9GlobalMin.lj9_global_optimality_and_uniqueness
```

From the downloaded archive parts:

```bash
cat lj9_certificates_v1.tar.gz.part* > lj9_certificates_v1.tar.gz
sha256sum -c lj9_certificates_v1.tar.gz.sha256
tar -xzf lj9_certificates_v1.tar.gz
cd lj9_certificates_v1
sha256sum --quiet -c SHA256SUMS.txt
env -i CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -B -I -S verify_lj9.py --workers 32
```

Python 3.10+ is required on a Unix-like system with assertions enabled; only the Python standard library is used (no NumPy, SciPy, Clarabel, GPU or network access). The Lean build does not run the Python replay and the replay does not read the Lean sources.

## Prior work and context

- J. E. Lennard-Jones (1924), the pair potential.
- M. R. Hoare and P. Pal (1971); J. A. Northby (1987); D. J. Wales and J. P. K. Doye (1997); D. J. Wales (2003), cluster energetics, basin-hopping and the Cambridge Cluster Database.
- C. D. Maranas and C. A. Floudas (1994); M. Locatelli and F. Schoen (2002); A. Kuznetsov and N. V. Sahinidis (2025), deterministic global optimisation bounds and formulations.
- X. Li (2026, arXiv:2611.37098v1) and L. Shen (2026, arXiv:2611.09925v1), exact six- and seven-particle results.
- FormalChem Collaboration: three-dimensional $\mathrm{LJ}_8$ (aiXiv:2612.09670v3; Zenodo DOI 10.5281/zenodo.25583006), planar $\mathrm{LJ}_4$–$\mathrm{LJ}_7$ (Zenodo DOI 10.5281/zenodo.25580806), and the three-dimensional eight-particle Morse cluster at $\rho=3$ (Zenodo DOI 10.5281/zenodo.25580820).
