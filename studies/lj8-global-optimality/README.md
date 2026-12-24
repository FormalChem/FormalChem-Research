# Exact Global Optimality and Uniqueness of the Eight-Particle Three-Dimensional Lennard–Jones Cluster: A Computer-Assisted Proof (v3)

The collision-free global minimisers are exactly the orbit of the $C_s$-symmetric capped pentagonal bipyramid under Euclidean isometries (including reflections) and particle relabelling. The minimum is near $-19.8214891921547606$ and is enclosed in a closed interval of width exactly $9.31\times10^{-46}$. The claim is about global minimisers, not the entire energy sublevel.

[Paper (PDF)](paper/main.pdf) (17 pages) · [TeX source](paper/main.tex) · [中文导读](README.zh-CN.md) · [Lean sources](../../lean/Conjectures/LJ8GlobalMin/) · [Catalogue](../../docs/CATALOG.md)

## Replay v2

Download `lj8_certificates_v2.tar.gz` from the [Zenodo dataset DOI **10.5281/zenodo.25583006**](https://zenodo.org/records/25583006). The archive is 177,329,224 bytes and contains 1,080 files including `README.md`, `LICENSE`, and `SHA256SUMS.txt`. Its SHA-256 is `7e1bc530502327071de34ba51d2da3676941ec10b3c13644518374b3c3c8eee4`.

Extract it and run from the directory containing the verifier:

```bash
python3 -B -I -S verify_lj8_all.py
```

Use Python 3.10+ on a Unix-like system with `resource`; keep assertions enabled. The clean reference run took **434.69 seconds** with 16 CPU workers, **0 failures**, and **0 open leaves**. Only the Python standard library is required: no NumPy, SciPy, Clarabel, GPU, or network access. All code and certificates are distributed in the archive; proof comparisons cover entire boxes rather than samples.

| Layer | v2 replay result |
|---|---|
| 1. Witness and rigidity | Krawczyk stationary point; 160-bit outward arithmetic, 32 Taylor slices, radius $R=1/25=0.0400$. The distance-to-Gram comparison has four units of $2^{-160}$ of strict slack; the Procrustes comparison is strict. |
| 2. Stationary radial bounds | Route-S2: 12 tasks, 26 continuous sections, 2,464 boxes; $r_{\min}>0.9013$ (minimum energy slack $\approx0.177072$). Independent replay check of Li's diameter bound $D_8<2.4827$ (Theorem 1.3, Eq. (8); energy slack $\approx1.311\times10^{-4}$). |
| 3. Weak-graph census | Orbit mass 24,821,333: 1,501 isomorphism classes, 445 removed by deletion, 1,056 survivors. |
| 4. Non-candidate exclusion | 1,055/1,055 trees, 8,597 nodes, 4,826 leaves; minimum dual gap above $U_8$ about $1.087\times10^{-5}$. |
| 5. Candidate exterior | Canonical mask `304679`, labelled mask `153240326`: 497 nodes, 249 exterior leaves, 0 open; minimum dual gap about $1.375\times10^{-5}$. Equality at the distance cutoff is excluded; the remaining region aligns inside Layer 1's rigidity ball. |
| Tree total | 9,094 nodes, 5,075 leaves, 0 failures, 0 open leaves. |

## What Lean checks

From the repository root, `lake build Conjectures.LJ8GlobalMin.Main` builds the conditional assembly theorem and general lemmas. It does not run the Python replay. The locked assembly uses a different fixed radius and different budgets: the present manuscript applies the parameterised Procrustes and rigidity arguments to the new data explicitly, rather than claiming a new Lean instance or that Lean checks the arithmetic of all five layers. The narrow energy interval is obtained by a separate rational Taylor estimate on the released stationary-point box.

The imported mathematical premises are the $L_5,L_6,L_7$ energy bounds from [Li (2026), arXiv:2611.37098v1](https://arxiv.org/abs/2611.37098v1), in the untruncated potential normalisation of Eq. (2): Prop. B.1 Eq. (66), Thm. 1.1 Eq. (3), and Thms. 1.2–1.3, respectively. Li's Theorem 1.3, Eq. (8) is the source of the diameter bound $D_8<2.4827$ and its 1,024-subinterval endpoint method; the v2 replay independently re-checks that bound rather than claiming a new derivation. The repository's [`evidence/`](evidence/) directory contains historical material; the dataset DOI above identifies the v2 inputs and entry point.
