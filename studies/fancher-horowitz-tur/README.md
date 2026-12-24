# Sharp Dimension and Graph-Minor Thresholds, Adjoint Trilinear Duality, and Machine-Checked Verification of the Fancher-Horowitz Nonequilibrium Response Conjectures

Sharp dimension and graph-minor thresholds, adjoint trilinear duality, and machine-checked verification of the Fancher-Horowitz nonequilibrium response conjectures. The paper proves the rate-only conjectures below sharp state-count ($N \le 4$) and $K_4$-minor thresholds and refutes them for $N \ge 5$ on an explicit 5-state graph.

- **Domain (chemlib):** `StatisticalMechanics`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/)
- **Tools:** [`studies/fancher-horowitz-tur/tools/`](tools/README.md)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The repository contains 60 Lean files (25,018 lines, 476 public theorems, standard axioms only): the 26-file base suite (20,663 lines, 243 theorems), the 33-file `FixedWDAndSI1/` extension (3,427 lines, 224 theorems) including 642/642 kernel-checked per-root SI-1 certificates across five graphs and the unconditional all-$N$ SI Theorem 1 (`all_N_si1`, `all_N_multiSI1`) with the support bound $|\mathrm{supp}(\sigma)|\le 2N-2$ (`all_N_support_card_le`), and the standalone `BipartiteCutAllN.lean` (928 lines, 9 theorems, not imported by `Main.lean`). The all-$N$ extension was built and audited on branch `research/integration` at commit `10999010` via `FixedWDAndSI1/Audit.lean` (`nonstandard=0` is a literal printed only after `throwError` rejects any axiom outside the standard three). Two base-suite bridges close earlier informal steps. `MarkovTreeBridge.lean` (200 lines, 12 theorems) builds the finite CTMC generator, proves that a strongly connected graph with positive rates has a unique, strictly positive normalized stationary law (`markov_tree`), and identifies the algebraic `logResponse` with the actual `HasDerivAt` derivative of $\ln\pi$ when $d_e$ is the logarithmic derivative of the rates along a differentiable positive rate curve (`ctmc_logResponse`, `stationary_logResponse`). `TreewidthEquivalence.lean` (409 lines, 7 theorems) defines explicit tree decompositions (`BagTree`, `TreeDecomposition`, `HasTreewidthLeTwo`) and the transparent alias `K4MinorFree := NoK4Minor`; `hasTreewidthLeTwo_iff_k4MinorFree` assumes a symmetric loopless relation (finite simple undirected graphs), `hasTreewidthLeTwo_underlyingUndir_iff` holds on the underlying graph of any digraph without further hypotheses, and `conjectures_treewidthLeTwo`, `observable_bound_treewidthLeTwo` and `ctmc_observable_bound_treewidthLeTwo` take `HasTreewidthLeTwo` of the underlying graph directly. Entropy production is not treated. General fixed-$(W,d)$ Conjecture C for $N \ge 5$ remains the only open frontier.

## Verify

```bash
lake build Conjectures.FancherHorowitz.Main Conjectures.FancherHorowitz.FixedWDAndSI1 Conjectures.FancherHorowitz.BipartiteCutAllN
./scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.MarkovTreeBridge \
  FancherHorowitz.generator_row_sum FancherHorowitz.generator_offDiag FancherHorowitz.treeSum_balance \
  FancherHorowitz.steadyState_generator FancherHorowitz.partition_pos_of_tree \
  FancherHorowitz.steadyState_probability FancherHorowitz.markov_tree FancherHorowitz.treeSum_hasDerivAt \
  FancherHorowitz.logResponse_hasDerivAt FancherHorowitz.ctmc_logResponse \
  FancherHorowitz.stationary_logResponse FancherHorowitz.scaleEdge_logResponse
./scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.TreewidthEquivalence \
  FancherHorowitz.hasTreewidthLeTwo_imp_k4MinorFree FancherHorowitz.k4MinorFree_imp_hasTreewidthLeTwo \
  FancherHorowitz.hasTreewidthLeTwo_iff_k4MinorFree FancherHorowitz.hasTreewidthLeTwo_underlyingUndir_iff \
  FancherHorowitz.conjectures_treewidthLeTwo FancherHorowitz.observable_bound_treewidthLeTwo \
  FancherHorowitz.ctmc_observable_bound_treewidthLeTwo
```

Note: `BipartiteCutAllN.lean` is not imported by `Main.lean` and must be built as an independent target; `registry/formalization.yaml` registers 63 base-suite declarations (20 modules) only, and the declarations of `MarkovTreeBridge.lean`, `TreewidthEquivalence.lean` and the `FixedWDAndSI1/` extension are not registered. The two bridge audits report `12/12` and `7/7` declarations verified; the audit takes the defining module and the `FancherHorowitz` namespace, not `Main`.

## Contents

- `paper/` — 24-page manuscript source, bibliography and compiled `main.pdf`.

## Page guide (24-page PDF)

| Content | Page |
|---|---|
| Section 1 (introduction and main results); Figure 1; Table 1 | 2–4 |
| Section 2 (dimension threshold and strict separation); Figure 2 | 3–6 |
| Section 3 (positive families and graph-minor threshold); Figure 3 | 6–10 |
| Section 4 (fixed-$(W,d)$ Conjecture C and kernel Gibbs theory); Figure 4; Table 2 | 10–17 |
| Section 5 ($Q_3$ erratum); Figure 5 | 17–18 |
| Section 6 (formalization and traceability); Tables 3–6 | 19–22 |
| Section 7 (open problems); References | 23; 23–24 |
- `tools/` — standalone CPU search scripts (`fh_d2_conjc_gpu/`, `fh_d2_si1_search/`); see [`tools/README.md`](tools/README.md) for direct script entry points.

## See also

Lean sources: [`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
