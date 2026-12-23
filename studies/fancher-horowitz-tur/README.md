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

The repository contains 58 Lean files (24,407 lines, 457 public theorems, standard axioms only): the 24-file base suite (20,052 lines, 224 theorems), the 33-file `FixedWDAndSI1/` extension (3,427 lines, 224 theorems) including 642/642 kernel-checked per-root SI-1 certificates across five graphs and the unconditional all-$N$ SI Theorem 1 (`all_N_si1`, `all_N_multiSI1`) with the support bound $|\mathrm{supp}(\sigma)|\le 2N-2$ (`all_N_support_card_le`), and the standalone `BipartiteCutAllN.lean` (928 lines, 9 theorems, not imported by `Main.lean`). The all-$N$ extension was built and audited on branch `research/integration` at commit `10999010` via `FixedWDAndSI1/Audit.lean` (`nonstandard=0` is a literal printed only after `throwError` rejects any axiom outside the standard three). General fixed-$(W,d)$ Conjecture C for $N \ge 5$ remains the only open frontier.

## Verify

```bash
lake build Conjectures.FancherHorowitz.Main Conjectures.FancherHorowitz.FixedWDAndSI1 Conjectures.FancherHorowitz.BipartiteCutAllN
```

Note: `BipartiteCutAllN.lean` is not imported by `Main.lean` and must be built as an independent target; `registry/formalization.yaml` registers 63 base-suite declarations (20 modules) only, and the `FixedWDAndSI1/` extension declarations are not registered.

## Contents

- `paper/` — 23-page manuscript source, bibliography and compiled `main.pdf`.

## Page guide (23-page PDF)

| Content | Page |
|---|---|
| Section 1 (introduction and main results); Figure 1; Table 1 | 2–4 |
| Section 2 (dimension threshold and strict separation); Figure 2 | 3–6 |
| Section 3 (positive families and graph-minor threshold); Figure 3 | 6–10 |
| Section 4 (fixed-$(W,d)$ Conjecture C and kernel Gibbs theory); Figure 4; Table 2 | 10–17 |
| Section 5 ($Q_3$ erratum); Figure 5 | 17–18 |
| Section 6 (formalization and traceability); Tables 3–6 | 18–22 |
| Section 7 (open problems); References | 19, 22–23 |
- `tools/` — standalone CPU search scripts (`fh_d2_conjc_gpu/`, `fh_d2_si1_search/`); see [`tools/README.md`](tools/README.md) for direct script entry points.

## See also

Lean sources: [`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
