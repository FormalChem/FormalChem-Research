# Parameter-Free Falsification of Electrocatalytic Mechanisms from Macroscopic Polarization Curves: A Machine-Checked Curvature, Inversion, and Order–Transfer-Coefficient Theory

A parameter-free falsification framework for electrocatalytic mechanisms. From three invariant objects of the macroscopic polarization curve—the sign of the Tafel curvature, an inversion lower bound on an attractive Frumkin interaction, and the reaction-order–transfer-coefficient cone—the paper proves which mechanism families a measured curve excludes, with no rate-determining step or fitted microscopic rate constants.

- **Domain (chemlib):** `Electrochemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/)
- **Diagnostic:** [`tools/mechanism_falsify/`](../../tools/mechanism_falsify/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Theorem A proves that every ideal reversible single cycle of arbitrary length and stoichiometry, coupled to first-order Nernst boundary layers and series resistance $R_u \ge 0$, satisfies $\mathrm{d}^2\ln j/\mathrm{d}\eta^2 \le 0$, so positive curvature falsifies the entire family and $R_u$ is one-sided conservative. Theorem B gives the exact Frumkin curvature threshold $\Gamma > 1/\max(\gamma, 1-\gamma)$ in the quasi-equilibrium model and $\Gamma > 1/\max(\gamma_1, \gamma_2)$ in the two-step full-kinetic model, with an exact inversion envelope $\Gamma_{\min}(m)$ and a closed-form cubic lower bound. Theorem C proves the reaction-order–transfer-coefficient inequality $r_-\alpha_{\mathrm{app}} \le p_k \le r_+\alpha_{\mathrm{app}}$, a parallel-path curvature escape, and spanning-tree response boxes for arbitrary linear networks.

The paper is framed as a tight-boundary falsification screen rather than a fit: the physical premises (ideal single cycle, buffered product activities, nonnegative apparent reaction orders, no attractive Frumkin interaction, all-electrochemical steps) are load-bearing, since dropping any one admits a real physical counterexample (attractive Frumkin and parallel paths break A3, a zero-electron chemical step breaks the C1 cone, and reactant poisoning gives a negative reaction order). Observing positive curvature or an out-of-cone offset therefore zero-parameter vetoes the conventional explanation family and compresses the mechanism search space to a few testable escape channels. The logic is one-way: negative curvature cannot confirm the ideal single cycle, and positive curvature cannot by itself separate attractive Frumkin from parallel pathways or reconstruction; the Theorem B inversion bound $\Gamma_{\mathrm{lo}}(m)$ is a conditional lower bound—if a single-cycle quasi-equilibrium Frumkin explanation is still attempted, the required attraction is at least $\Gamma_{\mathrm{lo}}(m)$, and a value approaching or exceeding the stable-branch limit $4$ excludes even a stable single-valued Frumkin single cycle.

## Trust boundaries

- **Lean granularity (Theorem A):** `unicyclic_logFlux_jointlyConcave` is proved unconditionally from the definition ($\nabla^2 G \preceq 0$). The coupled boundary-layer theorem `unicyclic_coupled_curvature_nonpos` passes the second-order implicit chain expansion `hF2` (Mathlib lacks a multivariate $C^2$ implicit-function second-derivative expansion) and the nonnegative intrinsic sensitivity `hb_nonneg` ($\partial_{\sigma_k}\ln j_k \ge 0$, excluding poisoning-type negative reaction orders) as explicit regularity and monotonicity premises.
- **Lean granularity (Theorem B):** the quasi-equilibrium Frumkin results (B1, B2, B3) call `chemlib`'s `frumkinTheta`/`frumkinResponse` end-to-end and prove curvature statements with `deriv` on the stable single-valued branch ($-4 < g$, i.e. $\Gamma < 4$, no hysteresis). The two-step full-kinetic model (`TwoStepFrumkinParams`) is formalized for the analytically simplified closed-form curvature scalar `twoStepCurvatureScalar` (its threshold and the $\alpha_1 = \alpha_2$ degeneracy); deriving that closed form from the two-step steady-state equations is given in the paper text and is not connected to `deriv` in Lean.
- **Theorem C2:** `selectivity_slope_box_bound` inherits the per-step single-electron premise of `UnicyclicECatParams` ($\forall i, pA.n_i = 1$ and $\forall i, pB.n_i = 1$) and does not directly cover parallel selectivity with pure chemical steps or concerted multi-electron steps.
- **Mathematical vs statistical layer:** Lean 4.36 certifies exact differential inequalities on noise-free deterministic polarization curves; local-cubic regression on noisy data, data-driven bandwidth selection, and simultaneous sup-$t$ 95% confidence bands belong to the Python statistical diagnostic layer and are not Lean-formalized proof objects.

The formalization comprises seven Lean 4.36 modules under `lean/Conjectures/MechanismFalsification/` (3,812 lines, 393 environment constants, `NONSTANDARD=0`), with zero `sorry`, zero `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`. The nine-file diagnostic `tools/mechanism_falsify/` (4,728 lines) implements premise-gated verdicts with local-cubic regression and simultaneous sup-$t$ 95% confidence bands; the validation suite was executed at pre-merge tool commit `fd882184` and merged into `dac0e55d`. Both the Lean modules and the diagnostic are publicly available at `github.com/FormalChem/FormalChem-Research` on branch `research/integration` at commit `10999010` (full SHA `109990101068c2d093ab484a783b7816c9f25796`), pending review and a pull request to merge into `main`.

## Verify

```bash
lake build Conjectures.MechanismFalsification.Statement
```

## Contents

- `paper/` — 25-page manuscript source, vector figures, bibliography (`references.bib`) and compiled `main.pdf`.

## See also

Lean sources: [`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
