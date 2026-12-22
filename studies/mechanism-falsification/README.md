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

The formalization comprises seven Lean 4.36 modules under `lean/Conjectures/MechanismFalsification/` (3,812 lines, 393 environment constants, `NONSTANDARD=0`), with zero `sorry`, zero `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`. The nine-file diagnostic `tools/mechanism_falsify/` (4,728 lines) implements premise-gated verdicts with local-cubic regression and simultaneous sup-$t$ 95% confidence bands; the validation suite was executed at pre-merge tool commit `fd882184` and merged into `dac0e55d`. Both the Lean modules and the diagnostic are publicly available at `github.com/FormalChem/FormalChem-Research` on branch `research/integration` at commit `10999010` (full SHA `109990101068c2d093ab484a783b7816c9f25796`), pending review and a pull request to merge into `main`.

## Verify

```bash
lake build Conjectures.MechanismFalsification.Statement
```

## Contents

- `paper/` — 23-page manuscript source, vector figures, bibliography (`references.bib`) and compiled `main.pdf`.

## See also

Lean sources: [`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
