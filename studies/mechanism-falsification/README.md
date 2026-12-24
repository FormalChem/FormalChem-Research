# Parameter-Free Falsification of Electrocatalytic Mechanisms from Macroscopic Polarization Curves: A Machine-Checked Curvature, Inversion, and Order–Transfer-Coefficient Theory

A parameter-free falsification framework for electrocatalytic mechanisms. From three invariant objects of the macroscopic polarization curve—the sign of the Tafel curvature, an inversion lower bound on an attractive Frumkin interaction, and the reaction-order–transfer-coefficient cone—the paper proves which mechanism families a measured curve excludes, with no rate-determining step or fitted microscopic rate constants.

- **Domain (chemlib):** `Electrochemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/)
- **Diagnostic:** [`studies/mechanism-falsification/tools/mechanism_falsify/`](tools/mechanism_falsify/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Theorem A proves that every ideal reversible single cycle of arbitrary length and stoichiometry, coupled to first-order Nernst boundary layers and series resistance $R_u \ge 0$, satisfies $\mathrm{d}^2\ln j/\mathrm{d}\eta^2 \le 0$, so positive curvature falsifies the entire family and $R_u$ is one-sided conservative. Theorem B gives the exact Frumkin curvature threshold $\Gamma > 1/\max(\gamma, 1-\gamma)$ in the quasi-equilibrium model and $\Gamma > 1/\max(\gamma_1, \gamma_2)$ in the two-step full-kinetic model, with an exact inversion envelope $\Gamma_{\min}(m)$ and a closed-form cubic lower bound. Theorem C proves the reaction-order–transfer-coefficient inequality $r_-\alpha_{\mathrm{app}} \le p_k \le r_+\alpha_{\mathrm{app}}$, a parallel-path curvature escape, and spanning-tree response boxes for arbitrary linear networks.

The paper is framed as a tight-boundary falsification screen rather than a fit: the physical premises (ideal single cycle, buffered product activities, nonnegative apparent reaction orders, no attractive Frumkin interaction, all-electrochemical steps) are load-bearing, since dropping any one admits a real physical counterexample (attractive Frumkin and parallel paths break A3, a zero-electron chemical step breaks the C1 cone, and reactant poisoning gives a negative reaction order). Observing positive curvature or an out-of-cone offset therefore zero-parameter vetoes the conventional explanation family and compresses the mechanism search space to a few testable escape channels. The logic is one-way: negative curvature cannot confirm the ideal single cycle, and positive curvature cannot by itself separate attractive Frumkin from parallel pathways or reconstruction; the Theorem B inversion bound $\Gamma_{\mathrm{lo}}(m)$ is a conditional lower bound—if a single-cycle quasi-equilibrium Frumkin explanation is still attempted, the required attraction is at least $\Gamma_{\mathrm{lo}}(m)$, and a value approaching or exceeding the stable-branch limit $4$ excludes even a stable single-valued Frumkin single cycle.

## Trust boundaries

- **Lean granularity (Theorem A):** `unicyclic_logFlux_jointlyConcave` is proved unconditionally from the definition ($\nabla^2 G \preceq 0$). The smooth coupled boundary-layer theorems `unicyclic_coupled_curvature_nonpos_of_smooth` and `unicyclic_coupled_curvature_identity_of_smooth` remove both `hF2` and `hb_nonneg`: they require only `ContDiffAt ℝ 2 j η` and the local coupling identity `∀ᶠ t in 𝓝 η`, with the chain-rule expansion and nonnegative sensitivity proved internally. The abstract signed boundary-layer theorem `product_accumulation_curvature_nonpos` (`logBoundarySigned`, `boundarySlopeSigned`, `coupled_curvature_identity_signed`) proves nonpositive logarithmic curvature under separated reactants (`ε_k = -1`, `b_k ≥ 0`) and products (`ε_k = +1`, `b_k ≤ 0`), where `b_k v_k ≤ 0` and `b_k v_k (1 - v_k) ≤ 0`. This Lean theorem is stated at the abstract `LogFluxKernel` level and retains explicit `hF2`: concrete `ReactantCycleParams` has nonnegative forward stoichiometry only, so nontrivial `b_k < 0` product instantiation requires a product-inhibited kernel outside that structure. Pure-CPU numerical validation found zero positive-curvature counterexamples across 10,956 reactant/product-separated parameter sets (4,602 finite-difference and 6,354 analytic-formula checks), while mixing positive and negative stoichiometry for one species admits positive-curvature counterexamples, indicating that the sign-separation condition is tight.
- **Lean granularity (Theorem B):** the quasi-equilibrium Frumkin results (B1, B2, B3) call `chemlib`'s `frumkinTheta`/`frumkinResponse` end-to-end and prove curvature statements with `deriv` on the stable single-valued branch ($-4 < g$, i.e. $\Gamma < 4$, no hysteresis). The two-step full-kinetic model (`TwoStepFrumkinParams`) is also formalized end-to-end for the genuine implicit steady-state branch: `twoStepTheta`, `twoStepRate1_eq_twoStepRate2`, `hasDerivAt_twoStepTheta`, `hasDerivAt_log_twoStepFlux`, `deriv2_log_twoStepFlux_eq_twoStepCurvature`, `frumkin_twostep_threshold_iff_deriv`, and `frumkin_twostep_no_positive_curvature_of_eq_deriv` connect the actual second derivative of `log flux` to the threshold and the $\alpha_1 = \alpha_2$ degeneracy.
- **Theorem C2:** the selectivity box bound is proved for arbitrary nonnegative step electron counts `n_i ≥ 0` (including pure chemical steps `n_i = 0` and multi-electron steps `n_i ≥ 2`) through `alphaApp_envelope_general`, `selectivity_slope_box_bound_general`, and `selectivity_slope_box_bound_general_unit`; at `n_i = 1` with `0 ≤ α_min ≤ α_max ≤ 1` it degenerates exactly to the unit-electron bounds of `selectivity_slope_box_bound`.
- **Theorem C3 (CTMC bridge):** `CTMCTreeBridge.lean` proves that the row and column stationarity conventions agree (`isStationary_iff_column`), that a finite nonempty strongly connected graph with positive arc rates has a unique normalized stationary law by the Markov chain tree theorem (`markovChainTree`), and that a probability curve stationary near the control point has the exact `HasDerivAt` centered log response, which lies in `responseBox` (`stationary_response`, `differentiable_stationary_response`). `rayScore` multiplies $p_r(t)$ by the total model tree sum $\sum_k Z_k$ before taking the logarithm, so it is the uncentered score: its monotonicity and Popoviciu derivative bound (`rayScore_bounds`) concern that score, not $\mathrm{d}\ln p_r/\mathrm{d}t$. The experimental exclusion `c3_excludes_response` (`Statement.lean:83`) uses the centered `responseBox`: a measured slope outside the box for the specified graph, stationary law, edge sensitivities and root cannot be produced by a local stationary finite-state CTMC with those data. Whether a measured system satisfies the linear-network premises is a modelling question outside the proof.
- **Mathematical vs statistical layer:** Lean 4.36 certifies exact differential inequalities on noise-free deterministic polarization curves; local-cubic regression on noisy data, data-driven bandwidth selection, and simultaneous sup-$t$ 95% confidence bands belong to the Python statistical diagnostic layer and are not Lean-formalized proof objects.

The formalization comprises nine Lean 4.36 modules under `lean/Conjectures/MechanismFalsification/` (6,657 lines; 564 environment constants is a historical seven-module audit baseline; current source counts: 232 `theorem`/`lemma` declarations [226 `theorem`, 6 `lemma`], 74 `def`, 3 `structure`, 1 `abbrev` = 310 total; `NONSTANDARD=0`), with zero `sorry`, zero `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`. The nine-file diagnostic `studies/mechanism-falsification/tools/mechanism_falsify/` (4,728 lines) implements premise-gated verdicts with local-cubic regression and simultaneous sup-$t$ 95% confidence bands; the validation suite was executed at pre-merge tool commit `fd882184` and merged into `dac0e55d`. Both the Lean modules and the diagnostic are publicly available at `github.com/FormalChem/FormalChem-Research` (the original seven-module baseline was merged at `cf85a86c` / Lean commit `f735187d`, while `FrumkinEnvelope.lean`, the C3 bridge `CTMCTreeBridge.lean` (added at `e76747b7`) and the updated `Statement.lean` reside in the current repository tree).

The exact B3 inversion existence and uniqueness is also formalized in Lean 4.36: `Conjectures.MechanismFalsification.FrumkinCurvature.frumkinMmax_existsUnique` (defined at `Statement.lean:62`, supported by `FrumkinEnvelope.lean`) proves that for every $m>0$ there is a unique $\Gamma\in(1,4)$ with $M_{\max}(\Gamma)=m$; the endpoint value $M_{\max}(1)=0$ and left limit $\lim_{\Gamma\uparrow4}M_{\max}(\Gamma)=+\infty$ are proved.

## Verify

```bash
lake build Conjectures.MechanismFalsification.Statement
./scripts/verify_axioms.sh --profile standard_only Conjectures.MechanismFalsification.CTMCTreeBridge \
  columnGenerator columnGenerator_sum columnGenerator_offDiag IsStationary isStationary_iff_column \
  markovChainTree responseBox stationary_response differentiable_stationary_response ray_response \
  singleEdge_response singleEdge_source_antitone barrierDirection barrier_response rayScore \
  rayScore_eq_F_vec rayScore_hasDerivAt rayScore_bounds rayScore_dominant_limit
./scripts/verify_axioms.sh --profile standard_only Conjectures.MechanismFalsification.Statement \
  Conjectures.MechanismFalsification.CTMCTreeBridge.c3_excludes_response
```

The two audits report `19/19` and `1/1` declarations verified with the standard three axioms; each audit takes the module that defines the declaration.

The diagnostic CLI is run from the repository root with the study tools directory on `PYTHONPATH`:

```bash
PYTHONPATH=studies/mechanism-falsification/tools python3 -B -m mechanism_falsify.falsify --help
PYTHONPATH=studies/mechanism-falsification/tools python3 -B -m mechanism_falsify.validate --help
```

## Contents

- `paper/` — 28-page manuscript source, vector figures, bibliography (`references.bib`) and compiled `main.pdf`.

## Page guide (`main.pdf`, 28 pages)

- p. 1 Abstract; p. 3 Introduction; p. 6 Models, notation, and theorem inventory.
- p. 7 Theorem A; p. 10 Theorem B; p. 12 Table 1; p. 13 Figure 1.
- p. 13 Theorem C; p. 16 Open-source diagnostic and validation; p. 18 Figure 2; p. 20 Figure 3.
- p. 20 Trust boundaries; p. 22 Discussion and conclusion; p. 22 Formal verification and declaration correspondence (Tables 7–9 on pp. 23, 27, 28); p. 24 Code and data availability; p. 25 References.

## See also

Lean sources: [`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
