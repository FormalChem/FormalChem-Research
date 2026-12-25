# Strict Global Limits in Nonequilibrium Multi-Step Electrocatalysis: Static Ceilings, Periodic Envelopes, and Parameter-Free Mechanism Falsification from Macroscopic Polarization Curves

A consolidated machine-checked monograph on ideal multi-step electrocatalytic
kinetics and its experimental diagnostics. The manuscript unifies three
previously separate preprints into one theory: static Sabatier, linear-scaling,
Tafel-curvature, and bimolecular selectivity ceilings (Part I); periodic and
pulsed driving, including a universal dynamic envelope bound, a pure-potential
pulsing no-go theorem, binding-energy modulation, averaging limits, and
capacitive frequency cutoffs (Part II); and parameter-free falsification of
mechanism families from macroscopic polarization curves, covering
transport-coupled Tafel curvature, Frumkin interaction thresholds and
end-to-end two-step inversion, an RDS-free reaction-order–transfer-coefficient
cone, and spanning-tree response boxes for arbitrary linear kinetic networks
(Part III).

**Provenance.** This study consolidates FormalChem preprints aiXiv `2612.09682`
(static limits), `2612.09695` (dynamic limits), and `2612.09700` (mechanism
falsification). Immutable snapshots of the three separate manuscripts are
preserved in the repository tag `v3.1-pre-consolidation-archive`. Every core
theorem, exact constant, quantifier premise, and trust boundary of the three
preprints is retained; cross-preprint notation is reconciled in
`paper/sec_models.tex` (Table 1 of the PDF).

- **Domain (chemlib):** `Electrochemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (71 pages) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/ElectrocatalysisGlobalLimits/`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/) · [`lean/Conjectures/DynamicElectrocatalysis/`](../../lean/Conjectures/DynamicElectrocatalysis/) · [`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/)
- **Tools:** [`tools/dynamic_electrocatalysis/`](tools/dynamic_electrocatalysis/) · [`tools/mechanism_falsify/`](tools/mechanism_falsify/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

All core theorem statements are formalized without gaps in Lean 4.36.0 on
Mathlib with zero `sorry`, zero `native_decide`, and only the standard axioms
`[propext, Classical.choice, Quot.sound]`.

- **Part I — static limits (51 top-level declarations).** For any ideal $m$-step
  unicyclic mechanism, the Christiansen denominator is a Gibbs exponential
  family in overpotential. This yields configuration-free Sabatier and
  dual-diagonal harmonic ceilings, the limit $2e^{-\beta\delta/4}\approx1/670$
  for the oxide linear-scaling kinetic deficit, a strict lower bound on single-term truncation error, a
  negative-variance no-go theorem forbidding a decreasing Tafel slope for every
  ideal unicyclic Langmuir mechanism, and a tight competition-number ceiling
  $R<2\chi/(1+\sqrt{1+8\chi})$ with elastic compression
  $(1+\gamma_{\rm nl})^{-1}\in(\tfrac12,1)$ for a bimolecular
  $\mathrm{CO_2RR}(\mathrm{C_1}/\mathrm{C_2})/\mathrm{HER}$ network. The six
  modules total 4,826 lines; `Statement.lean` exports 51 declarations.
- **Part II — periodic driving (6 modules, 2,934 lines, 77 aliases).**
  Theorem II.U bounds any periodic occupation measure by the static unicyclic
  flux at the pointwise rate envelope, for any waveform, period, frequency, and
  step count. Corollary II.1 is a pure-potential pulsing no-go with Sabatier and
  heterogeneous harmonic ceilings; Corollary II.2 gives a binding-energy
  modulation envelope, an exact two-step linear-scaling closed form, and a
  static-realizability no-go. Averaging limits II.A1–II.A3 locate the convexity
  threshold $u_c=2\ln[(1-\alpha)/\alpha]$; II.C1 bounds slow-pulse selectivity;
  II.D2/II.D2b give electrolyzer efficiency and galvanic net-power frequency
  cutoffs. The five-species CO$_2$RR/HER periodic-shooting map and the D1–D8
  experimental atlas are numerical evidence outside the kernel.
- **Part III — parameter-free falsification (ten-module directory, 6,728 lines,
  314 source declarations; `Statement.lean` closure: nine modules, 6,657 lines,
  310 declarations).** Theorem III.A proves
  $\mathrm{d}^2\ln j/\mathrm{d}\eta^2\le0$ for every ideal reversible single
  cycle coupled to first-order multi-species Nernst boundary layers and
  $R_u\ge0$, with the smooth boundary-layer theorem and the one-sided M7 ohmic
  rule. Theorem III.B gives the exact Frumkin thresholds
  $\Gamma>1/\max(\gamma,1-\gamma)$ and (under the global-stability condition
  $0<\Gamma(\gamma_1+\gamma_2)<4$ and $\alpha_1\ne\alpha_2$)
  $\Gamma>1/\max(\gamma_1,\gamma_2)$,
  end-to-end implicit-branch two-step verification, and the peak-curvature
  inversion $\Gamma_{\min}(\mathfrak{m})$ with cubic lower bound
  $\Gamma_{\mathrm{lo}}(\mathfrak{m})=4(1-y_*)$. Theorem III.C gives the
  RDS-free cone $r_-\alpha_{\rm app}\le p_k\le r_+\alpha_{\rm app}$, the
  parallel selectivity box and curvature escape, and spanning-tree response
  boxes with a ray-variance identity for arbitrary linear networks. The
  `Statement.lean` barrel imports the eight content modules of the original
  nine-module tree (plus itself), while `ChannelSelectivity.lean` (71 lines,
  3 theorems + 1 structure) is a separate tenth module that `Statement.lean`
  does not import and is built/audited separately.

## Verify

```bash
lake build Conjectures.ElectrocatalysisGlobalLimits.Statement
lake build Conjectures.DynamicElectrocatalysis.Statement
lake build Conjectures.MechanismFalsification.Statement
lake build Conjectures.MechanismFalsification.ChannelSelectivity
```

Optional axiom audits (standard axiom profile only; each invocation supplies a
module and at least one declaration, as required by `scripts/verify_axioms.sh`):

```bash
./scripts/verify_axioms.sh --profile standard_only \
  Conjectures.ElectrocatalysisGlobalLimits.Statement thm1a_sabatier_global_ceiling
./scripts/verify_axioms.sh --profile standard_only \
  Conjectures.DynamicElectrocatalysis.Statement universal_dynamic_envelope_bound
./scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MechanismFalsification.CTMCTreeBridge \
  markovChainTree stationary_response rayScore_bounds
./scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MechanismFalsification.Statement \
  Conjectures.MechanismFalsification.CTMCTreeBridge.c3_excludes_response
./scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MechanismFalsification.ChannelSelectivity \
  log_rate_ratio_slope fitted_slope_constraint rate_difference_response
```

## Trust boundaries

- **Continuous-time dynamics.** Lean does not formalize existence or uniqueness
  of periodic solutions of non-autonomous ODEs (nor Floquet theory). Continuous
  statements are conditional on an explicit closed `ContinuousPeriodicOrbit`
  hypothesis structure (closed $C^1$ orbit on the simplex with circulation law
  and integrable edge fluxes); the slow-modulation limit is conditional on a
  family of such orbits with unbounded periods and almost-everywhere
  quasi-static occupation convergence. Finite-phase orbits give unconditional
  theorems.
- **CO$_2$RR selectivity and D2 cutoff.** The II.C1 slow-pulse no-go requires
  nonnegative total electron flux in every active pulse phase; the II.D2 cutoff
  assumes the ideal no-recovery square-wave capacitance model with
  $\epsilon_{\rm e,t}<E_{\mathrm{thermo}}/E_{\mathrm{cell}}$.
- **Static mixing versus the arbitrary-frequency ceiling.** Exceeding the
  slow-limit duty-weighted static-mixing value $\sum_k w_kJ_{\mathrm{ss}}(\eta_k)$
  is possible at finite frequency within the ideal pure-potential unicyclic
  model (the three-step witness has mixing value 0.304677, finite-period peak
  0.315400, and $J_{\mathrm{ss}}(\eta_{\max})=0.659483$). Only a gain above
  the matched static maximum-potential ceiling $J_{\mathrm{ss}}(\eta_{\max})$
  strictly falsifies that model. Because the D1–D8 atlas lacks matched
  $J_{\mathrm{ss}}(\eta_{\max})$ baselines, its above-mixing entries are
  phenomenological demonstrations, not strict no-go falsifications.
- **Averaging limits.** Lean proves finite weighted-average inequalities, the
  finite-phase averaged-rate flux `fastLimitFlux`, and its upper bounds. It does
  not formalize trajectory convergence of periodic ODE solutions to the
  averaged-rate model as $T\to0$ (nor Floquet theory); identifying a finite-period
  orbit with that model is a modelling/analytic step outside the kernel.
- **Mechanism-falsification scope.** The III.A no-go assumes ideal reversible
  single cycles, buffered products, nonnegative step electron counts and
  stoichiometries, first-order Nernst layers, $j<j_{L,k}$, $u>0$, and
  $\varkappa_k=\partial_\sigma\mathcal{G}\ge0$; positive measured curvature
  falsifies the family only if these premises hold and the data lie on a
  positive-current anodic branch. Product accumulation is covered only at the
  abstract log-flux-kernel level with separated reactant/product signs. The
  III.B inversion is conditional on a single-cycle quasi-equilibrium Frumkin
  explanation. Since every finite positive peak $\mathfrak{m}>0$ has a unique
  inversion value $\Gamma\in(1,4)$ with strictly positive stability
  denominator, an inverted $\Gamma$ near $4$ only means the required interaction
  is near the critical regime; it does not by itself exclude the Frumkin model.
  Exclusion requires an independent physical/experimental upper bound
  $|\Gamma|\le\Gamma_{\max}<4$ or other incompatible observations. The
  III.C1 cone requires $n_i>0$, $0<\alpha_i\le1$,
  $\varsigma_{i,k}\ge0$, $u>0$; the III.C3 box concerns linear networks and the
  dominant-family limit is not asserted to attain a box endpoint. The
  `Statement.lean` closure audits the original nine-module tree (6,657 lines,
  310 declarations); `ChannelSelectivity.lean` is a separate tenth module and
  is not part of that closure.
- **Kernel versus numerical/statistical layer.** Decimal substitutions of
  certified closed forms, all plotted curves, Monte Carlo scans, synthetic
  validation scenarios, and literature feature demonstrations lie outside the
  Lean kernel. The Part III diagnostic's local-cubic regression, bandwidth
  selection, and sup-$t$ confidence bands are a Python statistical layer; the
  zero-curvature null model at 2% noise gives empirical false-positive rates of
  4.0% (A3), 4.0% (B1), 4.5% (C1), and 7.0% any-family (95% Wilson intervals in
  the paper). No experimental value is invented: missing public parameters are
  labelled explicitly, and the three literature entries are feature-level
  demonstrations (`raw_curve_digitized=false`).

## Page guide (`paper/main.pdf`, 71 pages)

- p. 1 Title, abstract, verification box; p. 4 Introduction (provenance and
  organization); p. 7 Unified models and notation (Table 1, notation
  reconciliation, p. 12).
- **Part I:** p. 11 General $m$-step exponential family (Lemma I.C0, Theorems
  I.C1–I.C3); p. 13 Sabatier/harmonic/linear-scaling ceilings (Theorems I.1A,
  I.1A-het, I.1B; Fig. 1, p. 17); p. 16 Tafel envelope and negative-variance
  no-go (Theorems I.2A–I.2C; Fig. 2, p. 20); p. 19 bimolecular
  CO$_2$RR/HER selectivity (Theorems I.3A–I.3C; Fig. 3, p. 22).
- **Part II:** p. 22 Dynamic setting and positioning; p. 24 Universal envelope
  bound and pure-potential no-go (Lemma II.L, Theorem II.U, Corollaries
  II.1–II.2, Proposition II.1; Fig. 4, p. 33); p. 28 Averaging limits
  II.A1–II.A3, selectivity II.C1, and capacitive cutoffs II.D2 (Table 2,
  p. 32); p. 32 Experimental guidance and D1–D8 atlas (Fig. 5, p. 33;
  Table 3, p. 34; Fig. 6, p. 35).
- **Part III:** p. 37 Models and theorem inventory; p. 38 Theorem III.A
  (curvature no-go, boundary layers, corollaries III.A1–III.A2, rule M7);
  p. 41 Theorem III.B (Frumkin thresholds, III.B2′, inversion; Table 4, p. 43;
  Fig. 7, p. 44); p. 43 Theorem III.C (cone, parallel box, tree response;
  Fig. 9, p. 51); p. 47 Open-source diagnostic and validation (Tables 5–9,
  pp. 47–50; Fig. 8, p. 49); p. 49 Trust boundaries; p. 52 Discussion.
- **Part IV:** p. 53 Synthesis, design rules, surrogates, and three-suite
  verification audit (Table 10, p. 55); p. 56 Limitations and outlook; p. 56
  AI assistance and availability.
- **Appendices:** p. 57 Centered OER exponent matrix; p. 57 Numerical
  parameters and static audit (Tables 11–12, p. 58); p. 58 Static Lean 4
  declaration index (51 declarations); p. 59 Dynamic Lean 4 modules and
  correspondence (Tables 13–14, pp. 61–62); p. 60 Mechanism-falsification
  modules and theorem inventory (Tables 15–17, pp. 64–66); p. 63 Code/data
  availability; References p. 67.

## Contents

- `paper/` — 71-page consolidated manuscript source (`main.tex` and section
  files), unified `figures/` (9 PDFs plus the three PGFPlots sources), `data/`,
  merged `references.bib`, byte-identical `formalchem-paper.sty`, and compiled
  `main.pdf`.
- `tools/` — two CPU-only Python toolkits copied unchanged from the
  pre-consolidation studies: `dynamic_electrocatalysis/` (8 files) and
  `mechanism_falsify/` (9 files); see `tools/README.md` for reproduction
  commands.
- Pre-consolidation snapshots of the three original studies are preserved in
  the tag `v3.1-pre-consolidation-archive`.

## See also

- Lean sources: [`lean/Conjectures/ElectrocatalysisGlobalLimits/`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/), [`lean/Conjectures/DynamicElectrocatalysis/`](../../lean/Conjectures/DynamicElectrocatalysis/), [`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
