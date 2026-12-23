# Strict Limits and Design Rules for Pulsed Electrocatalysis: A Machine-Checked Envelope Theory from Pure-Potential No-Go to Capacitive Frequency Cutoffs

A machine-checked envelope theory for pulsed electrocatalysis. The paper proves a universal dynamic envelope bound for any periodic occupation measure, a pure-potential pulsing no-go theorem, a binding-energy-modulation envelope with an exact two-step linear-scaling closed form, averaging limits with the convexity threshold $u_c = 2\ln[(1-\alpha)/\alpha]$, a slow-pulse selectivity bound, and an electrolyzer capacitive frequency cutoff.

- **Domain (chemlib):** `Electrochemistry`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/DynamicElectrocatalysis/`](../../lean/Conjectures/DynamicElectrocatalysis/)
- **Toolkit:** [`studies/dynamic-electrocatalysis/tools/dynamic_electrocatalysis/`](tools/dynamic_electrocatalysis/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Theorem U bounds any periodic occupation measure by the static unicyclic flux at the pointwise rate envelope, for any waveform, frequency, period, and step count. Corollary 1 gives a pure-potential pulsing no-go with Sabatier and heterogeneous harmonic ceilings; Corollary 2 gives a binding-energy-modulation envelope, an exact two-step linear-scaling closed form, and a static-realizability no-go. Averaging limits A1--A3 locate the exact convexity threshold $u_c = 2\ln[(1-\alpha)/\alpha]$; C1 bounds slow-pulse selectivity; D2 and D2b give electrolyzer efficiency and galvanic net-power frequency cutoffs.

The formalization comprises five Lean 4.36 modules under `lean/Conjectures/DynamicElectrocatalysis/` (2,757 lines, 422 environment constants: 115 `theorem`/`lemma`, 31 `def`, 4 `structure`, and 76 `alias` declarations; `nonstandard=0`), with zero `sorry`, zero `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`. The general-$n$ equal-$\alpha$ Sabatier ceiling requires only equal transfer coefficients $\alpha_i\equiv\alpha$ and $\eta>0$, with $\sum_i n_i>0$ supplied by the parameter structure itself; the general-$n$ heterogeneous harmonic ceiling additionally assumes $n_i\ge0$ explicitly (both specialize exactly to the unit-electron forms at $n_i=1$). The continuous-time period-integration bridge is formalized for closed $C^1$ periodic orbits through the conditional `ContinuousPeriodicOrbit` structure (no periodic ODE existence is assumed). The Lean modules and the eight-file toolkit `studies/dynamic-electrocatalysis/tools/dynamic_electrocatalysis/` are publicly available at `github.com/FormalChem/FormalChem-Research` on `main` (merged at commit `cf85a86c`), with the Lean 4.36 formalization anchored at commit `f735187d` (full SHA `f735187da44c9c1e709e9b10722a459ac5ad2539`).

## Data gaps and retained assumptions

Missing public parameters are recorded explicitly rather than filled in: the D7 experimental frequency and potential window, the D3/D4 frequency and potential window, and the D8 cell voltage/TOF require the original SI; D2's $E_{\mathrm{thermo}}=1.15$~V and $J_{\max}=1$~s$^{-1}$ are explicit illustrative assumptions to be replaced and recomputed if measured values are reported; all $C_{\mathrm{dl}}$ values are reported with the $10$--$40~\mu\mathrm{F\,cm^{-2}}$ sensitivity band.

## Verify

```bash
lake build Conjectures.DynamicElectrocatalysis.Statement
```

The toolkit CLI is run from the repository root with the study tools directory on `PYTHONPATH`:

```bash
PYTHONPATH=studies/dynamic-electrocatalysis/tools python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator --self-test
```

## Contents

- `paper/` — 26-page manuscript source, vector figures, bibliography (`references.bib`) and compiled `main.pdf`.

## Page guide (`main.pdf`, 26 pages)

- p. 1 Abstract; p. 3 Introduction; p. 5 Models and notation.
- p. 7 Theorem U and Corollary 1 (pure-potential No-Go); p. 9 Corollary 2.
- p. 10 Averaging limits A1–A3; p. 13 C1 and Theorem D2 (capacitive cutoff).
- p. 14 Table 1; p. 15 Figure 1; p. 16 Figure 2 and Table 2; p. 17 Figure 3.
- p. 18 Discussion; p. 19 Conclusion; pp. 19–22 Formal verification and declaration correspondence (Tables 3–4).

## See also

Lean sources: [`lean/Conjectures/DynamicElectrocatalysis/`](../../lean/Conjectures/DynamicElectrocatalysis/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
