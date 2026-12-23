# `studies/dynamic-electrocatalysis/tools/dynamic_electrocatalysis/`

Open-source, lightweight (standard library + numpy/scipy/matplotlib, CPU only)
toolkit for pulsed/dynamic electrocatalysis design and experimental-data
mapping, implementing the analytical bounds of the v2 dynamic-electrocatalysis
blueprint.

## Modules

| Module | Purpose |
|---|---|
| `bounds.py` | Theorem U envelope bound, Corollary 1 pure-potential No-Go, Corollary 2 Dauenhauer binding-energy modulation (general m-step envelope + two-step closed form), A2 convexity threshold `u_c = 2 ln((1-alpha)/alpha)`, D2 electrolyzer efficiency cutoff `f_max(eps_t)` and galvanic cutoff. Also mirrors the unicyclic m-step Langmuir model of `ElectrocatalysisGlobalLimits/Core.lean`. |
| `co2rr_periodic.py` | 5-species / 7-step CO2RR/HER periodic shooting solver (mirrors `NonlinearCO2RR.lean` `CO2RRBVParams`), frequency/duty/potential-window scans, Radau/BDF cross-checks. |
| `pulsed_design_calculator.py` | Command-line design calculator for experimentalists: No-Go diagnosis + mechanism checklist, A2 gain/loss, D2 cutoff + capacitive loss, Theorem U binding-energy amplification bound. |
| `exp_atlas.py` | Maps D1-D8 public experimental systems to the No-Go/static-mixing diagnosis and D2 feasibility with an explicit `C_dl` sensitivity band. Strictly separates verified public values from labelled assumptions. |
| `figures.py` | Publication figures (300 dpi PNG + vector PDF): `fig1_envelope_vs_resonance`, `fig2_d2_capacitive_atlas`, `fig3_co2rr_her_selectivity_map`. |
| `run_benchmark.py` | Runs the full pipeline (CO2RR scan, atlas, figures, CLI self-test, summary). |

## Usage

Run from the repository root with `studies/dynamic-electrocatalysis/tools` on `PYTHONPATH`:

```bash
export PYTHONPATH=studies/dynamic-electrocatalysis/tools

# CLI calculator
python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator --help
python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator --self-test

# CO2RR/HER periodic scan + atlas + figures
python3 -B -m dynamic_electrocatalysis.run_benchmark \
    --output-dir /path/to/exp_benchmark
```

Alternatively, run the same module commands from `studies/dynamic-electrocatalysis/tools` without setting `PYTHONPATH`.

## Notes

- The bulk CO2RR scan uses LSODA (stiff Adams/BDF switching); selected points
  and the best point are cross-checked with independent BDF and Radau
  integrations. Periodic boundary residuals are `< 1e-9` (typically `< 1e-11`).
- The D2 capacitive model assumes an ideal step-voltage square wave without
  energy recovery (`P_cap = C_dl * DeltaE^2 * f`). `f_max(eps_t)` is a necessary
  condition under that model, not a claim about all circuit implementations.
- No experimental value is invented: fields not publicly reported are `null`
  and listed as missing; assumed/illustrative inputs are labelled.
