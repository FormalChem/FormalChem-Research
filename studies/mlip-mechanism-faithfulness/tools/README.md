# `mlip_faithfulness` CPU benchmark tools

CPU-only Python certifiers implementing the finite-box criteria of
`Conjectures.MLIPFaithfulness` and reproducing
[`../evidence/benchmark_results.json`](../evidence/benchmark_results.json).
No GPU and no network access are required.

## Modules

| File | Role |
|---|---|
| `saddle_certifier.py` | Scalar checks for local persistence and barrier bounds (A1–A3). |
| `oer_certifier.py` | Four-step OER step energies, overpotential, exact PDS margin, product/shared ranking, MAE counterexample verification. |
| `drc_certifier.py` | Exact independent-box DRC criterion and a sufficient shared-$G$ DRC bound. Rational arithmetic is used for strict affine-score comparisons. |
| `her_vht_certifier.py` | VHT steady state, current, exact symmetric product/shared criteria, and numerical certification of asymmetric rankings on a fixed grid with a proven derivative remainder. |
| `benchmarks.py` | Literature DFT adsorption free energies plus synthetic uniform error boxes; 131,072-trial benchmark driver. |
| `cli.py` | Command-line entry point `python3 -m mlip_faithfulness.cli benchmark`. |

## Evidence provenance

The persisted evidence has provenance label
`literature_dft_with_synthetic_error_box`:

- **OER**: 17 oxide surfaces from Gunasooriya and Nørskov, *ACS Energy Lett.*
  2020, 5(12), 3778–3787, Table 2 (DOI `10.1021/acsenergylett.0c02030`),
  recomputed from the three intermediate formation energies.
- **HER**: 10 fcc(111) metals from Ekspong, Gracia-Espino, and Wågberg,
  *J. Phys. Chem. C* 2020, 124(38), 20911–20921, Table 1 footnote b
  (DOI `10.1021/acs.jpcc.0c05243`).
- **Errors**: independent uniform draws on $[-\varepsilon,+\varepsilon]$ per
  free coordinate, $\varepsilon\in\{0.02,0.05,0.10,0.15\}$ eV, 131,072 trials
  per group per radius, PCG64 seed 20261223.
- **Kinetics**: assumed parameters ($T=298.15$ K, $U=1.23$ V, drive $0.10$ V,
  $E_a=1.0$ eV, $\alpha=0.5$, $\nu=n=1$, $\tau=1$, HER $a\in\{1,2\}$), not
  fitted experimental rates.

This layer runs no MLIP model inference and is not a wet-lab validation; it
tests the finite-box certifiers on literature DFT inputs with synthetic
error boxes.

## Commands

From the repository root:

```bash
# Full benchmark (writes the persisted evidence file)
PYTHONPATH=studies/mlip-mechanism-faithfulness/tools \
python3 -B -m mlip_faithfulness.cli benchmark \
  --trials 131072 --seed 20261223 \
  --out studies/mlip-mechanism-faithfulness/evidence/benchmark_results.json

# Quick smoke run to a temporary file
PYTHONPATH=studies/mlip-mechanism-faithfulness/tools \
python3 -B -m mlip_faithfulness.cli benchmark --trials 1024 --seed 1 --out /tmp/m1_smoke.json
```

Runtime dependencies: `numpy` and `scipy` (`scipy.optimize.linprog` with HiGHS).
