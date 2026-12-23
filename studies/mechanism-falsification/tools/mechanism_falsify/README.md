# `studies/mechanism-falsification/tools/mechanism_falsify/`

Open-source macroscopic-curve mechanism falsification diagnostics for
electrocatalysis (Direction 2, WP3). Pure Python: standard library + numpy /
scipy / matplotlib. No GPU, no network.

The tool turns the premise-gated theorems of
`project_plan_p2_mechanism_falsification_v2.md` into an experimental-data
workflow: given `(E, j)` (optionally `j_err`, reactant concentration `c_M`,
Faradaic efficiencies) and metadata (`T_K`, `R_u`, `j_L`, `stoich_bounds`), it
reports per mechanism family whether the data are `falsified`, `consistent` or
`unknown`, with the violated theorem ID, premise-gate state, conservative
confidence bounds and physical implications.

## Modules

| file | role |
|---|---|
| `theorems.py` | Structured theorem registry (`A1_KL`, `A2_ConstOrder`, `A3_MultiReactant`, `Ohmic_Conservative`, `B1_FrumkinRepulsive`, `B2_FrumkinQEThreshold`, `B3_FrumkinGammaLowerBound`, `C1_OrderAlphaCoupling`, `C2_SelectivityBox`) with executable premise gates. Premises not supplied or false never yield `falsified`. A3/B1/B2/B3 require the `Ohmic_Conservative` gate plus `u_positive`, `j_positive` and a positive-slope anodic branch; C1 requires strictly validated step tables (`n > 0`, `0 < alpha <= 1`, `nu >= 0`) and `0 <= r_min <= r_max`. |
| `estimator.py` | Local-cubic regression (default) or Savitzky–Golay smoothing of `ln j` vs `E`; estimates `alpha_app(E) = (1/f) d ln j/dE` and curvature `d alpha_app/dE`; parametric error-bar or residual bootstrap (fixed seed, B=500 default); one-sided 95% simultaneous sup-t band (asymptotically calibrated; finite-sample calibration measured via multi-seed MC) with numerical zero tolerance `curv_atol = 1e-4` V⁻¹; `M_low = max(0, max_E curv_low_sim - curv_atol)`. |
| `frumkin_inversion.py` | Exact QE envelope `Gamma_min(m)` (B(iii)) and closed-form cubic lower bound `Gamma_lo(m)` (solves `4 m y^3 + 4 y - 3 = 0`). The guaranteed lower bound always uses `M_low`; the point estimate is also reported. |
| `falsify.py` | Core `analyze()` and CLI `python3 -m mechanism_falsify.falsify` (with `studies/mechanism-falsification/tools` on `PYTHONPATH`). |
| `models.py` | Synthetic ground-truth mechanism generators used by validation (explicitly `synthetic_ground_truth`). |
| `literature_cases.py` | Structured literature feature-level demonstrations (`literature_feature_demo`, not digitized curves, no fabricated points). |
| `validate.py` | End-to-end landmark/Monte-Carlo validation, CLI self-checks, 3 publication-grade figures, JSON + Markdown reports. |

## CLI

Run from the repository root with `studies/mechanism-falsification/tools` on `PYTHONPATH`:

```bash
export PYTHONPATH=studies/mechanism-falsification/tools

python3 -B -m mechanism_falsify.falsify --help
python3 -B -m mechanism_falsify.falsify \
    --input data.csv --meta meta.json --out report.json \
    --bootstrap 500 --seed 20261222
```

Alternatively, run the same module commands from `studies/mechanism-falsification/tools` without setting `PYTHONPATH`.

CSV columns:

* required: `E_V`, `j_mA_cm2` (or `j_A_cm2`);
* optional: `j_err` / `j_err_mA_cm2` (mA cm⁻²), `c_M` (reactant concentration,
  enables the C1 reaction-order cone test; ≥ 3 levels), and an explicit
  two-product column pair `FE_A`/`FE_B`, `FE_1`/`FE_2` or `j_A`/`j_B` for C2
  selectivity (a single `FE` column is never treated as a selectivity ratio).

Metadata JSON keys (all optional): `T_K` (default 298.15; non-positive values
raise an explicit error), `R_u` (Ω cm²; negative/non-finite values fail the
`Ohmic_Conservative` gate rather than raising), `j_L` (mA cm⁻²; scalar, list or
dict for multi-species), `stoich_bounds` (`{"r_min": ..., "r_max": ...}` with
`0 <= r_min <= r_max`, or `{"steps": [{"n": ..., "nu": ..., "alpha": ...}, ...]}`
strictly validated), `target_reactant_index` (default 0; aligns a single `c_M`
column to one reactant when the step table declares several species),
`selectivity_alpha_bounds` (`{"A": [lo, hi], "B": [lo, hi]}` with `lo <= hi`),
`ir_corrected`, `reference_c_M`, `assumptions`, `dataset_id`, `source`,
`data_type`.

## M7 ohmic-drop conservative rule (implemented default)

`R_u >= 0` can only make the measured curvature more negative when
`1 + R_u j g > 0`. Therefore the default analysis uses the measured potential
`E_meas` directly:

* an observed **positive** curvature remains valid, conservative falsification
  evidence even without an iR correction (`g_E' > 0 => g' > 0`);
* an observed **negative** curvature cannot rule out a hidden positive
  curvature (which may be masked by `R_u`), and the report emits this warning.

Subtracting `R_u * j_meas` directly from `E` injects current noise into the
potential axis (errors-in-variables); it is only performed when explicitly
requested with `"apply_ir_correction": true`, or when the input is already
corrected and marked `"ir_corrected": true`.

## Output JSON (summary)

```
dataset, diagnostics {alpha_app, alpha_app_prime, reaction_orders,
                      frumkin_inversion, c1_order_alpha_cone, c2_selectivity_box},
premise_gates {<theorem id>: {status, premises}},
mechanism_families {family: {status, theorem_id, lean_id, premise_status, evidence, ...}},
falsified_families, not_falsified_families, unknown_families,
interaction_requirements, warnings, provenance
```

Verdicts: `falsified`, `consistent`, `unknown`, and
`requires_interaction_at_least` for the attractive-Frumkin family.

## Validation

```bash
PYTHONPATH=studies/mechanism-falsification/tools PYTHONDONTWRITEBYTECODE=1 \
python3 -B -m mechanism_falsify.validate \
    --outdir /path/to/exp_validation \
    --bootstrap 500 --mc-bootstrap 200 --mc-trials 30
```

`--outdir` is configurable; when omitted it defaults to a temporary directory
(`<system tmp>/mechanism_falsify_validation`).

Outputs (outside the repository): synthetic CSVs, CLI JSON reports,
`literature_feature_cases.json`, `validation_results.json`,
`validation_report.md`, and three 300 dpi PNG + vector PDF figures under
`figures/`.

## Data honesty

* All validation curves are deterministic synthetic models
  (`synthetic_ground_truth`) with fixed seeds and 1–3% relative current noise;
  they are not experimental data.  Scenario 6 (`zero_curvature_boundary`) is a
  zero-curvature / C1 cone-boundary null model evaluated with a noiseless check
  plus a 200-trial multi-seed 2% noise Monte Carlo (reporting empirical per-family
  false-positive rates with 95% Wilson confidence intervals; typically ~7–8% per
  family in finite 120-point samples under data-driven bandwidth selection).
* Literature entries are feature-level demonstrations with DOIs from
  `project_lit_p2_mechanism_falsification.md`; no discrete `(E, j)` points or
  confidence intervals are fabricated (`raw_curve_digitized = false`).
* The Lean declaration IDs in `theorems.py` follow the WP1/WP2 blueprint
  signatures (`lean_status` records that the `MechanismFalsification` Lean
  modules are planned / not yet merged in this tree).
