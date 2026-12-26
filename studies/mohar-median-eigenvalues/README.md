# Resolution of Mohar's Median Eigenvalue Conjecture, Disproof of the Average-Degree Variant, and Quantitative Spectral Gaps

Resolution of Mohar's median eigenvalue conjecture, disproof of the average-degree variant, and quantitative spectral gaps. The main theorem establishes $|\lambda_h|, |\lambda_\ell| \le \sqrt{d-1}$ for every graph of maximum degree $\le d$ and every integer $d \ge 2$.

- **Domain (chemlib):** `Structure`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (25 pages) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/MoharMedians/`](../../lean/FormalChemResearch/MoharMedians/) (entry points [`Main.lean`](../../lean/FormalChemResearch/MoharMedians/Main.lean) and [`Audit.lean`](../../lean/FormalChemResearch/MoharMedians/Audit.lean))
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

The native v4 library under `lean/FormalChemResearch/MoharMedians/` comprises **76 modules, 17,521 source lines, and 683 theorem/lemma declarations** on Lean 4.36.0, Mathlib v4.36.0, `chemlib@v0.29.0`, and `FormalChem@v0.6.3` (root 4 modules / 480 lines; `D4/` 8 / 2,675; `Extensions/` 23 / 8,084; `General/` 41 / 6,282). `Audit.lean` records **109 audited public declarations** (64 baseline exports plus 45 local theorems), all using only the standard axioms `{propext, Classical.choice, Quot.sound}`. The library directly consumes upstream `Chemlib.Structure.AdjacencySpectrum.*`, `Chemlib.Foundations.CourantFischer.courant_fischer_min_max`, and `FormalChem.Foundations.{WeylInequalities.weyl_upper, SylvesterInertia.inertia_congruence, AlgebraicConnectivity.laplacian_energy}`.

- Theorem 1.2(c–e): minimum absolute eigenvalue bound and real-parameter bipartite corollary; integer-parameter median bounds for large independent sets; both simple star-bridge models (external singleton hub and internal block hub) and the 250-entry rational multiset.
- Theorems 1.3(b–c) and 4.3: weighted Laplacian identity and two defect bounds, exact low-triangle gaps, and two high-triangle dual certificates, kernel-checked as `FormalChemResearch.MoharMedians.mohar_d7_high_triangle_gap` ([`Extensions/HighTriangle7.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/HighTriangle7.lean)) and `FormalChemResearch.MoharMedians.mohar_d11_high_triangle_gap` ([`Extensions/HighTriangle11.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/HighTriangle11.lean)) via `FormalChemResearch.MoharMedians.Reflective.high_sound` ([`Extensions/HighTriangle.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/HighTriangle.lean)). The Lean duals check 89 leaves (48 left + 41 right) for $d=7$ and 43 (18 + 25) for $d=11$; 78 and 38 refer to the historical certificates. The basic-pool intervals are kernel-checked by `FormalChemResearch.MoharMedians.Primal.mid_triangle_7` and `mid_triangle_11` in [`Extensions/Primal7.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal7.lean) and [`Extensions/Primal11.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal11.lean); each directly combines `lower7_feasible`/`upper7_feasible` (respectively `lower11_feasible`/`upper11_feasible`) through `feasible_interval` and `check_sound` ([`Extensions/Primal.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal.lean)). The `interior7_feasible`/`interior11_feasible` declarations are independent interior witnesses verified only against the smaller original pools (`smallPool7`, `smallPool11`) and are not inputs to `mid_triangle_7/11`. The full augmented-pool interval theorems `augmented_interval_7` and `augmented_interval_11` were proved separately in [`Extensions/BoundedPool7.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/BoundedPool7.lean) and [`Extensions/BoundedPool11.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/BoundedPool11.lean) using `add_bounded` ([`Extensions/PrimalPool.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/PrimalPool.lean)) and the bounded-polynomial certificates `bounded7_properties`/`bounded11_properties` (via `bounded_sound`); they are distinct from the basic-pool statements. The near-boundary spectral-mass percentages (0.6609% at $d=7$, 2.5214% at $d=11$) are exact-rational consequences of the same dual data and are not a separate Lean declaration in this checkout.
- The explicit 78-vertex graph uses the original adjacency table (`FormalChemResearch.MoharMedians.Extensions.quartic78` in [`Extensions/Quartic78.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean)). Lean checks degree 4 (`quartic78_regular`), cardinality 78 (`quartic78_card`), connectivity (`quartic78_connected`), non-bipartiteness (`quartic78_nonbipartite`), girth exactly 6 (`quartic78_girth`, `quartic78_six_cycle`), and all nine spectral moments (`quartic78_moments`) against the prior certificate. The matching-measure and polynomial-obstruction statements are `degreeEight_moment_matching_tail_obstruction` and `no_degreeEight_tail_majorant` in [`Extensions/Conjecture62Extensions.lean`](../../lean/FormalChemResearch/MoharMedians/Extensions/Conjecture62Extensions.lean), with the packaged export `FormalChemResearch.MoharMedians.Extensions.quartic78_matching_measures` in [`LocalCertificates.lean`](../../lean/FormalChemResearch/MoharMedians/LocalCertificates.lean) (which also exports `FormalChemResearch.MoharMedians.sixth_moment_defects`).
- The $d=11$ non-projective-plane gaps retain the explicit external premise `¬ HasProjectivePlane 10` (Lam–Thiel–Swiercz); the high-triangle bound does not require it. AJZ Conjecture 6.2 remains open in general.

## Verify

```bash
lake build FormalChemResearch.MoharMedians.Main FormalChemResearch.MoharMedians.Audit
python3 -B scripts/verify.py mohar-median-eigenvalues --in-tree-only
```

### Local theorem audit

All 109 audited declarations are recorded in [`Audit.lean`](../../lean/FormalChemResearch/MoharMedians/Audit.lean). The 45 local public theorems are listed below by module with source links; paths are relative to `lean/FormalChemResearch/MoharMedians/`.

<details>
<summary>Extensions/AverageDegree.lean — 5 public theorem(s)</summary>

[fourMoment_obstruction](../../lean/FormalChemResearch/MoharMedians/Extensions/AverageDegree.lean#L22) · [exists_small_eigenvalue](../../lean/FormalChemResearch/MoharMedians/Extensions/AverageDegree.lean#L99) · [min_abs_le_average](../../lean/FormalChemResearch/MoharMedians/Extensions/AverageDegree.lean#L187) · [bipartite_average_medians](../../lean/FormalChemResearch/MoharMedians/Extensions/AverageDegree.lean#L202) · [independent_average_medians](../../lean/FormalChemResearch/MoharMedians/Extensions/AverageDegree.lean#L233)

</details>

<details>
<summary>Extensions/BoundedPool11.lean — 2 public theorem(s)</summary>

[bounded11_properties](../../lean/FormalChemResearch/MoharMedians/Extensions/BoundedPool11.lean#L122) · [augmented_interval_11](../../lean/FormalChemResearch/MoharMedians/Extensions/BoundedPool11.lean#L125)

</details>

<details>
<summary>Extensions/BoundedPool7.lean — 2 public theorem(s)</summary>

[bounded7_properties](../../lean/FormalChemResearch/MoharMedians/Extensions/BoundedPool7.lean#L135) · [augmented_interval_7](../../lean/FormalChemResearch/MoharMedians/Extensions/BoundedPool7.lean#L138)

</details>

<details>
<summary>Extensions/CombinedDefect.lean — 3 public theorem(s)</summary>

[sixth_combined](../../lean/FormalChemResearch/MoharMedians/Extensions/CombinedDefect.lean#L513) · [mohar_d7_low_triangle_gaps](../../lean/FormalChemResearch/MoharMedians/Extensions/CombinedDefect.lean#L542) · [mohar_d11_low_triangle_gaps](../../lean/FormalChemResearch/MoharMedians/Extensions/CombinedDefect.lean#L553)

</details>

<details>
<summary>Extensions/HighTriangle.lean — 1 public theorem(s)</summary>

[high_sound](../../lean/FormalChemResearch/MoharMedians/Extensions/HighTriangle.lean#L67)

</details>

<details>
<summary>Extensions/HighTriangle11.lean — 1 public theorem(s)</summary>

[mohar_d11_high_triangle_gap](../../lean/FormalChemResearch/MoharMedians/Extensions/HighTriangle11.lean#L68)

</details>

<details>
<summary>Extensions/HighTriangle7.lean — 1 public theorem(s)</summary>

[mohar_d7_high_triangle_gap](../../lean/FormalChemResearch/MoharMedians/Extensions/HighTriangle7.lean#L119)

</details>

<details>
<summary>Extensions/LaplacianBound.lean — 1 public theorem(s)</summary>

[sixth_trace_lower](../../lean/FormalChemResearch/MoharMedians/Extensions/LaplacianBound.lean#L319)

</details>

<details>
<summary>Extensions/Primal.lean — 2 public theorem(s)</summary>

[check_sound](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal.lean#L232) · [feasible_interval](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal.lean#L282)

</details>

<details>
<summary>Extensions/Primal11.lean — 4 public theorem(s)</summary>

[interior11_feasible](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal11.lean#L166) · [upper11_feasible](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal11.lean#L282) · [lower11_feasible](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal11.lean#L399) · [mid_triangle_11](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal11.lean#L403)

</details>

<details>
<summary>Extensions/Primal7.lean — 4 public theorem(s)</summary>

[interior7_feasible](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal7.lean#L196) · [upper7_feasible](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal7.lean#L330) · [lower7_feasible](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal7.lean#L460) · [mid_triangle_7](../../lean/FormalChemResearch/MoharMedians/Extensions/Primal7.lean#L464)

</details>

<details>
<summary>Extensions/PrimalPool.lean — 2 public theorem(s)</summary>

[bounded_sound](../../lean/FormalChemResearch/MoharMedians/Extensions/PrimalPool.lean#L25) · [add_bounded](../../lean/FormalChemResearch/MoharMedians/Extensions/PrimalPool.lean#L41)

</details>

<details>
<summary>Extensions/Quartic78.lean — 8 public theorem(s)</summary>

[quartic78_regular](../../lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean#L113) · [quartic78_card](../../lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean#L177) · [quartic78_girth](../../lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean#L179) · [quartic78_nonbipartite](../../lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean#L205) · [quartic78_moments](../../lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean#L220) · [quartic78_no_majorant](../../lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean#L234) · [quartic78_connected](../../lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean#L246) · [quartic78_six_cycle](../../lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean#L257)

</details>

<details>
<summary>Extensions/SixthDefect.lean — 5 public theorem(s)</summary>

[sixth_weighted_laplacian](../../lean/FormalChemResearch/MoharMedians/Extensions/SixthDefect.lean#L45) · [fourthSlack_nonneg](../../lean/FormalChemResearch/MoharMedians/Extensions/SixthDefect.lean#L154) · [lower_gap_of_sixth_combined](../../lean/FormalChemResearch/MoharMedians/Extensions/SixthDefect.lean#L207) · [d7_gaps_of_sixth_combined](../../lean/FormalChemResearch/MoharMedians/Extensions/SixthDefect.lean#L261) · [d11_gaps_of_sixth_combined](../../lean/FormalChemResearch/MoharMedians/Extensions/SixthDefect.lean#L310)

</details>

<details>
<summary>Extensions/StarBridges.lean — 1 public theorem(s)</summary>

[star_bridge_exclusion](../../lean/FormalChemResearch/MoharMedians/Extensions/StarBridges.lean#L302)

</details>

<details>
<summary>Extensions/StarInertia.lean — 1 public theorem(s)</summary>

[star_count](../../lean/FormalChemResearch/MoharMedians/Extensions/StarInertia.lean#L188)

</details>

<details>
<summary>LocalCertificates.lean — 2 public theorem(s)</summary>

[sixth_moment_defects](../../lean/FormalChemResearch/MoharMedians/LocalCertificates.lean#L20) · [quartic78_matching_measures](../../lean/FormalChemResearch/MoharMedians/LocalCertificates.lean#L38)

</details>

## Contents

- `paper/` — manuscript source, bibliography, figures and compiled `main.pdf`.

## Page guide (25-page PDF)

| Content | Page |
|---|---|
| Section 1 (introduction and main theorems) | 2–4 |
| Section 2 (proof of Mohar's conjecture, Pillars A–D); Table 1 | 4–10 |
| Section 3 (average-degree Conjecture 6.4); Table 2, Figure 1 | 10–13 |
| Section 4 (quantitative gaps, Bruck–Ryser, sixth-moment defect); Table 3 | 13–18 |
| Section 5 (Conjecture 6.2 structural bounds) | 18–20 |
| Section 6 (Lean 4 formalization and traceability); Figure 2, Tables 4–6 | 20–23 |
| Section 7 (open problems); References | 24–25 |

## See also

- Lean sources: [`lean/FormalChemResearch/MoharMedians/`](../../lean/FormalChemResearch/MoharMedians/)
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
