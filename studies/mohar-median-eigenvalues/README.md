# Resolution of Mohar's Median Eigenvalue Conjecture, Disproof of the Average-Degree Variant, and Quantitative Spectral Gaps

Resolution of Mohar's median eigenvalue conjecture, disproof of the average-degree variant, and quantitative spectral gaps. The main theorem establishes $|\lambda_h|, |\lambda_\ell| \le \sqrt{d-1}$ for every graph of maximum degree $\le d$ and every integer $d \ge 2$.

- **Domain (chemlib):** `Structure`
- **Verification:** Full Lean Kernel
- **Paper:** [`paper/main.pdf`](paper/main.pdf) · [`paper/main.tex`](paper/main.tex)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/Mohar/`](../../lean/Conjectures/Mohar/)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

Lean 4.36.0 checks the 64 baseline exports and 45 additional `standard_only` public theorems. The local upgrade adds 17 modules (4,449 source lines), bringing the source tree to 69 modules and 17,008 lines. The integration commit `4a4e7449` adds `LocalCertificates.lean` and completes the primal checks; the earlier local modules were introduced by preceding commits.

- Theorem 1.2(c–e): minimum absolute eigenvalue bound and real-parameter bipartite corollary; integer-parameter median bounds for large independent sets; both simple star-bridge models (external singleton hub and internal block hub) and the 250-entry rational multiset.
- Theorems 1.3(b–c) and 4.3: weighted Laplacian identity and two defect bounds, exact low-triangle gaps, and two high-triangle dual certificates. The Lean duals check 89 leaves (48 left + 41 right) for $d=7$ and 43 (18 + 25) for $d=11$; 78 and 38 refer to the historical certificates. Four endpoint measures and their convex combinations satisfy the full augmented LP pools across $[0.031,10.075]$ and $[0.016,15.725]$; two original interior measures are checked only against the smaller original pools.
- The explicit 78-vertex graph uses the original adjacency table. Lean checks degree 4, connectivity, non-bipartiteness, girth exactly 6, and all nine spectral moments against the prior certificate. The moment-matching measures and polynomial obstruction now apply to the verified graph.
- The $d=11$ non-projective-plane gaps retain the explicit external premise `¬ HasProjectivePlane 10` (Lam–Thiel–Swiercz); the high-triangle bound does not require it. AJZ Conjecture 6.2 remains open in general.

## Verify

```bash
lake build Conjectures.Mohar.General.MoharAllD Conjectures.Mohar.General.MoharTheorem Conjectures.Mohar.D4.Main Conjectures.Mohar.Extensions.Conjecture64Disproof Conjectures.Mohar.Extensions.Conjecture64Connected Conjectures.Mohar.Extensions.Conjecture62Girth Conjectures.Mohar.Extensions.Conjecture62Extensions Conjectures.Mohar.Extensions.NonProjectivePlaneGaps \
  Conjectures.Mohar.LocalCertificates
```

### Local theorem audit

Run these from the repository root after building. Each audit uses the module that owns the declaration; importing it through `LocalCertificates` does not change ownership.

<details>
<summary>Extensions/AverageDegree.lean — 5 public theorems</summary>

[fourMoment_obstruction](../../lean/Conjectures/Mohar/Extensions/AverageDegree.lean#L18) · [exists_small_eigenvalue](../../lean/Conjectures/Mohar/Extensions/AverageDegree.lean#L95) · [min_abs_le_average](../../lean/Conjectures/Mohar/Extensions/AverageDegree.lean#L183) · [bipartite_average_medians](../../lean/Conjectures/Mohar/Extensions/AverageDegree.lean#L222) · [independent_average_medians](../../lean/Conjectures/Mohar/Extensions/AverageDegree.lean#L253)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.AverageDegree \
  MoharExtensions.fourMoment_obstruction \
  MoharExtensions.exists_small_eigenvalue \
  MoharExtensions.min_abs_le_average \
  MoharExtensions.bipartite_average_medians \
  MoharExtensions.independent_average_medians
```

</details>

<details>
<summary>Extensions/BoundedPool11.lean — 2 public theorems</summary>

[bounded11_properties](../../lean/Conjectures/Mohar/Extensions/BoundedPool11.lean#L118) · [augmented_interval_11](../../lean/Conjectures/Mohar/Extensions/BoundedPool11.lean#L121)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.BoundedPool11 \
  MoharGeneral.Primal.bounded11_properties \
  MoharGeneral.Primal.augmented_interval_11
```

</details>

<details>
<summary>Extensions/BoundedPool7.lean — 2 public theorems</summary>

[bounded7_properties](../../lean/Conjectures/Mohar/Extensions/BoundedPool7.lean#L131) · [augmented_interval_7](../../lean/Conjectures/Mohar/Extensions/BoundedPool7.lean#L134)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.BoundedPool7 \
  MoharGeneral.Primal.bounded7_properties \
  MoharGeneral.Primal.augmented_interval_7
```

</details>

<details>
<summary>Extensions/CombinedDefect.lean — 3 public theorems</summary>

[sixth_combined](../../lean/Conjectures/Mohar/Extensions/CombinedDefect.lean#L513) · [mohar_d7_low_triangle_gaps](../../lean/Conjectures/Mohar/Extensions/CombinedDefect.lean#L542) · [mohar_d11_low_triangle_gaps](../../lean/Conjectures/Mohar/Extensions/CombinedDefect.lean#L553)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.CombinedDefect \
  MoharGeneral.Laplacian.sixth_combined \
  MoharGeneral.mohar_d7_low_triangle_gaps \
  MoharGeneral.mohar_d11_low_triangle_gaps
```

</details>

<details>
<summary>Extensions/HighTriangle.lean — 1 public theorem</summary>

[high_sound](../../lean/Conjectures/Mohar/Extensions/HighTriangle.lean#L66)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.HighTriangle \
  MoharGeneral.Reflective.high_sound
```

</details>

<details>
<summary>Extensions/HighTriangle11.lean — 1 public theorem</summary>

[mohar_d11_high_triangle_gap](../../lean/Conjectures/Mohar/Extensions/HighTriangle11.lean#L64)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.HighTriangle11 \
  MoharGeneral.mohar_d11_high_triangle_gap
```

</details>

<details>
<summary>Extensions/HighTriangle7.lean — 1 public theorem</summary>

[mohar_d7_high_triangle_gap](../../lean/Conjectures/Mohar/Extensions/HighTriangle7.lean#L115)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.HighTriangle7 \
  MoharGeneral.mohar_d7_high_triangle_gap
```

</details>

<details>
<summary>Extensions/LaplacianBound.lean — 1 public theorem</summary>

[sixth_trace_lower](../../lean/Conjectures/Mohar/Extensions/LaplacianBound.lean#L315)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.LaplacianBound \
  MoharGeneral.Laplacian.sixth_trace_lower
```

</details>

<details>
<summary>Extensions/Primal.lean — 2 public theorems</summary>

[check_sound](../../lean/Conjectures/Mohar/Extensions/Primal.lean#L229) · [feasible_interval](../../lean/Conjectures/Mohar/Extensions/Primal.lean#L279)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.Primal \
  MoharGeneral.Primal.check_sound \
  MoharGeneral.Primal.feasible_interval
```

</details>

<details>
<summary>Extensions/Primal11.lean — 4 public theorems</summary>

[interior11_feasible](../../lean/Conjectures/Mohar/Extensions/Primal11.lean#L162) · [upper11_feasible](../../lean/Conjectures/Mohar/Extensions/Primal11.lean#L278) · [lower11_feasible](../../lean/Conjectures/Mohar/Extensions/Primal11.lean#L395) · [mid_triangle_11](../../lean/Conjectures/Mohar/Extensions/Primal11.lean#L399)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.Primal11 \
  MoharGeneral.Primal.interior11_feasible \
  MoharGeneral.Primal.upper11_feasible \
  MoharGeneral.Primal.lower11_feasible \
  MoharGeneral.Primal.mid_triangle_11
```

</details>

<details>
<summary>Extensions/Primal7.lean — 4 public theorems</summary>

[interior7_feasible](../../lean/Conjectures/Mohar/Extensions/Primal7.lean#L192) · [upper7_feasible](../../lean/Conjectures/Mohar/Extensions/Primal7.lean#L326) · [lower7_feasible](../../lean/Conjectures/Mohar/Extensions/Primal7.lean#L456) · [mid_triangle_7](../../lean/Conjectures/Mohar/Extensions/Primal7.lean#L460)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.Primal7 \
  MoharGeneral.Primal.interior7_feasible \
  MoharGeneral.Primal.upper7_feasible \
  MoharGeneral.Primal.lower7_feasible \
  MoharGeneral.Primal.mid_triangle_7
```

</details>

<details>
<summary>Extensions/PrimalPool.lean — 2 public theorems</summary>

[bounded_sound](../../lean/Conjectures/Mohar/Extensions/PrimalPool.lean#L22) · [add_bounded](../../lean/Conjectures/Mohar/Extensions/PrimalPool.lean#L38)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.PrimalPool \
  MoharGeneral.Primal.bounded_sound \
  MoharGeneral.Primal.add_bounded
```

</details>

<details>
<summary>Extensions/Quartic78.lean — 8 public theorems</summary>

[quartic78_regular](../../lean/Conjectures/Mohar/Extensions/Quartic78.lean#L109) · [quartic78_card](../../lean/Conjectures/Mohar/Extensions/Quartic78.lean#L173) · [quartic78_girth](../../lean/Conjectures/Mohar/Extensions/Quartic78.lean#L175) · [quartic78_nonbipartite](../../lean/Conjectures/Mohar/Extensions/Quartic78.lean#L201) · [quartic78_moments](../../lean/Conjectures/Mohar/Extensions/Quartic78.lean#L216) · [quartic78_no_majorant](../../lean/Conjectures/Mohar/Extensions/Quartic78.lean#L230) · [quartic78_connected](../../lean/Conjectures/Mohar/Extensions/Quartic78.lean#L242) · [quartic78_six_cycle](../../lean/Conjectures/Mohar/Extensions/Quartic78.lean#L253)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.Quartic78 \
  MoharExtensions.quartic78_regular \
  MoharExtensions.quartic78_card \
  MoharExtensions.quartic78_girth \
  MoharExtensions.quartic78_nonbipartite \
  MoharExtensions.quartic78_moments \
  MoharExtensions.quartic78_no_majorant \
  MoharExtensions.quartic78_connected \
  MoharExtensions.quartic78_six_cycle
```

</details>

<details>
<summary>Extensions/SixthDefect.lean — 5 public theorems</summary>

[sixth_weighted_laplacian](../../lean/Conjectures/Mohar/Extensions/SixthDefect.lean#L43) · [fourthSlack_nonneg](../../lean/Conjectures/Mohar/Extensions/SixthDefect.lean#L152) · [lower_gap_of_sixth_combined](../../lean/Conjectures/Mohar/Extensions/SixthDefect.lean#L205) · [d7_gaps_of_sixth_combined](../../lean/Conjectures/Mohar/Extensions/SixthDefect.lean#L259) · [d11_gaps_of_sixth_combined](../../lean/Conjectures/Mohar/Extensions/SixthDefect.lean#L308)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.SixthDefect \
  MoharGeneral.sixth_weighted_laplacian \
  MoharGeneral.fourthSlack_nonneg \
  MoharGeneral.lower_gap_of_sixth_combined \
  MoharGeneral.d7_gaps_of_sixth_combined \
  MoharGeneral.d11_gaps_of_sixth_combined
```

</details>

<details>
<summary>Extensions/StarBridges.lean — 1 public theorem</summary>

[star_bridge_exclusion](../../lean/Conjectures/Mohar/Extensions/StarBridges.lean#L300)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.StarBridges \
  MoharExtensions.Star.star_bridge_exclusion
```

</details>

<details>
<summary>Extensions/StarInertia.lean — 1 public theorem</summary>

[star_count](../../lean/Conjectures/Mohar/Extensions/StarInertia.lean#L186)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.Extensions.StarInertia \
  MoharExtensions.Star.star_count
```

</details>

<details>
<summary>LocalCertificates.lean — 2 public theorems</summary>

[sixth_moment_defects](../../lean/Conjectures/Mohar/LocalCertificates.lean#L16) · [quartic78_matching_measures](../../lean/Conjectures/Mohar/LocalCertificates.lean#L34)

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.Mohar.LocalCertificates \
  MoharGeneral.sixth_moment_defects \
  MoharExtensions.quartic78_matching_measures
```

</details>

## Contents

- `paper/` — 23-page manuscript source, bibliography and compiled `main.pdf`.

## Page guide (23-page PDF)

| Content | Page |
|---|---|
| Section 1 (introduction and main theorems) | 2–4 |
| Section 2 (proof of Mohar's conjecture, Pillars A–D); Table 1 | 4–10 |
| Section 3 (average-degree Conjecture 6.4); Tables 2, Figure 1 | 10–13 |
| Section 4 (quantitative gaps, Bruck–Ryser, sixth-moment defect); Table 3 | 13–16 |
| Section 5 (Conjecture 6.2 structural bounds) | 17–19 |
| Section 6 (Lean 4 formalization and traceability); Figure 2, Tables 4–6 | 19–22 |
| Section 7 (open problems); References | 22–23 |
- `evidence/` — superseded `paper_archive/` drafts (preserved in the tag `v2.0-pre-cleanup-archive`).

## See also

Lean sources: [`lean/Conjectures/Mohar/`](../../lean/Conjectures/Mohar/).
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
