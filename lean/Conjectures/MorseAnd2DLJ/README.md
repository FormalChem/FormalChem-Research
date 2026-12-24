# Planar Lennard–Jones Global Optimality and Morse Cluster Structure

This directory contains the Lean 4 formalization suite registered in [`formalization.yaml`](../../../registry/formalization.yaml) as `Conjecture-2DLJ5to7-GlobalOptimality` (domain `Structure`, kind `conjecture`, status `proved`). It targets the global energy landscape of two classical cluster models in the *untruncated, unregularized* setting:

- the **Lennard–Jones pair potential** $V(r) = r^{-12} - 2r^{-6}$ (well depth $1$ at unit separation) for planar configurations of $N$ particles, $N \in \{3, \dots, 8\}$, with the headline claims at $N = 5, 6, 7$. The planar $\mathrm{LJ}_{4}$–$\mathrm{LJ}_{7}$ global optimality and uniqueness results are now proved **unconditionally in the Lean 4.36.0 kernel**: 584 modules, 125,116 lines, eight top-level theorems `MorseAnd2DLJ.lj{4,5,6,7}_global_minimizer_{exists,unique}` (8/8) under `standard_only`, with zero external solver or replay dependency. The 198 exact-rational replay certificates are public on Zenodo ([DOI `10.5281/zenodo.25580806`](https://doi.org/10.5281/zenodo.25580806)) and serve as an independent cross-check outside the trusted base;
- the **Morse pair potential** $V_\rho(r) = (e^{\rho(1-r)} - 1)^2 - 1$ for three-dimensional clusters, where the headline results are the exact global minimizer at $N = 4$, the D$_{2d}$/C$_s$ competition at $N = 8$ as a function of the range parameter $\rho$, and the logged **100% unconditional Lean 4.36.0 in-kernel proof of global optimality and uniqueness for $M_8(3.0)$** (`Morse8.unique_unconditional`) under [`studies/morse8-global-optimality/workspaces/Morse8Lean/`](../../../studies/morse8-global-optimality/workspaces/Morse8Lean/) (companion manuscript: [`studies/morse8-global-optimality/paper/main.pdf`](../../../studies/morse8-global-optimality/paper/main.pdf) · [中文解读](../../../studies/morse8-global-optimality/README.zh-CN.md)). **Archive boundary:** the proof body of `Morse8.unique_unconditional` lives in the 9,194 generated modules that are not archived in this repository (only 83 core/capstone Lean files and audit logs are present), and the archived core capstone [`Morse8Lean/Assembly.lean`](../../../studies/morse8-global-optimality/workspaces/Morse8Lean/Assembly.lean) still carries `replay`, `cover`, `separation`, `cert`, and `cap` as hypotheses; the theorem therefore cannot be reproduced from this checkout alone.

> **Verification status (`Lean 4.36.0` / `Mathlib v4.36.0`):**
> - **Registered core suite (4 entry modules):** **106 kernel-verified declarations** across **4 Lean modules** (all registered as entry modules in [`formalization.yaml`](../../../registry/formalization.yaml)), compiling with **zero `sorry`**, **zero `native_decide`**, and the **`standard_only`** axiom profile $\{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$. None of the 106 theorems depend on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any locally approved axiom.
> - **Unconditional planar $\mathrm{LJ}_{4}$–$\mathrm{LJ}_{7}$ proof layer (top-level modules `LJ4Complete`, `LJ5Unique`, `LJ6Complete`, `LJ7Complete`):** **584 modules**, **125,116 lines** in the import closure (Mathlib excluded), and **8/8 top-level existence and uniqueness theorems** `MorseAnd2DLJ.lj{4,5,6,7}_global_minimizer_{exists,unique}` with no hypotheses beyond their statements, depending only on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `native_decide`, and zero external replay or solver dependency. All 190 non-candidate weak graphs are excluded inside the kernel (171 tree-based exclusions re-checked with Lean interval arithmetic, 19 direct inequalities), with four localizations, attainment and assembly proved in Lean. The 198 exact-rational replay certificates are archived publicly at Zenodo DOI [`10.5281/zenodo.25580806`](https://doi.org/10.5281/zenodo.25580806) (`198/198` matched, `0` failures) and are a cross-check, not part of the main theorems' trust base.
> - **Unconditional $M_8(3.0)$ full in-kernel proof ([`studies/morse8-global-optimality/workspaces/Morse8Lean/`](../../../studies/morse8-global-optimality/workspaces/Morse8Lean/)):** the audit log records **9,280 kernel-verified Lean 4.36.0 modules** (86 core source + 9,194 generated), **2,253,101 declarations** (**1,125,111** theorem declarations, **336,127** exported named theorems), zero `sorry` / `native_decide` / `ofReduceBool` / `unsafe` / `partial` / `._unsafe_rec`, strict `-DwarningAsError=true`, axioms strictly `[propext, Classical.choice, Quot.sound]`, proving `Morse8.unique_unconditional` with **zero external certificate replay** (see [`phase15_kernel.log`](../../../studies/morse8-global-optimality/evidence/logs/phase15_kernel.log) and [`phase15_octamer_counts.tsv`](../../../studies/morse8-global-optimality/evidence/logs/phase15_octamer_counts.tsv)). **This repository archives only the 83 core/capstone modules, the generators, and the audit logs; the 9,194 generated modules that carry the proof body are outside the checkout, so the logged result is not reproducible from this repository alone.**

---

## Honest Scope, Novelty and Trust Boundary

This section is deliberately explicit about what the Lean kernel proves and what it does not, because the two layers of evidence are different in kind.

### Novelty claim

The first-of-its-kind claim of this suite is limited to the **planar ($d = 2$), untruncated, non-regularized Lennard–Jones problem with $N = 5, 6, 7$ particles**: global minimality of the certified configurations together with uniqueness of the global minimizer up to rigid motions and particle relabeling. That scope is the claim; nothing beyond it is asserted here.

The planar $N = 4$ case is **not** claimed as new. It was established by **Senping Luo, [_arXiv:2611.16990_](https://arxiv.org/abs/2611.16990)**, whose 2D $\mathrm{LJ}_4$ result this suite uses as a benchmark and as an independent consistency check; the certificate set in [`certificates/`](../../../studies/morse8-global-optimality/evidence/certificates/) still covers $N = 4$ so that the same harness can be replayed against it, but the priority claim for $N = 4$ belongs to that work.

The planar $N = 3$ case is proved here unconditionally and entirely inside Lean (`LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique`): every collision-free three-particle configuration satisfies $E \ge -3$, and equality holds exactly when all three pairwise squared distances equal $1$.

### Evidence layers, stated plainly

| Layer | What it is | Kernel-checked? |
|---|---|---|
| **Registered core suite — 106 theorems** | The general soundness theory that turns a dual / interval-arithmetic certificate into a rigorous energy bound; the moment, positivity and rigidity lemmas those bounds rest on; the explicit witness configurations together with their verified energy upper bounds; and the conditional assembly theorems that convert exclusion of all competing graphs plus a strict local minimum into global optimality and uniqueness. | **Yes.** Every one of the 106 declarations is a theorem of the Lean kernel under `standard_only`. |
| **Unconditional planar $\mathrm{LJ}_{4}$–$\mathrm{LJ}_{7}$ layer — 584 modules, 125,116 lines** | The complete kernel proofs of global optimality and uniqueness (modulo $\mathrm{E}(2)\times S_N$) for planar untruncated $\mathrm{LJ}_4$, $\mathrm{LJ}_5$, $\mathrm{LJ}_6$ and $\mathrm{LJ}_7$, exposed by the eight hypotheses-free theorems `MorseAnd2DLJ.lj{4,5,6,7}_global_minimizer_{exists,unique}`. All 190 non-candidate weak graphs are excluded inside the kernel: 171 tree-based exclusions re-check their rows with Lean interval arithmetic, and 19 are direct inequalities; four localizations, attainment and assembly are also kernel-checked. | **Yes.** The 8/8 top-level theorems depend only on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `native_decide`, and no external replay or solver in the trusted base. |
| **Certificate archive — 198 bodies (public)** | The concrete numerical instances for $N = 4, 5, 6, 7$: graph localization trees, exclusion of non-candidate graphs, the minimum-separation (star-budget) budgets, the rigidity radius, and the rational sum-of-squares / interval-arithmetic rows for every lifted constraint family. Publicly archived at Zenodo DOI [`10.5281/zenodo.25580806`](https://doi.org/10.5281/zenodo.25580806). | **No, by design.** The archive is retained as an independent solver-free cross-check and record of certificate generation; the main theorems do not depend on it. |

The layers are distinct in kind and are checked by different machinery:

- **(a) In-repository Lean 4 kernel verification of the registered core suite.** The 106 registered theorems are checked by the Lean kernel directly from the sources in this directory, under the `standard_only` axiom profile: the general soundness framework, the certificate-to-bound contract, the moment, positivity and rigidity lemmas, the conditional assembly theorems, the collision-free separation and non-congruence arguments, and the rational witness upper bounds for both the Lennard–Jones and the Morse configurations.
- **(b) In-repository Lean 4 kernel verification of the unconditional planar $\mathrm{LJ}_{4}$–$\mathrm{LJ}_{7}$ theorems.** The top-level modules `LJ4Complete`, `LJ5Unique`, `LJ6Complete` and `LJ7Complete` (together with their import closure: 584 modules, 125,116 lines) instantiate the certificate data as concrete Lean literals and close every weak-graph class, localization, rigidity and assembly step inside the kernel. The eight top-level theorems `MorseAnd2DLJ.lj{4,5,6,7}_global_minimizer_{exists,unique}` take no hypotheses beyond their statements and depend only on `standard_only` axioms. No Python replay runs inside the trusted base of these theorems.
- **(c) Public independent cross-check archive.** The 198 certificate bodies (194 compressed `.json.gz` files and 4 `level.json` files, 40,919,079 B = 39.02 MiB) are publicly archived at Zenodo DOI [`10.5281/zenodo.25580806`](https://doi.org/10.5281/zenodo.25580806) as `lj2d_certificates_v1.tar.gz` (215 files, 40,963,937 B; SHA-256 `7cd5e61626ab40ca848be9c693b0005a4722b25c5e2f00c24ef79e19eb101839`). The replay script is present in this repository at [`studies/morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py`](../../../studies/morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py); the replay run reports `198/198` matched and `0` failures. Since the main theorems are proved in Lean, this replay is a cross-check and not part of their trust base. Row-family validity claims that concern the archive alone (the companion paper's Table 4) are independent of the kernel proof; the kernel modules re-check every row they use at the physical point from kernel-checked lemmas.

Consequences that follow from this split, and that are not papered over anywhere in this directory:

1. The global-optimality and uniqueness conclusions for planar $N = 4, 5, 6, 7$ are **unconditional theorems of the Lean 4.36.0 kernel**. The registered core suite also contains abstract conditional assembly theorems (`GeneralRigidityUniqueness.global_optimality_and_uniqueness_assembly` and `..._of_stationary_gluing`), which remain conditional on their explicit hypotheses; the concrete planar completeness results are supplied by the per-$N$ complete modules, where all 190 non-candidate weak graphs, the localizations, the rigidity certificates and the final assembly are instantiated without hypotheses.
2. The 198 certificate bodies are **not stored in this git repository**, but they are **publicly archived** at Zenodo DOI [`10.5281/zenodo.25580806`](https://doi.org/10.5281/zenodo.25580806). Their digests are pinned in [`certificates/manifest.json`](../../../studies/morse8-global-optimality/evidence/certificates/manifest.json): 198 entries keyed by archive path, each a SHA-256 digest (`N7`: 144, `N6`: 43, `N5`: 8, `N4`: 3). [`certificates/master_lj2d_4_7_report.json`](../../../studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json) is the author-run replay summary: `status: verified`, `total_failures: 0`, `sha256_manifest_count: 198`, `open_leaves: 0` at every level $N \in \{4,5,6,7\}$, and `uniqueness_proved: true` at every level. These report flags are literals written by the replay script, not kernel-checked claims; the main theorems do not rely on them.
3. **Morse boundary.** The Morse results in the registered core module `MorseSeparationAndTransition.lean` retain their stated scope: `morse4_global_min_and_unique` is unconditional for every `X : Config 3 4`; `morse8_structural_phase_transition` is conditional on global-minimizer localization at $\rho = 3$ and $\rho = 6$; unconditional global optimality at $\rho = 6$ and the exact threshold $\rho_c \in (3,6)$ remain open. The logged `Morse8.unique_unconditional` proof body lives in the 9,194 generated modules outside this checkout and cannot be reproduced from this repository alone (Section 5).
4. Any consumer can verify the planar result in two complementary ways: build the four top-level modules and audit the eight top-level theorems with `scripts/verify_axioms.sh`, and optionally download the public 198-body archive and check it against `manifest.json` and the replay script. The kernel proof is self-contained in the tree.

### Boundaries that make the statements precise

- The two potentials are functions of different variables and have different domains in the Lean sources. `ljPair` is a function of the **squared** distance $q = \lVert x_i - x_j \rVert^2$ and diverges as $q \to 0$, so every Lennard–Jones global-optimality statement carries the hypothesis `CollisionFree X`, meaning `∀ i j, i ≠ j → 0 < sqDist X i j`, or restricts to configurations that satisfy it. `morsePair ρ` is a function of the **distance** $r = \sqrt{q}$ and stays finite at coincidence: at $r = 0$ it takes the value $(e^{\rho} - 1)^2 - 1$. Consequently `MorseSeparationAndTransition.morse4_global_min_and_unique` is stated for every `X : Config 3 4` with no collision-freeness hypothesis at all.
- The Lennard–Jones separation lemma carries an explicit short-branch hypothesis. `LJ2DSeparationAndWitness.ljPair_eliminates_short_weak` takes `τ ≤ 1`, the hypothesis `ljShortSq τ < q`, and the weak-pair inequality `-τ ≤ ljPair q`, and concludes $q^{-3} \le 1 - \sqrt{1 - \tau}$. The weak inequality alone is not enough: it also holds on the compressed branch $q \le$ `ljShortSq τ`, where no such upper bound on $q^{-3}$ (equivalently, lower bound on $q$) is available. The short-branch exclusion is what turns the energy budget into a positive minimum separation.
- Neither potential is truncated, cut off, or smoothed: `ljPair` and `morsePair` are the literal expressions above, evaluated at the literal squared distance $q$ (for `ljPair`) and literal distance $\sqrt{q}$ (for `morsePair`). No `ite` guard, no "beyond the cutoff the energy is zero" convention.
- Equality statements are characterized exactly rather than estimated. For $N = 3$ in the plane the equality set is *all* unit equilateral triangles; for Morse $N = 4$ in space it is *all* unit regular tetrahedra. Both are stated as `↔ ∀ i j, i ≠ j → …`.
- The planar certified bounds are now kernel-checked rational inequalities: for every collision-free configuration the kernel proves the lower bounds $E_4 \ge -5073420859/10^9$, $E_5 \ge -1435604751/(2\cdot 10^8)$, $E_6 \ge -187165487/(2\cdot 10^7)$, and $E_7 \ge -149827467/11952857$ (the last is exact, attained by the centered regular hexagon `Seven.hexagon`, `lj7_hexagon_energy`), while the topological `ljN_global_minimizer_exists` theorems place a minimizer at or below $U_4=-101468417169/(2\cdot10^{10})$, $U_5=-717802375449/10^{11}$, $U_6=-935827434899/10^{11}$ and $U_7=-1253486651767/10^{11}$. In particular
  $$-\frac{1435604751}{2\cdot10^8} \le \min E_5 \le -\frac{717802375449}{10^{11}}, \qquad \min E_7 = -\frac{149827467}{11952857}.$$
  The narrower 160-bit Krawczyk intervals reported in the companion paper come from the public archive replay and are not needed for the kernel theorems.
- The $N = 8$ Morse phase transition theorem `morse8_structural_phase_transition` in `MorseSeparationAndTransition.lean` is stated conditionally on global-minimizer localization at both $\rho = 3$ and $\rho = 6$. The **$\rho = 3$ half is logged as proved inside Lean 4.36.0** by `Morse8.unique_unconditional` in [`studies/morse8-global-optimality/workspaces/Morse8Lean/`](../../../studies/morse8-global-optimality/workspaces/Morse8Lean/) (see Section 5 below; the proof body is in the unarchived generated modules and cannot be reproduced from this checkout), while unconditional global optimality at $\rho = 6$ ($\mathrm{C}_s$ capped pentagonal bipyramid) and the exact transition threshold $\rho_c \in (3,6)$ remain open. Separately, the locality hypothesis `h3` of `morse8_structural_phase_transition` — that every global minimizer at $\rho = 3$ lies within squared-distance tolerance $\varepsilon$ of the rounded rational witness `Y_D2d_3` up to relabeling — is not discharged by any archived Lean source: `Morse8.unique_unconditional` asserts congruence to `Morse8.criticalPoint`, not the $\varepsilon$-neighborhood of `Y_D2d_3`.
- No claim is made about $N \ge 9$ in the plane, about three-dimensional Lennard–Jones in this directory, or about the Morse problem at $N \ge 9$.

---

## Formally Proved Results

Throughout, a configuration is `Config d N := Fin N → Fin d → ℝ`, squared distance is `sqDist X i j = ∑ a, (X i a - X j a)^2`, and the energies are

$$E^{\mathrm{LJ}}_N(X) = \sum_{i<j} \big(\lVert x_i - x_j \rVert^{-12} - 2\lVert x_i - x_j \rVert^{-6}\big), \qquad E^{\mathrm{M}}_N(X) = \sum_{i<j} \big[\big(e^{\rho(1 - \lVert x_i - x_j\rVert)} - 1\big)^2 - 1\big].$$

### 1. Certified planar Lennard–Jones landscape (`LJ2DSeparationAndWitness.lean`, 19 theorems)

- **Pair-potential analysis.** `ljPair_ge_neg_one` ($V \ge -1$ everywhere), the strict anti-monotonicity on $(0,1]$ and strict monotonicity on $[1,\infty)$ (`ljPair_strictAntiOn`, `ljPair_strictMonoOn`), the equality case `ljPair_eq_neg_one_iff` ($V(q) = -1 \iff q = 1$ for $q > 0$), and the two-branch threshold description `ljPair_ge_neg_tau_iff_branches`.
- **Short-range exclusion.** `ljPair_eliminates_short_weak` converts the pair of hypotheses `ljShortSq τ < q` (exclusion of the compressed branch, where $V(q) \ge -\tau$ also holds) and $V(q) \ge -\tau$ into the quantitative separation $q^{-3} \le 1 - \sqrt{1 - \tau}$, with `ljShortSq` the corresponding squared threshold. Together with the star budget this is the mechanism by which a certified energy budget forces a positive minimum separation.
- **Exact planar three-particle minimum.** `lj2d_3_global_min_and_unique`: for every `CollisionFree X : Config 2 3`, $E^{\mathrm{LJ}}_3(X) \ge -3$, and $E^{\mathrm{LJ}}_3(X) = -3$ iff every pairwise squared distance is $1$. Attained by `equilateralConfig`, as certified in `lj2d_3_equilateral_witness`.
- **Kernel-verified witness upper bounds.** `lj2d_4_witness_upper_bound` ($E < -5.0734208$), `lj2d_5_witness_upper_bound` ($E < -7.1780237$), `lj2d_6_witness_upper_bound` ($E < -9.3582743$), `lj2d_7_witness_upper_bound` ($E < -12.5348665$), `lj2d_8_witness_upper_bound` ($E < -14.6839901$). Each is stated and proved as `CollisionFree config ∧ ljEnergy 2 N config < bound`, where the coordinates are rationals on the grid $1/10^5$ taken from the landscape survey — so the kernel checks both collision-freeness and the strict energy inequality exactly, in rational arithmetic, with no interval slack on the Lean side. This registered witness for $N = 7$ uses a $10^{-5}$-grid witness (and, for `lj2d_7_centered_hexagon_upper_bound`, the decimal radius $0.996435$); the exact rational minimum energy $E_7^* = -149827467/11952857$ and the congruence of every global minimizer to the centered regular hexagon are proved separately in `LJ7Complete` (`lj7_hexagon_energy`, `lj7_global_minimizer_shape`), with the archive replay as an independent cross-check.
- **A second, geometric $N = 7$ witness.** `lj2d_7_centered_hexagon_upper_bound`: the center plus a regular hexagon of radius $0.996435$ (`centeredHexagonConfig`) is collision-free and also satisfies $E < -12.5348665$. Two structurally different configurations satisfy the same strict upper bound. Nothing about basin width, basin curvature, or the relative geometric frustration of the two potentials is asserted here, and these energy upper bounds do not support such a conclusion.
- **Sublevel star budget.** `lj2d_sublevel_star_budget_rmin`: if $E^{\mathrm{LJ}}_N(X) \le U$ and every $(N-1)$-particle deletion has energy at least $L_{\text{prev}}$, then for every $i \ne j$,
  $$V\big(\lVert x_i - x_j\rVert^2\big) \le U - L_{\text{prev}} + N - 2.$$
  Combined with `ljPair_eliminates_short_weak`, this turns an energy window into an explicit lower bound on the minimum pairwise distance; that is exactly the hypothesis the rigidity and gluing arguments need.
- **Stationary first-order conditions.** `ljEnergy_hasDerivAt_translateParticle_zero` (moving one particle has zero directional derivative at a stationary point), `lj2d_stationary_axial_force_balance` (per-pair force balance with the remaining particles), and `lj2d_stationary_virial_zero` (vanishing virial sum over unordered pairs).
- **Planar four-point separation.** `plane_four_points_max_sqDist_ge_two_rmin_sq`: four planar points at mutual squared distance $\ge a > 0$ always contain a pair at squared distance $\ge 2a$. This excludes the degenerate "all pairs equally short" geometry and is the combinatorial input for the small- $N$ localization.

### 2. Soundness kernel: certificates, moments and graph budgets (`GeneralSoundnessKernel.lean`, 31 theorems)

- **Edge/tensor algebra.** `edge_inner_eq_sqDist`, `traceless_tensor_gram_sum_squares`, `traceless_tensor_gram_psd` together with the dimension-specialized `..._dim2` and `..._dim3`, `lifted_tensor_entry_eq`, `traceless_tensor_lifted_cut_nonneg`. The traceless edge tensor is positive semidefinite in dimension $2$ and $3$, which is what makes the lifted SDP relaxation tight enough to be useful at exactly these dimensions.
- **Centred Gram calculus.** `centered_gram_psd`, `centered_gram_sqDist`, `centered_gram_eq_double_centered`, `double_centered_distance_psd`, `centered_gram_trace_sq_le`, `sum_sqDist`, `sum_sqDist_sq`.
- **Moment inequalities.** `rank_d_distance_moment_ineq` and `rank_d_centered_distance_moment_ineq` (with the `_dim2`/`_dim3` specializations): the rank-$d$ moment inequality relating $\sum q_e^2$ to $(\sum q_e)^2$ over the edge set, valid for configurations of rank at most $d$. This is the analytic engine behind `plane_four_points_max_sqDist_ge_two_rmin_sq`.
- **Lift positivity.** `shor_lift_psd`: the Shor lift of the squared-distance vector has a positive semidefinite block structure.
- **Certificate soundness.** `lp_sdp_dual_certificate_sound`, `farkas_infeasibility_sound`, and the zero-residual specializations `lp_sdp_dual_certificate_sound_of_zero_residual` and `farkas_infeasibility_sound_of_zero_residual`. The semantics are as strong as they should be: any dual-feasible combination of interval/lifted rows bounds the energy from below, and any Farkas combination proves infeasibility of a competing graph's feasible set. **These four theorems state the weak-duality/Farkas argument that the external replay re-implements in Python; no declaration in this repository instantiates them with concrete certificate data.** The connection between the kernel statement and the replay is a human correspondence, not a machine-checked link.
- **Combinatorial energy budgets.** `unordered_pairs_card`, `energy_ge_weak_edge_count`, `weak_edge_count_le` (if the energy is at most $U$ and every pair with $V \ge -\tau$ contributes at most that much, the number of weak pairs is bounded), `retained_pairs_card`, `incident_pairs_card`, and `vertex_deletion_energy_lower_bound`.

### 3. Rigidity, coercivity and the assembly of global optimality (`GeneralRigidityUniqueness.lean`, 33 theorems)

- **Distance–Gram identities.** `gram_from_squared_distances` (centred Gram matrix recovered from the squared-distance matrix), `gram_frob_le_half_dist_sq`, `gram_diff_eq_sym_product`.
- **Procrustes alignment.** `orthogonal_group_isCompact`, `exists_orthogonal_procrustes` (a maximizer of the Procrustes score exists), `procrustes_cross_posSemidef`, `procrustes_orthogonal_to_rigid_motions`, `procrustes_gram_bound`, `procrustes_displacement_le_gram_error`.
- **Quantitative rigidity.** `projector_frobenius_contraction`, `sym_product_frobenius_lower`, `procrustes_configuration_gram_lower`, `procrustes_cross_gram_square_lower`, `procrustes_cross_gram_lower`, `procrustes_midpoint_gram_lower`, `procrustes_displacement_bound`: a positive definiteness gap in the cross-Gram matrix forces a bounded displacement, which is what makes the next slice's slice radius $R$ meaningful.
- **Gluing.** `procrustes_glue_of_gram_bound`, `procrustes_glue_of_distance_bound`, `congruent_collisionFree`, `gram_center`, `centered_center`, `pairEnergy_symmetryInvariant`: any competitor within the rigidity radius of the candidate, with no larger energy, is congruent to it.
- **Second-order coercivity.** `taylor_second_order_integral_remainder`, `taylor_second_order_integral_coercivity` (an exact integral remainder along the rigid slice), `gershgorin_lower_bound`, `gershgorin_posDef`, `sliced_hessian_integral_coercivity`, and `sliced_hessian_strict_minimum`. The latter is the heart of strict local minimality: a `SlicedHessianCertificate` — symmetric integrated Hessian, positive Gershgorin margins, slice-basis spanning, and per-slice quadratic lower bounds along the path — plus stationarity gives $E(Y) < E(Y + D)$ for every nonzero rigid-slice displacement $D$ within radius $R$.
- **Assembly.** `isOpen_collisionFree`, `global_minimizer_stationary`, `congruent_globalMinimizer`, and the two capstones `global_optimality_and_uniqueness_assembly` and `global_optimality_and_uniqueness_of_stationary_gluing`. Given the certificate, stationarity, collision-freeness of the candidate, symmetry invariance, a sublevel cap $U$, a partition of the sublevel set by weak-graph class, exclusion of every non-candidate class, and the gluing property, both conclude
  $$\text{GlobalMinimizer } E\ Y \;\wedge\; \big(\forall X,\ \text{GlobalMinimizer } E\ X \leftrightarrow \text{congruent } X\ Y\big).$$

### 4. Morse clusters: the tetrahedron and the D$_{2d}$/C$_s$ transition (`MorseSeparationAndTransition.lean`, 23 theorems)

- **Pair-potential analysis at range $\rho$.** `morsePair_ge_neg_one`, `morsePair_eq_neg_one_iff`, `morsePair_strictAntiOn`, `morsePair_strictMonoOn`, `morseU_sq_hasDerivAt`, `morseU_sq_second_deriv`, `morseU_sq_second_deriv_pos` (strict convexity in the squared variable: for $\rho > 0$ the function $q \mapsto e^{\rho(1 - \sqrt{q})}$ has positive second derivative at every $q > 0$), `morseU_sq_strictConvexOn` (the same function is strictly convex on $(0, \infty)$). Note that the convex function is $q \mapsto e^{\rho(1-\sqrt{q})}$ itself, not its square $U_\rho^2$.
- **Certified exponential bounds.** `exp_taylor_lower_bound` and `exp_taylor_upper_bound`: rigorous rational sandwich bounds for $e^y$ on $[0, 1/2]$, used to certify the $N = 8$ witness energies exactly.
- **Exact three-dimensional four-particle minimum.** `morse4_global_min_and_unique`: for every $\rho > 0$ and every `X : Config 3 4`, $E^{\mathrm M}_4(X) \ge -6$, with equality iff every pairwise distance equals $1$; attained by `morse4Tetrahedron`, the regular tetrahedron with edge $1$ (`morse4_tetrahedron_attains`).
- **Sublevel and stationarity machinery.** `morse_sublevel_star_budget_rmin` (the Morse analogue of the star budget), `morse_stationary_virial_zero`, `morse_stationary_axial_force_balance`.
- **The $N = 8$ D$_{2d}$ versus C$_s$ competition.** `morse8_witnesses_collisionFree` (both eight-particle rational witnesses are collision-free), `morse8_rho3_D2d_upper_bound` ($E^{\mathrm M}_8(\mathrm{D}_{2d}) < -22.0428$ at $\rho = 3$), `morse8_rho6_Cs_upper_bound` ($E^{\mathrm M}_8(\mathrm{C}_s) < -19.3273$ at $\rho = 6$), `morse8_rho3_D2d_lt_Cs` and `morse8_rho6_Cs_lt_D2d` (the ordering reverses between the two range parameters), `exists_morse8_energy_crossover` (continuity in $\rho$ gives a crossing $\rho \in (3, 6)$), `morse8_D2d_not_equiv_Cs` (the two classes are genuinely non-congruent, via the diameter certificate $3.8 < \lVert x_2 - x_7\rVert^2$ versus an all-pairs bound of $2.8$), and `morse8_structural_phase_transition` (if every global minimizer at $\rho = 3$ lies within squared-distance tolerance $\varepsilon < 1/2$ of `Y_D2d_3` up to relabeling, and likewise at $\rho = 6$ for `Y_Cs_6`, then the two global-minimizer classes are disjoint).

### 5. Unconditional three-dimensional Morse $M_8(3.0)$ global optimality and uniqueness (`Morse8Lean/`, 9,280 modules)

Under [`studies/morse8-global-optimality/workspaces/Morse8Lean/`](../../../studies/morse8-global-optimality/workspaces/Morse8Lean/) (83 hand-written core Lean files, generator scripts driven by [`Morse8Lean/verify.py`](../../../studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py), 388 per-graph JSON summaries, and kernel audit logs archived in git; together with the 3 shared base modules and 9,194 generated census, separation, and certificate modules regenerated from the external `morse3d` archive via `verify.py --archives ... --clusters ...`), the kernel audit log records the complete, zero-hypothesis, fully in-kernel global optimality and uniqueness theorem for the untruncated three-dimensional eight-particle Morse cluster at $\rho = 3$ (the proof body is in the unarchived 9,194 generated modules, so this result cannot be reproduced from this checkout alone):

```lean
Morse8.unique_unconditional :
  GeneralRigidityUniqueness.GlobalMinimizer Morse8.E Morse8.criticalPoint ∧
    ∀ (X : GeneralRigidityUniqueness.Points 3 8),
      GeneralRigidityUniqueness.GlobalMinimizer Morse8.E X ↔
        GeneralRigidityUniqueness.congruent X Morse8.criticalPoint
```

- **Attainment, exact $\mathrm{D}_{2d}$ critical point, and upper witness (`Attainment.lean`, `Orbit.lean`, `Contraction.lean`, `Critical.lean`, `Symmetry.lean`, `Witness.lean`).** Coordinate-gap compression (`compress_axis`, `compact_cluster`) proves unconditional attainment on $[0,n]^{3n}$ without inductive bounds (`attained`, `collision_free`). A Banach contraction in the 4-parameter $\mathrm{D}_{2d}$ orbit model on radius $10^{-22}$ constructs `Morse8.criticalPoint` (`critical_free`, `critical_stationary`, `critical_centered`, `critical_gram` with $\lambda_0 = 5205831/4194304$) and certifies its exact $\mathrm{D}_{2d}$ generators (`critical_symmetry`, `generator_relations`). A rational witness certifies $E_8 < -2204290079/10^8 = -22.04290079$ (`archived_upper`), capping weak pairs ($V_3 \ge -3/10$) at $\le 8$ (`weak_budget`).
- **Seven-point floor and virtual-particle virial separation (`RankFive.lean`, `Diameter.lean`, `Seven*.lean`, `Virtual.lean`, `SeparationTails.lean`, `Strong.lean`).** Complete kernel closure of all **40/40** seven-point weak-pair graphs proves `Morse8.seven_floor` ($E_7 \ge -4388240251/250000000 = -17.552961004$). Combining `seven_floor` with a contracted virtual particle, virial/axial force-balance identities, analytic tails, and 4,510 verified interval cells upgrades minimum separation to $r_{\min} \ge 3987/5000 = 0.7974$ (`separation_of_seven`, `Separated`).
- **Exhaustive 436-graph census, projected-force quadratic certificates, and orbit reuse (`Census.lean`, `Stress.lean`, `GramRoots.lean`, `FineRoots.lean`, `ProjectedForm.lean`, `PackedGram.lean`, `SharedCurve.lean`, `OrbitCells.lean`, `OrbitReuse.lean`).** Single-edge extension verification (4,695 packed transitions) certifies all **436** unlabelled weak-pair graphs on 8 vertices with $\le 8$ edges (`census_complete`). All **435** non-candidate graphs are excluded pairwise-disjointly ($255$ rank-one integral PSD multipliers + $73$ Gram-stress roots + $14$ rank-$3$ moment deletions + $3$ fine-curve envelopes + $33$ root projected-force quadratic certificates + $1$ cell replay `8752` + $46$ orbit-split quadratic-certificate trees + $10$ degree-$\ge 4$ vertex deletions using `seven_floor`). Across all $47$ octamer and $11$ septet orbit groups, the kernel checks **56,426** packed-$56$-bit Gram quadratic certificates ($55{,}908$ of size $57\times 57$ for $N=8$ and $518$ of size $43\times 43$ for $N=7$), **54,737** automorphism symmetry reuses, and **22,708,663** marginal intervals.
- **Candidate $G_{390}$ localization, Procrustes gluing, and 32-slice Hessian strictness (`LocalizedBox.lean`, `Gauge.lean`, `Rigidity.lean`, `SliceBounds.lean`, `FactorStart.lean`, `FactorEnd.lean`, `Local.lean`, `Assembly.lean`).** Candidate graph $G_{390} \cong C_4 \sqcup 4K_1$ ($|\mathrm{Aut}|=192$) closes in 741 terminals (718 quadratic certificates + 22 symmetry reuses + 1 `LocalizedBox` terminal with certified `boxError` $\approx 0.002124 < 0.004106$), glues via `procrustes_glue_of_distance_bound` into the 18-dimensional rigid slice of radius $R = 15/512$, and is closed by a 32-slice integrated Hessian certificate (`local_certificate`, integrated scalar $91167/1024000 \approx 0.089030 > 0$).
- **Audit & companion manuscript.** Complete kernel build and two independent identical-digest audit replays (9,280 modules, 2,253,101 declarations, 336,127 exported theorems, 2,300,620 transitive dependencies of `Morse8.unique_unconditional`, strictly `[propext, Classical.choice, Quot.sound]`, zero forbidden constructs, zero warnings) are logged in [`phase15_kernel.log`](../../../studies/morse8-global-optimality/evidence/logs/phase15_kernel.log) and [`phase15_octamer_counts.tsv`](../../../studies/morse8-global-optimality/evidence/logs/phase15_octamer_counts.tsv). Full mathematical exposition: [`papers/morse8-global-optimality-arxiv/main.pdf`](../../../studies/morse8-global-optimality/paper/main.pdf) ([中文解读](../../../studies/morse8-global-optimality/README.zh-CN.md)).

### 6. Unconditional planar $\mathrm{LJ}_{4}$–$\mathrm{LJ}_{7}$ kernel proof (`LJ4Complete`, `LJ5Unique`, `LJ6Complete`, `LJ7Complete`)

The planar untruncated $\mathrm{LJ}_{4}$–$\mathrm{LJ}_{7}$ global optimality and uniqueness results are proved **unconditionally in the Lean 4.36.0 kernel**. The import closure of the four top-level modules `LJ4Complete`, `LJ5Unique`, `LJ6Complete` and `LJ7Complete` contains **584 modules** and **125,116 lines** (Mathlib excluded). The eight top-level theorems have no hypotheses beyond their statements and depend only on `[propext, Classical.choice, Quot.sound]`; there are no `sorry` or `native_decide` calls and no external solver or replay in the trusted base:

| $N$ | `ljN_global_minimizer_exists` | `ljN_global_minimizer_unique` | Weak-graph classes / after deletion | Lean exclusions | Candidate mask |
|---:|---|---|---:|---:|---:|
| 4 | `MorseAnd2DLJ.lj4_global_minimizer_exists` (`LJ4Complete`) | `MorseAnd2DLJ.lj4_global_minimizer_unique` (`LJ4Complete`) | 2 / 2 | 1 | pairs $\{(0,1)\}$ |
| 5 | `MorseAnd2DLJ.lj5_global_minimizer_exists` (`LJ5Complete.Attainment`) | `MorseAnd2DLJ.lj5_global_minimizer_unique` (`LJ5Unique`) | 8 / 7 | 6 | 21 |
| 6 | `MorseAnd2DLJ.lj6_global_minimizer_exists` (`LJ6Complete.Attainment`) | `MorseAnd2DLJ.lj6_global_minimizer_unique` (`LJ6Complete`) | 54 / 42 | 41 | 685 |
| 7 | `MorseAnd2DLJ.lj7_global_minimizer_exists` (`LJ7Complete.Attainment`) | `MorseAnd2DLJ.lj7_global_minimizer_unique` (`LJ7Complete`) | 374 / 143 | 142 | 43,868 |

- **Kernel-checked energy bounds.** For every collision-free configuration: $E_4 \ge -5073420859/10^9$, $E_5 \ge -1435604751/(2\cdot10^8)$, $E_6 \ge -187165487/(2\cdot10^7)$, and $E_7 \ge -149827467/11952857$ (`lj7_energy_lower_bound`). The $N=7$ lower bound is exact and is attained by the centered regular hexagon `Seven.hexagon` (`lj7_hexagon_energy`, `lj7_hexagon_global_minimizer`). The corresponding witness ceilings are $U_4=-101468417169/(2\cdot10^{10})$, $U_5=-717802375449/10^{11}$, $U_6=-935827434899/10^{11}$ and $U_7=-1253486651767/10^{11}$.
- **Kernel-checked exclusions and geometry.** All 190 non-candidate weak graphs are excluded inside the kernel: 171 exclusions state the archived branch-and-bound trees as Lean literals and re-check every row they use with Lean interval arithmetic, while 19 are direct inequalities using no archive data. The four localizations, attainment, rigidity uniqueness and final assemblies are also kernel-checked. For $N = 7$, `lj7_global_minimizer_shape` proves every global minimizer is congruent to the centered regular hexagon `Seven.reference`; the rigid-slice dimension is stated as a Lean theorem only for $N = 7$ (`Seven.slice_dimension`, dimension $11$).
- **Independent public archive.** The 198 exact-rational replay certificates are publicly archived at Zenodo DOI [`10.5281/zenodo.25580806`](https://doi.org/10.5281/zenodo.25580806) (`lj2d_certificates_v1.tar.gz`, 215 files, 40,963,937 B; SHA-256 `7cd5e61626ab40ca848be9c693b0005a4722b25c5e2f00c24ef79e19eb101839`), with `198/198` matched and `0` failures in the recorded solver-free replay. They are an independent cross-check and record of certificate generation, not part of the main theorems' trust base.

---

## Directory Layout

| Path | Contents | Registered Declarations |
|---|---|---:|
| [`GeneralSoundnessKernel.lean`](GeneralSoundnessKernel.lean) | Distance/tensor algebra, centred Gram calculus, rank-$d$ moment inequalities, Shor lift positivity, LP/SDP dual and Farkas certificate soundness, energy and graph budgets | 31 |
| [`GeneralRigidityUniqueness.lean`](GeneralRigidityUniqueness.lean) | Procrustes alignment, quantitative rigidity and gluing, sliced-Hessian coercivity, global minimality and uniqueness assembly | 33 |
| [`LJ2DSeparationAndWitness.lean`](LJ2DSeparationAndWitness.lean) | Planar Lennard–Jones pair analysis, exact $N = 3$ minimum, certified witnesses for $N = 4, \dots, 8$, star budgets, stationary conditions | 19 |
| [`MorseSeparationAndTransition.lean`](MorseSeparationAndTransition.lean) | Morse pair analysis, exact $N = 4$ tetrahedron minimum, $N = 8$ D$_{2d}$/C$_s$ witnesses, crossover and phase transition | 23 |
| [`Main.lean`](Main.lean) | Entry module importing the three foundation modules and `MorseSeparationAndTransition` (not the per-$N$ complete modules below) | — |
| [`LJ4Complete.lean`](LJ4Complete.lean), [`LJ4Complete/`](LJ4Complete/) | Unconditional planar $\mathrm{LJ}_4$ proof: `lj4_global_minimizer_exists`, `lj4_global_minimizer_unique`, localization and rigidity | — |
| [`LJ5Complete.lean`](LJ5Complete.lean), [`LJ5Unique.lean`](LJ5Unique.lean), [`LJ5Complete/`](LJ5Complete/) | Unconditional planar $\mathrm{LJ}_5$ proof: `lj5_global_minimizer_exists`, `lj5_global_minimizer_unique`, exclusions and localization | — |
| [`LJ6Complete.lean`](LJ6Complete.lean), [`LJ6Complete/`](LJ6Complete/) | Unconditional planar $\mathrm{LJ}_6$ proof: `lj6_global_minimizer_exists`, `lj6_global_minimizer_unique`, exclusions and localization | — |
| [`LJ7Complete.lean`](LJ7Complete.lean), [`LJ7Complete/`](LJ7Complete/) | Unconditional planar $\mathrm{LJ}_7$ proof: `lj7_global_minimizer_exists`, `lj7_global_minimizer_unique`, exact hexagon energy and rigidity uniqueness | — |
| [`studies/morse8-global-optimality/workspaces/Morse8Lean/`](../../../studies/morse8-global-optimality/workspaces/Morse8Lean/) | Unconditional Lean 4.36.0 $M_8(3.0)$ proof suite: 83 core `.lean` modules, `verify.py` generators, 388 JSON summaries, and `phase15_kernel.log` / `phase15_octamer_counts.tsv` (full 9,280-module build requires external `morse3d` archive) | — |
| [`m8_engine/`](../../../studies/morse8-global-optimality/evidence/m8_engine/) | Supporting numerical certificate discovery engine (separation, census, SDP, branch-and-bound) | — |
| [`certificates/manifest.json`](../../../studies/morse8-global-optimality/evidence/certificates/manifest.json) | SHA-256 digests of the 198 certificate bodies archived publicly at Zenodo DOI `10.5281/zenodo.25580806` (N4: 3, N5: 8, N6: 43, N7: 144) | — |
| [`certificates/master_lj2d_4_7_report.json`](../../../studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json) | Replay summary for the independent certificate set: per-$N$ proved energy windows, gap/exclusion counts, rigidity radius, row-family audit | — |
| **Total (registered)** | | **106** |

The planar $\mathrm{LJ}_{4}$–$\mathrm{LJ}_{7}$ import closure (`LJ4Complete`, `LJ5Unique`, `LJ6Complete`, `LJ7Complete`) is **584 modules / 125,116 lines** and is separate from the 106 registered declarations; its eight top-level theorems are listed in Section 6.

> **Note on `Morse8Lean/` audit scale & archive boundary:** The `Total = 106` count above covers declarations registered in `formalization.yaml` for the four shared modules. Separately, the standalone `Morse8Lean/` audit logged in [`phase15_kernel.log`](../../../studies/morse8-global-optimality/evidence/logs/phase15_kernel.log) compiled and audited **9,280** modules (**2,253,101** declarations, **336,127** exported theorems) under `[propext, Classical.choice, Quot.sound]`; this git repository archives the 83 hand-written core `.lean` files, generator scripts, 388 JSON summaries, and audit logs, whereas the 9,194 generated shard modules and external `morse3d` `*.json.gz` archives are omitted for size (`verify.py --archives ... --clusters ...` is required to regenerate all 9,280 modules from scratch).

---

## Reproduction & Verification

From the root of the `FormalChem` repository (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans available via `lake exe cache get`):

```bash
# Build the registered core suite and every module it imports
lake build Conjectures.MorseAnd2DLJ.Main

# Build the unconditional planar LJ4-LJ7 top-level modules (584-module closure)
lake build Conjectures.MorseAnd2DLJ.LJ4Complete \
  Conjectures.MorseAnd2DLJ.LJ5Unique \
  Conjectures.MorseAnd2DLJ.LJ6Complete \
  Conjectures.MorseAnd2DLJ.LJ7Complete

# Audit every registered declaration of this entry against the standard axiom profile
python3 -B - <<'PY'
import subprocess, yaml
entries = yaml.safe_load(open("formalization.yaml"))["entries"]
entry = next(e for e in entries if e["id"] == "Conjecture-2DLJ5to7-GlobalOptimality")
for group in entry["verified_declarations"]:
    subprocess.run(["bash", "scripts/verify_axioms.sh", "--profile", "standard_only",
                    group["module"], *group["declarations"]], check=True)
PY

# Audit the eight unconditional planar LJ4-LJ7 top-level theorems
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ4Complete \
  MorseAnd2DLJ.lj4_global_minimizer_exists \
  MorseAnd2DLJ.lj4_global_minimizer_unique
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ5Complete.Attainment \
  MorseAnd2DLJ.lj5_global_minimizer_exists
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ5Unique \
  MorseAnd2DLJ.lj5_global_minimizer_unique
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ6Complete.Attainment \
  MorseAnd2DLJ.lj6_global_minimizer_exists
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ6Complete \
  MorseAnd2DLJ.lj6_global_minimizer_unique
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ7Complete.Attainment \
  MorseAnd2DLJ.lj7_global_minimizer_exists
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ7Complete \
  MorseAnd2DLJ.lj7_global_minimizer_unique
```

`lake build Conjectures.MorseAnd2DLJ.Main` covers the 106 registered declarations but not the planar $\mathrm{LJ}_{4}$–$\mathrm{LJ}_{7}$ complete modules; build the four top-level modules explicitly as above. `scripts/verify_axioms.sh` also checks the defining module of every declaration, so a name that has been moved or an entry that points at the wrong module fails loudly rather than silently. For a single registered module the invocation is, for example,

```bash
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness \
  LJ2DSeparationAndWitness.lj2d_3_global_min_and_unique \
  LJ2DSeparationAndWitness.lj2d_3_equilateral_witness
```

Four checks are in scope.

1. **Kernel verification of the 106 registered theorems** — the `lake build Conjectures.MorseAnd2DLJ.Main` and `scripts/verify_axioms.sh` invocations above. Self-contained: everything needed is in the tree.
2. **Kernel verification of the eight unconditional planar $\mathrm{LJ}_{4}$–$\mathrm{LJ}_{7}$ theorems** — the four top-level modules and their 584-module import closure, built and audited with the commands above. Self-contained: everything needed is in the tree; no external solver or archive is used.
3. **Independent certificate-archive verification (public).** The 198 certificate bodies are publicly archived at Zenodo DOI [`10.5281/zenodo.25580806`](https://doi.org/10.5281/zenodo.25580806) in `lj2d_certificates_v1.tar.gz` (215 files, 40,963,937 B; SHA-256 `7cd5e61626ab40ca848be9c693b0005a4722b25c5e2f00c24ef79e19eb101839`). Download it, verify `SHA256SUMS.txt`, and run the solver-free replay with Python 3.12 (no third-party packages):

   ```bash
   sha256sum lj2d_certificates_v1.tar.gz
   tar -xzf lj2d_certificates_v1.tar.gz
   cd lj2d_certificates_v1
   sha256sum -c SHA256SUMS.txt
   python3.12 -B -S -m Conjectures.MorseAnd2DLJ.m8_engine.lj2d.verify_lj2d_4_7 \
     --through 4 --workers 1
   python3.12 -B -S -m Conjectures.MorseAnd2DLJ.m8_engine.lj2d.verify_lj2d_4_7 \
     --workers 4
   ```

   The first replay stops after $N = 4$; the second replays $N = 4$–$7$ and took 443.15 s with four workers in the recorded run (`198/198` matched, `0` failures). The replay script is also in this repository at [`studies/morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py`](../../../studies/morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py). The certificate digests are also pinned in [`certificates/manifest.json`](../../../studies/morse8-global-optimality/evidence/certificates/manifest.json). This archive is an independent cross-check, not part of the main theorems' trusted base.
4. **Full 9,280-module regeneration of `Morse8Lean/`** — this git repository contains the 83 hand-written core `.lean` files, generator scripts (`verify.py`), 388 per-graph JSON summaries, and full kernel audit logs (`phase15_kernel.log`, `phase15_octamer_counts.tsv`), but omits the 9,194 generated shard modules and external `morse3d` `*.json.gz` archives for size. Independent regeneration of all 9,280 modules requires supplying the external `morse3d` certificate archive to `verify.py --archives ... --clusters ...`.

The author's replay report [`certificates/master_lj2d_4_7_report.json`](../../../studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json) records `status: verified`, `total_failures: 0`, `sha256_manifest_count: 198`, `open_leaves: 0` at every $N \in \{4,5,6,7\}$ and `uniqueness_proved: true` at every $N$, with a minimum-separation radius of $2237/2500$ and a rigidity radius $R_{\max} = 1/32$. Those figures describe the independent archive replay; they are not kernel-checked claims and are not needed for the kernel theorems.

---

## References

- J. E. Lennard-Jones, *On the determination of molecular fields. II. From the equation of state of a gas*, Proc. Roy. Soc. Lond. A **106** (1924), 463–477.
- P. M. Morse, *Diatomic molecules according to the wave mechanics. II. Vibrational levels*, Phys. Rev. **34** (1929), 57–64.
- M. R. Hoare and P. Pal, *Physical cluster mechanics: statics and energy surfaces for monatomic systems*, Adv. Phys. **20** (1971), 161–196.
- D. J. Wales and J. P. K. Doye, *Global optimization by basin-hopping and the lowest energy structures of Lennard-Jones clusters containing up to 110 atoms*, J. Phys. Chem. A **101** (1997), 5111–5116.
- S. Luo, *How to arrange four points in the plane*, [arXiv:2611.16990](https://arxiv.org/abs/2611.16990).

## Attribution

Contributors: `Gemini, Claude, GPT, Keqin Hu` (Oasis Era; human academic responsibility: `Keqin Hu`).

## License

Released under the [Apache-2.0](../../../LICENSE) license as part of `FormalChem`.
