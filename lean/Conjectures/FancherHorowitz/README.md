# Fancher–Horowitz Nonequilibrium Response Conjectures: Sharp Thresholds, Refutations, and a \(Q_3\) Erratum

This directory contains a complete, kernel-verified Lean 4 formalization suite (`Conjecture-FancherHorowitz-TUR`, domain `StatisticalMechanics`, status `proved`) analysing the nonequilibrium response conjectures of Fancher and Horowitz (arXiv:2607.12096v1). The suite proves that the uncentered rate-only formulation and the centered perturbation-independent formulation of their Eq. (6) are strictly equivalent, establishes exact state-count and graph-minor thresholds separating the graphs on which those conjectures hold from the graphs on which they fail, constructs the minimal positive-rate counterexamples, proves that fixed-\((W,d)\) Conjecture C is equivalent to the Eq. (8) covariance bound holding for every observable \(Q\), proves that bound unconditionally on the binary-cut families listed in item 6 below, and corrects the source paper's \(3\)-cube minimal-sensitivity statement. Conjecture C itself remains open for general networks with \(N \ge 5\); what is proved for all state counts is the equivalence and the listed cut families, not the conjecture.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **39 Lean 4 source files (21,315 lines, 318 source-level public theorems)** compiling with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and the **`standard_only`** axiom profile (`{propext, Classical.choice, Quot.sound}`):
> - **Base suite:** **24 files** (23 library modules plus `Main.lean`, 20,052 lines, **224 public theorems** and 775 private helper lemmas in the audited inventory, of which **63 core theorems** are registered in [`formalization.yaml`](../../../registry/formalization.yaml)).
> - **Fixed-$(W,d)$ and SI-1 extension ([`FixedWDAndSI1.lean`](FixedWDAndSI1.lean) + [`FixedWDAndSI1/`](FixedWDAndSI1/)):** **15 root-buildable files** (barrel entry, 13 library/certificate modules, and [`FixedWDAndSI1/Audit.lean`](FixedWDAndSI1/Audit.lean); 1,263 lines, **94 source-level public theorems**, 17 private helper theorems, 59 public definitions/abbreviations; live `Lean.collectAxioms` sweep confirms `nonstandard=0`).

---

## Setting and Notation

For a finite state type `Fin N`, a loopless relation `G : Fin N → Fin N → Prop` (a parallel-channel `MultiDigraph` in the multigraph modules), real weights `W`, and real logarithmic sensitivities `d_e`, [`Defs.lean`](Defs.lean) defines:

- a rooted in-arborescence `RootedTree G r` as a parent map with `parent r = r`, `G v (parent v)` for `v ≠ r`, and `(parent^[N]) v = r`;
- a tree family `TreeFamily G := ∀ r, RootedTree G r`, its edge multiset `edgeMultiset`, and uniqueness `IsUniquelyConstructable`;
- the tree sum `treeSum W r`, steady state `steadyState W r`, edge marginals `P_mat W r e`, factor vector `G_factor d σ r`, response vector `F_vec W d r`, and centered log-response `logResponse W d r`;
- the three conjecture predicates `ConjectureA`, `ConjectureB`, and `ConjectureC` (`C'` is the uncentered fixed-\((W,d)\) variant proved alongside it).

All of these are explicit finite sums over `Fintype` instances, so every statement below is a statement about those finite sums, not about an analytic derivative; see [Honest Scope and Trust Boundary](#honest-scope-and-trust-boundary).

---

## Formally Proved Results

1. **Equivalence of the uncentered and centered rate-only conjectures** (`GeneralTheorems.lean`, `MultigraphLifting.lean`)
   - On every finite loopless directed graph and every parallel-channel multigraph, with `∀ r, 0 < treeSum W r`, the two formulations coincide: `ConjectureA G W ↔ ConjectureB G W` (`FancherHorowitz.conjectureA_iff_conjectureB`) and `MultiConjectureA M W ↔ MultiConjectureB M W` (`FancherHorowitz.multiConjectureA_iff_multiConjectureB`).
   - The feasible weight polytopes agree, so Eq. (6) of the source paper is insensitive to whether it is stated in uncentered or steady-state-centered form.

2. **Sharp state-count threshold: \(N \le 4\) versus \(N \ge 5\)** (`N3Complete.lean`, `N4Complete.lean`, `RefutationAB_N5.lean`, `RefutationCompleteGraphs.lean`, `MultigraphLifting.lean`)
   - Every loopless, strongly connected, positively weighted digraph on \(N\) states satisfies Conjectures A and B if and only if \(N \le 4\) (`FancherHorowitz.sharp_dimension_threshold_AB`), with the complete \(N \le 3\) and \(N \le 4\) proofs (`FancherHorowitz.conjectures_four_state_of_strongly_connected`, `FancherHorowitz.conjectureADom_K4`) and the multigraph counterpart `FancherHorowitz.multiConjectures_at_most_four_states`.
   - For every \(N \ge 5\), the complete bidirected graph \(K_N\) admits strictly positive rates refuting both A and B (`FancherHorowitz.not_conjectureB_completeGraph_all_ge_five`). The minimal witness is the explicit \(5\)-state, \(8\)-arc digraph `G_n5` with exact rates in \(\{1,2\}^8\) and normalized separation gap \(13/7125\) (`FancherHorowitz.not_conjectureA_G_n5`, `FancherHorowitz.not_conjectureB_G_n5`, `FancherHorowitz.L_n5_separation_gap`).
   - An independent \(6\)-state, \(11\)-arc counterexample `G_ce` is formalized in [`RefutationAB.lean`](RefutationAB.lean) as a second, unrelated witness.

3. **Sharp graph-minor threshold: \(K_4\)-minor-free versus \(K_4\)-minor** (`TreewidthTwoComplete.lean`)
   - Every loopless, strongly connected, positively weighted directed multigraph of arbitrary size whose underlying undirected graph is \(K_4\)-minor-free (treewidth \(\le 2\), series-parallel) satisfies Conjectures A and B (`FancherHorowitz.sharp_minor_threshold_AB`, `FancherHorowitz.multiConjectures_noK4Minor`, `FancherHorowitz.conjectureADom_noK4Minor`, `FancherHorowitz.balancedFlux_conjectureADom_noK4Minor`, `FancherHorowitz.P_mat_balFlux`).
   - The proof formalizes Dirac's (1952) low-degree theorem (`FancherHorowitz.noK4Minor_exists_deg_le_two`), closure of \(K_4\)-minor-freeness under subgraphs (`noK4Minor_of_subgraph`) and connected-fiber contractions (`noK4Minor_of_contract`), and an all-\(N\) induction alternating symmetric-pair contraction with degree-\(2\) vertex suppression.
   - The complementary direction exhibits a \(5\)-vertex graph with a \(K_4\) minor that refutes A and B at positive rates (`FancherHorowitz.G_n5_hasK4Minor`), so the \(K_4\)-minor boundary is attained on both sides.

4. **Strict logical separation \(\mathrm{A} \iff \mathrm{B} \subsetneq \mathrm{C}' \implies \mathrm{C}\)** (`StrictSeparationN5.lean`)
   - On `G_n5`, Conjectures A and B fail for explicit positive rates, while the fixed-\((W,d)\) uncentered Conjecture \(\mathrm{C}'\) and the centered Conjecture C hold identically for all positive rates and all \(d \in \mathbb{R}^8\) (`FancherHorowitz.strict_separation_AB_vs_C`, `FancherHorowitz.conjectureC_prime_G_n5`, `FancherHorowitz.conjectureC_G_n5`).

5. **Adjoint trilinear collapse, strict accretivity, and complete Eq. (8) duality** (`BinaryCutConjectureC.lean`, `OneSidedBinaryCutC.lean`, `AdjointDualityC.lean`)
   - Determinant-free all-\(N\) Kirchhoff stationarity (`FancherHorowitz.kirchhoff_stationary_all_N`), the adjoint edge identity (`FancherHorowitz.adjoint_edge_identity_all_N`), and the trilinear collapse `(uᵀ P(q))_{a→b} = q_{a→b}(v_b − v_a)` (`FancherHorowitz.adjoint_trilinear_identity_all_N`, multigraph form `FancherHorowitz.multi_adjoint_trilinear_gap_all_N`).
   - Strict accretivity of the balanced Laplacian (`FancherHorowitz.balLaplacian_strictly_accretive`), surjectivity onto the zero-sum hyperplane (`FancherHorowitz.adjObs_surjective_zeroSum`), and the Hahn–Banach equivalence of Conjecture C, universal adjoint-observable bounds, and the Eq. (8) covariance bound (`FancherHorowitz.conjectureC_iff_forall_adjObs_bound`, `FancherHorowitz.conjectureC_iff_forall_eq8`, `FancherHorowitz.globalW_potential_implies_adjObs_bound`).

6. **Unconditional all-\(N\) binary-cut Conjecture C and Eq. (8) hierarchy** (`BinaryCutConjectureC.lean`, `OneSidedBinaryCutC.lean`, `BipartiteCutC.lean`)
   - Two-sided strongly connected cuts (`FancherHorowitz.binaryCut_conjectureC_all_N`), one-sided and singleton cuts (`FancherHorowitz.oneSidedBinaryCut_conjectureC_all_N`, `FancherHorowitz.singletonCut_conjectureC_all_N`, multigraph form `FancherHorowitz.multi_oneSidedBinaryCut_conjectureC_all_N`) with the matching Eq. (8) statement (`FancherHorowitz.oneSidedBinaryCut_eq8_all_N`).
   - All pure bipartite cuts with \(\min(|L|,|R|) = 2\) (`FancherHorowitz.bipartite_minSideTwo_conjectureC_all_N`, `FancherHorowitz.multi_bipartite_minSideTwo_conjectureC_all_N`, `FancherHorowitz.bipartite_minSideTwo_eq8_all_N`), all Voronoi-strongly-connected bipartite cuts (`FancherHorowitz.bipartite_voronoiSC_conjectureC_all_N`), and all two-component cuts on bidirected graphs (`FancherHorowitz.bidirected_twoComponent_binaryCut_all_N`, `FancherHorowitz.bidirected_allCuts_N_le_five`).
   - A companion obstruction shows that edge-wise Global Cut Separation (GCS) provably fails on \(K_{2,2}\): every one of the \(256\) tree families violates the separation inequality for the listed sensitivities (`FancherHorowitz.not_gcs_K22_all_families`). This refutes GCS itself, not an equal-scale incoming-potential certificate; the equal-scale potentials are refuted separately, and only in the \(\min(|L|,|R|) \ge 3\) campaign, not here.

7. **Positive infinite families** (`BidirectedCycles.lean`, `CactusClosure.lean`, `DetailedBalance.lean`, `SingleBranching.lean`, `GeneralizedTheta.lean`, `ThetaK23Complete.lean`, `SubgraphClosure.lean`)
   - Bidirected cycles \(C_N\) for all \(N \ge 3\): the exact characterization \(\mathcal{U}(C_N) = \mathcal{D}(C_N)\) (`FancherHorowitz.isUniquelyConstructable_bidirCycle_iff`) and the conditioned-Bernoulli proof of the dominant-family and rate-only conjectures (`FancherHorowitz.conjectureADom_bidirCycle`, `FancherHorowitz.conjectureA_bidirCycle`, `FancherHorowitz.multiConjectures_bidirCycle_all_multigraphs`).
   - Cut-vertex wedge gluing and spanning-subgraph closure (`FancherHorowitz.conjectureADom_wedge`, `FancherHorowitz.conjectureA_of_spanning_supergraph`, `FancherHorowitz.conjectures_cactus_spanning_subgraph`), arbitrary-size detailed balance (`FancherHorowitz.conjectureADom_detailedBalance`), single-branching and bicyclic multigraphs via a rational Plackett–Luce argument (`FancherHorowitz.pl_first_hit_prob`, `FancherHorowitz.conjectureADom_singleBranching`, `FancherHorowitz.multiConjectures_singleBranching_all_multigraphs`, `FancherHorowitz.multiConjectures_bicyclic`), generalized Theta graphs \(\Theta(a_1,\dots,a_k)\) and all \(K_{2,k}\) (`FancherHorowitz.conjectureADom_generalizedTheta`, `FancherHorowitz.conjectures_K2k`, `FancherHorowitz.multiConjectures_K2k_all_multigraphs`), and unit-integer balanced-flux certificates for \(K_{2,3}\) and \(\Theta(1,2,3)\) (`FancherHorowitz.conjectureADom_K23`, `FancherHorowitz.conjectureADom_Theta123`).

8. **Erratum on the \(Q_3\) minimal sensitivity: \(1/4\), not \(3/4\)** (`Q3Erratum.lean`, `Q3ErratumLimit.lean`)
   - For the bidirected \(3\)-cube \(Q_3\) in the two-state limit \(\pi_{000} = \pi_{111} = 1/2\), the Gray-code \(8\)-cycle family is dominant and uniquely constructable, with \(G_{000} = 3\), \(G_{111} = 4\), and observable covariance at most \(1/4\): `FancherHorowitz.q3_erratum_refutation` disproves the source paper's claim that no uniquely constructable family pushes the minimum below \(3/4\).
   - Strictly positive finite rates arbitrarily approximate \(1/4\) (`|obsResponse - 1/4| < δ`) in the physical two-state limit, refuting the original \(3/4\) lower bound (`FancherHorowitz.q3_finite_rate_sensitivity_approx_quarter`, `FancherHorowitz.q3_finite_rate_refutes_three_quarters`).

9. **Fixed-\((W,d)\) Gibbs structure, boundary limits, classwise gate, and exposure equivalence** (`FixedWDAndSI1/GibbsClassDecomposition.lean`, `NonUniqueNotVertex.lean`, `BoundaryLimits.lean`, `ClasswiseGate.lean`, `Exposure.lean`)
   - **Gibbs class decomposition (Prop. 1):** `familyProb` is constant on every edge-multiset equivalence class (`familyProb_eq_of_edgeMultiset_eq`), so `F_vec` equals both the family expectation (`F_vec_eq_sum_familyProb`) and the class-mass convex combination of class averages (`F_vec_eq_sum_classMass`).
   - **Non-unique classes are never vertices (Prop. 2):** swapping one differing root in both directions (`edgeMultiset_swapFamily_ne`, `exists_swap_midpoint`) proves that no multiset class with \(|C| \ge 2\) is an extreme point of \(\mathrm{Newt}(\mathcal{Z})\) (`not_mem_extremePoints_of_class_card_ge_two`) or strictly exposed by any log-rate direction (`not_isVertex_of_class_card_ge_two`), so every strictly exposed class is uniquely constructable (`unique_of_exposed_class`). This explains why classwise failures never concentrate under Gibbs weights and never directly refute fixed-\((W,d)\) Conjecture C.
   - **Boundary limits along log-linear rays (Prop. 3):** along \(W_t(a,b) = e^{t\ell(a,b)}\) as \(t \to +\infty\), `F_vec` converges to the uniform average over all families in the exposed face `faceFamilies G ℓ` (`tendsto_F_vec_faceAverage`); whenever the face contains a single multiset class, it is a singleton \(\{\sigma\}\) with \(\sigma \in \mathcal{U}(G)\) (`tendsto_F_vec_singleton`, `faceAverage_mem_convexHull_of_one_class`).
   - **Classwise sufficiency gate and unconditional \(\mathcal{U} = \mathcal{F}\) closure (Thm. 4 / Cor. 5):** mod-constant classwise representability at fixed \(d\) implies `ConjectureC G W d` for every edge-positive rate vector \(W\) (`conjectureC_of_classwise_mod_const`, uncentered `conjectureC_of_classwise`), and every digraph with \(\mathcal{U}(G) = \mathcal{F}(G)\) satisfies fixed-\((W,d)\) Conjecture C unconditionally (`conjectureC_of_all_unique`).
   - **Per-root dominance vs. multiset exposure equivalence:** `strict_family_iff_per_root` and `isDominant_iff_exposed` prove inside the Lean 4 kernel that simultaneous per-root strict dominance \(\mathcal{D}(G)\) is strictly equivalent to multiset-level strict exposure (Newton-polytope vertexhood) with the exact same log-rate normal \(\ell\).

10. **Kernel-checked \(642/642\) per-root SI Theorem 1 certificates** (`FixedWDAndSI1/IntegerDominance.lean`, `PairCoverage.lean`, `G5Certificates.lean`, `H58Certificates.lean`, `K4Certificates.lean`, `Cycle6Certificates.lean`, `K23Certificates.lean`, `PerRootSI1Certificates.lean`)
    - Using complete kernel rooted-tree enumeration (`Rows.search`, `Rows.tree_surjective`), lower-triangular two-root parent-swap pair exclusions (`unique_pair`, `Rows.cover`), and unit-margin signed integer log-rate matrices (`IntegerDominates.isDominant`), `FancherHorowitz.FixedWDAndSI1.perRootSI1_642` kernel-verifies `CertifiedSI1` (exact \(\mathcal{U}(G) = \mathcal{D}(G)\) plus explicit per-root integer dominance certificates) across five benchmark graphs totaling **\(642/642\) unique families** out of \(319{,}464\) total families via `decide +kernel` (zero `native_decide`): `G_n5` (\(12/12\)), `H58.graph` (\(12/12\)), `completeDigraph 4` (\(346/346\)), `Cycle6.graph` (\(C_6 \cup \{(0,2),(2,4),(4,0)\}\), \(8/8\)), and `K23` (\(264/264\)).

---

## Honest Scope and Trust Boundary

**What is established.** Every theorem above is a kernel-checked statement about explicitly defined finite sums over spanning-tree families. The suite determines the exact logical structure of the Fancher–Horowitz hierarchy and its exact thresholds; it is not a programme that verifies the source conjectures in their original generality.

**What is *not* established, and what is outright refuted.**

- The rate-only conjectures as universally quantified statements are **false**, and the suite says so: for every \(N \ge 5\), the complete bidirected graph \(K_N\) **admits** strictly positive rates at which A and B both fail (`FancherHorowitz.not_conjectureB_completeGraph_all_ge_five`), and there **exist** a five-vertex graph with a \(K_4\) minor together with positive rates at which A and B both fail (`FancherHorowitz.sharp_minor_threshold_AB`). The \(K_4\)-minor side of the threshold is therefore an existence statement, not a universal one: the bidirected \(K_4\) itself carries a \(K_4\) minor, yet the \(N = 4\) theorem shows that A and B hold on it at every positive rate. The positive results are threshold theorems (all \(N \le 4\); all \(K_4\)-minor-free multigraphs of arbitrary size), not a proof of the original claims.
- Conjecture C at fixed \((W,d)\) remains **open for general networks with \(N \ge 5\)** (outside the \(\mathcal{U} = \mathcal{F}\) classwise gate, the proved cut families in item 6, and the small counterexample graph `G_n5`); the suite proves the structural constraints in item 9 and the equivalence with Eq. (8), not the general conjecture.
- The source paper's Supplementary Information Theorem 1 (\(\mathcal{U}(G) = \mathcal{D}(G)\)) remains **open for general \(N \ge 6\)**; inside the Lean kernel the suite proves the universal dominance--exposure equivalence (`isDominant_iff_exposed`), all bidirected cycles \(C_N\), and exact per-root integer dominance certificates covering **\(642/642\)** unique families across five benchmark graphs including the \(6\)-state digraph `Cycle6.graph` (`perRootSI1_642`). The exhaustive \(N \le 5\) case is *not* a Lean result: the companion manuscript reports it as a computational certificate result obtained by an exact-arithmetic census of bidirected \(K_5\) (all \(125^5\) families enumerated, every one of the \(21{,}589\) unique families strictly exposed by an exact integer normal vector). The script that replays those certificates (`verify_fraction.py`) is **not included in this repository**, so the \(K_5\) census is reported, is not kernel-checked, and cannot be replayed from the repository alone.
- The \(Q_3\) result corrects a numerical claim of the source paper; it is an erratum, not a confirmation.

**Modelling assumptions.** The formal objects are combinatorial and algebraic, not dynamical. `P_mat`, `treeSum`, `F_vec`, and `logResponse` are defined as finite sums over trees; the identification with the physical derivative \(\partial_\lambda \ln \pi_r\) (Eq. (5) of the source paper, the steady-state logarithmic-response tree-family expansion; Eq. (1) of the source paper is the time master equation and plays no role here) is a modelling step that is *not* formalized by differentiation. No continuous-time generator, master-equation semigroup, trajectory ensemble, or thermodynamic limit is formalized. Positivity and connectivity enter only as explicit hypotheses (`G v (parent v)` on tree edges, `0 < treeSum W r`, strong connectivity `∀ u v, ReflTransGen G u v`, `0 < W u v` on edges); rates outside those hypotheses are unconstrained. Statements quantify over all finite loopless (multi)digraphs satisfying the listed hypotheses, not over chemically realizable networks.

**Trust boundary.** Each registered declaration is audited individually by [`scripts/verify_axioms.sh`](https://github.com/FormalChem/FormalChem/blob/main/scripts/verify_axioms.sh) under `--profile standard_only`: the checker confirms that the declaration resolves to a theorem, that it is defined in the registered module, and that its complete axiom set is contained in `{propext, Classical.choice, Quot.sound}`; `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` are rejected outright. No custom axiom, `unsafe` declaration, `implemented_by`, `extern`, or `native_decide` appears anywhere in the 39 source files. Finite combinatorial checks use kernel reduction (`decide +kernel`), which is trusted kernel evaluation rather than compiled code. The remaining trust boundary is definitional: the Lean predicates `ConjectureA`, `ConjectureB`, and `ConjectureC` are named after the source paper's equations, and the correspondence between those definitions and the paper's prose statements is a human review step, not itself machine-checked. Every statement is directly inspectable in the module listed against it.

**Inventory honesty.** The directory holds **39 `.lean` files** (21,315 lines, 318 source-level public theorems): the 24-file base suite (23 library modules plus `Main.lean`, 20,052 lines, 224 public theorems, of which 63 are registered in [`formalization.yaml`](../../../registry/formalization.yaml) for per-declaration axiom auditing) and the 15-file root-buildable `FixedWDAndSI1` extension (`FixedWDAndSI1.lean`, 13 library/certificate modules, and `FixedWDAndSI1/Audit.lean`, 1,263 lines, 94 public theorems, 17 private helper theorems, 59 public definitions/abbreviations; `Audit.lean` sweeps every constant across the 14 modules imported by `FixedWDAndSI1.lean` via `Lean.collectAxioms` with `nonstandard=0`).

---

## Directory Layout

| Dependency Layer | Module | Lines | Public Theorems | Registered Core Declarations | Primary Contents |
|---|---|---:|---:|---:|---|
| Root entry | [`Main.lean`](Main.lean) | 23 | 0 | 0 | Barrel importing all 23 library modules |
| 1. Core definitions | [`Defs.lean`](Defs.lean) | 123 | 1 | 0 | Rooted trees, tree families, `ConjectureA/B/C` |
| | [`GeneralTheorems.lean`](GeneralTheorems.lean) | 173 | 5 | 1 | \(\pi\)-elimination, \(\mathrm{A} \iff \mathrm{B}\) |
| | [`SubgraphClosure.lean`](SubgraphClosure.lean) | 1,072 | 4 | 1 | Spanning-subgraph closure |
| | [`MultigraphLifting.lean`](MultigraphLifting.lean) | 704 | 25 | 3 | Parallel-channel factorization and lifting |
| 2. Dimension threshold | [`N3Complete.lean`](N3Complete.lean) | 751 | 9 | 0 | Complete \(N \le 3\) proof |
| | [`N4Complete.lean`](N4Complete.lean) | 1,099 | 10 | 3 | Balanced-flux \(K_4\) decomposition, \(N \le 4\) threshold |
| | [`RefutationAB.lean`](RefutationAB.lean) | 496 | 15 | 0 | Independent \(6\)-state, \(11\)-arc counterexample `G_ce` |
| | [`RefutationAB_N5.lean`](RefutationAB_N5.lean) | 546 | 20 | 3 | Minimal \(5\)-state, \(8\)-arc `G_n5`, gap \(13/7125\) |
| | [`StrictSeparationN5.lean`](StrictSeparationN5.lean) | 885 | 3 | 3 | Universal \(\mathrm{C}'\) and C on `G_n5` |
| | [`RefutationCompleteGraphs.lean`](RefutationCompleteGraphs.lean) | 144 | 6 | 1 | Vertex attachment, \(K_N\) refutation for \(N \ge 5\) |
| 3. Graph-minor threshold | [`TreewidthTwoComplete.lean`](TreewidthTwoComplete.lean) | 2,416 | 10 | 9 | Dirac (1952), all-\(N\) \(K_4\)-minor-free induction |
| | [`BidirectedCycles.lean`](BidirectedCycles.lean) | 1,428 | 10 | 2 | \(\mathcal{U}(C_N) = \mathcal{D}(C_N)\), conditioned Bernoulli |
| | [`CactusClosure.lean`](CactusClosure.lean) | 1,192 | 15 | 3 | Wedge gluing, all cactus subgraphs |
| | [`DetailedBalance.lean`](DetailedBalance.lean) | 275 | 5 | 1 | Arbitrary-size detailed balance |
| | [`SingleBranching.lean`](SingleBranching.lean) | 492 | 11 | 4 | Plackett–Luce proof, bicyclic \(\beta_1 \le 2\) |
| | [`ThetaK23Complete.lean`](ThetaK23Complete.lean) | 1,414 | 8 | 2 | \(K_{2,3}\) and \(\Theta(1,2,3)\) certificates |
| | [`GeneralizedTheta.lean`](GeneralizedTheta.lean) | 2,197 | 6 | 3 | \(\Theta(a_1,\dots,a_k)\) and \(K_{2,k}\) |
| 4. Adjoint duality and cut C | [`BinaryCutConjectureC.lean`](BinaryCutConjectureC.lean) | 823 | 11 | 4 | Kirchhoff balance, trilinear collapse, two-sided SC |
| | [`OneSidedBinaryCutC.lean`](OneSidedBinaryCutC.lean) | 1,053 | 18 | 5 | One-sided SC, singletons, \(K_{2,2}\) obstruction |
| | [`AdjointDualityC.lean`](AdjointDualityC.lean) | 380 | 11 | 6 | Accretivity, surjectivity, \(\mathrm{C} \iff\) Eq. (8) |
| | [`BipartiteCutC.lean`](BipartiteCutC.lean) | 1,855 | 7 | 6 | Bipartite \(\min(\lvert L\rvert,\lvert R\rvert)=2\), Voronoi SC |
| 5. \(Q_3\) erratum | [`Q3Erratum.lean`](Q3Erratum.lean) | 155 | 10 | 1 | Gray-code \(8\)-cycle family, covariance \(1/4\) |
| | [`Q3ErratumLimit.lean`](Q3ErratumLimit.lean) | 356 | 4 | 2 | Finite-rate limit \(\partial_\lambda\langle Q\rangle \to 1/4\) |
| **Base Subtotal** | **24 files (23 modules + entry)** | **20,052** | **224** | **63** | |
| 6. Fixed-\((W,d)\) & SI-1 (`FixedWDAndSI1/`) | [`FixedWDAndSI1.lean`](FixedWDAndSI1.lean) | 3 | 0 | — | Barrel importing `ClasswiseGate`, `Exposure`, `PerRootSI1Certificates` |
| | [`FixedWDAndSI1/GibbsClassDecomposition.lean`](FixedWDAndSI1/GibbsClassDecomposition.lean) | 138 | 14 | — | Prop. 1: family Gibbs law and multiset-class decomposition |
| | [`FixedWDAndSI1/NonUniqueNotVertex.lean`](FixedWDAndSI1/NonUniqueNotVertex.lean) | 113 | 6 | — | Prop. 2: swap midpoint; \(\lvert C\rvert \ge 2\) non-vertexhood |
| | [`FixedWDAndSI1/BoundaryLimits.lean`](FixedWDAndSI1/BoundaryLimits.lean) | 104 | 6 | — | Prop. 3: log-linear ray convergence to uniform face average |
| | [`FixedWDAndSI1/ClasswiseGate.lean`](FixedWDAndSI1/ClasswiseGate.lean) | 60 | 3 | — | Thm. 4 / Cor. 5: classwise sufficiency gate & \(\mathcal{U}=\mathcal{F} \implies \mathrm{C}\) |
| | [`FixedWDAndSI1/Exposure.lean`](FixedWDAndSI1/Exposure.lean) | 78 | 4 | — | Equivalence of per-root dominance and multiset exposure |
| | [`FixedWDAndSI1/IntegerDominance.lean`](FixedWDAndSI1/IntegerDominance.lean) | 160 | 6 | — | Signed integer log-rate certificates and kernel tree search |
| | [`FixedWDAndSI1/PairCoverage.lean`](FixedWDAndSI1/PairCoverage.lean) | 133 | 4 | — | Two-root parent-swap pair exclusions and `CertifiedSI1` cover |
| | [`FixedWDAndSI1/G5Certificates.lean`](FixedWDAndSI1/G5Certificates.lean) | 84 | 10 | — | \(G_{5,8}\) (`G_n5`): \(12/12\) kernel SI-1 certificates (`G5.si1`) |
| | [`FixedWDAndSI1/H58Certificates.lean`](FixedWDAndSI1/H58Certificates.lean) | 89 | 10 | — | \(H_{5,8}\): \(12/12\) kernel SI-1 certificates (`H58.si1`) |
| | [`FixedWDAndSI1/K4Certificates.lean`](FixedWDAndSI1/K4Certificates.lean) | 81 | 10 | — | Bidirected \(K_4\): \(346/346\) kernel SI-1 certificates (`K4.si1`) |
| | [`FixedWDAndSI1/Cycle6Certificates.lean`](FixedWDAndSI1/Cycle6Certificates.lean) | 92 | 10 | — | \(C_6 \cup \{(0,2),(2,4),(4,0)\}\): \(8/8\) kernel SI-1 certificates (`Cycle6.si1`) |
| | [`FixedWDAndSI1/K23Certificates.lean`](FixedWDAndSI1/K23Certificates.lean) | 85 | 10 | — | Bidirected \(K_{2,3}\): \(264/264\) kernel SI-1 certificates (`K23.si1`) |
| | [`FixedWDAndSI1/PerRootSI1Certificates.lean`](FixedWDAndSI1/PerRootSI1Certificates.lean) | 18 | 1 | — | Combined \(642/642\) theorem `perRootSI1_642` |
| | [`FixedWDAndSI1/Audit.lean`](FixedWDAndSI1/Audit.lean) | 25 | 0 | — | Live `Lean.collectAxioms` sweep (`nonstandard=0`) |
| **Extension Subtotal** | **15 files (13 modules + barrel + audit)** | **1,263** | **94** | — | **17 private helper theorems, 59 public defs/abbrevs** |
| **Combined Total** | **39 files** | **21,315** | **318** | **63** | |

---

## Companion Manuscript

The updated arXiv-ready manuscript incorporating both the base suite and `FixedWDAndSI1/` is [`studies/fancher-horowitz-tur/paper/main.pdf`](../../../studies/fancher-horowitz-tur/paper/main.pdf) (19 pages; source [`studies/fancher-horowitz-tur/paper/main.tex`](../../../studies/fancher-horowitz-tur/paper/main.tex)). The earlier 23-page base-suite snapshot remains archived in [`paper/main.tex`](../../../studies/fancher-horowitz-tur/evidence/paper_archive/main.tex) and [`paper/references.bib`](../../../studies/fancher-horowitz-tur/evidence/paper_archive/references.bib). The Lean namespaces `FancherHorowitz` and `FancherHorowitz.FixedWDAndSI1` correspond directly to `lean/Conjectures/FancherHorowitz/` and `lean/Conjectures/FancherHorowitz/FixedWDAndSI1/`.

---

## Reproduction and Verification

From the root of the `FormalChem` repository (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans fetched via `lake exe cache get`):

```bash
# Build the base suite and FixedWDAndSI1 extension through their barrel entries
lake build Conjectures.FancherHorowitz.Main
lake build Conjectures.FancherHorowitz.FixedWDAndSI1
lake build Conjectures.FancherHorowitz.FixedWDAndSI1.Audit

# Audit a single registered theorem's axiom profile
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.N4Complete FancherHorowitz.sharp_dimension_threshold_AB

# Build the whole repository and run the full metadata, hygiene, and kernel audit
bash scripts/build_all.sh
python3 -B scripts/check_repo.py
```

`scripts/verify_axioms.sh` prints one `[standard_only] <name> #[propext, Classical.choice, Quot.sound]` line per audited declaration and exits non-zero on any unknown declaration, any declaration defined outside the named module, any non-theorem, or any axiom outside the standard set.

---

## References

- S. Fancher and J. M. Horowitz, *Topological building blocks of nonequilibrium response*, [arXiv:2607.12096](https://arxiv.org/abs/2607.12096) (2026).
- G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. Chem. (1847).
- W. T. Tutte, *The dissection of equilateral triangles into equilateral triangles*, Proc. Cambridge Philos. Soc. (1948).
- S. Chaiken, *A combinatorial proof of the all minors matrix tree theorem*, SIAM J. Algebraic Discrete Methods **3** (1982), 319–329.
- T. L. Hill, *Studies in irreversible thermodynamics IV. Diagrammatic representation of steady state fluxes for unimolecular systems*, J. Theor. Biol. **10** (1966), 442–459.
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation systems*, Rev. Mod. Phys. **48** (1976), 571–585.
- J. A. Owen, T. R. Gingrich, and J. M. Horowitz, *Universal thermodynamic bounds on nonequilibrium response with biochemical applications*, Phys. Rev. X **10** (2020), 011066.
- G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London Math. Soc. **27** (1952), 85–92.
- R. J. Duffin, *Topology of series-parallel networks*, J. Math. Anal. Appl. **10** (1965), 303–318.
- R. D. Luce, *Individual Choice Behavior: A Theoretical Analysis*, Wiley (1959); R. L. Plackett, *The analysis of permutations*, J. R. Stat. Soc. Ser. C **24** (1975), 193–202.

## Attribution

Gemini, Claude, GPT, Keqin Hu (`Oasis Era`, `hkq@lvzhou.tech`); human academic responsibility: `Keqin Hu`.

## License

Released under the [Apache-2.0](../../../LICENSE) license as part of `FormalChem`.
