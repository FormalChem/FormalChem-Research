# Fancher–Horowitz Nonequilibrium Response Conjectures: Sharp Thresholds, Refutations, and a \(Q_3\) Erratum

This directory contains a complete, kernel-verified Lean 4 formalization suite (`Conjecture-FancherHorowitz-TUR`, domain `StatisticalMechanics`, status `proved`) analysing the nonequilibrium response conjectures of Fancher and Horowitz (arXiv:2607.12096v1). The suite proves that the uncentered rate-only formulation and the centered perturbation-independent formulation of their Eq. (6) are strictly equivalent, establishes exact state-count and graph-minor thresholds separating the graphs on which those conjectures hold from the graphs on which they fail, constructs the minimal positive-rate counterexamples, proves that fixed-\((W,d)\) Conjecture C is equivalent to the Eq. (8) covariance bound holding for every observable \(Q\), proves that bound unconditionally on the binary-cut families listed in item 6 below, corrects the source paper's \(3\)-cube minimal-sensitivity statement, and (in the 66-module Conjecture C extension consolidated in items 11--15) settles fixed-\((W,d)\) Conjecture C for every loopless strongly connected digraph with \(N \le 5\), proves the all-\(N\) binary-cut mixed potential for every cut of every finite strongly connected digraph, and supplies all-\(N\) cycle-aligned, common single-source marginal, one-row, and local-support theorems. Conjecture C itself remains open for general networks with \(N \ge 6\) outside those all-\(N\) classes.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **126 Lean 4 source files (40,832 lines, 1,006 source-level `theorem` declarations)** compiling with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, and the **`standard_only`** axiom profile (`{propext, Classical.choice, Quot.sound}`):
> - **Base suite (60 pre-existing files):** **25,018 lines**, **462 source-level `theorem` declarations** (the published Study #20 inventory reported 476 public theorems for the same 60 files; the source-line count here is 462 `^theorem` declarations plus 828 `private theorem` declarations).
> - **Conjecture C extension (66 new files, five batches):** **15,814 lines**, **544 public `theorem` declarations** and 80 private helper theorems: Batch 1 `FixedWDAndSI1/QAdaptive` (5 files, 1,051 lines, 31 public theorems); Batch 2 `BipartiteCutMin3` + `BipartiteGate2/*` (11 files, 1,953 lines, 48 public theorems); Batch 3 `BipartiteCutMin3Complete` + `BipartiteGate2/FiniteCover3/*` (5 files, 600 lines, 15 public theorems); Batch 4 `FixedWDAndSI1/N5CompleteC` (38 files, 11,213 lines, 431 public theorems); Batch 5 `AllNConjectureC` (7 files, 997 lines, 19 public theorems).
> - **Live audit for the final batch:** `Lean.collectAxioms modules=126 unique=7883 AllNConjectureC=62 union=[Quot.sound, Classical.choice, propext] nonstandard=0` (forbidden-hit count 0, statement locks 19/19).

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
    - Using complete kernel rooted-tree enumeration (`Rows.search`, `Rows.tree_surjective`), lower-triangular two-root parent-swap pair exclusions (`unique_pair`, `Rows.cover`), and unit-margin signed integer log-rate matrices (`IntegerDominates.isDominant`), `FancherHorowitz.FixedWDAndSI1.perRootSI1_642` kernel-verifies `CertifiedSI1` (exact \(\mathcal{U}(G) = \mathcal{D}(G)\) plus explicit per-root integer dominance certificates) across five benchmark graphs totaling **\(642/642\) uniquely constructable families** out of \(319{,}464\) total families via `decide +kernel` (zero `native_decide`): `G_n5` (\(12/12\)), `H58.graph` (\(12/12\)), `completeDigraph 4` (\(346/346\)), `Cycle6.graph` (\(C_6 \cup \{(0,2),(2,4),(4,0)\}\), \(8/8\)), and `K23` (\(264/264\)).
    - **SI Theorem 1 is now proved for all \(N\)** (`FixedWDAndSI1/AllNSI1.lean`, `FancherHorowitz.FixedWDAndSI1.all_N_si1`): for every finite directed graph `G : Fin N → Fin N → Prop` and every tree family `σ`, `IsUniquelyConstructable G σ ↔ IsDominant G σ` (equivalently, cyclic-swap-freeness coincides with unique constructability, `all_N_unique_iff_csf`). The earlier statement that SI Theorem 1 remained open for general \(N \ge 6\) is superseded; the 642/642 certificates remain as explicit per-root integer witnesses.

11. **Fixed-circulation minimax duality and all-\(N\) sparse reduction (Batch 1; `FixedWDAndSI1/QAdaptive.lean` + `QAdaptive/{Flow,Cycle,Sparse,Reduction}.lean`; 5 files, 1,051 lines, 31 public theorems)**
    - `balFlux_eq_of_circulation` identifies every positive circulation with its balanced-flux gauge; `Circulation`, `CirculationSimplex`, `AdaptiveBound`, `GlobalAdjointBound`, and `Circulation.mass_pos/normalize` provide the circulation cone and energy.
    - `globalAdjointBound_iff_forall_circulation_single_family`, `conjectureC_iff_forall_circulation_single_family`, `minimax_theta_phi_of_forall_circulation`, `adaptiveBound_iff_mixed_potential`, and `nonnegativeRates_iff_forall_circulation_single_family`: the universal adjoint bound is equivalent to the adaptive single-family bound on normalized circulations and to one rate-independent mixture \(\theta\in\Delta(\mathcal{U}(G))\) with a Bellman–Ford potential \(\varphi\); the same holds on nonnegative rates.
    - `exists_unique_maximizer`, `exists_zero_energy_on_cycle`: each simple directed cycle has one family with zero circulation energy along its entire ray, for all potentials and data.
    - `forall_data_iff_arcMixture`, `forall_conjectureC_iff_forall_arcMixture`, `forall_conjectureC_iff_sparse_arcMixture`: elimination of \(d\) by an arc-wise mixture condition.
    - `IndependentFlowSupport.card_le`, `exists_sparse_circulation`, `adaptiveBound_iff_sparse`, `conjectureC_iff_sparse_circulations`, `exists_sparse_strong_counterexample`, `conjectureC_of_sparse_strong_cases`: if a counterexample exists, then on a spanning strongly connected subgraph there is a new sparse positive circulation \(p\) with at most \(2N-2\) positive arcs and an independent flow support that is again a counterexample, and (combining with the Study #20 all-\(N\) \(K_4\)-minor theorem) it must carry a \(K_4\) minor.

12. **Bounded-head reduction for arbitrary side size and Gate 2 (Batch 2; `BipartiteCutMin3.lean` + `BipartiteGate2/{Dual,Certificates,Embedding,Transfer,Localization,Thin,Completion,Transport,Bounded,Relay}.lean`; 11 files, 1,953 lines, 48 public theorems)**
    - `mixed_iff_bounded_head (k : ℕ) : MixedAt k ↔ BoundedHead k (4*k-3)` and `bipartite_three_mixed_iff_nine : MixedAt 3 ↔ BoundedHead 3 9`; `bipartite_three_obstruction_iff` converts failure into a separating circulation on a graph with at most nine vertices.
    - `IndependentArcs`, `TransportIndependent`, `independent_completion`, `thin_flow`, `embed_winner`, `transfer`, `TransportIndependent.two_exceptions`, `ThreeSideShape`, and `bipartite_three_of_cycle_covers` provide the combinatorial reduction and the cycle-cover certificate filter; `mixed_iff_flow`, `mixedBinaryCut_eq8`, `single_iff_cycle_hulls`, `headRow_eval`, `cycleRow_eval` link to Eq. (8). The flow statement itself is `mixed_iff_independent` (`Transport.lean`), and the exceptional-arc bound `TransportIndependent.two_exceptions` lives in `Transport.lean`.
    - `unique_in_potential` and `bipartite_unique_in_eq8`: unconditional single-family theorem when every right vertex has a unique predecessor (arbitrary \(N\) and side sizes).

13. **Unconditional three-vertex side via zero-weight sink-component induction (Batch 3; `BipartiteCutMin3Complete.lean` + `BipartiteGate2/FiniteCover3/{TightExit,Shift,Potential,Relabel}.lean`; 5 files, 600 lines, 15 public theorems)**
    - `mixed_of_connected`: for every finite strongly connected digraph, every cut \(S\subseteq V\), and every \(d\), there exist \(\theta\in\Delta(\mathcal{U}(G))\) and \(\psi\in\mathbb{R}^V\) satisfying the mixed binary-cut potential; no bipartiteness or cardinality hypothesis. All \(2^N-2\) nontrivial binary cuts are covered.
    - `bounded_head_three_nine_unconditional : BoundedHead 3 9`, `mixed_at_three_unconditional : MixedAt 3`, `bipartite_three_eq8_unconditional`: the \(k=3\) bounded test is unconditional and the Eq. (8) statement follows with a rate-dependent dominant family; the previous external \(53{,}717\)-class cover is replaced by zero enumeration templates.
    - Supporting mechanism declarations: `exists_sink`, `leaving_arc`, `exit_lower`, `choose_shift`, `energy_shift` (`BipartiteGate2/FiniteCover3/Shift.lean`), `Sink.preserve`, `Sink.tighten`, `Sink.penalty`, `mixed_exists_relabel_iff` (including equivariance of the mixture).

14. **Complete five-state fixed-\((W,d)\) solution (Batch 4; `FixedWDAndSI1/N5CompleteC.lean` + `N5CompleteC/*.lean`; 38 files, 11,213 lines, 431 public theorems)**
    - `conjectureC_all_n5_stronglyConnected`, `conjectureC_all_le5_stronglyConnected`, `globalAdjointBound_all_n5_stronglyConnected`, `eq8_all_n5_stronglyConnected`: Conjecture C, the global adjoint bound, and Eq. (8) hold for every loopless strongly connected digraph on \(N\le5\) states.
    - Exact census: `labelled_count : labelled.card = 34059`, `orbit_counts : catalogue.length = 306 ∧ excluded.length = 10 ∧ eligible.length = 62`, `sum_sizes : (catalogue.map sizeOfOrbit).sum = 34059`, `extracted : census.reps = catalogue`, all by kernel evaluation (`decide +kernel`).
    - `classify` and `singular` (`Classification.lean`), `four_large` and `large_reindex` (`Degree.lean`), `rank_obstruction` (`Singular.lean`), `all_eligible` (`Assembly.lean`, 62/62 eligible orbits), `Cover.sound` (`Census.lean`), `Witness.check` (`Families.lean`), `certified` (`Cones.lean`), `N5.winning` and `verify` (`Convolution.lean`), `sparse_win` and `sparse_case` (`Assembly.lean`), `Equiv` relabelling invariance (`Relabel.lean`); hard orbits 293 and 300 are covered with `Extra293` and `Extra300` (orbit 305 is regular).

15. **All-\(N\) multilevel potentials, common single-source marginals, and local support bounds (Batch 5; `AllNConjectureC.lean` + `AllNConjectureC/{Paths,Harmonic,Marginals,LevelShift,Aligned,LocalSupport}.lean`; 7 files, 997 lines, 19 public theorems)**
    - `all_n_all_binary_cuts_eq8`, `all_n_cycle_aligned_potential`, `all_n_cycle_aligned_eq8`: all binary cuts and all cycle-aligned potentials at arbitrary \(N\); the mixture \(\theta\) and potential \(\psi\) of the binary-cut and cycle-aligned theorems are independent of the rates, while the witnessing dominant family in Eq. (8) may depend on the rates (and observed data). The binary-cut Eq. (8) statement `all_n_all_binary_cuts_eq8` is the covariance bound for the single cut observable \(Q_r=\mathrm{adjObs}\,G\,W\,(\mathbf{1}_S)_r / \mathrm{steadyState}\,G\,W\,r\), not the full universal-observable Conjecture C; full Conjecture C at all \(N\) is proved for one-nonconstant-row data (`conjectureC_all_N_one_row`).
    - `adaptive_of_aligned`, `adaptive_of_cycle_extrema`, `aligned_step`, `translate_energy` (`AllNConjectureC/Aligned.lean`), `shift_identity`, `delta_eq_internal` (`AllNConjectureC/LevelShift.lean`).
    - `source_marginals`: one mixture \(\theta(W,x)\), which may depend on the rates \(W\) and the source \(x\), reproduces all outgoing edge marginals from that source simultaneously for every root, \(P_{r,(x,b)}=\sum_\alpha\theta_\alpha M^\alpha_{r,(x,b)}\); `harmonic`, `prescribe_paths`, `parent_tree`; `all_n_one_row_mixture`, `conjectureC_all_N_one_row`.
    - `local_support_bound`: for an independent flow support and the tail-filtered arc set \(s=\{e\in\mathrm{supp}\,q : e_1\in B\}\), \(|s|+2\le|A|+|B|\) with \(A=B\cup\pi_2(s)\); `locally_sparse_of_independent`, `no_positive_loop`, `exists_locally_sparse_strong_counterexample`.

---

## Honest Scope and Trust Boundary

**What is established.** Every theorem above is a kernel-checked statement about explicitly defined finite sums over spanning-tree families. The suite determines the exact logical structure of the Fancher–Horowitz hierarchy and its exact thresholds; it is not a programme that verifies the source conjectures in their original generality.

**What is *not* established, and what is outright refuted.**

- The rate-only conjectures as universally quantified statements are **false**, and the suite says so: for every \(N \ge 5\), the complete bidirected graph \(K_N\) **admits** strictly positive rates at which A and B both fail (`FancherHorowitz.not_conjectureB_completeGraph_all_ge_five`), and there **exist** a five-vertex graph with a \(K_4\) minor together with positive rates at which A and B both fail (`FancherHorowitz.sharp_minor_threshold_AB`). The \(K_4\)-minor side of the threshold is therefore an existence statement, not a universal one: the bidirected \(K_4\) itself carries a \(K_4\) minor, yet the \(N = 4\) theorem shows that A and B hold on it at every positive rate. The positive results are threshold theorems (all \(N \le 4\); all \(K_4\)-minor-free multigraphs of arbitrary size), not a proof of the original claims.
- Conjecture C at fixed \((W,d)\) is **proved for all \(N \le 5\)** (`conjectureC_all_le5_stronglyConnected`, item 14) and for all-\(N\) binary cuts (`all_n_all_binary_cuts_eq8`), cycle-aligned potentials (`all_n_cycle_aligned_eq8`) and one-nonconstant-row data (`conjectureC_all_N_one_row`), but remains **open for general strongly connected networks with \(N \ge 6\)** outside those classes. Items 11--13 give the sparse reduction (at most \(2N-2\) arcs, independent support, \(K_4\) minor) and the structural constraints.
- **External six-state evidence (not Lean, not distributed in the repository; summary status `partial`).** A six-state sparse census (\(m\le10\): \(7{,}520\) strongly connected \(S_6\)-classes, \(3{,}608\) with a \(K_4\) minor, \(844\) excluded by the local support bound, \(2{,}764\) candidates) certifies \(2{,}201\) candidates for all positive rates externally (\(21/21\) at \(m=8\), \(393/393\) at \(m=9\), \(1{,}787/2{,}350\) at \(m=10\)), leaving \(563\) ten-arc classes open, with \(100{,}768+14{,}136\) exact replays and zero negative instances. On the nine-arc six-state class \(1722\) (underlying undirected graph \(K_{3,3}\), which contains a \(K_4\) subdivision but is not itself one; it is covered externally by a nine-arc rate-cone certificate), all \(7{,}200\) stepwise nonnegative exit-shift paths dead-end (\(4{,}320\)) or terminate at negative energy (\(-66\) or \(-10\)); this is an external three-level obstruction to a proof strategy, not a counterexample to Conjecture C; all \(563\) remaining open classes are ten-arc. None of these computations is kernel-checked.
- The source paper's Supplementary Information Theorem 1 (\(\mathcal{U}(G) = \mathcal{D}(G)\)) is now **proved for all \(N\)** in the kernel (`FixedWDAndSI1/AllNSI1.lean`, `FancherHorowitz.FixedWDAndSI1.all_N_si1`), with the universal dominance--exposure equivalence (`isDominant_iff_exposed`), all bidirected cycles \(C_N\), and exact per-root integer dominance certificates covering **\(642/642\)** uniquely constructable families across five benchmark graphs including the \(6\)-state digraph `Cycle6.graph` (`perRootSI1_642`). No exhaustive finite census is needed for the universal statement; the earlier report of an external \(N \le 5\) census is superseded and not kernel-checked.
- The \(Q_3\) result corrects a numerical claim of the source paper; it is an erratum, not a confirmation.

**Modelling assumptions.** The formal objects are combinatorial and algebraic, not dynamical. `P_mat`, `treeSum`, `F_vec`, and `logResponse` are defined as finite sums over trees; the identification with the physical derivative \(\partial_\lambda \ln \pi_r\) (Eq. (5) of the source paper, the steady-state logarithmic-response tree-family expansion; Eq. (1) of the source paper is the time master equation and plays no role here) is a modelling step that is *not* formalized by differentiation. No continuous-time generator, master-equation semigroup, trajectory ensemble, or thermodynamic limit is formalized. Positivity and connectivity enter only as explicit hypotheses (`G v (parent v)` on tree edges, `0 < treeSum W r`, strong connectivity `∀ u v, ReflTransGen G u v`, `0 < W u v` on edges); rates outside those hypotheses are unconstrained. Statements quantify over all finite loopless (multi)digraphs satisfying the listed hypotheses, not over chemically realizable networks.

**Trust boundary.** Each registered declaration is audited individually by [`scripts/verify_axioms.sh`](https://github.com/FormalChem/FormalChem/blob/main/scripts/verify_axioms.sh) under `--profile standard_only`: the checker confirms that the declaration resolves to a theorem, that it is defined in the registered module, and that its complete axiom set is contained in `{propext, Classical.choice, Quot.sound}`; `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` are rejected outright. No custom axiom, `unsafe` declaration, `implemented_by`, `extern`, or `native_decide` appears anywhere in the 126 source files. Finite combinatorial checks use kernel reduction (`decide +kernel`), which is trusted kernel evaluation rather than compiled code. The remaining trust boundary is definitional: the Lean predicates `ConjectureA`, `ConjectureB`, and `ConjectureC` are named after the source paper's equations, and the correspondence between those definitions and the paper's prose statements is a human review step, not itself machine-checked. Every statement is directly inspectable in the module listed against it.

**Inventory honesty.** The directory now holds **126 `.lean` files** (40,832 lines, 1,006 source-level `theorem` declarations): the 60 pre-existing files (25,018 lines, 462 `^theorem` declarations plus 828 `private theorem` declarations; the Study #20 paper reported 476 public theorems for the same 60 files) and the 66 new files of the Conjecture C extension (15,814 lines, 544 public `theorem` declarations plus 80 private helper theorems). The new modules are itemized in the table below. `FixedWDAndSI1/Audit.lean` imports only the `FixedWDAndSI1` barrel and filters modules with the `FixedWDAndSI1` prefix. The seven top-level entry modules (`Main`, `FixedWDAndSI1`, `BipartiteCutAllN`, `BipartiteCutMin3`, `BipartiteCutMin3Complete`, `FixedWDAndSI1.N5CompleteC`, and `AllNConjectureC`) aggregated alone give **125 modules and 7,883 declarations**; adding `FixedWDAndSI1.Audit` gives the full-directory **126 modules and 7,883 declarations** (`nonstandard=0`). Reproducing this aggregate therefore requires explicitly importing all seven entry modules together with `Audit` and sweeping their union via `Lean.collectAxioms`.

---

## Directory Layout

| Dependency Layer | Module | Lines | Public Theorems | Registered Core Declarations | Primary Contents |
|---|---|---:|---:|---:|---|
| Root entry | [`Main.lean`](Main.lean) | 25 | 0 | 0 | Barrel importing all top-level library modules |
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
| **Base suite total (60 pre-existing files)** | | **25,018** | **462** | — | 462 source-level `^theorem` declarations plus 828 `private theorem` declarations; the Study #20 paper reported 476 public theorems for the same 60 files, and the rows above list a 24-file excerpt of that suite |
| 6. Fixed-\((W,d)\) & SI-1 (`FixedWDAndSI1/`) | [`FixedWDAndSI1.lean`](FixedWDAndSI1.lean) | 16 | 1 | — | Barrel exporting the public all-\(N\) SI Theorem 1 (`all_N_si1`); imports `ClasswiseGate`, `Exposure`, `PerRootSI1Certificates`, `AllNSI1` |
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
| **Extension Subtotal (listed rows)** | **15 files (13 modules + barrel + audit)** | **1,263** | **94** | — | **17 private helper theorems, 59 public defs/abbrevs** |
| **Combined total (whole directory)** | **126 files (60 pre-existing + 66 new)** | **40,832** | **1,006** | — | 462 + 544 source-level `^theorem` declarations; the 66 new modules are itemized in the next table |

## Conjecture C Extension Module Inventory (66 new files, 15,814 lines)

Line counts and public `theorem` declaration counts (source-line counts) for the five batches added by Study #26. All files are root-buildable through the `Conjectures.FancherHorowitz.+` glob.

| Batch | Module | Lines | Public theorems |
|---|---|---:|---:|
| **Batch 1 — `FixedWDAndSI1/QAdaptive` (5 files, 1,051 lines, 31 public theorems)** | | | |
| | [`FixedWDAndSI1/QAdaptive.lean`](FixedWDAndSI1/QAdaptive.lean) | 293 | 11 |
| | [`FixedWDAndSI1/QAdaptive/Flow.lean`](FixedWDAndSI1/QAdaptive/Flow.lean) | 172 | 9 |
| | [`FixedWDAndSI1/QAdaptive/Cycle.lean`](FixedWDAndSI1/QAdaptive/Cycle.lean) | 145 | 6 |
| | [`FixedWDAndSI1/QAdaptive/Sparse.lean`](FixedWDAndSI1/QAdaptive/Sparse.lean) | 243 | 3 |
| | [`FixedWDAndSI1/QAdaptive/Reduction.lean`](FixedWDAndSI1/QAdaptive/Reduction.lean) | 198 | 2 |
| **Batch 2 — `BipartiteCutMin3` + `BipartiteGate2/*` (11 files, 1,953 lines, 48 public theorems)** | | | |
| | [`BipartiteCutMin3.lean`](BipartiteCutMin3.lean) | 129 | 6 |
| | [`BipartiteGate2/Dual.lean`](BipartiteGate2/Dual.lean) | 258 | 7 |
| | [`BipartiteGate2/Certificates.lean`](BipartiteGate2/Certificates.lean) | 130 | 4 |
| | [`BipartiteGate2/Embedding.lean`](BipartiteGate2/Embedding.lean) | 192 | 3 |
| | [`BipartiteGate2/Transfer.lean`](BipartiteGate2/Transfer.lean) | 100 | 3 |
| | [`BipartiteGate2/Localization.lean`](BipartiteGate2/Localization.lean) | 246 | 8 |
| | [`BipartiteGate2/Thin.lean`](BipartiteGate2/Thin.lean) | 242 | 2 |
| | [`BipartiteGate2/Completion.lean`](BipartiteGate2/Completion.lean) | 164 | 1 |
| | [`BipartiteGate2/Transport.lean`](BipartiteGate2/Transport.lean) | 220 | 7 |
| | [`BipartiteGate2/Bounded.lean`](BipartiteGate2/Bounded.lean) | 131 | 3 |
| | [`BipartiteGate2/Relay.lean`](BipartiteGate2/Relay.lean) | 141 | 4 |
| **Batch 3 — `BipartiteCutMin3Complete` + `BipartiteGate2/FiniteCover3/*` (5 files, 600 lines, 15 public theorems)** | | | |
| | [`BipartiteCutMin3Complete.lean`](BipartiteCutMin3Complete.lean) | 39 | 3 |
| | [`BipartiteGate2/FiniteCover3/TightExit.lean`](BipartiteGate2/FiniteCover3/TightExit.lean) | 173 | 6 |
| | [`BipartiteGate2/FiniteCover3/Shift.lean`](BipartiteGate2/FiniteCover3/Shift.lean) | 133 | 3 |
| | [`BipartiteGate2/FiniteCover3/Potential.lean`](BipartiteGate2/FiniteCover3/Potential.lean) | 137 | 1 |
| | [`BipartiteGate2/FiniteCover3/Relabel.lean`](BipartiteGate2/FiniteCover3/Relabel.lean) | 118 | 2 |
| **Batch 4 — `FixedWDAndSI1/N5CompleteC` (38 files, 11,213 lines, 431 public theorems)** | | | |
| | [`FixedWDAndSI1/N5CompleteC.lean`](FixedWDAndSI1/N5CompleteC.lean) | 56 | 4 |
| | [`FixedWDAndSI1/N5CompleteC/Assembly.lean`](FixedWDAndSI1/N5CompleteC/Assembly.lean) | 149 | 3 |
| | [`FixedWDAndSI1/N5CompleteC/Case113.lean`](FixedWDAndSI1/N5CompleteC/Case113.lean) | 135 | 6 |
| | [`FixedWDAndSI1/N5CompleteC/Case135.lean`](FixedWDAndSI1/N5CompleteC/Case135.lean) | 506 | 24 |
| | [`FixedWDAndSI1/N5CompleteC/Case171.lean`](FixedWDAndSI1/N5CompleteC/Case171.lean) | 605 | 26 |
| | [`FixedWDAndSI1/N5CompleteC/Case181.lean`](FixedWDAndSI1/N5CompleteC/Case181.lean) | 74 | 3 |
| | [`FixedWDAndSI1/N5CompleteC/Case231.lean`](FixedWDAndSI1/N5CompleteC/Case231.lean) | 713 | 31 |
| | [`FixedWDAndSI1/N5CompleteC/Case254.lean`](FixedWDAndSI1/N5CompleteC/Case254.lean) | 513 | 24 |
| | [`FixedWDAndSI1/N5CompleteC/Case281.lean`](FixedWDAndSI1/N5CompleteC/Case281.lean) | 582 | 26 |
| | [`FixedWDAndSI1/N5CompleteC/Case291.lean`](FixedWDAndSI1/N5CompleteC/Case291.lean) | 252 | 10 |
| | [`FixedWDAndSI1/N5CompleteC/Case293.lean`](FixedWDAndSI1/N5CompleteC/Case293.lean) | 661 | 21 |
| | [`FixedWDAndSI1/N5CompleteC/Case294.lean`](FixedWDAndSI1/N5CompleteC/Case294.lean) | 920 | 37 |
| | [`FixedWDAndSI1/N5CompleteC/Case300.lean`](FixedWDAndSI1/N5CompleteC/Case300.lean) | 81 | 3 |
| | [`FixedWDAndSI1/N5CompleteC/Case305.lean`](FixedWDAndSI1/N5CompleteC/Case305.lean) | 160 | 5 |
| | [`FixedWDAndSI1/N5CompleteC/Case52.lean`](FixedWDAndSI1/N5CompleteC/Case52.lean) | 342 | 18 |
| | [`FixedWDAndSI1/N5CompleteC/Catalogue.lean`](FixedWDAndSI1/N5CompleteC/Catalogue.lean) | 2442 | 2 |
| | [`FixedWDAndSI1/N5CompleteC/Census.lean`](FixedWDAndSI1/N5CompleteC/Census.lean) | 158 | 3 |
| | [`FixedWDAndSI1/N5CompleteC/Classification.lean`](FixedWDAndSI1/N5CompleteC/Classification.lean) | 88 | 3 |
| | [`FixedWDAndSI1/N5CompleteC/Cones.lean`](FixedWDAndSI1/N5CompleteC/Cones.lean) | 147 | 3 |
| | [`FixedWDAndSI1/N5CompleteC/Convolution.lean`](FixedWDAndSI1/N5CompleteC/Convolution.lean) | 223 | 10 |
| | [`FixedWDAndSI1/N5CompleteC/Counting.lean`](FixedWDAndSI1/N5CompleteC/Counting.lean) | 173 | 8 |
| | [`FixedWDAndSI1/N5CompleteC/Degree.lean`](FixedWDAndSI1/N5CompleteC/Degree.lean) | 85 | 2 |
| | [`FixedWDAndSI1/N5CompleteC/Enumeration.lean`](FixedWDAndSI1/N5CompleteC/Enumeration.lean) | 81 | 6 |
| | [`FixedWDAndSI1/N5CompleteC/Extra293.lean`](FixedWDAndSI1/N5CompleteC/Extra293.lean) | 164 | 3 |
| | [`FixedWDAndSI1/N5CompleteC/Extra300.lean`](FixedWDAndSI1/N5CompleteC/Extra300.lean) | 92 | 2 |
| | [`FixedWDAndSI1/N5CompleteC/Families.lean`](FixedWDAndSI1/N5CompleteC/Families.lean) | 129 | 2 |
| | [`FixedWDAndSI1/N5CompleteC/Points.lean`](FixedWDAndSI1/N5CompleteC/Points.lean) | 123 | 6 |
| | [`FixedWDAndSI1/N5CompleteC/Rates.lean`](FixedWDAndSI1/N5CompleteC/Rates.lean) | 178 | 4 |
| | [`FixedWDAndSI1/N5CompleteC/Relabel.lean`](FixedWDAndSI1/N5CompleteC/Relabel.lean) | 212 | 11 |
| | [`FixedWDAndSI1/N5CompleteC/Singular.lean`](FixedWDAndSI1/N5CompleteC/Singular.lean) | 79 | 1 |
| | [`FixedWDAndSI1/N5CompleteC/Vertices0.lean`](FixedWDAndSI1/N5CompleteC/Vertices0.lean) | 113 | 16 |
| | [`FixedWDAndSI1/N5CompleteC/Vertices1.lean`](FixedWDAndSI1/N5CompleteC/Vertices1.lean) | 131 | 16 |
| | [`FixedWDAndSI1/N5CompleteC/Vertices2.lean`](FixedWDAndSI1/N5CompleteC/Vertices2.lean) | 138 | 16 |
| | [`FixedWDAndSI1/N5CompleteC/Vertices3.lean`](FixedWDAndSI1/N5CompleteC/Vertices3.lean) | 154 | 16 |
| | [`FixedWDAndSI1/N5CompleteC/Vertices4.lean`](FixedWDAndSI1/N5CompleteC/Vertices4.lean) | 136 | 16 |
| | [`FixedWDAndSI1/N5CompleteC/Vertices5.lean`](FixedWDAndSI1/N5CompleteC/Vertices5.lean) | 141 | 16 |
| | [`FixedWDAndSI1/N5CompleteC/Vertices6.lean`](FixedWDAndSI1/N5CompleteC/Vertices6.lean) | 152 | 16 |
| | [`FixedWDAndSI1/N5CompleteC/Vertices7.lean`](FixedWDAndSI1/N5CompleteC/Vertices7.lean) | 125 | 12 |
| **Batch 5 — `AllNConjectureC` (7 files, 997 lines, 19 public theorems)** | | | |
| | [`AllNConjectureC.lean`](AllNConjectureC.lean) | 102 | 5 |
| | [`AllNConjectureC/Paths.lean`](AllNConjectureC/Paths.lean) | 161 | 2 |
| | [`AllNConjectureC/Harmonic.lean`](AllNConjectureC/Harmonic.lean) | 144 | 1 |
| | [`AllNConjectureC/Marginals.lean`](AllNConjectureC/Marginals.lean) | 169 | 1 |
| | [`AllNConjectureC/LevelShift.lean`](AllNConjectureC/LevelShift.lean) | 154 | 3 |
| | [`AllNConjectureC/Aligned.lean`](AllNConjectureC/Aligned.lean) | 137 | 3 |
| | [`AllNConjectureC/LocalSupport.lean`](AllNConjectureC/LocalSupport.lean) | 130 | 4 |
| **Total** | **66 new modules** | **15,814** | **544** |

---

## Companion Manuscript

The manuscript for the Conjecture C extension is Study #26: [`studies/fancher-horowitz-conjecture-c/paper/main.pdf`](../../../studies/fancher-horowitz-conjecture-c/paper/main.pdf) (22 pages; source [`main.tex`](../../../studies/fancher-horowitz-conjecture-c/paper/main.tex)). The earlier manuscript incorporating the base suite and `FixedWDAndSI1/` remains Study #20: [`studies/fancher-horowitz-tur/paper/main.pdf`](../../../studies/fancher-horowitz-tur/paper/main.pdf) (24 pages). The Lean namespaces `FancherHorowitz`, `FancherHorowitz.FixedWDAndSI1`, `FancherHorowitz.BipartiteGate2`, and `FancherHorowitz.AllNConjectureC` correspond directly to `lean/Conjectures/FancherHorowitz/`.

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

# Build the five new Conjecture C batches (CPU only)
lake build Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive \
  Conjectures.FancherHorowitz.BipartiteCutMin3 \
  Conjectures.FancherHorowitz.BipartiteCutMin3Complete \
  Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC \
  Conjectures.FancherHorowitz.AllNConjectureC

# Axiom-profile audits for the new batches
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive \
  FancherHorowitz.FixedWDAndSI1.conjectureC_iff_forall_circulation_single_family \
  FancherHorowitz.FixedWDAndSI1.minimax_theta_phi_of_forall_circulation
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive.Reduction \
  FancherHorowitz.FixedWDAndSI1.exists_sparse_strong_counterexample \
  FancherHorowitz.FixedWDAndSI1.conjectureC_of_sparse_strong_cases
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.BipartiteGate2.Bounded \
  FancherHorowitz.BipartiteGate2.mixed_iff_bounded_head
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.BipartiteCutMin3 \
  FancherHorowitz.bipartite_three_mixed_iff_nine \
  FancherHorowitz.bipartite_unique_in_eq8
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.BipartiteCutMin3Complete \
  FancherHorowitz.bounded_head_three_nine_unconditional \
  FancherHorowitz.mixed_at_three_unconditional \
  FancherHorowitz.bipartite_three_eq8_unconditional
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC \
  FancherHorowitz.FixedWDAndSI1.conjectureC_all_n5_stronglyConnected \
  FancherHorowitz.FixedWDAndSI1.conjectureC_all_le5_stronglyConnected \
  FancherHorowitz.FixedWDAndSI1.globalAdjointBound_all_n5_stronglyConnected \
  FancherHorowitz.FixedWDAndSI1.eq8_all_n5_stronglyConnected
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.AllNConjectureC \
  FancherHorowitz.all_n_all_binary_cuts_eq8 \
  FancherHorowitz.all_n_cycle_aligned_eq8 \
  FancherHorowitz.conjectureC_all_N_one_row
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.AllNConjectureC.Marginals \
  FancherHorowitz.AllNConjectureC.source_marginals
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.AllNConjectureC.LocalSupport \
  FancherHorowitz.AllNConjectureC.local_support_bound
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
