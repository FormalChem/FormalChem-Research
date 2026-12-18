# Clar (ZZ) Polynomials of Benzenoid Systems and ZZ Unimodality

This directory contains a kernel-verified Lean 4 formalization suite (`Conjecture-Clar-ZZ-Unimodality`, domain `OrganicAndInorganic`) studying the Zhang–Zhang (ZZ) polynomial of benzenoid systems: its definition from Clar covers, its identification with the shifted independence polynomial of a block graph, the unbounded failure of log-concavity on general benzenoids, a kernel-checked Darroch mode bound, **unconditional weak unimodality for every catacondensed benzenoid system** (`UnconditionalCatacondensed/`), and explicit infinite pericondensed families.

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **179 root-buildable Lean 4 modules** — **84 base modules** (**10 registered entry modules / 86 representative declarations** in [`formalization.yaml`](../../../registry/formalization.yaml)) extended by **95 modules** (`3,373` lines, `1,713` non-`unsafe` Lean kernel environment constants [`1,709` `safe` + `4` `partial`, out of `1,745` total under `Conjectures.ZZUnimodality.Main`] checked by `Lean.collectAxioms`) in [`UnconditionalCatacondensed/`](UnconditionalCatacondensed/) exporting `catacondensed_zzPoly_unimodal_unconditional` — compiling with **zero `sorry`**, **zero `native_decide`**, and **`standard_only` axioms** (`{propext, Classical.choice, Quot.sound}`).

---

## Formal Proved Results

For a benzenoid system $H$ (a finite, connected, hole-free union of hexagons on the hexagonal lattice), a **Clar cover** is a pair $(S, M)$ of pairwise vertex-disjoint hexagons $S \subseteq H$ and pairwise vertex-disjoint edges $M$ that cover every vertex of $H$ without overlap between the two parts. The **ZZ polynomial** is
$$ZZ(H; X) = \sum_{(S,M) \text{ Clar cover}} X^{|S|},$$
so that $ZZ(H;0)$ counts perfect matchings (Kekulé structures) and $ZZ(H;1)$ counts Clar covers.

1. **First-principles model of hexagonal chemistry** (`HexagonalSystems/HexSystem.lean`)
   - Cells are pairs in $\mathbb{Z}^2$ with six lattice directions. `IsBenzenoid H` is the conjunction of exactly three properties: $H$ is nonempty, the dual graph of $H$ is connected, and the Euler-characteristic condition $|V| + |H| = |E| + 1$ holds, which rules out interior holes. Distinct cells of the hexagonal lattice that share a vertex automatically share an edge (`adj_of_common_vertex`, `adj_shared_edges`), so "two cells cannot meet at a single vertex" is a consequence of the lattice geometry and not an extra conjunct of the definition.
   - The Clar cover predicate `IsClarCover` and the polynomial `zzPoly` are defined directly from these primitives, with coefficient formula `zzPoly_coeff`; a single hexagon satisfies `zzPoly {(0,0)} = 2 + X` (`zzPoly_benzene`): the constant coefficient $2$ counts the two Kekulé structures, and the linear coefficient $1$ counts the single Clar cover whose selection $S$ is the hexagon itself. Equivalently $ZZ(\{(0,0)\};1) = 3$: a single ring has exactly one Clar cover containing the six-membered ring and three Clar covers in total.
   - A catacondensed system is characterised by its dual graph being a tree (`catacondensedTree_iff_dual_isTree`), with $|V| = 4h + 2$ vertices and $|E| = 5h + 1$ edges for $h$ hexagons (`IsCatacondensedTree.counts`); every catacondensed system is a benzenoid (`IsCatacondensedTree.isBenzenoid`).

2. **Unbounded failure of log-concavity** (`HexagonalSystems/UnboundedLogConcavityFailure.lean`)
   - The explicit planar comb family `combSystem k` ($18k+4$ hexagons, benzenoid, catacondensed, Kekuléan) has ZZ polynomial `combTransfer k` with
     $$c_{9k+1} \ge (5\cdot 2^k - 4)^3, \qquad c_{9k+2} + 9k + 39 = 45\cdot 2^k, \qquad c_{9k+3} = 1 .$$
   - Consequently, for every bound $M$ there is a benzenoid $H$ and an index $m > 0$ with $c_{m-1}c_{m+1} > M\,c_m^2$ (`zz_log_concavity_unbounded_failure`), and in particular the ZZ polynomial of a benzenoid need not be log-concave (`zz_log_concavity_false`). The adjacent-ratio defect is unbounded, so no uniform log-concavity constant can hold on the class of all benzenoids.

3. **Right-half antitonicity for every catacondensed system** (`HexagonalSystems/RightHalfMonotone.lean`, `Catacondensed/Applications.lean`)
   - Precisely (`right_half_antitone`): for $p \in \mathbb{N}[X]$ with $\deg p \le 2k+1$, the coefficients $c_j = [X^j]\,p(X+1)$ of the **translated** polynomial $p(X+1)$ satisfy $c_{k+1} \le c_k$. The $c_j$ are the coefficients of $p(X+1)$, i.e. $c_j = \sum_{i} [X^i]\,p(X)\binom{i}{j}$, and not the coefficients $[X^j]\,p(X)$ of the original $p$. Applied through the block-graph identity this gives, unconditionally and for every ring count,
     $$c_{k+1} \le c_k \quad\text{whenever } \deg ZZ(H;\cdot) \le 2k+1$$
     for every catacondensed $H$ (`catacondensed_right_half_antitone`).

4. **Block-graph identity for all catacondensed systems** (`BlockGraph/`)
   - A constructive grammar enumerates the whole catacondensed class without any `AlternatingSides` restriction (`catacondensed_grammar_complete`), each shape carrying a block graph with one vertex per hexagon (`isBlockGraph`, membership lists of size at most three).
   - **Identity:** for every catacondensed $H$ there is a finite block graph $B$ with $|V(B)| = |H|$ and
     $$ZZ(H; X) = I(B; X+1),$$
     where $I$ is the independence polynomial (`catacondensed_zzPoly_eq_blockGraph_indepPoly_shift`); under alternating sides the same statement is obtained from the bijection `clarCoverEquiv`, which pairs every Clar cover with a pair $(J, S)$ consisting of an **independent set $J$ of faces of the dual graph together with a marked subset $S \subseteq J$** (the marked faces $S$ are the selected hexagons, the faces $J \setminus S$ are the flipped ones; `clarCoverPairEquiv`, `clarCoverPairEquiv_marks`). Summing $X^{|S|}$ over all subsets $S$ of a fixed $J$ produces $(1+X)^{|J|}$, which is precisely why the shift $X \mapsto X+1$ appears in the identity (`zzPoly_eq_indepPoly_shift`).
   - Linear acenes satisfy $ZZ(\text{acene } n; X) = (n+1) + nX$ (`acene_zzPoly`), anthracene gives $4 + 3X$ (`anthracene_zzPoly`), and the six-hexagon system `hex6Counterexample` has $ZZ = 22 + 43X + 30X^2 + 9X^3 + X^4$ with no positive integer vertex-weighted forest realisation (`no_positive_weighted_forest_for_hex6`).

5. **Unconditional weak unimodality on small orders and for acenes** (`ShiftedUnimodality/Statements.lean`, `Catacondensed/Applications.lean`)
   - Every simple graph on at most $24$ vertices has weakly unimodal shifted independence polynomial $I(G; X+1)$ (`small_graph_unimodal`); by the block-graph identity every catacondensed system with at most $24$ hexagons is weakly unimodal (`catacondensed_small_unimodal`) and has no interior valley (`catacondensed_small_no_valley`), and every acene is unimodal for all $n$ (`acene_zzPoly_unimodal`).

6. **Darroch mode bound and unconditional catacondensed unimodality** (`DarrochAndPinned/`, `UnconditionalCatacondensed/`)
   - The Poisson–binomial mode bound of Darroch (1964) is proved outright for products of the clique factors `linearFactor m = 1 + m(1+X)` that the suite uses, i.e. for $\prod_i \bigl(1 + m_i(1+X)\bigr)$ — note the factor is $1 + m_i(1+X)$, not $1 + m_i X$. Its coefficient sequence $v$ admits a first mode $h$: $v_j < v_h$ for every $j < h$, $v_j \le v_h$ for every $j$, and the one-sided mean bound $h - 1 < \sum_i \frac{m_i}{1 + 2m_i}$ holds, with $\frac{m_i}{1+2m_i}$ the `weight` of the clique size $m_i$ (`darrochModeBound_holds`). This eliminates the `DarrochModeBound` hypothesis from the upstream assembly, yielding the frozen two-hypothesis interface `general_catacondensed_zzPoly_unimodal_two_hypotheses` (`DarrochAndPinned/Statements.lean`) parameterized by `BlockEnclosureCertificateHolds` and `LVZGeneralTheorem56`.
   - **Unconditional kernel discharge (`UnconditionalCatacondensed/`):** both remaining hypotheses are proved outright inside the Lean 4.36.0 kernel — `blockEnclosureCertificateHolds` (`UnconditionalCatacondensed/Certificate.lean`) proves `BlockEnclosureCertificateHolds` across all 18 panels / 9,727 cells, and `lvzGeneralTheorem56_holds` (`UnconditionalCatacondensed/LVZ.lean`) proves `LVZGeneralTheorem56`. Instantiating the frozen interface with both proofs yields the unconditional theorem
     $$ZZ(H; X) \text{ is weakly unimodal for every catacondensed } H$$
     (`catacondensed_zzPoly_unimodal_unconditional` in `UnconditionalCatacondensed/Main.lean`, imported by `Main.lean`), with **no size cap and zero unproved hypotheses**.

7. **Kernel-checked activity table, rational boxes and tail estimates** (`Catacondensed/`)
   - 42 rational rank boxes cover $t \in [4/3, 10/3]$ for ranks $k \in \{1,2,3\}$ (`rank_boxes_cover`, `box_band`): each box's finite rational validity predicate (`RankBox.Valid`) is a kernel-decided finite table check, from which a deductive real-interval proof establishes the pointwise inequality for all real $t \in [b.\mathrm{lo}, b.\mathrm{hi}]$ and all $i \in \mathbb{N}$ (`RankBox.pointwise`, yielding `low_rank_real_unimodal_step` under its explicit calibration and variance-bound hypotheses).
   - The Li–Vallier–Zhang activity table is verified row by row via kernel-decided finite rational table checks: 55 rows, 56 band overlaps and 275 rational rates satisfy all required inequalities (`lvz_table_checks`), while `activity_row_moments` deductively derives per-row real-interval moment bounds (under its explicit $P \ne 0$, `VarianceBands P`, $k \ge 4$, calibration, and row-interval hypotheses) and `certified_variance` and `certified_tail_price` consume `BlockEnclosureCertificateHolds` (now discharged unconditionally by `blockEnclosureCertificateHolds` in `UnconditionalCatacondensed/Certificate.lean`).
   - The mean prefix windows carry explicit hypotheses: `marked_prefix_upper` and `marked_prefix_strict` assume $P \ne 0$ and the full-interval variance bound $\mathrm{Var}_t(P) \le \mu_t(P)$ for every $t \in [1, 4/3]$ (the binder `∀ t ∈ Icc 1 (4/3), variance t P ≤ mean t P`). Under those inputs `marked_prefix_upper` concludes $\mu_{4/3}(P)/4 \le \mu_1(P)/3$, and `marked_prefix_strict` additionally assumes the integer boundary $k + 1 \le \mu_{4/3}(P)/4$ to conclude strict ascent $c_k < c_{k+1}$ for the shifted coefficients $c_j = [X^j]\,P(X+1)$ (weakening $k + 1 \le \mu_{4/3}(P)/4$ to $k \le \mu_{4/3}(P)/4$ fails: $P = 1 + X$ has $\mu_{4/3}(P)/4 = 1/7 > 0$ yet coefficients $2 \to 1$ decrease at $k = 0$). Inclusion coupling (`clique_mark_inclusion_coupling`), clique-partition rank ratios (`clique_partition_rank_ratio`, `clique_partition_mode_tail`) and the straight/angular branch recurrences (`straight_state`, `angular_state`, `tail_merge`) are proved without external certificate hypotheses (under their explicit positivity and activity premises).

8. **Infinite pericondensed family from first principles** (`PericondensedPoset/`, `DarrochAndPinned/`)
   - For every $n$, `pinnedSystem n` is a genuine pericondensed benzenoid with $2n+6$ hexagons and an internal vertex met by three faces (`pinnedSystem_benzenoid`, `pinnedSystem_card`, `pinnedSystem_internal_vertex`, `pinnedSystem_not_catacondensed`), and
     $$ZZ(\text{pinnedSystem } n; X) = (3 + 2X)^2 (2 + X)^n$$
     (`pinnedSystem_zzPoly`, `pinnedSystem_first_principles`), matching the cube polynomial of the associated pinned poset (`pinnedSystem_cubePoly`).
   - After the reverse shift $X \mapsto X-1$ the polynomial is $(1+2X)^2(1+X)^n$; for $n \ge 1$ it has the two distinct roots $-1/2$ and $-1$ and the unshifted polynomial has the two distinct roots $-3/2$ and $-2$ (`pinnedSystem_roots`, which requires $n \ge 1$). At $n = 0$ the shifted polynomial degenerates to $(1+2X)^2$ with the single root $-1/2$. Its variance-to-mean ratio at $t=1$ is
     $$\frac{V_1}{\mu_1} = \frac{9n+16}{18n+48} = \frac12 - \frac{8}{18n+48} \nearrow \frac12$$
     (`pinnedSystem_variance_ratio`, `pinnedSystem_ratio_tendsto`), and at $n = 247$ (500 hexagons) it equals $2239/4494$ (`pinnedSystem_ratio_500`). Each member is log-concave and weakly unimodal.

9. **Finite distributive lattices, $\mathbb{N}^3$ filters and explicit non-unimodal posets** (`PericondensedPoset/`)
   - For every finite poset $P$ the cube polynomial is the shifted antichain polynomial, `cubePoly P = (antichainPoly P).comp (X+1)` (`cubePoly_eq_antichainPoly_shift`). The two polynomials count different objects. The $k$-th coefficient of `antichainPoly` is the number of antichains of size exactly $k$, `(antichainPoly P).coeff k = #{A : Antichain P // A.val.card = k}` (`antichainPoly_coeff`); by contrast the $k$-th coefficient of `cubePoly` is $\sum_A \binom{|A|}{k}$, summed over all antichains $A$ without a size restriction (`cubePoly_coeff`). Positivity of `antichainPoly` holds up to the width (`antichainPoly_coeff_pos_of_le_width`), and the right half of `cubePoly` is strictly decreasing below the width (`cubePoly_right_half_strict_anti`).
   - Order ideals are classified by their maximal elements (`antichainEquivOrderIdeal_spec`), and every Boolean interval of an ideal lattice is of the form $J = I \setminus S$ (`booleanInterval_classification`). The hypothesis `HasN3PrincipalFilters P` states that **every principal filter $\uparrow p$ is order-isomorphic to a finite lower set of $\mathbb{N}^3$** — each `FilterChart p` is an order embedding of $\uparrow p$ onto a range that is lower and finite (`principalFilter_orderIso`). "Every element has at most three upper covers" is a *consequence* of that definition and not its content (`upper_cover_degree_le_three`). Under this hypothesis closed intervals are products of three chains (`closedInterval_product_of_chains`), the gated-chain lower bound $|C|\cdot|A| + 1 \le |P|$ holds (`gated_chain_antichain_card_bound`), and for $L, w \ge 2$ no order-convex subset of $P$ is order-isomorphic to the ordinal sum $C_L \oplus A_w$ (`no_order_convex_ordinal_sum_iso`, with the hypotheses $2 \le L$ and $2 \le w$ as explicit binders).
   - Two explicit counterexamples show that weak unimodality is **not** automatic on the wider class of general finite posets; both are built directly as poset spines, and neither is claimed to satisfy `HasN3PrincipalFilters` or to arise from a benzenoid system. The first, `posetC2305A9`, is the ordinal sum $C_{2305} \oplus A_9$ of a 2305-element chain with a 9-element antichain — its top chain element has nine upper covers — and its `cubePoly` coefficients satisfy $4609 > 4608 < 5376$. The second, `posetCombTree3073`, has lower cover degree $\le 1$ and upper cover degree $\le 2$, with $6401 > 6400 < 7168$ (`not_weaklyUnimodal_cubePoly_C2305A9`, `not_weaklyUnimodal_cubePoly_combTree3073`).

---

## Scope and Trust Boundary

The suite deliberately separates what is proved unconditionally inside the Lean kernel from what is carried as an explicit hypothesis.

**Unconditionally kernel-verified (no hypotheses beyond the stated binders):** the hexagonal-lattice model and Clar-cover definition, `zzPoly_benzene`, the catacondensed grammar and the block-graph identity $ZZ(H;X) = I(B(H); X+1)$ for all catacondensed $H$, `acene_zzPoly` and `anthracene_zzPoly`, the weighted-forest obstruction for the six-hexagon system, the unbounded log-concavity failure, right-half antitonicity for all catacondensed systems, weak unimodality for all graphs with at most $24$ vertices and hence for all catacondensed systems with at most $24$ hexagons, the Darroch mode bound, the full activity table and 42 rational boxes, the 18-panel / 9,727-cell block-enclosure certificate (`blockEnclosureCertificateHolds`), the zero-offset Li–Vallier–Zhang no-valley theorem (`lvzGeneralTheorem56_holds`), **unconditional weak unimodality for every catacondensed benzenoid system** (`catacondensed_zzPoly_unimodal_unconditional`, zero size cap and zero unproved hypotheses), the pinned poset and pinned benzenoid families with their exact ZZ polynomials, roots, moments and ratio limit, and the two explicit non-unimodal posets.

**Discharged hypotheses of the general catacondensed theorem (`UnconditionalCatacondensed/`).** The frozen modular interface `general_catacondensed_zzPoly_unimodal_two_hypotheses` in `DarrochAndPinned/Statements.lean` retains its two explicit binders (`BlockEnclosureCertificateHolds` and `LVZGeneralTheorem56`) verbatim, and **both hypotheses are now discharged unconditionally inside the Lean 4.36.0 kernel**:

1. `BlockEnclosureCertificateHolds` — proved outright by `blockEnclosureCertificateHolds` (`UnconditionalCatacondensed/Certificate.lean`). Inside the kernel, `Published.lean` and `Metadata.lean` decode `Catacondensed/EnclosureData.lean` into the 18 panels (`panels`) and verify all 9,727 cells (17 variance panels with 8,737 cells and 1 tail panel with 990 cells), strict positivity (`positive`), and full variance-band / tail coverage (`coverage`, `tail_coverage`). Per-panel closure `SlabClosed` (`panel0_closed`–`panel17_closed`) is proved across all 18 panels via adaptive interval-arithmetic branch-and-bound proof trees (`Verify*.lean`, `Prove.lean`, `Build.lean`, `Assembly.lean`, `Local.lean`, `Rules.lean`) reducing every leaf to kernel conversion (`Eq.refl`, zero `native_decide`).
2. `LVZGeneralTheorem56` — proved outright by `lvzGeneralTheorem56_holds` (`UnconditionalCatacondensed/LVZ.lean`), establishing the zero-offset specialization of Theorem 5.6 of Li–Vallier–Zhang (2026) via an 8-zone activity partition (`ActivityCover.lean`), ten kernel-decided finite rank-box covers for $4 \le i + 1 < 14$ (`Rank4.lean`–`Rank13.lean`), and a 34-box high-rank cover paired with a uniform pointwise quadratic lower bound for $i + 1 \ge 14$ (`LargeCover.lean`, `Quadratic.lean`, `Binomial.lean`).

Instantiating `general_catacondensed_zzPoly_unimodal_two_hypotheses` with `blockEnclosureCertificateHolds` and `lvzGeneralTheorem56_holds` yields `catacondensed_zzPoly_unimodal_unconditional` (`UnconditionalCatacondensed/Main.lean`, re-exported through `Conjectures/ZZUnimodality/Main.lean`).

**The forest route (archived companion interface).** The `ShiftedUnimodality` interface retains a companion route with the same shape of conclusion and different explicit inputs: `forest_shift_unimodal` takes an acyclic graph $G$, `LVZBridgeHypotheses G ac` and `BoxCertificateHolds`; `sellitto_C52_unimodal` and `comb_unimodal` take `LVZBridgeHypotheses` and `BoxCertificateHolds`; and `catacondensed_unimodal` on that route takes `LVZBridgeHypotheses` and `BoxCertificateHolds` **together with the restriction `AlternatingSides H`**. Neither input in that companion interface is discharged in the kernel; it is kept as an archived alternative route and is superseded on all catacondensed systems by `catacondensed_zzPoly_unimodal_unconditional`.

**What is not claimed.** The ZZ unimodality conjecture for **general pericondensed benzenoid systems remains open**; this suite proves weak unimodality unconditionally for every catacondensed benzenoid (`catacondensed_zzPoly_unimodal_unconditional`) and for an infinite pericondensed family (`pinnedSystem`), refutes log-concavity unboundedly (`combSystem`), and proves no general pericondensed unimodality theorem.

**Counts.** The full suite comprises **179 root-buildable Lean 4 modules**: **84 base modules** (of which `formalization.yaml` registers **10 base entry modules** exporting **86 representative declarations** — the four frozen `Statements` interfaces [70 declarations] together with the block-graph identity, the unbounded log-concavity family, the Clar-cover bijection, the weighted-forest obstruction, the benzenoid primitives and the right-half lemma) extended by **95 modules** (`3,373` lines, `1,713` non-`unsafe` Lean kernel environment constants [`1,709` `safe` + `4` `partial`, out of `1,745` total under `Conjectures.ZZUnimodality.Main`] audited by `Lean.collectAxioms` with `nonstandard = 0`) in `UnconditionalCatacondensed/`, exporting `catacondensed_zzPoly_unimodal_unconditional` (not yet added to the frozen 86-declaration base catalog in `formalization.yaml`).

---

## Directory Layout

| Path | Contents | Lean Modules | Registered / Headline Exports |
|---|---|---:|---|
| [`HexagonalSystems/`](HexagonalSystems/) | Hexagonal-lattice primitives, `IsBenzenoid`, `IsClarCover`, `zzPoly`, right-half antitonicity, Clar-cover/independent-set bijection, unbounded log-concavity failure | 4 | `HexSystem` (2), `RightHalfMonotone` (1), `CatacondensedBijection` (2), `UnboundedLogConcavityFailure` (5) |
| [`BlockGraph/`](BlockGraph/) | Catacondensed grammar, block-graph identity $ZZ(H;X) = I(B(H);X+1)$, acenes, weighted-forest counterexample | 4 | `BlockGraphIdentity` (4), `WeightedForestCounterexample` (2) |
| [`ShiftedUnimodality/`](ShiftedUnimodality/) | Shifted unimodality of forest and graph independence polynomials, small-order theorem, archived LVZ bridge, Sellitto $C_{52}$ system | 18 | `Statements` (7) |
| [`Catacondensed/`](Catacondensed/) | End-to-end catacondensed assembly: 42 rational boxes, activity table, coupling and tail recurrences, enclosure data, frozen statements | 27 | `Statements` (25) |
| [`PericondensedPoset/`](PericondensedPoset/) | Finite distributive lattices, cube/antichain polynomials, $\mathbb{N}^3$ filters, explicit non-unimodal posets, pinned poset family | 15 | `Statements` (28) |
| [`DarrochAndPinned/`](DarrochAndPinned/) | Darroch mode bound, two-hypothesis general catacondensed interface, pinned benzenoid family from first principles | 10 | `Statements` (10) |
| [`Main.lean`](Main.lean) | Root import module for the full suite (base + `UnconditionalCatacondensed.Main`) | 6 entry files at the root | — |
| [`UnconditionalCatacondensed/`](UnconditionalCatacondensed/) | Kernel-verified discharge of `BlockEnclosureCertificateHolds` (18 panels / 9,727 cells) and `LVZGeneralTheorem56`, exporting `catacondensed_zzPoly_unimodal_unconditional` | 95 | `Main` (`catacondensed_zzPoly_unimodal_unconditional`; outside frozen 86 base catalog) |
| **Total** | | **179** | **10 base entry modules / 86 catalog declarations + unconditional closure** |

---

## Reproduction & Verification

From the root of the `FormalChem-Research` repository (with `elan` selecting `leanprover/lean4:v4.36.0` and precompiled Mathlib `v4.36.0` oleans fetched via `lake exe cache get`):

```bash
# Build the full suite entry point (base suite + unconditional catacondensed closure)
lake build Conjectures.ZZUnimodality.Main

# Build the unconditional catacondensed entry point directly
lake build Conjectures.ZZUnimodality.UnconditionalCatacondensed.Main

# Verify the repository statement-lock hashes
python3 -B scripts/check_statement_hashes.py
```

Every declaration in both the 84-module base suite and the 95-module `UnconditionalCatacondensed/` closure passes the `standard_only` axiom profile, which rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` and any axiom outside `{propext, Classical.choice, Quot.sound}` (`nonstandard = 0`).

---

## References

- H. Zhang and F. Zhang, *The Clar covering polynomial of hexagonal systems I*, Discrete Appl. Math. **69** (1996), 147–167.
- J. N. Darroch, *On the distribution of the number of successes in independent trials*, Ann. Math. Statist. **35** (1964), 1317–1321.
- Wei Li, Kevin Vallier, and Tong Zhang, *Unimodality of Forest Independence Polynomials*, [arXiv:2610.07943](https://arxiv.org/abs/2610.07943) (2026), Theorem 5.6.
- I. Gutman and S. J. Cyvin, *Introduction to the Theory of Benzenoid Hydrocarbons*, Springer, 1989.

## License

Released under the [Apache-2.0](../../../LICENSE) license as part of `FormalChem`.

## Attribution

Contributors: Gemini, Claude, GPT, Keqin Hu (Oasis Era, `hkq@lvzhou.tech`). Human academic responsibility: Keqin Hu.

