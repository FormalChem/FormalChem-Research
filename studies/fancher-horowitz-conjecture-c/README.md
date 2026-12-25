# Circulation Minimax Duality, All-$N$ Binary Cuts, and the Complete Five-State Solution of the Fancher–Horowitz Conjecture C

Circulation minimax duality reduces fixed-$(W,d)$ Conjecture C to a single-family adaptive bound on the circulation polytope and to a sparse spanning support with at most $2N-2$ arcs; a zero-weight sink-component induction proves the mixed binary-cut potential for every finite strongly connected digraph and every cut (all $2^N-2$ binary cuts); and a kernel-checked census of $34{,}059$ labelled / $306$ orbital five-state sparse digraphs settles Conjecture C, its adjoint form, and Eq. (8) unconditionally for every $N\le5$.

- **Domain (chemlib):** `StatisticalMechanics`
- **Verification:** Full Lean Kernel + clearly separated external exact certificates
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (22 pages) · [`paper/main.tex`](paper/main.tex) · [`paper/references.bib`](paper/references.bib)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/)
- **Predecessor study:** [`studies/fancher-horowitz-tur/`](../fancher-horowitz-tur/) (Study #20)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)

## Key result

This study extends Study #20 with **66 new Lean 4 modules (15,814 lines, 544 public theorem declarations)** in five batches, bringing `lean/Conjectures/FancherHorowitz/` to **126 files, 40,832 lines, and 1,006 source-level theorem declarations** under the standard axioms `{propext, Classical.choice, Quot.sound}` (zero `sorry`, zero `native_decide`, zero custom axioms). The main theorems are:

1. **Fixed-circulation reverse minimax duality and sparse reduction** (`FixedWDAndSI1/QAdaptive.lean` + `QAdaptive/{Cycle,Flow,Reduction,Sparse}.lean`; 5 files, 1,051 lines).
   - For fixed $(v,d)$, the universal positive-rate adjoint bound is equivalent to the adaptive single-family bound on the normalized circulation polytope, to a single rate-independent mixture $\theta\in\Delta(\mathcal{U}(G))$ with a Bellman–Ford potential $\varphi$ satisfying the arc obstacle inequality, and to an arc-wise mixture condition that eliminates $d$ (Theorem 2.4; its weight $\theta(q,v)$ may depend on the fixed circulation $q$ and potential $v$); nonnegative rates are covered too. Here the rate-independent $\theta,\varphi$ apply to the fixed-$(v,d)$ formulation, and the minimax is over the fixed circulation and potential.
   - Every simple directed cycle has one zero-energy family for its entire ray, uniformly in the potential and data.
   - Every counterexample restricts to a spanning strongly connected support with at most $2N-2$ positive arcs and an independent flow support; combined with the all-$N$ $K_4$-minor theorem of Study #20, any remaining counterexample carries a $K_4$ minor.
2. **Pure bipartite bounded-head reduction and Gate 2** (`BipartiteCutMin3.lean` + `BipartiteGate2/{Bounded,Certificates,Completion,Dual,Embedding,Localization,Relay,Thin,Transfer,Transport}.lean`; 11 files, 1,953 lines).
   - For arbitrary left side size $k$: `MixedAt k ↔ BoundedHead k (4*k-3)`; in particular `MixedAt 3 ↔ BoundedHead 3 9`.
   - A purely combinatorial obstruction shape and cycle-cover filter for $k=3$; and the unconditional unique-predecessor single-family theorem `bipartite_unique_in_eq8` (arbitrary $N$ and side sizes).
3. **Zero-weight sink-component induction: all-$N$ binary cuts** (`BipartiteCutMin3Complete.lean` + `BipartiteGate2/FiniteCover3/{Potential,Relabel,Shift,TightExit}.lean`; 5 files, 600 lines).
   - `mixed_of_connected`: every finite strongly connected digraph, every cut $S\subseteq V$, and every data $d$ admit a rate-independent $\theta\in\Delta(\mathcal{U}(G))$ and potential $\psi$ satisfying the mixed binary-cut potential.
   - `bounded_head_three_nine_unconditional`, `mixed_at_three_unconditional`, `bipartite_three_eq8_unconditional`: the $k=3$ bounded test is unconditional, replacing the previously external $53{,}717$-class cover by zero enumeration templates.
4. **Complete five-state solution** (`FixedWDAndSI1/N5CompleteC.lean` + `N5CompleteC/*.lean`; 38 files, 11,213 lines).
   - `conjectureC_all_n5_stronglyConnected`, `conjectureC_all_le5_stronglyConnected`, `globalAdjointBound_all_n5_stronglyConnected`, `eq8_all_n5_stronglyConnected`: Conjecture C, the global adjoint bound, and Eq. (8) hold for every loopless strongly connected digraph on $N\le5$ states.
   - The exact census contains $34{,}059$ labelled strongly connected $5$-vertex digraphs with $m\le8$ arcs and $306$ $S_5$-orbits; $10$ orbits are excluded by rank obstructions (no independent flow support) and $62/62$ eligible orbits are certified in the kernel, including hard orbits $293$ and $300$ (orbit $305$ is regular).
   - Strict dimension separation: rate-only A/B fail at $N=5$ (Study #20), while fixed-$(W,d)$ C holds for all $N\le5$.
5. **All-$N$ multilevel extensions** (`AllNConjectureC.lean` + `AllNConjectureC/{Aligned,Harmonic,LevelShift,LocalSupport,Marginals,Paths}.lean`; 7 files, 997 lines).
   - `all_n_all_binary_cuts_eq8`: all $2^N-2$ nontrivial binary cuts at every $N$; `all_n_cycle_aligned_eq8`: arbitrary vertex potentials aligned on cycles; `conjectureC_all_N_one_row`: one nonconstant outgoing row; `source_marginals`: one rate-dependent mixture reproduces all outgoing edge marginals from a fixed source simultaneously for every root; `local_support_bound`: $|s|+2\le|A|+|B|$ for the tail-filtered arc set $s=\{e\in\mathrm{supp}\,q : e_1\in B\}$ and $A=B\cup\pi_2(s)$.
   - Quantifier order: for the all-$N$ binary-cut and cycle-aligned theorems the mixture $\theta$ and potential $\psi$ are independent of the rates $W$; the single-source mixture of `source_marginals` depends on $(W,x)$; the witnessing dominant family in Eq. (8) may depend on $W$ (it is not a single family for all rates; witness $\alpha$ may depend on $W$ and on the observed data). Theorem 2.4's arc-mixture weight may depend on $(q,v)$.

**External exact evidence (not Lean, not distributed in the repository; status `partial`).** For six states with at most $10$ arcs, there are $7{,}520$ strongly connected $S_6$-classes; $3{,}608$ have a $K_4$ minor, and $844$ of those are excluded by the local support bound. Of the remaining $2{,}764$ candidates, external exact certificates cover $2{,}201$ for all positive rates ($21/21$ at $m=8$, $393/393$ at $m=9$, $1{,}787/2{,}350$ at $m=10$), leaving $563$ ten-arc classes open. Exact replays ($100{,}768$ data-direction tests and $14{,}136$ circulation-direction tests) find zero negative instances. On the nine-arc six-state class $1722$ (underlying undirected graph $K_{3,3}$, which contains a $K_4$ subdivision but is not itself one; it is covered externally by a nine-arc rate-cone certificate), all $7{,}200$ stepwise nonnegative exit-shift paths either dead-end ($4{,}320$) or terminate with negative energy ($2{,}880$: $-66$ or $-10$); this is an obstruction to the direct exit-shift strategy, not a counterexample to Conjecture C. All $563$ remaining open classes are ten-arc.

## Verify

```bash
# Build the five new batches (CPU only, Lean 4.36.0 / Mathlib v4.36.0)
lake build Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive \
  Conjectures.FancherHorowitz.BipartiteCutMin3 \
  Conjectures.FancherHorowitz.BipartiteCutMin3Complete \
  Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC \
  Conjectures.FancherHorowitz.AllNConjectureC

# Axiom-profile audits, grouped by the module that owns each declaration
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
```

Live audit line recorded for the final batch: `Lean.collectAxioms modules=126 unique=7883 AllNConjectureC=62 union=[Quot.sound, Classical.choice, propext] nonstandard=0`.

## Page guide (22-page PDF)

| Content | Page |
|---|---|
| Title, abstract, verification box | 1 |
| Section 1 (introduction and main results) | 2–3 |
| Section 2 (circulation minimax, cycle rays, sparse reduction) | 3–8 |
| Figure 1 (state/potential landscape; proof pipeline); Table 1 (master summary) | 4 |
| Section 3 (bounded-head reduction, Gate 2, unique predecessors) | 8–9 |
| Section 4 (zero-weight sink induction, all-$N$ binary cuts) | 9–12 |
| Figure 2 (proof mechanisms) | 12 |
| Section 5 (complete five-state solution); Theorem 5.1 | 12–14 |
| Section 6 (all-$N$ cycle-aligned, marginals, local support) | 14–16 |
| Section 7 (external six-state evidence); Figure 3 | 16–17 |
| Section 8 (discussion and open problems) | 17–18 |
| Section 9 (Verification and Artifacts; Tables 2–3) | 18–20 |
| References | 21–22 |

## Contents

- `paper/` — 22-page manuscript source, bibliography, vector figures (`paper/figures/`), and compiled `main.pdf`.
- **Trust boundary:** all kernel statements are proved in Lean 4.36.0 with the standard axiom base only; all six-state census data, coverage numbers ($2{,}201/2{,}764$), the $563$ open classes, and the $7{,}200$-path obstruction are external exact-arithmetic results, clearly labelled as such and not part of the kernel proofs.

## See also

- Predecessor: [`studies/fancher-horowitz-tur/`](../fancher-horowitz-tur/) (Study #20)
- Lean sources: [`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/)
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
