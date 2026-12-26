# The Fancher–Horowitz Nonequilibrium Response Conjecture System: Sharp Thresholds, Adjoint Duality, Conjecture C, and Machine-Checked Verification

This consolidated flagship paper unifies the complete Fancher–Horowitz nonequilibrium response conjecture system: the rate-only hierarchy with its two sharp thresholds, the adjoint trilinear duality and binary-cut hierarchy, the fixed-$(W,d)$ Conjecture C theory with its complete five-state solution, and the all-$N$ SI Theorem 1. The native v4 Lean 4 library under `lean/FormalChemResearch/FancherHorowitz/` contains **141 `.lean` modules, 27,072 lines, and 1,282 theorem/lemma declarations** (`112` top-level modules with 22,458 lines plus the 29-module `Certificates/` directory with 4,614 lines) on Lean 4.36.0 / Mathlib v4.36.0 / `chemlib@v0.29.0` / `FormalChem@v0.6.3`. `Audit.lean` audits **349 public declarations**, all under the standard axioms `{propext, Classical.choice, Quot.sound}`.

- **Domain (chemlib):** `StatisticalMechanics`
- **Verification:** Full Lean Kernel + clearly separated external exact certificates
- **Paper:** [`paper/main.pdf`](paper/main.pdf) (41 pages) · [`paper/main.tex`](paper/main.tex) · [`paper/references.bib`](paper/references.bib)
- **Chinese guide:** [`README.zh-CN.md`](README.zh-CN.md)
- **Lean sources:** [`lean/FormalChemResearch/FancherHorowitz/`](../../lean/FormalChemResearch/FancherHorowitz/) (entry points [`Main.lean`](../../lean/FormalChemResearch/FancherHorowitz/Main.lean) and [`Audit.lean`](../../lean/FormalChemResearch/FancherHorowitz/Audit.lean))
- **Tools:** [`studies/fancher-horowitz-tur/tools/`](tools/README.md) (unchanged standalone CPU search scripts)
- **Catalog:** [`docs/CATALOG.md`](../../docs/CATALOG.md)
- **Consolidation provenance:** integrates and supersedes the two earlier FormalChem Research Series preprints Study #20 (aiXiv:2612.09698) and Study #26 (aiXiv:2612.10254); the pre-consolidation snapshot is archived at git tag `v3.1-pre-consolidation-archive`.

## Key results

**Part I — rate-only hierarchy, sharp thresholds, and SI Theorem 1 (Sections 2–5).**
- $\mathrm{A}_{\mathrm{dom}} \implies (\mathrm{A} \iff \mathrm{B}) \subsetneq \mathrm{C}' \implies (\mathrm{C} \iff \text{Eq.\,(8)})$, with identical feasible weight polytopes for uncentered A and centered $d$-independent B on all finite loopless directed (multi)graphs.
- **Sharp state-count threshold ($4 \mid 5$):** A and B hold for every loopless strongly connected multigraph with $N \le 4$ (balanced-flux gauge; $K_4$: $93$ cubic monomials into $78$ strictly dominant families), and fail for every $N \ge 5$ from the minimal $5$-state, $8$-arc witness $G_{5,8}$ (rates in $\{1,2\}^8$, $L_{\mathrm{n5}}(P)=1438/1425$, normalized gap $13/7125$), lifted to all $K_N$. On $G_{5,8}$, $\mathrm{C}'$ and C hold for all $W>0$ and all $d \in \mathbb{R}^8$ (strict separation), while Classwise C is refuted on $H_{5,8}$ (gap $2/13$).
- **Sharp graph-minor threshold ($2 \mid 3$):** $\mathrm{A}_{\mathrm{dom}}$, A, B, C and Eq.\,(8) hold for every $K_4$-minor-free ($\mathrm{tw} \le 2$, series-parallel) multigraph of arbitrary size via the low-degree lemma (Hadwiger 1943; Dirac 1952; Duffin 1965) and double induction; failure occurs at $\mathrm{tw}=3$ already on $G_{5,8}$. Independent all-$N$ proofs cover bidirected cycles $C_N$ ($|\mathcal{U}|=2^{N+1}-N-2$), cacti and detailed balance, single-branching/bicyclic ($\beta_1 \le 2$) multigraphs, generalized theta graphs $\Theta(a_1,\dots,a_k)$ and all $K_{2,k}$.
- **$Q_3$ sensitivity erratum:** the Gray-code $8$-cycle dominant family gives $G_{000}=3$, $G_{111}=4$, covariance $1/4 < 3/4$; finite positive rates approach $\partial_\lambda\langle Q\rangle \to 1/4$ (integer witness $0.25490\ldots < 3/4$).
- **Gibbs classes, exposure equivalence, and all-$N$ SI Theorem 1:** $F(W,d)=\sum_m \nu_m(W)\bar s_m(d)$; non-unique classes $|C_m|\ge2$ are never vertices of $\mathrm{Newt}(\mathcal{Z})$; log-linear rays converge to the uniform face average; the classwise gate and $\mathcal{U}=\mathcal{F}\implies\mathrm{C}$; per-root dominance equals multiset exposure with the same normal; $642/642$ kernel-checked per-root SI-1 certificates across five benchmark graphs ($319{,}464$ families); and $\mathcal{U}(G)=\mathcal{D}(G) \iff$ cyclic-swap-free for every finite directed (multi)graph, with the support bound $|\operatorname{supp}(\sigma)|\le 2N-2$.

**Part II — fixed-$(W,d)$ Conjecture C (Sections 6–11).**
- **Adjoint trilinear collapse and Eq.\,(8):** $(u^\top P(W))_{a\to b}=q_{a\to b}(v_b-v_a)$; strict accretivity, surjectivity onto $\mathbf{1}^\perp$, $\mathrm{C}\iff\text{Eq.\,(8)}$, and the global-$W$ Bellman–Ford/minimax dual. The all-$N$ binary-cut hierarchy covers two-sided and one-sided strongly connected cuts, all singleton cuts, pure bipartite $\min(|L|,|R|)=2$ cuts, Voronoi-SC cuts, and bidirected two-component/$N\le5$ cuts; pointwise GCS is refuted on $K_{2,2}$.
- **Circulation minimax and sparse reduction:** for fixed $(v,d)$, the universal positive-rate adjoint bound $\iff$ the adaptive single-family bound on the normalized circulation polytope $\iff$ one rate-independent mixture $\theta\in\Delta(\mathcal{U}(G))$ plus Bellman–Ford potential $\varphi$; separately, for fixed $(q,v)$, the for-all-$d$ condition $\iff$ an arc-mixture condition with weight $\theta(q,v)$. If a counterexample exists, one exists on a spanning strongly connected support with $\le 2N-2$ arcs, an independent flow support, and a new sparse positive circulation $p$; any such sparse counterexample carries a $K_4$ minor.
- **Bounded-head reduction and Gate 2:** $\mathrm{MixedAt}\,k \iff \mathrm{BoundedHead}\,k\,(4k-3)$ for arbitrary left side size $k$ (for $k=3$: $9$ vertices, a combinatorial obstruction shape, and a cycle-cover filter), proved in `BoundedHead.lean` via `bounded_head`, `all_sides`, and the all-$N$ binary-cut theorem `binary_cuts` (`BinaryCuts.lean`); the unique-predecessor Gate 2 theorem (`unique_in_potential`, `bipartite_unique_in_eq8` in `Relay.lean`) gives an unconditional single-family bound.
- **All-$N$ binary cuts by zero-weight sink-component induction:** a 600-line proof gives, for every finite loopless strongly connected digraph, every cut $S$, and every $d$, rate-independent $\theta\in\Delta(\mathcal{U}(G))$ and $\psi$ satisfying the mixed binary-cut potential; all $2^N-2$ binary cuts hold for every $N$, and $53{,}717$ external bounded-graph classes collapse to $0$ enumeration templates.
- **Complete five-state solution and dimension separation:** Conjecture C, the global adjoint bound and Eq.\,(8) hold unconditionally for every loopless strongly connected digraph with $N\le5$; the kernel census has $34{,}059$ labelled graphs, $306$ $S_5$-orbits, $10$ rank-singular orbits, and $62/62$ eligible orbits certified (including hard orbits $293$ and $300$). Thus rate-only A and B fail at $N=5$ while fixed-$(W,d)$ C holds for all $N\le5$.
- **All-$N$ multilevel extensions:** cycle-aligned potentials for arbitrary vertex potentials $v$; common single-source marginals $P_{r,(x,b)}=\sum_\alpha\theta_\alpha M^\alpha_{r,(x,b)}$ for one $\theta(W,x)$; one-nonconstant-row Conjecture C; local support bound $|s|+2\le|A|+|B|$.

**Part III — external evidence and unified verification (Sections 12–13).**
- **External six-state exact arithmetic (not Lean kernel):** $7{,}520$ strongly connected $S_6$-classes; $3{,}608$ with a $K_4$ minor; $844$ excluded by the local support bound; $2{,}201/2{,}764$ candidates certified for all positive rates ($21/21$ at $m=8$, $393/393$ at $m=9$, $1{,}787/2{,}350$ at $m=10$); $563$ ten-arc classes remain open. Exact replays ($100{,}768+14{,}136$ tests) find zero negative instances. The nine-arc class $1722$ (underlying $K_{3,3}$, containing a $K_4$ subdivision) exhibits a $7{,}200$-path three-level obstruction ($4{,}320$ dead ends; $2{,}880$ terminals at energy $-66$ or $-10$; $13$ unique families, best $+170$), an obstruction to a direct proof strategy, not a counterexample; the class is covered by a separate nine-arc certificate.
- **Unified verification appendix:** 141 modules, 27,072 lines, 1,282 theorem/lemma declarations; `Audit.lean` audits 349 public declarations (all standard axioms, zero `sorry`, zero `native_decide`, zero custom axioms); the library directly consumes upstream `Chemlib.Foundations.MatrixTree`, `Chemlib.StatisticalMechanics.BoltzmannGibbs`, `FormalChem.Foundations.BirkhoffVonNeumann`, and `FormalChem.Composition.MarkovComposition.Processes`.

## Verify

```bash
lake build FormalChemResearch.FancherHorowitz.Main FormalChemResearch.FancherHorowitz.Audit
python3 -B scripts/verify.py fancher-horowitz-tur --in-tree-only
```

`Audit.lean` records 349 `#print axioms` directives covering the audited public declarations (all standard axioms, zero nonstandard axioms). The library lives in the root Lake workspace; the former `FixedWDAndSI1` extension, `BipartiteCutAllN`, `AllNConjectureC`, and the 66-module batches are folded into the single native 141-module library.

## Page guide (41-page PDF)

| Content | Page |
|---|---|
| Title, abstract, verification box | 1–2 |
| Section 1 (introduction, hierarchy, main results); Figure 1; Table 1; Figure 2 | 2–6 (Figure 1 p.4, Table 1 p.5, Figure 2 p.6) |
| Part I; Section 2 (dimension threshold, $G_{5,8}$, strict separation); Figure 3 | 4–8 (Figure 3 p.8) |
| Section 3 (positive families, $K_4$-minor threshold); Figure 4 | 9–12 (Figure 4 p.12) |
| Section 4 (Gibbs classes, exposure, SI Theorem 1); Table 2 | 13–16 (Table 2 p.15) |
| Section 5 ($Q_3$ erratum); Figure 5 | 16–17 (Figure 5 p.16) |
| Part II; Section 6 (adjoint duality, binary cuts, obstructions); Figure 6 | 17–20 (Figure 6 p.18) |
| Section 7 (circulation minimax, cycle rays, sparse reduction) | 21–24 |
| Section 8 (bounded-head reduction, Gate 2) | 25–27 |
| Section 9 (zero-weight sink induction, all-$N$ binary cuts) | 27–29 |
| Section 10 (five-state solution, dimension separation); Figure 7 | 29–32 (Figure 7 p.30) |
| Section 11 (cycle-aligned, marginals, local support) | 32–33 |
| Part III; Section 12 (external six-state evidence); Figure 8 | 34–35 (Figure 8 p.34) |
| Section 13 (unified verification; Tables 3–8) | 35–40 (Tables 3–8 p.37–40) |
| Section 14 (discussion, open problems, acknowledgments) | 38–41 |
| References | 41 |

## Contents

- `paper/` — 41-page consolidated manuscript source (`main.tex`), unified bibliography (`references.bib`), eight vector figures (`paper/figures/`), the series style `formalchem-paper.sty` (byte-identical to `templates/formalchem-paper.sty`), and compiled `main.pdf`.
- `tools/` — standalone CPU search scripts (`fh_d2_conjc_gpu/`, `fh_d2_si1_search/`); see [`tools/README.md`](tools/README.md) for direct script entry points.
- **Trust boundary:** all kernel statements are proved in Lean 4.36.0 with the standard axiom base only; all six-state census data, coverage numbers ($2{,}201/2{,}764$), the $563$ open classes, and the $7{,}200$-path obstruction are external exact-arithmetic results, clearly labelled as such and not part of the kernel proofs. General fixed-$(W,d)$ Conjecture C for $N\ge6$ remains open.

## See also

- Lean sources: [`lean/FormalChemResearch/FancherHorowitz/`](../../lean/FormalChemResearch/FancherHorowitz/)
- Repository overview: [`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- Architecture and reproducibility: [`docs/ARCHITECTURE.md`](../../docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](../../docs/REPRODUCIBILITY.md)
