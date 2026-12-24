# Enzymatic Chemical Reaction Network Conjectures (`EnzymeCRNT`)

This directory contains a complete, unconditional, kernel-verified Lean 4 formalization suite settling two recent open conjectures in enzymatic chemical reaction network theory (CRNT):

1. **Joshi–Nguyen Conjecture 9.1 (`arXiv:2611.02523v1`)** — complete characterization of global convergence vs. non-convergence on arbitrary-length Henri–Michaelis–Menten (HMM) substrate transformation cycles with enzyme-free steps allowed (`joshi_nguyen_conjecture_9_1_iff`).
2. **Vassena Conjecture 3.1 (`arXiv:2608.27081v2`)** — unconditional 16-parameter Hurwitz stability of the reduced Jacobian $G_{\mathrm{red}}(\mathbf{p})$ of the sequential and distributive dual futile cycle whenever $\det G_{\mathrm{red}}(\mathbf{p}) > 0$ (`vassena_conjecture_3_1`, `vassena_conjecture_3_1_eigenvalue`).
3. **Dual futile cycle network bridge** — the reduced Jacobian of the twelve-reaction network equals $G_{\mathrm{red}}(\mathbf{p})$ for every rate law satisfying `HasResponse r x p` (reactant partials $\mathbf{p}$ and zero non-reactant directional derivatives), so Vassena Conjecture 3.1 transfers to the network Jacobian (`jacobian_eq`, `cycle_hurwitz`, `realized_conjecture`).

> **Verification Status (`Lean 4.36.0` / `Mathlib v4.36.0`):** **87 proof modules** (**268,355 lines**: the 85 modules imported by the four headline theorems plus the 2 network-bridge modules) compiling to fresh `.olean` artifacts with **zero custom axioms or model assumptions**, and transitive axiom closure strictly equal to **`[propext, Classical.choice, Quot.sound]`**.

### Quick Navigation

- **Companion Paper:** [`paper/main.tex`](../../../studies/enzyme-crnt/paper/main.tex), [`paper/references.bib`](../../../studies/enzyme-crnt/paper/references.bib) (compile to `paper/main.pdf` via `tectonic main.tex` in `paper/`)
- **Mathematical Reading Guide:** [`docs/DERIVATION.md`](../../../studies/enzyme-crnt/evidence/docs/DERIVATION.md) — GitHub-native walk-through of both complete proofs and their Lean counterparts
- **Lean 4 Sources:** [`Conjectures/EnzymeCRNT/`](.)
- **Primary Literature Extracts:** [`sources/`](../../../studies/enzyme-crnt/evidence/sources/)

---

## Formal Proved Results

### 1. Joshi–Nguyen Conjecture 9.1 (`JoshiNguyenConj91Full.lean`)

For any cycle length $m \ge 1$, enzyme count $r \ge 0$, and arbitrary enzyme assignment $\sigma : \mathrm{Fin}\,m \to \mathrm{Option}(\mathrm{Fin}\,r)$ (without requiring every enzyme label $a \in \mathrm{Fin}\,r$ to be used by a reaction), the exact mass-action network `cycleNetwork m r hm σ` is constructed from first principles via `Chemlib.Kinetics.ReactionNetwork.massActionVF`.

- **Unique positive steady state** (`CycleNetwork.cycleNetwork_existsUnique_posEquilibrium`): for all positive rate constants, every positive stoichiometric compatibility class contains a unique positive equilibrium.
- **Complete equivalence** (`JoshiNguyenConj91Full.joshi_nguyen_conjecture_9_1_iff`): there exist positive rates, a unique positive equilibrium $x^*$ in its positive compatibility class, and a global forward trajectory staying in the closed compatibility class `ClosedCompatClass xStar` that fails to converge to $x^*$ **if and only if** some enzyme $a \in \mathrm{Fin}\,r$ catalyzes at least two steps and fewer than $m$ steps:
  $$\exists a : \mathrm{Fin}\,r,\quad 2 \le \bigl|\{i \in \mathrm{Fin}\,m \mid \sigma(i) = \mathrm{some}\,a\}\bigr| < m.$$
- **Sufficiency (`JoshiNguyenConj91.lean`):** resolves all $m \ge 1$ (including the open $m \ge 4$ regime) with a strictly positive witnessing trajectory via a kernel-checked $5\times 5$ integer Lyapunov witness at $m=3$, $\sigma=(1,1,0)$, singular-perturbation block-shear lifting with an explicit $2\times 2$ fast-block inverse $P_F(\lambda)$, excess-enzyme affine decoupling, and a single-bump Baire-category backward-flow non-convergence theorem.
- **Necessity (`CycleConvergence.lean`):** establishes boundary-to-interior positivity for all $t > 0$ (Lemma 5.11, `solution_pos_of_closedCompatClass`), persistence (`cycleNetwork_clusterPoint_isPos`), Horn–Jackson relative-entropy convergence for single-enzyme cycles (`global_convergence_of_all_same_enzyme`), and maximum-flux monotonicity convergence when each enzyme catalyzes at most one step (`global_convergence_of_at_most_one_per_enzyme`).

### 2. Vassena Conjecture 3.1 (`VassenaConj31.lean`)

For the $6\times 6$ reduced Jacobian $G_{\mathrm{red}}(\mathbf{p})$ of the sequential and distributive dual futile cycle over the **unconstrained 16-dimensional positive orthant** $\mathbf{p} \in \mathbb{R}_{>0}^{16}$ (no mass-action constraints `(MA1)`/`(MA2)`); `DualFutileCycleNetwork.lean` derives this matrix from the twelve-reaction network (Section 3 below):

- **Unconditional Hurwitz stability** (`VassenaConj31.vassena_conjecture_3_1`, `VassenaConj31.vassena_conjecture_3_1_eigenvalue`): for every `AllPositive p` with `0 < (G_red p).det`, every complex root of `charPolyComplex p` (equivalently every complex eigenvalue of `G_red p`) has strictly negative real part.
- **Upper-root inequality** (`VassenaConj31.vassena_conjecture_3_1_R_uPlus_ge_N6`): on the full 1,024-face `CorePositive` cone with `0 ≤ c6 p`, $N_6(\mathbf{p}) \le R(\mathbf{p}, u_+(\mathbf{p}))$.
- **Proof pipeline:**
  1. 15D boundary stability ($v_6 = 0$, $y_{12} = 0$) and unconditional 16D Hurwitz stability of the positive part $g^+(s) = \det(sI_6 - G_{\mathrm{red}}) + N_5 s + N_6$ via a two-branch frequency-domain decomposition (`VassenaBoundary15D.lean`, `VassenaGPlus16D.lean`).
  2. Global 16D slope/gap inequalities ($P_5 N_6 > P_6 N_5$, $\mathfrak{c}_3\Delta_2 > \mathfrak{c}_1^2 \mathfrak{c}_4$), Hermite–Biehler interlacing, imaginary-root localization, and $v_6$-homotopy reduction to $N_6 \le R(u_+)$ (`VassenaReduction16D.lean`, `VassenaFaceCore16D.lean`).
  3. Symmetric 34-face / 17-ray affine-pair recursion tree (`VassenaPolyEngine.lean`, `VassenaRayCerts16D.lean`, `VassenaLeafCerts16D.lean`, `VassenaHalfTree16D.lean`) with 9 half-tree ray certificates, 4 sparse-polynomial leaf certificates, and 2 analytic leaves, splitting the cone at $P_6 = 6N_6$.
  4. Mathlib-free 64-shard pure-kernel computational certificate (`VassenaBandFastCore.lean`, `VassenaBandFastData.lean`, `VassenaBandFastFactorChecks.lean`, `VassenaBandShard00..63.lean`), bridged to the real polynomial semantics via `VassenaBandFastSemantics.lean` and assembled in `VassenaBandCert16D.lean`, proving $D_0^+(\mathbf{p}) + W_0(\mathbf{p})(P_6(\mathbf{p}) - 6N_6(\mathbf{p})) \ge 0$ across 14,590 outer multidegree keys and 1,710,855 expanded monomials with zero negative terms.

### 3. Dual futile cycle network bridge (`DualFutileCycleNetwork.lean`, `DualFutileCycleBridge.lean`)

`DualFutileCycleNetwork.lean` builds the twelve-reaction network (species order $A,B,C,E,F,U,V,X,Y$), its $9\times 12$ stoichiometric matrix checked entry by entry against the reactant and product lists (`stoichiometry`), the ODE `ode r x = N.mulVec (r x)` for an arbitrary rate function `r`, the three conservation laws (`conservation`), and the reduced coordinates $(Q_1,Q_2,U,V,Y,X)$ with an explicit inverse (`coordinates`, `inverse_coordinates`). The kinetic hypotheses are exactly the following two definitions:

- `HasResponse r x p`: for every direction `d` and reaction `j`, `t ↦ r (x + t • d) j` has derivative `response p d j` at `t = 0`. `response` uses only the reactants of reaction `j`, so these are directional derivatives along straight lines and the partial derivatives with respect to non-reactant species vanish.
- `MonotoneRates r`: on the open positive orthant all twelve fluxes are positive and `HasResponse r x p` holds for some `AllPositive p`. Nothing is assumed on the boundary (no zero-rate condition at $x_i = 0$) or outside the orthant.

Proved results:

- `jacobian_eq`: `HasResponse r x p → jacobian r x = G_red p` at any state `x`, with no positivity or steady-state hypothesis; `mass_response`, `mass_jacobian` and `partials_positive` specialize it to mass action.
- `monotone_realization`: for every `AllPositive p`, the power-law rates `powerRates p` satisfy `MonotoneRates`, the all-ones state is a steady state, and the reactant partials there are exactly `p`.
- `mass_steady_iff` (with `steady_constraints`, `mass_realization`): the reactant partials of positive mass-action steady states are exactly the positive `p` satisfying `compatible p`, the two cleared-denominator balance relations that carry the algebraic content of `(MA1)`/`(MA2)`. `mass_steady_not_surjective` exhibits a positive `p` ($u_3 = 2$, all other entries $1$) that no positive mass-action steady state realizes. The description of this set as a 14-dimensional smooth submanifold is not formalized.
- `DualFutileCycleBridge.lean`: `cycle_hurwitz`, `mass_action_hurwitz` and `monotone_cycle_hurwitz` give Hurwitz stability of `jacobian r x` at every admissible state with positive determinant, whether or not that state is a steady state; only `realized_conjecture` asserts a steady state, producing for every `AllPositive p` with `0 < (G_red p).det` a `MonotoneRates` law and a positive `x` with `ode r x = 0`, `jacobian r x = G_red p`, and Hurwitz stability.

---

## Directory and Module Layout

| Component | Files | Lines | Key Modules / Entry Points |
|---|---:|---:|---|
| Joshi–Nguyen Conjecture 9.1 | 7 | 4,340 | `CycleNetwork`, `MatrixLifting`, `LyapunovInstability`, `LyapunovLifting`, `JoshiNguyenConj91`, `CycleConvergence`, `JoshiNguyenConj91Full` |
| Vassena Conjecture 3.1 (core) | 14 | 33,038 | `VassenaBoundary15D`, `VassenaGPlus16D`, `VassenaReduction16D`, `VassenaFaceCore16D`, `VassenaPolyEngine`, `VassenaRayCerts16D`, `VassenaLeafCerts16D`, `VassenaHalfTree16D`, `VassenaBandFast*`, `VassenaBandCert16D`, `VassenaConj31` |
| Vassena Conjecture 3.1 (band shards) | 64 | 230,602 | `VassenaBandShard00.lean`–`VassenaBandShard63.lean` (1,746–5,812 lines each; 4.98 CPU-hours total; peak RSS $\le 2.03$~GiB/shard) |
| Dual futile cycle network bridge | 2 | 375 | `DualFutileCycleNetwork`, `DualFutileCycleBridge` |
| **Proof modules** | **87** | **268,355** | All 87 `.olean` modules verified with standard axioms only |
| Historical offline generator | 1 | 207 | `VassenaBandFastGen.lean` (unimported, outside proof closure) |
| Documentation & Paper | — | — | [`paper/main.tex`](../../../studies/enzyme-crnt/paper/main.tex), [`paper/references.bib`](../../../studies/enzyme-crnt/paper/references.bib) (`paper/main.pdf` compiled via `tectonic main.tex`), [`docs/DERIVATION.md`](../../../studies/enzyme-crnt/evidence/docs/DERIVATION.md), [`README.md`](README.md) |

---

## Theorem Mapping & Axiom Audit

| Top-level Theorem | Module (`Conjectures.EnzymeCRNT.*`) | Axioms |
|---|---|---|
| `joshi_nguyen_conjecture_9_1_iff` | `JoshiNguyenConj91Full` | `[propext, Classical.choice, Quot.sound]` |
| `vassena_conjecture_3_1` | `VassenaConj31` | `[propext, Classical.choice, Quot.sound]` |
| `vassena_conjecture_3_1_eigenvalue` | `VassenaConj31` | `[propext, Classical.choice, Quot.sound]` |
| `vassena_conjecture_3_1_R_uPlus_ge_N6` | `VassenaConj31` | `[propext, Classical.choice, Quot.sound]` |
| 15 public theorems (`stoichiometry` … `mass_steady_not_surjective`) | `DualFutileCycleNetwork` | `[propext, Classical.choice, Quot.sound]` |
| `cycle_hurwitz`, `mass_action_hurwitz`, `monotone_cycle_hurwitz`, `realized_conjecture` | `DualFutileCycleBridge` | `[propext, Classical.choice, Quot.sound]` |

---

## Reproduction & Verification

Run the following CPU-only commands from the repository root (`leanprover/lean4:v4.36.0`, `Mathlib v4.36.0`):

```bash
BASE="lean/Conjectures/EnzymeCRNT"
OUT=".lake/build/lib/lean/Conjectures/EnzymeCRNT"

# 1. Build the shared reaction-network and dynamics library
export LEAN_NUM_THREADS=2
lake build +Chemlib.Dynamics.Flow
mkdir -p "$OUT"

# 2. Build Joshi–Nguyen Conjecture 9.1 (7 modules) and Vassena Conjecture 3.1 prerequisites (12 modules)
for mod in \
  MatrixLifting LyapunovInstability CycleNetwork LyapunovLifting \
  JoshiNguyenConj91 CycleConvergence JoshiNguyenConj91Full \
  VassenaBoundary15D VassenaGPlus16D VassenaReduction16D VassenaFaceCore16D \
  VassenaPolyEngine VassenaRayCerts16D VassenaLeafCerts16D VassenaHalfTree16D \
  VassenaBandFastCore VassenaBandFastSemantics VassenaBandFastData VassenaBandFastFactorChecks; do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$OUT/${mod}.olean" "$BASE/${mod}.lean"
done

# 3. Build the 64 band-certificate shards
for n in $(seq -w 0 63); do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$OUT/VassenaBandShard${n}.olean" "$BASE/VassenaBandShard${n}.lean"
done

# 4. Build final band assembly and Vassena Conjecture 3.1
for mod in VassenaBandCert16D VassenaConj31; do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$OUT/${mod}.olean" "$BASE/${mod}.lean"
done

# 5. Build the dual futile cycle network bridge
for mod in DualFutileCycleNetwork DualFutileCycleBridge; do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$OUT/${mod}.olean" "$BASE/${mod}.lean"
done

# 6. Audit transitive axioms; every line must report [propext, Classical.choice, Quot.sound]
./scripts/verify_axioms.sh --profile standard_only Conjectures.EnzymeCRNT.JoshiNguyenConj91Full \
  joshi_nguyen_conjecture_9_1_iff
./scripts/verify_axioms.sh --profile standard_only Conjectures.EnzymeCRNT.VassenaConj31 \
  vassena_conjecture_3_1 vassena_conjecture_3_1_eigenvalue vassena_conjecture_3_1_R_uPlus_ge_N6
./scripts/verify_axioms.sh --profile standard_only Conjectures.EnzymeCRNT.DualFutileCycleNetwork \
  stoichiometry coordinates inverse_coordinates conservation reduced_derivative jacobian_eq \
  mass_flux mass_response mass_jacobian partials_positive steady_constraints mass_realization \
  mass_steady_iff monotone_realization mass_steady_not_surjective
./scripts/verify_axioms.sh --profile standard_only Conjectures.EnzymeCRNT.DualFutileCycleBridge \
  cycle_hurwitz mass_action_hurwitz monotone_cycle_hurwitz realized_conjecture
```

Equivalently, `lake build Conjectures.EnzymeCRNT.JoshiNguyenConj91Full Conjectures.EnzymeCRNT.DualFutileCycleBridge` builds all 87 proof modules with their dependencies. The four audits report `1/1`, `3/3`, `15/15` and `4/4` declarations verified.

*Note on `VassenaBandFastGen.lean`:* Retained only as historical reference and not imported by any proof module; do not run `lean --run VassenaBandFastGen.lean` during clean verification.

---

## References

- Badal Joshi and Tung D. Nguyen, *Substrate hypergraph cycles: unique steady states and persistence for every enzyme assignment; oscillations enabled by enzyme sharing*, [arXiv:2611.02523v1](https://arxiv.org/abs/2611.02523v1) (2026), Section 9, Conjecture 9.1.
- Nicola Vassena, *Sequential and distributive dual futile cycle: Hopf bifurcation can occur under parameter-rich kinetics but cannot occur under mass action kinetics*, [arXiv:2608.27081v2](https://arxiv.org/abs/2608.27081v2) (2026), Section 3, Conjecture 3.1.
- Fritz Horn and Roy Jackson, *General mass action kinetics*, Arch. Rational Mech. Anal. **47** (1972), 81–116.
- Martin Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer, 2019.

## Attribution

Contributors: Keqin Hu (Oasis Era, `hkq@lvzhou.tech`). Human academic responsibility: Keqin Hu.
