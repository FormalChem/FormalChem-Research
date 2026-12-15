# A Kernel-Verified Derivation of Two Conjectures in Enzymatic Chemical Reaction Network Theory

*A reading guide to the Lean 4 formalization suite [`EnzymeCRNT/`](..) — written so that a chemist or mathematician can follow both complete proofs on GitHub without opening Lean. See also the accompanying manuscript source [`paper/main.tex`](../paper/main.tex) and bibliography [`paper/references.bib`](../paper/references.bib) (compiled to `paper/main.pdf` via `tectonic main.tex` in `paper/`).*

---

## Executive Summary

Enzymatic reaction networks govern post-translational modification and cellular signaling, yet predicting when a network converges globally to a unique steady state versus when enzyme sharing destabilizes it remains a central challenge of chemical reaction network theory (CRNT). This suite settles **two recent open conjectures unconditionally** inside the Lean 4 kernel (`Lean 4.36.0` / `Mathlib v4.36.0`), across **85 imported proof modules (267,980 lines)**, with strictly standard logical axioms (`{propext, Classical.choice, Quot.sound}`).

1. **Part I — Complete resolution of Joshi–Nguyen Conjecture 9.1 (`arXiv:2611.02523v1`).** For every cycle length $m \ge 1$, enzyme count $r \ge 0$, and arbitrary enzyme assignment $\sigma : \mathrm{Fin}\,m \to \mathrm{Option}(\mathrm{Fin}\,r)$ (without requiring every enzyme label $a \in \mathrm{Fin}\,r$ to be used by a reaction) on a Henri–Michaelis–Menten (HMM) substrate transformation cycle with enzyme-free reactions allowed, the top-level equivalence `joshi_nguyen_conjecture_9_1_iff` proves that some positive rate vector and positive stoichiometric compatibility class admit a global forward trajectory in the closed compatibility class (`ClosedCompatClass`) failing to converge to the unique positive steady state **if and only if** some enzyme catalyzes at least two steps but not all $m$ steps.
   - **Why it was open.** Joshi and Nguyen established necessity for all $m \ge 1$ and sufficiency for $m \le 3$, leaving sufficiency for all $m \ge 4$ open (with numerical instability reported for the $11$ partially shared $m = 4$ patterns).
   - **How we solve all $m \ge 1$ uniformly.** Rather than formalizing high-order Routh–Hurwitz determinants, complex spectral perturbations, Hopf bifurcations, or invariant manifolds, we certify an exact $5\times 5$ integer Lyapunov instability witness at $m = 3$, $\sigma = (1,1,0)$, lift it across arbitrary $m \ge 4$ by a singular-perturbation block-shear transformation with an explicit $2\times 2$ fast-block Lyapunov inverse, extend to arbitrary multi-enzyme assignments by excess-enzyme affine decoupling, and convert any real Lyapunov witness into a strictly positive non-convergent trajectory via a single-bump Baire-category backward-flow theorem.

2. **Part II — Unconditional 16-dimensional proof of Vassena Conjecture 3.1 (`arXiv:2608.27081v2`).** For the $6\times 6$ reduced Jacobian $G_{\mathrm{red}}(\mathbf{p})$ of the sequential and distributive dual futile cycle under general monotone kinetics, `vassena_conjecture_3_1` (and eigenvalue form `vassena_conjecture_3_1_eigenvalue`) proves across the **entire unconstrained 16-dimensional positive orthant** $\mathbf{p} \in \mathbb{R}_{>0}^{16}$ — removing both mass-action constraints `(MA1)` and `(MA2)` — that $\det G_{\mathrm{red}}(\mathbf{p}) > 0$ implies Hurwitz stability of $G_{\mathrm{red}}(\mathbf{p})$.
   - **Why it was open.** Vassena ruled out Hopf bifurcations on the 14-dimensional mass-action submanifold and exhibited a general-kinetics Hopf bifurcation where $\det G_{\mathrm{red}}(\mathbf{p}) < 0$. Expanding Vassena's auxiliary polynomial $\mathcal{T} = P_5\Delta_4 - P_6 B_1^+ - N_5 B_2^+$ directly in $16$ unconstrained variables produces tens of millions of monomials with mixed signs, far beyond direct kernel verification.
   - **How we solve it unconditionally.** We prove Hurwitz stability of the 16-parameter positive part $g^+(s)$ and both 15-dimensional boundaries ($v_6 = 0$, $y_{12} = 0$) via a two-branch frequency-domain decomposition, reduce full stability along a $v_6$-homotopy to the single upper-root inequality $N_6 \le R(u_+)$, decompose the 16D cone via a 34-face / 17-ray symmetric affine-pair recursion tree ($9$ ray certificates, $4$ leaf certificates, plus two analytic leaves), and discharge the remaining global band inequality $D_0^+ + W_0(P_6 - 6N_6) \ge 0$ completely inside the Lean kernel across **64 balanced shards** covering **14,590 outer multidegree keys** and **1,710,855 expanded monomials** with **zero negative coefficients**.

---

## 1. Suite Architecture and Dependency Map

All proof modules live in [`Conjectures/EnzymeCRNT/`](..) and build cleanly on top of `Chemlib` and `Mathlib` without altering any shared library files.

```mermaid
flowchart TD
    subgraph PART1["Part I: Joshi–Nguyen Conjecture 9.1 (7 modules, 4,340 lines)"]
        ML["MatrixLifting.lean: 5x5 base cert, 2x2 P_F, block-shear & affine lifting"]
        CN["CycleNetwork.lean: HMM mass-action ODE, conservation laws, unique steady state"]
        LI["LyapunovInstability.lean: single-bump Baire backward-flow theorem"]
        LL["LyapunovLifting.lean: rotation, binary induction, excess-enzyme decoupling"]
        JN1["JoshiNguyenConj91.lean: sufficiency for all m >= 1"]
        CC["CycleConvergence.lean: Lemma 5.11, persistence, Horn–Jackson & flux convergence"]
        JNF["JoshiNguyenConj91Full.lean: joshi_nguyen_conjecture_9_1_iff"]

        ML --> LL
        CN --> LL
        CN --> JN1
        LL --> JN1
        LI --> JN1
        CN --> CC
        JN1 --> JNF
        CC --> JNF
    end

    subgraph PART2["Part II: Vassena Conjecture 3.1 (78 imported modules, 263,640 lines)"]
        VB["VassenaBoundary15D.lean: G_red, swapParams, 15D boundaries v6=0 & y12=0"]
        VG["VassenaGPlus16D.lean: two-branch identity & 16D Hurwitz stability of g+(s)"]
        VR["VassenaReduction16D.lean: slope/gap bounds, interlacing, v6-homotopy"]
        VF["VassenaFaceCore16D.lean: 1,024 CorePositive faces, cubic leaf, affine-pair rays"]
        VP["VassenaPolyEngine.lean: prime-keyed sparse polynomial engine & W0"]
        VRY["VassenaRayCerts16D.lean: 9 half-tree ray certificates"]
        VLF["VassenaLeafCerts16D.lean: 4 sparse leaf certificates"]
        VHT["VassenaHalfTree16D.lean: 34-face / 17-ray tree & band/non-band split"]
        VFC["VassenaBandFastCore / Semantics / Data / FactorChecks"]
        VSH["VassenaBandShard00..63.lean: 64 pure-kernel shards (1,710,855 terms)"]
        VBC["VassenaBandCert16D.lean: band_poly_nonneg"]
        VC31["VassenaConj31.lean: vassena_conjecture_3_1 & eigenvalue form"]

        VB --> VG --> VR --> VF --> VP
        VP --> VRY --> VHT
        VP --> VLF --> VHT
        VFC --> VSH --> VBC --> VC31
        VHT --> VC31
    end
```

---

## 2. Part I — Joshi–Nguyen Conjecture 9.1 (Arbitrary-Length HMM Transformation Cycles)

### 2.1 First-principles mass-action network (`CycleNetwork.lean`)

Fix a cycle length $m \ge 1$, an enzyme count $r \ge 0$, and an enzyme assignment $\sigma : \mathrm{Fin}\,m \to \mathrm{Option}(\mathrm{Fin}\,r)$, where `some a` assigns free enzyme $E_a$ to step $i$ and `none` designates an enzyme-free HMM step. The reaction network `cycleNetwork m r hm σ` is instantiated directly as a `Chemlib.Kinetics.ReactionNetwork` with:

- **Species (`CycleSpecies m r`)**: substrates $X_i$ (`sub i`), free enzymes $E_a$ (`enz a`), and reaction-specific intermediate complexes $C_i$ (`cmp i`).
- **Reactions (`CycleRxn m`)**: binding (`bind i`, rate $k_i^+$), dissociation (`unbind i`, rate $k_i^-$), and catalysis (`cat i`, rate $k_i$):
  $$X_i + E_a \xrightleftharpoons[k_i^-]{k_i^+} C_i \xrightarrow{k_i} X_{(i+1)\bmod m} + E_a \quad (\sigma(i) = \mathrm{some}\,a),$$
  $$X_i \xrightleftharpoons[k_i^-]{k_i^+} C_i \xrightarrow{k_i} X_{(i+1)\bmod m} \quad (\sigma(i) = \mathrm{none}).$$

Setting $e_{\sigma(i)} = E_a$ for $\sigma(i) = \mathrm{some}\,a$ and $e_{\sigma(i)} = 1$ for $\sigma(i) = \mathrm{none}$, the mass-action vector field `massActionVF` gives (`massActionVF_sub`, `massActionVF_cmp`, `massActionVF_enz`):

$$\dot{x}_i = J_{i-1} - \phi_i, \qquad \dot{c}_i = \phi_i - J_i, \qquad \dot{e}_a = -\sum_{\sigma(i)=\mathrm{some}\,a} \dot{c}_i,$$

where $\phi_i = k_i^+ e_{\sigma(i)} x_i - k_i^- c_i$ (`netBinding` in `CycleConvergence.lean`, built from `bindingFlux` in `CycleNetwork.lean`) and $J_i = k_i c_i$ (`catalytic` in `CycleConvergence.lean`), so that $\dot{c}_i = \phi_i - J_i$ equals `complexFlux`. Because `massActionVF` sums over reaction channels, $m = 1$ and $m = 2$ work uniformly with no special casing. Removing the assumption that every enzyme label $a \in \mathrm{Fin}\,r$ is used by at least one reaction strictly generalizes the published statement: unused enzyme labels have $\dot{e}_a = 0$ and never satisfy the partial-sharing predicate.

**Conservation laws, stoichiometric basis, and unique positive steady state.**
The substrate total $S(u) = \sum_i (x_i + c_i)$ (`substrateTotal`) and enzyme totals $T_a(u) = e_a + \sum_{\sigma(i)=\mathrm{some}\,a} c_i$ (`enzymeTotal`) cut out the $(2m-1)$-dimensional stoichiometric subspace, for which `cycleStoichBasis` exhibits an explicit basis (`rxnVec (bind i)` together with `rxnVec (bind i) + rxnVec (cat i)` for $i < m-1$). Thus `PosCompatClass xStar y` holds if and only if $y > 0$, $S(y) = S(x^*)$, and $T_a(y) = T_a(x^*)$ for all $a$ (`posCompatClass_iff`).

At steady state, all catalytic fluxes share a common throughput $\lambda > 0$:

$$c_i(\lambda) = \frac{\lambda}{k_i}, \qquad e_a(\lambda) = T_a - \lambda A_a, \qquad x_i(\lambda) = \frac{(k_i^- + k_i)\lambda}{k_i k_i^+ e_{\sigma(i)}(\lambda)}, \qquad A_a = \sum_{\sigma(i)=\mathrm{some}\,a} \frac{1}{k_i}.$$

On $(0, \lambda_{\max})$ with $\lambda_{\max} = \min\{T_a/A_a \mid A_a > 0\}$ (or $+\infty$ if no step is enzymatic), $\lambda \mapsto \sum_i (x_i(\lambda) + c_i(\lambda))$ is continuous, strictly increasing, tends to $0$ as $\lambda \to 0^+$, and diverges to $+\infty$ as $\lambda \to \lambda_{\max}^-$. The intermediate value theorem gives existence and uniqueness of the positive steady state in every positive compatibility class (`cycleNetwork_existsUnique_posEquilibrium`).

### 2.2 Necessary direction and closed compatibility classes (`CycleConvergence.lean`)

When no enzyme catalyzes a proper subset of at least two steps, every global forward trajectory in `ClosedCompatClass xStar` — **including trajectories starting on the boundary** — converges to $x^*$ (`cycleNetwork_global_convergence_of_not_shared_closed`). The proof has four pillars:

1. **Compactness and bounded speed** (`closedCompatClass_compact`, and `solution_closedCompatClass_boundedSpeed` for strictly positive initial states).
2. **Lemma 5.11 — strict positivity for all $t > 0$** (`solution_pos_of_closedCompatClass`, `solution_posCompatClass_of_closedCompatClass`). If any coordinate vanished at $t > 0$, nonnegativity would force it to be a local minimum with zero derivative; cyclic propagation of zero coordinates would then annihilate $S$ or some $T_a$, contradicting $S(x^*), T_a(x^*) > 0$.
3. **Persistence** (`cycleNetwork_clusterPoint_isPos`). Using derivative-vanishing lemmas at $\limsup$ and $\liminf$ cluster points (`deriv_eq_zero_at_limsup_cluster`, `deriv_eq_zero_at_liminf_cluster`), every $\omega$-limit cluster point lies strictly in the positive orthant.
4. **Two exhaustive cases for global convergence** (`cycleNetwork_global_convergence_of_not_shared`; both hold simultaneously when $m = 1$ and the single step is enzymatic):
   - **Single enzyme on all $m$ steps** (`global_convergence_of_all_same_enzyme`): the network is weakly reversible and complex balanced, so the Horn–Jackson relative entropy $V_{\mathrm{HJ}}(u) = \sum_s \bigl(u_s(\ln(u_s/x_s^*) - 1) + x_s^*\bigr)$ decreases strictly off equilibrium, forcing convergence.
   - **Each enzyme catalyzes at most one step** (`global_convergence_of_at_most_one_per_enzyme`): no two modules share an enzyme, so the maximum flux $M(u) = \max_i \max(\phi_i(u), J_i(u))$ (`maxFlux`) is nonincreasing along trajectories (`antitoneOn_maxFlux`); at any $\omega$-limit cluster point $p$, vanishing derivatives of maximizing channels (`deriv_eq_zero_at_limsup_cluster`) propagate equality $\phi_i(p) = J_i(p) = M(p)$ around the directed cycle (`fluxVal_eq_max_of_zero`), pinning every cluster point to $x^*$.

### 2.3 Sufficient direction for all $m \ge 1$ (`MatrixLifting.lean`, `LyapunovLifting.lean`, `LyapunovInstability.lean`)

Assume some enzyme $a_0$ satisfies $2 \le |\{i \mid \sigma(i) = \mathrm{some}\,a_0\}| < m$ (hence $m \ge 3$). Eliminating $x_{m-1}$ and $(e_a)$ gives reduced coordinates $u = (x_0,\dots,x_{m-2}, c_0,\dots,c_{m-1}) \in \mathbb{R}^{2m-1}$ on an open bounded domain $\Omega_{S,T}$, with reduced Jacobian $J$.

Instead of tracking complex eigenvalues, we define a **real Lyapunov instability witness** (`IsLyapunovWitness J P`): a symmetric matrix $P = P^\top$ such that $J^\top P + P J \succeq \alpha I$ ($\alpha > 0$) and $\langle v, P v \rangle > 0$ for some vector $v$.

1. **Exact $5\times 5$ integer base certificate for $m = 3, \sigma = (1,1,0)$ (`MatrixLifting.lean`).**
   At the rational steady state $x = (1/2, 50, 10)$, $e_0 = 1/20$, $\lambda = 50$, $k^- = (1/2, 1/2, 1/2)$, $k = (5/2, 100, 5)$, the $5\times 5$ reduced Jacobian $J_0$ solves $J_0^\top P_0 + P_0 J_0 = I_5$ with an explicit rational symmetric matrix $P_0$ satisfying $(P_0)_{00} > 0$. Clearing denominators reduces the equation to an integer matrix identity certified directly in the Lean kernel by `decide +kernel` (`base_m3_isLyapunovWitness`).

2. **Singular-perturbation block-shear lifting for binary cycles (`MatrixLifting.lean`, `LyapunovLifting.lean`).**
   For a binary assignment $\tilde{\sigma} : \mathrm{Fin}\,m \to \mathrm{Option}(\mathrm{Fin}\,1)$ with $m \ge 4$, we pick a removable step preserving partial sharing, rotate it to index $0$ (`hasCycleLyapunovWitness_rotate`), and insert a fast step on timescale $\varepsilon^{-1}$ ($\varepsilon \to 0^+$). The $(2m-1)\times(2m-1)$ reduced Jacobian takes the exact block form
   $$J(\varepsilon) = \begin{pmatrix} A & \varepsilon^{-1} B_{-1} + B_0 \\ C & \varepsilon^{-1} F(\lambda) + D_0 \end{pmatrix}, \qquad F(\lambda) = \begin{pmatrix} -2\lambda & 1 \\ 2\lambda & -2 \end{pmatrix} \quad (\lambda > 0),$$
   whose Schur complement $A - B_{-1} F(\lambda)^{-1} C$ equals the $(m-1)$-cycle Jacobian $J_{\mathrm{small}}$. For every $\lambda > 0$, `fastBlockPF` provides the closed-form Lyapunov inverse
   $$P_F(\lambda) = -\frac{1}{8\lambda(\lambda+1)} \begin{pmatrix} 4\lambda^2 + 2\lambda + 4 & 4\lambda^2 + 2 \\ 4\lambda^2 + 2 & 4\lambda^2 + 2\lambda + 1 \end{pmatrix}, \qquad F(\lambda)^\top P_F(\lambda) + P_F(\lambda) F(\lambda) = I_2.$$
   Conjugating to $\widetilde{J}(\varepsilon) = T J(\varepsilon) T^{-1}$ by the upper-triangular block shear $T = \begin{pmatrix} I & -B_{-1} F(\lambda)^{-1} \\ 0 & I \end{pmatrix}$ and pulling back $\widetilde{P} = \mathrm{diag}(P_{\mathrm{small}}, P_F(\lambda))$ to $P = T^\top \widetilde{P} T$ (satisfying $J(\varepsilon)^\top P + P J(\varepsilon) = T^\top (\widetilde{J}(\varepsilon)^\top \widetilde{P} + \widetilde{P} \widetilde{J}(\varepsilon)) T$) preserves `IsLyapunovWitness` for small $\varepsilon > 0$ via Young's inequality (`isLyapunovWitness_block_shear`).

3. **Excess-enzyme affine decoupling (`LyapunovLifting.lean`).**
   For any multi-enzyme $\sigma$ with partially shared enzyme $a_0$, projecting all $a \ne a_0$ to `none` produces a binary witness. Setting $e_a^* = M$ and rescaling $k_i^+ = \tilde{k}_i^+ / M$ for $\sigma(i) = \mathrm{some}\,a$ ($a \ne a_0$) leaves $k_i^+ e_{\sigma(i)}^*$ and the equilibrium invariant while perturbing the reduced Jacobian affinely: $J_\sigma(M) = J_{\tilde{\sigma}} + M^{-1} K$. Taking $M$ large transfers the Lyapunov witness directly (`isLyapunovWitness_affine_perturbation`, `hasCycleLyapunovWitness_of_shared`).

4. **Single-bump Baire backward-flow non-convergence theorem (`LyapunovInstability.lean`).**
   Given any $C^1$ equilibrium $u^* \in \Omega$ (open bounded, forward invariant) carrying a Lyapunov witness $(J, P)$:
   - Multiply $F$ by a single global smooth bump equal to $1$ on $\overline{\Omega}$ to obtain a globally $L$-Lipschitz vector field $G$ agreeing with $F$ on $\overline{\Omega}$.
   - Fix $\delta > 0$ so that any two trajectories remaining inside $\overline{B_\delta(u^*)}$ satisfy $\frac{\mathrm{d}}{\mathrm{d}t}\langle z(t), P z(t)\rangle \ge \frac{\alpha}{2}\|z(t)\|^2$ for their difference $z = u_2 - u_1$.
   - Assuming for contradiction that every trajectory in $\overline{B_{\delta/2}(u^*)}$ converges to $u^*$, Baire's category theorem yields $N \in \mathbb{N}$ and an open ball $B_r(x_0) \subset K_N := \{a \mid \forall t \ge N,\; \Phi(t,a) \in \overline{B_\delta(u^*)}\}$.
   - Integrating the globally Lipschitz backward ODE $\dot{y} = -G(y)$ from any $w \in B_\eta(\Phi(N,x_0))$ ($\eta = \frac{1}{2} r e^{-LN}$) lands inside $B_r(x_0) \subset K_N$, so every point of $B_\eta(\Phi(N,x_0))$ stays in $\overline{B_\delta(u^*)}$ for all $t \ge 0$.
   - Perturbing along the positive direction $v$ of $P$ inside $B_\eta(\Phi(N,x_0))$ forces $\langle z(t), P z(t)\rangle \to +\infty$, contradicting boundedness of $\overline{B_\delta(u^*)}$ (`exists_nonconvergent_of_lyapunov_clm`).

Lifting the trajectory back to full species space gives `joshi_nguyen_conjecture_9_1_sufficiency` (`JoshiNguyenConj91.lean`), which joins `CycleConvergence.lean` in `JoshiNguyenConj91Full.lean` to prove `joshi_nguyen_conjecture_9_1_iff`.

---

## 3. Part II — Vassena Conjecture 3.1 (Unconstrained 16-Parameter Dual Futile Cycle)

### 3.1 The 16-parameter reduced Jacobian and positive-part split

For the distributive dual futile cycle on $(A,B,C,E,F,U,V,X,Y)$ under general monotone kinetics, eliminating the three conservation laws produces the $6\times 6$ reduced Jacobian (`G_red` in [`VassenaBoundary15D.lean`](../VassenaBoundary15D.lean)):

$$G_{\mathrm{red}}(\mathbf{p}) = \begin{pmatrix} 0 & 0 & -u_3 & 0 & y_{12} & 0 \\ 0 & 0 & 0 & v_6 & 0 & -x_9 \\ a & 0 & -L_1 & -e_1 & 0 & 0 \\ -b_4 & -b_4 & -e_4 & -b_4-e_4-v_5-v_6 & -b_4 & 0 \\ -b_{10} & -b_{10} & 0 & -b_{10} & -b_{10}-f_{10}-y_{11}-y_{12} & -f_{10} \\ 0 & c & 0 & 0 & -f_7 & -L_2 \end{pmatrix},$$

with $L_1 = a + e_1 + u_2 + u_3$, $L_2 = c + f_7 + x_8 + x_9$, and $16$ independent positive parameters $\mathbf{p} = (a, b_4, b_{10}, c, e_1, e_4, f_7, f_{10}, u_2, u_3, v_5, v_6, x_8, x_9, y_{11}, y_{12}) \in \mathbb{R}_{>0}^{16}$. The branch involution `swapParams` exchanges the two halves of the cycle and leaves $\det(sI_6 - G_{\mathrm{red}}(\mathbf{p}))$ invariant (`charPolyComplex_swap`).

In the characteristic polynomial $g_{\mathrm{red}}(s) = s^6 + \mathfrak{c}_1 s^5 + \mathfrak{c}_2 s^4 + \mathfrak{c}_3 s^3 + \mathfrak{c}_4 s^2 + \mathfrak{c}_5 s + \mathfrak{c}_6$, only $\mathfrak{c}_5 = P_5 - N_5$ and $\mathfrak{c}_6 = P_6 - N_6$ contain negative monomials:

$$N_5 = v_6 y_{12}(b_4 c f_{10} + a b_{10} e_4), \qquad N_6 = v_6 y_{12}\bigl(L_1 b_4 c f_{10} + L_2 a b_{10} e_4 + a c e_4 f_{10}\bigr).$$

Adding back $N_5 s + N_6$ defines the positive part $g^+(s) = s^6 + \mathfrak{c}_1 s^5 + \mathfrak{c}_2 s^4 + \mathfrak{c}_3 s^3 + \mathfrak{c}_4 s^2 + P_5 s + P_6$ (`gPlusComplex`).

### 3.2 Two-branch frequency-domain stability (`VassenaBoundary15D.lean`, `VassenaGPlus16D.lean`)

Packaging each phosphorylation branch as a $6$-tuple $B = (\alpha, \epsilon, \nu_2, \nu, \gamma, \phi)$ with $\ell_B = \alpha + \epsilon + \nu_2 + \nu$ and four branch polynomials
$$p_B(s) = s^2 + \ell_B s + \alpha\nu, \qquad k_B(s) = p_B(s) + \epsilon\nu,$$
$$h_B(s) = (s + \phi + \gamma)p_B(s) - \gamma\epsilon s, \qquad t_B(s) = (s + \phi)(s + \ell_B) + \gamma(s + \nu_2 + \nu),$$
and specializing to $B_1 = (a, e_1, u_2, u_3, e_4, v_5 + v_6)$ and $B_2 = (c, f_7, x_8, x_9, f_{10}, y_{11} + y_{12})$ (writing $p_j, k_j, h_j, t_j$ for branch $B_j$) yields the exact five-term identity (`gPlusComplex_eq_branch`):

$$g^+(s) = h_1 h_2 + b_4 k_1 h_2 + b_{10} h_1 k_2 + b_4 v_6 p_1 t_2 + b_{10} y_{12} t_1 p_2.$$

Dividing by $h_1 h_2 \ne 0$ gives $1 + b_4 r_1 + b_{10} r_2 + (b_{10} y_{12}) q_1 + (b_4 v_6) q_2$, where $d_j = h_j / p_j$, $r_j = k_j / h_j$, $q_1 = (t_1 / h_1) / d_2$, and $q_2 = (t_2 / h_2) / d_1$. On the closed right half-plane with $\operatorname{Im}(s) > 0$, direct polynomial positivity proves that the branch ratios $d_j, t_j/h_j, k_j/p_j, t_j/k_j, t_j/p_j$ all have positive real part while $\operatorname{Im}(r_j) < 0$. If $\operatorname{Im}(q_1), \operatorname{Im}(q_2) \le 0$, the sum has strictly negative imaginary part; otherwise, projecting onto the normal axis of whichever $q_j$ has the larger argument in the upper half-plane (using `cross_of_opposite_im` when $q_1, q_2$ lie on opposite sides of the real axis) makes the constant $1$ and the $r_1, r_2$ terms strictly positive in cross product against that axis while the selected $q_j$ contributes zero and the other $q$-term has nonnegative cross product (`separated_nonzero`, which can vanish when both branches coincide). This rules out all zeros of $g^+(s)$ on $\operatorname{Re}(s) \ge 0$ (`vassena_gPlus_hurwitz_stable`), and specializing to $v_6 = 0$ (or $y_{12} = 0$ by `swapParams`) proves Hurwitz stability and $\det G_{\mathrm{red}} > 0$ on both 15-dimensional boundaries (`vassena_v6_zero_hurwitz_stable`, `vassena_y12_zero_hurwitz_stable`).

### 3.3 Hybrid $v_6$-homotopy reduction (`VassenaReduction16D.lean`, `VassenaFaceCore16D.lean`)

Setting $s = i\omega$ and $u = \omega^2$ splits $g^+(i\omega) = R(u) + i\omega Q(u)$ and $g_{\mathrm{red}}(i\omega) = (R(u) - N_6) + i\omega(Q(u) - N_5)$, where

$$R(u) = P_6 - \mathfrak{c}_4 u + \mathfrak{c}_2 u^2 - u^3, \qquad Q(u) = \mathfrak{c}_1 u^2 - \mathfrak{c}_3 u + P_5.$$

Hurwitz stability of $g^+(s)$ yields Hermite–Biehler interlacing (`gPlus_interlacing_roots`): $Q$ has two positive roots $0 < u_- < u_+$ interlaced by the three positive roots $0 < r_1 < u_- < r_2 < u_+ < r_3$ of $R$, with $R(u_-) < 0 < R(u_+)$. Combined with two global 16D inequalities — the slope inequality $P_5 N_6 > P_6 N_5$ (`p5_mul_n6_gt_p6_mul_n5`) and the coefficient gap $\mathfrak{c}_3 \Delta_2 > \mathfrak{c}_1^2 \mathfrak{c}_4$ (`c3_mul_delta2_gt_c1_sq_mul_c4`, where $\Delta_2 = \mathfrak{c}_1\mathfrak{c}_2 - \mathfrak{c}_3$, giving $R(\mathfrak{c}_3/\mathfrak{c}_1) > P_6$) — log-concavity of $R(u) = (u - r_1)(u - r_2)(r_3 - u)$ on $(r_2, r_3)$ (`log_R_ge`) forces any purely imaginary root $i\omega$ ($\omega > 0$) with $\mathfrak{c}_6 \ge 0$ to satisfy the strict bounds (`imag_root_strict_bounds`, exported in weak form as `imag_root_freq_bounds`):

$$u_+ < \omega^2 < \frac{\mathfrak{c}_3}{\mathfrak{c}_1}, \qquad \mathfrak{c}_3 < 2\mathfrak{c}_1\omega^2, \qquad R(u_+) < N_6.$$

Because the last inequality is strict, $N_6 \le R(u_+)$ (including the equality case $N_6 = R(u_+)$) rules out all nonzero purely imaginary roots (`no_imag_root_of_R_uPlus_ge_N6_aux`, specialized to strict inequality in `no_imag_root_of_R_uPlus_gt_N6`).

Scaling $v_6 \mapsto t v_6$ for $t \in [0,1]$ (`scaleV6`) keeps $\mathfrak{c}_6(\mathbf{p}(t)) > 0$ (affine interpolation between $\mathfrak{c}_6(\mathbf{p}(0)) > 0$ and $\det G_{\mathrm{red}}(\mathbf{p}) > 0$) and connects $\mathbf{p}$ continuously to the Hurwitz-stable $v_6 = 0$ boundary. Consequently, **proving the single scalar inequality $N_6 \le R(u_+)$ for all `CorePositive` parameters with $\mathfrak{c}_6 \ge 0$ implies Vassena Conjecture 3.1** (`hurwitz_of_hybrid_ge_along_v6_homotopy`).

### 3.4 Symmetric 34-face / 17-ray recursion tree and band/non-band split

Define the degree-10 discriminant-remainder polynomial
$$D_0^+(\mathbf{p}) := \mathfrak{c}_4(\mathfrak{c}_3\Delta_2 - \mathfrak{c}_1^2\mathfrak{c}_4) - P_5(\mathfrak{c}_2\Delta_2 - 2\mathfrak{c}_1\mathfrak{c}_4) - P_5^2$$
and the manifestly nonnegative degree-4 band multiplier (`W0Formula` in `VassenaPolyEngine.lean`):
$$W_0(\mathbf{p}) := \ell^3(c + f_{10} + y_{11} + y_{12} + m) + m^3(a + e_4 + v_5 + v_6 + \ell) + 2e_1^2 m^2 + 2f_7^2(u_2+u_3)(\ell + e_1) + b_{10}e_1^3 + b_4 f_7^3,$$
where $\ell = e_1 + u_2 + u_3$ and $m = f_7 + x_8 + x_9$. Whenever $D_0^+ \ge 0$, we immediately have $P_6 \le R(u_+)$ (`R_uPlus_ge_of_D0Plus_nonneg_corePositive`).

To establish $N_6 \le R(u_+)$ on the `CorePositive` cone ($a, c, u_3, v_6, x_9, y_{12} > 0$, remaining $10$ parameters $\ge 0$, covering $1{,}024$ coordinate faces) under the hypothesis $\mathfrak{c}_6 \ge 0$ (i.e., $N_6 \le P_6$), we split along the hypersurface $P_6 = 6 N_6$:

- **Non-band region ($N_6 \le P_6 \le 6 N_6$) and shared boundary ($P_6 = 6 N_6$).** If the single band polynomial satisfies
  $$B(\mathbf{p}) := D_0^+(\mathbf{p}) + W_0(\mathbf{p})\bigl(P_6(\mathbf{p}) - 6 N_6(\mathbf{p})\bigr) \ge 0,$$
  then $W_0(P_6 - 6N_6) \le 0$ forces $D_0^+ \ge 0$ everywhere on $P_6 \le 6 N_6$, yielding $N_6 \le P_6 \le R(u_+)$ throughout the non-band region (using $\mathfrak{c}_6 \ge 0$) and supplying the boundary estimate $P_6 = 6 N_6 \implies D_0^+ \ge 0$.
- **Band region ($6 N_6 \le P_6$).** On each face varying a pair $(x,y) \in \mathbb{R}_{\ge 0}^2$ in which $\mathfrak{c}_1, \dots, \mathfrak{c}_4, P_5, P_6, N_6$ are affine and both partial slopes of $\mathfrak{c}_1$ are strictly positive (`AffinePairCoefficients`: `c1_x_pos`, `c1_y_pos`), `affine_pair_reduction_D0Ray` and `affine_pair_reduction_HRay` fix $u = u_+(\varphi(x,y))$ and move along a nonzero direction $(\mathrm{d}x, \mathrm{d}y)$ preserving $Q(\cdot, u) = 0$ (`qSlope = 0`, keeping $u_+$ constant along the line) oriented so that $\mathrm{d}(R(\cdot, u) - N_6) \le 0$. If any of $\mathrm{d}x, \mathrm{d}y, \mathrm{d}(P_6 - 6N_6)$ is negative, stepping to the first hit on $x=0$, $y=0$, or $P_6 = 6N_6$ (`line_first_boundary`) transfers the bound from the boundary; otherwise $(\mathrm{d}x, \mathrm{d}y)$ defines an unbounded nonnegative recession ray in the band along which $\mathrm{d}\mathfrak{c}_1 > 0$ (by `c1_x_pos`, `c1_y_pos`) and nonnegativity of the leading recession-ray coefficient (`d0Leading` or `hLeading` under $6\,\mathrm{d}N_6 \le \mathrm{d}P_6$) rules out $\mathrm{d}(R(\cdot, u) - N_6) < 0$ (`ray_gap_slope`). Branch symmetry `swapParams` folds the root `face65535` into a single half-tree (`b4 = 0`): $1$ root + $8$ half-tree internal faces + $8$ symmetric mirror faces = $17$ ray steps and $34$ faces in the full mirrored recursion tree.
  - **9 half-tree ray certificates** (`VassenaRayCerts16D.lean`): $6$ `d0Leading` certificates (`65535`, `65533`, `65405`, `49021`, `49005`, `48765`), $2$ direct `hLeading` certificates (`47981`, `47725`), and $1$ exceptional `hLeading` certificate (`47741`, split via `exceptionalBase_nonneg` + `exceptionalConditionalLeading_sub_base_nonneg`).
  - **Leaf certificates**: two analytic leaves — the cubic-product leaf $b_4 = b_{10} = 0$ giving $4 N_6 \le R(u_+)$ (`cubic_product_R_uPlus_ge_four_N6`) and the $N_6 = 0$ leaf $b_4 = f_{10} = e_4 = 0$ — plus **4 sparse-polynomial leaves** (`VassenaLeafCerts16D.lean`: `leaf47917_R_uPlus_ge_N6` and `leaf47661_R_uPlus_ge_N6` proving $N_6 \le R(u_+)$ under $N_6 \le P_6$ via $D_0^+ \ge 0$; `leaf43885_R_uPlus_ge_N6` and `leaf43629_R_uPlus_ge_N6` proving $N_6 \le R(u_+)$ under the band hypothesis $6 N_6 \le P_6$ via `conditionalH ≥ 0`).

`VassenaHalfTree16D.lean` combines both regions into `R_uPlus_ge_N6_of_band_poly` and `vassena_conjecture_3_1_of_band_poly`, reducing the entire 16D conjecture to $B(\mathbf{p}) \ge 0$.

### 3.5 The 64-shard pure-kernel band certificate (`VassenaBandFast*`, `VassenaBandShard00..63`)

Rewrite $B(\mathbf{p})$ as a sum of four bilinear products (`eval_band_expression`):
$$D_0^+ + W_0(P_6 - 6 N_6) = \mathfrak{c}_4(\Delta_2 \mathfrak{c}_3) + P_5(-\Delta_2 \mathfrak{c}_2) + \ell_5(-\ell_5) + (P_6 - 6 N_6) W_0, \qquad \ell_5 := \mathfrak{c}_1\mathfrak{c}_4 - P_5.$$
Fully expanded in the original 16 variables, this polynomial has **1,710,855 monomials and zero negative coefficients**. Four engineering choices in the Mathlib-free computational kernel (`VassenaBandFastCore.lean`, `VassenaBandFastData.lean`, `VassenaBandFastFactorChecks.lean`, and the 64 shards), bridged to real semantics in `VassenaBandFastSemantics.lean`, make pure-kernel verification practical:

1. **Carry-free 4-bit base-16 packed keys**: 8 outer grading variables $(a, b_4, b_{10}, c, e_4, f_{10}, e_1, f_7)$ and 8 inner rate-sum variables $(U, u_3, V, v_6, X, x_9, Y, y_{12})$ with $U=u_2+u_3, V=v_5+v_6, X=x_8+x_9, Y=y_{11}+y_{12}$ are packed as eight 4-bit nibbles into `Nat < 2^32`. Because all degrees are $\le 4 < 16$, monomial multiplication is carry-free GMP `Nat` addition.
2. **Subtree-split balanced BST (`BlockMap`)**: large outer-graded factor maps are balanced binary search trees whose subtrees are split into separate Lean constants, giving $O(\log N)$ lookup in the kernel.
3. **Staged rate-sum re-expansion (`coefficientCheck8`)**: each outer-key Cauchy slice is first checked for nonnegativity directly in the compact $(U,V,X,Y)$ basis; only slices with a negative compact term expand $(U,X)$ and, if needed, $(V,Y)$ binomially back to the original variables.
4. **64 balanced shards (`VassenaBandShard00.lean`–`VassenaBandShard63.lean`)**: covering all **14,590** strictly increasing outer multidegree keys (227–228 keys and 1,746–5,812 lines per shard; 230,602 lines total; 4.98 CPU-hours total build time; peak RSS $\le 2.03$~GiB per shard).

`VassenaBandCert16D.lean` assembles all 64 shards into `band_poly_nonneg`, and `VassenaConj31.lean` exports the unconditional top-level theorems `vassena_conjecture_3_1`, `vassena_conjecture_3_1_eigenvalue`, and `vassena_conjecture_3_1_R_uPlus_ge_N6`.

---

## 4. Verified Declaration Index

All module paths below are relative to `Conjectures.EnzymeCRNT.`.

### 4.1 Part I — Joshi–Nguyen Conjecture 9.1

| Module | Declaration | Role |
|---|---|---|
| `CycleNetwork` | `cycleNetwork_existsUnique_posEquilibrium` | Unique positive steady state in every positive compatibility class |
| `CycleNetwork` | `exists_global_pos_solution` | Global forward existence and positive invariance |
| `MatrixLifting` | `base_m3_isLyapunovWitness` | Kernel-checked $5\times 5$ integer Lyapunov certificate at $m=3$, $\sigma=(1,1,0)$ |
| `MatrixLifting` | `isLyapunovWitness_block_shear` | Singular-perturbation block-shear lifting via explicit $P_F(\lambda)$ |
| `LyapunovLifting` | `hasCycleLyapunovWitness_of_shared` | Real Lyapunov witness for all $m \ge 1$ and arbitrary shared $\sigma$ |
| `LyapunovInstability` | `exists_nonconvergent_of_lyapunov_clm` | Single-bump Baire backward-flow non-convergence theorem |
| `JoshiNguyenConj91` | `joshi_nguyen_conjecture_9_1_sufficiency` | Sufficiency direction with strictly positive trajectory |
| `CycleConvergence` | `solution_pos_of_closedCompatClass` | Lemma 5.11: positive-time positivity from boundary initial states |
| `CycleConvergence` | `cycleNetwork_clusterPoint_isPos` | Persistence: every $\omega$-limit cluster point is strictly positive |
| `CycleConvergence` | `cycleNetwork_global_convergence_of_not_shared_closed` | Global convergence on `ClosedCompatClass` absent partial sharing |
| `JoshiNguyenConj91Full` | `joshi_nguyen_conjecture_9_1_iff` | Complete `↔` equivalence for Joshi–Nguyen Conjecture 9.1 |

### 4.2 Part II — Vassena Conjecture 3.1

| Module | Declaration | Role |
|---|---|---|
| `VassenaBoundary15D` | `vassena_v6_zero_hurwitz_stable`, `vassena_y12_zero_hurwitz_stable` | 15D boundary Hurwitz stability ($v_6 = 0$ and $y_{12} = 0$) |
| `VassenaGPlus16D` | `vassena_gPlus_hurwitz_stable` | Unconditional 16D Hurwitz stability of $g^+(s)$ |
| `VassenaReduction16D` | `p5_mul_n6_gt_p6_mul_n5`, `c3_mul_delta2_gt_c1_sq_mul_c4` | Global 16D slope and coefficient-gap inequalities |
| `VassenaReduction16D` | `imag_root_freq_bounds` | Purely imaginary root localization $u_+ < \omega^2 < \mathfrak{c}_3/\mathfrak{c}_1$ |
| `VassenaFaceCore16D` | `hurwitz_of_hybrid_ge_along_v6_homotopy` | $v_6$-homotopy reduction to $N_6 \le R(u_+)$ |
| `VassenaFaceCore16D` | `cubic_product_R_uPlus_ge_four_N6` | Analytic base case $4 N_6 \le R(u_+)$ on $b_4 = b_{10} = 0$ |
| `VassenaFaceCore16D` | `affine_pair_reduction_D0Ray`, `affine_pair_reduction_HRay` | Affine-pair and recession-ray induction on $6N_6 \le P_6$ |
| `VassenaRayCerts16D` | `d0Leading_65535`–`d0Leading_48765`, `hLeading_47981`, `hLeading_47725`, `hLeading_47741` | 9 half-tree recession-ray certificates (including exceptional face `face47741`) |
| `VassenaLeafCerts16D` | `leaf47917_R_uPlus_ge_N6`, `leaf47661_R_uPlus_ge_N6`, `leaf43885_R_uPlus_ge_N6`, `leaf43629_R_uPlus_ge_N6` | 4 sparse-polynomial leaf certificates |
| `VassenaHalfTree16D` | `vassena_conjecture_3_1_of_band_poly` | Symmetric 34-face / 17-ray reduction to $B(\mathbf{p}) \ge 0$ |
| `VassenaBandCert16D` | `band_poly_nonneg` | 64-shard kernel certificate for $D_0^+ + W_0(P_6 - 6N_6) \ge 0$ |
| `VassenaConj31` | `vassena_conjecture_3_1`, `vassena_conjecture_3_1_eigenvalue` | Unconditional 16D Vassena Conjecture 3.1 |
| `VassenaConj31` | `vassena_conjecture_3_1_R_uPlus_ge_N6` | Core-positive upper-root bound $N_6 \le R(u_+)$ under $\mathfrak{c}_6 \ge 0$ ($N_6 \le P_6$) |

---

## 5. Reproducibility and Axiom Verification

Built against `leanprover/lean4:v4.36.0` and `Mathlib v4.36.0` on CPU only. From the repository root:

```bash
BASE="Conjectures/EnzymeCRNT"
OUT=".lake/build/lib/lean/Conjectures/EnzymeCRNT"

export LEAN_NUM_THREADS=2
lake build +Chemlib.Dynamics.Flow
mkdir -p "$OUT"

# Compile Part I (7 modules) and Part II core prerequisites (12 modules)
for mod in \
  MatrixLifting LyapunovInstability CycleNetwork LyapunovLifting \
  JoshiNguyenConj91 CycleConvergence JoshiNguyenConj91Full \
  VassenaBoundary15D VassenaGPlus16D VassenaReduction16D VassenaFaceCore16D \
  VassenaPolyEngine VassenaRayCerts16D VassenaLeafCerts16D VassenaHalfTree16D \
  VassenaBandFastCore VassenaBandFastSemantics VassenaBandFastData VassenaBandFastFactorChecks; do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$OUT/${mod}.olean" "$BASE/${mod}.lean"
done

# Compile all 64 band-certificate shards
for n in $(seq -w 0 63); do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$OUT/VassenaBandShard${n}.olean" "$BASE/VassenaBandShard${n}.lean"
done

# Compile final band assembly and top-level Vassena Conjecture 3.1 module
for mod in VassenaBandCert16D VassenaConj31; do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$OUT/${mod}.olean" "$BASE/${mod}.lean"
done

# Audit transitive axioms (must be strictly [propext, Classical.choice, Quot.sound])
./scripts/verify_axioms.sh --profile standard_only \
  Conjectures.EnzymeCRNT.JoshiNguyenConj91Full \
  Conjectures.EnzymeCRNT.JoshiNguyenConj91Full.joshi_nguyen_conjecture_9_1_iff

./scripts/verify_axioms.sh --profile standard_only \
  Conjectures.EnzymeCRNT.VassenaConj31 \
  Conjectures.EnzymeCRNT.VassenaConj31.vassena_conjecture_3_1 \
  Conjectures.EnzymeCRNT.VassenaConj31.vassena_conjecture_3_1_eigenvalue \
  Conjectures.EnzymeCRNT.VassenaConj31.vassena_conjecture_3_1_R_uPlus_ge_N6
```

*Note:* `VassenaBandFastGen.lean` (207 lines) is retained solely as historical reference outside the proof dependency closure; it is not imported by any proof module and should not be executed during clean verification.

---

## References

- B. Joshi and T. D. Nguyen, *Substrate hypergraph cycles: unique steady states and persistence for every enzyme assignment; oscillations enabled by enzyme sharing*, [arXiv:2611.02523v1](https://arxiv.org/abs/2611.02523v1) (2026), Section 9, Conjecture 9.1.
- N. Vassena, *Sequential and distributive dual futile cycle: Hopf bifurcation can occur under parameter-rich kinetics but cannot occur under mass action kinetics*, [arXiv:2608.27081v2](https://arxiv.org/abs/2608.27081v2) (2026), Section 3, Conjecture 3.1.
- F. Horn and R. Jackson, *General mass action kinetics*, Arch. Rational Mech. Anal. **47** (1972), 81–116.
- M. Feinberg, *Foundations of Chemical Reaction Network Theory*, Applied Mathematical Sciences, vol. 202, Springer, 2019.
- C. Conradi and M. Mincheva, *In distributive phosphorylation catalytic constants enable non-trivial dynamics*, J. Math. Biol. **89** (2024), 20.
- M. Banaji, B. Boros, and J. Hofbauer, *The inheritance of local bifurcations in mass action networks*, J. Nonlinear Sci. **35** (2025), 72.

## Attribution

Contributors: Keqin Hu (Oasis Era, `hkq@lvzhou.tech`). Human academic responsibility: Keqin Hu.
