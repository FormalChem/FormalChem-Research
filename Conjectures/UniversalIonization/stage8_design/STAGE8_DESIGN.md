# Stage 8 Technical Design Specification — Deep Proof Breakthrough for the Atomic Ionization Conjecture

> **Scope.** This document designs Stage 8 of W4-2, aimed directly at the original
> conjecture $\forall Z\ge 1,\ N_c(Z)\le Z+1$ — either a proof or a refutation.
> It is a **design**, not a proof: every quantitative claim it makes about the
> existing formalization is re-derived by an executable probe in `probes/`, and
> every claim it makes about new mathematics is labelled **proved-in-probe**,
> **proposed**, or **open**.
>
> **Baseline.** Stage 7 of `attempts/Conjectures/W4_IonizationSublinear/`
> (commit `46014e92`, dual-signed-off) at
> $N_c(2)=2$, $N_c(3)=4$, $N_c(Z)\le Z+180Z^{8/9}$, $\beta_{3D}(89/20)\ge 189667/200000$.
> Nothing below edits that tree; it is read-only ground truth.

---

## 0. Definitions, invariants, scope

### 0.1 The objects (as formalized, `RealHamiltonian/Core/.../Model.lean`)

Position space $\mathbb R^3$, one nucleus of charge $Z$ at the origin, $N$
**physical spin-1/2 fermions**. The Hamiltonian is the form sum
```math
H_{Z,N} \;=\; \sum_{i=1}^{N}\Big(-\tfrac12\Delta_i-\frac{Z}{|x_i|}\Big)
          \;+\;\sum_{1\le i<j\le N}\frac{1}{|x_i-x_j|}
```
acting on $\bigwedge^{N}\big(L^2(\mathbb R^3)\otimes\mathbb C^2\big)$ (the Lean
`fermionSpace N`; the antisymmetry and all four spin configurations are carried
in `FormVector`). Define
```math
E(Z,N)=\inf\sigma(H_{Z,N}),\qquad N_c(Z)=\max\{\,N:\ E(Z,N)<E(Z,N-1)\,\}.
```
The Lean predicate `HasEigenLeThreshold Z N` is the statement that $H_{Z,N}$ has an
eigenvalue $e\le E(Z,N-1)$; a clean "no $N$-th electron" result is the pair
`E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N`.

**Conjecture (the target).** $\forall Z\ge1,\ N_c(Z)\le Z+1$ — at most one electron
beyond neutrality ever binds; equivalently **every dianion $A^{2-}$ is unbound**.

### 0.2 Frozen invariants

- Zero `sorry/admit/axiom/native_decide/unsafe/opaque/partial`; axioms
  $\subseteq[\texttt{propext},\texttt{Classical.choice},\texttt{Quot.sound}]$; `-DwarningAsError`.
- Repository-relative paths only; no personal prefixes; pure CPU; **never `git push`**.
- Stage 8 is a *design + probes* deliverable. No Lean module in this stage; the
  module plan in §2.6/§3.6 is an implementation forecast, not a build order.

### 0.3 The two tracks and why they are separate

| Track | Target | Mathematical character | Honest status after this design |
|---|---|---|---|
| **8A** | $N_c(4)\le 5$ ($\mathrm{Be}^{2-}$ unbound) — the smallest open $Z$ | finite-dimensional / near-threshold spectral | **Feasible only at the edge**; target accuracy $\sim0.02$ Ha, physical margin $\mathrm O(0.01\text{–}0.1)$ Ha |
| **8B** | $Z+180Z^{8/9}\to Z+\mathrm O(1)$ / $Z+1$ | asymptotic multiscale screening | $Z+\mathrm O(1)$ **impossible in this method**; $8/9$ is the exact method floor; $5/7$ under a local configuration bound |

---

## 1. Verified baseline (what Stage 7 actually gives, re-checked)

Reproduced by `probes/probe_8a_be2m_diagnosis.py` (Part A, read-only reload of
`stage7_be2m_probe/summary.json`):

- Certified interval $-\frac{219}{2000}\le E(4,6)-E(4,5)\le 0$, i.e. deficit
  $0.1095$ Ha. This is the **only** obstacle to $N_c(4)\le5$: by HVZ,
  $E(4,6)\le E(4,5)$ always, so $N_c(4)\le5$ is equivalent to
  $E(4,6)\ge E(4,5)$, and the lower bound misses by $0.1095$.
- Sector margins relative to $E(4,5)$, $\mathrm{IMS}$ partition $[70,102]$
  (Ha):
  ```
  k = 0    +14.471957
  k = 1     +6.510328
  k = 2     +0.890794
  k = 3     +0.008234
  k = 4     -0.053227      <-- negative
  k = 5     -0.028605      <-- negative
  k = 6     -0.117203      <-- negative (worst)
  ```
  and `fixed_6_12` $k=3=-0.801288$ (a different partition, superseded by the
  recombination that yields $-0.1095$). **All negativity sits in $k\ge4$**: sectors
  with four or more electrons inside the inner ball.

The Stage 7 conclusion (`probes/stage7_be2m_probe/summary.json`,
`Nc4_le_5_proved=false`) is therefore *certification-failure*, not physics failure;
§2 shows the physics is consistent with $N_c(4)\le5$ but with a margin far below
the certification scale.

---

## 2. Track 8A — Closing $\mathrm{Be}^{2-}$ and small-$Z$ many-body correlation

### 2.1 What is actually being blocked

Six electrons, $Z=4$. The sectors $k=0,1,2,3$ are comfortable; the loss appears
once **$\ge 4$ electrons are inner**. Four inner electrons is exactly the closed
$1s^22s^2$ core; the remaining two are the valence pair. So the obstruction is
the **valence pair in the field of the $1s^22s^2$ core**, not a global effect.
This is a structural statement, verified by the sign pattern of §1.

### 2.2 Verified many-body diagnosis (`probe_8a_be2m_diagnosis.py`, Part B)

Full CI (pyscf, `fci.FCI`) for $N=4,5,6$, compact bases. Two basis-independent
structural facts:

**(i) Pauli + angular momentum forces $1s^22s^22p^2$.** Natural-orbital
occupations (spin-summed 1-RDM eigenvalues, 6-31G and cc-pVDZ agree):

| $N$ | occupations (largest first) | reading |
|---|---|---|
| 4 ($\mathrm{Be}$) | $2.00,\ 1.80,\ 0.066,0.066,0.066$ | $1s^22s^{1.8}2p^{0.2}$ ($2s/2p$ near-degeneracy) |
| 5 ($\mathrm{Be}^-$) | $2.00,\ 1.85,\ 0.996,\ 0.07,0.07$ | $1s^22s^22p^1$ |
| 6 ($\mathrm{Be}^{2-}$) | $2.00,\ 1.88,\ 0.988,\ 0.988,\ 0.08$ | $1s^22s^22p^2$ |

So each 3-electron same-spin sector must fill $1s,2s,2p$; the sixth electron is
**not** a 1-body kinetic bump — it is a second electron in a $2p$ shell already
singly occupied. This is the correct content of the "Pauli/angular-momentum"
lever and it is confirmed, not assumed.

**(ii) The sixth electron's Coulomb cost exceeds its attraction gain.** Marginal
increments of the exact (finite-basis) energy, cc-pVDZ (Ha):

| step | $\Delta T$ | $\Delta V_{ne}$ | $\Delta V_{ee}$ | $\Delta E$ |
|---|---|---|---|---|
| $4\to5$ | $+0.089$ | $-1.058$ | $+1.014$ | $+0.045$ |
| $5\to6$ | $+0.046$ | $-0.858$ | $+1.060$ | $+0.248$ |

The fifth electron is *almost* balanced (attraction $-1.06$ vs repulsion $+1.01$);
for the sixth **repulsion $+1.06$ dominates attraction $-0.86$**. The sixth
electron sits at larger radius (less $V_{ne}$) yet pays *more* repulsion than the
fifth, because it is a **partner** in the $2p$ pair. The marginal-crossing is a
clean, basis-robust signature of why $N_c(4)$ stops at $5$.

### 2.3 The decisive numerical fact: $\mathrm{Be}^{2-}$ is a near-threshold system

The outermost electron of $\mathrm{Be}^{2-}$ sees the net charge $-1$ of the
$1s^22s^2 2p$ core, so its long-range channel is $-1/r$ **with an $s$-wave Pauli
barrier**. Binding is therefore a *critical* phenomenon: it turns on or off
according to whether the short-range Pauli repulsion can push the bottom of the
$-1/r$ channel above threshold. Consequences, all verified:

- **No compact basis respects HVZ.** `probe_8a_be2m_diagnosis.py` Part B finds
  $E(4,5)>E(4,4)$ in STO-3G, 6-31G, cc-pVDZ, **and** aug-cc-pVDZ. The exact
  operator forbids this, so every compact Gaussian basis under-binds the anion.
  (True $\mathrm{Be}^-$ has electron affinity $\approx0.018$ Ha; the bases recover
  at most a fraction of it.)
- **Correlation energy is the same order as the deficit.** $E_{\rm FCI}-E_{\rm HF}$
  for $N=6$: $-0.0759$ Ha (6-31G), $-0.0920$ Ha (cc-pVDZ). The certified deficit is
  $0.1095$ Ha. A route that must recover "all the correlation" to close the deficit
  has *no margin*.
- **Frozen-core valence pairing is unbound by $\mathrm O(0.1)$ Ha and basis-sensitive.**
  Freezing $1s^22s^2$ (the `ncore=2` core–valence split that the Stage-7
  $A^*f+\eta$ machinery formalizes) and doing CASCI on the valence pair:
  ```
  6-31G        E_val(6) - E_val(5) = +0.300486 Ha
  cc-pVDZ      E_val(6) - E_val(5) = +0.245195 Ha
  aug-cc-pVDZ  E_val(6) - E_val(5) = +0.088488 Ha
  ```
  The pair is unbound at every level, with a value still drifting downward as
  diffuse functions are added. The physical margin is $\mathrm O(0.01\text{–}0.1)$ Ha
  and *not yet converged*.

**Consequence for the design.** A proof of $E(4,6)\ge E(4,5)$ needs a lower bound
sharp to $\lesssim0.02$ Ha on a quantity whose correlation content is $\approx0.09$ Ha.
This is the single hardest constant in the whole program, and it must be attacked
with the sharpest available tool, not with multiplier (Hardy/IMS/Temple) estimates
that cost $0.1$ Ha exactly as Stage 7 found.

### 2.4 Design: core–valence Feshbach–Schur reduction + validated two-electron bound

The proposal is to *not* certify the six-body inner sector directly, but to reduce
it exactly and then certify a **two-electron** problem. This reuses the pattern
that made $N_c(2)=2$ and $N_c(3)=4$ unconditional (`RealHe7*`, `RealLi7*`), lifted
from 2-valence-electron (He) / 1-valence-electron (Li) to **2 valence electrons over
a 4-electron core**.

**Step A — exact core–valence split.** Let $P$ project onto the $1s^22s^2$ core
manifold and $Q=1-P$. Any six-electron $\psi$ with $\|\psi\|=1$ decomposes as
$\psi = A^*f + \eta$, $Q A^*\eta=0$, with $f$ a normalized four-electron core
state and $A^*$ a creation operator built from the *actual* core orbitals (not a
guessed hydrogenic one). By the Feshbach–Schur identity for the quadratic form,
```math
\langle\psi,H_6\psi\rangle \;\ge\; E_c(f) + \lambda_{\min}\!\big(H_{\rm val}(f)\big),
```
where $H_{\rm val}(f)$ is the two-electron operator on $Q\mathcal H$ with the
core-$f$ induced one-body potential $V_f(x)=\int \frac{\rho_f(y)}{|x-y|}dy - \frac{4}{|x|}$
and an effective two-body kernel corrected by the core–valence exchange term. The
remaining inequality to prove is a **lower bound on
$E_c(f)+\lambda_{\min}(H_{\rm val}(f))$ uniformly in the core state $f$** — this is
the "contraction constant $<1$" of `RealHe7Contract`, here for a 4-electron core.

**Step B — validated two-electron bound.** For a fixed induced potential $V_f$, the
bottom of $H_{\rm val}$ is certified by the **Hylleraas/Temple–Kato** scheme already
used in `RealLi7` (a 55-term trial, a validated variance enclosure, and a spectral
separator). The novelty is that $V_f$ is *state-dependent*; we certify a **sup over
admissible $V_f$**, which is a one-parameter family under radial averaging and is
tractable.

**Step C — 2-RDM audit of the core.** The only place a genuinely many-body bound is
still needed is the core term $E_c(f)$ and the exchange correction in $H_{\rm val}$.
Here we propose the **$P/Q/G$ 2-RDM relaxation** as the certificate:
```math
E_c \;\ge\; \min\Big\{\operatorname{Tr}(h\Gamma_1)+\tfrac12\operatorname{Tr}(W\Gamma_2)
  \;:\; \Gamma_2\succeq0\ (P),\ Q_2\succeq0\ (Q),\ G_2\succeq0\ (G),\ 
  \Gamma_1=\tfrac{2}{N-1}\operatorname{Tr}_2\Gamma_2,\ \operatorname{Tr}\Gamma_1=4\Big\}.
```
Because the energy is linear and the constraint set is an outer approximation of the
$N$-representable set, the minimum is a **valid lower bound**. The sharp question is
its **relaxation gap**: for light atoms the $P/Q/G$ set is known to fall a few
percent of the correlation energy below the exact energy. The audit is therefore:
*measure the $P/Q/G$ gap for the four-electron core in the target basis; if it is
below $0.02$ Ha, Steps A–C certify $N_c(4)\le5$; if it is above the physical margin,
the route is closed.*

**Step D — 2-body weight (research lever, NOT a claim).** The Stage-7 ceiling
$\sup_s\beta_s^{3D}\le 9513/10000$ (slope $\ge1.0512$) blocks any *one-body radial
weight* from reaching slope $1$. A two-body weight $w(x_i,x_j)$ would have to satisfy,
for **all** antisymmetric $\psi$,
```math
\Big\langle\psi,\sum_i\big(-\tfrac12\Delta_i\big)\psi\Big\rangle
 \;\ge\; \iint w(x,y)\,d\Gamma_2(x,y)
```
to be usable as a kinetic surrogate in the same quotient. Whether the resulting
quotient infimum can be pushed below $0.9513$ is **open**; no such inequality is
known to this design. It is listed as a distinct sub-problem in §4, not folded into
the proof plan.

### 2.5 Accuracy budget and feasibility verdict

| Quantity | Value | Source |
|---|---|---|
| certified deficit | $0.1095$ Ha | Part A |
| $N=6$ correlation energy | $0.076\text{–}0.092$ Ha | Part B |
| frozen-core valence pairing | $+0.088\text{–}0.300$ Ha (drifting) | §2.3 |
| **required lower-bound accuracy** | $\lesssim0.02$ Ha | derived |

**Verdict.** Track 8A is *technically feasible but at the edge*: the reduction is
exact, the two-electron certificate is the right tool, and the target accuracy
($\sim0.02$ Ha) is below the correlation energy ($\sim0.09$ Ha) only by a factor
$\approx4.5$. Success is plausible but not assured; the design sets explicit
**kill criteria** in §4 so the track can be abandoned honestly if the $P/Q/G$ audit
or the core-supremum bound misses. It also sets the **refutation branch**: if a
converged basis/continuum treatment ever produces $E(4,6)<E(4,5)$, the conjecture is
false at $Z=4$ and Stage 8 must report that as the headline.

### 2.6 Executable module plan (Track 8A, forecast only)

| Module | Content | Depends on |
|---|---|---|
| `BeCoreValence` | exact $A^*f+\eta$ split at $Z=4$, core orbitals from a certified 4e ground state | `RealHe7One` interface |
| `BeValenceForm` | two-electron form $H_{\rm val}(f)$ and its induced kernel | `BeCoreValence` |
| `BeValenceTemple` | Hylleraas trial + variance enclosure + separator for fixed $V_f$ | `BeValenceForm` |
| `BeCoreSup` | uniform-in-$f$ bound of $E_c+\lambda_{\min}$ | `BeValenceTemple` |
| `BeRdmAudit` | rational certificate that the $P/Q/G$ relaxation gap $\le0.02$ Ha | `BeCoreValence` |
| `BeMain` | `real_be_dianion_nonbinding : E 4 6 = E 4 5 ∧ ¬ HasEigenLeThreshold 4 6` | all |

---

## 3. Track 8B — From $Z+180Z^{8/9}$ toward $Z+\mathrm O(1)$

### 3.1 Exact origin of the exponent $8/9$ (verified, `probe_8b_screening_exponents.py`)

The Stage-7 asymptotic proof (`RealSublinear*`, 29 modules, `screening.py`) runs in
six analytic steps with these **exact** scalings (all exponents re-derived with
`Fraction` arithmetic):

1. **Smearing cost.** $K=\min_d\,[\,N/(2d)+dA^2\,]=\sqrt{2N}\,A$ at
   $d=\sqrt N/(A\sqrt2)$, with $A=\int n/r\le4Z^{4/3}$, $N\le2Z$. This gives
   ```math
   K=8\,Z^{11/6},\qquad d=\tfrac14 Z^{-5/6}.
   ```
   The $11/6=\tfrac12+\tfrac43$ is the *product of the electron number* ($Z^{1/2}$
   in $\sqrt N$) and the *nuclear-attraction integral* ($Z^{4/3}$ in $A$). **This is
   the root constant of the whole exponent.**
2. **Far-case dyadic recursion** ($q(t)=(Z-m(t))_+$, $R=Z^{-\rho}$):
   ```math
   q(R)^2 \;\le\; \tfrac{12}{5}KR + 107520\,Z^{5/3}/R
          \;=\; 48\,Z^{11/6-\rho} + 43008\,Z^{5/3+\rho}
   ```
   (the coefficient $43008=107520\cdot\tfrac25$ absorbs $R=\tfrac52 Z^{-\rho}$).
   The $Z^{5/3}$ is the cost of filling the missing charge with $Z^{1/3}$-mode cube
   orbitals ($4480\,Z^{5/3}/r^2$).
3. **Near-case cosine transition** (width $w=\lambda a$, $\lambda=Z^{-\nu}$,
   $a\le\tfrac{25}{2}Z^{-\rho}$, $a\ge\tfrac1{4Z^{1/3}}$):
   ```math
   (m(5a)-Z)^2 \le 1000\,Z^{11/6-\rho} + 10\pi^2\,Z^{4/3+2\nu} + 10\,Z^{2-\nu}.
   ```
   The middle term is $\tfrac54\pi^2 N/(\lambda^2 a)$ with $1/a\le4Z^{1/3}$; the
   last is $10\lambda Z^2$. **Both are independent of $R$.**

**Stage 7 chooses $\rho=\tfrac1{18}$, $\lambda=2Z^{-2/9}$ (i.e. $\nu=\tfrac29$), and
every squared term lands at $\le16/9$, giving $\alpha=\tfrac12\cdot\tfrac{16}{9}=\tfrac89$.**
The probe confirms `alpha = "8/9"` with `consistent_with_lean = true`. Note $16/9$ is
hit *three* times: by $11/6-\rho$ (at $\rho=\tfrac1{18}$), by $4/3+2\nu$ and by
$2-\nu$ (at $\nu=\tfrac29$). The $8/9$ is triply determined and is *not* an accident.

### 3.2 The method's exact floor is $8/9$: Stage 7's parameters are optimal

Because $\rho$ and $\lambda$ are nominally free, one must ask whether a different
choice lowers the exponent. It does not. Writing $\lambda=Z^{-\nu}$,
```math
\alpha(\rho,\nu)=\tfrac12\max\big(\tfrac{11}{6}-\rho,\ \tfrac53+\rho,\ \tfrac43+2\nu,\ 2-\nu\big).
```
The four entries are, left to right: far term 1 (equal to near term 1), far term 2,
near term 2, near term 3.
Two independent balances fix it:

- **near branch, independent of $\rho$:** $\tfrac43+2\nu=2-\nu\iff\nu=\tfrac29$, both
  equal $\tfrac{16}{9}$. So $\alpha\ge\tfrac12\cdot\tfrac{16}{9}=\tfrac89$ for **every**
  choice of $R$.
- **far branch alone would allow $7/8$** ($\tfrac{11}{6}-\rho=\tfrac53+\rho\iff\rho=\tfrac1{12}$),
  but the near-branch floor $\tfrac89$ dominates it. The far branch becomes active
  (terms at $16/9$) only at $\rho=\tfrac1{18}$, which is exactly Stage 7's choice.

The probe's rational grid over $(\rho,\nu)\in[-1/6,1/3]\times[0,1/2]$ returns the
**minimum $\alpha=8/9$**, attained for every $\rho\ge\tfrac1{18}$ at $\nu=\tfrac29$
(probe `grid_min.alpha = "8/9"`, `analytic_floor.overall_floor_alpha = "8/9"`).

**Conclusion (a clean negative result).** The exponent $8/9$ is the *exact* floor of
this method, and Stage 7's $(\rho,\nu)=(\tfrac1{18},\tfrac29)$ is an optimizer. It
cannot be improved by re-choosing the screening radius or the transition width. The
reason is structural: the near-case IMS/kinetic cost $\pi^2N/(8w^2)$ and the
transition deficit $Z^2\lambda$ are both $R$-independent, and their balance is fixed
by $N\sim Z$ and the filling radius $a\ge Z^{-1/3}/4$ alone.

### 3.3 Can the Smoluchowski–Solovej bootstrap lift from HF to many-body?

Solovej's $N_c^{\rm HF}(Z)\le Z+C$ works because the Hartree–Fock problem is
**one-body**: the Fock operator's bottom is controlled by a density-consistency
fixed-point, and the leading $Z^2$ electrostatic term cancels *exactly* between the
screening of the nucleus and the self-consistent field. In the many-body Schrödinger
problem there is no Fock operator; the closest surrogate is the one-body reduction of
the ground state, and the cancellation becomes an inequality with an error. The
**error is exactly the smearing bound $K$** of §3.1:

```math
E\,D(m_X-n)\;\le\; K=8Z^{11/6}\quad\text{(Stage 7)},
```
so the residual after cancellation is $K R$, and for every admissible $R$ the
squared residual is a **positive power of $Z$**. The probe proves the floor is
exactly $\alpha=8/9$ for the choice of $R$ *and* transition width, and that no
$(\rho,\nu)$ reaches $O(1)$.

**Where a local IOF / 2-RDM / correlation bound would have to bite.** To reach
$Z+O(1)$ one needs $K=o(Z^2)$ at the screening scale $R\sim Z^{-1/3}$, i.e. a bound
```math
E\,D(m_X-n_{\rm ref})\;\le\; o(Z)\quad\text{against a local reference }n_{\rm ref},
```
sharper than every constant available. Known candidates and their status:

- **Local Lieb–Oxford** (exchange only): gives the right *order* but with a
  $Z^{1/3}$-scale constant that does not cancel at $R\sim Z^{-1/3}$;
- **Local 2-RDM $P/Q/G$**: no sharp local form is known; the global relaxation gap
  (see §2.4) does not control the *local* energy at a prescribed radius;
- **Graf–Solovej correlation bounds**: control the correlation energy globally, not
  the local configuration tolerance needed here.

**Verdict.** The many-body local configuration inequality required for $Z+O(1)$ is
**not known**. This is the exact mathematical gap separating Solovej (HF) from the
full conjecture, and it is a genuine open problem in the field, not a formalization
gap.

### 3.4 The rigorous improvement actually available: $5/7$ via a TF-referenced local bound

The screening framework already contains the Fefferman–Seco exponent. If one has a
configuration-energy bound against a Thomas–Fermi reference,
```math
E\,D(m_X-n_{\rm TF})\le K_0\,Z^{7/3-\delta},\qquad 0<\delta\le\tfrac23,
```
then choosing $R=Z^{-1/3+\delta/7}$ gives (probe `tf_referenced`, exact):
```math
q(R)\le C\,Z^{\,1-3\delta/7},\qquad \alpha=1-\tfrac{3\delta}{7}.
```
At $\delta=\tfrac23$ this is **$\alpha=5/7$**, exactly Fefferman–Seco 1990. The
probe asserts `tf_endpoint.alpha = "5/7"`.

So the **rigorous-with-current-mathematics** improvement is:
- unconditional today: $Z+180Z^{8/9}$ (Stage 7), and $8/9$ is the exact floor of the
  method (§3.2) — it cannot be beaten by re-choosing $R$ or $\lambda$;
- **conditional on a TF-referenced local configuration bound**: $Z+CZ^{5/7}$;
- **unconditional with a genuinely new many-body local inequality**: $Z+O(1)$ or
  better — *open*.

### 3.5 What is and is not achievable — summary table

| Statement | Rigour | Mechanism |
|---|---|---|
| $N_c(Z)\le Z+180Z^{8/9}$ | **proved** (Stage 7) | global smearing $K=8Z^{11/6}$ |
| $8/9$ is the exact floor of the method | **proved-in-probe** (exact exponent + rational grid) | near-branch $\lambda$-balance, $R$-independent |
| $N_c(Z)\le Z+CZ^{5/7}$ | **conditional** on local config bound | TF reference |
| $N_c(Z)\le Z+O(1)$ | **open** | needs new many-body local inequality |
| $N_c(Z)\le Z+1$ (conjecture) | **open** | no known route |

### 3.6 Executable module plan (Track 8B, forecast only)

1. `SublinearFloor` — formalize the *floor* statement of §3.2 as a Lean arithmetic
   lemma (a companion to `ScreeningSpec.scalar`), recording that no admissible
   $(\rho,\nu)$ improves $8/9$. This is a *documentation-level* strengthening of
   the existing proof, not a new constant.
2. `SublinearTFRef` — formalize the $5/7$ reduction *as a conditional theorem*
   with an explicit `TFConfigInput` hypothesis carrying $K_0,\delta$ (this
   replaces the currently-unused `MultiscaleScreeningInput`).
3. Document *why* $Z+O(1)$ is out of reach (a short Lean-free appendix in
   `REPORT.md`, no new axiom).

---

## 4. Honest boundary, refutation branch, and kill criteria

### 4.1 What this design does **not** claim

- It does **not** prove $N_c(4)\le5$. It proves the required accuracy is
  $\sim0.02$ Ha and outlines the only route known to reach it.
- It does **not** prove $Z+O(1)$ or $Z+1$. It proves these are **outside the
  smearing method** by an exact exponent floor, and identifies the missing
  inequality.
- The two-body-weight lever (§2.4 Step D) is **not** claimed to break
  $0.9513$; it is stated as an open sub-problem.

### 4.2 Refutation branch (explicitly allowed by the mandate)

If any converged calculation produces $E(4,6)<E(4,5)$, the conjecture is **false at
$Z=4$** and the correct Stage 8 headline is a refutation, not a proof. The
`probe_8a` basis sequence shows the sign is *not* yet resolved by compact bases; the
design therefore treats "resolve the sign" as the first gate (§2.5), before any Lean.

### 4.3 Kill criteria

- **8A:** if the $P/Q/G$ core audit gap exceeds $0.05$ Ha, or the core-supremum bound
  cannot be made $<0.02$ Ha, close 8A as a certified-negative (record the diagnosis,
  do not attempt Lean $N_c(4)\le5$).
- **8B:** the floor is already settled (§3.2: $8/9$, Stage 7 optimal). If
  `SublinearFloor` cannot be formalized within a budgeted effort, keep the existing
  proved $8/9$ theorem and record the floor as a certified probe result; spend no
  further capacity on exponent squeezing.

---

## 5. Probe index and reproduction

All probes live in `probes/` and are pure CPU, zero GPU, `OMP_NUM_THREADS=4`.

| Probe | Command | Produces |
|---|---|---|
| 8B exponents | `python3 -B probes/probe_8b_screening_exponents.py` | `probe_8b_summary.json` |
| 8A diagnosis | `python3 -B probes/probe_8a_be2m_diagnosis.py <W4_ROOT>` | `probe_8a_summary.json` |

`<W4_ROOT>` is the read-only path
`.../attempts/Conjectures/W4_IonizationSublinear`; Part A of probe 8A reads only
`stage7_be2m_probe/summary.json` and never writes to it.

**Verified counts (probe outputs):**
- 8B: current $\alpha=8/9$ (Lean-consistent); exact floor $\alpha=8/9$ at
  $(\rho,\nu)=(\tfrac1{18},\tfrac29)$, attained for every $\rho\ge\tfrac1{18}$;
  far-branch-alone floor $7/8$ (dominated); TF endpoint $5/7$; the Lean assembly
  constants re-checked (`lean_far_check 43632/13 ≤ 58²`, `lean_near_check 1045 ≤ 33²`).
- 8A: interval $[-219/2000,0]$, deficit $0.1095$, occupations show
  $1s^22s^22p^2$, marginal repulsion $+1.06$ vs attraction $-0.86$ at the sixth
  electron, correlation $0.076\text{–}0.092$ Ha, every compact basis violates HVZ.
