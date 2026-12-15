# Stage 8D — Explicit all-$Z$ ionization bounds from adaptive shells

**Scope.** Integer $Z \ge 1$, $Z < N \le 2Z$, strict binding, non-relativistic
spin-$\tfrac12$ fermions, one fixed nucleus; kinetic $-\Delta/2$; $D(f)=\tfrac12\iint
f(x)f(y)/|x-y|$; neutral Thomas–Fermi density $n_{\mathrm{TF}}=c\,\Phi^{3/2}$,
$c=2^{3/2}/(3\pi^2)$, $\Phi=Z/r-n_{\mathrm{TF}}\!*\!|\cdot|^{-1}$. $N_c(Z)$ is the
largest $N$ with a strictly bound ground state.

**One-line summary.** The adaptive-shell architecture turns the ionization problem
into a single scalar input — an all-$Z$ upper bound on the Thomas–Fermi spectral
discrepancy $B(Z)$ — and yields the *exact* downstream constant. The reduction is
fully explicit and Lean-formalizable; every constant is verified in exact rational
arithmetic. The elementary framing of a "$6/7$ for free" needs one correction,
documented below: any power saving below Stage 7's $8/9$ needs a sharp-leading-constant
semiclassical trace bound, not the textbook Lieb–Thirring constant.

Artifacts in this directory:
- [`stage8d_exact.py`](stage8d_exact.py) — exact rational / directed-rounding certificate (π by Machin series, roots by integer roots of scaled integers). Emits [`explicit_bounds_cert.json`](explicit_bounds_cert.json).
- [`tf_virial.py`](tf_virial.py) — symbolic proof of the TF virial identities fixing the obstruction constant $L_{\mathrm{crit}}=2c/5$. Emits [`tf_virial.json`](tf_virial.json).

Grounding read for this stage: Gate 3 (`gate3.py`, `gate3_tf_57_audit.json`), Gate 2
(`gate2.py`), and the Stage 7 Lean screening module
`W4Ionization/Unconditional/RealSublinear*.lean` (the primitives reused below).

---

## 0. What Stage 7 already proves, and the exact gap to close

Stage 7's Lean-checked theorem (`RealSublinearMain.lean`):
$$ N > Z + 180\,Z^{8/9} \implies \text{no binding.} $$
Its mechanism uses a **common** smearing radius $d=\tfrac14 Z^{-5/6}$. The minimum of
the smearing self-cost $N/(2d)+d\,A^2$ over $d>0$ is $\sqrt{2N}\,A$; at $N=2Z$,
$A\le 4Z^{4/3}$ this equals $8Z^{11/6}$, so Stage 7 runs with discrepancy
$K=8Z^{11/6}$ and localization radius $R\sim Z^{-1/18}$, giving
$N-Z\sim\sqrt{RK}\sim Z^{8/9}$. The common radius never invokes the Thomas–Fermi
energy; $8/9$ is the barrier of **global smearing**.
(`tf_virial.py` / `stage8d_exact.py::symbolic_checks` verify $d^\star=Z^{-5/6}/4$ and
the minimum $8Z^{11/6}$ exactly.)

To beat $8/9$ one must lower the discrepancy exponent. The adaptive shells
$d_i=\min(r_i/2,\sqrt{r_i/Z})$ do two things:

1. cut the self + mismatch cost from $Z^{11/6}$ to $\kappa_B\,Z^{5/3}$,
   $\kappa_B = 2\sqrt2\,(\tfrac12+\tfrac{16}{9\pi})$;
2. expose the **Thomas–Fermi spectral discrepancy**
   $$ B(Z) \;=\; E(Z,Z)\;-\;\operatorname{Tr}^-\!\big(-\tfrac{\Delta}{2}-\Phi\big)\;+\;D(n_{\mathrm{TF}}) \;\ge\;0, $$
   whose size controls everything below $8/9$.

The content of Stage 8D is: **the entire remaining problem is the single scalar
input $B(Z)\le C_{\mathrm{spec}}\,Z^{\mu}$**, and for each $\mu$ the exact output
constant is computed.

---

## 1. Theorem 1 (exact reduction) — fully explicit, Lean-ready

> **Theorem 1.** Let $\delta\in(0,\tfrac23]$ and $a>0$. Suppose
> $$ B(Z)\;\le\;C_{\mathrm{spec}}\,Z^{\,7/3-\delta}\qquad\text{for all integers }Z\ge1. \tag{H$_\delta$}$$
> With adaptive shells $d_i=\min(r_i/2,\sqrt{r_i/Z})$ and localization radius
> $R=a\,Z^{-1/3+\delta/7}$, every strictly bound state satisfies
> $$ N \;\le\; Z \;+\; C\,Z^{\,1-3\delta/7}, \qquad
>    C \;=\; 1+\frac{8A_0}{a^3}+\Big(2\sqrt{\tfrac{16}{3}}+\sqrt{15}\Big)\sqrt{a\,K_0}+\sqrt{\tfrac{25}{2a}}, $$
> where $A_0=\tfrac{81}{8}\pi^2$ and $K_0 = C_{\mathrm{spec}}+4+\kappa_B$,
> $\kappa_B=2\sqrt2\,(\tfrac12+\tfrac{16}{9\pi})$. All constants are exact. For
> $Z$ below the vacuity threshold $Z_\star=\big\lfloor C^{\,1/(1-\alpha)}\big\rfloor=\big\lfloor C^{\,7/(3\delta)}\big\rfloor$
> (so that $C\,Z^\alpha\ge Z$) the claim is implied by Lieb's $N<2Z+1$ alone.

**Exponent algebra** (exact; `stage8d_exact.py::check_exponents`). Writing
$K=K_0Z^{7/3-\delta}$ and $R=aZ^{\rho}$, the three competing exterior exponents are
the Sommerfeld tail $-3\rho$, the field term $\tfrac{\rho+7/3-\delta}{2}$, and the
IMS/mass term $\tfrac{1-\rho}{2}$. Balancing tail against field gives
$\rho=-\tfrac13+\tfrac{\delta}{7}$ and the common value
$$ \alpha \;=\; 1-\tfrac{3\delta}{7}, \qquad
   \text{with IMS slack } \alpha-\tfrac{1-\rho}{2}=\tfrac13-\tfrac{5\delta}{14}\ge\tfrac{2}{21}>0 .$$

| $\delta$ | $K$ exponent $\mu=7/3-\delta$ | $R$ exponent | $\alpha=1-3\delta/7$ | beats $8/9$? |
|---|---|---|---|---|
| $1/7$ | $46/21$ | $-46/147$ | $46/49\approx.939$ | no |
| $7/27$ | $56/27$ | $-8/27$ | $8/9\approx.889$ | boundary |
| $1/3$ | $2$ | $-2/7$ | $\mathbf{6/7}\approx.857$ | **yes** |
| $1/2$ | $11/6$ | $-11/42$ | $11/14\approx.786$ | yes |
| $2/3$ | $5/3$ | $-5/21$ | $\mathbf{5/7}\approx.714$ | yes |

So **to beat $8/9$ one needs exactly $\mu<56/27\approx2.074$**, i.e. $B(Z)$ bounded
slightly below $Z^2$.

**Cost bookkeeping** $K_0=C_{\mathrm{spec}}+4+\kappa_B$ (all verified exactly,
`stage8d_exact.py::symbolic_checks`):
- adaptive self cost: $\tfrac1{2d_i}=\tfrac12\max(2/r_i,\sqrt{Z/r_i})\le \tfrac1{r_i}+\tfrac12\sqrt{Z/r_i}$, from $1/d_i=\max(2/r_i,\sqrt{Z/r_i})$ exactly;
- shell–mean mismatch: $U_n(x_i)-\!\int U_n\,d\sigma_i\le\frac{16}{9\pi}\sqrt{Z/r_i}$, from $\int_{|z|<d}(\tfrac1{|z|}-\tfrac1d)=\tfrac{2\pi}{3}d^2$ and $(2\pi/3)\,c\,2^{3/2}=16/(9\pi)$;
- both combine through $\big(\tfrac12+\tfrac{16}{9\pi}\big)\sqrt{ZNA}\le\kappa_B Z^{5/3}$ using $ZNA\le8Z^{10/3}$ ($N\le2Z$, $A\le4Z^{4/3}$);
- the attraction term $A\le4Z^{4/3}\le4Z^{\mu}$ for $\mu\ge4/3$ supplies the $+4$.

Numerically $\kappa_B = 3.0147759\ldots$, $A_0=99.9297\ldots$,
$2\sqrt{16/3}+\sqrt{15}=8.491785\ldots$ (exact rational enclosures in the JSON).

**Lean status.** Not Lean-checked. Every ingredient already exists in the Stage 7
screening files: `screen_points`/`screen_dual`/`screen_gradient` (Coulomb duality and
the $96\pi u$ gradient bound), `quadratic_bound` (the $s\le a+\sqrt b$ solve),
`State.exterior`/`State.far`/`State.near` (the IMS/Sommerfeld/mass machinery), and the
Sommerfeld constant $A_0$. The adaptive radius changes only the per-particle self and
mismatch constants feeding $K$; the exterior solve is structurally unchanged.

---

## 2. The spectral input $B(Z)$ — the only remaining analytic lemma

$B(Z)=E(Z,Z)-\operatorname{Tr}^-(-\tfrac\Delta2-\Phi)+D(n_{\mathrm{TF}})$. Split it
as the sum of two one-sided errors against the TF energy $E_{\mathrm{TF}}$:
$$ B(Z) \;=\; \underbrace{\big[E(Z,Z)-E_{\mathrm{TF}}\big]}_{\text{(U) upper, trial}}
          \;-\;\underbrace{\big[\operatorname{Tr}^-(-\tfrac\Delta2-\Phi)-D(n_{\mathrm{TF}})-E_{\mathrm{TF}}\big]}_{\text{(L) lower, semiclassical}} .$$
The leading $E_{\mathrm{TF}}\sim Z^{7/3}$ cancels identically (it appears in both), so
$B$ is controlled at the Scott/Dirac–Schwinger level:

- **(U)** $E(Z,Z)\le E_{\mathrm{TF}}+\tfrac12Z^2+C_{\mathrm{DS}}Z^{5/3}$ — a TF-density
  Slater / coherent-state **trial**; constructive, explicit. $O(Z^2)$ needs only the
  crude Scott upper $\tfrac12Z^2$; $O(Z^{5/3})$ needs the sharp exchange/DS constant.
- **(L)** $\operatorname{Tr}^-(-\tfrac\Delta2-\Phi)-D(n_{\mathrm{TF}})\ge E_{\mathrm{TF}}+\tfrac12Z^2-C_L Z^{\nu}$ — a one-body
  trace lower bound against the TF potential, with Scott term $+\tfrac12Z^2$.

**Correction to the "elementary" framing (a real oversight).** The attractive reading
"plug the explicit Lieb–Thirring + Lieb–Oxford + TF constants into (L) and get
$B=O(Z^2)$ for free" does **not** hold with the *textbook* Lieb–Thirring constant.
The classical Lieb–Thirring inequality $\operatorname{Tr}^-(-\tfrac\Delta2-V)\ge -L_{1,3}\int
V_+^{5/2}$ has a **non-sharp** constant $L_{1,3}>L_{1,3}^{\mathrm{cl}}$. Against the TF
potential $\int\Phi^{5/2}\sim Z^{7/3}$, the gap $(L_{1,3}-L_{1,3}^{\mathrm{cl}})\int\Phi^{5/2}$
is itself $\Theta(Z^{7/3})$. So the textbook constant yields only $\nu=7/3$ — i.e.
$B=O(Z^{7/3})$, hence $\delta=0$, $\alpha=1$: **no sublinearity at all**.

Any power saving $\nu<7/3$ (equivalently any $\alpha<1$) requires the one-body trace
to be captured with its **sharp leading (Weyl) constant** and an explicit remainder —
this is the quantitative Lieb–Simon content (coherent states), not the elementary LT
inequality. Concretely:
- $B(Z)\le C_{\mathrm{spec}}Z^{2}$ ($\Rightarrow 6/7$) needs (L) with $\nu=2$: sharp
  Weyl leading term, Scott $\tfrac12Z^2$ kept (no cancellation needed, since
  $\tfrac12Z^2$ is within the $O(Z^2)$ budget).
- $B(Z)\le C_{\mathrm{spec}}Z^{5/3}$ ($\Rightarrow 5/7$) additionally needs the two
  Scott terms $\tfrac12Z^2$ in (U) and (L) to **cancel** to $O(Z^{5/3})$ — explicit
  Dirac–Schwinger (Fefferman–Seco / Siedentop–Weikard / Solovej–Spitzer).

This is exactly Gate 3's recorded `insufficient` list ("Scott with $o(Z^2)$ alone does
not supply $O(Z^{5/3})$"; "Lieb–Oxford alone does not restore configuration variance")
made quantitative: the obstruction is the **leading constant** of the one-body trace,
not the Scott cancellation, for the $6/7$ target.

**Obstruction constant (exact; `tf_virial.py`).** Write any admissible trace lower
bound as $\operatorname{Tr}^-(-\tfrac\Delta2-\Phi)\ge E(Z,Z)+L\!\int\Phi^{5/2}+D(n)$-style with
Lieb–Thirring constant $L$. The TF virial system
$$2T=A-D,\quad \tfrac53T=P,\quad P=A-2D,\quad E=T-A+D,\quad P=c\,j\ (j=\textstyle\int\Phi^{5/2})$$
has the unique solution $D=\tfrac13T,\ A=\tfrac73T,\ E=-T,\ P=\tfrac53T$, so the
critical constant at which the $Z^{7/3}$ term vanishes is
$$ L_{\mathrm{crit}} \;=\; \frac{e-d}{j} \;=\; \frac{(2/3)T}{(5/3)T/c} \;=\; \frac{2c}{5} \;=\; \frac{4\sqrt2}{15\pi^2}\approx0.0382 ,$$
independent of scale ($T$ cancels). $B(Z)\le j\,(L-L_{\mathrm{crit}})Z^{7/3}+O(Z^{5/3})$:
a fixed $L>L_{\mathrm{crit}}$ leaves $B=\Omega(Z^{7/3})$. This pins why the textbook
constant fails and what "sharp" means numerically.

---

## 3. Theorem 2 ($\alpha=6/7$) and Theorem 3 ($\alpha=5/7$) — exact output constants

> **Theorem 2 ($6/7$).** If $B(Z)\le C_{\mathrm{spec}}Z^2$ for all $Z\ge1$ (input (U)
> with crude Scott $\tfrac12Z^2$ and (L) with sharp Weyl leading term, $\nu=2$; **no
> Scott cancellation**), then $N\le Z+C_{6/7}\,Z^{6/7}$ with $C_{6/7}=C(a,\,C_{\mathrm{spec}}+4+\kappa_B)$.

> **Theorem 3 ($5/7$).** If $B(Z)\le C_{\mathrm{spec}}Z^{5/3}$ for all $Z\ge1$ (inputs
> (U),(L) with the two Scott $\tfrac12Z^2$ **cancelling** to $O(Z^{5/3})$ — explicit
> Dirac–Schwinger), then $N\le Z+C_{5/7}\,Z^{5/7}$ with $C_{5/7}=C(a,\,C_{\mathrm{spec}}+4+\kappa_B)$.

Exact output constants (optimized over $a$; `stage8d_exact.py`, rational $C$ in JSON):

| target | $C_{\mathrm{spec}}$ | $K_0$ | best $a$ | $C$ (exact, shown to 4 dp) | $\lceil C\rceil$ | vacuity $Z_\star$ |
|---|---|---|---|---|---|---|
| $5/7$ | $0.1385$ (limsup floor) | $7.153$ | $4.660$ | $59.566$ | $\mathbf{60}$ | $1.7\times10^6$ |
| $5/7$ | $1$ | $8.015$ | $4.583$ | $62.422$ | $\mathbf{63}$ | $2.0\times10^6$ |
| $5/7$ | $10$ | $17.015$ | $4.107$ | $85.271$ | $86$ | $5.9\times10^6$ |
| $6/7$ | $1$ | $8.015$ | $4.583$ | $62.422$ | $\mathbf{63}$ | $3.9\times10^{12}$ |
| $6/7$ | $10$ | $17.015$ | $4.107$ | $85.271$ | $86$ | $3.5\times10^{13}$ |
| $6/7$ | $100$ | $107.015$ | $3.147$ | $184.480$ | $185$ | $7.4\times10^{15}$ |
| $11/14$ | $0$ | $7.015$ | $4.674$ | $59.088$ | $\mathbf{60}$ | $2.0\times10^8$ |

Reading: the output constant $C$ depends only on $K_0=C_{\mathrm{spec}}+4+\kappa_B$, so
$5/7$ and $6/7$ share the same $C$ at equal $C_{\mathrm{spec}}$; they differ only in
the exponent and in which analytic input is required. With $C_{\mathrm{spec}}=1$ both
give an integer constant $\mathbf{63}$ — far below Stage 7's $180$ — and the exponent
drops from $8/9$ to $6/7$ or $5/7$. For $Z\le Z_\star$ the stated bound is weaker than
$N\le2Z$ and adds nothing; the theorems are large-$Z$ statements with explicit onset.

**Honest status of $C_{\mathrm{spec}}$.** The reduction constant $C$ is exact *given*
$C_{\mathrm{spec}}$. The value of $C_{\mathrm{spec}}$ itself is **not** pinned to an
exact rational in this stage: it equals the sum of the explicit constants in inputs
(U) and (L), which are asymptotically known (Lieb–Simon for $\nu=2$; Fefferman–Seco /
Siedentop–Weikard / Solovej–Spitzer for the $Z^{5/3}$ Dirac–Schwinger remainder) but
whose *all-$Z$ effective* constants are not tabulated. **No constant was inferred from
a little-$o$ statement** (the explicit rule). The deliverable is therefore: *a fully
explicit conditional theorem with an exact constant map $C_{\mathrm{spec}}\mapsto C$,
reducing the open problem to one clean scalar bound.*

---

## 4. Objective 2a — can adaptive shells + multiscale iteration go below $5/7$?

No, not with this architecture. The exact obstruction:

- The discrepancy admits $K=B(Z)+A+\kappa_B\sqrt{ZNA}$, and the self+mismatch piece is
  $\kappa_B Z^{5/3}$ **however** the shells are chosen among $d_i\le r_i/2$ (the
  per-particle optimum $\sum\sqrt{2A/r_i}\le\sqrt2\sqrt{NA}\,A$-scaling already saturates
  at $Z^{5/3}$; `stage8d_exact.py::symbolic_checks` stage-7 block). So $5/3$ is the
  floor of the smearing cost regardless of adaptivity.
- Below $K=O(Z^{5/3})$ the exterior balance would need $B(Z)=o(Z^{5/3})$. But
  $B(Z)\ge0$ and the TF comparison is **global**: $B$ measures $E(Z,Z)$ against the
  single mean field $n_{\mathrm{TF}}$. The Scott cancellation already removes the
  $\tfrac12Z^2$; the next genuine term is the Dirac–Schwinger $Z^{5/3}$, which is
  whose coefficient (the atom's third energy term against the one-body TF-potential
  trace) is not known to vanish. So $B(Z)$ is at best $\Theta(Z^{5/3})$ and
  $o(Z^{5/3})$ is not available from global TF comparison.

Hence **$5/7$ is the exact barrier of global TF comparison**, the precise analogue of
$8/9$ being the barrier of global smearing. Going below would require a *local*
screened inequality — comparing to a $Z$-dependent local field inside $R\sim Z^{-1/3}$
rather than to one global $n_{\mathrm{TF}}$ — which the diffuse smearing measure
$m_X=\sum_i\sigma(x_i,d_i)$ cannot encode (it has no local mean-field resolution below
its own shell radius). This is a structural limit, not a constant to be improved.

---

## 5. Objective 2b — explicit finite-$N$ form of Gate 2's $25/24$ selector

Gate 2's maximum-field selector gives $\limsup_Z N_c(Z)/Z\le 25/24$. Its quantitative
finite-$N$ form (from the mollified field $s_i=\tfrac1N\sum_{j\ne i}r_i/\sqrt{d_{ij}^2+\varepsilon^2r_i^2}$,
$\varepsilon=N^{-1/12}/64$) is
$$ N \;\le\; \tfrac{25}{24}\,Z + C_0\,Z^{2/3}, \qquad
   C_0=\tfrac{25}{24}\big(400\cdot50000\cdot64^4\cdot2^{2/3}+400\cdot2^{1/3}+96\big)\approx5.55\times10^{14}. $$
(`stage8d_exact.py::selector_2524`, exact rational $C_0$ in JSON.)

**Honest verdict: this is vacuous.** The IMS cost of the mollified selector scales as
$\varepsilon^{-4}N^{1/3}$, forcing $C_0\sim5.5\times10^{14}$ and a vacuity threshold
$Z_\star\approx1.9\times10^{44}$ below which $\tfrac{25}{24}Z+C_0Z^{2/3}>2Z$, so Lieb's
$N\le2Z$ is stronger. The bound therefore does **not** beat Nam's $1.22Z$ or Stage 7's
$8/9$ law in any accessible range; the $25/24$ coefficient is a genuine but
**non-effective** asymptotic statement. Making it effective needs a selector with
$O(1)$ IMS cost (bounded gradient independent of $N$), which the current construction
does not provide. No finite-$N$ improvement over Stage 7 is claimed.

---

## 6. Ready-to-formalize theorems (for Lean 4)

1. **Reduction (Theorem 1).** For $\delta\in(0,2/3]$, $a>0$, under (H$_\delta$):
   $N\le Z+C(a,C_{\mathrm{spec}}+4+\kappa_B)\,Z^{1-3\delta/7}$. Uses only existing
   screening primitives + the adaptive self/mismatch constants
   ($1/d_i=\max(2/r_i,\sqrt{Z/r_i})$, mismatch $\le\tfrac{16}{9\pi}\sqrt{Z/r_i}$).
   Replaces the Stage 7 `d t`/`K t` definitions by $Z$-dependent per-particle values;
   the `Estimates` structure and `scalar` solve carry over with new constants.
2. **$6/7$ corollary (Theorem 2).** Instantiate $\delta=1/3$, $C_{\mathrm{spec}}=$ the
   explicit (U)+(L) constant with sharp Weyl leading term: $N\le Z+C_{6/7}Z^{6/7}$,
   $C_{6/7}=63$ at $C_{\mathrm{spec}}=1$.
3. **$5/7$ corollary (Theorem 3).** $\delta=2/3$ with explicit Dirac–Schwinger Scott
   cancellation: $N\le Z+C_{5/7}Z^{5/7}$, $C_{5/7}=63$ at $C_{\mathrm{spec}}=1$,
   $60$ at the limsup floor $C_{\mathrm{spec}}=0.1385$.
4. **Obstruction constant.** $L_{\mathrm{crit}}=2c/5=4\sqrt2/(15\pi^2)$ (symbolic,
   `tf_virial.py`): any one-body trace lower bound with Lieb–Thirring constant
   $>L_{\mathrm{crit}}$ cannot reach $\nu<7/3$.

**Remaining open input (single scalar):** an explicit all-$Z$ bound
$B(Z)\le C_{\mathrm{spec}}Z^{\mu}$ with $\mu<56/27$ (to beat $8/9$), $\mu=2$ (for
$6/7$), or $\mu=5/3$ (for $5/7$). Everything downstream is exact and verified.
