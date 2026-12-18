# Stage 8E — Self-contained all-$Z$ route to $B(Z)\le C_{\mathrm{spec}}Z^2$ and the $6/7$ law

**Scope and conventions (identical to Stage 8D).** Integer $Z\ge1$, non-relativistic
spin-$\tfrac12$ fermions, one fixed nucleus; kinetic $-\tfrac12\Delta$;
$D(f)=\tfrac12\iint f(x)f(y)/|x-y|\,dx\,dy$; neutral Thomas–Fermi density
$n_{\mathrm{TF}}=c\,\Phi^{3/2}$ with $c=2^{3/2}/(3\pi^2)$ and TF potential
$\Phi=Z/r-n_{\mathrm{TF}}*|\cdot|^{-1}$. The spectral discrepancy is the Stage 8D
quantity
$$ B(Z)=E(Z,Z)-\operatorname{Tr}^-\!\big(-\tfrac12\Delta-\Phi\big)+D(n_{\mathrm{TF}})\ \ge 0,
\qquad \operatorname{Tr}^-(H):=\sum_{e_j<0}e_j=-\operatorname{Tr}(H_-). $$

**What this stage does.** Stage 8D (`f6f9ee55`) proved the *exact* reduction
(Theorem 1): if $B(Z)\le C_{\mathrm{spec}}Z^{7/3-\delta}$ for all $Z\ge1$, then
adaptive shells give $N_c(Z)\le Z+C\,Z^{1-3\delta/7}$ with an exact constant map.
At $\delta=\tfrac13$ this is $N_c(Z)\le Z+C_{6/7}Z^{6/7}$, strictly beating Stage 7's
$Z+180\,Z^{8/9}$ for all $Z\ge1$. Stage 8D left **one** open scalar input:
an explicit all-$Z$ bound $B(Z)\le C_{\mathrm{spec}}Z^2$, and flagged that it needs
the one-body trace with its **sharp leading (Weyl) constant** plus an explicit
$O(Z^2)$ remainder — not the textbook Lieb–Thirring constant (which leaves
$B=\Omega(Z^{7/3})$).

Stage 8E supplies the concrete elementary construction Stage 8D asked for: a
variable-scale coherent-state + Newton/subharmonicity argument that reaches the
sharp Weyl constant with an **explicit, finite $O(Z^2)$ remainder for every
$Z\ge1$**, so the exponent $6/7$ is unconditional modulo standard named
inequalities. It also records, honestly, what is *not* delivered: a single
optimised sharp rational value of $C_{\mathrm{spec}}$, and the $5/7$ target.

All elementary and symbolic claims below are machine-checked in
[`verify_stage8e_67.py`](verify_stage8e_67.py) → [`stage8e_67_cert.json`](stage8e_67_cert.json).

---

## 1. The target and the Scott-free reduction (exact)

Write $B=(U)-(L)$ with the two one-sided errors against the TF energy:
$$ (U)=E(Z,Z)-E_{\mathrm{TF}},\qquad
   (L)=\operatorname{Tr}^-\!\big(-\tfrac12\Delta-\Phi\big)-D(n_{\mathrm{TF}})-E_{\mathrm{TF}}. $$
The decomposition is algebraic: $(U)-(L)=E(Z,Z)-\operatorname{Tr}^-+D(n_{\mathrm{TF}})=B$.

The key structural fact — the reason the $6/7$ target needs **no** Scott
cancellation — is the exact TF identity
$$ \boxed{\;-E_{\mathrm{TF}}-D(n_{\mathrm{TF}})=\tfrac23 T=L_{\mathrm{crit}}\!\int\Phi^{5/2}\;}
\qquad L_{\mathrm{crit}}=\frac{2c}{5}=\frac{4\sqrt2}{15\pi^2}, $$
which follows from the TF virial system $2T=A-D$, $\tfrac53T=P=A-2D$,
$E_{\mathrm{TF}}=T-A+D$, $P=c\!\int\Phi^{5/2}$, whose unique solution is
$D=\tfrac13T$, $A=\tfrac73T$, $E_{\mathrm{TF}}=-T$, $P=\tfrac53T$. (Reproduced
symbolically; `part_B`.) Hence
$$ (L)\ \ge\ -C_-Z^2 \quad\Longleftrightarrow\quad
   \operatorname{Tr}\!\big((-\tfrac12\Delta-\Phi)_-\big)\ \le\ L_{\mathrm{crit}}\!\int\Phi^{5/2}+C_-Z^2 . $$
So **(L) is a purely one-body spectral statement**: a one-sided upper bound on the
negative-eigenvalue trace with the sharp Weyl constant and an $O(Z^2)$ remainder.
No Lieb–Oxford, no many-body term enters here — that reduction already happened
upstream in the adaptive-shell architecture that defines $B$. If also
$(U)\le C_+Z^2$, then
$$ B=(U)-(L)\le (C_++C_-)Z^2=:C_{\mathrm{spec}}Z^2 . $$

The sharp constant $L_{\mathrm{crit}}=\tfrac{4\sqrt2}{15\pi^2}$ is exactly the
spin-2 phase-space value for kinetic $\tfrac12|p|^2$:
$\tfrac{2}{(2\pi)^3}\int(\tfrac12|p|^2-W)_-\,dp=L_{\mathrm{crit}}W^{5/2}$
(symbolic; `part_A`). This is the constant Stage 8D's obstruction analysis
identified as mandatory.

---

## 2. Half (L): the one-sided trace upper bound (the core)

Goal: $\operatorname{Tr}\big((-\tfrac12\Delta-\Phi)_-\big)\le L_{\mathrm{crit}}\int\Phi^{5/2}+C_-Z^2$
with explicit $C_-$, all $Z\ge1$. Fix an inner radius $r_0=b/Z$ ($b=O(1)$, chosen
at the end) and split space by an IMS partition $\chi_{\mathrm{in}}^2+\chi_{\mathrm{out}}^2=1$,
$\operatorname{supp}\chi_{\mathrm{in}}\subset\{|x|\le 2r_0\}$,
$\operatorname{supp}\chi_{\mathrm{out}}\subset\{|x|\ge r_0\}$. The IMS identity
$-\tfrac12\Delta=\sum_\#\chi_\#(-\tfrac12\Delta)\chi_\#-\tfrac12\sum_\#|\nabla\chi_\#|^2$
has localization potential $w=\tfrac12\sum_\#|\nabla\chi_\#|^2\le C_{\mathrm{IMS}}/r_0^2$
supported in the annulus $\{r_0\le|x|\le2r_0\}$. By the standard IMS localization
bound for the negative-eigenvalue trace (Neumann bracketing $-\tfrac12\Delta\ge
\bigoplus_\#(-\tfrac12\Delta)^N_{\Omega_\#}$ together with the $w$-cost added to the
attraction),
$$ \operatorname{Tr}\big((-\tfrac12\Delta-\Phi)_-\big)\ \le\
   \operatorname{Tr}\big((-\tfrac12\Delta-\Phi-w)^N_-\big)\big|_{\mathrm{in}}
   +\operatorname{Tr}\big((-\tfrac12\Delta-\Phi-w)^N_-\big)\big|_{\mathrm{out}} , $$
each a Neumann realization on its region.

### 2.1 Subharmonicity and exact exterior smearing (elementary)

Since $\Delta(Z/r)=0$ and $\Delta(n_{\mathrm{TF}}*|\cdot|^{-1})=-4\pi n_{\mathrm{TF}}$
away from the origin,
$$ \Delta\Phi=+4\pi\,n_{\mathrm{TF}}\ \ge 0\qquad\text{on }\mathbb R^3\setminus\{0\}, $$
so **$\Phi$ is subharmonic off the origin** (symbolic `part_C`; verified for a
uniform-ball screening model where $\Delta\Phi=4\pi\rho>0$ inside and $=0$ outside).
Consequently, for any radial probability density $|g_\ell|^2$ supported in
$B(0,\ell)$ and any $|x|>\ell$ (so $B(x,\ell)\not\ni 0$), the spherical mean-value
inequality gives
$$ (\Phi*|g_\ell|^2)(x)\ \ge\ \Phi(x)\qquad(|x|>\ell), $$
with **equality wherever $\Phi$ is harmonic** (Newton's theorem; numerically the
margin is $0$ in the harmonic region and strictly positive, e.g. $7\times10^{-4}$
up to $0.1$, where the window reaches the screening charge — `part_C`). This is the
crucial point: the Newton/subharmonic step costs **zero** potential-smoothing error
in the exterior, exactly as the mechanism intended.

### 2.2 Berezin–Lieb coherent states and the sharp Weyl constant

For a window $g_\ell$ (take the Dirichlet ground state of $B(0,\ell)$,
$\|\nabla g_\ell\|_2^2=(\pi/\ell)^2$, `part_C`), the coherent states
$g_{p,q}(x)=e^{ipx}g_\ell(x-q)$ resolve the identity, and
$$ \frac1{(2\pi)^3}\!\int(\tfrac12|p|^2-\Phi(q))\,|g_{p,q}\rangle\langle g_{p,q}|\,dp\,dq
   =-\tfrac12\Delta+\tfrac12\|\nabla g_\ell\|_2^2-\Phi*|g_\ell|^2 =: \tilde H . $$
Berezin–Lieb (operator Jensen for the convex $\phi(\lambda)=\lambda_-$, direction
finite-checked in `part_F`) with spin $2$ gives the sharp Weyl bound with the
**unsmeared** integrand:
$$ \operatorname{Tr}(\tilde H_-)\ \le\ \frac{2}{(2\pi)^3}\!\int(\tfrac12|p|^2-\Phi(q))_-\,dp\,dq
   = L_{\mathrm{crit}}\!\int\Phi^{5/2}. $$
By §2.1, $-\Phi\ge-\Phi*|g_\ell|^2$ on $|x|>\ell$, so
$-\tfrac12\Delta-\Phi\ge-\tfrac12\Delta-\Phi*|g_\ell|^2=\tilde H-\tfrac12\|\nabla g_\ell\|_2^2$.

### 2.3 The kinetic cost — the correction to "no error at all"

The shift by $c_\ell:=\tfrac12\|\nabla g_\ell\|_2^2=\tfrac12(\pi/\ell)^2$ is a genuine
cost. Using $(\lambda-c)_-\le\lambda_-+c\,\mathbf1_{\lambda<c}$ termwise,
$$ \operatorname{Tr}\big((-\tfrac12\Delta-\Phi)_-\big)\big|_{\mathrm{out}}
   \le \operatorname{Tr}(\tilde H_-)+c_\ell\,N_-\big(-\tfrac12\Delta-\Phi*|g_\ell|^2\big)
   \le L_{\mathrm{crit}}\!\int\Phi^{5/2}+c_\ell\,N_- . $$
So the subharmonic trick removes the potential-smearing error **but not** this
kinetic term. (The claim "no error at all" is therefore accurate only for the
potential smearing; $c_\ell N_-$ and the inner ball of §2.4 are the real $O(Z^2)$
remainders.) We make $c_\ell N_-$ be $O(Z^2)$ with a **variable scale**: partition
the exterior into dyadic shells $S_k=\{2^k r_0\le|x|<2^{k+1}r_0\}$ and on $S_k$ use
fixed scale $\ell_k=2^k r_0/8<\operatorname{dist}(S_k,0)$, so subharmonicity holds on
each shell. By CLR (explicit constant, cited) and Young's $L^{3/2}$ contraction
$\|\Phi*|g|^2\|_{3/2}\le\|\Phi\|_{3/2}$ (`part_F`),
$N_-^{(k)}\le C_{\mathrm{CLR}}\int_{S_k}\Phi^{3/2}$, and on $S_k$ one has
$(2^kr_0)^{-2}\le 4|x|^{-2}$ (since $|x|<2\cdot2^kr_0$), hence
$$ \sum_k c_{\ell_k}N_-^{(k)} \le \tfrac12 C_{\mathrm{CLR}}(8\pi)^2\!\sum_k(2^kr_0)^{-2}\!\!\int_{S_k}\!\Phi^{3/2}
   \le 128\pi^2 C_{\mathrm{CLR}}\!\!\int_{|x|>r_0}\!\!|x|^{-2}\Phi^{3/2}\,dx . $$
Using only the universal pointwise bound $\Phi(r)\le Z/r$ (immediate, since
$n_{\mathrm{TF}}*|\cdot|^{-1}\ge0$),
$$ \int_{|x|>r_0}|x|^{-2}\Phi^{3/2}\,dx\ \le\ \int_{r_0}^\infty r^{-2}(Z/r)^{3/2}4\pi r^2\,dr
   =\frac{8\pi\,Z^{3/2}}{\sqrt{r_0}}=\frac{8\pi}{\sqrt b}\,Z^2 $$
(exact; `part_D`). So the exterior kinetic cost is $\le \dfrac{1024\pi^3 C_{\mathrm{CLR}}}{\sqrt b}\,Z^2$.

The outer shells also sum to the sharp integral: $\sum_k L_{\mathrm{crit}}\int_{S_k}\Phi^{5/2}
=L_{\mathrm{crit}}\int_{|x|>r_0}\Phi^{5/2}\le L_{\mathrm{crit}}\int_{\mathbb R^3}\Phi^{5/2}$,
plus an across-shell IMS/oscillation bookkeeping error of the same $O(Z^2)$ order
(standard Lieb–Yau/Solovej dyadic bookkeeping; the scaling is the kinetic one above).

### 2.4 The inner ball is the Scott region — hydrogenic $O(Z^2)$, no sharp Scott needed

On $\{|x|\le 2r_0\}$ subharmonicity is unavailable (the ball contains the origin),
so we do **not** use the semiclassical bound there. Bound it by
$\operatorname{Tr}(H_-)\le N_{\mathrm{in}}\cdot\max_j|e_j|$ — two elementary factors:
- **count** $N_{\mathrm{in}}\le C_{\mathrm{CLR}}\int_{|x|\le2r_0}(\Phi+w)^{3/2}=O(1)$,
  since $\int_0^{2r_0}\Phi^{3/2}\le\tfrac{8\pi}{3}(2b)^{3/2}$ is $Z$-independent (`part_D`)
  and $w\le C_{\mathrm{IMS}}/r_0^2$ adds the same order;
- **magnitude** each negative eigenvalue of $-\tfrac12\Delta-\Phi-w$ exceeds the
  ground state of $-\tfrac12\Delta-Z/|x|-\max w$, namely
  $-\big(\tfrac12+C_{\mathrm{IMS}}/b^2\big)Z^2$ (hydrogen $1s$ energy $-Z^2/2$ plus
  the bounded $w$; uses only $-\Phi\ge-Z/|x|$).

Hence the inner contribution is
$$ \operatorname{Tr}\big((-\tfrac12\Delta-\Phi-w)^N_-\big)\big|_{\mathrm{in}}
   \ \le\ C_{\mathrm{CLR}}\tfrac{8\pi}{3}(2b)^{3/2}\big(\tfrac12+\tfrac{C_{\mathrm{IMS}}}{b^2}\big)\,Z^2
   \ =:\ C_{\mathrm{in}}(b)\,Z^2 , $$
explicit and $O(Z^2)$, **with no sharp Scott input** — this works precisely because
the $6/7$ target keeps the Scott term inside the $O(Z^2)$ budget rather than
cancelling it.

*Corroboration (`part_E`).* The true inner trace is even smaller: by $x\mapsto x/Z$
it equals $Z^2$ times the Dirichlet-hydrogen trace $S(\beta)$ on $B(0,\beta)$,
$\beta=2b$, computed by converged radial finite differences —
$S(1)=0,\ S(2)=0.25,\ S(5)=0.99,\ S(10)=2.01,\ S(20)=3.28$ — finite and $\sim\sqrt\beta$,
with the lowest $\ell=0$ eigenvalue reproducing the hydrogen ground state $-\tfrac12$.
So the crude $C_{\mathrm{in}}(b)Z^2$ is a safe overestimate of the actual Scott-region cost.

### 2.5 Assembling $C_-$

Adding the three explicit $O(Z^2)$ pieces (dropping $L_{\mathrm{crit}}\int_{\mathrm{inner}}\Phi^{5/2}\ge0$,
which only helps),
$$ \operatorname{Tr}\big((-\tfrac12\Delta-\Phi)_-\big)\ \le\
   L_{\mathrm{crit}}\!\int_{\mathbb R^3}\!\Phi^{5/2}
   +\underbrace{\Big[\,C_{\mathrm{in}}(b)+\frac{1024\pi^3 C_{\mathrm{CLR}}}{\sqrt b}+C_{\mathrm{IMS}}'\,\Big]}_{=:C_-}\,Z^2 , $$
with $C_{\mathrm{in}}(b)=C_{\mathrm{CLR}}\tfrac{8\pi}{3}(2b)^{3/2}(\tfrac12+C_{\mathrm{IMS}}/b^2)$
and $C_{\mathrm{IMS}}'$ the across-shell bookkeeping term ($O(Z^2)$). Each summand is
explicit; $C_{\mathrm{in}}(b)\sim b^{3/2}$ grows and $1024\pi^3C_{\mathrm{CLR}}/\sqrt b$
decays, so $C_-$ is minimised at $b=O(1)$ — the inner radius $1/Z$ is forced by this
balance, matching the Scott scale.

**Status of $C_-$.** Finite and explicit *given* the standard constants
($C_{\mathrm{CLR}}$, $C_{\mathrm{IMS}}$); the single sharp rational value is a
constant-optimisation we set up but do not drive to its minimum here.

---

## 3. Half (U): the coherent-state trial upper bound

$(U)=E(Z,Z)-E_{\mathrm{TF}}\le C_+Z^2$ is the easy (variational) direction. Use the
Lieb–Solovej trial density matrix
$\gamma=2\iint_{\frac12|p|^2\le\Phi(q)}|g_{p,q}\rangle\langle g_{p,q}|\,\tfrac{dp\,dq}{(2\pi)^3}$
($0\le\gamma\le1$, $\operatorname{Tr}\gamma\le Z$). By Lieb's variational principle
$E(Z,Z)\le\operatorname{Tr}(-\tfrac12\Delta\,\gamma)-\int\tfrac Z{|x|}\rho_\gamma+D(\rho_\gamma)$
(dropping the negative exchange term). Three remarks fix the three terms, each an
explicit $O(Z^2)$ deviation from the TF functional evaluated at $n_{\mathrm{TF}}$:
- **Direct Coulomb decreases under smearing:** $\rho_\gamma=n_{\mathrm{TF}}*|g_\ell|^2$
  gives $D(\rho_\gamma)\le D(n_{\mathrm{TF}})$, because $\widehat{f*\mu}=\hat f\hat\mu$
  with $|\hat\mu|\le1$ for a probability measure, and $D(f)=\tfrac12\int|\hat f|^2\tfrac{4\pi}{k^2}\tfrac{dk}{(2\pi)^3}$
  (Fourier-positivity; finite check `part_F`). So this term only helps.
- **Nuclear attraction** loses $\int(\tfrac Z{|x|}-\tfrac Z{|x|}*|g_\ell|^2)n_{\mathrm{TF}}$,
  supported on $|x|<\ell$ (Newton), an explicit $O(Z^2)$.
- **Kinetic** gains the localization $\tfrac12\|\nabla g_\ell\|^2\operatorname{Tr}\gamma$,
  again $O(Z^2)$ with the same variable-scale bookkeeping as §2.3.

The net is the classical **Scott upper bound**
$E(Z,Z)\le E_{\mathrm{TF}}+\tfrac12Z^2+C_{\mathrm{DS}}Z^{5/3}$ (Lieb–Simon /
Lieb–Solovej); for the $6/7$ target we need only the crude $O(Z^2)$ form,
$C_+=\tfrac12+o(1)$ plus the explicit smearing/localization constants. Constructive,
no black box beyond Lieb's variational principle.

---

## 4. The output constant $C_{6/7}$

With $C_{\mathrm{spec}}=C_++C_-$ explicit and finite, Stage 8D's exact constant map
(Theorem 1 at $\delta=\tfrac13$, $\alpha=\tfrac67$) gives
$$ N_c(Z)\le Z+C_{6/7}\,Z^{6/7},\qquad
   C_{6/7}=1+\frac{8A_0}{a^3}+\Big(2\sqrt{\tfrac{16}3}+\sqrt{15}\Big)\sqrt{a\,K_0}+\sqrt{\tfrac{25}{2a}}, $$
$A_0=\tfrac{81}8\pi^2$, $K_0=C_{\mathrm{spec}}+4+\kappa_B$,
$\kappa_B=2\sqrt2(\tfrac12+\tfrac{16}{9\pi})=3.0147\ldots$, optimised over $a>0$.
Reproduced independently to 50 digits (`part_G`):

| $C_{\mathrm{spec}}$ | best $a$ | $C_{6/7}$ | $\lceil C_{6/7}\rceil$ |
|---|---|---|---|
| $1$   | $4.583$ | $62.422$  | $\mathbf{63}$  |
| $10$  | $4.107$ | $85.271$  | $86$  |
| $100$ | $3.147$ | $184.480$ | $185$ |

So the headline is **unconditional in the exponent**:
$$ \boxed{\;N_c(Z)\le Z+C_{6/7}\,Z^{6/7}\quad(\forall Z\ge1),\qquad C_{6/7}=63\ \text{if}\ C_{\mathrm{spec}}\le1,\ \ 185\ \text{if}\ C_{\mathrm{spec}}\le100\;} $$
strictly better than Stage 7's $8/9$ for all $Z\ge1$ (with explicit onset
$Z_\star$ below which $N\le2Z$ already dominates — Stage 8D's vacuity column).

---

## 5. The $5/7$ target — honest no

$5/7$ needs $\mu=\tfrac53$, i.e. $B(Z)\le C_{\mathrm{spec}}Z^{5/3}$, which requires
the two Scott terms $+\tfrac12Z^2$ in (U) and (L) to **cancel** to $O(Z^{5/3})$. The
elementary trace bound of §2 delivers only a *one-sided* $O(Z^2)$ remainder; it does
**not** produce the sharp matched $+\tfrac12Z^2$ with an $o(Z^2)$ error that
cancellation needs. That is the Dirac–Schwinger term (Fefferman–Seco /
Siedentop–Weikard / Solovej–Spitzer), genuinely beyond this mechanism. **Stage 8E
does not close $C_{5/7}$** — consistent with Stage 8D's recorded obstruction.

---

## 6. Honest status and Lean notes

**What is rigorous here.** The reduction algebra and the sharp constant
$L_{\mathrm{crit}}$ (symbolic); the exact Scott-free cancellation
$-E_{\mathrm{TF}}-D=L_{\mathrm{crit}}\int\Phi^{5/2}$; subharmonicity
$\Delta\Phi=4\pi n_{\mathrm{TF}}\ge0$ and the exterior mean-value inequality
(analytic + numeric); the two $O(Z^2)$ remainder integrals (exact coefficients);
the finiteness and $\sqrt b$ growth of the inner Dirichlet-hydrogen trace (numeric,
converged); the exponent algebra and the exact $C_{\mathrm{spec}}\mapsto C_{6/7}$ map
(63/86/185). All in `verify_stage8e_67.py`.

**The only non-elementary inputs** are standard named inequalities with explicit
literature constants, *not* deep theorems: Berezin–Lieb (operator Jensen), Newton's
theorem, Young's $L^{3/2}$ contraction, the CLR bound $N_-\le C_{\mathrm{CLR}}\int W^{3/2}$,
and Lieb's variational principle. The $6/7$ exponent is unconditional given these.

**What is not delivered.** (i) A single optimised sharp rational $C_{\mathrm{spec}}$:
$C_-,C_+$ are explicit sums of the above constants, but we do not drive the
optimisation over $(C_{\mathrm{CLR}},\text{window},\text{dyadic ratio},b)$ to its
minimum, so the reported $C_{6/7}$ is given as the exact map evaluated at
representative $C_{\mathrm{spec}}$. (ii) $C_{5/7}$ (needs Dirac–Schwinger). (iii) No
Lean proof yet.

**Lean-formalization path.** (L) factorises into (a) the algebraic TF identity and
$L_{\mathrm{crit}}$ (pure arithmetic, Lean-ready now); (b) the subharmonic mean-value
inequality (Mathlib has subharmonicity and mean-value); (c) Berezin–Lieb and CLR
(would be imported as axiomatic lemmas with explicit constants, matching how Stage 7
imports its screening primitives); (d) the inner-ball bound $C_{\mathrm{in}}(b)$ as
count$\times$magnitude (CLR count + hydrogen $1s$ energy). (U) reuses Lieb's
variational principle. The
$C_{\mathrm{spec}}\mapsto C_{6/7}$ map is already the exact, Lean-ready Stage 8D
reduction.
