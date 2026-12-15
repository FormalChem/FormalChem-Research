# WP-4B-3 — Targeted counterexample scan for the 3D Perdew–Sun exchange bound

Stage 4, Track 4B, work package 3. Branch `t3/w4-perdew-sun-bound`. Every number
below was produced by the scripts in this directory and is reproducible from
them; nothing is transcribed from an estimate.

## 1. Object and exact threshold

For a single-spin rank-$N$ state with $0 \preceq \gamma \preceq I$ and density
$\rho(x)=\gamma(x,x)$,

$$X(\gamma)=\tfrac12\iint \frac{|\gamma(x,y)|^2}{|x-y|}\,dx\,dy,
\qquad I[\rho]=\int \rho^{4/3}\,dx,$$

the Perdew–Sun question is whether $X/I$ can exceed

$$C_{\mathrm{PS}}=\frac{1174}{1000}\cdot\frac34\Bigl(\frac6\pi\Bigr)^{1/3}
=1.0924372144738434\ldots$$

Every threshold decision uses the exact 60-digit decimal cube test
$32\pi\cdot1000^3\,r^3-81\cdot1174^3 \gtrless 0$ (equivalent to $r\gtrless C_{\mathrm{PS}}$
because $C_{\mathrm{Dirac}}^3=81/(32\pi)$); the rounded decimal $1.0924372$ is never
used as a cutoff. The $N=1$ Lane–Emden ($n=3$) sharp constant is
$C_1=1.0918171857862$.

| constant | value |
|---|---:|
| $C_{\mathrm{Dirac}}=\tfrac34(6/\pi)^{1/3}$ | 0.9305257363491 |
| $C_1$ (Lane–Emden $n=3$) | 1.0918171857862 |
| $C_{\mathrm{PS}}=\tfrac{1174}{1000}C_{\mathrm{Dirac}}$ | 1.0924372144738 |

## 2. Engines and independent cross-checks

`b3core.py` evaluates exchange with analytic Cartesian-Gaussian electron-repulsion
integrals built from McMurchie–Davidson Hermite coefficients and derivatives of the
Boys function, covering $s,p,d,f$ (angular momentum up to $L=3$, needed for the
$m=3$ vortex orbitals). The denominator $I=\int\rho^{4/3}$ uses a smooth
multi-centre fuzzy-Voronoi (Becke-type) partition for general geometries and an
exact axisymmetric reduction for coaxial chains.

Two genuinely independent routes guard every verified result:

- **Exchange $X$.** The analytic ERI is cross-checked against a second route with
  no shared integral tensor: the closed-form `erf` pair-Coulomb for pure-$s$
  states (machine precision), an azimuthally-reduced Fourier-space Coulomb
  quadrature (`b3fourier.fourier_exchange_axial`) for coaxial chains, and the
  full Fourier-space quadrature (`b3fourier.fourier_exchange`) for general
  $p/d/f$ states. On the verified states the independent route agrees with the
  analytic integrals to $\le 2.7\times10^{-6}$ (relative), and to machine
  precision for the `erf` route.
- **Denominator $I$.** For coaxial chains the density is exactly axisymmetric,
  $\rho(x)=\exp(-2a\rho_\perp^2)D(z)$ for equal exponents, so
  $I=(3\pi/8a)\int D(z)^{4/3}\,dz$ (exact transverse integral) evaluated by
  composite Gauss–Legendre; mixed-exponent chains use the 2D axisymmetric
  quadrature. Two independent orders agree to $\le 8\times10^{-10}$ on every
  chain. For all other geometries two independent Becke partitions (partition
  powers 8 and 13, different node counts) agree to $\le 7.1\times10^{-6}$.
- **Cube test.** The ratio is compared to $C_{\mathrm{PS}}$ in exact 60-digit
  decimal arithmetic; a 90-digit self-check of the algebraic identity for
  $C_{\mathrm{PS}}$ has relative residual $<10^{-45}$.

`selftest.py` validates all of this (56/56 checks): Boys recurrence, overlaps and
Coulomb integrals against brute-force quadrature and exact derivative identities,
the single-Gaussian and single-droplet closed forms, the analytic-vs-Fourier
(including the $m=3$ $(x+iy)^3$ f-orbital) and analytic-vs-`erf` exchange
agreement, the two-partition $I$ agreement, the exact cube test, the Lane–Emden
calibration, the real-space gauge criterion of Section 4 (float vs 60-digit
Decimal), and the verification-gate verdict logic of Section 5.

## 3. Scan families and top ratios

404 records were screened across three families — **356 distinct physical states;
the 48 full-rank complex-$p$ projections coincide with $S^{-1}$** (a full-rank
projection built from complex orbitals equals $S^{-1}$ independently of the
complex mixing, so it reproduces the corresponding real projection). 50
geometry/$N$-incompatible configurations are recorded as explicit construction
skips (`construction_failures`), not dropped silently. **No state exceeds
$C_{\mathrm{PS}}$, and none even exceeds $C_1$**; the maximum ratio over all
families is $1.091792669 < C_1 < C_{\mathrm{PS}}$.

| family | states | max $X/I$ | at | $>C_1$ | $>C_{\mathrm{PS}}$ |
|---|---:|---:|---|---:|---:|
| F1 complex vortex orbitals | 45 | 1.028739 | single $m{=}1$ vortex | 0 | 0 |
| F2 multi-centre $p,d$, $N\le32$ | 348 | 1.000152 | $N{=}32$ chain | 0 | 0 |
| F3 $N{=}8$ Lane–Emden overlap | 11 | 1.091793 | contact $L/R{=}2$ | 0 | 0 |

### F1 — genuinely complex vortex orbitals

Smooth regular vortices $(x\pm iy)^{|m|}e^{-a|r|^2}$ for $m=1,2,3$, toroidal
vortex superpositions, and multi-centre complex combinations with broken
time-reversal symmetry. A single-occupied (rank-1) vortex has $X/I\le1.0287$; its
highest value is the $m=1$ case. Rank-$\ge2$ broken-time-reversal states (random
complex multi-orbital mixtures) stay below $0.84$.

### F2 — multi-centre $p,d$ Cartesian Gaussians, larger $N$

$N\in\{4,8,12,16,20,24,32\}$ on cubic, tetrahedral, octahedral, icosahedral,
chain, core–halo and asymmetric geometries, both as projections ($\gamma^2=\gamma$,
occupations $0/1$) and as general contractions ($0\le n_i\le1$). Coarse-scan ratios
stay at or below $1.000152$ and verified axisymmetric-chain rebuilt ratios reach at
most $1.002109677$ — all well under $C_1$. The coaxial chains are verified with the
exact axisymmetric $I$ reduction and the azimuthally-reduced Fourier exchange
(Section 2).

### F3 — $N=8$ Lane–Emden post-contact overlap

The Lane–Emden ($n=3$) droplet orbital $\sqrt{\rho}$ is fitted by 8 $s$-Gaussians;
a single fitted orbital reproduces $C_1$ to $2.2\times10^{-5}$ (the exact radial
droplet reproduces $C_1$ to $7\times10^{-9}$), satisfying the $\le10^{-4}$
calibration target at contact. Eight such orbitals are placed on a cube and
Löwdin-orthonormalised; $L/R$ is scanned from contact downward. The ratio sits at
$C_1$ at contact and **decreases monotonically as the droplets overlap** — post-contact
overlap produces no ascent above $C_1$:

| $L/R$ | 2.00 | 1.60 | 1.50 | 1.20 | 1.00 | 0.70 |
|---|---:|---:|---:|---:|---:|---:|
| $X/I$ | 1.091793 | 1.091759 | 1.091696 | 1.090290 | 1.085352 | 1.061140 |

Radial and angular quadrature convergence were checked **separately** at the
actual overlap points $L/R=1.5$ and $L/R=1.2$ (fixed partition power 8), and the
results are recorded in `verify_gate.json` and `summary.json`: radial refinement
(orders 36 vs 64) agrees to $\le6\times10^{-7}$ and angular refinement (orders
18→36 vs 30→60) to $\le3\times10^{-8}$; the two Becke partitions agree to
$\le7.1\times10^{-6}$ across the whole $L/R$ curve.

## 4. Gauge-invariant complexity check (real space)

Genuine complexity is measured by the **gauge-invariant real-space ring
invariant** on the reconstructed 1-RDM kernel
$\gamma(x,y)=\sum_i \phi_i(x)\,n_i\,\phi_i(y)^*$:

$$\mathcal R(x,y,z)=\frac{\bigl|\mathrm{Im}\,[\gamma(x,y)\gamma(y,z)\gamma(z,x)]\bigr|}
{\bigl|\gamma(x,y)\gamma(y,z)\gamma(z,x)\bigr|},$$

maximised over spatial witness triples (not the primitive-basis product
$P_{ij}P_{jk}P_{ki}$, which depends on the labelling). A rank-1 state has
$\gamma(x,y)=\phi(x)\phi(y)^*$, so its ring product is real and
$\mathcal R\approx0$ (`no_nonzero_ring_on_probe_grid`); a nonzero $\mathcal R$
requires rank $\ge2$ with broken time-reversal symmetry. The kernel is evaluated
in the well-conditioned orbital form, and triples whose smallest $|\gamma|$ factor
is near a node are rejected, so rank-1 roundoff never masquerades as complexity.

Of the 404 records, **121 are genuinely complex** ($\mathcal R>10^{-6}$, up to
$0.99999$) and the remaining 283 fall in `no_nonzero_ring_on_probe_grid` (280 of
which sit below $10^{-12}$ on the finite probe grid; absence of a nonzero ring on a
finite probe grid does not by itself prove global gauge-reality). The three
`vortex_shell_rank3` states give $\mathcal R=0.6$ exactly at the spatial witnesses
$(1,0,0),(0,1,0),(1,1,0)$. For **all 121 genuinely complex records**, the saved
three-point spatial witnesses are directly re-computed in 60-digit `decimal`
arithmetic on the actual saved state without re-searching; float and Decimal agree
to $\le2.3\times10^{-16}$. The mandatory pure-gauge regression (a per-orbital global $U(1)$ phase applied to
real orbitals, which acts as a per-site phase for localized orbitals) confirms
numerical invariance to $\le2.2\times10^{-14} \ll 10^{-12}$ (saved self-test value
`1.425e-14`), kept distinct from the `no_nonzero_ring_on_probe_grid` class. No
genuinely complex state exceeds $C_1$.

## 5. Verification gate and verdict

`verify_gate.py` rebuilds 92 states — the top 30 by ratio, every raw $C_{\mathrm{PS}}$
exceedance, all 11 Lane–Emden states, the 8 largest genuinely-complex states, all
9 $f$ ($l{=}3$) and the 5 top $d$ ($l{=}2$) states, the 3 vortex-shell states, and
all 52 coaxial chains with $N\ge16$ (including $N{=}16$, $L/R$ scale $0.9$) — from
their saved orbital parameters, and applies: full reconstruction with
$P=C\,\mathrm{diag}(n)\,C^\dagger$, Hermiticity $P=P^\dagger$ and $S=S^\dagger$,
positive-definite $S$, generalised occupations $0\le\lambda_i\le1$, the exact
trace $N_{\mathrm{phys}}=\mathrm{Tr}(PS)$ against $\sum_i n_i$ and the saved trace
(and integer $N$ for projections), the rebuilt exchange against the saved value;
the independent $X$ cross-check; the two independent $I$ estimates; the exact cube
test; and the real-space ring invariant re-verified in 60-digit Decimal.

Input, schema and coverage are validated first (non-empty rows, record count,
no duplicate keys, all three families, all target $N$ in F2, the contact and
overlap $L/R$ in F3); a malformed scan JSON (bad syntax, duplicate key, or `NaN`)
yields a clean `GATE_FAILED`, never an uncaught exception.

Results: **0 raw floating-point exceedances** of $C_{\mathrm{PS}}$, **0 invalid
reconstructions**, **0 precision failures**. The maximum verified ratio is
$1.09179269$, below $C_{\mathrm{PS}}=1.09243721$. Every independent-$X$ spread is
$\le2.7\times10^{-6}$ and every two-estimate $I$ spread is $\le7.1\times10^{-6}$
($\le8\times10^{-10}$ on the chains); the previously precision-flagged extended
chains now pass cleanly through the exact axisymmetric routes.

**Verdict: `UNDECIDED`.** No state in the genuinely complex vortex, multi-centre
$p/d$ up to $N=32$, or $N=8$ Lane–Emden post-contact families is a counterexample,
and this scan is not a proof of the bound. The result is consistent with the
Stage 3 finding (no physical counterexample; the empirical ceiling is $C_1$,
attained only by the separated Lane–Emden droplet).

Policy (strict precedence): (1) any input/schema/coverage/reconstruction/trace/
precision gate failure emits `GATE_FAILED`, with every raw exceedance still
preserved in `raw_exceedances_scan` and `raw_exceedances_rebuilt`; (2) otherwise,
any raw floating-point $C_{\mathrm{PS}}$ exceedance — recorded verbatim from the
scan and never overwritten by its rebuilt value nor downgraded to `UNDECIDED` —
emits `CANDIDATE_REQUIRES_VERIFICATION` pending exact/interval or Lean
certification; (3) otherwise `UNDECIDED`. The two-estimate spreads are convergence
diagnostics only: no ratio is ever certified by a two-grid difference as a
"conservative upper bound".

## 6. Files

- `b3core.py` — constants, exact cube test, analytic $s/p/d/f$ ERIs, overlaps, two
  $I$ quadratures, exact axisymmetric chain reduction, Lane–Emden droplet and its
  Gaussian fit, `erf` pure-$s$ route, 60-digit real-space ring.
- `b3fourier.py` — independent Fourier-space exchange (general and axisymmetric).
- `b3states.py` — state construction, physical checks, real-space ring, geometries.
- `selftest.py` → `selftest_results.json` — 56 engine and gate-logic checks.
- `scan.py` → `scan_results.json` — the three-family screen (raw records).
- `refresh_rings.py` — recompute the real-space ring fields on the saved records
  (a pure deterministic function; equivalent to a fresh `scan.py` ring pass).
- `verify_gate.py` → `verify_gate.json` — independent reconstruction + cross-check gate.
- `make_summary.py` → `summary.json` — assembled results with one unified verdict.

All JSON is strict RFC 8259 (`allow_nan=False`, duplicate keys rejected) with no
absolute personal paths.
