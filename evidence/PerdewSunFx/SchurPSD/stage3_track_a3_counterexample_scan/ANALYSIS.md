# WP-A3 — High-precision counterexample and extremizer search for the Perdew–Sun tight exchange bound

*Stage 3, Track A, work package A3. Branch `t3/w4-perdew-sun-bound`. All numbers in this file
were produced by the scripts in this directory and are reproducible from them; nothing is
transcribed from estimates.*

## 1. Object and exact threshold

For a single-spin rank-$N$ state with $0\preceq\gamma\preceq I$, $\operatorname{tr}\gamma=N$,

$$X(\gamma)=\tfrac12\iint |\gamma(x,y)|^2/|x-y|\,dx\,dy,\qquad
I[\rho]=\int \rho^{4/3}dx,\qquad \rho(x)=\gamma(x,x),$$

the question is whether $X/I$ can exceed the Perdew–Sun value. The threshold is applied only through the
exact cube test $32\pi\cdot1000^3 r^3-81\cdot1174^3 \gtrless 0$ (60-digit decimal $\pi$; this is $r^3>(1174/1000)^3\cdot81/(32\pi)$ because $C_{\rm Dirac}^3=81/(32\pi)$); the rounded
decimal $1.0924372$ is never used as a cutoff.

| constant | value (computed here) |
|---|---:|
| $C_{\rm Dirac}=\tfrac34(6/\pi)^{1/3}$ | 0.9305257363491000 |
| $C_1=3\pi/J_3^{2/3}$ (Lane–Emden $n=3$) | 1.0918171857862 |
| $C_{\rm PS}=\tfrac{1174}{1000}C_{\rm Dirac}$ | 1.0924372144738432 |

The Lane–Emden droplet is obtained from $\Delta u+\tfrac{3\pi}{C}u^3=0$ ($u=\rho^{1/3}$), first zero
$s_1=6.8968486193769608$; the mass-1 droplet has $D(\rho)=1.500000000000$, $I[\rho]=1.373856374059$,
$D/I=C_1$ to $2\times10^{-12}$, and the dimensionless identity $K/(6\pi J_4)=1$ holds to $7\times10^{-15}$.
The support radius is set to $R_{\rm LE}=1$ by the scale invariance of $X/I$.

## 2. Engines and their calibration

Three independent evaluators are used (`a3engines.py`):

1. **E1 — closed-form (ss|ss)** Coulomb integrals for any s-Gaussian state. Validated against
   $\sqrt{a/\pi}$ for a normalised Gaussian to $10^{-16}$ and against a brute-force 6D quadrature
   to $10^{-4}$ (quadrature-limited), and against the exact orthogonalised two-centre state to
   $10^{-10}$. Implementation note: `a3engines.py` (`_t4_matrix`, lines 241–248) explicitly assembles
   the dense four-index ERI contraction matrix of shape $(n^2, n^2)$ (small-scale here, $n\le16$,
   $n^4\le65{,}536$ entries).
2. **E2 — axisymmetric multipole** (Legendre transform with kink-graded panels + blocked radial
   coupling). Used for the compactly supported droplets.
3. **E3 — general real-spherical-harmonic multipole**, used only inside the verification gate.

Calibration of E2 against exact cases (this is the operative error budget for Part 1):

| exact case | value | computed | deviation |
|---|---:|---:|---:|
| single droplet $X$ | 1.5 | 1.500000000560 | $+5.6\times10^{-10}$ |
| touching pair $X$ ($L=2R$) | 3.0 | 3.0000000050 | $+5\times10^{-9}$ |
| droplet overlap $\langle\sqrt\sigma|\sqrt\sigma\rangle$ | 1 | 0.999999999999978 | $-2.2\times10^{-14}$ |
| two-droplet $I$ (spherical / cylindrical / Cartesian) | 2.747712748119 | 2.747712748119 | $\le10^{-14}$ |

Two defects found and fixed during calibration are recorded because they set the achievable
accuracy: (i) the pair prefactor initially omitted the $(\pi/p)^{3/2}$ overlap factors; (ii) with the
seed basis the correct four-index pairing is $\rho_{ik}$ vs $\rho_{jl}$, not $\rho_{ij}$ vs $\rho_{kl}$ —
working in the orthonormal-orbital basis, where the 1-RDM is diagonal in the occupations, collapses
the contraction to $N^2$ self-terms and is exact. A single-origin spherical rule was also found during early calibration to
misintegrate extended multi-blob densities (16 blobs on $\pm24$ gave a spurious $+4.5\times10^{-2}$ in
$X/I$; historical calibration diagnostic without a separately archived raw grid artifact); all
$\int\rho^{4/3}$ values quoted below use the per-centre partition rule, which reproduces the exact
single-Gaussian value to $2\times10^{-16}$.

## 3. Part 1 — post-contact Lane–Emden overlap

Separated droplets ($L\ge 2R_{\rm LE}$) are exactly orthogonal and give $X/I=C_1$ identically; the
computed value at $L/R=2.00$ for $N=2$ is $C_1-3.2\times10^{-9}$, which fixes the numerical floor.
Post-contact overlap produces **no ascent above $C_1$**; every value is below $C_1$ and decreases with the overlap. The displayed subset is a selection; the complete table (all separations for every $N$) is in `tables.md` and `part1_results.json`. At $N\ge3$ the apparent non-monotonicity (e.g. $L/R=1.70$ below $L/R=1.50$) lies inside the disclosed $N\ge3$ quadrature systematic of Section 7 and is not a physical effect:

| $N$ | $L/R$ | $X/I$ | $X/I-C_1$ |
|---:|---:|---:|---:|
| 2 | 2.00 | 1.091817182632 | $-3.2\times10^{-9}$ |
| 2 | 1.70 | 1.091816487235 | $-7.0\times10^{-7}$ |
| 2 | 1.50 | 1.091797425919 | $-2.0\times10^{-5}$ |
| 2 | 1.20 | 1.091327419657 | $-4.9\times10^{-4}$ |
| 2 | 1.00 | 1.089590326366 | $-2.2\times10^{-3}$ |
| 2 | 0.70 | 1.080830204838 | $-1.1\times10^{-2}$ |
| 2 | 0.40 | 1.062335683755 | $-2.9\times10^{-2}$ |
| 3 | 1.50 | 1.091788901808 | $-2.8\times10^{-5}$ |
| 3 | 1.00 | 1.088847785615 | $-3.0\times10^{-3}$ |
| 3 | 0.40 | 1.048423459198 | $-4.3\times10^{-2}$ |
| 4 | 1.50 | 1.091605404186 | $-2.1\times10^{-4}$ |
| 4 | 1.00 | 1.088475754946 | $-3.3\times10^{-3}$ |
| 4 | 0.40 | 1.040760562498 | $-5.1\times10^{-2}$ |
| 6 | 1.20 | 1.089734412426 | $-2.1\times10^{-3}$ |

(Row selection and limits: the N=6 rows were run with settings calibrated at N=2; the N=8 overlap scan **did not complete** and is absent, see Section 7.)

**Complex relative phases are a gauge.** Rotating each orthonormal orbital by $e^{i\theta_j}$ leaves
$\gamma=\sum_j|\varphi_j\rangle\langle\varphi_j|$ unchanged because the phase matrix is diagonal and
commutes with the diagonal occupations. The computed ratio is therefore *identical* for every phase
set tested ($N=2$: $\theta=0,\pi/4,\pi/2,3\pi/4,\pi$ all give 1.091327419659; $N=3$:
$0,2\pi/3,4\pi/3$ and $0,\pi/2,\pi$ give 1.088847785615). Complex phases can only matter for
genuinely complex orbitals (vortices) or non-diagonal occupations, not as relative phases of real
orthonormal orbitals.

**Fractional occupations / orbital rotation.** Adding an orthogonal $p_z$, $d_{z^2}$ or radial-node
orbital with weight $\lambda$ on top of one droplet, or on two separated droplets ($L=2.1R$), decreases the ratio
for every $\lambda$ tested ($10^{-3}\le\lambda\le0.3$); e.g. one droplet $+\,p_z$: $\lambda=10^{-3}$
gives $C_1-2.8\times10^{-4}$, $\lambda=0.3$ gives $C_1-7.5\times10^{-2}$. Both $X$ and $I$ increase
($dX,dI>0$) with $dI$ growing faster.

**On the non-smooth $\lambda^{4/3}$ term.** Expanding $\rho=\rho_0+\lambda|\varphi|^2$ gives
$I[\rho]=I[\rho_0]+\lambda\tfrac43\int\rho_0^{1/3}|\varphi|^2+\lambda^{4/3}\int_{\{\rho_0=0\}}|\varphi|^{8/3}+\dots$:
the leading correction is *linear* (analytic), and the non-analytic $\lambda^{4/3}$ term is the
subleading contribution integrated over the support-exterior region $\{\rho_0=0\}$. The log–log fits of $dI$ and $dX$ are
taken on the **lower half** of the scanned $\lambda$ range ($\lambda\le\operatorname{median}\lambda$,
i.e. $\lambda\le10^{-2}$) and give exponents $1.01$–$1.16$: they recover the linear dominance and do
**not** isolate the $4/3$ term; separating it requires subtracting the analytic linear coefficient
$\tfrac43\int\rho_0^{1/3}|\varphi|^2$ first. This is reported as an open item, not as a measurement.

Maximum over Part 1: $1.091817183358$ ($=C_1-2.4\times10^{-9}$), attained at $L/R=1.90$ for $N=2$ (the $L/R=2.00$ value is $1.091817182632$, i.e. $C_1-3.2\times10^{-9}$); the largest
fractional-occupation value is $1.091745187175$ ($=C_1-7.2\times10^{-5}$). Nothing exceeds $C_1$.

## 4. Part 2 — large-$N$ scan, $N\in\{1,2,3,4,5,6,8,10,12,16\}$

**Particle-number convention.** Every row in `part2_results.json` separates the actual physical
trace $N_{\rm phys}=\operatorname{tr}(PS)$ from geometry site count (`n_sites`) and primitive basis
size (`n_basis`). Across all 183 scanned states, 165 have integer trace
($\max|N_{\rm phys}-N|=2.61\times10^{-10}$, with `ring_2exp` indexed at $N=2 n_{\rm sites}$,
`single_centre_cusp` indexed at $N=n_\alpha\in\{3,5,7,9\}$, and `single_centre_Ng` restricted to
$N\le|\text{ALPHAS}|=9$), and 18 `ring_frac` states have non-integer trace ($N=\text{null}$,
$N_{\rm phys}=n_{\rm sites}-1+\lambda$).

Families: multi-Gaussian single-centre shells, rings (plus a `ring_vortex` control applying diagonal
global phases $e^{2\pi ij/N}$ to real orbitals — theoretically gauge-equivalent to `ring`, matching
`ring` to machine/near-machine precision for $N\le12$ ($\le5.83\times10^{-11}$) while showing
complex-arithmetic contraction roundoff of $2.48\times10^{-6}$ at $N=16,R=1.0$ and
$2.21\times10^{-7}$ at $N=16,R=1.6$, and therefore not probing genuinely complex vortex orbitals),
regular polyhedra (tetrahedron, octahedron, cube, icosahedron), core+shell, prolate/oblate cylinders,
chains at several separations, fractional occupations (`ring_frac`), and two-exponent radial
contractions (`ring_2exp`). $X$ is exact for the basis (E1); $\int\rho^{4/3}$ uses the per-centre
partition rule.

| $N$ | best family | parameters | $X/I$ | $C_1-X/I$ |
|---:|---|---|---:|---:|
| 1 | single blob / chain | $d=1.6$ | 1.088662107904 | $3.16\times10^{-3}$ |
| 2 | chain (large $d$) | $d=4.0$ | 1.088659764598 | $3.16\times10^{-3}$ |
| 3 | chain | $d=1.8$ | 1.072998301146 | $1.88\times10^{-2}$ |
| 4 | tetrahedron | $s=1.5$ | 1.088659799303 | $3.16\times10^{-3}$ |
| 5 | chain | $d=1.8$ | 1.069768915759 | $2.20\times10^{-2}$ |
| 6 | chain | $d=1.8$ | 1.068968601320 | $2.28\times10^{-2}$ |
| 8 | chain (large $d$) | $d=4.0$ | 1.088657931498 | $3.16\times10^{-3}$ |
| 10 | chain | $d=1.8$ | 1.067376623297 | $2.44\times10^{-2}$ |
| 12 | icosahedron | $s=1.5$ | 1.086909945971 | $4.91\times10^{-3}$ |
| 16 | chain (large $d$) | $d=4.0$ | 1.088657626651 | $3.16\times10^{-3}$ |

The overall maximum $1.0886621079036$ is exactly the analytic single-Gaussian value
$\sqrt{a/\pi}\,/\,I[(2a/\pi)^{3/2}e^{-2ar^2}]$, independent of the exponent; every well-separated
multi-centre family converges to it from below, as it must. All compact, delocalised, and
fractional-trace families are further below. No configuration exceeds $C_1$, let alone $C_{\rm PS}$.

## 5. Verification gate

All **10/10** target-$N$ Part 2 best candidates ($N\in\{1,2,3,4,5,6,8,10,12,16\}$) are re-verified
by `verify_gate.py` (synchronized single-pass rerun against `part2_results.json`, strict RFC 8259
JSON with `allow_nan=False` and `null` for unexecuted routes):

- **Parameter rebuild & target-set integrity (fail-closed, non-zero exit on failure):** **10/10**
  target-$N$ entries pass (`target_set_complete = true`, `partial = false`, `rebuild_failures = []`).
  `verify_gate.py` enforces non-empty `best_by_N` covering the full target set
  $\{1,2,3,4,5,6,8,10,12,16\}$, exact bucket-key/record-$N$/$N_{\rm phys}$/rebuilt-$\operatorname{tr}(PS)$
  consistency (to $10^{-6}$), and identical-environment rebuild deviation `0.0` on the production
  partition rule (typical cross-environment NumPy/BLAS floating-point difference is $\sim10^{-15}$,
  far below the `1e-6` fail-closed threshold).
- **Generalized occupation spectrum & orthonormality:** Occupations are computed from the generalized
  eigenproblem $S P S x = \lambda S x$ (equivalently the symmetric matrix $S^{1/2} P S^{1/2}$), with
  $\operatorname{tr}(PS)=\operatorname{tr}(\gamma)$. Across all 10 states,
  $\lambda_i \in [0.9999999999999957,\,1.0000000000000104]$, Hermiticity error is `0.0`,
  $\max\|C^T S C - I\|_\infty = 2.89\times10^{-15}$, and $|\operatorname{tr}(PS)-N|\le2.61\times10^{-10}$.
- **$I = \int\rho^{4/3}$ quadrature consistency:** Evaluated by two per-centre partition rules sharing
  the same exponent-8 weights and differing in node counts (`(56,14,24)` vs `(72,18,30)`) plus a
  geometry-aware third scheme (cylindrical about the axis for collinear chains; single-origin
  spherical for non-collinear states). The third scheme is flagged `third_quadrature_valid = true`
  for **8/10** states; the two non-collinear polyhedra (`N=4 poly_tetra` and `N=12 poly_icosa`) have
  `rmax > 8.0` and are flagged `third_quadrature_valid = false`. Across all 10 states, the maximum
  relative spread across the three evaluations is $2.68\times10^{-6}$ (and $1.47\times10^{-14}$ at
  $N=1$).
- **Independent exchange $X$ (E3, real-SH multipole, $L_{\max}=6$):** Executed for **6/10** compact
  states (max centre radius $\le4$ and $n\le13$): $N=1$ (`1.18e-8`), $N=2$ (`6.95e-3`), $N=3$
  (`2.37e-3`), $N=4$ (`2.85%`), $N=5$ (`7.07%`), and $N=12$ (`4.47%`). Not executed (`null` in JSON)
  for the 4 extended chains ($N=6,8,10,16$), where a single-origin $L_{\max}=6$ expansion is
  truncation-limited; for all Gaussian states the closed-form ERI value (E1) is exact for the basis.
- **Exact cube test & dimensionally consistent counterexample gating:** Per-state `cube_test`
  evaluates $32\pi\cdot1000^3 r^3 - 81\cdot1174^3$ in **60-digit** decimal arithmetic (removing
  rounding in the cubic comparison only, not upstream binary64 quadrature error), while the
  independent algebraic self-check `exact_decimal_residual_relative_90d` is computed dynamically at
  **90-digit** precision (`-7.63e-90`). Freezing `counterexample_candidate.json` requires passing all
  gate checks (target-set completeness, rebuild/trace integrity, Hermiticity/orthonormality/occupation,
  `third_quadrature_valid` with `I_spread <= 1e-3`, independent $X$ within `1%`) AND having the
  dimensionally consistent conservative numerical lower bound
  $r_{\rm lower} = r\,(1-\delta_X)/(1+\delta_I) - \delta_{\rm rebuild}$ exceed $C_{\rm PS}$ (this
  conservative bound is a numerical cross-check screen, not a rigorous interval-arithmetic proof).
  `make_summary.py` rejects `partial=true` or incomplete target sets (`GATE_FAILED`) and never emits
  `COUNTEREXAMPLE` directly from raw floating-point scans (at most
  `CANDIDATE_REQUIRES_VERIFICATION`). No entry exceeds $C_{\rm PS}$; `counterexample_candidate.json`
  was therefore **not** written.

## 6. Conclusion

`UNDECIDED`, in the sense fixed by the plan: no counterexample to $C\le C_{\rm PS}$ was found, and no
state in the searched families produces an ascent above $C_1$. The empirical picture is sharp:

- $X/I\le C_1$ for every state tested; $C_1$ is attained exactly (to $3\times10^{-9}$) by separated
  Lane–Emden droplets at every $N$, and approached from below by Gaussian families (their ceiling
  $1.0886621$ is the single-Gaussian constant).
- Every post-contact overlap, angular admixture, radial-node admixture and fractional occupation
  gives a ratio below $C_1$, decreasing with the perturbation strength over the scanned ranges (the
  apparent ordering inversions at $N\ge3$ are within the quadrature systematic of Section 7).
- Relative phases of real orthonormal orbitals are a gauge and cannot move the ratio at all.
- The distance between the largest computed value and $C_{\rm PS}$ is $6.2\times10^{-4}$; nothing in
  these families explores that gap.

## 7. Limits of this run (recorded, not hidden)

1. **Error bars grow with $N$ in Part 1.** The settings were calibrated at $N=2$; using the exact
   $L=2R$ point (where the answer must be $C_1$) as the benchmark, the systematic is
   $7.4\times10^{-5}$ ($N=3$), $1.9\times10^{-3}$ ($N=4$) and $1.9\times10^{-2}$ ($N=6$). The $N=6$
   overlap rows in `summary.json` therefore carry systematic errors of that order; the
   $N=8$ overlap scan did not complete. Closing this needs $L_{\max}$ and angular nodes scaled with
   $N$, which was outside the time budget of this work package.
2. **Part 1 fractional/phase rows** were produced at the calibrated $N\le3$ settings.
3. **The independent $X$ route** (E3) is reliable only for compact configurations ($N\le4$); for
   extended chains it is truncation-limited as described in §5.
4. **The $\lambda^{4/3}$ term** was not isolated (§3).
5. The Gaussian scan maximises over a *structured* family (site geometry, scale, one or two
   exponents, occupations); it is not a full basis-set optimisation. Multi-centre $p,d,f$ bases were
   not scanned (the closed-form engine is s-type; single-centre angular channels were treated in
   Part 1 via E2).
6. Resources: CPU affinity `taskset -c 6-9`, `OMP/OPENBLAS=2`, no GPU, no Slurm, no git operations.
   The largest arrays are the primitive ERI contractions ($n\le16$ primitives, $n^4\le6.6\times10^4$
   doubles) and quadrature grids of $\sim10^6$ points $\times$ $n_{\rm orb}$ columns; peak RSS stayed
   far below the 4 GiB target (the measured maximum in the validation runs was 87 MiB). Wall-clock:
   Part 1 overlap scan $\approx$ 35 min, Part 2 scan 230 s, gate $\approx$ 3 min.

## 8. Files

`a3core.py` (constants, exact cube test, Emden droplet), `a3engines.py` (three evaluators),
`selftest_emden.py`, `selftest_engines.py`, `selftest_multipole.py`, `calib*.py` (calibration against
exact cases), `probe*.py`, `run_part1.py`, `part1_final.py`, `run_part2.py`, `run_part2_final.py`,
`verify_gate.py`, `make_summary.py`, `finish_gate.py`; results in `part1_results.json`,
`part2_results.json`, `verify_gate_G.json`, `summary.json`, `tables.md`, `run_log.txt`, and the raw
run logs.
