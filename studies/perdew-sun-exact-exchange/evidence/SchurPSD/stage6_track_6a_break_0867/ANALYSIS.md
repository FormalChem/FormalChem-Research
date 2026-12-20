# Technical Analysis: A Certified All-Density Exchange Bound Below the Unpolarized Threshold $0.867\cdot 2^{1/3}$

This note documents the certificate in this directory: how it was obtained, what exactly each
verification layer establishes, and which claims are deliberately *not* made. All numerical
values quoted below are copied from the machine-readable artifacts in this directory
(`summary.json`, `record_cert_0867.json`, `search.json`) and are reproduced by
`bash replay.sh verify`.

---

## 1. Result

For every locally trace-class self-adjoint operator $0 \preceq \gamma \preceq I$ on
$L^2(\mathbb{R}^3)$ with $\rho(x) = \gamma(x,x)$ and $\int \rho^{4/3}\,dx < \infty$,

$$
-E_x[\gamma] \;=\; \frac12\iint_{\mathbb{R}^3\times\mathbb{R}^3}\frac{|\gamma(x,y)|^2}{|x-y|}\,dx\,dy
\;\le\; C_{\mathrm{cert}}\int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx ,
$$

with the exact rational constant

$$
C_{\mathrm{cert}} \;=\;
\frac{362975969851102926448794717490187945021870615858801403}
     {332306998946228968225951765070086144000000000000000000}
\;\le\; 1.092291077233183838746681409121253316 ,
$$

where the right-hand side is a strict upward ceiling at 36 decimal places. The three
derived quantities that matter for the Perdew–Sun programme are

| Quantity | Certified value | Comparison threshold | Margin |
|---|---:|---:|---:|
| Spin-polarized constant $C$ | $\le 1.0922910772331839$ | — | — |
| Enhancement factor $F_x = C/C_{\mathrm{Dirac}}$ | $\le 1.1738429519625831$ | $1.174$ | $\ge 1.5704\times10^{-4}$ |
| Unpolarized ratio $C/2^{1/3}$ | $\le 0.8669520025277170$ | $0.867$ | $\ge 4.7997\times10^{-5}$ |
| $C$ against $C_{0.867} = 0.867\cdot2^{1/3}$ | $\le 1.0922910772331839$ | $1.0923515502588550$ | $\ge 6.0473\times10^{-5}$ |
| $C$ against $C_{\mathrm{PS}} = 1.174\,C_{\mathrm{Dirac}}$ | $\le 1.0922910772331839$ | $1.0924372144738434$ | $\ge 1.4613\times10^{-4}$ |

In the notation of the accompanying manuscript this is the strict chain

$$
C_1 = 1.091817185786\ldots \;<\; C_{\mathrm{cert}} \;\le\; 1.0922910772332
\;<\; C_{0.867} = 1.092351550259 \;<\; C_{\mathrm{PS}} = 1.092437214474 ,
$$

so the certificate crosses **both** comparison thresholds, not only the wider one. The gap
that remains to the sharp one-orbital Lane–Emden constant is
$C_{\mathrm{cert}} - C_1 \approx 4.7389\times10^{-4}$, and the fraction of the
Lewin–Lieb–Seiringer interval $[1.091817, 1.2490]$ that is now closed is $99.6985\%$.

What is *not* claimed: no statement is made about the pointwise local SCAN inequality
$F_x(\mathbf{r}) \le 1.174$, and no theorem asserts that $C_1$ is attained or that the
supremum of the pairwise Schur–PSD cone equals $C_1$.

---

## 2. Why the threshold $0.867$ is the harder target

Two decimal constants circulate in this literature and they are not the same number:

- the global enhancement comparison threshold $F_x \le 1.174$, i.e.
  $C_{\mathrm{PS}} = 1.174\,C_{\mathrm{Dirac}} = 1.0924372144738434\ldots$;
- the unpolarized decimal constant $0.867$ written by Perdew and Sun (2022, Eq. (34)) and by
  Crisostomo et al. (2023, Eq. (36)), which in spin-polarized normalization reads
  $C_{0.867} = 0.867\cdot 2^{1/3} = 1.0923515502588550\ldots$.

Since $C_{0.867}$ sits $8.566\times10^{-5}$ below $C_{\mathrm{PS}}$, a certificate that only
beats $C_{\mathrm{PS}}$ can still miss $0.867$ by a wide relative margin. The earlier 127-block
certificate of this programme landed at $C \le 1.092406402060$, which is
$5.485\times10^{-5}$ *above* $C_{0.867}$: it proved $F_x < 1.174$ but fell short of the
unpolarized decimal. Closing that specific deficit is the purpose of the present certificate.
The improvement in the constant is $1.092406402060 - 1.0922910772332 = 1.1532\times10^{-4}$.

---

## 3. Structure of the dual certificate

The certificate is a rational point in the dual of the scale-covariant Hermitian
Laguerre–Mellin + Yukawa cone, i.e. it specifies a symmetric kernel
$F(x,y) = F_M(a(x),a(y),|x-y|)$ with $a = \rho^{1/3}$ that is positive semidefinite as an
operator and majorizes the Coulomb kernel up to the price terms. The data are:

**Price and contact.** Local price
$\alpha = 51216721760025/2^{46} = 0.727833391920640338$ and phase-independent complex
contact $c_0 = 54960601249252262339985/2^{77} = 0.363698750461113475\ldots$. The radial hat cost is
the remainder,
$4\pi\int_0^{1024} u\,h(u)\,du \approx 7.58934851430025\times10^{-4}$, and the exact cost
decomposes as $C_{\mathrm{cert}} = \alpha + c_0 + 4\pi_{\mathrm{hi}}\int_0^{1024}u\,h(u)\,du$:
`audit_0867.py` (lines 444–449) uses the rational upper bound
$\pi_{\mathrm{hi}} = 31415926535897932385/10^{19}$ from `primal_shell.py` in place of $\pi$,
which retains a conservative margin of approximately $9.02448\times10^{-24}$ relative to the
true $\pi$.

**Blocks.** 66 exact-rational Hermitian blocks $H_b = V_b^*V_b$, all rank-deficient:
49 Laguerre–Mellin blocks (`E`; one unmodulated base block, one Gaussian-modulated block with
the single non-dyadic parameter $\beta = 3/10$ in $e^{-\beta(\log\theta)^2}$, and 47
cosine-modulated blocks) and 17 Yukawa blocks (`Y`; one base block and 16 cosine-modulated
blocks). Radial orders $k \in \{0,\dots,6\}$ with pair degree $12$; 12 dyadic Gaussian widths;
14 sorted Yukawa rates with slowest rate $1/256$. The assembled Gram data comprise 222 factor
rows over 357,850 retained entries, of which 61 blocks are genuinely complex.

**Isolated negative contact.** The slowest Yukawa rate $y_1 = 1/256$ appears in exactly one
real ray $[1/32768, -1/8, 0,\dots,0]$ of the base Yukawa block. It contributes the exact
negative off-diagonal coefficient $-1/262144 = -2^{-18}$ in both orientations, together with
the diagonal cost $(2^{-15})^2 = 2^{-30}$ that is already inside $c_0$. This term is what
produces the cancellation structure that the tail slabs must control.

**Radial majorant.** $1{,}997$ dyadic knots on a geometric grid over $[0,1024]$ (first
positive knot $343597/34359738368 \approx 9.99998883344\times10^{-6}$), with $h(0) = 34791496215887/2^{46}
\approx 0.494417$ and $h(1024) = 0$. The majorant is piecewise linear in $u$, so $u\,h(u)$ is
piecewise quadratic and its integral is evaluated by exact piecewise quadratic (Simpson) rules
with rational arithmetic; the integrand is not approximated by a trapezoidal rule.

**Rationality audit.** The certificate contains $38{,}755$ rational fields. Exactly one is
non-dyadic, namely the Gaussian decay exponent $\beta = 3/10$; the remaining $38{,}754$ are
canonical dyadic fractions, and every dyadic entry other than $c_0$ (denominator $2^{77}$) has
numerator and denominator below $2^{53}$, so that it round-trips through binary64 exactly.

---

## 4. Search trajectory

The certificate was produced by a Nesterov–Todd blended-pricing continuation on the dual cone,
followed by rational lifting and refinement of the hat heights. The record in `search.json`
is diagnostic: it describes how the point was found, not why the bound is true.

| Stage | Cost $C$ | Notes |
|---|---:|---|
| Warm-start seed (step 365) | $1.0922797765312664$ | solve time $660.87$ s; 3,665 rows, 3,150 active, 66 blocks, 264 rays |
| Continuation, 53 steps | $1.0922794268 \to 1.092252782369647$ | $482.55$ s wall, $1178.16$ s CPU; final complementarity gap $2.88\times10^{-16}$ |
| Rational lift and refinement | $1.09228674109263 \to$ ceiling | refined grid $3505\times1997$; lift adds $+3.829486\times10^{-5}$ |

Supporting diagnostics: the search space uses $E_2$ ($26$), $E_4$ ($31$), $E_6$ ($36$) and
Yukawa ($14$) feature groups, an angular frequency grid on $[0,48]$ with step $1/8$ (export
truncated at $30$), and 12 + 14 spectral rates. The seed evaluation reported strictly negative
minimum eigenvalues in every block group (diagnostic Newton steps, $E_2$ $-0.1270$, $E_4$
$-0.1281$, $Y$ $-0.1350$, $E_6$ $-0.1283$), which is expected: the continuation runs on the
relaxed dual and only the lifted, rationalized point is ever verified. After lifting, a
$9{,}499{,}976$-point angular holdout carried **zero** positive deficit, i.e. the discrete
candidate violated no sampled slice before the continuum verifier took over.

The seven final pricing steps (steps 412–418) decrease monotonically from
$1.092255701799$ to $1.092252782370$, with solvers reporting complementarity gaps between
$2.88\times10^{-16}$ and $1.5590630476786416\times10^{-10}$.

---

## 5. Exact rational cubic decisions

The two threshold comparisons are not floating-point assertions. The unpolarized crossing is
a $\pi$-free exact integer comparison,

$$
1000^3 C^3 \;-\; 2\cdot 867^3 \;<\; 0
\qquad\text{(unpolarized threshold; `cube\_sign\_0867 = -1`)}
$$

whose stored right-hand side is $2\cdot 867^3 = 1{,}303{,}428{,}726$ and whose recorded exact
difference is the negative rational $-216463.047733\ldots$, with a $157$-digit numerator. Only
the enhancement threshold involves $\pi$, which is bracketed by 32-term alternating Machin
expansions ($\pi_{\mathrm{lo}} < \pi < \pi_{\mathrm{hi}}$):

$$
81\cdot 1174^3 \;-\; 32\,\pi_{\mathrm{hi}}\cdot1000^3\,C^3 \;>\; 0
\qquad\text{(enhancement threshold; `cube\_sign\_1174 = -1`)}
$$

Both inequalities hold with room to spare. Two consequences are used downstream:

- `cube_sign_0867 = -1` gives $C_{\mathrm{cert}}^3 < 2\,(867/1000)^3$, hence
  $C_{\mathrm{cert}}/2^{1/3} < 0.867$ and, in spin-polarized units,
  $C_{\mathrm{cert}} < 0.867\cdot 2^{1/3}$;
- `cube_sign_1174 = -1` gives $F_x < 1.174$.

The certified margins are stated as exact rational lower bounds, not decimals:
`margin_exact_lower` is the rational $1197791676401681279921586961549233327727064916115069057526875183397
/19807040628566084398385987584000000000000000000000000000000000000000000
\approx 6.0473025671\times10^{-5}$, which is the source of every "$6.0473\times10^{-5}$"
quoted for the unpolarized crossing. Likewise $C_{\mathrm{PS}} - C_{\mathrm{cert}} =
1.461372\times10^{-4}$ is obtained from a rational ceiling of $\pi$
($\pi < 6283185307179586477/(2\times10^{18})$).

---

## 6. Continuum verification (C++17, directed rounding)

Exact rationality of the certificate is useless without a continuum argument. The verifier
`verify_m1_laguerre.cpp` is compiled with
`g++ -O3 -std=c++17 -frounding-math -fno-fast-math -ffp-contract=off -pthread` and:

1. checks at startup that `FE_UPWARD`/`FE_DOWNWARD` can be set and that the FTZ/DAZ bits are
   clear;
2. routes **all** floating-point arithmetic through inline SSE2 scalar instructions
   (`asm volatile` `addsd`/`mulsd`/`divsd`/`sqrtsd`) so that the compiler cannot reorder or
   contract operations;
3. closes small scales $\theta \in (0, 2^{-21}]$ analytically, using the explicit majorant
   floor $h \ge 2^{-48} \approx 3.5527\times10^{-15}$;
4. closes the large-distance regime $u \ge 768$ by two independent devices: a sign-definite
   *unscaled direct contact* envelope, certified strictly negative with upper bound
   $-4.6291\times10^{-12}$, and 67 per-band cutoff-doubling tail slabs (66 regular
   $\theta$-bands plus one small-scale slab) that bound every remaining smooth,
   scaled-contact and pair term. The worst-case SSE2 upward ratio over all slabs is
   $0.240834$ ($<1$) and the minimum margin is $0.552555$ (rounded down as a lower bound);
5. certifies $\mathcal{R}(\theta,u) \le 0$ on all 66 regular bands by degree-16
   Chebyshev–Lobatto tensor interpolation, with a self-contained Cauchy remainder, Lebesgue
   constant $\Lambda_{16} \le 6$ (standard) or $\le 34$ (conservative), and a correlated node
   uncertainty bound $2\sqrt{\sum \varepsilon_{ij}^2}$.

Two complete covers are run, under deliberately different remainder constants:

| Mode | DCT remainder | Panels evaluated / accepted | Polynomial boxes | Leaves | Wall time |
|---|---|---:|---:|---:|---:|
| conservative | `c/4, 136` | 16,832 / 9,764 | 1,471,706 | **463,961** | 211.20 s |
| standard | `c/2, 24` | 8,900 / 5,798 | 1,327,491 | **418,296** | 126.88 s |

The leaf count is $462{,}829$ polynomial leaves plus $1{,}132$ absolute-envelope leaves in the
conservative mode. Both covers pass. Compared with the previous 127-block certificate
($486{,}060$ and $402{,}251$ leaves respectively), the new point is *cheaper to verify* in the
conservative mode and slightly more expensive in the standard mode; the decisive gain is in the
constant, not in the proof size.

---

## 7. Instruction-level and symbol audit

A cover is only as trustworthy as the arithmetic primitives underneath it, so the binary is
audited rather than the source:

- 19,322 instructions in total, containing **0** FMA instructions, **0** x87 instructions,
  and **0** calls into external `sqrt` or transcendental routines; the 38 square roots are
  hardware `sqrtsd`, each issued under a directed rounding mode;
- the dynamic symbol table (69 imported symbols, agreed by both `nm` and `readelf`) contains
  only C/C++ runtime, threading, and rounding-control entries (`fegetround`, `fesetround`,
  `fetestexcept`, `frexp`, `ldexp`, `nearbyint`, `nextafter`, `memcpy`, `strlen`, `pthread_*`,
  the C++ exception and stream machinery). In particular there is no `pow`, `exp`, `log`,
  `sin`, `cos` or `sqrt` import, so no library routine can silently compute in a rounding mode
  other than the one the verifier set;
- `nm` and `readelf` agree on the symbol set (`nm_readelf_agree = true`).

---

## 8. 192-bit `Arb` audits

Four independent `python-flint`/`Arb` audits at 192-bit midpoint precision, together with one
exact-rational record audit, cross-check the parts of the argument that are easiest to get wrong:

1. `hermitian_psd` — the Gram audit: verifies that every one of the 66 blocks factors exactly as
   $H_b = V_b^*V_b$ over the rationals, that the assembled data are exactly Hermitian, and
   that the non-real sesquilinear and 3D spectral quadratic forms are nonnegative.
2. The exact-rational record audit (`comparison` and `verify_record` in `audit_0867.py`) — the
   slowest-ray sign check: re-derives $\alpha$, $c_0$ and the hat moment from the raw
   certificate, verifies the rate $1/256$ and the isolated real ray $[1/32768,-1/8,0,\dots,0]$
   with its exact coefficient $-2^{-18}$, and re-runs both cubic decisions. No separate
   `sign_audit` suite and no ball-example recomputation are performed in this directory.
3. `laguerre_d56` — checks 20 numerical Hankel integrals against the closed form
   $d!\,L_d^{(1/2)}$ for $(d,e) \in \{(5,0),(6,0),(5,5),(5,6),(6,6)\}$ at
   $u \in \{0,3/4,2,4\}$, all in 192-bit arithmetic; the largest absolute error is
   $5.3968\times10^{-50}$ and no integral had to be excluded for a vanishing denominator.
4. `point_arb` — evaluates the residual at 9 extreme corners
   ($\theta \in \{10^{-30},10^{-18},10^{-10}\} \times u \in \{128,1024,4096\}$) and finds zero
   positive violations.
5. `marginal_arb` — takes the 39 tightest conservative bands and refines each into a
   $4\times16$ grid of subcells, $2{,}496$ in total, of which $700$ are enclosed whole
   (`shift = 0`) and $1{,}796$ have their radius shrunk to $2^{-28}$ of the half-width
   (`shift = 28`). Result: 0 positive violations, 0 unresolved, worst upper enclosure
   $-4.8299\times10^{-15}$ (band 6). This audit is a *local* check around the tightest leaves,
   with CPU time $43.03$ s; global coverage is certified by the C++17 verifier, not by this
   audit.

Aggregate verification wall time (post-compilation, 2 threads) is $389.64$ s, of which
$210.91$ s and $126.58$ s are the two C++ covers.

---

## 9. Negative perturbation tests

A verifier that never rejects anything proves nothing. Three deliberately corrupted
certificates are fed to the same binary, and all three are rejected with a counterexample
witness (exit code 1):

| Case | Parameter | Observed lower bound of the residual | Verdict |
|---|---|---|---|
| interior | $\theta = 13/16$, $u = 3/16$ | $7.822468\times10^{-4}$ | rejected |
| extreme | $\theta = 10^{-30}$, $u = 1024$ | $1.696767\times10^{-73}$ | rejected |
| oscillatory | $\theta = 1$, $u = 1024$ | $1136.400429$ | rejected |

The interior case is the informative one: its violation is of order $10^{-3}$, well above any
plausible rounding artifact, so the rejection cannot be attributed to noise. The extreme case
sits at $10^{-73}$ and shows the directed-rounding arithmetic still resolves a violation at
that scale.

---

## 10. Primal lower bound and the honest bracket

`primal_shell.py` evaluates a constructive primal point for the same cone, using a
$5$-point Gram structure, $2^{18}$ outer group cells, $2^{41}$ refinement and $2^{54}$ total
shells, with heat time $10^{-39}$, Poisson weight $10^{-36}$ and slack $10^{-34}$, all in
192-bit `Arb`. It returns a two-sided interval enclosure of that primal witness energy,


$$
1.091817185786182128324740077191959173
\;\le\; C^{*} \;\le\;
1.091817185786182128324740077191959174 ,
$$

with an exact rational cube test of sign $-1$ against $C_{\mathrm{PS}}$.

This lower bound is numerically indistinguishable from $C_1$ at the displayed digits, and that
coincidence is exactly where an over-claim would be tempting. The artifact therefore records
`primal_above_C1_established = false`: the computation does **not** prove that the primal value
exceeds $C_1$, and consequently nothing in this directory asserts that the M1 cone's infimum is
strictly above $C_1$ or that $C_1$ is unattainable. The correct statement is the bracket

$$
1.091817185786182128 \;\le\; \inf(\text{M1 cone}) \;\le\; 1.0922910772332 ,
\qquad \text{width} = 4.7389144700171042194\times10^{-4} ,
$$

with the exact width recorded as
`600728777234742378723789601270024806875107685563309631587557827
/1267650600228229401496703205376000000000000000000000000000000000000`.

---

## 11. Reproduction

The directory is self-contained. With a C++17 compiler and a Python environment providing
`python-flint`:

```
bash replay.sh verify
```

This copies the verifier source, the auditor, the primal evaluator, the certificate and
`summary.json` into a scratch directory under `.work/`, compiles with the strict flags above,
runs the three negative tests, both continuum covers, four 192-bit `Arb` audits and one
exact-rational audit, plus the primal
evaluation, and finally asserts exact equality of every mathematical field against
`summary.json`. A non-zero exit leaves the scratch directory in place for inspection; a zero
exit removes it. The script exports `OMP_NUM_THREADS=2` and `PYTHONDONTWRITEBYTECODE=1` so the
run is thread-deterministic and writes no bytecode into the tree. It never imports repository
code: the certificate is pure data.

`bash replay.sh issue` regenerates `summary.json` from the certificate, and
`bash replay.sh issue-fallback` regenerates it from the fallback point should a candidate fail.

---

## 12. Scope and limitations

Stated explicitly, because each of these is a place where a reader could reasonably over-read
the result:

1. **Global, not pointwise.** The bound is an integral inequality in $\int\rho^{4/3}$. It says
   nothing about the pointwise local enhancement factor used in SCAN-style constructions.
2. **Fixed certificate, not a continuum of certificates.** The constant is certified for the
   single rational point described above. No claim is made about what the infimum of the
   full M1 cone is; the primal bound of §10 only brackets it.
3. **The search is not part of the proof.** `search.json` records a non-rigorous continuation
   whose intermediate eigenvalues are negative by design. Only the rationalized, lifted point
   is verified, and every verification step starts from `record_cert_0867.json`.
4. **Two independent verification engines, one common specification.** The C++17 verifier and
   the `Arb` auditors share the same residual formula and the same block data. Agreement
   between them rules out implementation and rounding errors, not a specification error; the
   specification itself is checked by the analytic appendices of the manuscript (heat-kernel
   contact limit, Chebyshev–Lobatto remainder, Lebesgue norm, node uncertainty).
5. **No kernel replay.** This certificate is *not* replayed inside Lean. The separate Lean
   development treats the continuous-analysis soundness chain; see the kernel-replay
   feasibility record of this programme for the measured cost of attempting a full replay.

---

## 13. Artifact inventory

| File | Role |
|---|---|
| `record_cert_0867.json` | The exact rational certificate (66 blocks, 1,997 knots, price, contact). |
| `summary.json` | Every derived quantity: ceilings, intervals, margins, cubic signs, cover statistics, audit results, timings. |
| `search.json` | Diagnostic continuation record (seed, 53 steps, refined grid, holdout). |
| `verify_m1_laguerre.cpp` | Standalone C++17 SSE2 directed-rounding continuum verifier. |
| `audit_0867.py` | Driver for the four 192-bit `Arb` audits and the exact-rational audit, negative tests, and the equality assertion against `summary.json`. |
| `primal_shell.py` | Constructive primal lower bound with 192-bit `Arb` enclosures. |
| `price.py`, `candidate.py` | Pricing and rationalization drivers used to produce the candidate. |
| `replay.sh` | Single-command reproduction of the entire verification. |
