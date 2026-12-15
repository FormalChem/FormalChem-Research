# Milestone M2 Technical Report: Exact Rational Schur–PSD Dual Certificate for 3D Bounded-Density and Uniform Exchange

**Artifacts referenced (read-only)**:
- [m2_certificate.json](m2_certificate.json)
- [build_m2_cert.py](build_m2_cert.py)

This report documents the exact rational Schur–PSD dual certificate for Milestone M2, establishing the strict 3D spin-polarized ($q = 1$) exchange bound
$$C \le C_{\text{upper}} < 1.038715 < 1.039, \qquad F_x = \frac{C}{C_{\text{Dirac}}} < \frac{111627}{100000} = 1.11627 \ll 1.174,$$
where $C_{\text{Dirac}} = \frac{3}{4}(6/\pi)^{1/3} = (81/(32\pi))^{1/3} \approx 0.9305257363$.

---

## 1. Mathematical Statement of the Theorem

### 1.1 Exact $\mathbb{R}^3$ Schur–PSD Dual Bound (Bounded Density)

Let $\gamma = \sum_{j=1}^N \lambda_j |\phi_j\rangle\langle\phi_j|$ be any finite-rank self-adjoint operator on $L^2(\mathbb{R}^3)$ satisfying $0 \preceq \gamma \preceq I$ (i.e., $0 \le \lambda_j \le 1$ and $\{\phi_j\}_{j=1}^N$ orthonormal in $L^2(\mathbb{R}^3)$), with single-particle density $\rho(x) := \sum_{j=1}^N \lambda_j |\phi_j(x)|^2$, exchange-hole kernel $P(x,y) := |\gamma(x,y)|^2$, and exchange energy
$$-E_x[\gamma] := \frac{1}{2}\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{|\gamma(x,y)|^2}{|x-y|}\,dx\,dy.$$
Assume $0 \le \rho(x) \le \rho_{\max}$ almost everywhere for some $\rho_{\max} > 0$.

**Theorem (Schur–PSD Dual Bound on $\mathbb{R}^3$).** *For any $\alpha > 0$ and any finite family of positive spectral parameters $\{(k_m, w_m)\}_{m=1}^M \subset (0, \infty)^2$, define*
$$q(r) := \frac{1}{2} - \alpha r + \sum_{m=1}^M \frac{w_m}{k_m}\sin(k_m r), \qquad C(\alpha, \{k_m, w_m\}) := \alpha + 4\pi \int_0^\infty r\,[q(r)]_+\,dr.$$
*Then every finite-rank $0 \preceq \gamma \preceq I$ on $L^2(\mathbb{R}^3)$ with $0 \le \rho \le \rho_{\max}$ a.e. satisfies*
$$-E_x[\gamma] \le C(\alpha, \{k_m, w_m\})\,\rho_{\max}^{1/3}\int_{\mathbb{R}^3} \rho(x)\,dx.$$

**Proof outline.**
1. **Operator constraints on $P(x,y) = |\gamma(x,y)|^2$:**
   - *Pointwise bound* (Cauchy–Schwarz on $\gamma \succeq 0$): $0 \le P(x,y) \le \rho(x)\rho(y) \le \rho_{\max}\,\rho(x)$.
   - *Marginal bound* (from $\gamma^2 \preceq \gamma$): $\int_{\mathbb{R}^3} P(x,y)\,dy = \gamma^2(x,x) \le \rho(x)$.
   - *Radial Bochner / Schur–PSD positivity*: for every $k > 0$, the spherical average $\frac{\sin(k|x-y|)}{k|x-y|} = \frac{1}{4\pi}\int_{S^2} e^{ik\omega\cdot(x-y)}\,d\sigma(\omega)$ gives
     $$\iint_{\mathbb{R}^3\times\mathbb{R}^3} P(x,y)\frac{\sin(k|x-y|)}{k|x-y|}\,dx\,dy = \frac{1}{4\pi}\int_{S^2}\sum_{j,l=1}^N \lambda_j\lambda_l \left|\int_{\mathbb{R}^3}\phi_j(x)\overline{\phi_l(x)}e^{ik\omega\cdot x}\,dx\right|^2 d\sigma(\omega) \ge 0.$$
2. **Rescaled dual decomposition:** Set $s := \rho_{\max}^{1/3}$ and $h(r) := q(r)/r = \frac{1}{2r} + \sum_{m=1}^M w_m\frac{\sin(k_m r)}{k_m r} - \alpha$. Adding the nonnegative Bochner terms at frequencies $s k_m$ with weights $s w_m > 0$ and splitting off $s\alpha \iint P$:
   $$\begin{aligned}
   -E_x[\gamma]
   &\le s\alpha \iint_{\mathbb{R}^3\times\mathbb{R}^3} P(x,y)\,dx\,dy + \iint_{\mathbb{R}^3\times\mathbb{R}^3} P(x,y)\,s\,h(s|x-y|)\,dx\,dy \\
   &\le s\alpha \int_{\mathbb{R}^3}\rho(x)\,dx + \int_{\mathbb{R}^3} \rho(x)\left(\int_{\mathbb{R}^3} \rho_{\max}\,s\,[h(s|x-y|)]_+\,dy\right)dx.
   \end{aligned}$$
3. **Change of variables:** Substituting $z = s(y - x)$ (with $dy = s^{-3}dz = \rho_{\max}^{-1}dz$) and passing to spherical coordinates $r = |z|$ yields
   $$\int_{\mathbb{R}^3} \rho_{\max}\,s\,[h(s|x-y|)]_+\,dy = s\int_{\mathbb{R}^3}[h(|z|)]_+\,dz = \rho_{\max}^{1/3}\cdot 4\pi\int_0^\infty r\,[q(r)]_+\,dr.$$

### 1.2 Specialization to Arbitrary Uniform Densities and Periodic-Box Caveat

- **Uniform density without translation invariance:** For any measurable domain $\Omega \subset \mathbb{R}^3$ with $|\Omega| < \infty$ and any finite-rank $0 \preceq \gamma \preceq I$ whose density is uniform on $\Omega$, $\rho(x) = \rho_0 \mathbf{1}_\Omega(x)$, we have $\rho_{\max} = \rho_0$ and $\rho_{\max}^{1/3}\int_{\mathbb{R}^3}\rho(x)\,dx = \rho_0^{4/3}|\Omega| = \int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx$. Hence
  $$-E_x[\gamma] \le C(\alpha, \{k_m, w_m\})\int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx$$
  holds universally (strictly $<$ with any strict upper bound on $C$ whenever $\int_{\mathbb{R}^3}\rho(x)\,dx > 0$) **without assuming translation invariance of $\gamma$** (for example, it covers localized non-translation-invariant tilings such as disjoint cube orbitals $\phi_j = \sqrt{\rho_0}\mathbf{1}_{Q_j}$, which exceed $C_{\text{Dirac}}$).
- **Spectral-truncation extension to trace-class 1-RDMs:** Let $\gamma = \sum_{j=1}^\infty \lambda_j |\phi_j\rangle\langle\phi_j|$ be any trace-class self-adjoint operator on $L^2(\mathbb{R}^3)$ with $0 \preceq \gamma \preceq I$ ($\sum_{j=1}^\infty \lambda_j = \operatorname{Tr}\gamma < \infty$, $0 \le \lambda_j \le 1$) and $0 \le \rho(x) \le \rho_{\max}$ a.e., and let $\gamma_n := \sum_{j=1}^n \lambda_j |\phi_j\rangle\langle\phi_j|$ be its finite-rank spectral truncations with densities $\rho_n(x) = \sum_{j=1}^n \lambda_j |\phi_j(x)|^2$. Then:
  1. $0 \le \rho_n(x) \uparrow \rho(x) \le \rho_{\max}$ a.e., so the same $\rho_{\max}$ applies uniformly to all $n$, and $\int_{\mathbb{R}^3}\rho_n \uparrow \int_{\mathbb{R}^3}\rho$ by monotone convergence.
  2. For a.e. $(x, y) \in \mathbb{R}^3 \times \mathbb{R}^3$, Cauchy–Schwarz gives $\sum_{j=1}^\infty \lambda_j |\phi_j(x)\overline{\phi_j(y)}| \le \rho(x)^{1/2}\rho(y)^{1/2} < \infty$, so $\gamma_n(x, y) \to \gamma(x, y)$ absolutely a.e.
  3. By Fatou's lemma,
     $$-E_x[\gamma] = \frac{1}{2}\iint_{\mathbb{R}^3\times\mathbb{R}^3}\frac{|\gamma(x,y)|^2}{|x-y|}\,dx\,dy \le \liminf_{n\to\infty}\bigl(-E_x[\gamma_n]\bigr) \le C(\alpha, \{k_m, w_m\})\,\rho_{\max}^{1/3}\int_{\mathbb{R}^3}\rho(x)\,dx.$$
  This extends the bound to countably infinite-rank, finite-trace 1-RDMs.
- **Infinite-volume UEG and finite periodic boxes:** For an infinite-volume uniform electron gas, the bound is inherited only for per-particle (or per-volume) thermodynamic limits that exist along sequences of finite-volume, finite-trace $\mathbb{R}^3$ states with $\rho \le \rho_0$. The proof above relies on the free-space $\mathbb{R}^3$ Coulomb kernel $1/|x-y|$ and the continuous spherical-shell Bochner kernel $\frac{\sin(k_m|x-y|)}{k_m|x-y|}$. On a finite periodic box $\mathbb{T}_L^3 = (\mathbb{R}/L\mathbb{Z})^3$, neither $1/|x-y|$ nor $\frac{\sin(k_m|x-y|)}{k_m|x-y|}$ is $L$-periodic; certifying a finite periodic box requires replacing both with the periodic (Ewald/Madelung) Coulomb kernel and a periodic positive-definite dual kernel supported on reciprocal lattice vectors $k \in \frac{2\pi}{L}\mathbb{Z}^3$.

---

## 2. Exact Rational Parameters and Enclosure Construction

All parameters below are taken verbatim from `m2_certificate.json` and replayed deterministically by `build_m2_cert.py --verify`.

### 2.1 Dual Witness Parameters

- **Lagrange multiplier:** $\alpha = 9/13$ (`"9/13"`).
- **Spectral atoms ($M = 13$ positive rational $(k_m, w_m)$ pairs):**

| $m$ | $k_m$ | $w_m$ |
|---:|---:|---:|
| 1 | `259/30` | `24/7` |
| 2 | `191/15` | `27/4` |
| 3 | `175/11` | `79/14` |
| 4 | `221/12` | `147/17` |
| 5 | `680/31` | `175/17` |
| 6 | `393/16` | `39/8` |
| 7 | `425/16` | `125/19` |
| 8 | `863/30` | `104/19` |
| 9 | `859/27` | `48/7` |
| 10 | `1098/31` | `54/13` |
| 11 | `1109/29` | `21/10` |
| 12 | `373/9` | `29/19` |
| 13 | `501/11` | `4/9` |

### 2.2 Analytic Cutoff, Partition Endpoint, and $\pi$ Enclosure

- **Exact analytic cutoff:** Since $|\sin(k_m r)| \le 1$, $q(r) \le \frac{1}{2} + \sum_{m=1}^{13}\frac{w_m}{k_m} - \alpha r = \alpha(R_{\rm cut} - r) \le 0$ for all $r \ge R_{\rm cut}$, where
  $$R_{\rm cut} = \frac{\frac{1}{2} + \sum_{m=1}^{13}\frac{w_m}{k_m}}{\alpha} = \frac{207105170379235174880684638983301}{37816455780454091048357708849400} \approx 5.476588593643$$
  (`R_cut = 207105170379235174880684638983301/37816455780454091048357708849400`).
  Hence $[q(r)]_+ = 0$ identically on $[R_{\rm cut}, \infty)$.
- **Partition endpoint:** `partition_end` $= 6 = \lceil R_{\rm cut} \rceil$. Choosing the integer endpoint $6$ keeps all adaptive bisection endpoints and midpoints dyadic rationals.
- **Exact rational $\pi$ bounds** (corresponding to Mathlib's `Real.pi_gt_d20` and `Real.pi_lt_d20`):
  - `pi_lo` $= \text{157079632679489661923/50000000000000000000}$ ($= 3.14159265358979323846 < \pi$)
  - `pi_hi` $= \text{314159265358979323847/100000000000000000000}$ ($= 3.14159265358979323847 > \pi$)

### 2.3 Degree-8 Midpoint Taylor + Bernstein Basis Enclosure on 91 Dyadic Subintervals

The domain $[0, 6]$ is partitioned into `cell_count = 91` contiguous dyadic subintervals $[a, b]$ (`taylor_degree_q = 8`). On each cell $[a, b]$ with width $h = b - a$, midpoint $m = (a + b)/2$, and local parameter $t \in [0, 1]$ ($r = a + ht$, $|t - \tfrac{1}{2}| \le \tfrac{1}{2}$):

1. **Range-reduced trigonometric enclosure (`sin_cos`):** Each argument $x = k_m m$ is reduced modulo $\pi_{\rm ref}/2$ ($\pi_{\rm ref} = 3.14159265359$, $\varepsilon_\pi = \max(\pi_{\rm ref} - \pi_{\rm lo}, \pi_{\rm hi} - \pi_{\rm ref})$) to $y = x - n\pi_{\rm ref}/2$, rounded to $z$ at resolution $10^{-8}$, and evaluated via degree-14 Taylor polynomials for $\sin z$ and $\cos z$ with remainder $|z|^{15}/15!$. The rational centers are rounded to `SCALE` $= 10^{10}$ and accompanied by a single shared certified error bound $\varepsilon_{\rm trig}$ rounded upward to $10^{-10}$.
2. **Degree-8 midpoint Taylor expansion:** Each atom $(w_m/k_m)\sin(k_m(a + ht))$ is expanded about $t = \frac{1}{2}$ to degree $D = 8$ with analytic remainder $\sum_{m=1}^{13}\frac{w_m}{k_m}\frac{(k_m h / 2)^9}{9!}$ and propagated trigonometric error. The 9 power-basis coefficients in $(t - \frac{1}{2})^j$ are rounded once to $10^{10}$, charging the rounding error on $|t - \frac{1}{2}| \le \frac{1}{2}$, and the total uniform error $\varepsilon$ is rounded upward to $10^{-10}$.
3. **Bernstein basis enclosure and positive-part quadrature:** The rounded degree-8 polynomial is converted via the exact rational change-of-basis matrix `BERN` to degree-8 Bernstein coefficients $\{\beta_i\}_{i=0}^8$ on $[0, 1]$. Because $B_{i,8}(t) \ge 0$ and $\sum_{i=0}^8 B_{i,8}(t) = 1$,
   $$\sum_{i=0}^8 (\beta_i - \varepsilon) B_{i,8}(t) \le q(a + ht) \le \sum_{i=0}^8 (\beta_i + \varepsilon) B_{i,8}(t), \qquad [q(a + ht)]_+ \le \sum_{i=0}^8 \max(0, \beta_i + \varepsilon)\,B_{i,8}(t).$$
   Using the exact weight moment $\int_a^b r\,B_{i,8}\!\left(\frac{r-a}{h}\right)dr = \frac{h}{9}\left(a + h\frac{i+1}{10}\right)$, the cell upper bound `integral_upper` is $\sum_{i=0}^8 \text{mass}_i\max(0, \beta_i + \varepsilon)$ rounded upward to `AREA_SCALE` $= 10^{12}$, and `integral_lower` is $\max\!\left(0, \sum_{i=0}^8 \text{mass}_i(\beta_i - \varepsilon)\right)$ rounded downward to $10^{12}$. Across the 91 cells, 59 cells are certified identically zero (`integral_upper = 0`), 32 have `integral_upper > 0`, and 20 have `integral_lower > 0`.

---

## 3. Exact Verified Rational Numbers (`fraction_verification`)

Every rational value below matches `m2_certificate.json` verbatim:

| Field | Exact Rational Value | Decimal Approximation |
|---|---|---:|
| `cell_count` | `91` | $91$ |
| `integral_lower` | `5511854247/200000000000` | $0.027559271235$ |
| `integral_upper` | `27566142717/1000000000000` | $0.027566142717$ |
| `C_lower_for_this_witness` | `33755400526521386077217462580753/32500000000000000000000000000000` | $1.038627708508$ |
| `C_upper` | `337582068881795477622041325139887/325000000000000000000000000000000` | $1.038714058098$ |
| `1039_over_1000_minus_C_upper` | `92931118204522377958674860113/325000000000000000000000000000000` | $0.000285941902$ |
| `Fx_upper` | `111627/100000` | $1.11627$ |
| `tail_slack_alpha_times_end_minus_half_minus_sum_w_over_k` | `19793564303489371409461614113099/54623769460655909292072246115800` | $0.362361742863$ |

- **Exact rational positivity margin for $F_x < 111627/100000$** (`81_Fx_upper_cubed_minus_32_pi_hi_C_upper_cubed`, certifying $32\pi C^3 < 32\pi_{\rm hi} C_{\text{upper}}^3 < 81 F_{x,\text{upper}}^3$):
  ```text
  136334091268581263017482309112632688262412626172598882174207162493593934585468497762053984224718384536517831804759/107275390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  ```
  ($\approx 1.270879467 \times 10^{-3} > 0$).

- **Key certified inequalities:**
  - Exchange constant $C$: $C \le C_{\text{upper}} < 1038715/1000000 = 1.038715 < 1039/1000 = 1.039$ (margin $> 2.859 \times 10^{-4}$; strictly below the $N = 1$ Lane–Emden constant $C_1 \approx 1.091817$).
  - Dimensionless enhancement factor $F_x = C / C_{\text{Dirac}}$: $F_x < 111627/100000 = 1.11627 < F_{x,1} = C_1 / C_{\text{Dirac}} \approx 1.173334 < 1.174$.
  - Tight enclosure width on the witness itself: $C_{\text{upper}} - C_{\text{lower}} \approx 8.635 \times 10^{-5}$.

### 3.1 Secondary Positive Peak Near $r \approx 2.0793$

Although $q(r) \le 0$ on the entire gap $[303/256, 531/256] = [1.18359375, 2.07421875]$ (19 consecutive cells certified identically zero), $q(r)$ resurfaces into a genuine secondary positive lobe near $r \approx 2.0793$:
$$q\!\left(\frac{20793}{10000}\right) \approx 0.000168036 > 0.0001680.$$
In `m2_certificate.json`, this lobe is captured by three adjacent dyadic cells (0-indexed cells 56–58):

| Cell | $[a, b]$ | `integral_lower` | `integral_upper` |
|---:|---|---:|---:|
| 56 | `[531/256, 2127/1024]` | `0` | `9527/1000000000000` |
| 57 | `[2127/1024, 1065/512]` | `788389/1000000000000` | `31541/40000000000` |
| 58 | `[1065/512, 267/128]` | `0` | `111223/250000000000` |

Beyond $267/128 = 2.0859375$, the remaining 32 cells covering $[267/128, 6]$ are certified identically zero (`integral_upper = 0`). The existence of this positive lobe at $r \approx 2.0793$ demonstrates that truncating integration heuristically after the first zero-region (around $r \approx 1.2$) would be unsound, and why full certified coverage across $[0, 6]$ up to $R_{\rm end} \ge R_{\rm cut}$ is mandatory.

---

## 4. Lean 4.34.1 Formalization Recipe

Target toolchain: `leanprover/lean4:v4.34.1` (matching `lean-toolchain`). The formalization separates cleanly into two modules:

### 4.1 `SchurPSDDuality.lean` (Analytic Operator-Theoretic Layer)

Independent of the numerical witness; depends only on Mathlib's measure theory, spherical/Bochner integration, and $L^2(\mathbb{R}^3)$ inner products:

1. **Finite-rank $0 \preceq \gamma \preceq I$ representation:** Represent $\gamma$ by a finite family $\lambda : \text{Fin } N \to \mathbb{R}$ ($0 \le \lambda_j \le 1$) and orthonormal $\phi : \text{Fin } N \to \mathbb{R}^3 \to \mathbb{C}$ in $L^2(\mathbb{R}^3)$, defining $\rho(x) = \sum_j \lambda_j \|\phi_j(x)\|^2$ and $P(x,y) = \|\sum_j \lambda_j \phi_j(x)\overline{\phi_j(y)}\|^2$.
2. **Three structural lemmas:**
   - `schur_pointwise_le`: $0 \le P(x,y) \le \rho(x)\rho(y)$ via `Finset.sum_mul_sq_le_sq_mul_sq`.
   - `schur_marginal_le`: $\int P(x,y)\,dy \le \rho(x)$ via orthonormality of $\{\phi_j\}$ and $\lambda_j^2 \le \lambda_j$.
   - `schur_bochner_nonneg`: for every $k > 0$,
     $$\iint P(x,y)\frac{\sin(k\|x-y\|)}{k\|x-y\|}\,dx\,dy \ge 0,$$
     proved directly from $\frac{\sin(k\|v\|)}{k\|v\|} = \frac{1}{4\pi}\int_{S^2} e^{ik\langle\omega, v\rangle}\,d\sigma(\omega)$ and Fubini/Tonelli without needing general Bochner-measure machinery.
3. **Master dual theorem (`exchange_le_schur_psd_dual`):** Combine the three lemmas with the scaling $z = \rho_{\max}^{1/3}(y - x)$ and spherical coordinates to prove
   $$-E_x[\gamma] \le \left(\alpha + 4\pi \int_0^{R_{\rm end}} r\,[q(r)]_+\,dr\right)\rho_{\max}^{1/3}\int_{\mathbb{R}^3}\rho(x)\,dx$$
   whenever $R_{\rm end} \ge R_{\rm cut}$ (so $[q(r)]_+ = 0$ for $r \ge R_{\rm end}$).
4. **Uniform-density corollary (`exchange_le_of_uniform_density`) and $F_x$ conversion:** Specialize to $\rho = \rho_0\mathbf{1}_\Omega$ (no translation invariance assumed) and prove the algebraic bridge $32\pi C^3 < 81 F_x^3 \implies C < F_x \cdot \frac{3}{4}(6/\pi)^{1/3}$.

### 4.2 `M2UniformCertified.lean` (Verified Rational Certificate Layer)

Connects the rational data in `m2_certificate.json` to `SchurPSDDuality.lean`:

1. **Embedded witness definitions:** Define `alpha : ℚ := 9/13`, `atoms : List (ℚ × ℚ)` (all 13 pairs), `R_cut`, `R_end := 6`, `piLo`, `piHi`, and `cells : List (ℚ × ℚ × ℚ × ℚ)` (all 91 dyadic cells).
2. **Real $\pi$ bridge:** Prove `(piLo : ℝ) < Real.pi` and `Real.pi < (piHi : ℝ)` directly from Mathlib's `Real.pi_gt_d20` and `Real.pi_lt_d20`.
3. **Analytic cutoff lemma:** Prove `∀ r ≥ (R_cut : ℝ), q r ≤ 0` using `|Real.sin (k * r)| ≤ 1` and the kernel-checked rational identity `(1/2 + atomRatios.sum) / alpha = R_cut` together with `R_cut ≤ 6`.
4. **Verified cell enclosure (`enclose_cell_sound`):** Formalize the exact algorithm in `build_m2_cert.py`:
   - Soundness of `sin_cos` (range reduction modulo `piRef / 2` + degree-14 Taylor remainder `|z|^15 / 15!`).
   - Soundness of the degree-8 midpoint Taylor expansion of $q(a + ht)$ on $t \in [0, 1]$ with remainder $\sum_m \frac{w_m}{k_m}\frac{(k_m h / 2)^9}{9!}$.
   - Soundness of the degree-8 Bernstein basis conversion (`BERN`), nonnegativity $B_{i,8}(t) \ge 0$, partition of unity $\sum_{i=0}^8 B_{i,8}(t) = 1$, and exact moment identity $\int_a^b r\,B_{i,8}((r-a)/h)\,dr = \frac{h}{9}(a + h\frac{i+1}{10})$.
   - Execute the computable rational checker over all 91 cells and discharge the final rational summary equalities/inequalities (`R_cut ≤ 6`, `cellUpper.sum = area`, `alpha + 4*piHi*area = cost`, `cost < 1038715/1000000`, `32*piHi*cost^3 < 81*fx^3`, `fx < 11166/10000`) in the Lean kernel via `decide +kernel` (mirroring `build_m2_cert.py --lean-summary`).
5. **Final exported theorem:** Apply `exchange_le_schur_psd_dual` to the certified integral bound $\int_0^6 r[q(r)]_+\,dr \le 27566142717/1000000000000$ to conclude universally (including $\gamma = 0$)
   $$-E_x[\gamma] \le \frac{337582068881795477622041325139887}{325000000000000000000000000000000}\,\rho_{\max}^{1/3}\int_{\mathbb{R}^3}\rho(x)\,dx \le 1.038715\,\rho_{\max}^{1/3}\int_{\mathbb{R}^3}\rho(x)\,dx,$$
   and hence $-E_x[\gamma] \le 1.11627\,C_{\text{Dirac}}\int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx$ for every uniform-density state $\rho = \rho_0\mathbf{1}_\Omega$, with strict inequality ($<$) whenever $\int_{\mathbb{R}^3}\rho(x)\,dx > 0$.
