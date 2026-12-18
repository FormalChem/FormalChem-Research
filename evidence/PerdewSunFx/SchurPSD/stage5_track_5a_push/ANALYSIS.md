# WP-5A-PUSH Technical Analysis: Computer-Assisted Certification of the Global Single-Spin Enhancement Bound $F_x < 1.174$ ($C \le 1.092406402060 < C_{\mathrm{PS}}$)

## 1. Executive Summary and Verdict

- **Verdict**: `M1_CERTIFIED_BELOW_PS`
- **Scope**: Universal single-spin ($q=1$) Hartree–Fock exchange upper bound for all self-adjoint, locally trace-class one-particle reduced density matrices $0 \preceq \gamma \preceq I$ on $L^2(\mathbb{R}^3)$ with density $\rho(x) = \gamma(x,x) \ge 0$ and finite $\int_{\mathbb{R}^3} \rho(x)^{4/3}\,dx < \infty$ (no radial symmetry, boundedness, or $\rho \in L^2$ assumption required):
  $$-E_x[\gamma] = \frac{1}{2}\iint_{\mathbb{R}^3\times\mathbb{R}^3}\frac{|\gamma(x,y)|^2}{|x-y|}\,dx\,dy \le C_{\mathrm{cert}} \int_{\mathbb{R}^3} \rho(x)^{4/3}\,dx.$$
- **Exact Rational Upper Bound** (54-digit numerator, 54-digit denominator):
  $$C_{\mathrm{cert}} = \frac{217808575858796647219199466474800296324335334017389711}{199384199367737380935571059042051686400000000000000000}$$
  - Strictly upward-rounded decimals: 36-digit `1.092406402059362678025649446317805471`, 16-digit `upper_float = 1.0924064020593627`, 12-digit `1.092406402060`, 6-digit `1.092407`.
  - Certified global enhancement factor upper bound ($F_x = C / C_{\mathrm{Dirac}}$, where $C_{\mathrm{Dirac}} = \frac{3}{4}(6/\pi)^{1/3}$):
    $$F_x \le 1.173966887090515472202714432238962551 < 1.174$$
    (strictly upward-rounded: 16-digit `F_x_upper = 1.1739668870905156`, 12-digit `1.173966887091`, 6-digit `1.173967`).
- **Strict Margin Below the Global $F_x \le 1.174$ Threshold ($C_{\mathrm{PS}}$)**:
  - Target interval ($C_{\mathrm{PS}} = \frac{1174}{1000}C_{\mathrm{Dirac}}$): `[1.092437214473843429352359996016137352, 1.092437214473843429352359996016137353]`.
  - Margin $C_{\mathrm{PS}} - C_{\mathrm{cert}} \ge 3.0812414480751325 \times 10^{-5} > 0$ (`gap_exact_lower = 117178127133016220013103733349887544121399747990611123497491181 / 3802951800684688204490109616128000000000000000000000000000000000000`).
  - Exact two-sided Machin $\pi$ rational cubic test (32 alternating terms per $\arctan$, checking $81 \cdot 1174^3 - 32\,\pi_{\mathrm{hi}}\cdot 1000^3\,C_{\mathrm{cert}}^3 > 0$): **`cube_sign = -1`**, certifying $C_{\mathrm{cert}} < C_{\mathrm{PS}}$ and $F_x < 1.174$ in exact integer arithmetic.
- **Strict Three-Threshold Distinction (Matching `paper/main.tex` Table 1)**: Three distinct numerical constants—and a fourth separate pointwise local inequality—appear in Perdew–Sun (2022) and Crisostomo et al. (2023) and must not be conflated:

| Threshold / Inequality | $C$ ($q=1$, spin-polarized) | $C / 2^{1/3}$ ($q=2$, unpolarized) | $F_x = C / C_{\mathrm{Dirac}}$ | Status in `WP-5A-PUSH` |
|---|---:|---:|---:|---|
| Global $F_x \le 1.174$ ($C_{\mathrm{PS}} = 1.174\,C_{\mathrm{Dirac}}$) | $1.0924372145$ | $0.8670680$ | $1.1740000$ | **Strictly proved** (margin $\ge 3.081241448 \times 10^{-5}$, `cube_sign = -1`) |
| **Our certificate $C_{\mathrm{cert}}$ (`record_cert.json`)** | **$\le 1.0924064021$** | **$\le 0.8670436$** | **$\le 1.1739669$** | **C++17 SSE2 + 192-bit `Arb` verified** |
| Exact unpolarized decimal $0.867$ in Perdew–Sun Eqs. (19)/(34) & Crisostomo et al. (2023) ($C_{0.867} = 0.867 \cdot 2^{1/3}$) | $1.0923515503$ | $0.8670000$ | $1.1739079$ | **Not yet reached** ($C_{\mathrm{cert}}/2^{1/3} = 0.8670435\ldots > 0.867$, exact rational cubic excess $C_{\mathrm{cert}}^3 - 2(867/1000)^3 > 0$, remaining gap $5.48518 \times 10^{-5}$ in $C$) |
| Sharp one-orbital Lane–Emden constant ($C_1$) | $1.0918171858$ | $0.8665759$ | $1.1733337$ | **Not yet reached** (remaining gap $5.892 \times 10^{-4}$ in $C$) |
| SCAN pointwise local enhancement factor $F_x(\mathbf{r}) \le 1.174$ | *Pointwise local energy-density bound* | — | — | **Distinct local problem** (not implied by a global integral bound) |

- **Trust Boundary**: This certification is a **computer-assisted proof** combining exact rational arithmetic (`fractions.Fraction`), a standalone C++17 x86-64 SSE2 directed-rounding continuum box cover (`verify_m1_laguerre.cpp`), and independent 192-bit `Arb` (`python-flint`) ball-arithmetic audits (`lift_arb.py`, `point_arb.py`). **Not run**: formal translation and verification of this degree-12 certificate inside the Lean 4.34.1 kernel (the current pure-Lean all-density record remains $C \le 1.141033081649$ in `lean/PerdewSunSchurPSD/M1MellinCertified.lean`, formalized for `FiniteRankRDM` and `CountableFiniteTraceRDM` with `Summable occ`; identifying an abstract locally trace-class contraction $0 \preceq \gamma \preceq I$ with a finite-trace countable-orbital model via spatial exhaustion is a standard paper-level step not yet formalized in Lean 4), optimality proof, GPU, or Slurm execution.

---

## 2. Progression Across the M1 Schur–PSD Program

| Milestone | Basis / Mechanism | Certified $C$ (upper) | Certified $F_x$ (upper) | Gap to $C_{\mathrm{PS}}$ ($C - C_{\mathrm{PS}}$) | Verification Method |
|---|---|---:|---:|---:|---|
| Lewin–Lieb–Seiringer (2022) | Scalar local majorant | $1.2490$ | $1.3423$ | $+0.1566$ | Analytic |
| Ye Li (2026) | Five-channel scalar rational | $1.2097$ | $1.3000$ | $+0.1173$ | Rational certificate |
| Stage 3 Pure Lean (`M1MellinCertified`) | 4-width Gaussian–Mellin, rank 3, 37 knots | $1.141033081649$ | $1.226225$ | $+0.048596$ | Lean 4.34.1 kernel (2,912 leaves) |
| Stage 1 (`tight_third_certificate.json`) | 33-width $m=1$, rank 69 | $1.095257300638$ | $1.177031$ | $+0.002820$ | C++17 outward rounding (233,093 leaves) |
| Stage 2 (`m1_mellin_certificate.json`) | Hermite + Yukawa + contact | $1.093740834191$ | $1.175401$ | $+0.001304$ | C++17 outward rounding (82,783 leaves) |
| Stage 3 (`fine_12_13_trim.json`) | 12-width, 13-decay, 7 blocks | $1.093694517702$ | $1.175352$ | $+0.001257$ | C++17 outward rounding (125,617 leaves) |
| Stage 4 (`extended_refined.json`) | Complex Hermitian $E_2$ + $Y$, 21 blocks | $1.093356981798$ | $1.174989$ | $+0.000920$ | C++17 outward rounding (263,986 leaves) |
| Stage 5 `WP-5A` (`stage5_track_5a_m1_squeeze`) | Hermitian Laguerre $E_6$ + $Y$, 29 blocks | $1.092642142799$ | $1.174221$ | $+0.000205$ | C++17 directed rounding (319,924 leaves) + 192-bit Arb |
| **Stage 5 `WP-5A-PUSH` (`record_cert.json`)** | **Hermitian Laguerre $E_6$ (deg 12) + $Y$, 127 blocks** | **$1.092406402060$** | **$1.173967 < 1.174$** | **$-3.081 \times 10^{-5}$** | **C++17 directed rounding (486,060 cons. / 402,251 std. leaves) + 192-bit Arb** |

Relative to the sharp one-orbital Lane–Emden constant $C_1 \approx 1.0918171858$, the `WP-5A-PUSH` bound closes **99.63%** of the Lewin–Lieb–Seiringer gap ($1.2490 - C_1$) and crosses strictly below the global $F_x \le 1.174$ threshold $C_{\mathrm{PS}}$ with a certified positive margin of $3.081241448 \times 10^{-5}$, while remaining $5.48518 \times 10^{-5}$ above the exact unpolarized decimal threshold $C_{0.867} = 0.867 \cdot 2^{1/3}$ and $5.892 \times 10^{-4}$ above $C_1$.

---

## 3. Mathematical Architecture and Analytic Lift

### 3.1 Spectral Basis and Hermitian Gram Factorization

Let $a(x) := \rho(x)^{1/3}$. The dual certificate `record_cert.json` (`110,146` exact rational fields total) specifies a scale-covariant operator-positive kernel built from **127 Hermitian positive-semidefinite (PSD) blocks** $H_b = V_b^* V_b$ (all 127 blocks are rank-deficient; `719` factor rows, `483,575` matrix entries, `124` genuinely complex blocks). Every rational entry in `record_cert.json` is an exact dyadic rational $N/2^k$ except the Gaussian decay exponent `blocks[1].parameter = 3/10` ($\beta = 3/10$ in $e^{-\beta(\log\theta)^2}$, corresponding to frequency variance $2\beta = 3/5$, `kind = E`, `mod = gau0.3`), which is an exact non-dyadic rational; every dyadic entry other than `c0` (22-digit numerator and 22-digit denominator $2^{72}$) has numerator and denominator strictly below $2^{53}$.

Using the 3D inverse Fourier convention $(2\pi)^{-3}\int_{\mathbb{R}^3} (\cdots)\,e^{i k\cdot(x-y)}\,dk$, every two-sided feature pairing carries the prefactor $a^{-1} b^{-1}$ (which equals $\theta^{-1}$ on the normalized slice $a = 1$, $b = \theta \in (0,1]$, $u = |x-y|$):

- **Laguerre–Mellin exchange blocks (`kind = E`, 65 blocks: 1 `base`, 1 Gaussian-modulated `gau`, 63 cosine-modulated `cos`)**:
  - `nE = 12` positive dyadic widths $p_1, \dots, p_{12}$ spanning $p_1 = 858{,}993{,}459/2^{34} \approx 0.049999999988$ ($< 0.05$) through $p_{12} = 800$ and Laguerre orders $k, l \in \{0, 1, 2, 3, 4, 5, 6\}$ (`orders = [0/1, ..., 6/1]`), producing radial momentum features $\psi_{p,k}(a,k_{\mathrm{mom}}) = a^{-1} e^{-|k_{\mathrm{mom}}|^2/(4a^2 p)} (|k_{\mathrm{mom}}|^2/(4a^2 p))^k$ alongside the contact column $a^{-1}$.
  - Factoring out $a^{-1} b^{-1} = \theta^{-1}$ on the normalized slice $(a,b) = (1,\theta)$ with separation $u = |x-y|$ (matching `point_arb.py:82-125` and `verify_m1_laguerre.cpp:323-388`), pairing feature $(p,k)$ at $a=1$ with feature $(q,l)$ at $b=\theta$ defines the effective width $s = p (q\theta^2) / (p + q\theta^2)$ and yields the exact 3D inverse Fourier–Hankel contribution
    $$\left(\frac{s}{\pi}\right)^{3/2} \left(\frac{s}{p}\right)^{k} \left(\frac{s}{q\theta^2}\right)^{l} (k+l)!\,L_{k+l}^{(1/2)}(s u^2)\,e^{-s u^2}$$
    of pair degree $k + l \le 12$, while the two single-contact pairings give $(p/\pi)^{3/2} k!\,L_k^{(1/2)}(p u^2)e^{-p u^2}$ ($s = p$) and $(q\theta^2/\pi)^{3/2} l!\,L_l^{(1/2)}(q\theta^2 u^2)e^{-q\theta^2 u^2}$ ($s = q\theta^2$); summing over all modulated `E` blocks defines the smooth envelope $A(\theta, u)$.
- **Yukawa blocks (`kind = Y`, 62 blocks: 1 `base`, 61 `cos`)**:
  - `nY = 14` sorted positive dyadic decay rates $y_1 < \dots < y_{14}$ spanning $y_1 = 1/256$ to $y_{14} = 500$, with features $a^{-1} y_j^2 / (y_j^2 + |k_{\mathrm{mom}}|^2/a^2)$ paired with the contact column $a^{-1}$ (carrying the $(4\pi u)^{-1}$ 3D Yukawa inverse Fourier normalization). Factoring out $a^{-1}b^{-1} = \theta^{-1}$, the `Y` blocks contribute $u^{-1} B(\theta, u)$, where $B(\theta, u)$ sums the single-contact terms $(4\pi)^{-1} y_i^2 e^{-y_i u}$ and $(4\pi)^{-1} (y_j\theta)^2 e^{-y_j\theta u}$ together with the pair terms $(4\pi)^{-1}\frac{y_i^2 (y_j\theta)^2}{y_i + y_j\theta}\int_0^1 u\,e^{-u((1-v)y_i + v y_j\theta)}\,dv$.
- **Exact $(A, B) \leftrightarrow F_{\mathrm{off}}$ normalization and slice residual**: Restoring the two-sided $a^{-1} b^{-1} = \theta^{-1}$ prefactor connects $(A, B)$ to $F_{\mathrm{off}}$ verbatim (`lift_arb.py:129-131`, `point_arb.py:121-125`, `verify_m1_laguerre.cpp:388`):
  $$F_{\mathrm{off}}(1, \theta, u) = \frac{1}{\theta} A(\theta, u) + \frac{1}{\theta u} B(\theta, u) = \frac{u A(\theta, u) + B(\theta, u)}{\theta u},$$
  so multiplying by $2\theta^3 u$ yields $2\theta^2(u A + B)$ in the verified slice residual
  $$R(\theta, u) = \theta^2\bigl[\theta(1 - \alpha(1+\theta)u) + 2(u A(\theta, u) + B(\theta, u))\bigr] - h(u) - \theta^6 h(\theta u) \le 0.$$
- **Mellin scale modulation**: Each block takes the continuum form $\operatorname{Re}[D(a)^* H_b D(b)]$ with unitary dilation phase $D(a) = a^{i\omega}$ for `cos` blocks ($\omega > 0$), a Gaussian mixture $\omega \sim \mathcal{N}(0, 2\beta)$ ($\beta = 3/10$, frequency variance $2\beta = 3/5$) yielding $e^{-\beta \log^2(b/a)}$ for the `gau` block, and $\omega = 0$ for `base` blocks. Because the radial 3D Fourier integral is even in $k$, substituting $k \mapsto -k$ cancels the spatial sine in $k \cdot (x-y)$ while preserving the Mellin sine multiplying $\operatorname{Im}(H_b)$ in $\log(b/a)$.
- **Fourier normalization note relative to earlier Gaussian–Mellin modules (`M1AllDensityMaster.lean:138-174`)**: While the Stage 5 `E`/`Y` formulas above use the normalized $(2\pi)^{-3}$ inverse Fourier transform throughout, the earlier pure-Lean Gaussian–Mellin module `M1AllDensityMaster.lean:138-174` integrates the real features $\psi_p(a,k) = \mathbf{1}_{a>0}\,a^{-2} p^{-5/2} \|k\| e^{-\|k\|^2/(2a^2 p^2)}$ against unnormalized 3D Lebesgue measure, yielding $\int_{\mathbb{R}^3} \psi_p(a,k)\psi_q(b,k)\cos\langle k, x-y\rangle\,dk = \frac{3\pi^{3/2}}{2}\,K_{p,q}(a,b,|x-y|)$ — equivalently $\frac{3}{16\pi^{3/2}}\,K_{p,q}(a,b,|x-y|)$ under the $(2\pi)^{-3}$ inverse Fourier convention (with the positive scalar absorbed into the Gram weights).

### 3.2 Phase-Independent Complex Contact and Negative Slowest Yukawa Tail

Every block includes a contact column ($j = 0$) with amplitude $a^{-1}$. Its diagonal contribution is phase-independent and purely positive (22-digit numerator and 22-digit denominator $2^{72}$):
$$c_0 = \sum_{b,r} \left|V_{b}[r,0]\right|^2 = \frac{1724187098293233122445}{4722366482869645213696} \approx 0.3651108198712893.$$
To close the large-$u$ asymptotic regime rigorously, the slowest Yukawa rate $y_1 = 1/256$ appears **exclusively** in a single isolated real ray in the `Y/base` block:
$$\text{slowest\_ray} = \left[\frac{1}{32768},\; -\frac{1}{8},\; 0,\; \dots,\; 0\right].$$
This rank-1 $2 \times 2$ Gram structure has:
- Positive diagonal contact cost $(2^{-15})^2 = 2^{-30} = 1/1073741824$, already accounted for inside $c_0$;
- Exact negative off-diagonal contact coefficient $v_0 v_1 = -2^{-18} = -1/262144 \approx -3.814697265625 \times 10^{-6}$ in both orientations, with zero modulated contributions at $y_1$.

Consequently, for $u \ge 768$, the slowest Yukawa term dominates all faster-decaying terms in the **unscaled direct contact** channel (`negative_direct_tail()` in `verify_m1_laguerre.cpp:471-515`, which uses exact row `idx`, col `0` indexing—`(1+stride*i+k)*b.n` for `E` and `(i+1)*b.n` for `Y`—with Hermitian envelope symmetry explicitly asserted at `verify_m1_laguerre.cpp:152`), yielding a certified strictly negative envelope for that channel alone:
$$\frac{\Delta_{\mathrm{direct}}(\theta, u)}{e^{-y_1 u}} \le -4.6301313159913424 \times 10^{-12} < 0 \qquad (u \ge 768).$$
All remaining smooth, scaled-contact, and pair tail terms for $u \ge 768$ are rigorously bounded separately across all **67 radial tail slabs** (66 regular $\theta$-slabs plus 1 small-scale slab, matching `summary.json:357`) by `tail_slab()` (`verify_m1_laguerre.cpp:574-626`), which enforces the explicit `cutoff >= U` and `direct_tail_verified` guards (`:577-578`, ensuring `negative_direct_tail()` precedes `tail_slab()` so that at $a = 0$ the slowest Yukawa absorbs $u A_0$ without dividing by $a$), explicitly adds the directed-rounding $A_0 / t$ unscaled single-contact upper bound for $a > 0$ (`:590-591`), divides $\theta(1 - \alpha(1+\theta)u) + 2(u A + B)$ by $\theta u$, and certifies $1/u + 2\,\mathrm{den} \le \alpha(1+\theta_{\mathrm{lo}})$. Under both conservative (`486,060` leaves) and standard (`402,251` leaves) modes, all 67 tail slabs pass at $U = 768$ with SSE2 upward-rounded **maximum ratio `0.8477901739447268` (`0x1.b2118dbdecedfp-1`, strictly $< 1$)** and **minimum margin lower bound `0.11065283133370862` (`0x1.c53be73c9bfc8p-4`)**.

### 3.3 Cost Decomposition and Analytic Operator Lift

The dual objective is the exact sum of three strictly positive pieces:
- Local density multiplier: $\alpha = \frac{51155806178591}{70368744177664} \approx 0.726967729443$;
- Complex contact diagonal cost: $c_0 \approx 0.365110819871$;
- Radial hat integral cost over `1,997` dyadic knots on $[0, 1024]$ ($h(0) \approx 0.401547$, $h(768) = 2^{-48} \approx 3.5527 \times 10^{-15}$, $h(1024) = 0$): $4\pi \int_0^{1024} u\,h(u)\,du \approx 0.000327852745$ (bounded above via $\pi < \pi_{\mathrm{obj}} = 6283185307179586477 / (2 \times 10^{18})$).

Summing these three components gives the exact rational upper bound $C_{\mathrm{cert}} \approx 1.0924064020593627$.

The continuum 3D lift (`lift_arb.py`) operates on truncated sets $S_n = \{|x| \le n,\; 1/n \le a(x) \le n\}$:
1. Compressing any locally trace-class $0 \preceq \gamma \preceq I$ to $S_n$ yields a positive contraction whose exchange-hole kernel $L = |\gamma|^2$ is Schur-PSD ($L \succeq 0$) with $0 \le L(x,y) \le \rho(x)\rho(y)$ and $\int L(x,y)\,dy \le \rho(x)$.
2. Introducing Fourier heat damping $e^{-\varepsilon|k|^2}$ guarantees a nonnegative Gram pairing with $L$; its $(0,0)$ contact term is bounded by $c_0 \int_{S_n} \rho^{4/3}$ via $|\text{phase}| \le 1$, $L/(ab) \le a^2 b^2 \le (a^4+b^4)/2$, and unit heat-kernel mass.
3. Letting $\varepsilon \to 0^+$ on $S_n^2$ (using uniform $L^1$ Fourier bounds for $E$ and paired $Y$ terms, and Newton's theorem for heat-convolved Yukawa single terms bounded by $c/r \in L^1_{\mathrm{loc}}(\mathbb{R}^3)$) gives $-\iint_{S_n^2} F_{\mathrm{off}}\,L \le c_0 \int_{S_n} \rho^{4/3}$.
4. Combining with the verified pointwise slice inequality $K_{\mathrm{dual}}(x,y) \ge 1/|x-y|$ ($r > 0$) where $K_{\mathrm{dual}} = \alpha(a+b) + [a^7 g(ar) + b^7 g(br)]/(a^3 b^3) - 2F_{\mathrm{off}}$ and letting $S_n \uparrow \{\rho > 0\}$ monotonically establishes $-E_x[\gamma] \le C_{\mathrm{cert}} \int_{\mathbb{R}^3} \rho^{4/3}\,dx$.

**Important operator-ordering distinction (`sign_audit`)**: The certificate proves pointwise majorization $K_{\mathrm{dual}}(x,y) \ge |x-y|^{-1}$ paired against the nonnegative Schur-PSD kernel $L = |\gamma|^2$, together with operator positivity $F_{\mathrm{off}} + c_0 a^{-2}\delta \succeq 0$. It does **not** assert Loewner dominance $K_{\mathrm{dual}} - |x-y|^{-1} \succeq 0$ on arbitrary signed functions (`loewner_Kdual_minus_coulomb = false`, explicitly verified by an exact negative upper bound `-1.55103177` on the signed difference of two uniform unit balls at separation 4).

---

## 4. Verification Architecture and Measured Results

The standalone replay script `bash replay.sh verify` executes nine deterministic verification stages on CPU (2 threads, `ulimit -v 8050000`, total post-compilation wall time **`348.98 s`**):

| Stage | Description | Measured Result | Wall Time (s) |
|---|---|---|---:|
| Exact cost & cubic test | `certify_laguerre.py` + `replay.py` (32-term Machin $\pi$) | `upper_float = 1.0924064020593627`, `F_x <= 1.1739668870905156`, `cube_sign = -1` | — |
| `negative_tests` | 3 perturbed/invalid certificates (`interior`, `extreme`, `oscillatory`) | **3/3 REJECTED** (`1.802e-4`, `3.563e-79`, `1091.003`) | `1.378` |
| `conservative` cover | C++17 x86-64 SSE2 `FE_UPWARD`, Stage-4 conservative DCT (`c/4, 136`) | **PASS** covering $(0,1]\times[0,\infty)$: `66` $\theta$-slabs (`67` radial tail slabs incl. small-scale; `tail_slab` SSE2 max ratio `0.8477901739447268` / `0x1.b2118dbdecedfp-1 < 1`, min margin `0.11065283133370862` / `0x1.c53be73c9bfc8p-4`), `14,046` eval / `8,364` acc panels, `1,525,990` poly boxes, **`486,060` leaves** (`484,914` poly + `1,146` abs-env) | `184.23` |
| `standard` cover | C++17 x86-64 SSE2 `FE_UPWARD`, standard DCT (`c/2, 24`) | **PASS** covering $(0,1]\times[0,\infty)$: `66` $\theta$-slabs (`67` radial tail slabs incl. small-scale; same `tail_slab` max ratio `0.8477901739447268` and min margin `0.11065283133370862`), `7,444` eval / `5,063` acc panels, `1,312,250` poly boxes, **`402,251` leaves** (`401,105` poly + `1,146` abs-env) | `114.834` |
| `point_arb` | 192-bit `Arb` evaluation at 9 extreme corners ($\theta \in \{10^{-30},10^{-18},10^{-10}\} \times u \in \{128,1024,4096\}$) + exported probe | **PASS**: `0` positive violations; exported probe at $(10^{-30}, 1024)$ confirmed positive (`+3.563964e-79`) | `0.644` |
| `hermitian_psd` | 192-bit `Arb` exact check of all 127 Hermitian blocks $H = V^* V$ | **PASS**: 127 blocks (124 complex, 719 rows, 483,575 entries), exact dyadic products, non-real sesquilinear & 3D spectral forms $\ge 0$ | `0.561` |
| `sign_audit` | 192-bit `Arb` cost signs, slowest ray `[1/32768, -1/8]`, 12 Yukawa probes, 3D radial & complex non-radial ball examples | **PASS**: all pointwise gaps $> 0$; radial exchange ratio `0.967195`, complex non-radial `0.637073`; signed Loewner scope confirmed `false` | `0.685` |
| `laguerre_d56` | 192-bit `Arb` numerical Hankel quadrature ($v \in [0,16]$ + analytic tail) vs. closed-form $d! L_d^{(1/2)}$ for $(d,e) \in \{(5,0),(6,0),(5,5),(5,6),(6,6)\}$ at $u \in \{0, 3/4, 2, 4\}$ | **PASS**: 20/20 cases contain `0`, max `abs_error_upper <= 5.40e-50`, `zero_excluded = 0` | `0.08` |
| `marginal_arb` | 192-bit `Arb` neighborhood audit around 39 conservative marginal leaves (`4 x 16` subcells each) | **PASS**: **2,496/2,496 subcells** (`704` enclosing full subcell at `shift = 0`, `1,792` shrunk to radius $2^{-28}$ of half-width at `shift = 28`; complete continuum coverage is certified by the C++17 verifier, which also rejects 3/3 negative tests), `0` positive violations, `0` unresolved, worst upper enclosure `-4.828355e-15` (band `6`) | `45.272` |

### Directed-Rounding Implementation Safeguards (`verify_m1_laguerre.cpp`)

- Compiled strictly with `g++ -O3 -std=c++17 -frounding-math -fno-fast-math -ffp-contract=off -pthread`.
- Rejects `__FAST_MATH__` or non-x86-64 targets at compile time; checks `FE_UPWARD` / `FE_DOWNWARD` behavior and absence of SSE FTZ/DAZ bits (`_mm_getcsr() & 0x8040 == 0`) at startup.
- Performs all interval arithmetic via inline SSE2 instructions (`asm volatile` `addsd`, `mulsd`, `divsd`, `sqrtsd`) so the compiler cannot optimize across rounding-mode boundaries or emit fused multiply-add (FMA) / x87 instructions; `objdump -d` / `nm -u` on the compiled binary confirms 0 FMA / 0 x87 instructions and 0 `libm` transcendental imports (only bit-exact exponent helpers `frexp` and `ldexp`).
- Asserts Hermitian envelope symmetry `M[a] == M[b]` (`:152`), uses exact row `idx`, col `0` indexing in `negative_direct_tail()` (`:471-515`), enforces explicit `cutoff >= U` and `direct_tail_verified` guards in `tail_slab()` (`:577-578`), and explicitly adds the directed-rounding $A_0 / t$ unscaled single-contact upper bound for $a > 0$ (`:590-591`).
- Uses zero `libm` transcendentals inside bounds: `exp`, `log`, and `cos` are implemented via verified lookup/range-reduction tables and alternating/Taylor interval enclosures with explicit remainder terms.
- Small-$\theta$ closure certifies $\theta \in (0, 2^{-21}] = (0, 4.76837158203125 \times 10^{-7}]$ analytically with $h$ floor $2^{-48} \approx 3.5527 \times 10^{-15}$ and small-scale large-$u$ tail check.

### Diagnostic Search Provenance (`search.json`)

The certificate was discovered starting from the `WP-5A` warm start (`C <= 1.092642142799`) via Nesterov–Todd scaling blended pricing (`NT-blend`, steps 307–313, lowering the training objective from `1.0924177` to `1.0923916` on the $189 \times 431$ search grid), followed by radial hat refinement on a $3505 \times 1997$ grid (`refined_before_lift = 1.092402275261`) and exact rationalization (`upper_minus_train = 1.4786e-5`). Four independent offset holdout grids (shapes `1069×2036` through `1299×2036`) reported `positive_deficit = 0.0` (max residual $-2.429503 \times 10^{-92} \le -2.429 \times 10^{-92}$). Search logs are diagnostic only; `replay.py` reads exclusively the exported exact rational certificate `record_cert.json` (and `extreme_cert.json` for negative testing).

---

## 5. Reproduction and Verification Boundaries

### Exact Reproduction Command

From `attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5a_push/`:

```bash
bash replay.sh verify
```

This builds `.work/verify_m1_laguerre`, runs the full verification pipeline (3 negative tests, both conservative and standard continuum covers, and all five 192-bit `Arb` audits), and checks bit-for-bit equality of all mathematical fields against `summary.json` (excluding timing fields).

### Explicit Scope and `not_run` Items

- **Verified**: Global all-density single-spin M1 enhancement upper bound $F_x \le 1.1739668870905156 < 1.174$ ($C \le 1.0924064020593627 < C_{\mathrm{PS}}$) via C++17 directed rounding, exact rational arithmetic, and 192-bit `Arb` audits. **Not established by this certificate**: the stricter exact unpolarized decimal threshold $0.867$ ($C_{0.867} = 0.867 \cdot 2^{1/3} = 1.0923515503\ldots$, remaining gap $5.48518 \times 10^{-5}$ in $C$), the sharp one-orbital Lane–Emden constant $C_1$ (remaining gap $5.892 \times 10^{-4}$), and the distinct pointwise local SCAN inequality $F_x(\mathbf{r}) \le 1.174$.
- **Not run**:
  1. `Lean verification of this certificate` — formalizing the 127-block degree-12 Laguerre–Mellin complex-contact certificate inside the Lean 4.34.1 kernel remains open future work;
  2. `optimality proof` — determining whether the true infimum of the full M1 cone crosses $C_{0.867}$ or equals $C_1 \approx 1.0918171858$ (currently bracketed in $[1.091817185786, 1.092406402060]$, width $5.892 \times 10^{-4}$);
  3. `GPU` and `Slurm` execution (entire verification runs on 2 CPU threads in `348.98 s`).

### Lean 4.34.1 Formalization Scope and Roadmap

- **Current Lean 4.34.1 Scope (`M1MellinAPI.lean` / `M1ContactBridge.lean`)**: The existing 34-module Lean suite (`lean/PerdewSunSchurPSD/FullAxiomAudit.log`, 402/402 public theorems) formalizes **real** block coefficients with `Fin 3` radial orders (radial orders $0,1,2$, pair order up to `4`) in `M1MellinAPI.lean`, and proves the global all-density bounds for `FiniteRankRDM` (`m1_mellin_contact_bound_ennreal`, `M1ContactBridge.lean:1628`, with real-valued version at `:1659`) and `CountableFiniteTraceRDM` (`m1_mellin_contact_bound_countable_trace`, `M1ContactBridge.lean:1797`), where `CountableFiniteTraceRDM` is defined at `M1ContactBridge.lean:1684-1690` (explicitly requiring `finite_trace : Summable occ` at `:1687`, i.e., finite total trace). Identifying an abstract locally trace-class contraction $0 \preceq \gamma \preceq I$ (which need not have finite total trace globally) with the finite-trace countable-orbital model via spatial exhaustion / spectral decomposition is a standard paper-level step not yet formalized in Lean 4.
- **Lean 4.34.1 Formalization Roadmap**: Translating this computer-assisted proof (`summary.json` / `record_cert.json`) into a kernel-checked Lean 4 theorem requires four concrete extensions beyond the existing 34-module suite:
  1. Formalizing the spatial exhaustion and spectral decomposition identifying any locally trace-class $0 \preceq \gamma \preceq I$ with finite-trace countable-orbital models (`CountableFiniteTraceRDM`);
  2. Extending the `M1MellinAPI` / `M1ContactBridge` Bochner/Fourier framework from real coefficients with `Fin 3` radial orders (pair order $\le 4$) to the 124 genuinely complex Hermitian PSD blocks ($\operatorname{Re}[D(a)^* H_b D(b)]$) and Laguerre–Hankel orders $k + l \le 12$;
  3. Formalizing the isolated rank-1 negative slowest Yukawa off-diagonal contact term ($-2^{-18}$), the unscaled direct tail bound (`negative_direct_tail`), and the 67-slab (66 regular plus 1 small-scale) `tail_slab` large-$u$ dominance ($u \ge 768$);
  4. Replacing or certifying the 2D continuum box cover (`486,060` conservative / `402,251` standard leaves) with a Lean-sound verified interval checker or high-degree certificate compiler within acceptable kernel compile budgets.
