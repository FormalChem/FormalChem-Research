# Unified Verification Architecture: 2D $\mathrm{LJ}_N$ ($N=4..9$) & 3D Morse $M_N(\rho_0)$ ($N=5..8$)

**Revision**: v2 (post Claude Opus 5.5 independent design review; all P0/P1/P2 reconciled and resolved).
**Branch**: `conjecture/w2-4-morse-m8-2dlj`
**Working directory**: `attempts/Conjectures/MorseAnd2DLJ/` (strictly isolated; zero writes to frozen repo files or T6 worktree; note `scripts/build_queue.sh` acquires lockfiles in the main checkout's `.lake/build-slots/` by design).
**Reference baseline**: T6-A completed 3D $\mathrm{LJ}_8$ proof at `attempts/Conjectures/LJ8_Muller/`.

---

## 1. Scientific Targets & Measured Landscape Baselines

All numerical baselines below are measured directly from `attempts/Conjectures/MorseAnd2DLJ/recon/landscape_survey.json` (multi-start L-BFGS-B + Newton polish to $\|\nabla E\| < 10^{-13}$; 227 stationary points verified to max gradient norm $8.47\times 10^{-17}$).

### 1.1 Target 2 (Parallel Track): 2D Classical Untruncated $(12,6)$ Lennard-Jones ($N = 4..9$)
Potential: $v_{\mathrm{LJ}}(r) = r^{-12} - 2r^{-6}$ (minimum $-1$ at $r=1$) in $\mathbb{R}^2$ (Gram rank $\le 2$; only $G \cap O(2)$ acts on $\mathbb{R}^2$, no redundant $z$-reflection).
**Zero external theorem dependency**: self-contained inductive ladder starting from exact $L_3 = -3$ ($C_{3v}$ equilateral triangle, 5-line Lean proof).

| $N$ | Global Min $E_N^*$ | 2D Point Group ($O(2)$) / Geometry | Runner-up $E_N^{(2)}$ | Gap $\Delta E_N$ | $r_{\min}, r_{\max}$ | $\lambda_{\min}$ (non-rigid) | $m_{\max}(\tau=0.10)$ | Actual Weak ($\tau=0.10$) |
|---:|---:|---|---:|---:|---|---:|---:|---:|
| 3 | `-3.000000000000` | $C_{3v}$ equil. triangle | None | — | `1.0000, 1.0000` | `108.00` | 0 | 0 |
| 4 | `-5.073420858463` | $C_{2v}$ rhombus | None | — | `0.9980, 1.7263` | `69.84` | 1 | 1 |
| 5 | `-7.178023754508` | $C_s$ two-row trapezoid | None | — | `0.9961, 1.9936` | `44.02` | 3 | 3 |
| 6 | `-9.358274349005` | $C_s$ 6-site hex-patch (9 edges) | `-9.3138458775` ($C_{3v}$) | `0.04443` | `0.9929, 1.9895` | `20.25` | 6 | 6 |
| **7** | **`-12.534866517687`** | **$C_{6v}$ centered hexagon (magic)** | `-11.5012911167` ($C_1$) | **`1.03358`** | `0.9964, 1.9929` | **`63.80`** | **9** | **9** |
| 8 | `-14.683990136240` | $C_s$ capped hexagon (14 edges) | `-13.7199785718` ($C_{2v}$) | `0.96401` | `0.9947, 2.6337` | `36.16` | 14 | 14 |
| 9 | `-16.909315206867` | $C_s$ twice-capped hex (16 edges) | `-16.8810347023` ($C_1$) | `0.02828` | `0.9905, 2.6342` | `22.95` | 21 | 20 |

- **Milestone 2A (Core)**: Full optimality + uniqueness + Clarabel-free replay + Lean 4 framework for $N = 5, 6, 7$ (original priority claim strictly limited to $N \ge 5$; 2D $\mathrm{LJ}_4$ was previously proved by Senping Luo, `arXiv:2611.16990`, and is re-proved from $L_3 = -3$ solely to keep the inductive lower-bound chain self-contained with zero unverified external constants).
- **Milestone 2B (Extension — gated by WP-0 census feasibility)**: Full optimality + uniqueness for $N = 8, 9$.
  - **Explicit Go/No-Go gate (P1-3)**: WP-0 `probe_feasibility.py` measures exact surviving graph counts for 2D $N=8, 9$ across $\tau \in \{0.10, 0.20, 0.25, 0.30, 0.35, 0.40\}$ (including strong-graph complement enumeration when $r_{\text{weak}}(\tau) < \sqrt{2} r_{\min}$). Any $N$ with surviving graph count $> 10^4$ after geometric + vertex-deletion filters is deferred until Track 1 ($M_8$) and Milestone 2A ($N=5..7$, with self-contained $N=4$ re-proof) are closed, or solved with a tighter 2D geometric filter.
  - **Non-closure contingency (P2-6)**: If any non-candidate weak graph fails to exclude below $U_N$, treat that box as a signal that a lower-energy configuration may exist: extract the primal SDP Gram realization, run local L-BFGS-B/Newton polish, and if a lower-energy minimum is discovered, update the witness (never weaken $U_N$!).

### 1.2 Target 1 (Flagship Breakthrough): 3D Variable-Range Morse $M_N(\rho_0)$ & Structural Phase Transition ($D_{2d} \leftrightarrow C_s$)
Potential: $V_{\rho_0}(r) = u^2 - 2u = e^{\rho_0(1-r)}(e^{\rho_0(1-r)} - 2)$ (minimum $-1$ at $r=1$) in $\mathbb{R}^3$.
**Exact numerical crossover for $M_8$**: $\rho_c = 5.2791870284$ ($E_8(D_{2d}; \rho_c) - E_8(C_s; \rho_c) = -3.29\times 10^{-17}$ at 45 digits).
**Zero external theorem dependency**: self-contained inductive ladder $L_4 = -6$ (regular tetrahedron $T_d$, exact for all $\rho_0 > 0$) $\to M_5(D_{3h}) \to M_6(O_h) \to M_7(D_{5h}) \to M_8(\rho_0)$.

Two canonical representative phase points (all numbers directly from `landscape_survey.json`):

| $\rho_0$ | $N$ | Global Min $E_N^*$ | Symmetry | Runner-up | Gap $\Delta E$ | $r_{\min}, r_{\max}$ | $\lambda_{\min}$ | Survey $\tau$ | $m_{\max}(\tau)$ | Actual Weak | $r_{\text{short}}, r_{\text{weak}}$ |
|---:|---:|---:|---|---|---:|---|---:|---:|---:|---:|---|
| **3.0** | 5 | `-9.2995005053` | $D_{3h}$ | None | — | `0.9813, 1.5743` | `10.21` | `0.20` | 0 | 0 | `0.7870, 1.7495` |
| **3.0** | 6 | `-13.5442287748` | $O_h$ | None | — | `0.9770, 1.3816` | `16.47` | `0.20` | 1 | 0 | `0.7870, 1.7495` |
| **3.0** | 7 | `-17.5529610035` | $D_{5h}$ | $C_{3v}$ | `0.2765` | `0.9564, 1.5474` | `10.02` | `0.20` | 4 | 0 | `0.7870, 1.7495` |
| **3.0** | **8** | **`-22.0429007909`** | **$D_{2d}$ (CCD 8A)** | $C_{2v}$ | **`0.9267`** | `0.9510, 1.6391` | `5.46` | **`0.30` / `0.40`** | **8 / 9** | **4 / 4** | `0.7974/1.6040` or `0.8088/1.4966` |
| **6.0** | 5 | `-9.0449304960` | $D_{3h}$ | None | — | `0.9985, 1.6284` | `43.78` | `0.20` | 1 | 1 | `0.8935, 1.3747` |
| **6.0** | 6 | `-12.4878090042` | $O_h$ | $C_{2v}$ | `0.3598` | `0.9955, 1.4079` | `66.67` | `0.20` | 3 | 3 | `0.8935, 1.3747` |
| **6.0** | 7 | `-16.2075796236` | $D_{5h}$ | $C_{3v}$ | `0.6438` | `0.9940, 1.6231` | `42.51` | `0.20` | 5 | 5 | `0.8935, 1.3747` |
| **6.0** | **8** | **`-19.3274198305`** | **$C_s$ (CCD 8B)** | $D_{2d}$ | **`0.1656`** | `0.9917, 1.9756` | `19.91` | **`0.10` / `0.20`** | **9 / 10** | **9 / 9** | `0.8888/1.4950` or `0.8935/1.3747` |

*(Stretch bonus once $\rho_- = 3.0$ and $\rho_+ = 6.0$ are 100% locked: $\rho_+ = 8.0$ and/or rigorous coexistence bracket around $\rho_c = 5.2791870284$.)*

---

## 2. Unified Core Library Design (`attempts/Conjectures/MorseAnd2DLJ/core/`)

### 2.1 `core/interval160.py` — 160-Bit Outward-Rounded Dyadic Arithmetic & Taylor Envelopes
- **Dyadic `Interval(lo: int, hi: int, bits: int = 160)`** (representing $[lo \cdot 2^{-bits}, hi \cdot 2^{-bits}]$) and sparse first-order `Jet`:
  - Exact outward-rounded `+`, `-`, `*`, `square`, `reciprocal`, `sqrt` (ported from T6-A `local_krawczyk.py`).
  - **`Interval.exp()`** (zero `math.exp`, zero external libraries):
    - Monotonicity handles **all sign combinations** (including mixed-sign $[a, b]$ with $a < 0 < b$): `exp([a, b]) = Interval(exp_pt(a).lo, exp_pt(b).hi)`.
    - Sign symmetry: for $x < 0$, `exp_pt(x) = exp_pt(-x).reciprocal()` (eliminates alternating-sign cancellation).
    - Argument reduction: for $x \ge 0$, pick $k \ge 0$ such that $y = x / 2^k \le 2^{-4}$ (at 192 internal guard bits); evaluate $T_{28}(y) = \sum_{j=0}^{28} y^j/j!$ with Lagrange upper remainder $2 y^{29}/29! \le 2^{-218.1}$ (valid since $e^y < 2$ on $[0, 1/2]$); square $k$ times via outward-rounded `square()`.
  - **`taylor_quadratic_bounds(f, df, d2f, q_lo, q_hi, t, slices=32)`** (P0-2 resolved):
    - Inputs: exact dyadic `Fraction` `q_lo <= t <= q_hi`.
    - Partitions $[q_{\text{lo}}, q_{\text{hi}}]$ into $S=32$ dyadic subintervals $I_k$, evaluates 160-bit interval enclosures of $f(t)$, $f'(t)$, and $f''(I_k)$.
    - Sets $m_{\min} = \min_k \mathrm{lo}(f''(I_k))$ and $m_{\max} = \max_k \mathrm{hi}(f''(I_k))$, and **applies the exact $\tfrac{1}{2}$ Taylor integral factor**:
      $$c_2^{\text{lo}} = \frac{1}{2} m_{\min}, \qquad c_2^{\text{hi}} = \frac{1}{2} m_{\max}.$$
    - **Exact outward expansion into $a_0 + a_1 q + a_2 q^2$**:
      - Pick exact dyadic slope $\hat{s}$ near $f'(t)$ with error bound $\delta_s := \max(|f'_{\text{hi}}(t) - \hat{s}|, |\hat{s} - f'_{\text{lo}}(t)|)$, and $h_{\max} := \max(t - q_{\text{lo}}, q_{\text{hi}} - t)$.
      - Lower quadratic envelope (exact `Fraction` arithmetic):
        $$f(q) \ge \big(f_{\text{lo}}(t) - \delta_s h_{\max}\big) + \hat{s}(q - t) + c_2^{\text{lo}}(q - t)^2 = a_0^{\text{lo}} + a_1^{\text{lo}} q + a_2^{\text{lo}} q^2.$$
      - Upper quadratic envelope (exact `Fraction` arithmetic):
        $$f(q) \le \big(f_{\text{hi}}(t) + \delta_s h_{\max}\big) + \hat{s}(q - t) + c_2^{\text{hi}}(q - t)^2 = a_0^{\text{hi}} + a_1^{\text{hi}} q + a_2^{\text{hi}} q^2.$$
    - **SDP lift soundness & tightening rule (P0-2)**:
      - On every physical configuration $W_{ee} = q_e^2$ is an **exact equality**, so replacing $q_e^2$ by $W_{ee}$ in either lower or upper envelope is **100% sound on all physical points regardless of the sign of $a_2$**.
      - However, because the Shor cone only enforces $W_{ee} \ge q_e^2$ (while RLT enforces $W_{ee} \le (q_{\text{lo}}+q_{\text{hi}})q_e - q_{\text{lo}}q_{\text{hi}}$), a lower bound with $a_2^{\text{lo}} < 0$ (or upper bound with $a_2^{\text{hi}} > 0$) loosens in the SDP if it leaves $W_{ee}$ unconstrained: therefore, whenever $a_2^{\text{lo}} < 0$ for a lower bound (resp. $a_2^{\text{hi}} > 0$ for an upper bound), **also emit the pure linear envelope** obtained by replacing $a_2 q^2$ with its exact RLT secant bound $a_2((q_{\text{lo}}+q_{\text{hi}})q - q_{\text{lo}}q_{\text{hi}})$ (strictly tighter than leaving $W_{ee}$ to drift, and zero reliance on $W_{ee}$!).

### 2.2 `core/potentials.py` — `PotentialSpec` Interface (`LJSpec` and `MorseSpec`)
- Common contract for any radial pair potential $V(q)$ ($q = r^2 > 0$, minimum $-1$ at $q = 1$):
  - `energy_interval(q: Interval) -> Interval`, `energy_range(q_lo: F, q_hi: F) -> (F, F)` (exact monotonicity around $q=1$).
  - `virial(q)` $\tau(q)$ satisfying $\sum_{e} \tau(q_e) = 0$ at every stationary point:
    - **LJ**: $\tau(q) = 2(q^{-6} - q^{-3})$, $\gamma(q) = \tau(q)/q = 2(q^{-7} - q^{-4})$.
    - **Morse($\rho$)**: $u(q) = e^{\rho(1-\sqrt{q})}$, $V_\rho(q) = u^2 - 2u$, $\tau(q) = \sqrt{q}(u^2 - u)$, $\gamma(q) = (u^2 - u)/\sqrt{q}$.
    - **Exact universal diagonal identity**: $\gamma_e q_e = \tau_e$ holds identically for BOTH LJ and Morse.
  - `radial_hessian_intervals(q: Interval)` returning outward-rounded `(a, lam_parallel, b)`:
    - **Morse($\rho$)**: $a(q) = \frac{2\rho(u-u^2)}{r}$, $\lambda_\parallel(q) = 2\rho^2(2u^2-u)$ (unique global min $-\rho^2/4$ at $u=1/4$), $b(q) = \frac{\lambda_\parallel - a}{q} = \frac{2\rho}{r^3}[(2\rho r+1)u^2 - (\rho r+1)u]$.
  - `linear_and_quadratic_envelopes(q_lo, q_hi)` producing exact `Fraction` LP/SDP support rows:
    - **LJ**: T6-A exact rational `supports`, `uw_envelope`, `curvature`, `gamma_curvature`.
    - **Morse($\rho$)**: Explicit LP/SDP variables `(u_e, w_e, tau_e)` with exact linear energy $\varepsilon_e = w_e - 2u_e$:
      - $u(q) = \exp(\rho(1 - q^{1/2}))$ has $u'(q) = -\frac{\rho}{2r} u < 0$ and $u''(q) = \frac{\rho(\rho r + 1)}{4 r^3} u > 0$ for **all** $q > 0, \rho > 0$ (strictly convex and strictly decreasing globally; verified numerically in WP-0) $\implies$ exact outward-padded tangents (lower) + secant (upper) from 160-bit `Interval.exp()`.
      - $w(u) = u^2$ strictly convex $\implies$ exact rational tangents & secant on $[u_{\text{lo}}(q_{\text{hi}}), u_{\text{hi}}(q_{\text{lo}})]$.
      - Direct quadratic + linear envelopes on $V_\rho(q)$, $\tau(q)$, and $\gamma(q)$ via `taylor_quadratic_bounds` (32 slices).

### 2.3 `core/schema.py` — Frozen Core Data & Certificate Contracts (WP-0 Freeze, P1-7)
Defines immutable dataclasses / JSON-serializable schemas consumed independently by WP-1A (`separation`, `census`, `relaxation_sdp`, `branch_and_bound`) and WP-1B (`localization`, `master_verify`):
- `InstanceSpec(d, n, potential_kind, rho, U, tau, r_min, diameter, is_stationary)`
- `BoxModelSpec` (variable layout, exact `Fraction` row representation `ExactRow(terms: dict[int, F], rhs: F, tag: str)`, PSD cone spec, stabilizer orbit & `order` chain representation, exact dyadic check `F(float(cut)) == cut`)
- `CertArchiveSpec` (streaming `.json.gz` node/leaf schema for both non-candidate exclusion trees and candidate localization trees, plus SHA-256 manifest schema)
- `ForceRowInterface` (`CurvedForceRows`, `distance_model`, `energy_model`, `gram_model` signatures).

### 2.4 `core/separation.py` — Generalized $r_{\min}$ & Diameter $D_N$ Prover
- Parameterized by `(d, N, PotentialSpec, U_N, L_{N-1}, L_{N-2}, L_{N-3})`.
- 4-tier $r_{\min}$ ladder (stops at first tier clearing $r_{\text{short}}(\tau)$):
  1. **Tier 1 (Tight Pure Energy `star_budget`, P2-3)**: $V(r_{\min}) \le (N-1) + U_N - L_{N-1} - 1$.
  2. **Tier 2 (LJ Virial + Titu/Cauchy)**: Used only for `LJSpec` (never for Morse).
  3. **Tier 3 (2D Normalized Triangle Axial-Force Interval B&B)**: Exact axial force balance $\gamma_M(q_{ij}) + \sum_{k \notin \{i,j\}} \gamma_M(q_{ik}) \frac{\langle x_j - x_i, x_k - x_i \rangle}{q_{ij}} = 0$ with $\sigma = 0$ (no dilation rescaling needed for Morse!) and 1024-grid `field` bound on background $L_{N-2}$.
  4. **Tier 4 (Backside-Repulsive `force_cases`)**: Activated only if Tier 3 fails to clear $r_{\text{short}}(\tau)$; uses $\sigma = 0$ for Morse and 2D/3D cap geometry.
- **Diameter $D_N$**: Exact 1024-grid `field` lower bound on $V(a)+V(b)$ for $a+b \ge D_N$: $E_N \ge L_{N-1} + V(D) + \frac{N-2}{2}\mathrm{field}(D)$ and $E_N \ge L_{N-2} + V(D) + (N-2)\mathrm{field}(D)$.

### 2.5 `core/census.py` — Bitmask-Safe Burnside Census & 2D/3D Geometric Filters
- Arbitrary-precision Python `int` / `uint64` masks (eliminates T6-A's `uint32` overflow at $N=9, m=36$).
- Exact Burnside orbit-stabilizer identity $\sum_G N! / |\mathrm{Aut}(G)| = \binom{\binom{N}{2}}{k}$.
- $k$-vertex incident-weak-edge deletion filter ($k = 1, 2, 3$) using proved $L_{N-k}$ bounds.
- **2D Strong-Graph Mode**: When $r_{\text{weak}}(\tau) < \sqrt{2}\, r_{\min}$, enumerate complements (strong graphs) enforcing $K_4$-free, planar ($|E_{\text{strong}}| \le 3N-6$), and kissing degree bound. Optimal $\tau$ and mode per $(d, N, \rho)$ are locked empirically by WP-0 `probe_feasibility.py`.

### 2.6 `core/relaxation_sdp.py` & `core/branch_and_bound.py` — General-$d$ SDP Engine & Clarabel-Free Replay
- **Explicit `is_stationary: bool`** everywhere; explicitly eliminate all three T6-A `n == 8` hardcodings (`sdp.py:29` `assert len(equality) == 2`, `problem.py:30` `2 if n == 8 else 1`, `model.py:99,103` `shift/virial = (n == 8)` — P2-5). Nonstationary subcluster tables strictly assert `not is_stationary` and acyclic topological replay ($L_k$ cites only $L_{<k}$).
- **Exact $d$-dimensional PSD & lifted moment rows (P0-1 resolved)**:
  - Traceless tensor Gram $K^{(d)}(W) \succeq 0$: denominator $M_d = \mathrm{lcm}(4, d)$ ($M_2 = 4$: `a*b - 2`; $M_3 = 12$: `3*a*b - 4`).
  - Centered Gram $G(s) = -\frac{1}{2}JSJ \succeq 0$ and Shor $\begin{pmatrix}1 & s^\top \\ s & W\end{pmatrix} \succeq 0$ (where $s_e = q_e = \|x_i - x_j\|^2$ and physically $W_{ef} = q_e q_f$).
  - **`distance_moment`** on any $k$-vertex clique $E'$ ($k \ge d + 1$):
    $$\frac{2(d+1)}{d k^2}\sum_{e,f \in E'} W_{ef} - \sum_{e \in E'} W_{ee} \le 0$$
    (for $d=2$: $\frac{3}{k^2}$; for $d=3$: $\frac{8}{3k^2}$; since physically $\sum_{e,f} W_{ef} = (\sum_e q_e)^2 = k^2 \mathrm{Tr}(G)^2$ and $\sum_e W_{ee} = k\sum G_{ii}^2 + \mathrm{Tr}(G)^2 + 2\mathrm{Tr}(G^2)$).
  - **`centered_distance_moment`** on any $k$-vertex clique $E'$ ($k \ge d + 1$), with $\mathrm{ov}(e,f) := |e \cap f| \in \{0, 1, 2\}$ (from $\delta_{v,e} = k[v \in e] - 1$, $(\delta^\top \delta)_{ef} = k^2\mathrm{ov}(e,f) - 3k$):
    $$\sum_{e,f \in E'} \frac{d\,k\,\mathrm{ov}(e,f) - 2(d - 1)}{d\,k^2}\, W_{ef} - \sum_{e \in E'} W_{ee} \le 0$$
    - **$d = 3$**: $\frac{3k\,\mathrm{ov}(e,f) - 4}{3k^2}$ (identically matches T6-A `model.py:217`).
    - **$d = 2$**: $\frac{k\,\mathrm{ov}(e,f) - 1}{k^2}$ (verified numerically to $10^{-14}$ on random configurations).
  - **Rank-$d$ spectral cuts**: trigger when $\lambda_{d+1}(G(s)) > 10^{-4}$ over $(d+1)$-dimensional compressions (`combinations(indices, d+1)`).
- **Symmetry, Order, & Zero-Clarabel Replay**:
  - Orbit averaging strictly on pointwise stabilizer of `order` inequalities; verified by `check_order` and `check_support` (exact dyadic cuts `F(float(cut)) == cut`).
  - Clarabel dual PSD eigendecomposition into 44-bit integer outer-product factors (`exact_psd_rows`); replay runs under `NoClarabel` `sys.meta_path` import blocker in pure `Fraction` + 160-bit integer arithmetic (`assert "clarabel" not in sys.modules`).
  - Resumable best-bound B&B with $K^{(d)}(ss^\top)$ split scoring, `OrderInfeasible` shortcut, streaming compact `.json.gz` tree store.

### 2.7 `core/localization.py` & `core/master_verify.py` — Single-Pass Localization & Audit Gate
- Single-pass v5-style localization tree (no v1..v5 overlays): `CurvedForceRows` (using $\gamma_e q_e = \tau_e$) + `gram_ball` + 160-bit `Krawczyk` + 32-slice Taylor-integral direction-mode Hessian rigidity ball + Procrustes gluing (`d=2`: `DIM=2N-3`, 3 anchors, $2\times 2$ LDL, 1 rotation; `d=3`: `DIM=3N-6`, 4 anchors, $3\times 3$ LDL, 3 rotations).
- Explicit `reference_orbits_ordered` count under $G \cap O(d)$ for every candidate minimizer ($C_{6v}$, $O_h$, $D_{5h}$, $D_{2d}$, $C_s$), with `strong_anchor_orders` breaking symmetry to `1` or tracking all exact labeled representatives.
- **`master_verify.py`** runs under `NoClarabel` with:
  - End-to-end Clarabel-free replay + SHA-256 manifest verification + peak RSS / `OMP_NUM_THREADS=1` hygiene,
  - `check_separation_identities` (exact force-balance identities & profile/background slack),
  - `check_row_family_soundness` (1,000+ physical configurations + orbit-averaged lifts **PLUS deterministic endpoint/corner audits on every certified box**, P2-4).

---

## 3. Lean 4.34.1 Formalization Suite (`attempts/Conjectures/MorseAnd2DLJ/Lean/`)

Compiled standalone into `attempts/Conjectures/MorseAnd2DLJ/Lean/.olean/` via `LEAN_PATH` + `CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2 scripts/build_queue.sh lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false` (zero `lakefile.toml` edits, P1-4) and verified via `scripts/verify_axioms.sh` (only `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero custom `axiom`):

1. **`GeneralSoundnessKernel.lean`**: Dimension-generalized `(d N : ℕ)` proof of $K^{(d)}(W) \succeq 0$, $G(s) \succeq 0$, rank-$d$ `distance_moment` & `centered_distance_moment`, LP/SDP dual & Farkas soundness, weak-edge count & $k$-vertex deletion bounds.
2. **`GeneralRigidityUniqueness.lean`**: Dimension-generalized `(d N : ℕ)` abstract pair energy `E`, matrix-symmetry `rigidSlice Y D := centered D ∧ (Dᵀ * Y)ᵀ = Dᵀ * Y`, `SlicedHessianCertificate` parameterized by an abstract finite spanning basis `basis : Fin m → Points d N` of `rigidSlice Y` (P1-5), orthogonal Procrustes alignment, 32-slice Taylor-integral coercivity, Gershgorin PD, and `CollisionFree`-restricted `GlobalMinimizer` & global uniqueness assembly (`hexclude` quantified strictly over collision-free stationary sublevel configurations).
3. **`LJ2DSeparationAndWitness.lean`**: Exact 2D $\mathrm{LJ}_3$ global optimality & uniqueness, rational witness upper bounds for 2D $\mathrm{LJ}_{4..8}$ (and exact centered regular hexagon for $\mathrm{LJ}_7$), 2D four-point diameter lemma (`plane_four_points_max_sqDist_ge_two_rmin_sq`: any 4 planar points with pairwise $q \ge r_{\min}^2$ have $\max q \ge 2 r_{\min}^2$), virial & axial force balance, and pure-energy $r_{\min}$ bounds.
4. **`MorseSeparationAndTransition.lean`**: Exact $M_4(\rho_0)$ ($T_d$) global optimality & uniqueness for all $\rho_0 > 0$, Morse virial identity $\sum r_{ij}(u_{ij}^2 - u_{ij}) = 0$, Morse axial force balance, `Real.exp_bound` Taylor-certified witness upper bounds for $M_6, M_7, M_8(3), M_8(6)$, Lean-proved non-isometry of $D_{2d}$ and $C_s$ witnesses via distance-shell invariant, and the **Formal Structural Phase Transition Theorem** stated cleanly as an implication from the two certified $M_8(3)$ and $M_8(6)$ uniqueness theorems (decoupling Lean proof development from $M_8(6)$ census completion, P1-6).

---

## 4. Resource, Hygiene & Verification Guardrails

- **Host CPU/RAM cap (P1-4)**: Total concurrent across orchestrator + all active children strictly $\le 12$ CPU threads, $\le 24$ GiB RAM, `0 GPU`, `0 Slurm`. Every Lean build uses `CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2` (at most 2 CPUs per build); every Python solver sets `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1` and caps `--workers` so total active threads across parallel WPs $\le 12$.
- **Blind cross-model review**: All Python verifiers and Lean 4 modules must pass independent cross-model code review by Claude with `acceptable` (0 P0/P1) before closure.

---

## 5. Parallel Write-Disjoint Work-Package Decomposition (P1-7 Resolved)

| Package | Exact Write Allowlist | Dependencies | Channel |
|---|---|---|---|
| **WP-0 (Prototype & Interface Freeze)** | `core/__init__.py`, `core/interval160.py`, `core/potentials.py`, `core/schema.py`, `recon/probe_feasibility.py` | None | Codex |
| **WP-2A (Lean General Kernel)** | `Lean/GeneralSoundnessKernel.lean` | None (parallel with WP-0!) | Codex |
| **WP-1A (Core Engine: Sep + Census + SDP + B&B)** | `core/separation.py`, `core/census.py`, `core/relaxation_sdp.py`, `core/branch_and_bound.py` | WP-0 (`core/schema.py` frozen) | Codex |
| **WP-1B (Core Localization + Master Verifier)** | `core/localization.py`, `core/master_verify.py` | WP-0 (`core/schema.py` frozen; parallel with WP-1A!) | Codex |
| **WP-2B (Lean General Rigidity)** | `Lean/GeneralRigidityUniqueness.lean` | WP-2A (parallel with WP-1A/1B!) | Codex |
| **WP-3A (Track 2A: 2D $\mathrm{LJ}_{4..7}$)** | `lj2d/run_lj2d_4_7.py`, `lj2d/verify_lj2d_4_7.py`, `lj2d/results_4_7/` | WP-1A, WP-1B | Codex |
| **WP-3B (Track 1A: 3D Morse $M_{5..7}$ at $\rho=3, 6$)** | `morse3d/run_morse_base.py`, `morse3d/verify_morse_base.py`, `morse3d/results_base/` | WP-1A, WP-1B (parallel with WP-3A!) | Codex |
| **WP-4A (Track 2B: 2D $\mathrm{LJ}_{8,9}$)** | `lj2d/run_lj2d_8_9.py`, `lj2d/verify_lj2d_8_9.py`, `lj2d/results_8_9/` | WP-3A + WP-0 census Go/No-Go | Codex |
| **WP-4B (Track 1B: 3D Morse $M_8(3)$ & $M_8(6)$)** | `morse3d/run_morse8.py`, `morse3d/verify_morse8.py`, `morse3d/results_m8/` | WP-3B (parallel with WP-4A!) | Codex |
| **WP-5 (Lean Target Theorems)** | `Lean/LJ2DSeparationAndWitness.lean`, `Lean/MorseSeparationAndTransition.lean` | WP-2B + certified constants from WP-3/4 | Codex |
| **WP-6 (Adversarial Blind Audit & Final Report)** | Independent cross-model code review (Claude) + `notes/W2_4_FINAL_REPORT.md` (Gemini/Claude writer) | WP-3, WP-4, WP-5 | Claude + Gemini/Claude |
