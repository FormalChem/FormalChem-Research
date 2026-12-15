# W4-6 Phase 0 深度探路报告：Coupled-Cluster（CCSD/CCD）非线性方程全局存在唯一性、奇异点分岔边界与 CC Degree 猜想

- **工作目录**：`Conjectures/CoupledCluster/`
- **环境**：纯 CPU（`<= 16` 线程，零 GPU/Slurm），`Python 3 -B` + 外部只读 `pylibs`（`sympy 1.14.0`, `scipy 1.15.3`, `numpy 2.2.6`, `mpmath 1.3.0`）；目标形式化工具链 `leanprover/lean4:v4.34.1` + `mathlib v4.34.1`
- **总体评级**：**`sharp_proof_path`**（强推进入 Stage 1 形式化，采用 **主线 Cut B + 精简副线 Cut A2** 组合）

---

## 1. 核心结论与 Go/No-Go 建议

| 切口 | 核心数学结论 | 2026 公开状态核查 | Lean 4 形式化可行性 | 建议 |
|---|---|---|---|---|
| **切口 A1：Conjecture 14（Cayley–FFLV 体积 = $\mathrm{Gr}(d,n)$ CC degree）** | 独立计算精确验证 $\operatorname{Vol}_{\mathrm{norm}}(C_{\mathrm{FFLV}}(d,n)) = 9, 27, 83, 263, 857$（$d=2,n=4..8$）及 $250, 2883$（$d=3,n=6,7$，误差 $<10^{-9}$）。 | E. Feigin（`arXiv:2403.10074`, 2024）经退化旗簇与偏序多胞形的环面退化（toric degeneration）证明了 $\operatorname{Vol}_{\mathrm{norm}}(C_{\mathrm{FFLV}}(d,n)) = \operatorname{CCdeg}(\mathrm{Gr}(d,n))$（Conjecture 14 Part 3）；而 Conjecture 14（`arXiv:2310.15474`, p. 12）的 Part 1（FFLV 环面退化的 Khovanskii 基提升证明路径）、Part 2（一般 $(d,n)$ 的无平方 Gröbner 基）及 $d\ge 3$ 闭式仍与 Feigin 的方法区分对待。 | 低（依赖表示论退化旗簇/Gröbner 理论，Mathlib 4 缺口大） | **No-Go**（避免重复攻已解命题或硬撞 Gröbner 墙） |
| **切口 A2：单外推行列式 Schur 补预解式约化 + $r$-二次完全交 CCD 闭式** | 1) 证明**单外推行列式闭式定理** $\operatorname{CCdeg} = km + 1$，统一导出 `CCS(2,4)=9`, `CCSD(3,6)=55`, `CCD(4,8)=73`, `CCSDT(4,8)=273` 及新族 $\operatorname{CCdeg}(d,2d,\{1..d-1\}) = d(\binom{2d}{d}-2)+1$（在 $\mathbb{F}_{2^{31}-1}$ 上 15.5s 零误差证毕）；<br>2) 经 Fulton Segre 类推导出 **$r$-二次完全交闭式** $(m-r+2)2^r-1$，给出 $d=4$ 在 **$n=12\to 13$ 破缺的 3 行线性子空间障碍证明**（$\dim L_0 = 107 > 89$），并首次发现 **$d=5$ CCD 在 $n=10$ 仍为光滑完全交（预测 $2{,}583{,}691{,}263$）、但在 $n=11$ 提前破缺（精确余秩 5 断崖）**。 | $d=4, n\le 9$ 完全交已由 Faulstich–Galgano–Neuhaus–Portakal（`arXiv:2602.16580v2`, p. 10, 2026）证明，而全体 $n\le 12$ 的完全交性质为 FGNP v2 的猜想（**Conjecture 2.8**）；**$d=4, n\ge 13$ 与 $d\ge 5$ CCD 仍公开**；单外推预解式初等证明可直接形式化。 | **A2（单外推预解式 + 线性截断）极高**（纯线性代数/一元多项式）；A3（Fulton Segre 类）低。 | **Go（作为 Stage 1 副线定理模块）** |
| **切口 B：强关联键断裂 CCSD 鞍结分岔精确判别式 + 预处理四次 Kantorovich 存在唯一与无伪解环形判据** | 1) 提出并证明**定理 B1（任意维实/复空间全四次链接 CCSD 预处理 Kantorovich 优函数与无伪解环定理）**：5 行积分证明排除整个开环 $B_{r_{\max}}(0)\setminus\{t^*\}$ 内一切实/复伪解；临界耦合严格优于经典 Rohwedder–Schneider 单调性 **$2\times$**（全四次 26 变量斜梯形 $\mathrm{H}_4$ CCSD 实测 **$1.92\times$**），无伪解半径宽达 **$4\times$**；<br>2) 给出 $\mathrm{H}_2$ 与 2-pair 4e（$\mathrm{H}_4/\mathrm{BeH}_2$）**精确代数鞍结分岔判别式** $\mathcal{D}_{\mathrm{sym}} = (\Delta+c)^2 - 4v(u-2v)$，并证明 **定理 B1 在对称鞍结分岔点上零松弛紧致**（$2M_2\beta_0 = 1 \iff \mathcal{D}_{\mathrm{sym}}=0$）；<br>3) 在真实 ab initio STO-3G 矩形/线性/斜梯形 $\mathrm{H}_4$ 上验证：Rohwedder–Schneider 全程失效区间内，定理 B1 仍严格认证物理根并排除伪解。 | **当前文献空白**：Rohwedder (2013) / Faulstich–Laestadius (2019) / Csirik–Laestadius (2023) 均基于局部强单调性或拓扑度，**缺乏面向一般四次链接 CCSD 的紧致半全局无伪解环形排除定理及 Lean 4 形式化**。 | **极高（100% 依赖 Mathlib v4.34.1 现成 Banach 压缩 + 凸集微积分 + 矩阵/多项式库，零 `sorry` 风险）** | **强力 Go（Stage 1 核心主线）** |

---

## 2. 2026 文献基线：已解 vs 未解总表

| 问题 / 猜想 | 文献来源 | 2026 核定状态 | 关键结果 / 缺口 |
|---|---|---|---|
| **CCS ($\sigma=\{1\}$) on $\mathrm{Gr}(2, n)$ 闭式** | Borovik–Sturmfels–Sverrisdóttir (`arXiv:2310.15474`, JSC 2025) | **已解** | $\operatorname{CCdeg}_{\mathrm{CCS}}(2, n) = 2C_{n-1}-1$（$9, 27, 83, 263, 857, 2859$）。 |
| **Conjecture 14 Parts 1 & 3（FFLV Khovanskii 基提升 vs $C_{\mathrm{FFLV}}$ 归一体积 = CC degree）** | 提出：Borovik–Sturmfels–Sverrisdóttir (`arXiv:2310.15474`, p. 12)；环面退化与体积等式：E. Feigin (`arXiv:2403.10074`, 2024) | **Part 3 已解；Part 1 与 Feigin 方法不同** | Feigin 通过退化旗簇表示与偏序多胞形给出环面退化（toric degeneration）并证明 Part 3（$\operatorname{Vol}_{\mathrm{norm}}(C_{\mathrm{FFLV}}) = \operatorname{CCdeg}(\mathrm{Gr}(d,n))$）；这不同于 `arXiv:2310.15474` p. 12 Conjecture 14 Part 1 所提的 Khovanskii 基提升证明路径。 |
| **Conjecture 14 Part 2（一般 $(d,n)$ 图理想 $G(d,n)$ 存在无平方 Gröbner 基）** | Borovik–Sturmfels–Sverrisdóttir (`arXiv:2310.15474`) | **未解（局部验至 $(3,9),(4,9)$）** | 仅在 $d=2$ 全面证毕，高维仍悬。 |
| **$d\ge 3$ 一般 CCS 闭式** | Faulstich–Sturmfels–Sverrisdóttir (`arXiv:2308.05258`, FoCM 2025) | **未解** | 仅知数值（如 $(3,6)=250$），无一般闭式。 |
| **CCD ($\sigma=\{2\}$), $d=4, n\le 12$ 截断簇结构** | Faulstich–Galgano–Neuhaus–Portakal (`arXiv:2602.16580v2`, p. 10, 2026) | **$n\le 9$ 已证；$n\le 12$ 为 FGNP v2 猜想（Conjecture 2.8）** | FGNP v2 证明 $n\le 9$ 时 $V_{\mathrm{CCD}}(4,n)$ 为完全交，给出 $n=10$ 数值 CCdeg 与至 $n=12$ 的满秩 Jacobian 抽样，将全体 $n\le 12$ 的完全交性质列为 **Conjecture 2.8（`arXiv:2602.16580v2`, p. 10）**（并由 Prop. 2.7 排除 $n\ge 13$）；对应 CCdeg 含 $(4,8)=73, (4,9)=1823, (4,10)=2523135$。 |
| **CCD ($\sigma=\{2\}$), $d=4, n\ge 13$ 及 $d\ge 5$ 完整闭式 / 破缺机制** | — | **未解（本报告给出新进展）** | 本报告给出 $n=12\to 13$ 的初等线性障碍证法，以及 $d=5$ 在 $n=10$ 完全交与 $n=11$ 余秩 5 破缺的新实测发现。 |
| **CCSD ($\sigma=\{1,2\}$) 一般闭式** | `arXiv:2308.05258` (p. 12) | **未解** | `arXiv:2308.05258` p. 12 原表中已知局部值为 $\mathrm{CCSD}(3,6)=55$、$(3,7)=1195$，而 $\mathrm{CCSD}(4,8)$（$\sigma=\{1,2\}$）在原表中标为未知（`465915` 对应的是 $(4,8)$ 的 $\sigma=\{1,3\}$ 截断）；本报告给出单外推族 $(d, 2d, \{1..d-1\})$ 闭式统一覆盖 $(3,6)=55$。 |
| **自旋适配（$SU(2)$）CC 截断簇** | Faulstich–Sverrisdóttir (2026) | **活跃前沿** | 将截断簇推广到单重态子空间。 |
| **CC 方程存在唯一性（局部单调性 / 拓扑度）** | Schneider (2009), Rohwedder (2013), Faulstich–Laestadius et al. (2019), Csirik–Laestadius (ESAIM:M2AN 2023) | **部分已解（保守局部界）** | 依赖 Zarantonello 局部强单调性或拓扑度，存在常数松弛（至少 2× 损失），**缺乏紧致半全局无伪解环形判据与精确鞍结临界阈值对齐**。 |
| **强关联 CCSD 实解消失分岔与复根结构** | Piecuch–Kowalski, Marie–Kossoski–Loos (JCP 2021) | **现象已知，缺统一紧致代数判据** | 数值观察到 $\mathrm{H}_4/\mathrm{BeH}_2$ 实根碰撞转复共轭及伪根跳跃；本报告给出精确闭式判别式与紧致 Kantorovich 判据对齐。 |

---

## 3. 切口 A 实测与符号/代数成果

### 3.1 独立复算基准与 Cayley–FFLV 多胞形归一体积验证

脚本 [`cutA_cfflv_and_homotopy.py`](scripts/cutA_cfflv_and_homotopy.py) 与 [`cutA_resolvent_exact.py`](scripts/cutA_resolvent_exact.py) 独立复现了全部 2026 基准值：

1. **Cayley–FFLV 多胞形 $C_{\mathrm{FFLV}}(d,n) = \mathrm{Cayley}(\mathrm{FFLV}(d,n), \Delta_{d(n-d)})$ 精确归一体积**（反链顶点精确构造 + `ConvexHull`）：

| Grassmannian | $\dim C_{\mathrm{FFLV}}$ | 顶点数 | 实测归一体积 | 文献基准 | 浮点偏差 | 耗时 |
|---|---:|---:|---:|---:|---:|---:|
| $\mathrm{Gr}(2,4)$ | 5 | 11 | **9** | $9 = 2C_3-1$ | `0.00e+00` | 0.02s |
| $\mathrm{Gr}(2,5)$ | 7 | 17 | **27** | $27 = 2C_4-1$ | `3.55e-14` | 0.02s |
| $\mathrm{Gr}(2,6)$ | 9 | 24 | **83** | $83 = 2C_5-1$ | `5.97e-13` | 0.06s |
| $\mathrm{Gr}(2,7)$ | 11 | 32 | **263** | $263 = 2C_6-1$ | `4.32e-12` | 0.06s |
| $\mathrm{Gr}(2,8)$ | 13 | 41 | **857** | $857 = 2C_7-1$ | `4.81e-11` | 0.47s |
| $\mathrm{Gr}(3,6)$ | 10 | 30 | **250** | 250 | `7.96e-13` | 0.36s |
| $\mathrm{Gr}(3,7)$ | 13 | 48 | **2,883** | 2,883 | `3.33e-10` | 2.72s |

2. **独立求解 CC 方程复根数（单值群同伦认证 + $\mathbb{F}_{2^{31}-1}$ 精确预解式）**：

| 模型 $(d, n, \sigma)$ | 变量数 $m$ | 认证方法 | 实测 $\operatorname{CCdeg}$ | 文献基准 | 精度 / 证书 | 耗时 |
|---|---:|---|---:|---:|---|---:|
| CCS $(2,4,\{1\})$ | 4 | $\mathbb{F}_p$ 预解式 + 复同伦 | **9** | 9 | `deg=9, gcd(F,F')=0`; 同伦残差 `6.7e-14` | 0.04s |
| CCS $(2,5,\{1\})$ | 6 | 复同伦认证 | **27** | 27 | `max_res=6.9e-14`, `min_sep=0.783` | 46.3s |
| CCS $(2,6,\{1\})$ | 8 | 复同伦认证 | **83** | 83 | `max_res=7.9e-12`, `min_sep=1.43` | 161.8s |
| CCD $(3,6,\{2\})$ | 9 | 线性定理 + 复同伦 | **10** | 10 | 严格线性特征值; 同伦残差 `1.2e-14` | 0.00s |
| CCSD $(3,6,\{1,2\})$ | 18 | **$\mathbb{F}_p$ 一元预解式** | **55** | 55 | `deg(F)=55`, `gcd(F,F')=gcd(F,D)=gcd(F,P)=0` | **0.26s** |
| CCD $(4,8,\{2\})$ | 36 | **$\mathbb{F}_p$ 一元预解式** | **73** | 73 | `deg(F)=73`, `gcd(F,F')=gcd(F,D)=gcd(F,P)=0` | **1.04s** |
| CCSDT $(4,8,\{1,2,3\})$ | 68 | **$\mathbb{F}_p$ 一元预解式** | **273** | 273（新闭式族） | `deg(F)=273`, `gcd(F,F')=0`（Bézout $5^{68}\approx 3.4\times 10^{47}$） | **14.05s** |
| CCD $(4,9,\{2\})$ | 60 | 6 变量预解式向量化同伦（`partial`） | **$\ge 1{,}548$**（12 轮单值群） | 1,823（定理 A3 精确值） | 12 轮路径存活率 98.0%，每根已抛光至残差 $<10^{-10}$；配合 `rank_Z=5/5` 完备认证 | 185.2s（主动止停） |

### 3.2 新发现与精确代数定理（切口 A）

- **定理 A1（线性截断闭式）**：当 $2\min(\sigma) > \min(d, n-d)$ 时，$T^2|\Phi_0\rangle = 0$，截断簇退化为线性子空间 $\mathbb{P}^m$，故对一般 $H$ 有：
  $$\operatorname{CCdeg}(d, n, \sigma) = 1 + \sum_{k\in\sigma}\binom{d}{k}\binom{n-d}{k}.$$
  特例：所有 $d\in\{2,3\}$（或空穴数 $n-d\in\{2,3\}$）的 CCD 满足 $\operatorname{CCdeg}_{\mathrm{CCD}}(3, n) = 1 + 3\binom{n-3}{2}$（$n=5,6,7 \mapsto 4, 10, 19$）。

- **定理 A2（单外推行列式 Schur 补一元预解式约化定理）**：设截断 $\sigma$ 的指数态 $|\Psi\rangle = e^T|\Phi_0\rangle$ 落在 $1 + m + 1$ 维子空间中（仅含 1 个外推行列式 $|\Phi_{\mathrm{ext}}\rangle$，其 CI 坐标为关于 $m$ 个投影坐标 $c_\sigma$ 的 $k$ 次多项式 $\Phi(c_\sigma)$）。消去 $c_\sigma = -(A - EI_m)^{-1}(g + by) = u(E) + y\,v(E)$ 并由能量方程线性解出 $y = N(E)/D(E)$（$\deg N = m+1, \deg D = m$）。因 $(A-EI)^{-1}$ 在每个特征值处的留数为秩 1 矩阵，特征多项式 $P(E) = \det(A-EI)$ 恒等整除 $D(E)u(E) + N(E)v(E)$，定义 $m$ 次多项式向量 $W(E) = (D u + N v)/P$，则原 $m$ 元高次 CC 方程组**无损等价于单个一元多项式方程**：
  $$F(E) := N(E) D(E)^{k-1} - \sum_{s=1}^{k} D(E)^{k-s}\Phi_s(W(E)) = 0, \qquad \deg F = k m + 1.$$
  - 推论 1（满阶减一族）：对 $\sigma = \{1,\dots,d-1\}, n=2d$，有 $m = \binom{2d}{d}-2, k=d$，得精确闭式
    $$\operatorname{CCdeg}(d, 2d, \{1,\dots,d-1\}) = d\left(\binom{2d}{d}-2\right) + 1 \quad (d=2,3,4,5 \mapsto 9, 55, 273, 1251).$$
  - 推论 2（$d=4, n=8$ CCD）：$m=36, k=2 \implies \operatorname{CCdeg}_{\mathrm{CCD}}(4,8) = 2(36)+1 = 73$。
  - [`cutA_resolvent_exact.py`](scripts/cutA_resolvent_exact.py) 在 15.5s 内于 $\mathbb{F}_{2^{31}-1}$ 上精确验证 `CCS(2,4)=9`, `CCD(3,6)=10`, `CCSD(3,6)=55`, `CCD(4,8)=73`, `CCSDT(4,8)=273` 全部无重根且无 $D(E)=0$ 或 $P(E)=0$ 伪根。

- **定理 A3（$r$-二次完全交 CC Degree 闭式与 $d=4, 5$ 相变边界）**：对任意 $r$ 个齐次二次型 $q_1,\dots,q_r$ 构成的映射 $t \mapsto (1:t:q_1(t):\dots:q_r(t)) \in \mathbb{P}^{m+r}$，若基轨 $Z = V(x_0, q_1,\dots,q_r) \subset \mathbb{P}^m$ 为纯余维 $r+1$ 的概型完全交（$r \le m$），其总 Segre 类 $s(Z,\mathbb{P}^m) = \frac{2^r H^{r+1}}{(1+H)(1+2H)^r}$ 经 Fulton 残余相交公式给出图多重次数 $\delta_k = 2^{\min(k,r)}$，求和即得：
  $$\operatorname{CCdeg}(m, r) = \sum_{k=0}^{m}\delta_k = \begin{cases} (m - r + 2)\,2^r - 1 & (r \le m), \\ 2^{m+1} - 1 & (r \ge m). \end{cases}$$
  - 在 [`ccd_resolvent.py`](scripts/ccd_resolvent.py) 中，对一般 $(m,r)$ 模型用 $\mathbb{F}_p$ Gröbner 基精确复算了 $r\in\{0,1,2,3\}, m\in\{1..4\}$ 共 13 个样本，**100% 与公式吻合**（如 $(m=2,r=2)\mapsto 7$, $(3,2)\mapsto 11$, $(4,2)\mapsto 15$, $(1,3)\mapsto 3$）。
  - **独立证明 $d=4$ CCD 在 $n=12\to 13$ 破缺的初等障碍**：固定空穴 0 的线性子空间 $L_0 = \{t_{ij}^{ab}=0 : 0\notin\{i,j\}\} \subset Z$ 维数为 $\frac{m}{2}-1$；其超过完全交期望维数 $m-1-r$ 当且仅当 $r > m/2 \iff \binom{n-4}{4} > 3\binom{n-4}{2} \iff (n-6)(n-7) > 36 \iff n \ge 13$！
  - **$d=5$ CCD 新发现**（[`cutA_ccd_4e_5e.py`](scripts/cutA_ccd_4e_5e.py) 多随机种子 Jacobian 秩审计）：

| $(d, n)$ | $m$（双激发） | $r$（四激发） | $\dim L_0$ vs $\exp\dim Z$ | `rank_gen` | `rank_Z`（3 种子一致） | 完全交状态 | 闭式 / 预测值 |
|---|---:|---:|---|---:|---:|---|---|
| $(4, 8)$ | 36 | 1 | 17 vs 34 | 1/1 | **1/1** | 完全交 | **73** |
| $(4, 9)$ | 60 | 5 | 29 vs 54 | 5/5 | **5/5** | 完全交 | **1,823** |
| $(4, 10)$ | 90 | 15 | 44 vs 74 | 15/15 | **15/15** | 完全交 | **2,523,135** |
| $(4, 11)$ | 126 | 35 | 62 vs 90 | 35/35 | **35/35** | 完全交 | **3,195,455,668,223** |
| $(4, 12)$ | 168 | 70 | 83 vs 97 | 70/70 | **70/70** | 完全交边界 | $100\cdot 2^{70}-1$ |
| $(4, 13)$ | 216 | 126 | **107 > 89** | 126/126 | **110/126** | **破缺（$L_0$ 超维）** | 公开问题 |
| $(5, 9)$ | 60 | 5 | 23 vs 54 | 5/5 | **5/5** | 完全交（空穴对偶） | **1,823** |
| **$(5, 10)$** | 100 | 25 | 39 vs 74 | 25/25 | **25/25**（$\sigma_{\min}\ge 0.235$） | **光滑完全交（新）** | **2,583,691,263（新预测）** |
| **$(5, 11)$** | 150 | 75 | 59 vs 74（$L_0$ 未阻塞） | 75/75 | **70/75**（$\sigma_{70}/\sigma_{71}\sim 10^{12}$） | **提前破缺（余秩 5 断崖，新）** | 公开问题 |

---

## 4. 切口 B 实测与符号/理论成果：强关联键断裂 CCSD 分岔与无伪解严格判据

### 4.1 精确代数鞍结分岔判别式（$\mathrm{H}_2$、$\mathrm{H}_4$、$\mathrm{BeH}_2$）

在 [`cutB_bifurcation_and_uniqueness.py`](scripts/cutB_bifurcation_and_uniqueness.py) 中，经 SymPy 精确推导得到：

1. **最小基 $\mathrm{H}_2$（2e4o, $D_{\infty h}$ 单重态 CCSD = CCD = FCI）**：
   $$K t^2 - 2\Delta t - K = 0, \qquad \mathcal{D}_{\mathrm{H}_2} = 4(\Delta^2 + K^2) > 0\ \text{恒成立}.$$
   物理基态根 $t_- \in (-1, 0)$ 与激发根 $t_+ \in (1, \infty)$ 在整个解离曲线 $\Delta \to 0^+$ 上永不发生鞍结分岔。
2. **2-Pair 4 电子模型（覆盖对称 $\mathrm{H}_4$ pCCD 与 $\mathrm{BeH}_2$ $C_{2v}$ 插入活性空间）**：
   由 Slater–Condon 规则，任意二体电子哈密顿量满足 $H_{0,12} = 0$，使双对 CCD 方程从三次降至二次（结式 $\operatorname{Res}_y(f_1, f_2)$ 精确为 **4 次**，较一般非二体矩阵的 5 次降 1 次）：
   $$f_1 = v_1 + \Delta_1 x + c y + (u_1 - v_2)xy - v_1 x^2 = 0, \qquad f_2 = v_2 + c x + \Delta_2 y + (u_2 - v_1)xy - v_2 y^2 = 0.$$
   在对称极限（$\Delta_1=\Delta_2=\Delta, v_1=v_2=v, u_1=u_2=u$）下，4 次结式**精确因式分解为两个二次分支**：
   - **对称支（$x = y$）**：$(u - 2v)x^2 + (\Delta + c)x + v = 0$，精确鞍结判别式
     $$\mathcal{D}_{\mathrm{sym}} = (\Delta + c)^2 - 4v(u - 2v).$$
     - **尺寸一致性验证**：两无相互作用 $\mathrm{H}_2$ 二聚体满足 $u = v \implies \mathcal{D}_{\mathrm{sym}} = (\Delta+c)^2 + 4v^2 > 0$，永无复根；
     - **强关联实解消失临界阈值**：一旦对间关联使 $u > 2v$，当轨道能隙收缩至 $|\Delta + c| < 2\sqrt{v(u - 2v)}$ 时，物理基态实根与邻近伪实根在 $x_c = -\frac{\Delta+c}{2(u-2v)}$ 处精确碰撞（符号验算 $\det J(x_c, x_c) \equiv 0$）并跃迁为共轭复解对！
   - **非对称支（$x + y = (\Delta-c)/v$）**：精确判别式 $\mathcal{D}_{\mathrm{asym}} = u\big(u(\Delta-c)^2 + 4vc(\Delta-c) + 4v^3\big)$。
   - **$\mathrm{BeH}_2$ $C_{2v}$ 避免交叉模型（$c=0, \Delta_1\to 0$）**：SymPy 给出关于 $\Delta_1$ 的 6 次精确判别多项式，示例参数（$\Delta_2=1, v_1=0.15, v_2=0.10, u_1=0.80, u_2=0.20$）给出精确分岔阈值 $\Delta_{1,\mathrm{crit}} \in \{-7.4129, -6.7260, -3.6855, -2.2995\}$。

### 4.2 定理 B1：一般四次链接 CCSD 预处理 Kantorovich 存在唯一与无伪解环形判据

设 $(V, \|\cdot\|)$ 为任意有限维实或复赋范空间，$f(t) = b + At + Q_2(t) + Q_3(t) + Q_4(t)$ 为四次链接 CCSD 残差映射，其中 $A = Df(0)$ 可逆。记 $\beta_0 := \|A^{-1}b\|$，并设非负界 $M_2, M_3, M_4$（不全为零）满足 $\|D(A^{-1}Q_k)(t)\| \le \frac{M_k}{(k-1)!}\|t\|^{k-1}$。定义标量优函数：
$$\psi(r) := \beta_0 + \frac{M_2}{2}r^2 + \frac{M_3}{6}r^3 + \frac{M_4}{24}r^4, \qquad \phi(r) := \psi(r) - r.$$
设 $r_* > 0$ 为 $\phi'(r_*) = 0$ 的唯一正根。**若 $\phi(r_*) < 0$**，则 $\phi$ 有唯一一对正根 $0 \le r_{\min} < r_* < r_{\max}$，且：
1. **半全局存在唯一性与非奇异性**：$f(t) = 0$ 在闭球 $\overline{B_{r_{\min}}(0)}$ 内存在**唯一解** $t^*$；以 $t^{(0)}=0$ 启动的预处理 Picard / Newton 迭代单调收敛且 $\|t^{(k)}-t^*\| \le r_{\min}-r^{(k)}$；雅可比严格非奇异，距鞍结奇异面有显式下界 $\|Df(t^*)^{-1}A\| \le (-\phi'(r_{\min}))^{-1}$；
2. **全复空间无伪解环形区域（5 行严格证明）**：任意其他实或复解 $t' \neq t^*$ 必满足
   $$\|t' - t^*\| = \left\|\int_0^1 DG(t^* + s(t'-t^*))(t'-t^*)\,ds\right\| \le \|t'-t^*\|\frac{\psi(\|t'\|)-\psi(r_{\min})}{\|t'\|-r_{\min}} \implies \phi(\|t'\|) \ge 0 \implies \|t'\| \ge r_{\max}.$$
   故整个开环 $\{t \in \mathbb{C}^N : r_{\min} < \|t\| < r_{\max}\}$ **严格零伪解**！
3. **相对经典 Rohwedder–Schneider 单调性的严格定量优势**：
   - 在二次截断（CCD / pCCD，$M_3=M_4=0$）下，Rohwedder–Schneider 要求 $\beta_0 < \frac{1}{4M_2}$ 且唯一球半径 $R_{\mathrm{RS}} \le \frac{1}{2M_2}$；定理 B1 给出 $\beta_0 < \frac{1}{2M_2}$（**严格 $2\times$ 提升**）及无伪解半径 $r_{\max} = \frac{1+\sqrt{1-2M_2\beta_0}}{M_2} \to \frac{2}{M_2}$（**宽达 $4\times$**）；
   - **零松弛紧致性**：在 4.1 节对称 2-pair 鞍结模型中，$2M_2\beta_0 = 1 \iff (\Delta+c)^2 = 4v(u-2v) \iff \mathcal{D}_{\mathrm{sym}}=0$，且在 $\Delta \ge \Delta_{\mathrm{crit}}$ 上精确达到 $r_{\min} = |x_{\mathrm{phys}}|$、$r_{\max} = |x_{\mathrm{spur}}|$，直至在 $\Delta_{\mathrm{crit}} = 0.565685$ 处 $r_{\min}$ 与 $r_{\max}$ 对撞于 $0.707107$（精确同步于实解消失转复共轭对！见 [`cutB_stretched_h4_and_beh2.py`](scripts/cutB_stretched_h4_and_beh2.py) Table 3）。

### 4.3 真实 ab initio STO-3G $\mathrm{H}_4$ 实测对照

1. **STO-3G 矩形 $\mathrm{H}_4$（$D_{2h} \to D_{4h}$，$R_1=2.0\ a_0$，单激发对称禁阻故 CCSD = CCD，使用严格矩阵谱范数界 $M_2 = \|T_{\mathrm{bilin}}\|_2$）**（[`cutB_stretched_h4_and_beh2.py`](scripts/cutB_stretched_h4_and_beh2.py)）：

| $R_2\ (a_0)$ | HOMO–LUMO 隙 (Ha) | 物理根 $\|t^*\|$ | Rohwedder–Schneider ($4M_2\beta_0 < 1$) | **定理 B1 ($2M_2\beta_0 < 1$)** | 认证球 $r_{\min}$ | 无伪解外径 $r_{\max}$ | 最近实/复伪根 $\|t_{\mathrm{spur}}\|$ | 实/复根总数 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5.00 | 0.850 | 0.2782 | 1.0603 (FAIL) | **0.5301 (PASS)** | 0.343 | 1.841 | 5.9550 | 4 / 2 |
| 4.00 | 0.793 | 0.2820 | 1.0990 (FAIL) | **0.5495 (PASS)** | 0.352 | 1.789 | 6.1078 | 2 / 4 |
| 3.50 | 0.742 | 0.2880 | 1.1784 (FAIL) | **0.5892 (PASS)** | 0.368 | 1.681 | 6.4636 | 3 / 4 |
| 3.00 | 0.665 | 0.3031 | 1.5006 (FAIL) | **0.7503 (PASS)** | 0.430 | 1.289 | 7.4515 | 2 / 4 |
| 2.80 | 0.626 | 0.3159 | 1.8676 (FAIL) | **0.9338 (PASS)** | 0.544 | 0.921 | 7.5547 | 2 / 6 |
| 2.10 | 0.430 | 0.7027 | 2003.8 (FAIL) | 1001.9 (FAIL) | — | — | 5.8709 | 2 / 4 |

> 注：在 $R_2 \approx 2.10\ a_0$ 附近，$A - H_{00}I$ 出现零特征值穿零，标准 $t=0$ Newton 迭代直接跳向伪根（$E_{\mathrm{CCSD}} = -1.7798$ Ha vs $E_{\mathrm{FCI}} = -1.9548$ Ha，$\|t\|=4.2515$），而精确预解式追踪仍找回物理根 $\|t^*\|=0.7027$。

2. **STO-3G 非对称斜梯形 $\mathrm{H}_4$（全 26 变量四次链接 CCSD：$8$ 单激发 + $18$ 双激发，$T_1 \neq 0$，$M_2, M_3, M_4$ 均非零）**（[`cutB_quartic_ccsd_test.py`](scripts/cutB_quartic_ccsd_test.py)）：

| 梯形高 $H_y\ (a_0)$ | $\|T_1\|$ | $\|t^*\|$ | $M_2$ | $M_3$ | $M_4$ | $\beta_0 / \beta_{\mathrm{RS}}$ | **$\beta_0 / \beta_{\mathrm{Kant}}$** | $r_{\min}$ | $r_{\max}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **3.50** | 0.0020 | **0.2049** | 1.73 | 2.41 | 1.95 | 1.7083 (FAIL) | **0.8922 (PASS)** | **0.298** | **0.561** |
| 2.80 | 0.0063 | 0.2149 | 2.07 | 2.89 | 2.22 | 2.1086 (FAIL) | 1.0955 (FAIL) | — | — |
| 1.70 | 0.2569 | 0.4824 | 26.82 | 36.10 | 21.44 | 115.19 (FAIL) | 57.83 (FAIL) | — | — |

3. **4-格点二聚 Hubbard-$\mathrm{H}_4$ 环与线性 $\mathrm{H}_4$ 解离**：精确预解式完整追踪了实根随关联强度 $U$ / 键长 $R$ 增大发生鞍结碰撞并转为共轭复根对的谱演化（4-格点 Hubbard $\delta=0.25$：$U=1.0$ 时 4 实 12 复，$U=2.0$ 时两实根湮灭转为 $-1.264\pm 0.165i$；线性 STO-3G $\mathrm{H}_4$ 在 $R=1.5\to 2.0\ a_0$ 间 5 实降为 2 实并产生 $-1.452\pm 0.050i$ 复共轭分支）。

---

## 5. Stage 1 Lean 4 形式化行动方案（推荐路径：`sharp_proof_path`）

目标工具链：`leanprover/lean4:v4.34.1` + `mathlib v4.34.1`。建议将 Stage 1 拆分为 4 个零外部依赖、高学术冲击力的纯 Lean 4 模块（全部严格落于 `Conjectures/` 命名空间，不改动现有库）：

1. **`CCMajorant.lean`（核心：任意维四次链接 CCSD 半全局存在唯一与无伪解环形定理）**
   - 形式化抽象四次多项式映射 $f(t) = b + At + Q_2(t) + Q_3(t) + Q_4(t)$ 在有限维 Banach 空间（实/复统一于 `[NontriviallyNormedField 𝕜] [CompleteSpace V]`）上的预处理压缩映射 $G(t) = -A^{-1}(b + Q(t))$；
   - 使用 Mathlib 现成 `ContractingWith.exists_fixedPoint` 证 $\overline{B_{r_{\min}}(0)}$ 内存在唯一解与显式误差界，用 `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` / `intervalIntegral` 5 行证毕开环 $B_{r_{\max}}(0)\setminus\{t^*\}$ 零伪解；
   - 形式化证明对二次截断（CCD/pCCD）严格优于 Rohwedder–Schneider 局部单调性界 $2\times$（临界耦合）与 $4\times$（无伪解半径），且在非奇异下界 $\|Df(t^*)^{-1}A\| \le (-\phi'(r_{\min}))^{-1}$ 处远离鞍结奇异面。
2. **`CCFoldBifurcation.lean`（精确代数鞍结分岔判别式与紧致性定理）**
   - 形式化最小基 $\mathrm{H}_2$（无鞍结：$\mathcal{D}_{\mathrm{H}_2} = 4(\Delta^2+K^2) > 0$）与 2-Pair 4 电子模型（$\mathrm{H}_4/\mathrm{BeH}_2$，二体 $H_{0,12}=0$）；
   - 形式化证明对称支鞍结判别式 $\mathcal{D}_{\mathrm{sym}} = (\Delta+c)^2 - 4v(u-2v)$、$u=v$ 尺寸一致性无复根定理、$\mathcal{D}_{\mathrm{sym}}=0$ 时 $\det J = 0$、$\mathcal{D}_{\mathrm{sym}}<0$ 时实根消失转共轭复根对；
   - 形式化证明**紧致性定理**：在对称支上 $2M_2\beta_0 = 1 \iff \mathcal{D}_{\mathrm{sym}}=0$ 且 $r_{\min}=|x_{\mathrm{phys}}|, r_{\max}=|x_{\mathrm{spur}}|$。
3. **`CCResolventDegree.lean`（切口 A 副线：单外推行列式 Schur 补预解式约化与线性截断定理）**
   - 形式化证明线性截断（$T^2|\Phi_0\rangle = 0$）的 CC 方程等价于 $(m+1)$ 维特征值问题（$\operatorname{CCdeg} \le m+1$，一般取等）；
   - 形式化证明单外推行列式体系的**秩-1 留数整除引理**（$P(E) \mid (D(E)u(E) + N(E)v(E))$）及无损一元次数上界 $\deg F = km + 1$（覆盖 `CCS(2,4)=9`, `CCSD(3,6)=55`, `CCD(4,8)=73`, `CCSDT(4,8)=273`）。
4. **`CCModelInstances.lean`（具体有理系数算例认证）**
   - 用 `norm_num` / 有理矩阵认证将 STO-3G $\mathrm{H}_4$（$R_2 = 3.0\ a_0$ 矩形 CCD 与 $H_y = 3.5\ a_0$ 斜梯形全四次 CCSD）的有理化系数矩阵代入 `CCMajorant.lean`，在 Lean 4 内机检出：Rohwedder–Schneider 失效而预处理 Kantorovich 判据成立并给出严格 $(r_{\min}, r_{\max})$ 无伪解区间。

---

## 6. 本目录可复现脚本清单

所有脚本均在 `Conjectures/CoupledCluster/scripts/` 下，纯 CPU、`-B` 无字节码污染，运行命令统一前缀：
```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 \
PYTHONPATH=Conjectures/CoupledCluster/pylibs \
python3 -B Conjectures/CoupledCluster/scripts/<script.py>
```

- [`sqtools.py`](scripts/sqtools.py) & [`ccdeg.py`](scripts/ccdeg.py)：继承并保留的精确费米子二次量子化基线引擎与 $\mathbb{F}_p$ Gröbner 基测试。
- [`cutA_resolvent_exact.py`](scripts/cutA_resolvent_exact.py)（~15.5s）：$\mathbb{F}_{2^{31}-1}$ 上零误差证明 `CCS(2,4)=9`, `CCD(3,6)=10`, `CCSD(3,6)=55`, `CCD(4,8)=73`, `CCSDT(4,8)=273`。
- [`ccd_resolvent.py`](scripts/ccd_resolvent.py)：`CCD(4,8)=73` 独立验证及一般 $(m,r)$ 二次扩展模型的 $\mathbb{F}_p$ Gröbner 精确闭式扫描。
- [`cutA_cfflv_and_homotopy.py`](scripts/cutA_cfflv_and_homotopy.py)：Cayley–FFLV 多胞形 $C_{\mathrm{FFLV}}(d,n)$ 归一体积精确计算（$9,27,83,263,857,250,2883$）与复同伦认证。
- [`cutA_ccd_4e_5e.py`](scripts/cutA_ccd_4e_5e.py) & [`cutA_ccd49_fast.py`](scripts/cutA_ccd49_fast.py)：$d=4\ (n=8..13)$ 与 $d=5\ (n=9..11)$ 完全交 Jacobian 秩审计，及 `CCD(4,9)=1823` 6 变量预解式向量化同伦认证。
- [`cutB_bifurcation_and_uniqueness.py`](scripts/cutB_bifurcation_and_uniqueness.py)（~5s）：$\mathrm{H}_2$ / 2-pair 4e（$\mathrm{H}_4/\mathrm{BeH}_2$）精确 SymPy 结式与分岔判别式 + STO-3G 矩形 $\mathrm{H}_4$ + 4-格点 Hubbard-$\mathrm{H}_4$。
- [`cutB_stretched_h4_and_beh2.py`](scripts/cutB_stretched_h4_and_beh2.py)（~5s）：矩阵谱范数 $M_2$ 紧致 Kantorovich vs Rohwedder–Schneider + 线性 $\mathrm{H}_4$ 拉伸 + 对称 2-pair 零松弛对撞验证。
- [`cutB_quartic_ccsd_test.py`](scripts/cutB_quartic_ccsd_test.py)（~15s）：全 26 变量四次链接 CCSD（斜梯形 STO-3G $\mathrm{H}_4$，$T_1\neq 0$，$M_2, M_3, M_4>0$）实测验证。

---

## 7. Stage 5–9 验证与范围汇总

**Lean 审计（Stage 1–7 基线）。** 31 个模块（8 基线 + 13 + 5 + 5 新增）在 `leanprover/lean4:v4.34.1` + `mathlib v4.34.1` 下以 `-DwarningAsError=true` 编译通过；`scripts/verify_all.sh` 依次执行模块覆盖检查、禁用词扫描（`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`opaque`/`ofReduceBool`/`trustCompiler`/`extern`）、全量构建与公理审计。源码级文本统计得到 899 个 `theorem`/`lemma` 声明（共 35,177 行；Stage 7 新增 99 个、6,558 行）；独立的 Lean metaprogram 遍历 7,727 个已加载环境常量（其中 5,070 为 theorem-kind），其传递公理依赖仅含 `propext`、`Classical.choice`、`Quot.sound`，0 警告、0 违规、0 禁用词（31/31 模块 `--audit-only` 审计结果；全量 `--rebuild` 记录写入 `data/lean_build_and_axioms.log`）。文本统计本身不检查单条声明的类型或来源，两层结论需分开引用。

**新增 5 个模块（Stage 6）。** `CCZ412CoordBridge.lean`（854 行，61 定理）：$Z(4,12)$ 符号坐标桥（`3↔5` 块对合、`112..139` 符号 $-1$、互补配对 `69-i`）在内核中证明 `z412Quadrics_eq_ccdQuad`、零点集双射 `z412ZeroLocusEquivCCD`、Jacobian 秩相等，并具体化 Krull 维数（`z412ZeroLocus_krullDim_ge_98`）、秩轨迹 Zariski 闭性，将外部几何前提由 25 域降为 14 域（4 数据 + 10 Prop，`Z412CoreAGPremises` + `z412_complete_intersection_of_core_ag`）。`CCZ511NonEquidimAndPfaffian.lean`（1,607 行，22 定理）：$pH4$ 精确空穴秩 4、Jacobian 秩 71、切维 79、`IsStandardSmoothOfRelativeDimension 79` 与三见证 $(80,80,79)$，配合论文增量证明 $Z(5,11)$ 非等维（$\ge 3$ 分量 $80,80,79$）；并给出 $Z(4,10)$ 光滑平面截（模 10007 可逆 $90\times90$ 与 $6\times6$ 矩阵，Python 确算行列式 2100、2699；无穷远 degree-24 首项 6930、resultant degree-552 首项 6112、虚丛差 5,204,205,078），论文层据此证得约化 degree-24 Pfaffian 在 $\C$ 上绝对不可约（conj (ii)）并排除 corank-8 层产生 81 维超维分量（$72+8=80$，该界本身不排除额外 80 维分量）。`CCH4PolyEnvelope.lean`（2,707 行，117 定理）+ `CCH4ContinuousBranch.lean`（678 行，5 定理）：矩形 $\mathrm{H}_4$ 在 $[2.8,3.5]\,a_0$ 全管的 $\mathcal C^1$ 分支 100% 纯内核无条件（degree-22 外扩整系数包络、Boys 递推、radix-$2^{512}$、27 内核盒 `h4_boxes_checked`/`h4_patch_on_tube` → `rectangular_h4_continuous_branch_unconditional`，零外部 Python 盒检），精确 Gram 恒等 `h4_hessian_gram_identity`。`CCBeH2ActiveBridge.lean`（1,304 行，22 定理）：$C_{2v}$ 活性空间 36 行列式 Slater–Condon 哈密顿与 26 式 CCSD 残差，`beh2_symmetry_closure`/`beh2_coordinates`/`doubles_quadratic`（后者证得：固定 singles $x$ 时四维 doubles 残差对 doubles 幅度 $y$ 至多二次 $M_3=M_4=0$，而联合 $(x,y)$ 残差为四次、含 $x_0^2 x_1^2$ 项），公开 API 证得 `z262.root`/`z265.root`（6D 隔离）与 `z274.root`（0.78 开球存在）且提升 26 式残差为 0，并完成 `CoupledBounds` 5 中 3（`smooth₁/smooth₂/inner`，caps `0.3010/1.0`、`0.3840/1.23`）——故本模块中的具体活性空间定理 `z270.nested`/`z274.nested` 仅余 `lip`/`net` 为外部前提，而 `CCBeH2N2TensorCert.lean` 中的通用定理 `beh2_z270_nested`/`beh2_z274_nested` 仍取完整 `CoupledBounds` 束。AO→RHF→MO 抽取、$\mathrm{N}_2$ CAS(6,6) 行列式装配、`lip`/`net` 4,096 点圆周检仍由确定性脚本核验（Stage 7 起后两项已进入内核；其中内核装配的是两体 CCD 双激发投影所需、自参考态经至多两次双激发可达的 103 个行列式，而非完整的 400 行列式 FCI 空间，见下段）。

**新增 5 个模块（Stage 7）。**

1. `CCBeH2CoupledClosure.lean`（985 行，8 定理；55.82 s CPU / 6.86 GiB RSS）：在内核中证明 `CCBeH2ActiveBridge` 中 `z270.nested`/`z274.nested` 剩余的两个外部前提 `CircleNet` 与 `CircleLip`。做法是把固定 singles $x$ 下的 doubles 根写成有理压缩映射 $T(x,w)=w-P\,g(x,y_q+\Lambda x+w)$ 的不动点（整数预测 $y_q$、线性预测 $\Lambda$、近似逆 $P$，分母 $10^{10}$），沿根分支用自旋对称的 Schur 补二次下界控制 $\langle f(x,y),x\rangle$，4,096 个网点在内核中由圆周的四个有理坐标卡各取 1,024 点生成，并用精确弦长估计给出 `dist x (p i) ≤ R₁/1024`，不再使用数值见证表。导出 `z270_circle_net`、`z270_circle_lip`、`z270_coupled_root_unconditional`、`z270_full_ccsd_root_unconditional` 及对应的 `z274_*`。余量：$z=2.70$ 角度下界 $\ge1.214\times10^{-7}>10^{-7}$，Lipschitz 常数 $\le0.002176<0.006$；$z=2.74$ 角度下界 $\ge1.6758\times10^{-6}>1.5\times10^{-6}$，Lipschitz 常数 $\le0.007708<0.026$。配套 `scripts/stage7_beh2_coupled_closure.py`、`data/stage7_beh2_coupled_closure.json`。范围：$z=2.70$、$z=2.74$ 两个检查点的耦合 $T_1+T_2$ CCSD 根对量化活性空间积分在内核中无条件成立；AO→活性积分抽取仍由 `scripts/stage6_beh2_active_mo.py` 完成，$z\in[2.50,3.15]\,a_0$ 的连续插入分支 `Insertion.branch` 仍以逐片 RHF+CCSD 界为条件。
2. `CCN2ActiveBridge.lean`（928 行，12 定理；123.54 s CPU / 8.20 GiB RSS）：$\mathrm{N}_2$ CAS(6,6)、$R=2.068\,a_0$ 的活性 MO → Slater–Condon → 51 维 CCD 二次桥。内核构造 103 个可达 $S_z=0$、反演偶（*gerade*）行列式（参考态 + 51 个反演偶双激发 + 51 个可达四激发，`determinant_basis`；该表同时受 $S_z=0$ 与反演偶两条对称性限制，反演奇行列式不经两体哈密顿量与双激发耦合），即自参考态经至多两次双激发可达、两体 CCD 双激发投影所需的全部行列式（`step_valid`：对列表中双激发再作一次双激发，结果为零或落在列表中的四激发；`quad_reachable`：每个列出的四激发均可由此得到）；更高激发（如 $S_z=0$ 六激发 $(6,7,8,9,10,11)$）经两体哈密顿量不与双激发耦合。证明活性单激发不落入双激发对称块（`singles_excluded`），积分为 6 个对角单电子积分与 45 个在 8 重指标置换对称下的非零双电子积分代表元（取 27 个不同整数值；量化单位 $10^{-12}$ Ha）。同时证明 `CCBeH2N2TensorCert.N2068.quadratic` 的两个前提：`CloseLinear`（`‖A - A_0‖_F ≤ 10^{-6}`，实测 `6.572e-8`；`‖b - b_0‖ ≤ 10^{-7}`，实测 `1.570e-8`，`n2068_linear`）与 $51\times51$ Gram 界（`‖I - P A‖_F ≤ 10^{-6}`，实测 `1.405e-7`；`‖P G_raw Pᵀ‖_F ≤ 6`，实测 `5.757`；`‖P G_raw Pᵀ - G_2‖_F ≤ 2e-6`，实测 `1.014e-6`；严格 Gram 误差 $\le1.41\times10^{-5}\ll10^{-3}$，`n2068_gram_tight`/`n2068_gram`）。导出 `n2068_defect`、`n2068_factorization`、`n2068_polynomial`、`n2068_ccd_isolated` 与 `n2068_ccd_open_ball_root`（由 $\phi(0.40)=-4\times10^{-4}<0$ 得到开球内根）。配套 `scripts/stage7_n2_active_mo.py`（RHF/MO 抽取为纯 NumPy/SciPy，不依赖 PySCF；完整脚本另导入使用 SymPy 的 `scripts/sqtools.py`）、`data/stage7_n2_active_mo.json`。说明：脚本对 $\pi_u/\pi_g$ 轨道的 $x/y$ 标号与 `CCN2TensorCert` 互换，二者由 $D_{\infty h}$ 的 $x\leftrightarrow y$ 对称等价，所得线性数据与 `CCN2TensorCert` 相差 $6.57\times10^{-8}$（Frobenius 范数）。
3. `CCZ412KrullTools.lean`（861 行，24 定理；41.38 s CPU / 7.11 GiB RSS）+ `CCZ412AGReduction.lean`（885 行，28 定理；50.48 s CPU / 7.10 GiB RSS），共 52 定理：在纯 Lean 4.34.1 中无条件证明 `CCZ412CoordBridge.Z412CoreAGPremises` 14 个域中的 10 个——`image_finite_cover`、`git_slice`、`component_invariant`、`bordered_minors`、`orbit`、`incidenceDim`、`corankBaseDim`、`incidence_over_alpha`、`incidence_over_base`、`projection`。所用工具：Noether 正规化与超越次数（`fg_domain_krullDim_and_trdeg`）、Going-Up/Going-Down、Krull 高度定理与局部化根式等式、Nakayama 引理（特殊纤维不等式 `krullDim_cone_le_image_add_zero_fiber`）、多项式族 $I+t(g-I)$ 保持秩轨迹的每个不可约分量（`component_invariant`）、加边子式微分（`bordered_minor_differential`）与非零子式的有限主开覆盖（`linear_fiber_krullDim_le/ge`）。$Z(4,12)$ 完全交结论 `z412_complete_intersection_of_minimal_git` 的外部前提由 25 域（`Z412GeometricPremises`）→ 14 域（`Z412CoreAGPremises`）→ 4 个 Antonyan–Oeding/Chevalley 不变量论域（`Z412MinimalGITPremises`：`p`、`chevalley_image`、`nullcone_classification`、`orbit_dimension`）。
4. `CCZ511SupportAndP3.lean`（2,899 行，27 定理；140.60 s CPU / 7.95 GiB RSS）：
   - 任意 `CommRing R` 上的 `z511_BK_eq_zero`（`z410Quadric_eq_ccdQuad`、`z511CanonicalK_plane`、`z511_BK_entry`），论文中原先标注为“尚非 Lean 定理”的 $B(X)K(X)=0$ 现已进入内核。
   - 退化支撑轨迹（空穴支撑 $\le3$ 或虚轨道支撑 $\le5$）。Lean（适配坐标）：分块对角余秩公式 `z511_hole3_corank`、`z511_virtual4_corank`、`z511_virtual4_rank_drop`、`z511_virtual5_rank`、`z511_virtual5_corank`；4 个 $GL_4\times GL_5$ 对偶轨道秩 `(18, 27, 34, 40)`（`z511_dual_orbit_ranks`）；$r=2$ 见证 `X = e_{01}⊗f_{23} + e_{23}⊗f_{01}`（`z511_orbit_two_witness`：满足线性条件且 $q_{0123}=1$）；$r=1$ 双线性分裂 `z511_orbit_one_*`（`z511_orbit_one_strata` 证明 $4\times24$ 双线性矩阵秩 $4,3,2,0$ 时核维数 $20,21,22,24$、秩 3 时三块 Pfaffian 全为零、秩 2 时存在 Pfaffian 为零的非零块且其余块与之成比例，以及算术不等式 $18+20,17+21,7+22,24\le38$；参数轨迹的几何维数界在论文中给出）；特征零下在满 5 维虚轨道支撑（`FullFive`）条件下的界 `12 ≤ rank B₁(X)`（`z511_B1_rank_lower`，故 $c=\dim\ker B_1\le8$）；$Z(4,9)$ 的 $10\times10$ 楔积秩定理 `z49_wedge_rank`（任意域上对每个非零 $\alpha\in V_5$ 秩 6、核维数 4）；算术推论 `z511_positive_corank_bound`，其中虚轨道支撑恰为 5 维（`FullFive`）与几何关联估计 $d_c+(c-1)\le45$（`hd`）均为显式假设，`hd` 未在 Lean 中证明。论文几何步骤（与 Lean 分开写）：适配坐标分块的基无关性；$r=1$ 时参数 $u\in\C^{18}$ 的各秩层维数 $\le18,17,7,0$（秩 3 落在非零 Pfaffian 二次超曲面内，秩 2 为 $\Lambda^2V_4$ 中 5 维可分解 2-形式锥加 2 个比例参数），加上核维数 $20,21,22,24$ 得纤维维数 $\le38$；$r=1$（$7+38=45$）、$r=2$（$13+32=45$）、$r=3$（$43\le45$）、$r=4$（$39\le45$）给出射影关联维数 $\le45$，从而对每个 $c\in\{1,\dots,8\}$ 有 $5+d_c+20+2c\le71+c\le79$；$Z(4,9)$ 经 $30+30$ 双线性分裂不可约（对偶关联维数 $4+3\cdot4=16$，正余秩部分维数 $\le17+25=42<55$，满秩开集是不可约底上的向量丛）；$c=0$ 层在携带 $(W,X)$（$W\in\operatorname{Gr}(5,6)$）的关联簇上是秩 20 不可约向量丛（遗忘 $W$ 时纤维可为正维，例如虚轨道支撑为 4、$c=0$ 的点 $X=e_{01}\otimes(f_{01}+f_{23})+e_{23}\otimes(f_{01}-f_{23})$、$Y=0$ 上纤维为 $\mathbb P^1$）；在虚轨道支撑恰为 5 的稠密开集上 $W$ 由 $X$ 唯一确定，故投影像维数为 80。结论：在整个退化支撑轨迹上，$C_{V5}=Z_{V\le5}$ 是唯一的 80 维分量（论文 Theorem `thm:z511support`）。
   - 显式 $\mathbb P^3\subset U_{\mathrm{open}}\subset\mathbb P Z(4,10)(\mathbb F_{10007})$ 证书（seed 703；`z410_p3_contained`、`z410_p3_polar_full_rank`、`polarization_surjective_contracted_p3`、`z410_p3_ten_pfaffians_span_quadrics`、`pfaffians_p3_no_common_zero`、`z410_p3_base_rank56`、`z410_p3_open`）。`contractedP3 p3LU` 与收缩 Jacobian 的对应关系，以及在 $\mathbb Q$ 上解 $150\times150$ 主元块得到的精确有理提升，由配套脚本 `scripts/stage7_z511_p3_and_v5.py`（输出 `data/stage7_z511_p3_and_v5.json`）核验（论文 Theorem `thm:z511p3`）。
   - $Z(5,11)$ 仍开放的问题：(i) 3 维截面上 degree-24 曲面 $D\cap\mathbb P^3$ 的光滑性（若成立则排除 corank 8 产生额外 80 维分量）；稠密 Macaulay 消元需 Macaulay 次数 $4(23-1)+1=89$、$\binom{92}{3}=125{,}580$ 个单项式——这是对稠密消元代价的量化，不排除其他光滑性证书；(ii) 全支撑（空穴支撑 4、虚轨道支撑 6）上 $b\ge10$ 的各层：全支撑恰好余秩 $b$ 层 $D_b^{\mathrm{full}}$ 满足 $\operatorname{codim}_X D_b^{\mathrm{full}}\ge b-4$ 是排除额外 80 维分量的充分条件（不能改用全局 $D_{\ge b}$：$D_{\ge20}$ 已含 59 维射影虚轨道支撑 $\le5$ 轨迹，余维数 $\le15<16$），$U_{\mathrm{open}}$ 中与其闭包 $\overline{D_b^{\mathrm{full}}}$ 不交的线性 $\mathbb P^{b-5}$（在 $b-5\le8$ 时经 Chow 限制）又是该余维界的充分条件；$b\ge14$ 时所需余维数已超出 $U_{\mathrm{open}}$ 上 $c\le8$ 的 Chow 限制论证范围；(iii) 多重数为 1 的推前（`c55Poly` $\to\delta_{71},\dots,\delta_{75}$，$\mathrm{CCdeg}_{\mathrm{CCD}}(5,11)$）。

**论文同步（Stage 7）。** `paper/main.tex` 新增 Theorem `thm:z412minimal`（四域约化）、`thm:z511support`（退化支撑轨迹）、`thm:z511p3`（$\mathbb P^3$ 证书）、`thm:beh2closure`（无条件耦合 $\mathrm{BeH}_2$ 根）、`thm:n2active`（$\mathrm{N}_2$ 活性空间桥），并同步摘要、引言、模块表、声明映射表、审计统计、形式化范围、结论与开放问题；构建记录见 `data/latex_build_summary.txt`。

**$\mathrm{BeH}_2$ 基组精度与外部前提边界（对应论文 Theorem `thm:tensorcert` 与 `thm:beh2nested`）。**

1. **基组精度（BSE v0/v1 核对）**：Be/N 原始指数取自 Basis Set Exchange v0（`sto/bse_v0/STO-3G.0.json`，与 PySCF 2.15.1 的 `sto-3g.dat` 一致），例如 Be $2s$/$2p$ 指数 `0.0993707`，配 10 位收缩系数；H 参数取自 BSE v1（`sto/STO-3G.1.json`）。BSE v1 将 Be 指数列为 `0.0993707456`。三项 Frobenius 距离按实际基准分开报告：(a) 本仓未舍入与舍入线性矩阵间的整数量化误差，$z=2.70$ 为 $1.70\times10^{-8}$、$z=2.74$ 为 $1.80\times10^{-8}$；(b) 单指数 v0→v1 平移相对未舍入本仓线性矩阵为 $1.03\times10^{-7}$ / $1.05\times10^{-7}$（相对 $z=2.74$ 舍入矩阵为 $1.108642\times10^{-7}$），高阶导数张量 $\le 8.93\times10^{-8}$；(c) 完整 BSE v1 表对本仓舍入线性矩阵为 $1.265355\times10^{-7}$（$z=2.70$）/ $1.334495\times10^{-7}$（$z=2.74$）。本仓导数张量量化误差 $\le 2.695\times10^{-8}<10^{-7}$（约 $2.69438\times10^{-8}$，见 `data/stage6_beh2_active_mo.json`）。(c) 仍位于 `CloseLinear` 的 $10^{-6}$ 线性容差之内（余量 $7.90\times$ / $7.49\times$），但超出 `scripts/stage5_beh2_n2_certs.py` 对原始导数设定的 $10^{-7}$ 预算，因此若将 Theorem `thm:beh2nested` 迁移至完整 v1 表，需以 v1 量化积分重做 Theorem `thm:beh2closure` 的内核闭合。三项距离记录于 `data/stage6_beh2_active_mo.json`。
2. **外部推导层与 Lean 前提分工**：$10^{-7}$ 原始导数张量 Frobenius 误差预算与对称性/结构零约化位于外部 Python 推导层（`scripts/stage5_beh2_n2_certs.py`）；在 Lean 内（`CCBeH2N2TensorCert.lean`），`CloseLinear` 显式接收矩阵与常数向量误差假设，`CoupledBounds` 显式接收光滑性、内球 doubles 主函数、4,096 点圆周网与 Lipschitz 假设，而恒等外层预条件子（`ContinuousLinearEquiv.refl`）是在嵌套定理证明内部实例化的具体选择（即假定输入残差 $f$ 已按外层配对完成预条件化）。上述输入均非 Lean 从原子轨道原始积分推出；对具体的量化活性空间模型，它们已在内核中由量化积分证明（Theorem `thm:beh2active`、`thm:beh2closure`、`thm:n2active`）。
3. **连续区间边界（此条记录的是 Stage 7 时的状态，已被 Stage 8 取代，保留作历史对照）**：矩形 $\mathrm{H}_4$ 在 $R_2\in[2.8,3.5]\,a_0$ 已由 `CCH4PolyEnvelope.lean` + `CCH4ContinuousBranch.lean` 的 27 个内核认证盒无条件完成，不再依赖外部逐箱假设；$\mathrm{BeH}_2$ 在 $z=2.70$、$z=2.74$ 两个检查点已无条件，但当时 $z\in[2.50,3.15]$ 的 30 片覆盖仍由 `BoundedAt` 的显式逐片假设承载，离散网格采样本身不构成连续一致界。**Stage 8 现状**：该 30 片覆盖已在内核中无条件完成——逐片 `BoundedAt` 界 `beh2ContinuousCCSD_boundedAt` 与零外部前提的分支 `beh2_insertion_branch_unconditional` 见 8B 第 4 条与论文 Theorem `thm:beh2continuous`。

**Stage 8 新增 68 个模块：`Z(4,12)` 双前提约化、`BeH2` 第一性原理连续分支、`Z(5,11)` 特征零转移。**

Stage 8 在 Stage 7 的 31 个模块之上新增 68 个模块（分解：8A 的 `Z(4,12)` 三层 3 + 积分层 11 + RHF 层 38 + 活性空间层 6 + CCSD 层 9 + 8C 的 `Z(5,11)` 特征零转移 1，合计 3+11+38+6+9+1 = 68；31 + 68 = 99）；Stage 8 锁定的 99 模块全量 `--rebuild` 日志记录于基线提交（当前 `data/lean_build_and_axioms.log` 记录 277 个最新 `.olean` 的 `verify_all.sh --audit-only` 全量覆盖与环境级公理审计，Lean 4.34.1，`-DwarningAsError=true`）。

**8A：`Z(4,12)` 完全交由 2 个 GIT 前提（历史基线；两前提已在 Stage 9 全部无条件证毕）。**

1. `CCZ412OrbitDimension.lean`（1,311 行，15 个公开定理）：把每个轨道的维度化为整数 $SL_8$ 作用矩阵的秩，无条件成立。工具层为有理函数域上的求导理论（`exists_coordinate_derivations`、`constants`、`multivariate_chain_rule`）、`jacobian_rank_eq_trdeg`/`rational_jacobian_rank`（Jacobian 秩等于超越次数）、$\wedge^2$ 表示恒等式（`wedge2_mulK`、`pull4_mul`、`wedge_actionK`、`wedge_pull4K`）与域扩张下的秩保持（`rank_map_field`）；结论为 `sl8Orbit_krullDim : krullDim 70 (sl8Orbit i) = rank (z412Sl8ActionMatrix i)`，对全部 94 个轨道成立。证明在 `FractionRing Base` 上取 64 个坐标变量、以 `(mat z).det ≠ 0` 保证坐标卡有限，故无任何数值输入。
2. `CCZ412CasimirInvariants.lean`（616 行，10 个公开定理）：显式构造 7 个 $E_7$ Casimir 迹不变量 `z412CasimirPoly`，齐次次数 $2,6,8,10,12,14,18$（`z412CasimirDegrees = ![1,3,4,5,6,7,9]` 为半次数）。已证：求值公式（`z412CasimirPoly_eval`）、齐次性（`_homogeneous`）、零点（`_eval_zero`）、$SL_8$ 不变性（`_sl8_invariant`，底层为 `contract_action`）、Cartan 限制（`_cartan`，`dual4_cartanEmbed`）、Cartan Jacobian 秩 7（`_cartan_jacobian_rank`，见证点 `cartanWitness = (1,3,10,31,107,353,1181)`）、在全部 94 个幂零轨道上消失（`_vanish_nilpotent`，经对角 $SL_8$ 分权权重），以及初等单调方向 `chevalley_image_superset`（由 $R_k\cap\mathfrak c\subseteq R_k$ 经 `Set.image_mono` 直接得到 $p(R_k\cap\mathfrak c)\subseteq p(R_k)$；截至 Stage 8 基线时，实质 GIT 内容落在反向包含 `chevalley_image_subset` 与 `nullcone_classification` 中，当时均尚未在 Lean 内证明，上述两项 GIT 前提现已在下方 Stage 9 中无条件证毕）。
3. `CCZ412TwoPremiseReduction.lean`（99 行，4 个公开定理）：`Z412TwoGITPremises` 仅含 `chevalley_image_subset` 与 `nullcone_classification` 两个域；`toMinimalGIT` 以 `z412CasimirSub`、初等单调包含 `chevalley_image_superset`（由 `Set.image_mono` 直接得到）与 `sl8Orbit_krullDim` 装配 `Z412MinimalGITPremises`。`z412_complete_intersection_of_two_git`（对假设 `G : Z412TwoGITPremises`）给出**以两前提为条件**的三条维数结论 $\dim R_k\le3k$（$0\le k\le28$，即 `Fin 29`）、$\dim\mathcal I\le83$、$\dim Z(4,12)=98$——截至 Stage 8 基线层，三条都依赖 `G` 而非无条件内核定理；`z412_ccdeg_of_two_git` 在同一前提下追加维数恒等式与有限和的算术恒等式 $\sum_{k<169}2^{\min(k,70)}=100\cdot2^{70}-1$，而该有限和与几何 CC 次数 $\mathrm{CCdeg}_{\mathrm{CCD}}(4,12)$ 的等同来自论文中的 Bézout/超额次数论证，Lean 内不作为几何相交论定理形式化。代数独立性的两条定理（`z412CasimirPoly_cartan_algebraicIndependent`、`z412CasimirPoly_algebraicIndependent`）在此模块内以满秩 Jacobian 判据（`independent_of_full_rank`）+ `jacobian_rank_eq_trdeg` 证毕。**Stage 8 历史边界**：截至 Stage 8 基线时，实质 GIT 内容完全落在 `chevalley_image_subset` 与 `nullcone_classification` 这两个显式前提中（当时 Lean 内尚未证毕），25 步链条中其余 23 步（含 94 轨道幂零锥枚举、轨道维数、显式不变量及其代数独立性，以及初等单调包含 `chevalley_image_superset`）已无条件；上述两项 GIT 前提现已在下方 Stage 9（9A）中于 Lean 内核无条件证毕。

**8B：`BeH2` STO-3G 插入分支 100% 第一性原理无条件（$z\in[2.50,3.15]\,a_0$）。**

1. 积分层（11 个模块）：`CCBeH2Integrals.lean`（1,631 行，62 定理）建立打包整数区间层与 Boys 递推，`boysF_four : boysF 4 0 = 1/9`；`CCBeH2IntegralEnvelopes.lean`（422 行，9 定理）给出 `slot_counts`（12/14/138）、`bank_index`、`eri_checked`、`eri_be`、`eri_h`、`eri_sound`；`CCBeH2MixedERI1..8`（334+26×4+25×2+29 行）+ `CCBeH2AllERIs.lean`（35 行）给出 `beh2_mixed_checks : Bank.MixedChecks` 与 `beh2_eri_sound_unconditional`（$z\in(2.499,3.151)$ 内全部 $S$、$h_1$、$L^{-\top}$ 与 138 个 ERI 的 7 阶 Taylor 包络 $\le10^{-7}$）。与 PySCF 2.15.1 的 8 点对照最大偏差 $9.15\times10^{-14}$（`data/stage8_beh2_first_principles.json`，打包分母 $2^{72}$）。
2. RHF 层（38 个模块）：`CCBeH2RHFCore`（1,061 行，49 定理）、`CCBeH2RHFTaylor`、`CCBeH2RHFCoreRadii{,1..4}`、`CCBeH2RHFRadii1..10`、`CCBeH2RHFReference`（8 定理）、`CCBeH2RHFInnerModel`/`Inner`/`Contraction`/`JacobianModel`/`Differential`/`Jacobian{,1..7}`/`Patch{,1..4}`/`Defect`、`CCBeH2RHFBranch.lean`（79 行，6 定理）。其中 `CCBeH2RHFContraction.lean` 对打包径向多项式做逐位质量压缩（`digitMass` 用 `Nat.div` 按基数取出各位数字，`compact`/`compact_mem`），使其量级可被界住。7 维 Cholesky–Cayley 规范参数化、8 个开片覆盖 `neighborhood = (2.498, 3.152)`（`CCBeH2RHFPatch1..4` 各覆盖 2 片）：`beh2RHF_patchBounds`、`beh2RHF_branch`（`CertifiedRootBranch` + 隐函数导数）、`beh2RHFOrbitals_smoothOn/_smooth/_canonical/_unique`，管半径 $\le3\times10^{-6}$。
3. 活性空间层（6 个模块）：`CCBeH2ActiveMOEnvelopesData/G1/G2/G3/H` + `CCBeH2ActiveMOEnvelopes.lean`（445 行，16 定理）：`beh2RHFOrbitals_ordered`（$\varepsilon_0<\varepsilon_1<\varepsilon_4<\varepsilon_2<\varepsilon_6$）、`beh2ActiveERI_selection`、`beh2ActiveFockCore_selection`、`beh2ActiveFockCore_envelope`（5 个活性 $h_{\text{core}}$）、`beh2ActiveERI_envelope`（22 个活性 ERI），包络 $\le5\times10^{-6}$。
4. CCSD 层（9 个模块）：`CCBeH2ContinuousBranchModel`（365 行）、`Tensor`（99 行，5 定理）、`Bridge`（222 行，2 定理：`beh2ContinuousCCSD_eq_bridge` 证明对任意整数标度积分表 $I$ 与任意幅度 $t$ 有 `realPoly (ofInteger I) t = beh2Poly6 I t`，`beh2ContinuousCCSD_raw_cast` 给出精确的 $10^{12}$ 标度关系）、`Sound`（169 行）、`Taylor`（53 行，4 定理）、`Checks1..3`（各 21 行，各 10 定理，编号 `checked0`–`checked29`，即 0 索引 `Fin 30`：0–9、10–19、20–29）、`CCBeH2ContinuousBranch.lean`（146 行，5 定理，连续分支把同一个 `realPoly` 作用于连续实值活性 MO 积分 `beh2ActiveIntegralsReal z`）：Lean 直接认证的是 30 片 Taylor 模型经预条件后的残差与导数范数被 `tubeMajorant = (0.08, 3.6, 2.2, 1.0)` **自上界住**（`BoundedAt`：$\|A^{-1}b\|\le0.08$、$\|U\|\le3.6$、$\|V\|\le2.2$、$\|W\|\le1.0$，即 `beh2ContinuousCCSD_boundedAt`）；整数脚本给出更紧的 9 位整数上界，全片最大值 $\beta_0\le0.074082232$、$M_2\le3.013111918$、$M_3\le1.752246209$、$M_4\le0.529092473$，各自严格低于 `tubeMajorant` 的对应分量（实际范数 $\le$ 脚本上界 $\le$ `tubeMajorant`）；patch 中点由 $z=2.58125$ 至 $z=3.1398435$，$z=2.825$ 的避免交叉位于 patch 3 的右网格节点（中点 $z=2.8046875$），固定 patch 3 中心幅度在 $z=2.825$ 处评估的 Jacobian 最小奇异值 $\sigma_{\min}\approx0.064099$（`evaluate_at(3, 2.825)`；在 $z=2.825$ 的实际收敛 CCSD 根 $t^*(2.825)$ 处为 $\sigma_{\min}\approx0.067727$，残差 $\|F\|\approx1.09\times10^{-17}$），该片上界 $(0.071764088, 2.676278551, 1.706012529, 0.525491082)$，中点处 $\sigma_{\min}\approx0.072004$；结论 `beh2_insertion_branch_unconditional` 以 **零外部前提** 给出 $\mathcal C^1$ 分支 $t$、逐片根、隐函数导数与 $[2.50,3.15]\,a_0$ 上残差为零，同时消解 `CCBeH2N2TensorCert.Insertion.branch` 的 4 个外部假设与 `hMixed`。
5. 分子格局更新（Stage 8 时状态；Stage 9 起 $\mathrm{N}_2$ 亦已连续化，见下文 9B）：$\mathrm{H}_4$（`rectangular_h4_continuous_branch_unconditional`）与 $\mathrm{BeH}_2$（`beh2_insertion_branch_unconditional`）在 Stage 8 已具备无条件第一性原理连续 STO-3G $\mathrm{AO}\to\mathrm{RHF}\to\mathrm{CCSD}$ 分支；$\mathrm{N}_2$ 在 Stage 8 仍为离散点认证（`CCN2ActiveBridge` + `CCN2TensorCert`），现已在 Stage 9 升级为 $R\in[1.90,2.50]\,a_0$ 上的无条件第一性原理连续分支。

**8C：`Z(5,11)` 特征零转移与 hole-rank-1 全局双关联。**

`CCZ511CharZeroAndDualIncidence.lean`（3,930 行，37 个公开定理）：

1. 特征零转移：18 bit 整系数平面 `planeZ`、49 bit 整系数三维空间 `threeSpaceZ` 的秩与 Pfaffian 非退化性转移到任意 `[Field K] [CharZero K]`（`det_ne_zero_of_mod_p`、`modular_inverse`、`residue_cast`；结论 `z410_plane_charZero`、`z410_three_space_charZero`、`z511_plane_base_charZero`、`z511_three_space_base_charZero`）。
2. 无穷因子与 $y$-结式的分离：`z511_infinity_bezout`（$\deg=24$，Bézout 恒等式，无平方）与 `z511_resultant_bezout`（$\deg=552$，Bézout 恒等式，无平方），二者均以 $\mathbb F_{10007}$ 上的证书形式在内核中验证；一般整数输入下的次数界 `atInfinity_degree`、`yResultant_degree` 与映射相容性 `atInfinity_map`、`yResultant_map`（`Polynomial.resultant_map_map`）给出 `z511_bivariate_transfer`。**诚实边界（来源链）**：FLINT-3 脚本 `scripts/stage8_z511_charzero_and_dual.py:247–272` 先在 $\mathbb Z$ 上算出精确的整数 Pfaffian 商 $G\in\mathbb Z[x,y]$ 与整数内容 $c=1$（以及 18 bit 平面、49 bit 三维空间的整数矩阵），随后把 $G$ 归约到 $10007$，只在 $\mathbb F_{10007}$ 上计算 552 次结式与两个 Bézout 见证——脚本不计算 552 次整系数结式。Lean 侧验证的是 $\mathbb F_{10007}$ 证书，并用 `Polynomial.resultant_map_map`（`z511_bivariate_transfer`）证明特征零转移，即任意特征零域上两个多项式次数与无平方性。
3. hole-rank-1 全局排除：环境空间是承载 $Z(4,10)$ 的 $90$ 维空间 $\Lambda^2H_4\otimes\Lambda^2V_6$（不是 70 维的 $\Lambda^4\C^8$），`z511_holeRank1_vRank2_krullDim_le : krullDim 90 (L_{e0⊗e01} ∩ Z(4,10)) ≤ 58` 无条件成立（`z511_slice_iff`、`z511_missing_quadric`、`z511_positive_corank_dim`（该式 `krullDim 45 (corankBase δ) + δ ≤ 44` 以 $0<\delta\le14$ 为前提，即 $\delta>0$）、`z511_corank_fiber_dim`、`krullDim_cover`、`z511_projective_dual_dim`、`z511_dual_rank_c` 下界 15、`z511_dual_rank_pq` 在 $w\ne0$ 时下界 9），补上 Stage 7 对 hole-rank-1 核向量的轨道代表缺口。另有代表线性秩 `z511_representative_ranks`（18,30,45,27,33,45,57,59，任意特征零域）、规范 hole 秩 `z511_canonical_hole_rank`（$\le3$）、偶余秩充分阈值 `z511_even_threshold`（偶数 $b$ 下 $3<(b-1)-12\iff18\le b$，即 $b\ge18$ 是使所述投影维数判据成立的最小偶充分阈值，不主张必要性）、`z511_rank_one_exclusion`，以及 $\mathbb F_{17}$（5,220 点）与 $\mathbb F_{19}$（7,240 点）零命中扫描（仅作旁证，不入证明）。

**Stage 8 全量审计表（99 模块）。**

| 指标 | 数值 | 来源 |
|---|---:|---|
| 模块数 | 99（31 + 68） | 前一提交的 Stage 8 `--rebuild` 日志（当前日志第 2 阶段录为 99 个 `Fresh olean OK` 基线） |
| 源码行数 | 48,779 | `wc -l CC*.lean`（Stage 8 基线） |
| 源码级公开定理/引理 | 1,227 | `verify_all.sh` 文本统计（Stage 8 基线） |
| 环境常量 | 10,799 | `Lean.collectAxioms` 遍历（Stage 8 基线） |
| 环境级定理 | 7,070 | 同上（Stage 8 基线） |
| 公理违规 | 0 | 同上，全部 99 模块 `violations=0` |
| 警告/错误 | 0 | 前一提交 `-DwarningAsError=true` 全量 `--rebuild` |
| 禁用词 | 0 | 模块覆盖 + 禁用词扫描（Stage 8 起新增 `partial`） |

截至 Stage 8 基线时的两层计数口径须分开引用：当时“公开定理/引理”指 99 模块的源码级 `theorem`/`lemma` 声明数（1,227），“环境级定理”指当时已装载环境中 theorem-kind 常量数（7,070）；前者为文本统计，不检查单条声明的类型或来源（当前 277 模块最新口径见下方 Stage 9 审计表）。

**Stage 8 遗留开放边界（历史基线；第 1、2 项及第 3 项的全局可变核界已在 Stage 9 闭合，见下节）。**

1. `Z(4,12)`：`chevalley_image_subset` 与 `nullcone_classification` 两个 GIT 前提在 Stage 8 仍未在 Lean 内证明；其余 23 步无条件（**Stage 9 已全部在 Lean 内核无条件证毕**）。
2. 分子分支：Stage 8 时 $\mathrm{BeH}_2$ 与 $\mathrm{H}_4$ 已有无条件第一性原理连续分支，而 $\mathrm{N}_2$ 仍为 $R=2.068\,a_0$ 离散点认证（**Stage 9 已完成 $\mathrm{N}_2$ 在 $R\in[1.90,2.50]\,a_0$ 的第一性原理连续分支及实值 Slater–Condon 桥**）。
3. `Z(5,11)`：三维截面上 degree-24 曲面 $D\cap\mathbb P^3$ 的光滑性、全支撑 $b\ge10$ 各层、多重数为 1 的推前与几何多次数 $\delta_{71},\dots,\delta_{75}$ 仍开放；特征零转移只覆盖非零性与互素性；FLINT 计算的是精确整数 Pfaffian 的分母与商及其整数内容 $c=1$（`den.content()`，`scripts/stage8_z511_charzero_and_dual.py:143`），degree-552 结式与 Bézout 证书在 $\mathbb F_{10007}$ 上计算并经 Lean 的 `Polynomial.resultant_map_map` 转移到特征零，脚本不计算整系数结式（Stage 9 另将 `Z(4,10)` 固定核截面界 $\le 58$ 升级为全局可变核界 $\le 70 < 75$）。
4. 基组与容差：`BeH2` 全链使用本仓 STO-3G 参数（BSE v0 指数），完整 BSE v1 表下的重做尚未执行。

---

### Stage 9 新增 178 个模块：`Z(4,12)` 零前提完全交、实值 Slater–Condon 桥与 `N2` 第一性原理连续分支、一般 `(d,v)` 破缺二分与 `Z(5,11)` 全局可变核排除

Stage 9 在 Stage 8 锁定的 99 个模块之上新增 **178** 个模块（分解：9A 的 `Z(4,12)` 零前提闭合 6 + 9B 实值 Slater–Condon 桥 1 + `N2` 积分/ERI 层 10 + `N2` RHF/活性 MO 层 62 + `N2` 连续 CCD 分支层 97 + 9C 一般 CCD 破缺与 `Z(5,11)` 全局可变核 2，合计 $6+1+10+62+97+2 = 178$；$99+178=277$）。在 `leanprover/lean4:v4.34.1` + `mathlib v4.34.1` 下以 `-DwarningAsError=true` 完成 178 个新增 Stage 9 模块构建（其增量构建记录见提交 `e2cf7e18`，99 个锁定基线模块全量 `--rebuild` 记录见基线提交 `ebae2f9b`）及注释微调受影响模块重编后，当前 `data/lean_build_and_axioms.log` 记录 `verify_all.sh --audit-only` 覆盖全部 277 个 fresh `.olean` 模块的完整环境级 `Lean.collectAxioms` 审计（17,718 个环境常量、12,239 个环境级定理），录得 0 警告、0 禁用词、0 公理违规。

**9A：`Z(4,12)` 零前提无条件完全交与 `CCdeg`（外部前提由 `25 → 14 → 4 → 2 → 0` 全部归零）。**

1. `CCZ412ChevalleySlice.lean`（3,044 行，5 个公开定理；配套 `scripts/stage9_z412_chevalley_certs.py`）：在 7 维 Cartan 子空间 $\mathfrak c$ 上显式构造 $W(E_7)$ 的 63 条正反射根（`root63`, `reflMat`），经 Jacobian 整除性 + Cramer 法则 + Euler 恒等式直接证明 $R^{W(E_7)} = \mathbb C[q_0,\dots,q_6]$（`isGInvariant_mem_adjoin_qPoly`）与满射性（`polyMap_qPoly_surjective`）；再以 $70\times 70$ 整 Jacobian 模 $10007$ 右逆证书证明 $\mathrm{SL}_8\cdot\mathfrak c$ 的 Zariski 稠密性（`z412_sl8_cartan_dense`），从而在内核无条件证毕反向 Chevalley 像包含 **`z412_chevalley_image_subset`**（消解 `Z412TwoGITPremises` 第 1 域）以及幂零锥上的矩阵幂零性 **`z412_nullcone_matrix_nilpotent`**（$(A(\alpha)A'(\alpha))^{28} = 0$ 且 $(A'(\alpha)A(\alpha))^{28} = 0$）。
2. `CCZ412E7Lie.lean`（3,994 行，130 个公开定理）+ `CCZ412GradedJM.lean`（3,586 行，32 个公开定理）：在 $M_{56}(\mathbb C)$ 内构造 133 维 $\mathbb Z/2$-分次李代数 $\mathfrak e_7 = \mathfrak g_0 \oplus \mathfrak g_1$ 及其 126 根系、7 条单根与 $W(E_7)$ 作用，无循环四步证明有限维分次 Jacobson–Morozov 定理（`trace_mul_eq_zero_of_comm_commutator`、`sl2_module_weights`、`e7_graded_jacobson_morozov`）、Dynkin–Kostant 单根界 $\alpha_i(h')\in\{0,1,2\}$ 与主特征迹正交性（`e7_characteristic_in_012`、`e7_ungraded_trace_orth_dominant`），并结合复直线避零路径连通性与块 $\mathrm{GL}$ 反函数定理证明欧氏开轨道唯一性（`orbit_mem_nhds_of_surj`、`exists_path_in_surj_locus`、`graded_open_orbit_unique`）。
3. `CCZ412NullconeCerts.lean`（963 行，3 定理）+ `CCZ412NullconeCore.lean`（959 行，1 定理）+ `CCZ412NullconeClassification.lean`（47 行，4 定理；配套 `scripts/stage9_z412_nullcone_certs.py`）：在内核完成精确有限淘汰级联 `2,186 → 273 → 131 → 2,711 → 380 → 123 → 94`（$3^7-1=2{,}186$ 个非零 $\{0,1,2\}^7$ Dynkin–Kostant 图经非分次权单调降至 273、经主迹正交剔除 142 得 131 个主种子 `firstChecked`；沿 $S_8\backslash W(E_7)$ 的 72 个排序陪集代表元（$W(A_7)=S_8$ 在 $W(E_7)$ 中的右陪集）展开得 2,711 个 $S_8$-排序候选；经分次权单调降至 380、经分次对角迹正交剔除 257 得 123 个存活特征 `thirdChecked`；以 94 个满射极大子式匹配 Antonyan–Oeding 代表元、以 29 个增广迹行子式排除其余候选 `minorChecked`），无条件证毕 **`z412_nullcone_classification_of_nilpotent`** 与 **`z412_nullcone_classification`**（消解 `Z412TwoGITPremises` 第 2 域），装入零前提见证 **`z412_two_git_premises`**，导出零外部前提无条件定理 **`z412_complete_intersection_unconditional`**（$\forall k\in\mathrm{Fin}\,29, \dim R_k\le 3k$, $\dim\mathcal I\le 83$, `zeroDim z412ZeroLocus = 98`）与 **`z412_ccdeg_unconditional`**（`zeroDim z412ZeroLocus = 98` 且 $\sum_{k<169}2^{\min(k,70)}=118{,}059{,}162{,}071{,}741{,}130{,}342{,}399$；该有限和与一般哈密顿量几何 $\operatorname{CCdeg}_{\mathrm{CCD}}(4,12)$ 的等同仍经论文层的 Cohen–Macaulay 正则性升级与 Sverrisdóttir 定理 6.1 给出）。

**9B：实值 Slater–Condon 桥与 $\mathrm{N}_2$ STO-3G 第一性原理连续拉伸分支（$R\in[1.90,2.50]\,a_0$）。**

1. 实值 Slater–Condon 桥（1 个模块）：`CCRealSlaterCondonBridge.lean`（1,918 行，40 个公开定理）：建立任意实值活性积分上的 36 行列式 $\mathrm{BeH}_2$ CCSD 桥（`beh2CCSD_R_eq_beh2ContinuousCCSD`、`beh2CCSD_R_ofInteger`、`beh2FullCCSD_R_symmetry_closure`、`beh2FullCCSD_R_continuous_zero`，彻底闭合 Stage 8 遗留的整数量化边界）与 103 行列式 $\mathrm{N}_2$ 51 维 CCD 桥（`n2CCD_R_eq_n2RealPoly`、`n2CCD_R_ofInteger`、`n2RealPoly_shift`、`n2RealPoly_contDiffOn`）。
2. $\mathrm{N}_2$ 第一性原理积分与 Cholesky 层（10 个模块：`CCN2ERIData`、`CCN2ERI0..6`、`CCN2Integrals`、`CCN2AllERIs`，共 6,413 行，170 定理；配套 `scripts/stage9_n2_first_principles.py`、`data/stage9_n2_integrals.json`）：在两个重叠闭子区间 $[1.899,2.205]\,a_0$（中心 $2.052$）与 $[2.195,2.501]\,a_0$（中心 $2.348$）上——二者闭区间半宽均为 $0.153\,a_0$，并嵌入半宽 $0.154\,a_0$ 的 Taylor 模型坐标归一化与外开邻域 $(1.898,2.206)$、$(2.194,2.502)$ 中——按精确 $D_{2h}$ SAO 序 `(1s+, 2s+, 2pz-, 1s-, 2s-, 2pz+, 2px+, 2py+, 2py-, 2px-)` 推导同核 $\mathrm{N}_2$ STO-3G 解析积分，内核核验全部计数 `n2_integral_counts_ok`（16 个对称允许的 SAO 重叠与核哈密顿元，模 $x\leftrightarrow y$ 唯一 14 个；199 个唯一 AO ERI = 24 单中心 + 175 双中心；292 个对称允许的 SAO ERI，模 $x\leftrightarrow y$ 唯一 211 个），7 阶 Taylor 包络误差满足 AO ERI $\le 10^{-10}$（`n2AOERI_env_sound`），$S, h_1, L, L^{-\top}$ 与 SAO ERI $\le 2\times 10^{-9}$（`Bank.overlap_sound`、`Bank.core_sound`、`Bank.cholL_sound`、`Bank.cholInvT_sound`、`n2SAOERI_env_sound`；枢轴下界 $\ge 1/2$，`Chol.pivot_lower`）。与 PySCF 2.15.1 的 8 点浮点 AO 积分实现交叉核对（`scripts/stage9_n2_first_principles.py` 中的 `pyscf_vs_w46_norm`，属于两套浮点实现的外部一致核验，独立于上述形式 Taylor 模型包络误差 $10^{-10}$ 与 $2\times 10^{-9}$）最大偏差分别为 $2.22\times 10^{-16}$（$S$）、$8.53\times 10^{-14}$（$h_1$）、$1.54\times 10^{-14}$（ERI）。
3. 解耦 2D+2D Cayley RHF 与活性 MO 包络层（62 个模块：`CCN2RHFBranch*` 51 文件 + `CCN2ActiveMOEnvelopes*` 11 文件，共 5,164 行，169 定理；配套 `scripts/stage9_n2_rhf_active.py`、`data/stage9_n2_rhf_active.json`）：利用 $1\pi_{u,x},1\pi_{u,y},1\pi_{g,y},1\pi_{g,x}$ 各自落入 1 维不可约表示的结构，将 $\mathrm{N}_2$ RHF 与活性 $3\sigma_g$ 选取解耦为两条 2D Cayley 方程（`scf_branch`/`rhf_chart` 与 `active_branch`/`active_chart`，内径 $7\times 10^{-9}$、唯一外径 $10^{-3}$，谱隙 $\ge 1/4$ `canonical_gap`，相位固定 `orbital_phase`），导出活性空间 6 轨道的 7 阶包络（`n2Active_h_env` 误差 $\le 5\times 10^{-9}$、`n2Active_g_env` / `n2Active_quad_env` 误差 $\le 10^{-9}$；`n2Active_counts` 模 $x\leftrightarrow y$ 计 4 个 $h$、28 个 $g$、9 个二次 $g$），并在 $R=2.068\,a_0$ 与 Stage 7 量化表吻合至 $h\le 4\times 10^{-9}$、$g\le 10^{-9}$（`n2Active_h_2068`、`n2Active_g_2068`）。
4. 20 片 Gram 矩阵二次 Kantorovich 连续分支层（97 个模块：`CCN2ContinuousBranchChecks1..63` + 33 个支撑模块 + `CCN2ContinuousBranch.lean`，共 10,198 行，501 定理；配套 `scripts/stage9_n2_branch_certs.py`、`data/stage9_n2_branch_certs.json`）：以 20 个均匀重叠开片（中心 $1.915+0.030i\,a_0$，半宽 $0.0155\,a_0$）覆盖 $R\in[1.90,2.50]\,a_0$，统一认证 Lean `tubeMajorant` 上界 $\delta\le 0.44$、$\beta_0\le 0.014$、$M_2\le 20.25$、$2\beta_0 M_2 \le 0.567 < 1$，严格控制更紧的逐片整数脚本外扩上界（最大值取于第 19 片，`data/stage9_n2_branch_certs.json` 分母 $10^{12}$，保守向上取整为 $\delta\le 0.4397$、$\beta_0\le 0.01371$、$M_2\le 20.208$、$2\beta_0 M_2\le 0.5539$）、内径 $r_0=0.02$、外径 $r_1=0.07$（`n2_patch_bounds`、`n2_patch_majorant`），零外部前提证毕 **`n2_dissociation_branch_unconditional`**（$R\in[1.90,2.50]\,a_0$ 上 51 维自旋轨道 CCD 的 $\mathcal C^1$ 实值 Slater–Condon 根分支与半开无伪解环 $(0.02, 0.07]$），并通过独立点证书（半径 $5\times 10^{-8}$）证毕 **`n2_dissociation_branch_consistent_2068_tight`**（$\le 10^{-7}$）与 **`n2_dissociation_branch_consistent_2068`**（$\le 10^{-6}$），直接对接 `CCN2ActiveBridge.n2068_ccd_open_ball_root`。至此，**全部三个分子基准（$\mathrm{H}_4$、$\mathrm{BeH}_2$、$\mathrm{N}_2$）均在 Lean 4.34.1 内具备无条件第一性原理连续分支**。

**9C：一般 `(d,v)` CCD 完全交二分、显式非完全交/非等维、形式 Segre 跌落与仿射根数示例，以及 `Z(5,11)` 全局可变核排除。**

1. `CCGeneralCCDBreakdown.lean`（7,066 行，44 个公开定理）：
   - 形式化 `krullDim` 完全交等式：`(4,4) = 35`、` (4,5) = 55`（经不交首项退化）与 `(4,6) = 75`、`(5,5) = 75`（经线性纤维余秩分层）（`z48_complete_intersection_krullDim`、`z49_complete_intersection_krullDim`、`z410_complete_intersection_krullDim`、`z510_complete_intersection_krullDim`）；结合 9A 的 `(4,8)`（`zeroDim = 98`），6 个对称约化完全交候选对中已有 5 个在 Lean 内无条件证毕，仅余 `(4,7)`（$Z(4,11)$：$\mathrm{GL}_7(\mathbb C)$ 在射影空间 $\mathbb P(\Lambda^3\mathbb C^7)$——等价于非零三向量 $\Lambda^3\mathbb C^7\setminus\{0\}$——上的全部 9 条轨道秩余量已认证，尚待形式化该射影空间九轨道完备性、各轨道射影维数及其与 $Z(4,11)$ 关联分层的衔接）。
   - 全局非完全交反证 **`ccd_not_complete_intersection_outside_six`**（及对称版 **`ccd_not_complete_intersection_outside_ten`**）：对满足 $4\le d\le v$ 且位于 `{(4,4),(4,5),(4,6),(4,7),(4,8),(5,5)}` 之外的**任意** $(d,v)$，结合空穴/虚轨道星形子空间障碍（`ccdZeroLocus_krullDim_ge_star`、`star_obstruction_exact_ordered`）与 `pFull` $5\times 5$ 合冲行列式的 Rabinowitsch 局部化（`exists_component_dim_ge_of_rabinowitsch`、`z511_krullDim_ge_80`），在内核严格证毕 $\operatorname{krullDim}_{N(d,v)}(\operatorname{ccdZeroLocus}\,d\,v) > N(d,v) - M(d,v)$。
   - $Z(5,11)$ 复数域非等维的形式化提升：在内核将 `pFull`、`pV5`、`pH4` 三个光滑整数见证提升至 $\mathbb C$ 上理想极小素理想，证得精确维数 `80, 80, 79`（`z511_pFull_component_dim_eq_80`、`z511_pV5_component_dim_eq_80`、`z511_pH4_component_dim_eq_79`、`z511_non_equidimensional_over_complex`、`fgnp_boundary_z511_falsifies_ci_premise`）。
   - 形式 Segre 级数模型跌落定理与固定仿射二次系统精确复根数反例（二者均不单独作为一般哈密顿量几何 $\operatorname{CCdeg}$ 外推的反证）：(a) 对形式斜玩具 Segre 级数 `skewToySegre b T` 证得带显式超额修正项 $(m-b+1)T$ 的形式 Segre 级数模型跌落定理 **`fultonDelta_skewToy_strict_drop`**（具体实例 `fultonDelta_excess_concrete_drops`：$12<15, 17<23, 70<95, 364<511$），不主张某具体 CCD 截断簇实现该 Segre 类；(b) 显式 $\mathbb C^3$ 齐次超额二次系统 `excessQuad3`（$(x^2,xy,xz)$ 切出 2 维平面 $\{x=0\}$，`excessQuad3_zeroLocus_krullDim_eq_two`，含无穷多点）的固定仿射二次扰动系统 **`excessAffineSolutionSet`**（$x^2+y+z-1=0,\,xy+y-2=0,\,xz+2z-3=0$）具有有限复零点集且精确复根数为 `excessAffineSolutionSet.ncard = 4 < 2^3 = 8 < 15 = naiveFultonCICCdeg(3,3)`（**`excess_quadratic_system_exact_root_count_lt_ci`**）；由于三个仿射二次方程的 Bézout 界本身即为 $2^3=8$，与 $15$ 的比较是固定仿射二次系统上的精确复根数反例，本身不构成一般哈密顿量几何 $\operatorname{CCdeg}$ 反例。
2. `CCZ511GlobalVariableKernel.lean`（3,669 行，41 个公开定理）：将 Stage 8 的固定核向量截面界 $\dim(L_{e_0\otimes e_{01}}\cap Z(4,10))\le 58$ 升级为真正的**全局可变核**排除界 **`z511_global_holeRank1_variable_kernel_krullDim_le`**：$\operatorname{krullDim}_{90}(\mathrm{z511GlobalHoleRank1KernelLocus})\le 70 < 75 = \dim Z(4,10)$（余维 $\ge 5$）。证明利用 $(\mathrm{GL}_4\times\mathrm{GL}_6)$-等变性（`z410Quadric_act90`、`z511FiberMatrix_act90_equivariance`、`z511FiberMatrix_act90_ker_iff`）与多项式高斯消元坐标卡（`gHChart`、`gVChart2`、`gVChart4`、`krullDim_act90_chart_le`），完整覆盖三个反对称秩层（`skew6_rank_dichotomy`）：$\operatorname{rank}\omega=2\Rightarrow 11+58=69$（`z511_global_holeRank1_vRank2_krullDim_le`）、$\operatorname{rank}\omega=4\Rightarrow 16+54=70$（经 $6\times 6$ 对角 Jacobian 子式 `m4Mat_rank_ge_six`、`z511_holeRank1_vRank4_krullDim_le` 与 `z511_global_holeRank1_vRank4_krullDim_le`）、$\operatorname{rank}\omega=6\Rightarrow 3+45=48$（与 $e_{01}+e_{23}+e_{45}$ 楔积行列式为 2，强迫落入 45 维空穴星子空间的 $\mathrm{GL}_4$ 平移，`z511_global_holeRank1_vRank6_krullDim_le`）。

**Stage 9 全量审计表（277 模块）。**

| 指标 | 数值 | 来源 |
|---|---:|---|
| 模块数 | 277（99 基线 + 178 新增） | `data/lean_build_and_axioms.log` 第 2 阶段 |
| 源码行数 | 95,800（48,779 + 47,021） | `wc -l *.lean` |
| 源码级公开定理/引理 | 2,367（1,227 + 1,140） | `verify_all.sh` 文本统计（[3/3] 段） |
| 环境常量 | 17,718（10,799 + 6,919） | `Lean.collectAxioms` 遍历 |
| 环境级定理 | 12,239（7,070 + 5,169） | 同上 |
| 公理违规 | 0 | 同上，全部 277 模块 `violations=0`，仅 `{propext, Classical.choice, Quot.sound}` |
| 警告/错误 | 0 | `-DwarningAsError=true` 增量构建（99 基线 fresh `.olean` 复用 + 178 新增编译）与 277 模块全量公理审计 |
| 禁用词 | 0 | 277/277 模块覆盖 + 禁用词扫描（含 `partial`） |

**Stage 9 遗留开放边界（如实记录）。**

1. **$(4,7)$（$Z(4,11)$）与外部几何桥**：$Z(4,12)$ 的 25 步仿射 Krull 维数链现已在 Lean 内核 100% 零前提无条件证毕；6 个对称约化完全交候选对中仅余 $(4,7)$（$\mathrm{GL}_7(\mathbb C)$ 在射影空间 $\mathbb P(\Lambda^3\mathbb C^7)$——等价于非零三向量 $\Lambda^3\mathbb C^7\setminus\{0\}$——上的 9 条轨道秩余量已认证，尚待形式化该射影空间九轨道完备性、各轨道射影维数及其与 $Z(4,11)$ 关联分层的衔接）；将有限 Segre 级数和与一般哈密顿量几何 $\operatorname{CCdeg}$ 等同仍依赖论文层的 Cohen–Macaulay 正则性升级与 Sverrisdóttir 定理 6.1。
2. **`Z(5,11)` 剩余全局问题**：尽管已在内核无条件证得复数域 80/80/79 非等维性与 `Z(4,10)` 上全局可变核 hole-rank-1 排除界 $\le 70 < 75$，但三维截面上 degree-24 曲面 $D\cap\mathbb P^3$ 的光滑性、全支撑 $b\ge 10$ 各层（尤其 $b\ge 14$ 超出 Chow 限制范围）、多重数为 1 的推前以及精确几何多次数 $\delta_{71},\dots,\delta_{75}$ 与 $\operatorname{CCdeg}_{\mathrm{CCD}}(5,11)$ 仍为开放问题。
3. **分子基组与远拉伸区**：$\mathrm{H}_4$（$[2.8,3.5]\,a_0$）、$\mathrm{BeH}_2$（$[2.50,3.15]\,a_0$）与 $\mathrm{N}_2$（$[1.90,2.50]\,a_0$）均已具备零前提第一性原理连续 STO-3G 分支且闭合整数量化边界；超越 STO-3G 最小基组（及 $\mathrm{BeH}_2$ 在完整 BSE v1 表下的重做）以及在 $R > 2.50\,a_0$ 强静态关联区继续推进 $\mathrm{N}_2$ 认证留待后续工作。

**复现命令（纯 CPU）。** 假设 `tectonic` 与已激活的 Python 3.12 环境（含 `pyscf 2.15.1`、`python-flint 0.9.0`、`numba 0.68.1`、`numpy 2.5.5`、`scipy 1.18.1`、`sympy 1.14.0`、`mpmath 1.3.0`）已在 `PATH` 上；先执行 Python 证书核验/生成（避免审计后再重写 `.lean` 文件导致时间戳变化），再执行 Lean 构建与公理审计及论文编译：

```bash
cd Conjectures/CoupledCluster
python3 -B scripts/stage9_z412_chevalley_certs.py
python3 -B scripts/stage9_z412_nullcone_certs.py
python3 -B scripts/stage9_n2_first_principles.py
python3 -B scripts/stage9_n2_rhf_active.py
python3 -B scripts/stage9_n2_branch_certs.py --check
./scripts/verify_all.sh --rebuild            # 或增量/仅审计：--audit-only；277 模块覆盖、禁用词、构建与公理审计
(cd paper && tectonic -X compile main.tex --only-cached --keep-logs)
pdftotext paper/main.pdf - | grep -c '??'
```

**构建记录。** 论文 PDF 的最新构建摘要（编译命令、93 页、965,361 字节、SHA-256 `aed58aee3ee8a7d24dfa0862c639592ac00b1dc612c1de6682817d6e4ec05374`、PDF 元数据、Overfull=0/未定义引用=0/`??`=0、81/112/115 定理类环境实例普查［9 条 `\newtheorem` 声明］与 7/7 图件标签覆盖）记录于 `data/latex_build_summary.txt`。
