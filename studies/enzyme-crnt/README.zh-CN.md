# 酶促化学反应网络理论中两项公开猜想的机器验证解答：论文深度解读

> **一句话核心结论**：本文在 Lean 4.36.0（Mathlib v4.36.0）内核中无条件完整解答了酶促化学反应网络理论（CRNT）中的两项公开猜想——对任意循环长度 $m \ge 1$、酶数 $r \ge 0$ 与任意酶分配 $\sigma$ 的 Henri–Michaelis–Menten（HMM）底物转化循环，证明存在不收敛于唯一正平衡态的全局轨迹当且仅当存在某个酶催化至少 $2$ 步且少于 $m$ 步（Joshi–Nguyen 猜想 9.1，Theorem 1）；对一般单调动力学下的序列分布型双重无效循环，在移除两条质量作用约束 (MA1)–(MA2) 的整个 16 维正象限 $\mathbb{R}_{>0}^{16}$ 上，证明 $\det G_{\mathrm{red}}(\mathbf{p}) > 0$ 蕴含约化雅可比矩阵 $G_{\mathrm{red}}(\mathbf{p})$ 严格 Hurwitz 稳定（Vassena 猜想 3.1，Theorem 2）；并在 Lean 中由十二反应网络的化学计量与三条守恒律推出约化雅可比矩阵等于 $G_{\mathrm{red}}(\mathbf{p})$，把该稳定性传递到网络雅可比矩阵（Proposition 5、Corollary 6）。

- **英文原题**：*Machine-Checked Resolutions of Two Open Conjectures in Enzymatic Chemical Reaction Network Theory: Arbitrary-Length Transformation Cycles and the Unconstrained 16-Parameter Dual Futile Cycle*
- **论文全文**：[main.pdf](paper/main.pdf)（19 页） · [main.tex](paper/main.tex) · [references.bib](paper/references.bib)
- **Lean 4 形式化源码**：[`lean/FormalChemResearch/EnzymeCRNT/`](../../lean/FormalChemResearch/EnzymeCRNT/)（480 个证明模块，22,664 行代码；810 条公开定理经 `Audit.lean`（442 条指令）与其导入的 `ShardAudit.lean`（368 条指令）公理审计，另有 6,599 条私有辅助定理；零自定义公理；基于 `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` 原生构建）

---

## 一、背景与问题难点

化学反应网络理论（CRNT）的核心目标之一，是直接从反应拓扑与酶共享结构判别系统的定性动力学行为——正平衡态唯一性、持久性、全局收敛，抑或失稳与振荡。在由激酶与磷酸酶调控的翻译后修饰循环中，相近的反应架构往往在全局收敛与失稳之间呈现锐利分界。两篇近期预印本分别在这一边界上提出了公开猜想，并各自留下难以用传统方法突破的技术障碍：

1. **Joshi–Nguyen 猜想 9.1（arXiv:2611.02523v1）**：考虑有向底物转化循环 $X_1 \to X_2 \to \dots \to X_m \to X_1$（$m \ge 1$），其中每一步由 HMM 酶促模块 $X_i + E_{\sigma(i)} \rightleftharpoons C_i \to X_{i+1} + E_{\sigma(i)}$ 或无酶中间体模块 $X_i \rightleftharpoons C_i \to X_{i+1}$ 实现。原工作证明了任意分配下正平衡态的存在唯一性与持久性、无部分酶共享情形下的全局收敛，以及 $m=3$ 时两种部分共享模式 $(1,1,2)$ 与 $(1,1,0)$ 的超临界 Hopf 分岔；其定理 1.3 已给出 $m \le 3$ 的完整分类（除这两种模式外均全局收敛），定理 1.2（每酶至多一步）与命题 7.4（单酶覆盖全环）已覆盖全部“仅当”方向（必要性）；但对 $m=4$ 仅对 11 种部分共享模式给出了数值失稳报告，对一般 $m \ge 4$ 尚无统一解析证明（既有文献仅通过子网络提升覆盖少数特定 $m=4$ 实例）。因此本文的新贡献具体在于：证明全部 $m \ge 4$ 与任意 $\sigma$ 下的充分性，并给出整个等价性的完整 Lean 4 形式化（加上已合入的化学计量约化与 16 参数正实现桥接）。若直接沿用经典 Hopf 分岔或稳定流形理论处理任意 $m \ge 4$，将面临高阶 Routh–Hurwitz 行列式、复特征值微扰与光滑不变流形形式化的三重困难。
2. **Vassena 猜想 3.1（arXiv:2608.27081v2）**：在含三种磷酸化态 $(A,B,C)$、两种酶 $(E,F)$ 与四种复合物 $(U,V,X,Y)$ 的序列分布型双重无效循环中，于一般单调动力学下消去三条化学计量守恒律后，得到由 16 个独立正偏导参数 $\mathbf{p} \in \mathbb{R}_{>0}^{16}$ 参数化的 $6 \times 6$ 约化雅可比矩阵 $G_{\mathrm{red}}(\mathbf{p})$。原工作证明质量作用平衡态落在由两条双曲约束 (MA1)–(MA2) 刻画的 14 维子流形上且不发生 Hopf 分岔，并在 $\det G_{\mathrm{red}}(\mathbf{p}) < 0$ 区域构造了一般动力学 Hopf 分岔；同时猜想在完全移除 (MA1)–(MA2) 的 16 维区域 $\mathcal{C}_6^+ = \{\mathbf{p} \in \mathbb{R}_{>0}^{16} \mid \det G_{\mathrm{red}}(\mathbf{p}) > 0\}$ 上，$G_{\mathrm{red}}(\mathbf{p})$ 处处 Hurwitz 稳定。难点在于直接展开 Vassena 辅助多项式 $\mathcal{T} = P_5 \Delta_4 - P_6 B_1^+ - N_5 B_2^+$ 会产生数千万项混合符号单项式，既难以手工分析，也远超定理证明器内核的直接化简能力。

---

## 二、核心结论速览

### 1. 两条核心定理表达式

**（1）任意长度 HMM 转化循环的非收敛充要刻画（Theorem 1，§1 pp. 2–3，§2 pp. 3–7）**：对任意 $m \ge 1$、$r \ge 0$ 与任意酶分配 $\sigma \colon \mathrm{Fin}\,m \to \mathrm{Option}(\mathrm{Fin}\,r)$（不再要求每个酶标签 $a \in \mathrm{Fin}\,r$ 均被反应使用），存在正速率常数 $k \in \mathbb{R}_{>0}^{3m}$、正化学计量相容类内唯一正平衡态 $x^*$ 以及留在闭相容类 `ClosedCompatClass` 内的全局前向解 $x(t) \not\to x^*$（$t \to +\infty$），当且仅当存在某个酶实现部分共享：

$$\exists\, a \in \mathrm{Fin}\,r, \qquad 2 \le \bigl|\{i \in \mathrm{Fin}\,m \mid \sigma(i) = \mathrm{some}\,a\}\bigr| < m.$$

进一步，当上述条件成立时，所构造的不收敛见证轨迹对一切 $t \ge 0$ 严格位于正相容类内部（`joshi_nguyen_conjecture_9_1_sufficiency`）。

**（2）双重无效循环 16 维全正象限无条件 Hurwitz 稳定性与带多项式判据（Theorem 2，§1 p. 3，§3 pp. 7–11）**：对任意 $\mathbf{p} \in \mathbb{R}_{>0}^{16}$，设特征多项式 $g_{\mathrm{red}}(\mathbf{p}; s) = \det(s I_6 - G_{\mathrm{red}}(\mathbf{p})) = s^6 + \mathfrak{c}_1 s^5 + \dots + \mathfrak{c}_6$（$\mathfrak{c}_6 = \det G_{\mathrm{red}}(\mathbf{p}) = P_6 - N_6$），则

$$\det G_{\mathrm{red}}(\mathbf{p}) > 0 \;\Longrightarrow\; \forall\, s \in \mathbb{C},\; \bigl(g_{\mathrm{red}}(\mathbf{p}; s) = 0 \implies \operatorname{Re}(s) < 0\bigr).$$

整个 16 维证明经 $v_6$ 同伦与对称 34 面 / 17 射线锥递归树约化至 `CorePositive` 锥上的单条多项式非负不等式：

$$B(\mathbf{p}) := D_0^+(\mathbf{p}) + W_0(\mathbf{p})\bigl(P_6(\mathbf{p}) - 6 N_6(\mathbf{p})\bigr) \ge 0.$$

**（3）网络到矩阵的形式化约化与实现（Proposition 5、Corollary 6，§3.2 pp. 7–8）**：`Dual.lean`（模块 `FormalChemResearch.EnzymeCRNT.Dual`）由十二个反应的化学计量矩阵（`stoichiometry` 逐项核对反应物与产物列表）、任意速率函数 $r$ 的方程 `ode r x = N r(x)`、三条守恒律（`conservation`）与约化坐标 $(Q_1,Q_2,U,V,Y,X)$ 的显式逆（`coordinates`、`inverse_coordinates`）出发，`Response.lean` 证明 `jacobian_eq`：只要 `HasResponse r x p`，约化雅可比矩阵 `jacobian r x` 即等于 $G_{\mathrm{red}}(\mathbf{p})$，对状态 $x$ 不要求正性或稳态。动力学假设严格限定为两条定义：
- `HasResponse r x p`：对每个方向 $d$ 与反应 $j$，$t \mapsto r_j(x+td)$ 在 $t=0$ 处的导数等于 `response p d j`；`response` 只含反应 $j$ 的反应物分量，即沿直线方向的方向导数，对非反应物的偏导为 $0$。
- `MonotoneRates r`：在开正象限内全部通量为正，且存在 `AllPositive p` 使 `HasResponse r x p` 成立；不对边界（例如 $x_i=0$ 时速率为零）或正象限外作任何假设。

在此基础上：`Power.lean` 的 `monotone_realization` 证明任意正 $\mathbf{p}$ 都由幂律速率 `powerRates p` 在全 1 正稳态处实现，16 个参数在该类中相互独立；`Steady.lean` 的 `mass_steady_iff` 证明正质量作用稳态处的反应物偏导恰为满足 `compatible p`（两条去分母平衡关系，即 (MA1)–(MA2) 的代数内容）的正参数，`mass_steady_not_surjective` 给出反例（$u_3=2$、其余为 $1$）；“14 维光滑子流形”的维数描述来自原文，未在 Lean 中形式化。`NetworkStability.lean`（命名空间 `FormalChemResearch.EnzymeCRNT.Dual`）中 `cycle_hurwitz`、`mass_action_hurwitz`、`monotone_cycle_hurwitz` 在任意满足前提且行列式为正的状态处给出 Hurwitz 稳定性，不要求该状态为稳态；只有 `realized_conjecture` 额外断言存在 `ode r x = 0` 的正稳态。

### 2. 两项猜想解答结果对比

| 维度 | Part I：Joshi–Nguyen 猜想 9.1 | Part II：Vassena 猜想 3.1 |
| :--- | :--- | :--- |
| **网络与参数域** | 任意 $m \ge 1, r \ge 0$ 与任意 $\sigma$ 的质量作用 HMM 循环（允许无酶步与未用酶） | 序列分布型双重无效循环的 16 参数约化雅可比 $G_{\mathrm{red}}(\mathbf{p})$，$\mathbf{p} \in \mathbb{R}_{>0}^{16}$ 无约束（移除 (MA1)–(MA2)）；网络层动力学类为 `HasResponse` / `MonotoneRates` |
| **核心结论** | 闭相容类内存在不收敛全局轨迹 $\iff$ 存在酶催化 $[2, m-1]$ 步（Theorem 1） | $\det G_{\mathrm{red}}(\mathbf{p}) > 0 \implies G_{\mathrm{red}}(\mathbf{p})$ 严格 Hurwitz 稳定（Theorem 2）；`CorePositive` 锥上 $N_6 \le R(u_+)$ |
| **关键见证 / 定量常数** | $m=3, \sigma=(1,1,0)$ 有理稳态 $5 \times 5$ 整数 Lyapunov 证书（分母 $d = 210,460,109,931,216,616,708,969,531,926,260,833,353,600$）；显式 $2 \times 2$ 快块逆 $P_F(\lambda)$ | 1,024 个 `CorePositive` 坐标面；对称 34 面 / 17 射线树（9 条射线证书、4 个稀疏叶证书、2 类解析叶）；$B(\mathbf{p})$ 展开 14,590 外键、1,710,855 单项式、0 负项（总数为生成脚本统计，非 Lean 断言；内核逐键核验 Cauchy 切片系数非负） |
| **Lean 4 规模与入口** | 30 模块（闭包），2,987 行；`joshi_nguyen_conjecture_9_1_iff` | 445 模块（闭包，18,822 行，含 400 个证书分片模块 15,071 行与 19 个网络桥接模块 1,577 行）；`vassena_conjecture_3_1`、`vassena_conjecture_3_1_eigenvalue`；网络桥接：`jacobian_eq`、`realized_conjecture` 等 |

---

## 三、证明主线：四个核心机制

两项解答在方法论上共同面向“概念清晰 + 低内存开销内核可验证”的目标，由四个关键机制串联：

```mermaid
flowchart TD
    subgraph P1["Part I: Joshi–Nguyen 猜想 9.1 (Theorem 1)"]
        A1["无部分共享: 边界严格正性 (Lemma 5.11) + 持久性"] --> A2["单酶全环 Horn–Jackson 熵 / 单步一酶最大通量单调 -> 全局收敛"]
        B1["部分共享: m=3 整数 Lyapunov 见证 (5x5 decide +kernel)"] --> B2["快步奇异摄动块剪切 T 与显式 2x2 逆 P_F(lambda) -> 任意二元 m >= 4"]
        B2 --> B3["冗余酶仿射解耦 J_sigma(M) = J_tilde + M^{-1}K -> 一般分配 sigma"]
        B3 --> B4["单鼓包全局 Lipschitz 截断 + Baire 纲定理 + 逆向流 Gronwall -> 非收敛正轨迹"]
    end

    subgraph P2["Part II: Vassena 猜想 3.1 (Theorem 2)"]
        C1["双支路分解: 15D 边界 (v_6=0, y_12=0) 与 16D 正部 g^+(s) 严格 Hurwitz 稳定"] --> C2["斜率/系数间隙不等式 + Hermite–Biehler 交错 + v_6 同伦 -> N_6 <= R(u_+)"]
        C2 --> C3["沿 P_6 = 6 N_6 分区: 带域 (6 N_6 <= P_6) 由 34 面 / 17 射线树与 9 射线 + 4 叶证书归约"]
        C2 --> C4["非带域 (N_6 <= P_6 <= 6 N_6) 与交界: 单一带多项式 B(p) = D_0^+ + W_0(P_6 - 6 N_6) >= 0"]
        C3 --> C5["64 分片纯内核验证 (4 位 16 进制打包键 + BlockMap BST + 分级率基展开) -> 定理成立"]
        C4 --> C5
    end
```

### 1. 必要性：从闭相容类边界到全局收敛（§2.1–§2.2）
在 `Cycle.lean`、`Networks.lean`、`Flux.lean`、`Conservation.lean`、`Existence.lean`、`Equilibrium.lean` 中，反应网络由 `Chemlib.Kinetics.ReactionNetwork.massActionVF` 从第一性原理构造，利用显式化学计量基与守恒权重证明每个正相容类存在唯一正平衡态（`positive_equilibrium_exists_unique`）。当不存在部分共享酶时，`Convergence.lean`、`Boundary.lean`、`Independent.lean`、`Cluster.lean`、`Turnover.lean` 证明闭相容类紧致且正轨迹速度一致有界，借助边界零坐标局部极小值的导数消零循环传播建立 $t>0$ 严格正性（Lemma 5.11，`boundary_positive`）与持久性，并分两类穷尽情形收尾：单酶催化全部 $m$ 步时，网络弱可逆且复平衡作为动机说明（未单独形式化为 Lean 谓词），而收敛结论由 `Uniform.lean` 中的 `global_convergence_of_uniform` 直接核验——它以 `uniform_deficiency`（亏格为零）、`complexBalanced_of_deficiency_zero` 与 `Descent.lean` 中的 `conservative_convergence` 为路径，对 Horn–Jackson 相对熵应用 `compact_descent`（守恒权重 `weight_conserved`、`weight_positive` 与 `cycle_noCriticalSiphons`）；每酶至多催化一步时最大通量 $M(u) = \max_i \max(\phi_i(u), J_i(u))$ 单调不增（`global_convergence_of_at_most_one_per_enzyme`），在 $\omega$-极限点处由极大通量导数为零绕环传递强制收敛至 $x^*$。

### 2. 充分性：实对称 Lyapunov 见证提升与单鼓包 Baire 逆向流（§2.3）
为避开高维复谱微扰与不变流形，论文定义纯实矩阵证书 `IsLyapunovWitness J P`（Definition 4）：$P^\top = P$、$J^\top P + P J \succeq \alpha I$（$\alpha > 0$）且存在 $\langle v, P v \rangle > 0$。充分性分四步完成：首先在 $m=3, \sigma=(1,1,0)$ 处以 `decide +kernel` 核验 $5\times 5$ 整数 Lyapunov 恒等式（`Lyapunov.lean`，`base_m3_isLyapunovWitness`）；其次对二元分配引入 $\varepsilon^{-1}$ 快步，以块剪切变换 $T = \begin{pmatrix} I & -B_{-1}F(\lambda)^{-1} \\ 0 & I \end{pmatrix}$ 消去 $O(\varepsilon^{-1})$ 耦合，配合显式 $2\times 2$ 逆 $P_F(\lambda)$（式 (5)）与 Young 不等式将见证归纳提升至任意 $m \ge 4$（`Lifting.lean`、`Singular.lean`）；第三步对非主共享酶令 $e_a^* = M$、$k_i^+ = \tilde{k}_i^+/M$，在保持平衡态不变的同时实现精确仿射法则 $J_\sigma(M) = J_{\tilde{\sigma}} + M^{-1}K$，取大 $M$ 迁移至一般 $\sigma$（`Triple.lean`、`Blocks.lean`、`BlockEnergy.lean`、`FastChain.lean`、`Continuity.lean`）；最后在 `Instability.lean`、`Flow.lean`、`Baire.lean` 中证明网络无关的单鼓包 Baire 逆向流定理（`exists_nonconvergent_of_lyapunov_clm`）：用单个光滑鼓包 $\beta$ 将向量场截断为全局 $L$-Lipschitz 场 $G = \beta F$，若局部邻域全收敛则 Baire 纲定理给出某闭集 $K_N$ 含开球 $B_r(x_0)$，沿逆向方程 $\dot{y} = -G(y)$ 结合 Grönwall 估计在 $B_\eta(w_0)$（$\eta = \frac{1}{2} r e^{-LN}$）沿正方向 $v$ 构造双轨，其二次型 $h(t) = \langle z(t), P z(t) \rangle$ 以一致正速率增长，与有界性矛盾。

### 3. 双支路正部稳定、$v_6$ 同伦约化与对称 34 面锥递归树（§3.1、§3.3–§3.5）
对 Vassena 矩阵 $G_{\mathrm{red}}(\mathbf{p})$，特征多项式负项仅经 $v_6 y_{12}$ 进入 $\mathfrak{c}_5 = P_5 - N_5$ 与 $\mathfrak{c}_6 = P_6 - N_6$。分离正部 $g^+(s) = g_{\mathrm{red}}(s) + N_5 s + N_6$ 后，双支路五项恒等式（式 (10)）与复平面点积/叉积分离论证一次性证明 $g^+(s)$ 在 16 维正象限以及 $v_6 = 0$、$y_{12} = 0$ 两条 15 维超平面上严格 Hurwitz 稳定（Proposition 7；`Spectrum.lean` 的 `vassena_gPlus_hurwitz_stable`、`vassena_v6_zero_hurwitz_stable`、`vassena_y12_zero_hurwitz_stable`，配合 `Normalize.lean`、`Separation.lean`、`PositivePart.lean`）。在虚轴 $s = i\omega$（$u = \omega^2$）上，由 $g^+$ 的 Hermite–Biehler 根交错结合两条全局 16 维不等式（斜率不等式 $P_5 N_6 > P_6 N_5$ 与系数间隙 $\mathfrak{c}_3 \Delta_2 > \mathfrak{c}_1^2 \mathfrak{c}_4$）以及 $R(u)$ 的对数凹性，任何纯虚根必满足 $u_+ < \omega^2 < \mathfrak{c}_3/\mathfrak{c}_1$ 且 $R(u_+) < N_6$；沿 $v_6 \mapsto t v_6$ 同伦（$\mathfrak{c}_6(\mathbf{p}(t))$ 仿射且端点严格正），辅助上根不等式 $N_6 \le R(u_+)$ 在 $\mathfrak{c}_6 \ge 0$ 下成立，而同伦步骤要求固定 $\mathfrak{c}_6 > 0$（Theorem 2 的 $\det G_{\mathrm{red}}>0$ 即给出此条件），整个 Theorem 2 严格约化到该不等式（Proposition 8；`StabilityReduction.lean`、`Interlacing.lean`、`Homotopy.lean`、`Pointwise.lean`、`Cubic.lean`）。将域扩至 1,024 个面的 `CorePositive` 锥（`Faces.lean`）并沿超曲面 $P_6 = 6 N_6$ 切分后：带域 $6 N_6 \le P_6$ 利用镜像对称性（`Reflected.lean`、`Reflection.lean`）将 34 面 / 17 射线树折半，在保持 $Q(\cdot, u) = 0$ 的仿射对方向上回退至坐标面、交界 $P_6 = 6 N_6$ 或非负退化射线（`Affine.lean` 的 `Plane`、`Plane.reduce`、`Plane.tangent`、`first_hit`，`Recession.lean` 的 `ray_sign`、`ray_bound`、`fixed_upper`），归结为 9 条半树射线证书（`Certified.lean` 的 `certified65535`–`certified47741`，含特例面 `Plane47741.lean` 的解析基底加稀疏差分解 `Exceptional.lean`）、稀疏多项式叶证书（`Leaf43885.lean`、`Leaf47917.lean`）以及 2 类解析叶（立方积叶 $4 N_6 \le R(u_+)$ 与零 $N_6$ 叶）；而非带域 $N_6 \le P_6 \le 6 N_6$ 与交界面 $P_6 = 6 N_6$ 则由单条带多项式不等式 $B(\mathbf{p}) = D_0^+ + W_0(P_6 - 6 N_6) \ge 0$ 同步关闭（`Envelope.lean`、`ProductValue.lean`、`Vassena.lean`）。

### 4. 双支路符号论证与仿射对射线步骤（附录 C）

附录 C 展开了两处正文中较紧凑的论证并给出 Lean 声明指针：其一为 Proposition 7(2) 中 $1+b_4r_1+b_{10}r_2+(b_{10}y_{12})q_1+(b_4v_6)q_2$ 的符号论证——在右半平面（$\operatorname{Re}s\ge0$，$\operatorname{Im}s>0$）内按 $\operatorname{Im}q_1,\operatorname{Im}q_2$ 的符号分类，当两者均非正时虚部严格为负，当某个 $q_j$ 位于上半平面且与另一项的叉积非负时以之为方向取叉积 $\operatorname{cross}(N,q_j)>0$；两者虚部均正时由 $\operatorname{cross}(q_1,q_2)=-\operatorname{cross}(q_2,q_1)$ 选取叉积非负的方向，跨实轴情形由恒等式 $\RePart(d)\operatorname{cross}(q_2,q_1)=\ImPart q_1\RePart(q_2d)-\ImPart q_2\RePart(q_1d)>0$ 处理（对应 `Normalize.lean` 的 `dot_ratio`、`cross_ratio`，`Separation.lean` 的 `cross_of_opposite_im`，`PositivePart.lean` 的 `combine_nonzero`，`Spectrum.lean` 的 `vassena_gPlus_hurwitz_stable`）；其二为 §3.5 的 affine-pair recession-ray 步骤——沿直线 $u_+$ 保持常数的条件（`Plane.linear`、`Sextic.fixed_upper`）、$D_0^+$ 与 $H$ 的领头系数（`Recession.rayD`/`Recession.rayH`）、射线间隙界（`Sextic.ray_bound`）、首个边界命中（`Affine.first_hit`）以及约化定理 `Plane.reduce`（其 `Certified` 字段的两个析取分别对应 `rayD`/`rayH` 证书），均位于 `Affine.lean` 与 `Recession.lean`。

### 5. 内核校验的二进制 Horner 树带多项式证书（§3.6）
将 $B(\mathbf{p})$ 改写为四项双线性乘积之和（式 (20)，$\ell_5 := \mathfrak{c}_1 \mathfrak{c}_4 - P_5$）。v4 中带证书改以原始 16 参数上的整数 Horner 子树二进制树表示（`Horner.lean`、`HornerSound.lean` 的 `Tree.sound`、`Tree.join`）：`Product.lean` 与 `ProductValue.lean` 的 `product_value`、`envelope_nonneg` 将树值与 $B(\mathbf{p})$ 在 `CorePositive` 锥上等同（`core_inputs` 给出全部 16 个输入的非负性）。证书由 160 个区域分片（`Region0000000`–`Region111111`）、218 个射线分片（`Rays*`）、8 个包络分片（`Envelope*`）、4 个间隙切片（`GapSlice00`–`11`）、2 个叶模块（`Leaf43885`、`Leaf47917`）与 8 个平面模块（`Plane*`）组成，共 400 个分片模块、15,071 行；`RegionCheck.lean` 以 `Tree.join` 逐级合并为 `envChecked : envelope.nonneg = true`，`Vassena.lean` 由此推出 `band_poly_nonneg`、`band_boundary_D₀_nonneg`、`conditional_leaf_nonneg`，最终得到 `vassena_conjecture_3_1_R_uPlus_ge_N6`、`vassena_conjecture_3_1` 与 `vassena_conjecture_3_1_eigenvalue`。

---

## 四、Lean 4 形式化与信任边界

全部源码位于 [`lean/FormalChemResearch/EnzymeCRNT/`](../../lean/FormalChemResearch/EnzymeCRNT/)，基于 `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `leanprover/lean4:v4.36.0` 与 Mathlib `v4.36.0` 原生构建，未改动任何共享库或构建清单；仓库 Lake 清单对全部模块设置 `autoImplicit = false`、`relaxedAutoImplicit = false` 与 `warningAsError = true`（§4 p. 11，Appendix B pp. 13–17）：

- **模块与代码规模（Table 1，p. 14）**：开发共 **480 个证明模块、22,664 行**（810 条公开定理经 `Audit.lean`（442 条）与其导入的 `ShardAudit.lean`（368 条）共 810 条 `#print axioms` 指令审计，另有 6,599 条私有辅助定理）。其中 Joshi–Nguyen 头部定理 `joshi_nguyen_conjecture_9_1_iff` 的导入闭包为 30 个模块（2,987 行）；Vassena 头部定理 `vassena_conjecture_3_1` 的导入闭包为 445 个模块（18,822 行），含 400 个证书分片模块（15,071 行：160 个 `Region*`、218 个 `Rays*`、8 个 `Envelope*`、4 个 `GapSlice*`、2 个 `Leaf*`、8 个 `Plane*`）与 19 个网络桥接模块（1,577 行）；另有 4 个入口模块（`BandEdge`、`BandOrigin`、`Main`、`Turnover`，90 行）以及 `Audit`（448 行）与 `ShardAudit`（374 行）。
- **核心导出声明与公理审计（Tables 2–3，pp. 14–15）**：经 `Audit.lean`（442 条 `#print axioms` 指令）与由其导入的 `ShardAudit.lean`（368 条 `#print axioms` 指令，覆盖分片级证书）审计，合计 810 条指令，全部 4 条顶层定理——`joshi_nguyen_conjecture_9_1_iff`、`vassena_conjecture_3_1`、`vassena_conjecture_3_1_eigenvalue`、`vassena_conjecture_3_1_R_uPlus_ge_N6`——以及网络桥接模块的定理（`Dual.lean`、`Response.lean`、`Steady.lean`、`Power.lean`、`NetworkStability.lean` 中的 `jacobian_eq`、`mass_steady_iff`、`cycle_hurwitz`、`realized_conjecture` 等）均严格仅依赖 Lean 标准三条公理 `[propext, Classical.choice, Quot.sound]`，零 `sorry`，零自定义模型公理。
- **编译器选项与明确信任边界（Appendix A p. 12，Appendix B.3 p. 17）**：
  1. 仓库 Lake 清单统一设置 `autoImplicit = false`、`relaxedAutoImplicit = false` 与 `warningAsError = true`，开发中无模块覆盖这些设置。
  2. 证书与稳定性模块（如 `BandEdge.lean:8–10`、`Envelope*.lean:8–10`、`GapSlice*.lean:8–10`）设置 `set_option Elab.async false`、`maxRecDepth 32768`（或 `8192`）与 `maxHeartbeats 30000000`；区域与射线分片（如 `Region0000000.lean:11`、`Rays43885P000000.lean:10`）同样设置 `maxHeartbeats 30000000`，用于内核 `decide +kernel` 叶检查。
  3. 证书数据为纯整数 Horner 子树（`Horner.lean`、`HornerSound.lean`），由 `Tree.join` 合并；证明闭包中不含自定义元编程、策略语法或 `addAlias` 别名。开发中没有未导入的历史生成器：`lean/FormalChemResearch/EnzymeCRNT/` 下的全部模块均参与构建。

---

## 五、学术意义与快速导读路线

### 学术意义与开放延伸（§4，p. 11）

1. **网络无关的失稳提升基础设施**：`Lifting.lean`、`Singular.lean`（实 Lyapunov 见证的块剪切奇异摄动提升）与 `Instability.lean`、`Flow.lean`、`Baire.lean`（单鼓包 Baire 逆向流非收敛定理）均不依赖转化循环结构，可直接迁移至一般底物超图与多位点修饰网络。需要说明的是，Theorem 1 严格按原猜想证明了不收敛前向轨迹的存在性，而在任意 $m \ge 4$ 部分共享循环中进一步证明**稳定极限环**的存在性仍是值得探索的开放问题。
2. **多项式正性证书的代数压缩**：400 个证书分片模块（15,071 行）占据全部 22,664 行中的相当比例；鉴于 $B(\mathbf{p})$ 在单项式基下全非负，在支路变量 $(L_1, L_2, U, V, X, Y)$ 中探索结构化因式分解或非负电路和（SONC）表示，有望在不削弱内核信任边界的前提下将证书规模与编译时间压缩多个数量级。
3. **正部频域同伦范式**：将反应雅可比特征多项式拆分为无条件稳定的正部 $g^+(s)$ 与局域负反馈扰动，结合边界同伦与根交错，把高次 Routh–Hurwitz 行列式（16 参数下齐次次数分别为 $\deg \Delta_4 = 10$、$\deg \Delta_5 = 15$、$\deg \Delta_6 = 21$）降维为上根 $u_+$ 处的单条标量不等式，有望推广至更高位点的分布磷酸化级联。

### 快速导读路线（严格对应 19 页 [main.pdf](paper/main.pdf)）

| 阅读目标 | 论文对应章节与页码（`main.pdf`） | 对应 Lean 4 模块（`lean/FormalChemResearch/EnzymeCRNT/`） |
| :--- | :--- | :--- |
| 10 分钟把握两项猜想动机、定理陈述与证明总览 | Abstract（p. 1）、§1（pp. 2–3，Theorem 1 与 Theorem 2 在 p. 3，Remark 3 在 p. 4） | `JoshiNguyen.lean`、`Vassena.lean` |
| 精读 Part I 模型构造、平衡态唯一性与必要性证明 | §2.1–§2.2（pp. 3–5） | `Cycle.lean`、`Networks.lean`、`Flux.lean`、`Conservation.lean`、`Existence.lean`、`Equilibrium.lean`、`Convergence.lean`、`Uniform.lean`、`Boundary.lean`、`Independent.lean`、`Descent.lean` |
| 精读 Part I 实 Lyapunov 提升与单鼓包 Baire 逆向流 | §2.3（pp. 5–7） | `Lyapunov.lean`、`Lifting.lean`、`Triple.lean`、`Blocks.lean`、`BlockEnergy.lean`、`FastChain.lean`、`Instability.lean`、`Flow.lean`、`Baire.lean`、`JoshiNguyen.lean` |
| 精读 Part II 网络到矩阵约化、动力学假设与网络 Hurwitz 推论 | §3.2（pp. 7–8，Proposition 5 与 Corollary 6 在 p. 8） | `Dual.lean`、`Response.lean`、`Steady.lean`、`Power.lean`、`NetworkStability.lean` |
| 精读 Part II 16 维雅可比、双支路稳定与 $v_6$ 同伦约化 | §3.1、§3.3–§3.4（pp. 7–10，Proposition 7(2) 在 p. 9，Proposition 8 在 p. 10） | `Spectrum.lean`、`Determinant.lean`、`StabilityReduction.lean`、`Interlacing.lean`、`Homotopy.lean`、`Pointwise.lean`、`Cubic.lean` |
| 精读 Part II 34 面 / 17 射线树与带多项式归约 | §3.5–§3.6（pp. 10–11）；带证书细节见 Appendix B.1（pp. 13–15） | `Faces.lean`、`Affine.lean`、`Recession.lean`、`Reflected.lean`、`Reflection.lean`、`HalfTree.lean`、`Certified.lean`、`Envelope.lean`、`Horner.lean`、`HornerSound.lean`、`ProductValue.lean`、`RegionCheck.lean`、`Vassena.lean` |
| 核对模块清单、声明索引、公理审计与信任边界 | Appendix A（p. 12）、Appendix B（pp. 13–17，Tables 1–2 在 p. 14，Table 3 与 Table 4 在 p. 15，Figure 2 在 p. 13） | [`scripts/verify.py`](../../scripts/verify.py)、[`scripts/verify_axioms.sh`](../../scripts/verify_axioms.sh)、`Audit.lean`、`ShardAudit.lean` |
| 方法学讨论、AI 协助披露、复现命令与参考文献 | §4（p. 11）、AI-assistance statement（p. 12）、Appendix A（p. 12）、Appendix B（pp. 13–17）、Appendix C（pp. 17–18）、References（pp. 18–19） | — |
