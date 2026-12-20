# 酶催化反应网络稳定性与振荡猜想研究报告

- **涉及问题**：
  1. **Joshi–Nguyen Conjecture 9.1**：Badal Joshi & Tung D. Nguyen, `arXiv:2611.02523v1`（2026-11-02），Section 9, Conjecture 9.1
  2. **Vassena Conjecture 3.1**：Nicola Vassena, `arXiv:2608.27081v2`（2026-09-14），Section 3, Conjecture 3.1（p. 8 与 p. 24）


---

## 1. 摘要与成果总览

本工作对酶催化化学反应网络理论（Chemical Reaction Network Theory, CRNT）中的两项近期开放猜想完成了完整数学证明与 Lean 4 内核形式化验证。两项猜想均已在 Lean 4.36.0 中证毕，零自定义公理，全部顶层定理的传递公理闭包仅为标准经典逻辑与商类型公理 `[propext, Classical.choice, Quot.sound]`。

1. **Joshi–Nguyen Conjecture 9.1已获完整解决并完成 Lean 4 充要定理形式化**：原论文证明了全环长的必要性方向及环长 $m \le 3$ 的充分性方向，将全部 $m \ge 4$ 的充分性留作开放猜想。本工作提出一套不依赖复特征值求解、高阶 Routh–Hurwitz 行列式、Hopf 分岔定理及局部稳定流形定理的代数-拓扑证明路线，统一解决了全部 $m \ge 1$ 的充分方向，并将必要性方向与正相容类内唯一正稳态定理一并形式化，得到对全部 $m \ge 1$、$r \ge 0$ 及任意酶分配 $\sigma : \mathrm{Fin}\,m \to \mathrm{Option}\,(\mathrm{Fin}\,r)$ 成立的完整 `↔` 充要定理 `joshi_nguyen_conjecture_9_1_iff`（7 个模块共 4,340 行）。本次修订已将顶层定理的非收敛轨线构造升级到 `ClosedCompatClass`（闭合相容类，覆盖边界初值情形），同时在充分方向保持严格正的正向轨线。

2. **Vassena Conjecture 3.1已获完整解决并完成全 16 维无条件 Lean 4 形式化**：在无需质量作用约束（MA1/MA2）的独立正参数设定下，对任意 $\mathbf{p} \in \mathbb{R}_{>0}^{16}$，证明了 $\det G_{\mathrm{red}}(\mathbf{p}) > 0 \implies G_{\mathrm{red}}(\mathbf{p})$ Hurwitz 稳定。顶层定理 `vassena_conjecture_3_1`、`vassena_conjecture_3_1_eigenvalue`、`vassena_conjecture_3_1_R_uPlus_ge_N6` 在 `VassenaConj31.lean` 中证毕。证明采用「$g^+(s)$ 无条件稳定 + $v_6$-同伦约化至单一上根不等式 $N_6 \le R(u_+)$ + 64 分片纯内核带多项式证书」的混合路线，最终将整个猜想归结为单一带多项式非负不等式并在 Lean 内核中完全验证（Vassena 为全部 85 个导入证明模块中的 78 个：核心 14 模块 33,038 行 + 64 分片 230,602 行）。

### 表 1：成果总览

下表按模块逐项列明两项猜想的证明组成、对应文件与锁定提交。全部条目均为 Lean 内核已证。

| 课题 | 命题 / 证明组成 | 对应文件 / 顶层定理 | 规模 / 锁定提交 |
| :--- | :--- | :--- | :--- |
| **Joshi–Nguyen** | 任意 $m \ge 1$、任意酶分配 $\sigma$ 下每个正相容类存在唯一正平衡态 | `CycleNetwork.lean`<br>`cycleNetwork_existsUnique_posEquilibrium` | 1,502 行<br>`c71b001e` |
| **Joshi–Nguyen** | Conjecture 9.1 充分方向（全部 $m \ge 1$：存在某酶催化至少两步且非全环 $\implies$ 存在不收敛于唯一正稳态的正向全局轨线） | `MatrixLifting.lean` (454)<br>`LyapunovInstability.lean` (400)<br>`LyapunovLifting.lean` (943)<br>`JoshiNguyenConj91.lean` (94) | `c71b001e` |
| **Joshi–Nguyen** | 必要方向（持久性、单酶全环 Horn–Jackson 熵收敛、每酶至多一步通量传播收敛）及 `ClosedCompatClass` 完整 `↔` 充要定理 | `CycleConvergence.lean` (897)<br>`JoshiNguyenConj91Full.lean` (50)<br>`joshi_nguyen_conjecture_9_1_iff` | `d1ce084a`<br>`35cc6987` |
| **Vassena** | 15 维双边界超平面（$v_6=0$、$y_{12}=0$）无约束 Hurwitz 稳定；全 16 维正部多项式 $g^+(s)$ 无条件 Hurwitz 稳定 | `VassenaBoundary15D.lean` (463)<br>`VassenaGPlus16D.lean` (383) | `02e744d5`<br>`69e48fd8` |
| **Vassena** | 16 维混合约化：$P_5 N_6 > P_6 N_5$、$\mathfrak{c}_3\Delta_2 > \mathfrak{c}_1^2\mathfrak{c}_4$、$g^+$ 根交错、纯虚根频率定位、$v_6$-同伦将全 16 维稳定性约化到单一上根不等式 $N_6 \le R(u_+)$ | `VassenaReduction16D.lean` (1,372) | `9fb9213f` |
| **Vassena** | `CorePositive` 全 1,024 坐标面稳定、$b_4=b_{10}=0$ 立方积基例 $4N_6 \le R(u_+)$、非严格同伦、二变量仿射对 / 回退射线归纳 | `VassenaFaceCore16D.lean` (1,316) | `648d1367` |
| **Vassena** | 稀疏多项式引擎、9 条回退射线证书、4 个叶证书、$(G_{\mathrm{red}}\,p).\det = \mathfrak{c}_6\,p$、34 面 / 17 射线对称递归树装配与带 / 非带互补拆分 | `VassenaPolyEngine.lean` (1,073)<br>`VassenaRayCerts16D.lean` (581)<br>`VassenaLeafCerts16D.lean` (567)<br>`VassenaHalfTree16D.lean` (376) | `7d67c844`<br>`d3cebd1d`<br>`0678aaa1` |
| **Vassena** | 64 分片纯内核带多项式证书 $D_0^+ + W_0(P_6 - 6N_6) \ge 0$（1,710,855 项展开，0 负项）与最终无条件装配 | `VassenaBandFast*`、`VassenaBandShard00..63.lean`、`VassenaBandCert16D.lean`、`VassenaConj31.lean`<br>`vassena_conjecture_3_1` | `77324b9f`<br>`8e679ace` |

> **公理依赖**：全部 85 个导入证明模块中，84 个逐文件显式声明 `set_option autoImplicit false`（`VassenaBandFastSemantics.lean` 亦已实测通过 `-DautoImplicit=false -DrelaxedAutoImplicit=false` 独立编译），19 个核心模块另逐文件显式声明 `set_option relaxedAutoImplicit false`；经 Lean 内核传递公理审计（`Lean.collectAxioms` / `#print axioms`），`joshi_nguyen_conjecture_9_1_iff` 与 `vassena_conjecture_3_1` 等全部顶层定理仅依赖 `[propext, Classical.choice, Quot.sound]`。

---

## 2. Joshi–Nguyen（Joshi–Nguyen Conjecture 9.1）完整证明与 Lean 4 形式化架构

### 2.1 问题陈述与形式化网络模型

Badal Joshi 与 Tung D. Nguyen 在 `arXiv:2611.02523v1`（Section 9, Conjecture 9.1）中针对由 Henri–Michaelis–Menten（HMM）模块实现的底物转化循环 $X_1 \to X_2 \to \dots \to X_m \to X_1$（允许部分或全部步骤为无酶反应）提出如下充要猜想：

> **Conjecture 9.1 (Joshi & Nguyen, 2026).** 在允许无酶反应的 HMM 转化循环上，存在某组严格正速率常数与某个正化学计量相容类容许一条不收敛于该类正稳态的正向轨线，当且仅当存在某一种酶催化至少两个反应步但并非催化全部反应步。

在 `Conjectures/EnzymeCRNT/CycleNetwork.lean` 中，固定环长 $m \ge 1$、酶物种数 $r \ge 0$ 及酶分配映射 $\sigma : \mathrm{Fin}\,m \to \mathrm{Option}\,(\mathrm{Fin}\,r)$，直接复用 `Chemlib.Kinetics.ReactionNetwork` 构建精确质量作用动力学模型 `cycleNetwork m r hm σ`：
- **物种集** `CycleSpecies m r`：底物 `sub i`（$X_i$，$i \in \mathrm{Fin}\,m$）、游离酶 `enz a`（$E_a$，$a \in \mathrm{Fin}\,r$）及反应专有中间复合物 `cmp i`（$C_i$，$i \in \mathrm{Fin}\,m$）。
- **反应模块** `CycleRxn m`：对每一步 $i \in \mathrm{Fin}\,m$ 包含可逆结合 `bind i`、解离 `unbind i` 与不可逆催化生成 `cat i` 三个基元通道：
  - 当 $\sigma(i) = \mathrm{some}\,a$（有酶步）时，模块为 $X_i + E_a \rightleftharpoons C_i \to X_{(i+1)\bmod m} + E_a$；
  - 当 $\sigma(i) = \mathrm{none}$（无酶 HMM 步，对应原文 $\sigma_i = 0, e_0 = 1$）时，省略游离酶因子，模块为 $X_i \rightleftharpoons C_i \to X_{(i+1)\bmod m}$。
- **质量作用动力学**：动力学方程完全由 `Chemlib.Kinetics.ReactionNetwork.massActionVF` 生成（未手写替代 ODE），包括 $m=1$（产物的化学计量复合体与反应物向量重合）及 $m=2$ 等退化环长均与基元通道求和严格一致。

**对任意酶分配的严格推广**：本工作形式化的 `joshi_nguyen_conjecture_9_1_iff` 对**任意** $\sigma : \mathrm{Fin}\,m \to \mathrm{Option}\,(\mathrm{Fin}\,r)$ 成立，不要求 $\sigma$ 映满 $\mathrm{Fin}\,r$（即允许 $\mathrm{Fin}\,r$ 中存在未被使用的酶标号）。这是原论文「酶分配满射到 $\mathrm{Fin}\,r$」约定的严格推广：共享判据 $\exists a,\; 2 \le |\{i \mid \sigma(i) = \mathrm{some}\,a\}| < m$ 自动忽略未被使用的酶标号，故本定理按原论文满射约定取 $\sigma$ 时即逐字蕴含原猜想。

最终在 `JoshiNguyenConj91Full.lean` 中完成证明的顶层充要定理签名如下（已升级到 `ClosedCompatClass`，唯一性合取项为显式写出以对齐猜想措辞）：

```lean
theorem joshi_nguyen_conjecture_9_1_iff
    (m r : ℕ) (hm : 0 < m) (σ : Fin m → Option (Fin r)) :
    (∃ (k : Chemlib.Kinetics.Rates (CycleNetwork.CycleRxn m)),
      Chemlib.Kinetics.PosRates k ∧
      ∃ (xStar : CycleNetwork.CycleSpecies m r → ℝ),
        (CycleNetwork.cycleNetwork m r hm σ).IsPosEquilibrium k xStar ∧
        (∀ y, (CycleNetwork.cycleNetwork m r hm σ).PosCompatClass xStar y →
          (CycleNetwork.cycleNetwork m r hm σ).IsPosEquilibrium k y → y = xStar) ∧
        ∃ (x₀ : CycleNetwork.CycleSpecies m r → ℝ)
          (x : ℝ → CycleNetwork.CycleSpecies m r → ℝ),
          (CycleNetwork.cycleNetwork m r hm σ).ClosedCompatClass xStar x₀ ∧
          Chemlib.Dynamics.IsGlobalForwardSolution
            ((CycleNetwork.cycleNetwork m r hm σ).massActionVF k) x₀ x ∧
          (∀ t ≥ 0, (CycleNetwork.cycleNetwork m r hm σ).ClosedCompatClass xStar (x t)) ∧
          ¬ Filter.Tendsto x Filter.atTop (nhds xStar))
    ↔
    (∃ a : Fin r,
      2 ≤ (Finset.univ.filter fun i => σ i = some a).card ∧
      (Finset.univ.filter fun i => σ i = some a).card < m)
```

升级到 `ClosedCompatClass` 的要点有二。其一，**必要方向覆盖边界初值，充分方向仍给出严格正见证**：非收敛轨线的初值与全时轨迹归属采用闭合（允许边界）相容类，完整对应原论文 §3、§9 的正相容类定义。其二，必要方向经由 Lemma 5.11（`CycleConvergence.solution_pos_of_closedCompatClass`）保证：对闭合相容类内任一正平衡态的全局正向解，在所有严格正时刻轨迹严格正（即便初值位于边界），再配合 `cycleNetwork_global_convergence_of_not_shared_closed` 导出全局收敛；而充分方向仍输出严格正的正向轨线（由 `IsPos` 弱化为闭合类成员资格，见 `JoshiNguyenConj91Full.lean` 末尾的坐标级弱化）。唯一正平衡态由 `cycleNetwork_existsUnique_posEquilibrium` 提供，并作为显式合取项写入充要定理左侧，与原猜想「不收敛于该类正稳态」的措辞逐字对齐。

### 2.2 充分方向：代数块剪切 Lyapunov 提升与 Baire 反向流非收敛证明

原论文在 $m=3$ 时依赖六阶 Routh–Hurwitz 行列式、Liu 判据及区间算术逐例验证 $(1,1,2)$ 与 $(1,1,0)$ 的超临界 Hopf 分岔，对 $m=4$ 的 11 类失稳模式仅给出随机采样数值谱证据，且在任意高维 $m \ge 4$ 下缺乏从三步环提升至长环的通用机制。此外，在形式化环境中若走经典「正实部特征值 $\implies$ Hartman–Grobman / 不稳定或稳定流形定理 $\implies$ 存在非收敛轨线」路线，需跨越复特征谱摄动与有限维光滑流形不变流形理论的高额形式化成本。

本工作设计了一条纯实对称矩阵代数结合度量空间拓扑的构造性证明路线，分为四个正交层次：

1. **基例 $m=3, \sigma=(1,1,0)$ 的精确整数 Lyapunov 内核认证（`MatrixLifting.lean`）**：
   不求任何特征值，直接定义矩阵对 $(J, P)$ 构成 **Lyapunov 失稳见证**（`IsLyapunovWitness J P`）：$P^\top = P$，存在强制常数 $\alpha > 0$ 使 $J^\top P + P J \succeq \alpha I$（严格正定），且存在向量 $v$ 使 $\langle v, P v \rangle > 0$（$P$ 具有严格正二次型方向，从而 $J$ 必有开右半平面谱）。在基例 $m=3, \sigma=(1,1,0)$ 的显式有理平衡态（$x=(1/2, 50, 10)$, $e_0 = 1/20$, $\lambda = 50$, $k^- = (1/2, 1/2, 1/2)$, $k = (5/2, 100, 5)$）处，针对 $5\times 5$ 约化 Jacobian $J_0$ 求解线性 Lyapunov 方程 $J_0^\top P_0 + P_0 J_0 = I_5$，得到精确有理对称矩阵 $P_0$ 且满足 $(P_0)_{00} > 0$。清分母后化为 $5\times 5$ 整数矩阵乘法恒等式，由 Lean 内核 `decide +kernel` 直接验证（`base_m3_isLyapunovWitness`）。

2. **快步插入块剪切提升与二值环按环长归纳（`MatrixLifting.lean`, `LyapunovLifting.lean`）**：
   考虑仅含一种共享酶与无酶步的二值分配 $\tilde{\sigma} : \mathrm{Fin}\,m \to \mathrm{Option}\,(\mathrm{Fin}\,1)$（满足 $2 \le |\{i \mid \tilde{\sigma}(i) = \mathrm{some}\,0\}| < m$，由此自动推出 $m \ge 3$）。从 $m-1$ 步环提升至 $m$ 步环时，在下标 $0$ 处插入一个时间尺度为 $\varepsilon^{-1}$（$\varepsilon \to 0^+$）的快步（当共享步数 $\ge 3$ 时拆出一个共享步，否则拆出一个无酶步；借由环旋转不变性 `rotated_witness_iff` 可归约至首位置）。此时 $(2m-1)\times(2m-1)$ 约化 Jacobian 呈精确奇异摄动分块形式：
   $$J(\varepsilon) = \begin{pmatrix} A & \varepsilon^{-1} B_{-1} + B_0 \\ C & \varepsilon^{-1} F(\lambda) + D_0 \end{pmatrix}, \qquad F(\lambda) = \begin{pmatrix} -2\lambda & 1 \\ 2\lambda & -2 \end{pmatrix}\; (\lambda > 0),$$
   其中 Schur 补 $A - B_{-1} F(\lambda)^{-1} C$ 恰等于 $(m-1)$ 步子环的约化 Jacobian $J_{\mathrm{small}}$。对快块 $F(\lambda)$，本工作给出满足 $F(\lambda)^\top P_F(\lambda) + P_F(\lambda) F(\lambda) = I_2$ 的显式有理对称矩阵（对任意 $\lambda > 0$ 由 `field_simp; ring` 一步认证）：
   $$P_F(\lambda) = -\frac{1}{8\lambda(\lambda+1)} \begin{pmatrix} 4\lambda^2 + 2\lambda + 4 & 4\lambda^2 + 2 \\ 4\lambda^2 + 2 & 4\lambda^2 + 2\lambda + 1 \end{pmatrix}.$$
   施加显式可逆上三角块剪切变换 $T = \begin{pmatrix} I & -B_{-1} F(\lambda)^{-1} \\ 0 & I \end{pmatrix}$ 消去右上角 $O(\varepsilon^{-1})$ 主项后，取分块对角矩阵 $\widetilde{P} = \mathrm{diag}(P_{\mathrm{small}}, P_F(\lambda))$ 并拉回 $P(\varepsilon) = (T^{-1})^\top \widetilde{P} T^{-1}$，由 Young 不等式证得对充分小 $\varepsilon > 0$ 保持 `IsLyapunovWitness`（`isLyapunovWitness_block_shear`, `hasCycleLyapunovWitness_binary`）。

3. **过量酶解耦摄动（`LyapunovLifting.lean`）**：
   对任意多酶分配 $\sigma : \mathrm{Fin}\,m \to \mathrm{Option}\,(\mathrm{Fin}\,r)$，设酶 $a_0$ 满足 $2 \le |\{i \mid \sigma(i) = \mathrm{some}\,a_0\}| < m$。将其余所有酶 $a \neq a_0$ 投影为无酶步得到二值分配 $\tilde{\sigma}$。固定 $\tilde{\sigma}$ 的平衡浓度 $(x^*, c^*, e_{a_0}^*)$ 与 $(k^-, k)$，对每个其余酶 $a \neq a_0$ 令游离酶平衡态 $e_a^* = M > 0$，并将受 $a$ 催化步骤的结合速率缩放为 $k_i^+ = \tilde{k}_i^+ / M$。此时有效结合因子 $k_i^+ e_a^* = \tilde{k}_i^+$ 恒等不变，正平衡态被精确保持，而约化 Jacobian 满足精确仿射摄动关系 $J_\sigma(M) = J_{\tilde{\sigma}} + \frac{1}{M} K$（其中 $K$ 与 $M$ 无关，仅收集 $\partial \phi_i / \partial e_a$ 交叉项）。取充分大 $M$ 即可由 `isLyapunovWitness_affine_perturbation` 将 Lyapunov 见证无损传递至任意酶分配 $\sigma$（`hasCycleLyapunovWitness_of_shared`）。

4. **抽象 Lyapunov–Baire 不收敛定理（`LyapunovInstability.lean`）**：
   在有界正向不变开集 $\Omega \subset \mathbb{R}^{2m-1}$ 上，为证明具备 `IsLyapunovWitness J P` 的 $C^1$ 平衡点 $u^* \in \Omega$ 必存在不收敛于 $u^*$ 的正向轨线（无需构造稳定流形余集）：
   - 取半径覆盖 $\overline{\Omega}$ 的单一全局光滑截断函数 `bump : ContDiffBump 0`，定义紧支集 $C^1$ 向量场 $G(y) = \mathrm{bump}(y)\,F(y)$。$G$ 在全空间全局 $L$-Lipschitz 且有界，在 $\Omega$ 上与原约化向量场 $F$ 完全重合，故正向流映射 $a \mapsto \Phi(t, a)$ 在 $\Omega$ 上连续。
   - 反设 $\Omega$ 内所有初值均满足 $\Phi(t, a) \to u^*$（$t \to +\infty$）。选取局部线性化余项受控的小闭球 $\overline{B_\delta(u^*)} \subset \Omega$，在完备度量空间 $\overline{B_{\delta/2}(u^*)}$ 中定义闭集列 $K_n = \{a \in \overline{B_{\delta/2}(u^*)} \mid \forall t \ge n,\; \Phi(t, a) \in \overline{B_\delta(u^*)}\}$。由 Baire 范畴定理知存在某个 $K_N$ 含非空开球 $B_r(x_0) \subset \Omega$。
   - 令 $w_0 = \Phi(N, x_0)$。对 $w_0$ 邻域 $B_\eta(w_0)$（$\eta = \frac{1}{2} r e^{-LN}$）内的任意点 $w$，沿全局 Lipschitz 反向方程 $\dot{y} = -G(y)$ 积分时间 $N$，由 Grönwall 不等式知终点 $x = y(N) \in B_r(x_0) \subset K_N$；再由 $G$-解的唯一性知 $\Phi(N, x) = w$，从而从 $B_\eta(w_0)$ 内每一点出发的正向轨线在全部 $t \ge 0$ 均永久停留在小闭球 $\overline{B_\delta(u^*)}$ 内。
   - 取 $w_1 = w_0$ 与沿 $P$-正方向微扰的 $w_2 = w_0 + \mu v \in B_\eta(w_0)$，两条正向轨线之差 $z(t) = u_2(t) - u_1(t)$ 在 $\overline{B_\delta(u^*)}$ 内满足二次型微分不等式 $\frac{\mathrm{d}}{\mathrm{d}t}\langle z(t), P z(t)\rangle \ge \frac{\alpha}{2}\|z(t)\|^2$ 及初值 $\langle z(0), P z(0)\rangle > 0$，导出二次型随 $t \to +\infty$ 线性发散至 $+\infty$，与 $\overline{B_\delta(u^*)}$ 的有界性矛盾（`exists_nonconvergent_of_lyapunov_clm`）。

### 2.3 必要方向与基础动力学性质

1. **化学计量基、全局正向解与全类唯一正稳态（`CycleNetwork.lean`）**：
   显式构造 `stoichSubspace` 的 $2m-1$ 个线性无关生成元（$m$ 个结合反应向量 `rxnVec (bind i)` 与 $m-1$ 个底物净转移向量 `rxnVec (bind i) + rxnVec (cat i)`），证明 `PosCompatClass xStar y` 等价于严格正性加上底物总守恒量 $S(y) = \sum_i (x_i + c_i)$ 与各酶总守恒量 $T_a(y) = e_a + \sum_{\sigma(i)=\mathrm{some}\,a} c_i$ 相等（`posCompatClass_iff`）。由守恒量正性导出一致坐标上界，证明任意正初值全局正向解的存在性与正不变性；再由共同催化通量参数化 $\lambda \in (0, \lambda_{\max})$ 下 $S(\lambda)$ 的连续严格递增性与介值定理证明每个正相容类存在唯一正平衡态（`cycleNetwork_existsUnique_posEquilibrium`）。

2. **Lemma 5.11 与边界初值的严格正化（`CycleConvergence.lean`）**：
   证明闭合相容类紧致且解的导数一致有界（`closedCompatClass_compact`, `solution_closedCompatClass_boundedSpeed`）。Lemma 5.11（`solution_pos_of_closedCompatClass`）表明：对正平衡态闭合相容类内的全局正向解，在任意严格正时刻 $t > 0$ 轨迹的所有坐标严格为正——即便初值位于边界（某坐标为零）。证明要点是：若某坐标在 $t$ 处取零，则该坐标在闭合相容类的非负约束下于 $t$ 取局部极小，导数为零，结合该坐标为零时的驻定性排除边界耗尽。由此 `solution_posCompatClass_of_closedCompatClass` 将闭合类内轨迹在正时刻纳入严格正相容类。

3. **边界聚点严格正性（持久性，`CycleConvergence.lean`）**：
   针对任意正向轨线的任意 $\omega$-极限聚点 $p$，利用上下极限聚点处切向导数归零引理（`deriv_eq_zero_at_limsup_cluster`, `deriv_eq_zero_at_liminf_cluster`）排除游离酶或底物-中间体子集的边界耗尽，证明所有聚点在全部物种坐标上严格为正（`cycleNetwork_clusterPoint_isPos`）。

4. **无部分酶共享时的两类全局收敛定理（`CycleConvergence.lean`）**：
   当不存在满足 $2 \le |\{i \mid \sigma(i) = \mathrm{some}\,a\}| < m$ 的酶时，逻辑上恰分为两种互补情形（`cycleNetwork_global_convergence_of_not_shared`，闭合类版本 `cycleNetwork_global_convergence_of_not_shared_closed`）：
   - **单酶催化全环**（$\exists a,\; \forall i,\; \sigma(i) = \mathrm{some}\,a$）：此时网络弱可逆且正平衡态均为复平衡态（complex-balanced）。构造 Horn–Jackson 相对熵函数 $\sum_s \big(u_s (\ln(u_s / x_s^*) - 1) + x_s^*\big)$，证明其沿轨线单调不增且耗散率在正点处为零当且仅当该点为平衡态，结合持久性与稳态唯一性证得全局收敛（`global_convergence_of_all_same_enzyme`）。
   - **每种酶至多催化一步**（$\forall a,\; |\{i \mid \sigma(i) = \mathrm{some}\,a\}| \le 1$）：各反应模块间无共享酶耦合。通过构造相对于平衡态的归一化偏离包络函数，利用极值点导数归零性质沿有向环逐站传播相等关系，证明任意 $\omega$-极限聚点必为该相容类的唯一正平衡态，从而全轨线收敛（`global_convergence_of_at_most_one_per_enzyme`）。

### 2.4 Joshi–Nguyen Lean 4 模块清单与依赖关系

```
Mathlib ──► MatrixLifting.lean (454 行) ─────────────────────────┐
                                                                 ▼
Chemlib ──► CycleNetwork.lean (1,502 行) ──────► LyapunovLifting.lean (943 行)
   │                    │                                        │
   │                    ├───────────────────────────┬────────────┘
   │                    ▼                           ▼
   ├──► LyapunovInstability.lean (400 行) ──► JoshiNguyenConj91.lean (94 行)
   │                                                │
   └──► CycleConvergence.lean (897 行) ─────────────┴──► JoshiNguyenConj91Full.lean (50 行)
```

Joshi–Nguyen 共 7 个模块、4,340 行（`CycleNetwork` 1,502；`MatrixLifting` 454；`LyapunovInstability` 400；`LyapunovLifting` 943；`JoshiNguyenConj91` 94；`CycleConvergence` 897；`JoshiNguyenConj91Full` 51）。

---

## 3. Vassena（Vassena Conjecture 3.1）完整 16 维 Lean 4 证明架构

### 3.1 问题陈述与顶层定理

Nicola Vassena 在 `arXiv:2608.27081v2`（Section 3, Conjecture 3.1，p. 8 与 p. 24）中研究双位点分配磷酸化（distributive dual futile cycle）网络在一般单调动力学下的 $6\times 6$ 约化 Jacobian 矩阵：

$$
G_{\mathrm{red}}(\mathbf{p}) =
\begin{pmatrix}
0 & 0 & -u_3 & 0 & y_{12} & 0\\
0 & 0 & 0 & v_6 & 0 & -x_9\\
a & 0 & -a-e_1-u_2-u_3 & -e_1 & 0 & 0\\
-b_4 & -b_4 & -e_4 & -b_4-e_4-v_5-v_6 & -b_4 & 0\\
-b_{10} & -b_{10} & 0 & -b_{10} & -b_{10}-f_{10}-y_{11}-y_{12} & -f_{10}\\
0 & c & 0 & 0 & -f_7 & -c-f_7-x_8-x_9
\end{pmatrix},
$$

其中 $\mathbf{p} = (a, b_4, b_{10}, c, e_1, e_4, f_7, f_{10}, u_2, u_3, v_5, v_6, x_8, x_9, y_{11}, y_{12}) \in \mathbb{R}_{>0}^{16}$ 为 16 个相互独立的严格正偏导参数。记特征多项式为：

$$
g_{\mathrm{red}}(s) = \det(sI_6 - G_{\mathrm{red}}) = s^6 + \mathfrak{c}_1 s^5 + \mathfrak{c}_2 s^4 + \mathfrak{c}_3 s^3 + \mathfrak{c}_4 s^2 + \mathfrak{c}_5 s + \mathfrak{c}_6, \qquad \mathfrak{c}_6 = \det G_{\mathrm{red}}.
$$

其中 $\mathfrak{c}_1,\dots,\mathfrak{c}_4$ 展开系数全为正，而 $\mathfrak{c}_5 = P_5 - N_5$、$\mathfrak{c}_6 = P_6 - N_6$ 含有仅由 $(v_6, y_{12})$ 耦合产生的负项：

$$
N_5 = v_6 y_{12} (b_4 c f_{10} + a b_{10} e_4), \qquad
N_6 = v_6 y_{12} \big(L_1 b_4 c f_{10} + L_2 a b_{10} e_4 + a c e_4 f_{10}\big),
$$

这里 $L_1 = a + e_1 + u_2 + u_3$，$L_2 = c + f_7 + x_8 + x_9$。原论文仅在满足两条质量作用双曲约束（MA1、MA2）的 14 维子流形上证明了相应 Hurwitz 条件，而在一般单调动力学的全 16 维正参数域上提出如下猜想：

> **Conjecture 3.1 (Vassena, 2026).** 对任意 $\mathbf{p} \in \mathbb{R}_{>0}^{16}$，若 $\mathfrak{c}_6(\mathbf{p}) = \det G_{\mathrm{red}}(\mathbf{p}) > 0$，则 $G_{\mathrm{red}}(\mathbf{p})$ 是 Hurwitz 稳定的（全部特征值满足 $\operatorname{Re}(s) < 0$）。

本工作在全 16 维独立正参数域上无条件证明了该猜想，并在 Lean 4.36.0 内核中完成验证。顶层定理位于 `VassenaConj31.lean`：

```lean
theorem vassena_conjecture_3_1 (p : Params) (hp : AllPositive p) (hdet : 0 < (G_red p).det) :
    ∀ s : ℂ, charPolyComplex p s = 0 → s.re < 0

theorem vassena_conjecture_3_1_eigenvalue (p : Params) (hp : AllPositive p)
    (hdet : 0 < (G_red p).det) :
    ∀ μ : ℂ, Module.End.HasEigenvalue ((G_red p).map Complex.ofReal).toLin' μ → μ.re < 0

theorem vassena_conjecture_3_1_R_uPlus_ge_N6 (p : Params) (hp : CorePositive p)
    (hc6 : 0 ≤ c6 p) : N6 p ≤ R p (uPlus p)
```

### 3.2 完整 16 维证明架构（五个层次）

证明采用频域稳定基底 $g^+(s)$ 加 $v_6$-同伦约化、再加一条纯内核带多项式证书的混合路线，自上而下分为五个层次。

**层次一：边界与正部稳定基底（`VassenaBoundary15D.lean` 463 行、`VassenaGPlus16D.lean` 383 行）**

- 15 维双边界稳定性：无需任何质量作用约束，在令 $v_6 = 0$（`PositiveExceptV6`）或 $y_{12} = 0$（`PositiveExceptY12`）的两条 15 维边界超平面上（此时 $N_5 = N_6 = 0$，负反馈交叉环路被单侧截断），证明 $G_{\mathrm{red}}$ 严格 Hurwitz 稳定且 $\det G_{\mathrm{red}} > 0$（`vassena_v6_zero_hurwitz_stable`、`vassena_y12_zero_hurwitz_stable`、`vassena_v6_zero_det_pos`、`vassena_y12_zero_det_pos`）。证明将双位点网络分解为两个对称单分支对象 `Branch`，对 $v_6 = 0$ 给出精确因式分解
  $$g_{\mathrm{red}}(s)\big|_{v_6=0} = h_1(s) h_2(s) + b_4 k_1(s) h_2(s) + b_{10}\big(k_2(s) h_1(s) + y_{12} p_2(s) t_1(s)\big),$$
  在闭右半平面上由分支有理比值的半平面定位与叉积正性排除零点，再借网络置换对称性 `swapParams` 导出 $y_{12} = 0$ 边界。
- 全 16 维正部多项式 $g^+(s)$ 的无条件 Hurwitz 稳定性：对 $\mathbf{p} \in \mathbb{R}_{>0}^{16}$（`AllPositive p`），去掉负项后的正部六次多项式
  $$g^+(s) := \det(sI_6 - G_{\mathrm{red}}) + N_5 s + N_6 = s^6 + \mathfrak{c}_1 s^5 + \mathfrak{c}_2 s^4 + \mathfrak{c}_3 s^3 + \mathfrak{c}_4 s^2 + P_5 s + P_6$$
  在闭右半平面无零点（`vassena_gPlus_nonzero_closedRHP`、`vassena_gPlus_hurwitz_stable`）。证明认证全 16 维五项双分支恒等式 `gPlusComplex_eq_branch`，并对两个交叉项 $q_1, q_2$ 作相对定向分析（`cross_of_opposite_im`），选取主幅角较大者为分离基准轴排除闭右半平面零点。

**层次二：16 维混合约化（`VassenaReduction16D.lean` 1,372 行）**

在 `det G_red > 0` 前提下，将全 16 维 Hurwitz 稳定性约化为单一上根不等式 $N_6 \le R(u_+)$（$u_+$ 为相关二次式的较大根，`uPlus`）。该层证明：斜率不等式 $P_5 N_6 > P_6 N_5$、系数不等式 $\mathfrak{c}_3 \Delta_2 > \mathfrak{c}_1^2 \mathfrak{c}_4$、$g^+(s)$ 的根交错性质、任意纯虚根的频率定位，以及 $v_6$-同伦约化——沿 $v_6$ 参数将全 16 维 Hurwitz 稳定性连续形变到层次一已证的稳定基点，纯虚根穿越被频率定位与上根不等式排除，从而把问题归结到 $0 \le \mathfrak{c}_6$ 下的单一不等式 $N_6 \le R(u_+)$。

**层次三：面稳定与归纳核（`VassenaFaceCore16D.lean` 1,316 行）**

在 `CorePositive p` 条件下证明上根不等式的归纳骨架：全部 $1{,}024$ 个坐标面（各参数取边界/内部的组合）上的 `CorePositive` 稳定性、$b_4 = b_{10} = 0$ 立方积基例 $4 N_6 \le R(u_+)$、非严格同伦引理，以及二变量仿射对（affine-pair）与回退射线（recession-ray）归纳引理。这些引理把上根不等式沿参数边界与射线方向逐层递推，为稀疏多项式证书提供框架。

**层次四：稀疏多项式引擎、射线、叶与 34 面对称半树（`VassenaPolyEngine.lean` 1,073 行、`VassenaRayCerts16D.lean` 581 行、`VassenaLeafCerts16D.lean` 567 行、`VassenaHalfTree16D.lean` 376 行）**

稀疏多项式引擎提供精确整系数多项式的表示与运算。在其上证明全部 9 条半树回退射线证书（含例外射线 `47741` 的基积与正差分）、全部 4 个叶证书（`47917/47661`、`43885/43629`）、行列式恒等式 $(G_{\mathrm{red}}\,p).\det = \mathfrak{c}_6\,p$，并装配 34 面 / 17 射线对称递归树与带 / 非带（band / non-band）互补拆分。至此整个猜想被归结为单一带多项式非负不等式
$$D_0^+(\mathbf{p}) + W_0(\mathbf{p})\big(P_6(\mathbf{p}) - 6 N_6(\mathbf{p})\big) \ge 0 \quad \text{on } \texttt{CorePositive}\ \mathbf{p}.$$

**层次五：64 分片纯内核带证书与最终装配（`VassenaBandFastCore.lean` 412 行、`VassenaBandFastSemantics.lean` 1,557 行、`VassenaBandFastData.lean` 15,365 行、`VassenaBandFastFactorChecks.lean` 9,398 行、`VassenaBandShard00..63.lean` 64 文件 / 230,602 行、`VassenaBandCert16D.lean` 142 行、`VassenaConj31.lean` 33 行）**

在 Lean 4.36.0 内核中完全验证带多项式非负不等式 $D_0^+ + W_0(P_6 - 6 N_6) \ge 0$（展开后 $1{,}710{,}855$ 个单项式，0 个负项）。为使 171 万项展开可在内核内可行完成，采用了四项不依赖 Mathlib 的工程手段：
- **4 比特 base-16 打包键**：各变量次数 $\le 4 < 16$，相乘时无进位，单项式的 16 元多重次数被打包为单一整数键；
- **子树拆分平衡 BST（`BlockMap`，`VassenaBandFastCore.lean:138`）**：每个节点保存外层键、一个 `Poly8` 值及左右子树，按键比较查找；离线生成器将大子树拆分为独立 Lean 常量，避免内核查找时展开整棵树；
- **分级速率和重展开**：令 $U = u_2 + u_3$，$V = v_5 + v_6$，$X = x_8 + x_9$，$Y = y_{11} + y_{12}$，按速率和变量分级重新展开以压缩中间规模；
- **64 个均衡分片**：覆盖全部 $14{,}590$ 个严格递增外层多重次数键，由 `band_poly_nonneg`（`VassenaBandCert16D.lean`）汇总。64 个分片单文件 $1{,}746$–$5{,}812$ 行，合计 $230{,}602$ 行；整体编译耗时 $4.98$ CPU-小时，单分片峰值常驻内存 $\le 2.03$ GiB。

带证书与上述四个层次合流后，`VassenaConj31.lean` 将 $N_6 \le R(u_+)$（`vassena_conjecture_3_1_R_uPlus_ge_N6`）与 $v_6$-同伦约化拼装为无条件的 `vassena_conjecture_3_1` 与 `vassena_conjecture_3_1_eigenvalue`。

### 3.3 关于被放弃的直接展开路线的说明

早期曾尝试对原论文辅助多项式 $\mathcal{T} = P_5 \Delta_4 - P_6 B_1 - N_5 B_2$ 在全 16 维上做完全单项式展开，其规模高达约 3,841 万项（含约 8.5 万个负项），直接做全局 SOS/线性规划正性证书规模过大、无法在内核内收敛。本工作遂改走本节的混合路线（$g^+(s)$ 稳定基底 + $v_6$-同伦约化至 $N_6 \le R(u_+)$ + 64 分片带证书），将待证不等式压缩到 171 万项并完全在 Lean 内核验证。探索阶段的符号计算与数值扫描脚本不是交付物，未纳入版本库，其结论已被上述 Lean 4 内核证明完全取代；报告中的全部数学结果均由 `Conjectures/EnzymeCRNT/` 下经本次原子提交完整锁定的内核已验证 Lean 4 模块直接支撑。

---

## 4. 可复现编译与公理审计命令

在仓库根目录下执行以下命令，可在不修改 `lakefile.toml` 的前提下从零编译全部 85 个 Lean 4 证明模块，并对两项猜想的顶层定理运行传递公理审计（纯 CPU 执行）。

```bash
cd "$(git rev-parse --show-toplevel)"
BASE="Conjectures/EnzymeCRNT"
OUT=".lake/build/lib/lean/Conjectures/EnzymeCRNT"

# 1. 构建基础反应网络与动力学公共库
export LEAN_NUM_THREADS=2
lake build +Chemlib.Dynamics.Flow
mkdir -p "$OUT"

# 2. 按依赖拓扑序编译 Joshi–Nguyen（7 模块）与 Vassena 前置核心（12 模块；最后 2 个总装模块在第 4 步编译）
for mod in \
  MatrixLifting LyapunovInstability CycleNetwork LyapunovLifting \
  JoshiNguyenConj91 CycleConvergence JoshiNguyenConj91Full \
  VassenaBoundary15D VassenaGPlus16D VassenaReduction16D VassenaFaceCore16D \
  VassenaPolyEngine VassenaRayCerts16D VassenaLeafCerts16D VassenaHalfTree16D \
  VassenaBandFastCore VassenaBandFastSemantics VassenaBandFastData VassenaBandFastFactorChecks; do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$OUT/${mod}.olean" "$BASE/${mod}.lean"
done

# 3. 编译 64 个带证书分片（VassenaBandShard00 .. VassenaBandShard63）
for n in $(seq -w 0 63); do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -o "$OUT/VassenaBandShard${n}.olean" "$BASE/VassenaBandShard${n}.lean"
done

# 4. 编译带证书汇总与最终猜想装配模块
for mod in VassenaBandCert16D VassenaConj31; do
  lake env lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$OUT/${mod}.olean" "$BASE/${mod}.lean"
done

# 5. 直接通过 Lean 内核审计全部顶层定理的传递公理（仅允许 propext / Classical.choice / Quot.sound；
# 上游核心仓辅助脚本 ./scripts/verify_axioms.sh 未随本归档携带）
lake env lean --stdin <<'EOF'
import Conjectures.EnzymeCRNT.JoshiNguyenConj91Full
import Conjectures.EnzymeCRNT.VassenaConj31
#print axioms Conjectures.EnzymeCRNT.JoshiNguyenConj91Full.joshi_nguyen_conjecture_9_1_iff
#print axioms Conjectures.EnzymeCRNT.VassenaConj31.vassena_conjecture_3_1
#print axioms Conjectures.EnzymeCRNT.VassenaConj31.vassena_conjecture_3_1_eigenvalue
#print axioms Conjectures.EnzymeCRNT.VassenaConj31.vassena_conjecture_3_1_R_uPlus_ge_N6
EOF
```

**关于 `VassenaBandFastGen.lean`（207 行）**：该文件仅作为历史参考保留，**不作为可复现构建步骤——请勿在干净检出中运行 `lean --run VassenaBandFastGen.lean`**（缺少辅助脚本 `generate_band_runners.py`）。可复现验证流程严格限定为上述第 1–5 步：直接编译已提交的全部 85 个 Lean 证明模块并运行 `lake env lean --stdin` `#print axioms` 审计。`VassenaBandFastGen.lean` 不被任何证明模块 `import`，因此有意不产生 `.olean` 产物；其中 4 个 `partial def` 辅助函数完全位于证明依赖闭包之外，不进入 `vassena_conjecture_3_1` 的传递公理与可信基底。上述第 2–4 步编译的 85 个导入模块对应 85 个 `.olean`，均经校验严格新于对应 `.lean` 源文件（85/85）。

---

## 5. 文件索引、提交链与后续研究建议

### 5.1 Lean 4 模块规模汇总

`Conjectures/EnzymeCRNT/` 下共 **86 个 `.lean` 文件、268,187 行**，其中 **85 个为导入证明模块、267,980 行**（全部 85/85 `.olean` 严格新于对应 `.lean`），另 1 个为独立离线生成器 `VassenaBandFastGen.lean`（207 行）。

| 分组 | 模块数 | 行数 | 说明 |
| :--- | :--- | :--- | :--- |
| Joshi–Nguyen 证明模块 | 7 | 4,340 | `CycleNetwork` 1,502；`MatrixLifting` 454；`LyapunovInstability` 400；`LyapunovLifting` 943；`JoshiNguyenConj91` 94；`CycleConvergence` 897；`JoshiNguyenConj91Full` 50 |
| Vassena 核心模块（被导入） | 14 | 33,038 | `VassenaBoundary15D` 463；`VassenaGPlus16D` 383；`VassenaReduction16D` 1,372；`VassenaFaceCore16D` 1,316；`VassenaPolyEngine` 1,073；`VassenaRayCerts16D` 581；`VassenaLeafCerts16D` 567；`VassenaHalfTree16D` 376；`VassenaBandFastCore` 412；`VassenaBandFastSemantics` 1,557；`VassenaBandFastData` 15,365；`VassenaBandFastFactorChecks` 9,398；`VassenaBandCert16D` 142；`VassenaConj31` 33 |
| Vassena 带证书分片 | 64 | 230,602 | `VassenaBandShard00.lean`–`VassenaBandShard63.lean`（单片 1,746–5,812 行；整体 4.98 CPU-小时，单片峰值 RSS $\le$ 2.03 GiB） |
| Vassena 历史离线生成器（不导入） | 1 | 207 | `VassenaBandFastGen.lean`（仅作历史参考，非可复现构建步骤；4 个 `partial def` 在证明依赖闭包之外） |
| **合计** | **86** | **268,187** | 其中 85 个导入模块 267,980 行 |

文献逐行核对记录位于 `Conjectures/EnzymeCRNT/sources/`：`joshi_nguyen_2611_02523/`（`verbatim_extract.md` 与参考模型 `cycle_model.py`）、`vassena_2608_27081/`（`verbatim_extract.md` 与 16 参数参考模型 `vassena_model.py`）。

### 5.2 验证提交链

| 提交 | 内容 |
| :--- | :--- |
| `c71b001e` | Joshi–Nguyen 充分方向（`CycleNetwork`、`MatrixLifting`、`LyapunovInstability`、`LyapunovLifting`、`JoshiNguyenConj91`） |
| `d1ce084a` | Joshi–Nguyen 必要方向与初版完整 `↔`（`CycleConvergence`、`JoshiNguyenConj91Full`） |
| `02e744d5` | Vassena 15 维双边界稳定性（`VassenaBoundary15D`） |
| `69e48fd8` | Vassena 全 16 维 $g^+(s)$ Hurwitz 稳定性（`VassenaGPlus16D`） |
| `1becbe07` | 初版阶段报告 `ENZYME_CRNT_REPORT.md` |
| `9fb9213f` | Vassena 16 维混合约化（`VassenaReduction16D`） |
| `648d1367` | Vassena `CorePositive` 面 / 立方 / 仿射 / 射线骨架（`VassenaFaceCore16D`） |
| `7d67c844` | Vassena 稀疏多项式引擎与 9 条半树射线证书（`VassenaPolyEngine`、`VassenaRayCerts16D`） |
| `d3cebd1d` | Vassena 4 个叶证书（`VassenaLeafCerts16D`） |
| `0678aaa1` | Vassena 34 面 / 17 射线半树装配（`VassenaHalfTree16D`） |
| `77324b9f` | Vassena 无 Mathlib 快速打包键核与实语义桥（`VassenaBandFastCore`、`VassenaBandFastSemantics`） |
| `8e679ace` | Vassena 64 分片纯内核带证书与无条件 `VassenaConj31`（`VassenaBandFastData`、`VassenaBandFastFactorChecks`、`VassenaBandFastGen`、`VassenaBandShard00..63`、`VassenaBandCert16D`、`VassenaConj31`） |
| `35cc6987` | 升级 `CycleConvergence.lean`（Lemma 5.11）与 `JoshiNguyenConj91Full.lean` 至 `ClosedCompatClass`，重写 `ENZYME_CRNT_REPORT.md` 并对齐全量 `.olean` 时间戳 |

### 5.3 后续研究建议

1. **通用形式化组件沉淀**：`MatrixLifting.lean` 的奇异摄动块剪切 Lyapunov 提升引理与 `LyapunovInstability.lean` 的单一截断函数 Baire–反向流不收敛定理完全不依赖特定反应网络结构，可抽离至 `Chemlib/Dynamics/`，直接支撑一般底物超图循环（substrate hypergraph cycles）与多位点酶共享网络的振荡与失稳形式化证明。

2. **带证书的代数压缩**：当前 64 分片带证书以显式打包键数据覆盖 171 万项展开，体量占全仓绝大部分。可探索将 $D_0^+ + W_0(P_6 - 6N_6)$ 按双分支块变量 $(X, Z, V, Y, L_1, L_2)$ 折叠为低项数因子和的紧凑 SOS/SONC（Sum of Nonnegative Circuit Polynomials）证书，在不损失内核可验证性的前提下大幅缩减分片规模与编译耗时。

3. **频域方法的推广**：$g^+(s)$ 无条件稳定与 $v_6$-同伦约化的组合是一条可迁移的频域稳定基底方法，可用于处理其它含单侧负反馈耦合的 CRNT 稳定性猜想；建议将 `VassenaReduction16D` 的同伦约化与纯虚根频率定位引理整理为可复用的频域稳定性模板。
