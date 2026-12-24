# 非平衡热力学响应猜想的双重尖锐阈值、伴随三线性对偶与 Lean 4 形式化验证

> **一句话核心结论**：围绕 Fancher 与 Horowitz（2026）提出的非平衡稳态响应凸性猜想，本文确立了纯速率凸性成立的两条精确边界（状态数 $N \le 4$ 与 $N \ge 5$、树宽 $\mathrm{tw} \le 2$ 即无 $K_4$ 子式与 $\mathrm{tw} \ge 3$），构造出推翻纯速率凸性却满足固定 $(W,d)$ 猜想的最小 $5$ 态 $8$ 弧图 $G_{5,8}$，证明了伴随三线性坍缩、$\mathrm{C} \iff \text{Eq.\,(8)}$ 等价性与全 $N$ 二分划定理体系，完成了三维超立方体 $Q_3$ 最小敏感度（$1/4$ 而非 $3/4$）的形式化勘误，并在 Lean 4 内核中以零 `sorry` 与标准三公理验证了全部 $60$ 个源文件（$25{,}018$ 行、$476$ 个公开定理，含基础套件 $26$ 文件 / $243$ 定理、`FixedWDAndSI1/` 扩展 $33$ 文件 / $224$ 定理与 $642/642$ 份逐根整数 SI-1 证书，以及独立模块 `BipartiteCutAllN.lean`；扩展中的全 $N$ SI Theorem 1 `all_N_si1` / `all_N_multiSI1` 与支撑界 $|\mathrm{supp}(\sigma)|\le 2N-2$ 已于 `research/integration` @ `10999010` 构建并通过公理审计）。

- **英文原题**：*Sharp Dimension and Graph-Minor Thresholds, Adjoint Trilinear Duality, and Machine-Checked Verification of the Fancher–Horowitz Nonequilibrium Response Conjectures*
- **论文全文（24 页 PDF）：[`main.pdf`](paper/main.pdf)（源码 [`main.tex`](paper/main.tex)）
- **Lean 4 形式化代码库**：[`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/)
- **配套研究脚本**：[`studies/fancher-horowitz-tur/tools/`](tools/README.md)（`fh_d2_conjc_gpu/` 与 `fh_d2_si1_search/`，直接脚本入口见 [`tools/README.md`](tools/README.md)）

---

## 1. 背景与“高墙”：从热力学响应到生成树多面体

在远离平衡态的有限状态连续时间马尔可夫跳跃网络（如酶催化循环、分子马达与化学反应网络）中，当外部控制参数 $\lambda$ 扰动各跃迁速率的对数值 $d_e = \partial_\lambda \ln W_e$ 时，系统非平衡稳态分布 $\pi(W)$ 的响应如何受限于网络拓扑？根据 Kirchhoff–Tutte 有向矩阵树定理，稳态概率正比于指向各根节点 $r$ 的生成内树（spanning in-arborescence）权重之和 $A_r(W)$，其对数响应为：

$$
\partial_\lambda \ln \pi_r(W) = F_r(W,d) - \sum_{k \in V} \pi_k(W) F_k(W,d),
\qquad
F_r(W,d) := \partial_\lambda \ln A_r(W) = \sum_{e \in E} P_{r,e}(W)\,d_e
$$

其中 $P_{r,e}(W)$ 是根为 $r$ 的生成内树包含有向边 $e$ 的边际概率。Fancher 与 Horowitz（arXiv:2607.12096v1）提出了一套极富吸引力的组合框架：将 $N$ 个根的生成内树打包为树族 $\sigma = (T_1^\sigma,\dots,T_N^\sigma) \in \mathcal{F}(G)$，记其有向边多重集为 $m(\sigma)$。他们将由多重集唯一决定的树族记为 $\mathcal{U}(G)$（uniquely constructable families），将在某组正速率下对所有根同时取得严格最大权重的树族记为 $\mathcal{D}(G)$（strictly dominant families，显然 $\mathcal{D}(G)\subseteq\mathcal{U}(G)$），并提出三项核心论断：

1. **凸响应表示（主文 Eq.\,(6)）**：稳态对数响应落在 $\mathcal{U}(G)$ 诱导响应的凸包内；
2. **可观测量敏感度界（主文 Eq.\,(8)）**：任意状态可观测量 $Q$ 的稳态敏感度受限于 $\max_{\alpha\in\mathcal{U}(G)} \operatorname{Cov}_\pi(Q, G^\alpha(d))$；
3. **补充材料定理 1（SI Theorem 1）**：Fancher 与 Horowitz 在补充材料（Section "Every physical-realizable tree family is uniquely constructable", Theorem 1）中已证明每个唯一可构造树族都是严格主导树族，即 $\mathcal{U}(G) = \mathcal{D}(G)$；本工作给出该已知定理的独立纯组合 Edmonds 收缩证明（不依赖 LP 对偶）、新的支撑稀疏界 $|\mathrm{supp}(\sigma)|\le 2N-2$，以及覆盖任意 $N$ 的首个无条件 Lean 4 内核形式化（`all_N_si1` / `all_N_multiSI1`）。

然而，在原始论文给出 $N=3$ 的显式证明之后，通往一般网络的道路被三道“高墙”阻挡：第一，文献中混杂了不依赖扰动方向 $d$ 的矩阵级凸性（本文区分为未中心化猜想 A 与中心化猜想 B）与固定 $(W,d)$ 下的向量级凸性（猜想 $\mathrm{C}'$ 与 C），二者的逻辑层级与失效维度不明；第二，随着状态数 $N$ 增大，矩阵树多项式次数按 $N(N-1)$ 增长，直接推广 $N=3$ 的均值不等式在 $N=4$ 的 $9$ 弧图上即遭遇精确 Farkas 不可行障碍；第三，对于一般固定 $(W,d)$ 猜想 C 与 SI Theorem 1，多根生成树耦合对应于 $N$ 个拟阵交集多面体的整性问题，远超传统二拟阵工具的适用范围。

---

## 2. 核心结论速览

本工作将上述猜想拆解为精确的逻辑层级 $\mathrm{A}_{\mathrm{dom}} \implies (\mathrm{A} \iff \mathrm{B}) \subsetneq \mathrm{C}' \implies (\mathrm{C} \iff \text{Eq.\,(8)})$，并给出完整的定量刻画。下表汇总了全部主结果及关键常数（与 [`main.pdf`](paper/main.pdf) 编号严格对应）：

| 主题方向 | 精确数学结论与核心常数 | 论文位置 | 验证方式 |
| --- | --- | --- | --- |
| **$\mathrm{A}\iff\mathrm{B}$ 等价性** | 任意有限无环有向（多重）图上，未中心化与中心化 $d$-无关凸性的可行权重多面体完全一致 | Sec. 2.1, Thm. 2.1 | Lean 4 内核 |
| **状态数尖锐阈值（$4\mid 5$）** | 所有强连通多重图满足 A、B 当且仅当 $N\le 4$（$K_4$：$93$ 个三次单项式以单位整数权分解入 $78$ 个 $\mathcal{D}$ 族）；对一切 $N\ge 5$，完全双有向图 $K_N$ 存在正速率反例 | Sec. 2.2–2.3, Thm. 2.2–2.3 | Lean 4 内核 |
| **最小反例 $G_{5,8}$ 与严格分离** | $5$ 态 $8$ 弧图 $G_{5,8}$（根树数 $(1,4,5,2,7)$，$|\mathcal{U}|=12$）在 $W_{\mathrm{n5}}\in\{1,2\}^8$ 处推翻 A、B（$L_{\mathrm{n5}}=1438/1425$，归一化间隔 $13/7125$），却对一切 $W>0, d\in\mathbb{R}^8$ 恒满足 $\mathrm{C}'$ 与 C；类级猜想 C 在 $H_{5,8}$ 处被证伪（间隔 $2/13$） | Sec. 2.3–2.4, Thm. 2.4, Rem. 2.5 | Lean 4 内核（类级反例为精确有理数） |
| **图子式 / 树宽阈值（$2\mid 3$）** | 任意规模 $K_4$-minor-free（树宽 $\mathrm{tw}\le 2$ / 串并联）强连通多重图无条件满足 $\mathrm{A}_{\mathrm{dom}}$、A、B、C 与 Eq.\,(8)；失效即刻发生在 $\mathrm{tw}=3$ 的 $G_{5,8}$（底层 $4$-轮 $W_4$ 含 $K_4$ 子式）。独立覆盖 $C_N$（$|\mathcal{U}|=2^{N+1}-N-2$）、仙人掌图、$\Theta(a_1,\dots,a_k)$、$K_{2,k}$、单分支 / 双圈（$\beta_1\le 2$）与细致平衡网络；树宽 $\le 2$ 与无 $K_4$ 子式的等价经显式树分解在 Lean 中证明 | Sec. 3.1–3.6, Thm. 3.1–3.4 | Lean 4 内核 |
| **伴随对偶与全 $N$ 二分划** | 无行列式坍缩 $(u^\top P)_{a\to b}=q_{a\to b}(v_b-v_a)$；平衡拉普拉斯满射到 $\mathbf{1}^\perp$ 且 $\mathrm{C}\iff\text{Eq.\,(8)}$；单主导族覆盖双侧/单侧强连通割、一切单点割、$\min(|L|,|R|)=2$ 纯二分割、Voronoi 强连通割及 $N\le 5$ 双有向图全部割；$K_{2,2}$ 证伪逐点 GCS（裕度 $\le -2$） | Sec. 4.1–4.4, Thm. 4.1–4.3, Prop. 4.4 | Lean 4 内核（障碍分析为精确有理数） |
| **Gibbs 类结构与边界射线** | 精确分解 $F(W,d)=\sum_m \nu_m(W)\bar s_m(d)$；所有 $|C|\ge 2$ 类均非 $\operatorname{Newt}(\mathcal{Z})$ 极点/严格顶点；对数线性射线 $W_t=e^{t\ell}$ 收敛到暴露面均匀平均；类级充分条件与 $\mathcal{U}(G)=\mathcal{F}(G)\implies\mathrm{C}$ | Sec. 4.5, Prop. 4.5–4.7, Thm. 4.8 | Lean 4 内核（`FixedWDAndSI1/`） |
| **SI Theorem 1（$\mathcal{U}=\mathcal{D}$）** | 逐根严格主导与多重集严格暴露同法向量完全等价；$5$ 个基准图（$G_{5,8}, H_{5,8}, K_4, C_6+3\text{弦}, K_{2,3}$）全部 $642/642$ 唯一族获逐根整数内核证书；外部 $K_5$ 普查覆盖全部 $N\le 5$ 多重图（$21{,}589/21{,}589$） | Sec. 4.5, Thm. 4.9, Tab. 2；Sec. 6.2, Thm. 6.1 | $642/642$ 为 Lean 4 内核；$K_5$ 为外部精确算术 |
| **$Q_3$ 最小敏感度勘误** | Gray 码有向 $8$-圈主导族在 $\pi_{000}=\pi_{111}=1/2$ 处给出 $G_{000}=3, G_{111}=4$、协方差 $1/4 < 3/4$，且严格正有限速率任意逼近 $1/4$（整速率见证达 $0.25490$）；$384^2$ 全枚举显示额外边不相交筛选（$726$ 对）会复现原 $3/4$ 界（因未获取原脚本，原文实际筛选方式未经验证） | Sec. 5, Thm. 5.1, Fig. 5 | Lean 4 内核（$384^2$ 枚举为外部精确算术） |

在全部结果中，驱动固定 $(W,d)$ 理论的两条核心恒等式尤为凝练：其一是**伴随三线性坍缩**（Theorem 4.1，[`main.pdf`](paper/main.pdf) Eq. (6)），对任意顶点势 $v\in\mathbb{R}^V$ 及其伴随可观测量 $u = L(q(W))v \in \mathbf{1}^\perp$，有

$$
\big(u^\top P(W)\big)_{a\to b} = q_{a\to b}(v_b - v_a),
\qquad
u^\top\big(G^\alpha(d) - F(W,d)\big) = \sum_{e=(a\to b)\in E} q_e (v_a - v_b)\big(G^\alpha_a(d) + d_e\big);
$$

其二是**逐根主导与多重集暴露的精确等价**（Theorem 4.9(2)，[`main.pdf`](paper/main.pdf) Eq. (10)）：

$$
\sigma \in \mathcal{D}(G)
\;\Longleftrightarrow\;
\exists \ell \in \mathbb{R}^{V\times V},\;\forall \tau \in \mathcal{F}(G),\;
m(\tau) \neq m(\sigma) \implies \langle \ell, m(\tau)\rangle < \langle \ell, m(\sigma)\rangle.
$$

---

## 3. 证明的灵魂：四个核心思想与整体逻辑脉络

本文跨越图论、凸几何与非平衡统计物理的证明体系，可以提炼为四条彼此咬合的核心思想：

1. **平衡通量规范变换（Theorem 2.2）——把稳态动力学改写成守恒环流**
   在原始速率 $W$ 下，不同根的树和 $A_r(W)$ 各不相同，边际矩阵分母错位且多项式次数高达 $N(N-1)$。通过出度规范缩放 $q_e(W) := A_{\mathrm{tail}(e)}(W) W_e$，所有根的树和瞬间统一为同一 $N-1$ 次齐次多项式 $D(q)=\mathcal{Z}(W)$，且 $q$ 在每个节点满足 Kirchhoff 流守恒 $\sum_{e\in\delta^+(u)} q_e = \sum_{e\in\delta^-(u)} q_e$。好比把压降不等的电路重新标定成纯环流基底：剥离对称边对 $s_{uv}=\min(q_{uv},q_{vu})$ 后，剩下的纯有向环流在 $N=4$ 时最多只含 $2$ 个非对称分支点（对应 $K_4$ 单一 $S_4$ 轨道的 $93\to 78$ 单位整数分解），而到 $N=5$ 的 $4$-轮 $W_4$ 上首次出现 $3$ 个耦合分支点，直接触发纯速率凸性的相变。

2. **Dirac 低度定理与双重强归纳（Theorems 3.3–3.4）——对称缩并与二度消去交替降阶**
   为何所有 $K_4$-minor-free（树宽 $\le 2$）网络都能在任意规模 $N$ 下无条件满足最强的 $\mathrm{A}_{\mathrm{dom}}$？在平衡通量 $q$ 的支撑图 $H$ 上，我们对 $(N, m_+(q))$ 做双重强归纳：只要存在反向边对 $(a,b),(b,a)$，就减去 $k=\min(q_{ab},q_{ba})$，把树权重精确拆为“正弧数更少的残差环流（内层归纳）”加上“缩并 $\{a,b\}$ 后的 $N-1$ 阶无 $K_4$ 子式多重图（外层归纳 + 平行通道提升）”；一旦所有反向边对消尽，$H$ 成为纯定向图，Dirac（1952）低度定理与流守恒立刻保证存在一个入度、出度均为 $1$ 的二度节点 $u\to v\to w$ 且 $q_{uv}=q_{vw}$，压扁该节点后，根为 $r\neq v$ 与根为 $r=v$ 的生成树恰好共享完全相同的权重缩放因子 $q_{vw}$，从而在无需任何情况穷举的前提下走完所有任意规模串并联多重图。

3. **单圈函数有向图双射与伴随三线性坍缩（Theorems 4.1–4.2）——不含行列式的环路望远镜相消**
   面对任意 $N$ 的固定 $(W,d)$ 猜想 C，直接展开 $P(W)$ 会被树和分母淹没。我们建立了一项纯粹有限组合双射：把“一棵根为 $r$ 的生成内树 + 一条从 $r$ 出发的有向边”一一对应到“唯一有向圈经过标记点 $r$ 的单圈函数有向图”。当用平衡拉普拉斯作用势函数 $u=L(q)v$ 与 $P(W)$ 收缩时，所有不包含目标边 $(a\to b)$ 的有向圈都会因沿圈差分 $\sum(v_x - v_y)=0$ 精确抵消；唯有包含 $(a\to b)$ 的圈留下净差 $v_b - v_a$，乘以互补生成树权和恰得 $q_{a\to b}(v_b-v_a)$。这一坍缩配合 $L(q)$ 严格增生性与 Hahn–Banach 分离定理，把高次有理函数不等式等价转化为单次 Bellman–Ford 环路势能检验。

4. **双根交换中点与逐根–多重集暴露等价（Proposition 4.6, Theorem 4.9）——重数类的几何封锁**
   为何类级猜想 C 会在 $H_{5,8}$ 上失效（且有 $118$ 个非对称图反例），却从未引发有限速率下的猜想 C 反例？证明核心异常简洁：若某多重集类 $C_m$ 至少包含两个不同树族 $\sigma\neq\tau$，只需在它们分歧的某一个根 $s$ 上互换单根生成树，得到新族 $\alpha,\beta$，必有 $m(\alpha)\neq m$、$m(\beta)\neq m$ 且 $m(\alpha)+m(\beta)=2m$。这意味着任何 $|C_m|\ge 2$ 的类永远夹在牛顿多面体 $\operatorname{Newt}(\mathcal{Z})$ 内一条开线段的中点上，既不可能是极点，也不可能被任何对数速率方向 $\ell$ 严格暴露。这一引理一箭双雕：一方面确保 Gibbs 权重永远无法在极端时间尺度分离下凝聚到单个非唯一类；另一方面消除了“多重集严格暴露是否弱于逐根严格主导”的疑虑，使二者在 Lean 4 内核中被证明完全等价。

```mermaid
flowchart TD
    A["Markov 跳跃网络 G=(V,E) 与速率 W、敏感度 d"] --> B["平衡通量规范变换 q_e = A_tail(e) W_e (Thm. 2.2)"]
    B --> C{"纯速率 d-无关凸性 (A <=> B, Thm. 2.1)"}
    C -->|"N <= 4 全部多重图"| D["K_4 单一 S_4 轨道 93->78 分解 (Sec. 2.2)"]
    C -->|"无 K_4 子式 (tw <= 2)"| E["Dirac 定理 + 双重强归纳 (Thm. 3.3-3.4)"]
    C -->|"N >= 5 且 tw >= 3"| F["最小反例 G_5,8 (间隙 13/7125) 推广至全部 K_N (Thm. 2.3)"]
    F -->|"固定 (W,d) 仍成立"| G["严格分离: A <=> B ⊊ C' => C (Thm. 2.4)"]
    B --> H["单圈双射与伴随三线性坍缩 (Thm. 4.1)"]
    H --> I["严格增生性 + Hahn-Banach: C <=> Eq.(8) (Thm. 4.2)"]
    I --> J["全 N 二分划层次 (Thm. 4.3); 仅余 min(|L|,|R|)>=3 纯二分图"]
    A --> K["Gibbs 类分解与双根交换中点 (Prop. 4.5-4.7)"]
    K --> L["|C|>=2 永非顶点; 类级充分条件与 U=F => C (Thm. 4.8)"]
    K --> M["逐根主导 <=> 多重集暴露 + 642/642 内核 SI-1 证书 (Thm. 4.9)"]
```

---

## 4. Lean 4 形式化与诚实的信任边界

全部机械化验证代码位于 [`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/)，基于 **Lean 4 `v4.36.0`** 与 **Mathlib `v4.36.0`**，通过仓库根目录 `lakefile.toml` 中的 `Conjectures.FancherHorowitz.+` 统一编译：

- **总体规模**：共 **$60$ 个 `.lean` 源文件、$25{,}018$ 行代码、$476$ 个公开 `theorem` 声明**（详见 `main.pdf` Table 5）：
  - **基础库（26 个文件，20,663 行，243 个公开定理）**：包含入口 `Main.lean` 与 $25$ 个库模块（其中 $63$ 项主定理登记于 [`registry/formalization.yaml`](../../registry/formalization.yaml)，另有 $789$ 条私有辅助引理），覆盖 $\mathrm{A}\iff\mathrm{B}$、$N\le 4$ 与 $K_4$-minor-free 双重阈值、$G_{5,8}$ 反例与严格分离、无限正类与多重图提升、伴随三线性对偶与二分划层次、以及 $Q_3$ 勘误的有限速率逼近证明。新增两个桥接模块：`MarkovTreeBridge.lean`（200 行、12 个公开定理）构造有限态 CTMC 生成元，证明强连通且速率为正时平稳分布唯一且严格为正（`markov_tree`），并证明当 $d_e$ 取沿可微正速率曲线的对数速率导数时，代数定义的 `logResponse` 等于 $\ln\pi$ 的实际 `HasDerivAt` 导数（`ctmc_logResponse`、`stationary_logResponse`）；`TreewidthEquivalence.lean`（409 行、7 个公开定理）定义显式树分解 `BagTree`、`TreeDecomposition`、`HasTreewidthLeTwo` 与透明别名 `K4MinorFree := NoK4Minor`，其中 `hasTreewidthLeTwo_iff_k4MinorFree` 要求关系对称且无自环（即有限简单无向图），`hasTreewidthLeTwo_underlyingUndir_iff` 在任意有向图的底层无向图上无需额外前提，`conjectures_treewidthLeTwo`、`observable_bound_treewidthLeTwo` 与 `ctmc_observable_bound_treewidthLeTwo` 直接以底层图的 `HasTreewidthLeTwo` 为前提。
  - **`FixedWDAndSI1/` 扩展（33 个文件，3,427 行，224 个公开定理）**：包含汇总模块 `FixedWDAndSI1.lean`（导出 `all_N_multiSI1`）、Gibbs–暴露理论与证书模块、实时公理审计脚本 `FixedWDAndSI1/Audit.lean`，以及全 $N$ 闭包 `AllNSI1.lean` + `AllNSI1/*`（1,222 行、92 个公开定理：`all_N_si1`、`all_N_unique_iff_csf`、`all_N_dominant_iff_csf`、`all_N_support_card_le`、`csf_induction`、`finite_si1`）、`SupportLocalization.lean`（438 行、13 个公开定理：`si1_complete_iff`、`multiSI1_of_underlying`、`multiSI1_iff_underlying`）与 `K5OrbitalSI1.lean` + `K5Orbital/*`（491 行、24 个公开定理：$193$ 个轨道、`allMargins`、`coverage`、`si1`）。对 $G_{5,8}$ ($12$)、$H_{5,8}$ ($12$)、$K_4$ ($346$)、$C_6+3$ 弦 ($8$) 与 $K_{2,3}$ ($264$) 五个基准图总计 $319{,}464$ 个树族中的全部 **$642/642$** 个唯一族，以 `decide +kernel` 完成逐根整数主导与双根父交换完备性验证（`perRootSI1_642`，见 Table 2）。另有独立模块 `BipartiteCutAllN.lean`（928 行、9 个公开定理），未被 `Main.lean` 导入，需作为独立目标构建；`registry/formalization.yaml` 仅登记基础套件的 $63$ 条声明（$20$ 个模块），两个桥接模块与扩展的声明未登记。
- **内核审计与标准公理**：全部 $60$ 个文件满足 **`0 sorry`、`0 admit`、`0 native_decide`、`0` 自定义公理、`0 unsafe/implemented_by/extern`、`0 _private.` 前缀引用**，开启 `autoImplicit=false` 与 `relaxedAutoImplicit=false`，经 `Lean.collectAxioms` 实时扫描确认所有核心定理与 `FixedWDAndSI1/` 传递导入的常量均仅依赖 Lean 4 标准经典三公理 `propext`、`Classical.choice` 与 `Quot.sound`。
- **桥接模块公理审计**：审计须传入实际定义模块与 `FancherHorowitz` 命名空间（不是 `Main`），两条命令分别报告 `12/12` 与 `7/7` 条声明通过：

```bash
./scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.MarkovTreeBridge \
  FancherHorowitz.generator_row_sum FancherHorowitz.generator_offDiag FancherHorowitz.treeSum_balance \
  FancherHorowitz.steadyState_generator FancherHorowitz.partition_pos_of_tree \
  FancherHorowitz.steadyState_probability FancherHorowitz.markov_tree FancherHorowitz.treeSum_hasDerivAt \
  FancherHorowitz.logResponse_hasDerivAt FancherHorowitz.ctmc_logResponse \
  FancherHorowitz.stationary_logResponse FancherHorowitz.scaleEdge_logResponse
./scripts/verify_axioms.sh --profile standard_only Conjectures.FancherHorowitz.TreewidthEquivalence \
  FancherHorowitz.hasTreewidthLeTwo_imp_k4MinorFree FancherHorowitz.k4MinorFree_imp_hasTreewidthLeTwo \
  FancherHorowitz.hasTreewidthLeTwo_iff_k4MinorFree FancherHorowitz.hasTreewidthLeTwo_underlyingUndir_iff \
  FancherHorowitz.conjectures_treewidthLeTwo FancherHorowitz.observable_bound_treewidthLeTwo \
  FancherHorowitz.ctmc_observable_bound_treewidthLeTwo
```

本工作明确区分以下**信任边界与开放前沿**：

1. **内核验证 vs. 外部精确算术的边界**：Theorem 6.1 的外部 $K_5$ 普查（$125^5 = 30{,}517{,}578{,}125$ 个树族、$33{,}588{,}555$ 个多重集、$21{,}589/21{,}589$ 个唯一族）、Table 6 中的 $N=4\text{--}12$ 大规模精确有理数 / Fourier–Motzkin / Z3 普查，以及 Section 5 中 $Q_3$ 的 $384^2$ 端点对枚举，均属于外部精确算术计算，相关脚本（`tensor_census.py`、`verify_fraction.py` 等）未随 FormalChem 仓库分发；但 SI Theorem 1 的证明已不再依赖这些外部脚本：$N\le 5$ 由 `K5OrbitalSI1.si1` + `SupportLocalization.si1_complete_iff` + `multiSI1_of_underlying` 内核覆盖，任意 $N$ 由 `all_N_si1` / `all_N_multiSI1` 内核覆盖（Theorem 4.10），外部普查仅作为独立交叉验证；Theorem 4.9(3) 的 $642/642$ 份逐根证书与 Theorem 5.1 的 $Q_3$ 有限速率勘误证明同样完全自包含。
2. **对数响应的解析含义**：响应定理中的 $d_e$ 是自由实参数，`logResponse` 为代数定义；`MarkovTreeBridge.lean` 证明当 $d_e$ 取沿可微正速率曲线的对数速率导数时，该代数式就是 $\ln\pi$ 的实际导数，`ctmc_observable_bound_treewidthLeTwo` 以这些导数陈述 Eq.\,(8)。熵产生未在本工作中处理。
3. **唯一严格留存的开放前沿（Section 7）**：
   - **一般 $N\ge 5$ 强连通有向图的固定 $(W,d)$ 猜想 C**：反例必位于 $\mathcal{U}(G)\neq\mathcal{F}(G)$、必然在 $d$ 处违反类级表示、且不可能来自单类极限射线。对二分划情形，经同色强连通分量缩并后精确收缩为 $\min(|L|,|R|)\ge 3$ 纯二分图（单侧 $\phi_R\equiv 0$、移位 Voronoi 等路径已被精确证伪，目前 $R$-优先字典序 $\phi_L$ 与等尺度双侧入势 $(\phi_L,\phi_R)$ 在 $1{,}416/1{,}416$ 算例上全部通过）；对一般多水平势 $v\in\mathbb{R}^V$，如 `g#28` 的 $4$-水平障碍所示，证明必须构造至少 $3$ 族以上的真正凸组合以克服跨割干涉。
   - **SI Theorem 1（$\mathcal{U}(G)=\mathcal{D}(G)$）——已在任意 $N$ 上解决**：`AllNSI1.all_N_si1` 与 `FixedWDAndSI1.all_N_multiSI1` 在 Lean 4 内核中对任意有限有向（多重）图证明该等价，并给出 $|\mathrm{supp}(\sigma)|\le 2N-2$；早先经 Theorem 4.9(1)–(2) 归约到多生成树交集多面体整性问题的路径已被 Edmonds 模块收缩与整数权重提升构造性解决。

---

## 5. 学术意义与快速导读路线

在物理与数学交叉意义上，本文首次厘清了 Fancher–Horowitz 响应界理论的精确有效域：纯速率凸性（不依赖扰动方向 $d$）并非对任意网络普适，其失效纯粹是非平衡细致平衡破缺与高树宽（$\mathrm{tw}\ge 3$、$N\ge 5$）共同作用的结果；但在真实生化与反应动力学中广泛出现的单环、仙人掌、广义 $\Theta$、$K_{2,k}$ 及一切树宽 $\le 2$ 串并联网络（含任意平行反应通道）上，最强的 $\mathrm{A}_{\mathrm{dom}}$ 均无条件成立。同时，伴随三线性坍缩与双根交换非顶点性为剩余的固定 $(W,d)$ 猜想 C 提供了不含行列式的线性规划与凸几何抓手，而 $Q_3$ 勘误则修正了三结合位点受体模型中最小响应敏感度的定量下界。

**快速导读路线（页码对应 24 页版 [`main.pdf`](paper/main.pdf) 与源码目录）**：

- **10 分钟掌握全局**：阅读 **Section 1**（p.2–4，含 **Figure 1**（p.3）逻辑层级与 **Table 1**（p.4）全部主定理索引）。
- **纯速率阈值与 $G_{5,8}$ 反例**：阅读 **Section 2**（p.3–6，2.1–2.4，配 **Figure 2**（p.6）），对应 Lean 模块 `GeneralTheorems.lean`、`N4Complete.lean`、`RefutationAB_N5.lean`、`StrictSeparationN5.lean`。
- **树宽 $\le 2$ 通用定理与无限正类**：阅读 **Section 3**（p.6–10，核心为 **Section 3.5** 与 **Figure 3**（p.9）），对应 `TreewidthTwoComplete.lean`、`TreewidthEquivalence.lean`、`MarkovTreeBridge.lean`、`GeneralizedTheta.lean`、`SingleBranching.lean`、`MultigraphLifting.lean`。
- **固定 $(W,d)$ 猜想 C 与 `FixedWDAndSI1/` 内核理论**：阅读 **Section 4**（p.10–17，4.1–4.3 伴随对偶与二分划配 **Figure 4**（p.12）；4.4 排除路径；4.5 Gibbs 类结构与 **Table 2**（p.17）的 $642/642$ 证书），对应 `BinaryCutConjectureC.lean`、`AdjointDualityC.lean`、`BipartiteCutC.lean` 及 `FixedWDAndSI1/*.lean`。
- **$Q_3$ 最小敏感度勘误**：阅读 **Section 5**（p.17–18，配 **Figure 5**（p.18）），对应 `Q3Erratum.lean`、`Q3ErratumLimit.lean`。
- **形式化清单、外部普查与开放问题**：查阅 **Section 6**（p.19–22，**Table 3**（p.20）定理—声明对照、**Table 4**（p.20）SI-1 证书映射、**Table 5**（p.21）完整 $60$ 文件审计表、**Table 6**（p.22）$N=4\text{--}12$ 普查）及 **Section 7**（p.23）；参考文献在 p.23–24。
