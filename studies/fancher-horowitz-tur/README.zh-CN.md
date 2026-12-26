# Fancher–Horowitz 非平衡响应猜想体系：尖锐阈值、伴随对偶、猜想 C 与机器验证

> **一句话核心结论**：本文把 Fancher–Horowitz 非平衡稳态对数响应猜想的完整谱系整合为一部统一长文：Part I 确立纯速率层级 $\mathrm{A}_{\mathrm{dom}}\implies(\mathrm{A}\iff\mathrm{B})\subsetneq\mathrm{C}'\implies(\mathrm{C}\iff\text{Eq.\,(8)})$、状态数（$N\le4$ vs.\ $N\ge5$）与图子式（无 $K_4$ 子式 vs.\ 含 $K_4$ 子式）两条尖锐阈值、$Q_3$ 最小灵敏度勘误（$1/4$ 而非 $3/4$）与全 $N$ SI Theorem 1（$\mathcal{U}(G)=\mathcal{D}(G)$、支撑界 $|\operatorname{supp}(\sigma)|\le2N-2$、$642/642$ 逐根整数内核证书）；Part II 给出固定 $(W,d)$ 猜想 C 的完整理论——伴随三线性坍缩、全 $N$ 二值切割层次、环流极小极大对偶与 $\le2N-2$ 弧稀疏归约、有界头归约 $\mathrm{MixedAt}\,k\iff\mathrm{BoundedHead}\,k\,(4k-3)$ 与 Gate 2、600 行零权子图汇分量归纳（全 $N$ 全部 $2^N-2$ 个二值切割，$53{,}717\to0$ 模板）、完整五状态解决（$34{,}059$ 带标号 / $306$ 轨道 / $10$ 奇异 / $62/62$ 有效轨道）及严格维度分离（纯速率 A/B 在 $N=5$ 失效，而固定 $(W,d)$ 猜想 C 在全部 $N\le5$ 无条件成立），以及全 $N$ 循环对齐、单源共同边际、单非常值行与局部支撑界；Part III 清晰隔离六状态外部精确算术证据并给出统一验证附录（**141 个 `.lean` 模块、27,072 行、1,282 条定理/引理声明**，`Audit.lean` 审计 **349 条公开声明**，标准三公理 `{propext, Classical.choice, Quot.sound}`，0 `sorry`、0 `native_decide`、0 自定义公理）。

- **英文原题**：*The Fancher–Horowitz Nonequilibrium Response Conjecture System: Sharp Thresholds, Adjoint Duality, Conjecture C, and Machine-Checked Verification*
- **论文全文（41 页 PDF）**：[`paper/main.pdf`](paper/main.pdf)（源码 [`paper/main.tex`](paper/main.tex)、参考文献 [`paper/references.bib`](paper/references.bib)）
- **Lean 4 形式化目录**：[`lean/FormalChemResearch/FancherHorowitz/`](../../lean/FormalChemResearch/FancherHorowitz/)（入口 [`Main.lean`](../../lean/FormalChemResearch/FancherHorowitz/Main.lean) 与 [`Audit.lean`](../../lean/FormalChemResearch/FancherHorowitz/Audit.lean)）
- **配套研究脚本**：[`studies/fancher-horowitz-tur/tools/`](tools/README.md)（`fh_d2_conjc_gpu/` 与 `fh_d2_si1_search/`，保持原样）
- **整合来源**：本文深度整合并取代此前两篇 FormalChem Research Series 预印本 Study #20（aiXiv:2612.09698）与 Study #26（aiXiv:2612.10254）；整合前快照存于 git 标签 `v3.1-pre-consolidation-archive`。
- **目录索引**：[`docs/CATALOG.md`](../../docs/CATALOG.md)

---

## 1. 背景、统一框架与整合说明

在远离平衡态的有限状态连续时间马尔可夫跳跃网络中，当外部控制参数 $\lambda$ 扰动各跃迁速率的对数值 $d_e=\partial_\lambda\ln W_e$ 时，系统非平衡稳态分布 $\pi(W)$ 的响应受网络拓扑约束。由 Kirchhoff–Tutte 有向矩阵树定理，稳态概率正比于指向各根节点 $r$ 的生成内树权重和 $A_r(W)$，其对数响应为

$$
\partial_\lambda\ln\pi_r(W)=F_r(W,d)-\sum_{k\in V}\pi_k(W)F_k(W,d),
\qquad
F_r(W,d)=\sum_{e\in E}P_{r,e}(W)\,d_e,
$$

其中 $P_{r,e}(W)$ 是根为 $r$ 的生成内树包含有向边 $e$ 的边际概率。Fancher 与 Horowitz（arXiv:2607.12096v1）把 $N$ 个根的生成内树打包为树族 $\sigma=(T_1^\sigma,\dots,T_N^\sigma)\in\mathcal{F}(G)$，记其有向边多重集为 $m(\sigma)$，定义唯一可构造树族 $\mathcal{U}(G)$ 与严格主导树族 $\mathcal{D}(G)\subseteq\mathcal{U}(G)$，并提出凸响应表示（Eq.\,(6)）、可观测量敏感度界（Eq.\,(8)）以及补充材料定理 1（SI Theorem 1，$\mathcal{U}(G)=\mathcal{D}(G)$）。

本文用统一记号与矩阵树框架整合两篇原预印本的全部结果，并保留无除法多项式伴随间隙恒等式与未归一化边和 $B_{r,e}(W)=\sum_{T\ni e}\omega_W(T)$ 的定义：当速率允许趋零时，所有定义均按不含除法的有限和读取，相关恒等式是 $W$ 的多项式且在 $(v,d)$ 上双线性，故可由正速率极限或直接沿严格正环流 $W=q$ 延拓。全文分为三部分：

- **Part I（Sections 2–5）**：纯速率层级、两条尖锐阈值、$Q_3$ 勘误与 SI Theorem 1；
- **Part II（Sections 6–11）**：固定 $(W,d)$ 猜想 C 的完整理论（含基础性的伴随三线性对偶与全 $N$ 二值切割层次）；
- **Part III（Sections 12–13）**：外部六状态精确算术证据与统一 Lean 4 验证附录。

---

## 2. 核心结论速览

| 主题方向 | 精确数学结论与核心常数 | 论文位置 | 验证方式 |
| --- | --- | --- | --- |
| **$\mathrm{A}\iff\mathrm{B}$ 等价性** | 任意有限无自环有向（多重）图上，未中心化与中心化 $d$-无关凸性的可行权重多面体完全一致 | Sec. 2.1, Thm. 2.1 | Lean 4 内核 |
| **状态数尖锐阈值（$4\mid 5$）** | 所有强连通多重图满足 A、B 当且仅当 $N\le 4$（$K_4$：$93$ 个三次单项式以单位整数权分解入 $78$ 个 $\mathcal{D}$ 族）；对一切 $N\ge 5$，完全双有向图 $K_N$ 存在正速率反例 | Sec. 2.2–2.3, Thm. 2.2–2.3 | Lean 4 内核 |
| **最小反例 $G_{5,8}$ 与严格分离** | $5$ 态 $8$ 弧图 $G_{5,8}$（根树数 $(1,4,5,2,7)$，$\lvert\mathcal{U}\rvert=12$）在 $W_{\mathrm{n5}}\in\{1,2\}^8$ 处推翻 A、B（$L_{\mathrm{n5}}=1438/1425$，归一化间隔 $13/7125$），却对一切 $W>0, d\in\mathbb{R}^8$ 恒满足 $\mathrm{C}'$ 与 C；类级猜想 C 在 $H_{5,8}$ 处被证伪（间隔 $2/13$） | Sec. 2.3–2.4, Thm. 2.4, Rem. 2.5 | Lean 4 内核（类级反例为精确有理数） |
| **图子式 / 树宽阈值（$2\mid 3$）** | 任意规模 $K_4$-minor-free（树宽 $\mathrm{tw}\le 2$ / 串并联）强连通多重图无条件满足 $\mathrm{A}_{\mathrm{dom}}$、A、B、C 与 Eq.\,(8)；失效即刻发生在 $\mathrm{tw}=3$ 的 $G_{5,8}$（底层 $4$-轮 $W_4$ 含 $K_4$ 子式）。独立覆盖 $C_N$（$\lvert\mathcal{U}\rvert=2^{N+1}-N-2$）、仙人掌图、$\Theta(a_1,\dots,a_k)$、$K_{2,k}$、单分支 / 双圈（$\beta_1\le 2$）与细致平衡网络；树宽 $\le 2$ 与无 $K_4$ 子式的等价经显式树分解在 Lean 中证明 | Sec. 3.1–3.6, Thm. 3.1–3.4 | Lean 4 内核 |
| **Gibbs 类结构与边界射线** | 精确分解 $F(W,d)=\sum_m \nu_m(W)\bar s_m(d)$；所有 $\lvert C\rvert\ge 2$ 类均非 $\operatorname{Newt}(\mathcal{Z})$ 极点/严格顶点；对数线性射线 $W_t=e^{t\ell}$ 收敛到暴露面均匀平均；类级充分条件与 $\mathcal{U}(G)=\mathcal{F}(G)\implies\mathrm{C}$ | Sec. 4, Prop. 4.1–4.3, Thm. 4.4 | Lean 4 内核（`Gibbs.lean`） |
| **SI Theorem 1（$\mathcal{U}=\mathcal{D}$）** | 逐根严格主导与多重集严格暴露同法向量完全等价；$5$ 个基准图（$G_{5,8}, H_{5,8}, K_4, C_6+3\text{弦}, K_{2,3}$）全部 $642/642$ 唯一族获逐根整数内核证书（$319{,}464$ 个树族）；全 $N$ 定理：$\mathcal{U}(G)=\mathcal{D}(G)\iff$ cyclic-swap-free，且 $\lvert\operatorname{supp}(\sigma)\rvert\le 2N-2$ | Sec. 4, Thm. 4.5–4.6, Tab. 2 | Lean 4 内核（$642/642$ 为内核证书） |
| **$Q_3$ 最小敏感度勘误** | Gray 码有向 $8$-圈主导族在 $\pi_{000}=\pi_{111}=1/2$ 处给出 $G_{000}=3, G_{111}=4$、协方差 $1/4 < 3/4$，且严格正有限速率任意逼近 $1/4$（整速率见证达 $0.25490$）；$384^2$ 全枚举显示额外边不相交筛选（$726$ 对）会复现原 $3/4$ 界（因未获取原脚本，原文实际筛选方式未经验证） | Sec. 5, Thm. 5.1, Fig. 5 | Lean 4 内核（$384^2$ 枚举为外部精确算术） |
| **伴随对偶与全 $N$ 二值切割** | 无行列式坍缩 $(u^\top P)_{a\to b}=q_{a\to b}(v_b-v_a)$；平衡拉普拉斯满射到 $\mathbf{1}^\perp$ 且 $\mathrm{C}\iff\text{Eq.\,(8)}$；单主导族覆盖双侧/单侧强连通割、一切单点割、$\min(\lvert L\rvert,\lvert R\rvert)=2$ 纯二分割、Voronoi 强连通割及 $N\le 5$ 双有向图全部割；$K_{2,2}$ 证伪逐点 GCS（裕度 $\le -2$） | Sec. 6.1–6.3, Thm. 6.1–6.3, Prop. 6.4 | Lean 4 内核（障碍分析为精确有理数） |
| **环流极小极大对偶** | 固定 $(v,d)$：全局伴随界 $\iff$ 环流单纯形上的自适应单族界 $\iff$ 存在与速率无关的 $\theta\in\Delta(\mathcal{U}(G))$ 与 Bellman–Ford 势 $\varphi$ 满足弧障碍不等式；对固定 $(q,v)$，对所有 $d$ 成立等价于存在依赖 $(q,v)$ 的弧级混合权 $\theta(q,v)$ 消除 $d$ | Sec. 7.1, Thm. 7.3–7.4 | Lean 4 内核 |
| **循环射线零能量族** | 每条简单有向圈 $C$ 存在一个 $\alpha\in\mathcal{U}(G)\cap\mathcal{D}(G)$，使所有 $t,v,d$ 下 $\mathcal{E}_\alpha(t\cdot\mathrm{cyc}_C;v,d)=0$ | Sec. 7.2, Thm. 7.5 | Lean 4 内核 |
| **$2N-2$ 稀疏归约** | 若存在反例，则可在某个强连通生成子图上构造新的稀疏正环流 $p$（正弧数 $\le2N-2$，具独立流支撑）作为反例；结合 $K_4$ 子式定理，该稀疏反例必含 $K_4$ 子式 | Sec. 7.3, Thm. 7.8, Lem. 7.6–7.7 | Lean 4 内核 |
| **有界头归约与 Gate 2** | 任意 $k$：$\mathrm{MixedAt}\,k\iff\mathrm{BoundedHead}\,k\,(4k-3)$；$k=3$：$9$ 顶点障碍等价、组合形状与环路覆盖筛选；由 `BoundedHead.lean` 的 `bounded_head`、`all_sides` 与全 $N$ 二值切割定理 `binary_cuts`（`BinaryCuts.lean`）证明；唯一前驱时单族无条件成立（`Relay.lean` 的 `unique_in_potential`、`bipartite_unique_in_eq8`） | Sec. 8, Thm. 8.2, Cor. 8.3, Thm. 8.4 | Lean 4 内核 |
| **零权子图汇分量归纳** | 对任意无自环强连通图、任意割 $S$、任意 $d$：存在与速率无关的 $(\theta,\psi)$ 满足混合二值切割势；全部 $2^N-2$ 个非平凡二值切割无条件成立；$53{,}717\to0$ 模板 | Sec. 9, Thm. 9.4, Cor. 9.5–9.6 | Lean 4 内核 |
| **五状态完整定理** | 任意 $N\le5$ 无自环强连通图：猜想 C、全局伴随界与 Eq.\,(8) 无条件成立；$34{,}059$ 带标号 / $306$ 轨道 / $10$ 奇异 / $62/62$ 有效轨道（含 $293$、$300$；$305$ 正则） | Sec. 10, Thm. 10.1, Prop. 10.2, Cor. 10.3 | Lean 4 内核 |
| **严格维度分离** | A/B 在 $N=5$ 失效（$G_{5,8}$），但固定 $(W,d)$ C 在全部 $N\le5$ 无条件成立 | Sec. 10, Cor. 10.3 | Lean 4 内核 |
| **全 $N$ 多能级推广** | 循环对齐势（任意 $v$）；单源共同边际；单非常值行数据；局部支撑界 $\lvert s\rvert+2\le\lvert A\rvert+\lvert B\rvert$（$\lvert E\rvert+2\le\lvert V_{\rm endpoints}\rvert+\lvert V_{\rm tails}\rvert$） | Sec. 11, Thm. 11.2–11.5 | Lean 4 内核 |
| **六状态外部普查** | **外部精确计算**：$7{,}520$ 强连通类，$3{,}608$ 含 $K_4$ 子式，局部界排除 $844$，$2{,}201/2{,}764$ 获全正速率证书（$m=8$: $21/21$，$m=9$: $393/393$，$m=10$: $1{,}787/2{,}350$），仅剩 $563$ 个十弧类；$100{,}768+14{,}136$ 次精确复核 0 负例 | Sec. 12.1, Fig. 8 | 外部精确算术（非 Lean） |
| **九弧 $K_{3,3}$ 类 $1722$ 障碍** | **外部精确计算**：$N=6$ 九弧类 $1722$（底层无向图 $K_{3,3}$，含 $K_4$ 细分但本身不是；外部九弧速率锥证书已覆盖），$7{,}200$ 条逐步非负出口平移路径，$4{,}320$ 条死路，$2{,}880$ 条终止于能量 $-66$ 或 $-10$；$13$ 个唯一可构造族，最佳剩余 $+170$；是直接出口平移策略的障碍，**不是**猜想 C 的反例；其余 $563$ 个未决类均为十弧类 | Sec. 12.2, Fig. 8 | 外部精确算术（非 Lean） |

**量词顺序（关键）**：全 $N$ 二值切割与循环对齐定理中的混合权 $\theta\in\Delta(\mathcal{U}(G))$ 与势 $\psi$ **不依赖速率 $W$**；单源共同边际定理中的混合权 $\theta(W,x)$ **依赖速率 $W$ 与源点 $x$**；弧级混合条件（Thm. 7.4）的权重 $\theta(q,v)$ **依赖 $(q,v)$**；对每个 $W>0$ 存在的见证主导族 $\alpha$ **可以依赖 $W$**（及观测数据），但并非“同一个单族对所有 $W$”成立。

---

## 3. 证明机制与矢量图

论文包含八张 TikZ 矢量图（统一 `formalchem-paper.sty` 配色与字号）：

- **Figure 1**（p.4）：逻辑层级 $\mathrm{A}_{\mathrm{dom}}\implies(\mathrm{A}\iff\mathrm{B})\subsetneq\mathrm{C}'\implies(\mathrm{C}\iff\text{Eq.\,(8)})$、状态数尖锐阈值（$4\mid5$）与图子式/树宽尖锐阈值（$2\mid3$）。
- **Figure 2**（p.6）：状态数 $\times$ 势/可观测量类别的相图（内核已证 / 外部部分覆盖 / 开放），以及 Part II 五步证明管线与 Part I 的接口。
- **Figure 3**（p.8）：最小 $5$ 态 $8$ 弧反例 $G_{5,8}$ 的平面 $W_4$ 嵌入、$K_4$ 子式分支集与精确有理数证书。
- **Figure 4**（p.11）：$K_4$-minor-free 多重图的双重强归纳（对称边对拆分与 Dirac 二度消去）。
- **Figure 5**（p.16）：$Q_3$ 最小灵敏度勘误（Gray 码 $8$-圈、$384^2$ 端点对普查与有限速率极限）。
- **Figure 6**（p.18）：伴随三线性坍缩的单圈双射与双有向 $K_{2,2}$ 的 GCS 证伪 / 环路分离。
- **Figure 7**（p.30）：零权子图汇分量归纳机制与五状态完整核查管线（$34{,}059$ 带标号 / $306$ 轨道 / $10$ 奇异 / $62$ 有效）。
- **Figure 8**（p.34）：六状态稀疏普查漏斗、按弧数覆盖率与九弧 $K_{3,3}$ 类 $1722$ 障碍（**外部精确计算，非 Lean**）。

---

## 4. Lean 4 形式化与诚信边界

- **总体规模**：原生 v4 库位于 [`lean/FormalChemResearch/FancherHorowitz/`](../../lean/FormalChemResearch/FancherHorowitz/)，基于 **Lean 4.36.0**、**Mathlib v4.36.0**、**`chemlib@v0.29.0`** 与 **`FormalChem@v0.6.3`**，共 **141 个 `.lean` 模块、27,072 行、1,282 条定理/引理声明**：顶层 112 个模块（22,458 行）加 29 个模块的 `Certificates/` 目录（4,614 行）。库直接消费上游 `Chemlib.Foundations.MatrixTree`、`Chemlib.StatisticalMechanics.BoltzmannGibbs`、`FormalChem.Foundations.BirkhoffVonNeumann` 与 `FormalChem.Composition.MarkovComposition.Processes`。
  - **模块分组**：(1) 核心层级、尖锐阈值、$G_{5,8}$ 与 $K_4$ 子式理论：30 模块、7,305 行（`Spanning`、`FourMixture`、`Uncentered`、`FiveSeparator`、`FiveState`、`Minor`、`MinorThreshold`、`Theta`、`ChannelLift`、`PairContraction`、`Suppression` 等）；(2) CTMC、树宽与响应界：8 模块、1,166 行（`MarkovTree`、`MasterEquation`、`Response`、`Reversible`、`Width`、`WidthResponse`、`RowBridge`、`ClassCenter`）；(3) Part II 猜想 C、极小极大、稀疏归约、二值切割与五状态装配：32 模块、5,915 行；(4) SI Theorem 1、Gibbs 类、暴露与 $Q_3$ 勘误：12 模块、2,322 行（`Gibbs`、`Exchange`、`IntegerExposure`、`SI1`、`Benchmarks`、`Cube`、`Gray`、`Erratum` 等）；(5) 五状态证书表与审计：30 模块、5,750 行（`OrbitTable`、`OrbitFilter`、`Profiles0`–`7`、`Chamber52`–`Chamber305`、`CaseCover`、`ExposedPoints`、`OrthantBounds`、`Main`、`Audit`）。
  - **`Certificates/`（29 模块、4,614 行）**：`Exposure`、`SI1`、`G5`、`H58`、`K4`、`Cycle6`、`K23`（$642/642$ 逐根证书）；`Chamber`、`Chart`、`Assembly`、`Charts0`–`Charts7`、`Weights0`–`Weights7`（$78$ 族 $K_4$ 图卡与压缩有理权）；`Convolution`、`Orthants`、`Census`。
- **内核审计与标准公理**：全部文件满足 **`0 sorry`、`0 admit`、`0 native_decide`、`0` 自定义公理、`0 unsafe/implemented_by/extern`**，开启 `autoImplicit=false` 与 `relaxedAutoImplicit=false`；[`Audit.lean`](../../lean/FormalChemResearch/FancherHorowitz/Audit.lean) 记录 **349 条 `#print axioms` 指令**，全部声明仅依赖 `{propext, Classical.choice, Quot.sound}`，非标准公理数为 0。
- **外部证据边界**：六状态普查（$2{,}201/2{,}764$ 全正速率外部证书、局部界排除 $844$、$563$ 个未决十弧类）、$100{,}768+14{,}136$ 次精确复核，以及九弧类 $1722$（底层 $K_{3,3}$）$7{,}200$ 路径三能级障碍，均为**仓外精确整数/有理数计算结果**，不是 Lean 内核定理，相关脚本也未随仓库分发；项目记录状态为 `partial`，且不得写成 Lean 已证。Part I 的 $K_5$ 外部普查（$21{,}589/21{,}589$）与 $N=4\text{--}12$ 普查同样为外部精确算术交叉验证，SI Theorem 1 本身已由内核 `all_n_si1` 无条件覆盖。
- **开放前沿**：一般强连通图的固定 $(W,d)$ 猜想 C 在 $N\ge6$ 仍开放（超出全 $N$ 二值切割、循环对齐势、单源边际与单非常值行类以及 $N\le5$ 内核定理）；六状态剩余的 $563$ 个十弧类尚未被内核覆盖。$\mathrm{C}'$ 是否与 C 分离亦未决。

### 复现命令

```bash
# 从仓库根目录构建与核验（仅 CPU；Lean 4.36.0 / Mathlib v4.36.0 / chemlib@v0.29.0 / FormalChem@v0.6.3）
lake build FormalChemResearch.FancherHorowitz.Main FormalChemResearch.FancherHorowitz.Audit
python3 -B scripts/verify.py fancher-horowitz-tur --in-tree-only
```

`verify.py` 检查 `Audit.lean` 中全部 349 条公理报告（零非标准公理）。

---

## 5. 页面导读（41 页 PDF）

| 内容 | 页码 |
|---|---|
| 标题、摘要、验证框 | 1–2 |
| Section 1（引言、逻辑层级、主结果）；Figure 1；Table 1；Figure 2 | 2–6（Figure 1 p.4、Table 1 p.5、Figure 2 p.6） |
| Part I；Section 2（状态数阈值、$G_{5,8}$、严格分离）；Figure 3 | 4–8（Figure 3 p.8） |
| Section 3（无限正类、$K_4$ 子式阈值）；Figure 4 | 9–12（Figure 4 p.12） |
| Section 4（Gibbs 类、暴露等价、SI Theorem 1）；Table 2 | 13–16（Table 2 p.15） |
| Section 5（$Q_3$ 勘误）；Figure 5 | 16–17（Figure 5 p.16） |
| Part II；Section 6（伴随对偶、二值切割、排除路径）；Figure 6 | 17–20（Figure 6 p.18） |
| Section 7（环流极小极大、循环射线、稀疏归约） | 21–24 |
| Section 8（有界头归约、Gate 2） | 25–27 |
| Section 9（零权汇分量归纳、全 $N$ 二值切割） | 27–29 |
| Section 10（五状态解决、维度分离）；Figure 7 | 29–32（Figure 7 p.30） |
| Section 11（循环对齐、单源边际、单行、局部支撑界） | 32–33 |
| Part III；Section 12（六状态外部证据）；Figure 8 | 34–35（Figure 8 p.34） |
| Section 13（统一验证；Tables 3–8） | 35–40（Tables 3–8 位于 p.37–40） |
| Section 14（讨论、开放问题、致谢） | 38–41 |
| 参考文献 | 41 |

---

## 6. 参见

- Lean 源码：[`lean/FormalChemResearch/FancherHorowitz/`](../../lean/FormalChemResearch/FancherHorowitz/)
- 仓库总览：[`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
- 整合来源快照：git 标签 `v3.1-pre-consolidation-archive`（原 Study #20 / aiXiv:2612.09698 与 Study #26 / aiXiv:2612.10254 的独立版本）
