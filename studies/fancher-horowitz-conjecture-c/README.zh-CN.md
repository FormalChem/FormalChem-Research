# Fancher–Horowitz 猜想 C 的环流极小极大对偶、全 $N$ 二值切割与完整五状态解决

> **一句话核心结论**：围绕 Fancher 与 Horowitz（arXiv:2607.12096）的固定 $(W,d)$ 猜想 C，本文建立了环流极小极大对偶与 $2N-2$ 弧稀疏归约，证明了全 $N$ 任意无自环强连通图的全部 $2^N-2$ 个二值切割（零权子图汇分量归纳，取消全部 $53{,}717$ 个外部枚举模板），并在 Lean 4 内核中完整解决了五状态情形（$34{,}059$ 个带标号图 / $306$ 个 $S_5$ 轨道 / $10$ 个恒奇异轨道 / $62/62$ 个有效轨道证书），从而证明固定 $(W,d)$ 猜想 C 在全部 $N\le5$ 上无条件成立，与纯速率 A/B 在 $N=5$ 处的失效形成严格维度分离。

- **英文原题**：*Circulation Minimax Duality, All-$N$ Binary Cuts, and the Complete Five-State Solution of the Fancher–Horowitz Conjecture C*
- **论文全文（22 页 PDF）**：[`paper/main.pdf`](paper/main.pdf)（源码 [`paper/main.tex`](paper/main.tex)、参考文献 [`paper/references.bib`](paper/references.bib)）
- **Lean 4 形式化目录**：[`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/)
- **前作**：[`studies/fancher-horowitz-tur/`](../fancher-horowitz-tur/)（Study #20）
- **目录索引**：[`docs/CATALOG.md`](../../docs/CATALOG.md)

---

## 1. 背景、承接与增量

Study #20（`fancher-horowitz-tur`）解决了 Fancher–Horowitz 猜想体系中的纯速率部分：确立了状态数阈值（$N\le4$ 成立、$N\ge5$ 由显式 $G_{5,8}$ 反驳）、图子式阈值（无 $K_4$ 子式 / 树宽 $\le2$ 的全部多重图成立）、伴随三线性坍缩与 Eq.\,(8) 等价性、对 $\min(|L|,|R|)\le2$ 的全 $N$ 二值切割层次、Gibbs 类结构与 SI Theorem 1 的全 $N$ 证明。其留下的核心开放问题是：**一般 $N\ge5$ 强连通有向图上的固定 $(W,d)$ 猜想 C**，以及纯二分切割 $\min(|L|,|R|)=3$ 的障碍（此前只能外部枚举 $53{,}717$ 个有界图类）。

本文在 5 个新批次、共 **66 个 Lean 4 模块（15,814 行、544 个公开 `theorem` 声明）** 中完成了五项推进，使 `lean/Conjectures/FancherHorowitz/` 达到 **126 个文件、40,832 行、1,006 个源级 `theorem` 声明**（标准三公理 `{propext, Classical.choice, Quot.sound}`，0 `sorry`、0 `native_decide`、0 自定义公理）：

1. **环流极小极大对偶与稀疏归约**：把固定 $(v,d)$ 的全局伴随界等价改写为归一化环流多面体上的自适应单族界、单一与速率无关的混合权 $\theta\in\Delta(\mathcal U(G))$ 加 Bellman–Ford 势 $\varphi$ 的弧障碍不等式（对固定的 $(v,d)$ 成立），以及消除 $d$ 的弧级混合条件（Thm. 2.4；其权重 $\theta(q,v)$ 可以依赖固定环流 $q$ 与势 $v$）；每个反例可归约到至多 $2N-2$ 条正弧、强连通生成子图且具独立支撑的稀疏支撑，并必然带有 $K_4$ 子式。
2. **任意左侧规模 $k$ 的有界头归约与 Gate 2**：证明 $\mathrm{MixedAt}\,k\iff\mathrm{BoundedHead}\,k\,(4k-3)$；$k=3$ 时化为 $9$ 个顶点的有界检验、纯组合障碍形状与环路覆盖证书筛选；并给出右侧每点唯一前驱时的无条件单族定理（任意 $N$ 与两侧规模）。
3. **零权子图汇分量归纳：全 $N$ 二值切割**：仅用 600 行证明，对任意有限强连通有向图和任意割 $S\subseteq V$、任意 $d$，存在与速率无关的 $\theta,\psi$ 满足混合二值切割势；$k=3$ 成为无条件定理，把 $53{,}717$ 个外部图类压缩为 $0$ 个枚举模板。
4. **完整五状态解决**：对任意 $N\le5$ 的无自环强连通有向图，无条件证明猜想 C、全局伴随界与 Eq.\,(8)。归约到至多 $8$ 弧的稀疏强连通支撑后，对 $34{,}059$ 个带标号图（$306$ 个 $S_5$ 轨道）进行内核验证：$10$ 个轨道由秩障碍排除，$62/62$ 个有效轨道由图表分解、整数见证点与齐次锥证书在内核中覆盖（含 $293$ 与 $300$ 号难例；$305$ 号正则）。与 Study #20 合并得到严格维度分离：A/B 在 $N=5$ 失效，而固定 $(W,d)$ 猜想 C 在全部 $N\le5$ 上成立。
5. **全 $N$ 多能级推广**：任意顶点势的循环对齐势定理、单源共同边际（一个与速率有关的混合权同时匹配所有根的某一行边际）、单非常值行数据定理，以及局部支撑界：对尾集过滤 $s=\{e\in\mathrm{supp}\,q:e_1\in B\}$ 与 $A=B\cup\pi_2(s)$，有 $|s|+2\le|A|+|B|$。

**量词顺序（关键）**：全 $N$ 二值切割与循环对齐定理中的混合权 $\theta\in\Delta(\mathcal U(G))$ 与势 $\psi$ **不依赖速率 $W$**；单源共同边际定理中的混合权 $\theta(W,x)$ **依赖速率 $W$ 与源点 $x$**；弧级混合条件（Thm. 2.4）的权重 $\theta(q,v)$ **依赖 $(q,v)$**；对每个 $W>0$ 存在的见证主导族 $\alpha$ **可以依赖 $W$**（及观测数据），但并非“同一个单族对所有 $W$”成立。

---

## 2. 核心结论速览

| 主题 | 精确数学结论与核心常数 | 论文位置 | 验证方式 |
| --- | --- | --- | --- |
| **环流极小极大对偶** | 固定 $(v,d)$：全局伴随界 $\iff$ 环流单纯形上的自适应单族界 $\iff$ 存在与速率无关的 $\theta\in\Delta(\mathcal U(G))$ 与 Bellman–Ford 势 $\varphi$ 满足弧障碍不等式；对固定 $(q,v)$，对所有 $d$ 成立等价于存在依赖 $(q,v)$ 的弧级混合权 $\theta(q,v)$ 消除 $d$ | Thm. 2.3、Thm. 2.4 | Lean 4 内核 |
| **循环射线零能量族** | 每条简单有向圈 $C$ 存在一个 $\alpha\in\mathcal U(G)\cap\mathcal D(G)$，使所有 $t,v,d$ 下 $\mathcal E_\alpha(t\cdot\mathrm{cyc}_C;v,d)=0$ | Thm. 2.5 | Lean 4 内核 |
| **$2N-2$ 稀疏归约** | 若存在反例，则可在某个强连通生成子图上构造新的稀疏正环流 $p$（正弧数 $\le2N-2$，具独立流支撑）作为反例；结合 Study #20 的 $K_4$ 子式定理，该稀疏反例必含 $K_4$ 子式 | Thm. 2.8、Lem. 2.6–2.7 | Lean 4 内核 |
| **有界头归约与 Gate 2** | 任意 $k$：$\mathrm{MixedAt}\,k\iff\mathrm{BoundedHead}\,k\,(4k-3)$；$k=3$：$9$ 顶点障碍等价、组合形状与环路覆盖筛选；唯一前驱时单族无条件成立 | Thm. 3.2、Cor. 3.3、Thm. 3.4 | Lean 4 内核 |
| **零权子图汇分量归纳** | 对任意无自环强连通图、任意割 $S$、任意 $d$：存在与速率无关的 $(\theta,\psi)$ 满足混合二值切割势；全部 $2^N-2$ 个非平凡二值切割无条件成立；$53{,}717\to0$ 模板 | Thm. 4.4、Cor. 4.5–4.6 | Lean 4 内核 |
| **五状态完整定理** | 任意 $N\le5$ 无自环强连通图：猜想 C、全局伴随界与 Eq.\,(8) 无条件成立；$34{,}059$ 带标号 / $306$ 轨道 / $10$ 奇异 / $62/62$ 有效轨道（含 $293$、$300$；$305$ 正则） | Thm. 5.1、Prop. 5.2、Cor. 5.3 | Lean 4 内核 |
| **严格维度分离** | A/B 在 $N=5$ 失效（$G_{5,8}$），但固定 $(W,d)$ C 在全部 $N\le5$ 无条件成立 | Cor. 5.3 | Lean 4 内核 |
| **全 $N$ 多能级推广** | 循环对齐势（任意 $v$）；单源共同边际；单非常值行数据；局部支撑界 $|s|+2\le|A|+|B|$（$|E|+2\le|V_{\rm endpoints}|+|V_{\rm tails}|$） | Thm. 6.2–6.3、Cor. 6.4、Thm. 6.5、Cor. 6.6 | Lean 4 内核 |
| **六状态外部普查** | **外部精确计算**：$7{,}520$ 强连通类，$3{,}608$ 含 $K_4$ 子式，局部界排除 $844$，$2{,}201/2{,}764$ 获全正速率证书（$m=8$: $21/21$，$m=9$: $393/393$，$m=10$: $1{,}787/2{,}350$），仅剩 $563$ 个十弧类；$100{,}768+14{,}136$ 次精确复核 0 负例 | Sec. 7.1、Fig. 3 | 外部精确算术（非 Lean） |
| **九弧 $K_{3,3}$ 类 $1722$ 障碍** | **外部精确计算**：$N=6$ 九弧类 $1722$（底层无向图 $K_{3,3}$，含 $K_4$ 细分但本身不是；外部九弧速率锥证书已覆盖），$7{,}200$ 条逐步非负出口平移路径，$4{,}320$ 条死路，$2{,}880$ 条终止于能量 $-66$ 或 $-10$；$13$ 个唯一可构造族，最佳剩余 $+170$；是直接出口平移策略的障碍，**不是**猜想 C 的反例；其余 $563$ 个未决类均为十弧类 | Sec. 7.2、Fig. 3 | 外部精确算术（非 Lean） |

---

## 3. 证明机制与矢量图

论文包含三张 TikZ 矢量图：

- **Figure 1**（p.4）：状态数 $\times$ 势/可观测量类别的相图（内核已证 / 外部部分覆盖 / 开放），以及五步证明管线与 Study #20 的接口。
- **Figure 2**（p.13）：(a) 零权子图汇分量归纳机制：符号行归一化、汇分量出口平移 $d\mapsto d-t\,\mathbf 1_{\mathrm{exit}(C)}$、目标函数更新；(b) 五状态完整核查管线：任意反例 $\to$ $2N-2=8$ 弧稀疏强连通支撑 $\to$ $306$ 个 $S_5$ 轨道 $\to$ $10$ 奇异 + $62$ 有效 $\to$ 内核证书。
- **Figure 3**（p.17）：六状态稀疏普查漏斗、按弧数覆盖率与九弧 $K_{3,3}$ 类 $1722$ 障碍（**外部精确计算，非 Lean**）。

---

## 4. Lean 4 形式化与诚信边界

- **新增 66 个模块（5 批、15,814 行、544 个公开定理声明）**：
  - Batch 1（5 文件、1,051 行）：`FixedWDAndSI1/QAdaptive.lean` + `QAdaptive/{Flow,Cycle,Sparse,Reduction}.lean`；
  - Batch 2（11 文件、1,953 行）：`BipartiteCutMin3.lean` + `BipartiteGate2/{Dual,Certificates,Embedding,Transfer,Localization,Thin,Completion,Transport,Bounded,Relay}.lean`；
  - Batch 3（5 文件、600 行）：`BipartiteCutMin3Complete.lean` + `BipartiteGate2/FiniteCover3/{TightExit,Shift,Potential,Relabel}.lean`；
  - Batch 4（38 文件、11,213 行）：`FixedWDAndSI1/N5CompleteC.lean` + `N5CompleteC/*.lean`；
  - Batch 5（7 文件、997 行）：`AllNConjectureC.lean` + `AllNConjectureC/{Paths,Harmonic,Marginals,LevelShift,Aligned,LocalSupport}.lean`。
- **内核审计**：全部使用标准三公理；最终批次实时审计行记录为 `Lean.collectAxioms modules=126 unique=7883 AllNConjectureC=62 union=[Quot.sound, Classical.choice, propext] nonstandard=0`。
- **外部证据边界**：六状态普查（$2{,}201/2{,}764$ 全正速率外部证书、局部界排除 $844$、$563$ 个未决十弧类）、$100{,}768+14{,}136$ 次精确复核，以及九弧类 $1722$（底层 $K_{3,3}$）$7{,}200$ 路径三能级障碍，均为**仓外精确整数/有理数计算结果**，不是 Lean 内核定理，相关脚本也未随仓库分发；项目记录状态为 `partial`，且不得写成 Lean 已证。
- **开放前沿**：一般强连通图的固定 $(W,d)$ 猜想 C 在 $N\ge6$ 仍开放（超出全 $N$ 二值切割、循环对齐势、单源边际与单非常值行类以及 $N\le5$ 内核定理）；六状态剩余的 $563$ 个十弧类尚未被内核覆盖。

### 复现命令

```bash
# 构建五个新批次（仅 CPU；Lean 4.36.0 / Mathlib v4.36.0）
lake build Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive \
  Conjectures.FancherHorowitz.BipartiteCutMin3 \
  Conjectures.FancherHorowitz.BipartiteCutMin3Complete \
  Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC \
  Conjectures.FancherHorowitz.AllNConjectureC

# 公理审计（按声明所属模块分组）
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive \
  FancherHorowitz.FixedWDAndSI1.conjectureC_iff_forall_circulation_single_family \
  FancherHorowitz.FixedWDAndSI1.minimax_theta_phi_of_forall_circulation
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.FixedWDAndSI1.QAdaptive.Reduction \
  FancherHorowitz.FixedWDAndSI1.exists_sparse_strong_counterexample \
  FancherHorowitz.FixedWDAndSI1.conjectureC_of_sparse_strong_cases
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.BipartiteGate2.Bounded \
  FancherHorowitz.BipartiteGate2.mixed_iff_bounded_head
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.BipartiteCutMin3 \
  FancherHorowitz.bipartite_three_mixed_iff_nine \
  FancherHorowitz.bipartite_unique_in_eq8
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.BipartiteCutMin3Complete \
  FancherHorowitz.bounded_head_three_nine_unconditional \
  FancherHorowitz.mixed_at_three_unconditional \
  FancherHorowitz.bipartite_three_eq8_unconditional
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC \
  FancherHorowitz.FixedWDAndSI1.conjectureC_all_n5_stronglyConnected \
  FancherHorowitz.FixedWDAndSI1.conjectureC_all_le5_stronglyConnected \
  FancherHorowitz.FixedWDAndSI1.globalAdjointBound_all_n5_stronglyConnected \
  FancherHorowitz.FixedWDAndSI1.eq8_all_n5_stronglyConnected
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.AllNConjectureC \
  FancherHorowitz.all_n_all_binary_cuts_eq8 \
  FancherHorowitz.all_n_cycle_aligned_eq8 \
  FancherHorowitz.conjectureC_all_N_one_row
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.AllNConjectureC.Marginals \
  FancherHorowitz.AllNConjectureC.source_marginals
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.FancherHorowitz.AllNConjectureC.LocalSupport \
  FancherHorowitz.AllNConjectureC.local_support_bound
```

---

## 5. 页面导读（22 页 PDF）

| 内容 | 页码 |
|---|---|
| 标题、摘要、验证框 | 1 |
| Section 1（引言、设定与主结果） | 2–3 |
| Section 2（环流极小极大、循环射线、稀疏归约） | 3–8 |
| Figure 1（状态/势相图与证明管线）；Table 1（主结果总表） | 4 |
| Section 3（有界头归约、$k=3$ 障碍、唯一前驱 Gate 2） | 8–10 |
| Section 4（零权子图汇分量归纳、全 $N$ 二值切割） | 10–12 |
| Figure 2（证明机制） | 13 |
| Section 5（五状态完整定理） | 12–14 |
| Section 6（全 $N$ 循环对齐、单源边际、局部支撑界） | 14–16 |
| Section 7（六状态外部精确证据与障碍；Figure 3） | 16–18 |
| Section 8（讨论与开放问题） | 18–19 |
| Section 9（形式化验证与制品；Tables 2–3） | 19–21 |
| 参考文献 | 22 |

---

## 6. 参见

- 前作（纯速率阈值、$Q_3$ 勘误与 SI Theorem 1）：[`studies/fancher-horowitz-tur/`](../fancher-horowitz-tur/)
- Lean 源码：[`lean/Conjectures/FancherHorowitz/`](../../lean/Conjectures/FancherHorowitz/)
- 仓库总览：[`README.md`](../../README.md) · [`README.zh-CN.md`](../../README.zh-CN.md)
