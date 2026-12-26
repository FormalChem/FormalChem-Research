# 完整 ERK 双位点磷酸化网络中的三稳态与五个正稳态：论文深度导读

> **一句话核心结论**：针对完整 18 反应质量作用 ERK 双位点磷酸化网络，本文给出显式有理速率与守恒总量 $(c_1,c_2,c_3)=(107/25,37/10,1)$，证明其在同一相容类中存在恰 5 个正稳态且其中恰 3 个 Hurwitz 稳定（呈“稳定—鞍点—稳定—鞍点—稳定”交错分布；三个鞍点的谱指标 `IndexOne`（在对应原稳态根区间及 `poly u = 0` 前提下，恰 1 个正实部、0 个虚轴、8 个负实部特征值，均按代数重数计）已由 Lean 4.36.0 内核证明，见论文 §6.3），并证明普遍上界为 $(5,3)$，从而全面推翻 Obatake–Shiu–Tang–Torres（2019）猜想 5.10 的前半部分；同时给出 $k_{\mathrm{on}}=0$ 的 17 反应子网络显式 $(3,2)$ 见证与匹配上界，证实该猜想后半部分。全部计数上界、显式见证与指定稳态的 Hurwitz 稳定性均在 Lean 4.36.0 与 Mathlib 中完成机器核验。

- **英文原题**：*Tristability and five positive steady states in the full ERK dual-site phosphorylation network: disproof of Conjecture 5.10 and a complete Lean 4 formalization*
- **论文全文**：[main.pdf](paper/main.pdf)（16 页） · [main.tex](paper/main.tex) · [refs.bib](paper/refs.bib)
- **Lean 4 形式化目录**：[`lean/FormalChemResearch/CatalysisHopfERK/`](../../lean/FormalChemResearch/CatalysisHopfERK/)（入口 [`Main.lean`](../../lean/FormalChemResearch/CatalysisHopfERK/Main.lean) 与审计 [`Audit.lean`](../../lean/FormalChemResearch/CatalysisHopfERK/Audit.lean)；共 69 个 ERK 模块、5,258 行、239 条定理/引理声明（其中 237 条公开定理经 `#print axioms` 审计，2 条私有辅助引理）、11 个导出 ERK 主定理，零 `sorry`，基于 `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` 原生构建）

---

## 一、背景与问题难点

细胞外信号调节激酶 ERK 由激酶 MEK 在 Thr183 与 Tyr185 两个位点上磷酸化，并由磷酸酶 MKP3 去磷酸化，是翻译后修饰系统中研究多稳态与开关动力学的标准模型。底物可携带 0、1 或 2 个磷酸基团，其中两种单磷酸化形式 $S_{01}$ 与 $S_{10}$ 互异。修饰按随机顺序（disordered）且部分过程性（partially processive）进行：结合中间体 $S_{01}E$ 既可直接催化生成 $S_{11}+E$，也可解离并再结合为 $S_{01}+E$（通道 4，速率常数 $k_{\mathrm{on}}$）；磷酸酶一侧具有对称结构，且两种酶均不与各自终产物结合（$E$ 不结合 $S_{11}$，$F$ 不结合 $S_{00}$）。完整质量作用模型包含 12 个物种、14 个复合物、18 个反应与 3 条守恒律（总底物 $c_1$、总激酶 $c_2$、总磷酸酶 $c_3$），固定三项总量的正象限截面构成一个**相容类（compatibility class）**（§2，Figure 1、Tables 2–3）。

Markevich 等人（2004）已表明单个双位点循环无需反馈即可产生双稳态，而 Obatake、Shiu、Tang 与 Torres（*J. Math. Biol.* 79:1515–1549, 2019）在系统研究 ERK 调控网络的振荡（Hopf 分岔）与多稳态时，利用混合体积（Bernstein 上界）算得稳态方程复根数的结构上界分别为 $7$（完整 18 反应网络）与 $5$（删除再结合通道 $k_{\mathrm{on}}=0$ 后的 17 反应子网络）。他们推测这两个混合体积上界不能由正实稳态达到，并提出 **Conjecture 5.10**：对完整 ERK 网络与 $k_{\mathrm{on}}=0$ 子网络，任一相容类内正稳态数上限均为 $3$，正稳定稳态数上限均为 $2$。

问题的难点在于混合体积仅约束复解总数，无法直接判定哪些根必然落于非正区域，也难以在 12 维非线性质量作用系统中同时确定精确的实正稳态数与 $9\times 9$ 约化雅可比矩阵的 Hurwitz 稳定性。近期 Correia（2026）证明了 $k_{\mathrm{on}}=0$ 子网络的精确极大值为 $(3,2)$，并给出了完整网络正稳态数的普遍上界 $5$，但完整网络的精确正稳态极大值（仅知处于 $[3,5]$）以及稳定稳态上限仍悬而未决。本文彻底回答了这两个遗留问题。

---

## 二、核心结论速览

### 1. 结果对比表（对应 Table 1、Theorems 9, 13, 15, 17）

| 网络模型 | 消元式次数 / 混合体积 | 猜想 5.10 预测 | 本文精确极大值 | 显式见证守恒总量 $(c_1,c_2,c_3)$ | 稳态交错模式 | 结论状态 |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| 完整 ERK 网络（18 反应） | $7$ | $(3,2)$ | **$(5,3)$** | $(107/25,\,37/10,\,1)$ | 稳定—鞍点—稳定—鞍点—稳定 | 两条断言均被证伪 |
| $k_{\mathrm{on}}=0$ 子网络（17 反应） | $5$ | $(3,2)$ | **$(3,2)$** | $(5,\,7/5,\,1)$ | 稳定—鞍点—稳定 | 两条断言均被证实 |

### 2. 两个核心公式

**（1）普遍计数上界与行列式–斜率恒等式（Theorems 9, 13，Lemma 10，eqs. (12), (17)）**：记自由酶浓度比为 $u = x_2/x_3$。任意容许速率向量（$k_4 = k_{\mathrm{on}} \ge 0$，其余 17 个速率严格为正）下，同一相容类内任意有限正稳态集合 $S$ 与其 Hurwitz 稳定子集 $S_{\mathrm{stab}}$ 满足

$$|S| + 2 \le \deg P \in \{7,5\}, \qquad \det J_{\mathrm{red}}\bigl(x(u)\bigr) = -C(u)\,E_+'(u)\ \ \bigl(C(u) > 0\bigr), \qquad 2|S_{\mathrm{stab}}| \le |S|_{\max} + 1.$$

由此立得完整网络至多有 $5$ 个正稳态与 $3$ 个稳定正稳态，$k_{\mathrm{on}}=0$ 子网络至多有 $3$ 个正稳态与 $2$ 个稳定正稳态。

**（2）完整网络 $(5,3)$ 显式有理见证与七次本原消元多项式（§4.1，Theorem 15，eqs. (18)–(20)）**：按 Table 3 通道顺序取有理速率向量

$$\kappa = \Bigl(400,1,1,1,100,200,2,1,1,1,\tfrac{27}{4},18,1,46,45,201,1,200\Bigr), \qquad (c_1,c_2,c_3) = \Bigl(\tfrac{107}{25},\,\tfrac{37}{10},\,1\Bigr),$$

对应 13 个有效参数 $(1,45,1,200,1,\tfrac{3}{20},\tfrac{2}{5},\tfrac{1}{2},1,200,1,1,1)$，消元得到本原整系数七次多项式

$$P_7(u) = 152000000\,u^7 - 1744768000\,u^6 + 7113505720\,u^5 - 12010303978\,u^4 + 7164741031\,u^3 - 753107032\,u^2 - 249929634\,u + 27040932.$$

$P_7$ 有 7 个实根（Table 4）：1 个负根（$u \approx -0.1716$）、1 个非物理支正根（$u \approx 3.6926$），以及 5 个严格正稳态对应的物理根 $u_1 < u_2 < u_3 < u_4 < u_5$（约 $0.1024, 0.3164, 0.7994, 2.6495, 4.0900$），其中 $u_1, u_3, u_5$ 经精确认证为 Hurwitz 稳定（谱横坐标分别约为 $-0.009244, -0.000830, -0.000920$），$u_2, u_4$ 各含 1 个右半平面特征值（约 $+0.001807, +0.000544$，Tables 5–7）。对 $k_{\mathrm{on}}=0$ 子网络，取速率 $\kappa'$（eq. (21)）与总量 $(5,7/5,1)$，得到五次本原消元式 $P_5(u) = 464350\,u^5 - 702105\,u^4 - 1094184\,u^3 + 1060363\,u^2 - 188832\,u + 4452$（eq. (22)），其 3 个物理根 $u_1 \approx 0.0278, u_2 \approx 0.2072, u_3 \approx 0.5440$ 形成“稳定—鞍点—稳定”结构（Tables 8–9，Theorem 17）。

---

## 三、证明主线

全篇论证由四个相互衔接的代数、几何与计算验证机制构成：

1. **有效参数约简与一维有理参数化（§3.1，Lemmas 1–3）**：18 个速率常数仅通过 13 个无量纲比值 $a_1,\dots,a_{13}$（eq. (3)）进入稳态方程。利用稳态方程的线性组合，特别是由 5 个物种方程联立消去 $m_3 x_8$ 导出的催化通量平衡 $k_{\mathrm{cat}} x_7 = l_{\mathrm{cat}} x_5$（即 $x_7 = a_1 x_5$），全部 12 个物种浓度可显式写成 $(u, z, y) = (x_2/x_3, x_3, x_5)$ 的有理函数（eqs. (7)–(8)），构成正稳态与正三元组 $(u,z,y)$ 的双射。固定 $(c_1,c_2,c_3)$ 后，消去 $z = c_3 - By > 0$ 使 $c_1 = (A+B)y + Hy/(c_3-By)$ 在 $y \in (0, c_3/B)$ 上严格单调递增，故映射 $x \mapsto u = x_2/x_3$ 在相容类内单射。
2. **单变量消元与两个结构性排除根（§3.2，Lemmas 4–8、Theorem 9）**：消去 $(y,z)$ 并清分母得到多项式 $P(u)$（eq. (12)），其首项系数恒正，且当 $a_8 > 0$ 时 $\deg P = 7$、当 $a_8 = 0$ 时 $\deg P = 5$（Lemma 5），恰好吻合混合体积。关键在于两个结构性根恒不能贡献正稳态：其一，由 $P(0) = (-r)\eta(0)d(0) > 0$ 与奇数次正首项推出必存在负实根 $u_{\mathrm{neg}} < 0$（Lemma 6）；其二，二次方程 (15) 的较大根 $f_-(u) > 1$ 定义了一条 $z < 0$ 的非物理支，其激酶总量 $E_-(u)$ 连续地从 $+\infty$ 降至 $-\infty$，必在某 $u_* > 0$ 处取到 $c_2$ 且满足 $P(u_*) = 0$（Lemma 7）。无除法恒等式 $c_3 d(u) n_r(u) = z d(u)^2$ 表明物理支上 $d n_r \ge 0$ 而非物理支上 $d n_r \le 0$：若 $u_*$ 不落在物理根集中则直接占去第二个根；若重合则必有 $u_* = r$ 且 $(X-r)^2 \mid P$，按重数计仍至少占去两个根。从而 $|S| + 2 \le \deg P$。
3. **行列式–斜率恒等式与稳定态交错上界（§3.3，Lemmas 10–12、Theorem 13）**：在化学计量空间 $\mathcal{S} = \ker(c_1,c_2,c_3)$ 上考察 $9\times 9$ 约化雅可比 $J_{\mathrm{red}}$。选取由物理支切向量 $\frac{d}{du}x(u)$、偏导 $\partial_z x, \partial_y x$ 及 9 个从属物种基构成的 12 列标架，将雅可比化为上块三角阵，其中 $3\times 3$ 守恒总量块行列式正比于 $E_+'(u)$，而 $9\times 9$ 动力学余子式恒满足 $\det K(u) < 0$，由此得到 $\det J_{\mathrm{red}}(x(u)) = -C(u)E_+'(u)$（$C(u) > 0$）。对 $9$ 维实矩阵而言，Hurwitz 稳定强制 $\det J_{\mathrm{red}} < 0$（Lemma 11），即每个稳定稳态必是连续曲线 $E_+(u)$ 对水平线 $c_2$ 的**向上穿越**（$E_+'(u) > 0$，Figure 2）。任意两次相邻向上穿越之间必然夹有至少一次向下穿越（Lemma 12），故 $2|S_{\mathrm{stab}}| \le m + 1$，立即给出稳定态上限 $3$ 与 $2$。
4. **精确有理根隔离与整数区间 Gershgorin 稳定性证书（§4–§6.1）**：避免任何浮点特征值假设，论文先用精确有理隔离区间上的端点异号与介值定理锁定各实根（稳定态与鞍点根均采用精确有理区间：送入 Gershgorin 证书的稳定态根取宽为 $q^{-1} = 10^{-12}$ 的区间，鞍点根先由精确区间细化至同样的窄区间），再清分母将 $J_{\mathrm{red}}(x(u))$ 化为次数不超过 7 的整系数多项式矩阵 $M(u)$。通过人工构造的整数矩阵 $T, B$（元素不超过 8 位数）在 Lean 中严格核验精确恒等式 $TB = d\,I_9$（完整网络三个稳定态的缩放整数 $d(u_1), d(u_3), d(u_5)$ 均约 70 位，见 §6.1），从而 $B M(u) T$ 与 $J_{\mathrm{red}}$ 正比相似；最后逐行对 $q^7 B M(u) T$ 做整数区间定界并应用 Gershgorin 圆盘定理，由内核 `decide` 证明全部圆盘严格落入开左半平面。三个鞍点的 `IndexOne` 由 Lean 内核证明：精确区间细化后，经有理相似变换与闭路径 Gershgorin 圆盘分离，并用紧有序分解商空间上的代数重数同伦不变性传回原矩阵。

```mermaid
flowchart TD
    A["完整 ERK 网络 (12 物种 / 18 反应 / 3 守恒律)"] --> B["13 个有效参数与 1D 有理参数化 (Lemmas 1-3)"]
    B --> C["单变量消元多项式 P(u): 次数 7 (完整) / 5 (k_on = 0) (Lemmas 4-5)"]
    C --> D["结构性扣除 2 根: 负根 u_neg < 0 与非物理支根 u_* > 0 (Lemmas 6-8)"]
    D --> E["正稳态普遍上界: |S| <= 5 (完整) 与 |S| <= 3 (k_on = 0) (Theorem 9)"]
    B --> F["物理支曲线 E_+(u) 与行列式-斜率恒等式 det J_red = -C(u) E_+'(u) (Lemma 10)"]
    F --> G["Hurwitz 稳定 => E_+'(u) > 0 向上穿越 + 交错引理 (Lemmas 11-12)"]
    E --> H["稳定稳态普遍上界: <= 3 (完整) 与 <= 2 (k_on = 0) (Theorem 13)"]
    G --> H
    C --> I["显式有理速率与 10^-12 隔离区间 + 整数矩阵 TB = d I_9 区间 Gershgorin (Sections 4-6)"]
    I --> J["精确极大值: 完整网络 (5,3) 推翻猜想 5.10; k_on = 0 子网络 (3,2) 证实猜想 (Theorems 15, 17)"]
    H --> J
```

---

## 四、Lean 4 形式化与信任边界

全部主定理已在 **Lean 4.36.0**（`leanprover/lean4:v4.36.0`）与 **Mathlib `v4.36.0`** 中完成自包含形式化（§6，Tables 10–11），位于 [`lean/FormalChemResearch/CatalysisHopfERK/`](../../lean/FormalChemResearch/CatalysisHopfERK/)，基于 `chemlib@v0.29.0` + `FormalChem@v0.6.3` 原生构建，分为网络定义与动力学、参数约简与计数、分支几何与见证提升、雅可比与稳定性证书、伴随套件、组装与审计 6 层共 **69 个 ERK 模块**（5,258 行；239 条定理/引理声明，其中 237 条公开定理经 `#print axioms` 审计，2 条私有辅助引理）。

### 导出主定理清单（命名空间 `CatalysisHopfERK.ERK`，分布于 `RootsFull`、`RootsKonZero`、`Counts`、`StableCount` 与 `Main`）

| Lean 声明名称 | 对应数学命题 |
| :--- | :--- |
| `erkFull_five_posEquilibria` | 完整网络在总量 $(107/25, 37/10, 1)$ 下存在 5 个互异正稳态 |
| `erkFull_atMost_five_posEquilibria` | 完整网络任一相容类至多 5 个正稳态 |
| `erkFull_atMost_three_stable_posEquilibria` | 完整网络任一相容类至多 3 个 Hurwitz 稳定正稳态 |
| `erkFull_disproves_conjecture_5_10` | 完整网络显式见证具有 5 个正稳态且其中 3 个 Hurwitz 稳定 |
| `erkKonZero_three_posEquilibria` | $k_{\mathrm{on}}=0$ 子网络在总量 $(5, 7/5, 1)$ 下存在 3 个互异正稳态 |
| `erkKonZero_atMost_three_posEquilibria` | $k_{\mathrm{on}}=0$ 子网络任一相容类至多 3 个正稳态 |
| `erkKonZero_atMost_two_stable_posEquilibria` | $k_{\mathrm{on}}=0$ 子网络任一相容类至多 2 个 Hurwitz 稳定正稳态 |
| `erkKonZero_attains_three_posEquilibria_two_stable` | $k_{\mathrm{on}}=0$ 见证完备刻画该相容类全部正稳态及全部稳定子集（双向等价） |

在完成依赖库 `chemlib@v0.29.0` 与 `FormalChem@v0.6.3` 编译后，可在本仓库内直接通过 `lake build FormalChemResearch.CatalysisHopfERK.Main FormalChemResearch.CatalysisHopfERK.Audit` 构建全部 69 个 ERK 模块（含命名空间 `CatalysisHopfERK.FeliuKaihnsa` 的伴随套件，共 20 个模块），并可用 `python3 -B scripts/verify.py catalysis-hopf-erk --in-tree-only` 复核；本仓库同时随附自动化审计脚本 [`scripts/verify_axioms.sh`](../../scripts/verify_axioms.sh)（`--profile standard_only`）、[`scripts/check_repo.py`](../../scripts/check_repo.py) 与 [`scripts/check_statement_hashes.py`](../../scripts/check_statement_hashes.py)，也可在 Lean 4 中直接对各声明执行 `#print axioms` 独立复核相同公理集。`Audit.lean` 对全部 237 条公开定理输出 `#print axioms`，均仅依赖标准基础公理 `{propext, Classical.choice, Quot.sound}`，源码目录中无任何 `sorry`、`admit`、`native_decide` 或自定义 `axiom`。论文 Table 11 与 §6.2 同时注明：导出的八条计数与见证定理在 Lean 中均以 `PosRates k`（18/17 个速率全为正）为前提，`Active`（$k_4 \ge 0$）形式仅存在于内部定理 `class_count`（`Bound.lean:34`）与 `stable_count`（`StableCount.lean:16`），不对外导出。

### 严格信任边界（§6.3）

论文清晰界定了 Lean 内核已核验与外部辅助计算的边界：
1. **鞍点谱指标已在内核内完成**：三个鞍点（完整网络 $u_2,u_4$；$k_{\mathrm{on}}=0$ 子网络 $u_2$）的对应 Lean 定理均在原稳态根区间及 `poly u = 0` 前提下证明 `IndexOne`，即恰 1 个正实部、0 个虚轴、8 个负实部特征值，均按代数重数计。Hurwitz 到非线性局部渐近稳定（LAS）的推论、吸引盆、滞回及其他全局动力学仍未在 Lean 中形式化。
2. **数值展示与搜索脚本非证明前提**：用于探索见证、生成论文十位展示表、绘图及 100 位 `mpmath` 残差复核（ODE 残差 $\le 6.43\times 10^{-101}$，守恒偏差 $\le 1.19\times 10^{-91}$）的辅助 Python 脚本（`scripts/erk_steady_states/search.py`、`certify.py`、`make_tables.py`、`make_figures.py`）未随 `lean/FormalChemResearch/CatalysisHopfERK/` 打包分发，且不构成任何形式证明的前提；所有有理速率、隔离区间与整数相似矩阵证书均直接编码于可独立复现的 Lean 源码中。

---

## 五、学术意义与快速导读路线

### 科学意义与开放问题（§7）

Theorem 15 与 Corollary 16 表明，单个随机顺序双位点磷酸化循环在没有任何级联反馈的条件下，即可达到结构上允许的最高稳态容量——**三稳态**（三个局部稳定态由两个鞍点分隔），从理论上打开了单循环编码三级开关与嵌套滞回的可能性；同时，Theorem 9 解释了正稳态最大数与混合体积（Bernstein 上界）之间恒差 2 的结构机制（负根与非物理支根）。

本文在 §7 指出若干局限（见证速率旨在证明网络容量而非拟合实测动力学；稳定性限于局部 Hurwitz 意义，全局吸引域与滞回路径仍属动力学猜想）并提出四个开放问题：（1）确定混合体积低于 7 的部分不可逆 ERK 子网络的精确极大值对；（2）刻画完整网络中支持 5 个稳态的参数区域规模与几何形态；（3）判定三个稳定稳态能否在同一相容类中与 Hopf 分岔共存；（4）将解析族穿越引理形式化，使该计数架构推广至一般多位点修饰循环。

### 快速导读路线（对应 16 页 `main.pdf` 与 Lean 模块）

| 阅读目标 | 论文对应章节与页码（[main.pdf](paper/main.pdf)） | 对应 Lean 4 模块（`FormalChemResearch/CatalysisHopfERK/`） |
| :--- | :--- | :--- |
| 问题背景、Conjecture 5.10 与结论总览 | §1（pp. 1–2，Table 1） | — |
| 12 物种、14 复合物、18 反应与 ODE / 守恒律 | §2（pp. 3–4，Figure 1，Tables 2–3，eqs. (1)–(2)） | `Network`, `Channels`, `VelocityFull`, `VelocityKonZero`, `CompatFull`, `CompatKonZero`, `Conservation`, `Kinetics` |
| 有效参数、1D 参数化与相容类单射 | §3.1（pp. 4–5，Lemmas 1–3，eqs. (3)–(10)） | `Reduction`, `Parameters`, `Coordinates` |
| 消元多项式、两个排除根与正稳态上界 | §3.2（pp. 6–7，Lemmas 4–8，Theorem 9，eqs. (11)–(15)） | `Elimination`, `Counting`, `Ghost`, `Injective`, `Upper`, `Bound`, `Profile` |
| 行列式–斜率恒等式与稳定态交错上界 | §3.3（p. 7，Lemmas 10–12，Theorem 13，Remark 14） | `Branch`, `Continuity`, `Jacobian`, `Spectrum`, `Secant`, `Orientation`, `Border`, `Signs`, `Cross`, `Interlace`, `Counts`, `StableCount` |
| 完整网络 $(5,3)$ 见证、45 特征值与分支曲线 | §4（pp. 8–10，Tables 4–7，Figure 2，Theorem 15，Corollary 16） | `LiftFull`, `RootsFull`, `MatrixFull`, `CertFull1`–`CertFull5`, `Intervals`, `Transform`, `Verify` |
| $k_{\mathrm{on}}=0$ 子网络 $(3,2)$ 见证与 27 特征值 | §5（pp. 10–11，Tables 8–9，Theorem 17） | `LiftKonZero`, `RootsKonZero`, `MatrixKonZero`, `CertKonZero1`–`CertKonZero3` |
| 69 模块架构、整数区间 Gershgorin 证书与信任边界 | §6（pp. 12–14，Tables 10–11） | `Spectrum`, `Intervals`, `Transform`, `Verify`, `Main`, `Audit` |
| 生物学解读、混合体积对比与四个开放问题 | §7（pp. 14–15） | — |
