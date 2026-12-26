# 苯系烃 Clar 覆盖多项式的对数凹性无界失效与链状系统无条件单峰性

**一句话核心结论**：本文在显式构造的平面链状（catacondensed）、Kekuléan、交替边苯系烃族 $\mathrm{comb}_k$（含 $18k+4$ 个六边形）上证明 Clar（Zhang–Zhang）覆盖多项式的对数凹性以至少 $2^k/2025$ 的倍率无界失效；同时在 Lean 4.36.0 内核中零假设、无规模上限地证明了**任意链状苯系烃的 Clar 覆盖多项式均弱单峰**（`catacondensed_zzPoly_unimodal_unconditional`），在同一苯系烃族上尖锐分离了单峰性与对数凹性，并明确界定一般周稠合（pericondensed）苯系烃的单峰性仍为开放问题。

**英文原题**：*Unbounded Failure of Log-Concavity for Clar Cover Polynomials of Benzenoid Systems, with an Unconditional Kernel-Verified Proof of Catacondensed Unimodality*

**论文与形式化代码**：
- 完整论文：[main.pdf](paper/main.pdf)（22 页，含全部定理陈述、精确常数、信任边界与声明索引）
- Lean 4 形式化目录：[`lean/FormalChemResearch/ZZUnimodality/`](../../lean/FormalChemResearch/ZZUnimodality/)（入口 [`Main.lean`](../../lean/FormalChemResearch/ZZUnimodality/Main.lean) 与 [`Audit.lean`](../../lean/FormalChemResearch/ZZUnimodality/Audit.lean)）

---

## 一、背景与问题难点

苯系烃（benzenoid hydrocarbon）可建模为六角蜂窝晶格上有限、连通且无内部空洞的六边形并集 $H$。按照 Clar 芳香六隅体（aromatic sextet）理论，一个 **Clar 覆盖**将顶点集 $V(H)$ 划分为若干两两顶点不相交的六边形集合 $S$（每个六边形携带一个芳香六隅体）以及覆盖其余全部顶点的边匹配 $M$。Zhang–Zhang（ZZ）多项式（亦称 Clar 覆盖多项式）按六隅体数目统计所有 Clar 覆盖：

$$
\mathrm{ZZ}(H; X) = \sum_{(S, M)\text{ 为 }H\text{ 的 Clar 覆盖}} X^{|S|}.
$$

其常数项 $\mathrm{ZZ}(H; 0)$ 等于 Kekulé 结构（完美匹配）数，$\mathrm{ZZ}(H; 1)$ 等于全部 Clar 覆盖总数。数学化学中的 **ZZ 单峰性猜想**断言：对任意苯系烃系统 $H$，系数序列 $(c_0, c_1, \dots, c_d)$ 均为弱单峰（先非降后非增，无内部极小谷）。

这一问题的核心难点在于“方法论断层”：在组合多项式研究中，对数凹性（$c_{m-1}c_{m+1} \le c_m^2$ 且无内部零）是推导单峰性的经典充分条件，也是长期被寄予厚望的证明路径。然而对于苯系烃 ZZ 多项式，一方面对数凹性是否普遍成立并不清楚，另一方面即便限制在不含“三六边形共顶点”的链状苯系烃（对偶图为树）上，其 ZZ 多项式也不一定能表示为正整数点权森林的独立多项式（第 3.1 节 Example 3.4 给出的六六边形系统满足 $\mathrm{ZZ}(\mathrm{hex6};X-1) = 1+6X+9X^2+5X^3+X^4$，不存在正整数点权森林实现该多项式）。因此，既需要判定对数凹性路线能否走通，又需要绕开对数凹性与简单森林假设，建立真正覆盖任意规模链状苯系烃的无条件单峰性证明。

---

## 二、核心结论速览

| 研究对象与结论 | 精确数学陈述与关键常数 | 对应正文位置与 Lean 声明 |
|---|---|---|
| 梳状族对数凹性无界失效 | $\mathrm{comb}_k$ 含 $18k+4$ 个六边形、次数 $9k+3$；$c_{9k+1}c_{9k+3}/c_{9k+2}^2 \ge 2^k/2025$，对任意 $M$ 存在 $H, m>0$ 使 $c_{m-1}c_{m+1} > M c_m^2$ | 第 5 节（Thms. 5.5, 5.6, 5.8, Cor. 5.7）；`zz_log_concavity_unbounded_failure` |
| 任意链状苯系烃无条件弱单峰 | 对一切链状苯系烃 $H$（无规模上限、零外部假设），$\mathrm{ZZ}(H;X)$ 弱单峰；在内核完整证明 18 面板 / 9,727 单元块包络证书与零偏移 LVZ 定理 5.6 | 第 4.2 节（Thms. 4.4, 4.6, 4.7）；`catacondensed_zzPoly_unimodal_unconditional` |
| 链状块图恒等式与右半段单调非增 | 任意链状 $H$ 满足 $\mathrm{ZZ}(H;X)=I(B;X+1)$（$|V(B)|=|H|$）；对一切 $\deg \mathrm{ZZ}(H;\cdot) \le 2k+1$ 有 $c_{k+1} \le c_k$ | 第 3 节（Thm. 3.2, Thm. 3.5, Cor. 3.6）；`catacondensed_zzPoly_eq_blockGraph_indepPoly_shift` |
| 小阶图、并苯族与 Darroch 众数界 | 任意 $|V(G)|\le 24$ 的简单图 $I(G;X+1)$ 弱单峰（含一切 $\le 24$ 六边形链状系统）；全部线性并苯 $\mathrm{ZZ}(\mathrm{acene}_n;X)=(n+1)+nX$ 单峰；单侧 Darroch 众数界（团因子 $1+m_i(1+X)$ 之积）内核成立 | 第 4.1 节（Thms. 4.1–4.3）；`small_graph_unimodal`、`acene_zzPoly_unimodal`、`darrochModeBound_holds` |
| 周稠合钉扎族与偏序集边界 | 周稠合族 $\mathrm{pinned}_n$（$2n+6$ 个六边形）满足 $\mathrm{ZZ}=(3+2X)^2(2+X)^n$ 且 $V_1/\mu_1 \nearrow 1/2$；两个显式有限偏序集（$C_{2305}\oplus A_9$ 与梳树偏序集）的立方体多项式非单峰 | 第 6 节（Thms. 6.1–6.4, Remark 6.5）；`pinnedSystem_zzPoly`、`not_weaklyUnimodal_cubePoly_C2305A9` |

主反例的精确解析表达为（第 5.2 节 Theorem 5.5）：

$$
\mathrm{ZZ}(\mathrm{comb}_k; X) = f_k^3 + (X+1)\,u_k^3, \qquad c_{9k+3} = 1, \qquad c_{9k+2} + 9k + 39 = 45\cdot 2^k, \qquad c_{9k+1} \ge (5\cdot 2^k - 4)^3.
$$

由此直接导出对数凹性缺陷的指数下界（第 5.3 节 Theorem 5.8）：

$$
2^k\, c_{9k+2}^2 \le 2025\, c_{9k+1}\, c_{9k+3}.
$$

与此同时，每张 $\mathrm{comb}_k$ 本身都是链状苯系烃，因而由 Theorem 4.4 与 Corollary 3.6 自动满足全局弱单峰性与右半段单调非增性（Theorem 5.9, Corollary 5.10）。在最高次项附近，系数呈 $c_{9k+1} \approx 125\cdot 8^k \gg c_{9k+2} \approx 45\cdot 2^k \gg c_{9k+3} = 1$ 的陡降形态：单峰性保持完好，而对数凹性以指数倍率崩塌。这说明任何企图经由对数凹性证明 ZZ 单峰性的路线，甚至在链状苯系烃子类上都必然失效。

---

## 三、证明主线

### 1. 第一性原理晶格模型与块图归约（第 2–3 节）

论文不直接公理化苯系烃性质，而是在整数网格 $\mathbb{Z}^2$ 上通过轴向到斜坐标映射定义六边形单元、角点与边（Definition 2.1），由此在内核中证明“两单元若共享顶点必共享整条边”（Lemma 2.2），使苯系烃定义精确收束为非空、对偶图连通与 Euler 等式 $|V(H)|+|H|=|E(H)|+1$ 三个合取项（Definition 2.3）。对链状系统，论文证明其与对偶图为树完全等价（Theorem 2.5），且满足 $|V|=4h+2$、$|E|=5h+1$（Theorem 2.6）。进一步，借助构造性文法（不依赖交替边假设），每个链状系统 $H$ 对应一个与 $H$ 同阶的块图 $B$（团大小不超过 3），满足 $\mathrm{ZZ}(H;X) = I(B;X+1)$（Theorem 3.2），把 ZZ 多项式问题完整归约为平移独立多项式问题。

### 2. 梳状族构造与三态转移计算（第 5 节）

为击穿对数凹性，第 5 节构造了以中心六边形 $(0,0)$ 为枢轴、按 $120^\circ$ 旋转对称伸出三条长 $6k+1$ 臂的平面系统 $\mathrm{comb}_k$（Definition 5.1）。通过模 3 与模 6 同余分析与前缀归纳，论文严格证明 $\mathrm{comb}_k$ 确有 $18k+4$ 个互异单元，且为链状、交替边、Kekuléan 苯系烃（Proposition 5.2）。沿三条臂按层展开加权独立集求和，导出常系数多项式转移递推 $(f,u) \mapsto (f w_1 + u w_2,\ f e_1 + u e_2)$（Definition 5.3, Lemma 5.4）。利用仅追踪最高两项系数与次数上界的 `TopTwo` 代数结构，直接算得 $f_k^3$ 贡献最高两项 $(1, 45\cdot 2^k - 9k - 39)$，而中心修正项 $(X+1)u_k^3$ 在次次高次 $9k+1$ 处注入至少 $(5\cdot 2^k - 4)^3$ 的正贡献，从而在取 $k=2025M+1$ 时得到任意大倍率 $M$ 的对数凹性违例（Theorem 5.6）。

### 3. 18 面板 / 9,727 单元块包络证书与无条件消去（第 4 节）

链状无条件弱单峰性的主干由双接口归约（Proposition 4.5）给出：在内核已证 Darroch 众数界（Theorem 4.3）、42 个低阶秩盒（$k\le 3$）及 55 行活度表（Proposition 4.9）的基础上，只需在内核中彻底消除两条解析输入：

- **块包络证书（Theorem 4.6，`blockEnclosureCertificateHolds`）**：先在内核中将公开 JSON 载荷解码为显式 18 面板列表（17 个方差面板共 8,737 单元 + 1 个尾部面板 990 单元，合计 9,727 单元），以 `decide +kernel` 核验数量与全单元严格正下界 $0 < r.\mathrm{fLo}$，并演绎证明七段方差带与尾点 $t=10/3$ 的无缝覆盖；随后将每个面板按直延伸长度分 5 桶（`0..0`, `1..1`, `2..3`, `4..7`, `8..16`），以自适应区间二分分支定界证明树把每个叶节点归约为核内转换等式 `Eq.refl`（零 `native_decide`），再由 `Certificates/Rules.lean` 的 `local_step` 提升为实数域上的储备与占据不等式。
- **零偏移 Li–Vallier–Zhang 无谷定理（Theorem 4.7，`lvzGeneralTheorem56_holds`）**：在标定秩 $i+1=14$ 处分流。低秩段 $4 \le i+1 < 14$ 将 55 行活度表覆盖为 8 个有理活度区，并为每个 $k\in\{4,\dots,13\}$ 提供经 `decide +kernel` 验证的有限有理秩盒覆盖（`Analysis/Ranks4To8.lean`–`Analysis/Ranks9To13.lean`）；高秩段 $i+1 \ge 14$ 通过 8 区 34 项有理大盒表驱动一致逐点二次下界（`Analysis/UpperRanks.lean` 的 `quadratic_bound`）与精确代数恒等式 `Gap.gap_identity`，对 Boltzmann 正权求和直接导出与局部极小谷 $c_{i+1}\le\min(c_i,c_{i+2})$ 的严格矛盾。

将这两条内核定理代入双接口归约（`Certificates/Bridge.lean` 的 `unimodal_of_two_interfaces`），即在 `Unconditional.lean` 中以四行证明完成 Theorem 4.4。

```mermaid
flowchart TD
    A["六角晶格与 Clar 覆盖第一性原理模型 (第 2 节)"] --> B["链状块图恒等式 ZZ(H;X) = I(B;X+1) (第 3.1 节)"]
    B --> C["右半段单调非增性 c_{k+1} ≤ c_k (第 3.2 节)"]
    B --> D["小阶 ≤ 24、并苯与 Darroch 众数界 (第 4.1 节)"]
    D --> E["双接口归约 Proposition 4.5 (依赖 42 低阶秩盒与 55 行活度表)"]
    F["18 面板 / 9,727 单元块包络证书内核验证 (Theorem 4.6, Eq.refl)"] --> G["无条件链状弱单峰定理 Theorem 4.4 (零假设、无规模上限)"]
    H["零偏移 LVZ 定理 5.6 内核证明 (Theorem 4.7: 秩 4–13 覆盖 + 秩 ≥ 14 二次下界)"] --> G
    E --> G
    B --> I["三臂梳状族 comb_k 构造与三态转移 (第 5.1–5.2 节)"]
    I --> J["对数凹性指数无界失效 ≥ 2^k/2025 (Theorems 5.6, 5.8)"]
    C --> K["单族尖锐分离: comb_k 弱单峰且右半段非增, 但对数凹性崩塌"]
    G --> K
    J --> K
    A --> L["周稠合钉扎族 pinned_n 与非单峰偏序集边界 (第 6 节; 一般周稠合仍开放)"]
```

---

## 四、Lean 4 形式化与信任边界

整个形式化库位于 [`lean/FormalChemResearch/ZZUnimodality/`](../../lean/FormalChemResearch/ZZUnimodality/)，基于 **Lean 4.36.0**、**Mathlib v4.36.0**、**`chemlib@v0.29.0`** 与 **`FormalChem@v0.6.3`**，共 **130 个原生模块**（16,047 行代码、718 条定理/引理声明）：

- **模块分组**：根目录 31 个模块（3,134 行）；`Analysis/` 13 个模块（3,686 行）；`Blocks/` 6 个模块（2,210 行）；`Certificates/` 71 个模块（4,942 行）；`Examples/` 9 个模块（2,075 行）。库直接消费上游 `Chemlib.Structure.SachsTheorem`、`Chemlib.Structure.MatchingPolynomial`、`Chemlib.Structure.AutomorphismActions`、`FormalChem.Structure.CanonicalLabelling` 与 `FormalChem.Structure.HosoyaIndex`。
- **无条件链状收束**：`Unconditional.lean` 导出 `blockEnclosureCertificateHolds`、`all_sheets_closed`、`panel_closed`、`exact_enclosure` 与零假设主定理 `catacondensed_zzPoly_unimodal_unconditional`；18 面板数据位于 `Certificates/Data0.lean`–`Data8.lean`，由 `Certificates/Assembly.lean`（`panels`、`counts`、`allChecked`、`floors`）、`Certificates/Bridge.lean`、`Certificates/Closure.lean` 与 `Certificates/Check*L*.lean` 核验（9,727 单元）。
- **零外部预言机的公理审计**：从仓库根目录执行 `lake build FormalChemResearch.ZZUnimodality.Main FormalChemResearch.ZZUnimodality.Audit` 与 `python3 -B scripts/verify.py zz-unimodality-log-concavity --in-tree-only`；[`Audit.lean`](../../lean/FormalChemResearch/ZZUnimodality/Audit.lean) 记录 **615 条 `#print axioms` 指令**，全部声明仅依赖 `{propext, Classical.choice, Quot.sound}` 的子集（23 条不依赖公理，592 条使用标准公理），非标准公理数为 0，**零 `sorry`、零自定义 `axiom`、零 `native_decide`**。所有有限检查均由内核归约（`decide +kernel` 或 `Eq.refl`）直接完成。

**清晰的信任与结论边界**：
1. **无条件完全解决的范围**：全部链状苯系烃的 ZZ 弱单峰性（`catacondensed_zzPoly_unimodal_unconditional`）、梳状族对数凹性无界失效、任意 $\le 24$ 顶点图平移独立多项式弱单峰性、全部线性并苯与无限周稠合族 $\mathrm{pinned}_n$ 的精确计算。
2. **明确未解决的开放边界**：**一般周稠合（pericondensed）苯系烃的 ZZ 单峰性猜想（Problem 1.1）仍然开放**。本文既未证明一般周稠合单峰性，也未推翻它（$\mathrm{comb}_k$ 反驳的是对数凹性，其自身完全弱单峰）；第 6.2 节的两个非单峰偏序集（$C_{2305}\oplus A_9$ 与梳树偏序集）不宣称源自苯系烃，仅说明若从偏序集立方体多项式进攻 Problem 1.1，必须实质利用诸如 $\mathbb{N}^3$ 主滤子（Remark 6.6）之类的几何结构条件。

---

## 五、学术意义与快速导读路线

Zhang–Zhang（2000）已证明一切六边形系统的右半段系数严格递减；本文用块图恒等式在 Lean 4 中重证链状体系的单调非增形式。Sellitto（2026）用单个体系 $C_{52}$ 否证了 Li–Liu–Wang 对数凹猜想；本文新构造的梳状族进一步排除了任何一致对数凹常数。

本文在数学化学与形式化数学两个层面提供了明确基准：一方面彻底终结了“借道对数凹性证明苯系烃 ZZ 单峰性”的启发式路线，另一方面以零外部预言机的 Lean 内核证明一举解决了全部链状苯系烃的无条件弱单峰性，并示范了如何把万级单元的区间包络证书与高秩一致解析下界完整纳入交互式定理证明器内核。

**快速导读路线（最终版 `main.pdf`，共 22 页）**：
- **第 1 节（Introduction，p.2–3）**：先读第 1.2 节与 Table 1（p.3），掌握两条主结论、全部关键常数与开放边界 Problem 1.1。
- **第 2–3 节（晶格模型与块图归约，p.3–7）**：关注 Definition 2.3（三合取项苯系烃定义）、Theorem 3.2（块图恒等式）、Example 3.4（6-六边形森林障碍）与 Theorem 3.5（右半段单调非增性）。
- **第 4 节（无条件链状弱单峰性，p.7–11）**：Theorem 4.4 为核心正定理；Proposition 4.5 展示双接口结构；Theorems 4.6–4.7 分别说明 18 面板 / 9,727 单元证书与 LVZ 无谷定理的内核证明机制；Proposition 4.9 与 Remark 4.10（p.11）给出基础有限数据集与零 `native_decide` 原则。
- **第 5 节（梳状族与对数凹性无界失效，p.11–14）**：从 Definition 5.1 切入，经 Lemma 5.4 与 Theorem 5.5 读出最高三项系数，再看 Theorems 5.6、5.8、5.9 与 Corollary 5.10 的尖锐分离；Figure 1 在 p.13。
- **第 6–7 节与附录 A（p.14–22）**：第 6 节了解周稠合族 $\mathrm{pinned}_n$（$V_1/\mu_1 \nearrow 1/2$）与偏序集反例边界；第 7 节核对 130 模块统计、公理审计与 `lake build` 复现命令，Figure 2 在 p.17、Table 2（定理—声明对照）在 p.21；附录 A（Table 3，p.18–20）按主题索引全部 Lean 声明与对应模块文件；参考文献在 p.20–22。
