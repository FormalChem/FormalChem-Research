# 通用 $n$ 组分 NRTL 混合吉布斯自由能严格凸性的机器验证充分判据

> **一句话核心结论**：针对交互参数矩阵完全非对称的通用 $n$ 组分 NRTL 模型，仅需由表列参数在 $O(n^2)$ 算术运算内计算两个列振荡标量 $(d,b)$，若满足严格不等式 $2(1+d)b<1$，则混合摩尔吉布斯自由能在开组成单纯形 $\Delta_{\circ}^{n-1}$ 上全局严格凸，从而对任意相数 $k$ 同步排除有限分相与内部公切平衡；该判据配以物理参数（$\alpha=1/5,\ \tau=5\log 2$）下的三元三液相平衡（LLLE）内核证明见证，明确界定其“充分非必要”边界，整套形式化含 33 个模块、3,917 行（218 条定理/引理声明，其中 209 条公开定理逐条经公理审计，另有 9 条私有辅助引理），基于 `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` 原生构建，零 `sorry`、仅用标准三公理，已通过 Lean 4.36.0 内核检验。对任意 $n\ge1$（Lean 前提 `[Nonempty (Fin n)]`）及任意逐项严格为正的 $G$（`\forall i j, 0<G_{ij}`），无对称假设，列振幅至 `NRTLConvexityBound` 的桥接及严格凸、无有限分相、无内部公切线均已内核证明；全文组分范围统一为 $n\ge1$。两张 160-bit 区间表（含六份独立证书）是 Lean 之外的独立数值证据。

- **英文原题**：*A Machine-Verified Sufficient Criterion for Strict Convexity of the General $n$-Component NRTL Gibbs Energy of Mixing, with a Kernel-Verified Closed-Form Criterion in Tabulated Parameters*（FormalChem Collaboration, Preprint, 17 pp.）
- **论文正文**：[`main.pdf`](paper/main.pdf)（源码入口 [`main.tex`](paper/main.tex)）
- **Lean 4 形式化目录**：[`lean/FormalChemResearch/PhaseEqNRTL/`](../../lean/FormalChemResearch/PhaseEqNRTL/)（入口 [`Main.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Main.lean) 与审计 [`Audit.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Audit.lean)；核心模块 [`Domain.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Domain.lean)、[`Model.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Model.lean)、[`Differential.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Differential.lean)、[`Curvature.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Curvature.lean)、[`Columns.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Columns.lean)、[`Stability.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Stability.lean)，伴随模型 [`Wilson.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Wilson.lean)、[`WilsonStability.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/WilsonStability.lean)、[`TsubokaKatayama.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/TsubokaKatayama.lean)、[`BinaryTK.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/BinaryTK.lean)、[`Regular.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Regular.lean)、[`RegularStability.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/RegularStability.lean)）

---

## 一、背景与问题难点

化工流程模拟与流体相平衡计算的核心原语是相稳定性判定：给定混合摩尔吉布斯自由能 $g(x)$ 与进料组成 $z\in\Delta_{\circ}^{n-1}$，依据 Michelsen 切平面距离（Tangent Plane Distance, TPD）判据，需检验 $\mathrm{TPD}(w;z)=\sum_{i=1}^{n}w_i\bigl(\mu_i(w)-\mu_i(z)\bigr)\ge 0$ 是否在整个组成单纯形上恒成立。直接求 $\mathrm{TPD}$ 全局最小值面临三类固有难点：

1. **非凸全局搜索成本高**：目标函数定义在 $n-1$ 维组成空间上，在单纯形边界处理想混合熵梯度与化学势发散，局部极小点个数随组分数 $n$ 增加而增长，严格判定依赖区间分支定界或多起点全局优化；而流程模拟中大量查询处于远离分相的稳定区，重复执行全局优化造成显著计算开销。
2. **NRTL 有理结构的曲率控制困难**：Renon 与 Prausnitz 提出的 NRTL 模型是描述强非理想体系与部分互溶液液平衡（LLE）的工业标准模型（弥补了 Wilson 方程在正参数下全局严格凸、结构上无法预测液液分相的局限）。其超额吉布斯自由能写作线性形式之比：
   $$
   \frac{g^{E}}{RT}(x)=\sum_{i=1}^{n}x_i\frac{N_i(x)}{D_i(x)},\qquad
   D_i(x)=\sum_{k=1}^{n}G_{ki}x_k,\quad
   N_i(x)=\sum_{k=1}^{n}\tau_{ki}G_{ki}x_k,\quad
   G_{ij}=\exp(-\alpha_{ij}\tau_{ij}).
   $$
   由于分母 $D_i(x)$ 在稀溶液角点附近可能变小，模型在等摩尔点局部稳定并不保证全域不发生分相；且标准约定 $\alpha_{ij}=\alpha_{ji}$ 在 $\tau_{ij}\ne\tau_{ji}$ 时并不会使 $G$ 对称（例如 $\alpha_{12}=\alpha_{21}=0.2,\ \tau_{12}=1,\ \tau_{21}=2$ 时，$G_{12}\approx 0.81873$ 与 $G_{21}\approx 0.67032$ 相差 $18\%$，转置参数在 $x=(0.7,0.3)$ 处使 $g^E$ 相对变化 $7.6\%$），因此必须严格遵循列指标求和约定。
3. **多元分相不能由二元边界外推**：当 $n\ge 3$ 时，未施加对称性前的参数空间为 $n(n-1)$ 维，曲率为矩阵值，且如 Meijering 在三元正规溶液中所揭示的，即使所有二元边完全互溶，单纯形内部仍可能出现封闭不互溶岛。二元 NRTL 相区边界已有数值映射，但通用 $n$ 组分非对称 NRTL 此前缺乏以表列参数直接表达的闭式充分凸性判据。

---

## 二、核心结论速览

对通用 $n$ 组分 NRTL 模型，固定列指标 $i$ 沿行指标 $k$ 计算列振幅 $\operatorname{osc}_k(y_k)=\max_k y_k-\min_k y_k$，定义两个仅需 $O(n^2)$ 算术运算与 $O(n)$ 工作空间的无量纲标量（定义 3.1）：

$$
d=\max_{i}\frac{\operatorname{osc}_k(G_{ki})}{2\min_k G_{ki}},\qquad
b=\max_{i}\max_{r\in\{\min_k\tau_{ki},\,\max_k\tau_{ki}\}}
\frac{\operatorname{osc}_k\bigl(G_{ki}(\tau_{ki}-r)\bigr)}{2\min_k G_{ki}},
$$

若满足严格不等式（定理 3.4 与推论 3.5）：

$$
2(1+d)\,b \;<\; 1 \qquad (\star),
$$

则 $g^{\mathrm{NRTL}}$ 在开组成单纯形 $\Delta_{\circ}^{n-1}$ 上严格凸，且不存在任何有限 $k$ 相分裂或内部公切平衡。上述结论始终附带三项限定：**开单纯形 $\Delta_{\circ}^{n-1}$**、**严格不等式**、**充分非必要**。全篇核心定理、标定常数与伴随验证结果汇总如下（与 17 页 [`main.pdf`](paper/main.pdf) 完全一致）：

| 模块与论文编号 | 核心数学结论 | 关键常数、见证与证据层级 |
|---|---|---|
| **通用 $O(n^2)$ 判据**<br>定理 2.11–2.12、3.3–3.4、推论 3.5 | 精确方向二阶导数恒等式；理想项尖锐 $L^1$ 下界 $\sum_i v_i^2/x_i\ge\|v\|_1^2$（内部见证 $(1/2,1/4,1/4)$ 达等号）；超额曲率界 $|\mathcal{E}(x,v)|\le 2(1+d)b\|v\|_1^2$；满足 $(\star)$ 即严格凸且无任意 $k$ 相分裂与内部公切 | `NRTLConvexityBound` 与 $(\star)$ 推出严格凸性为 Lean 内核定理；列振荡到逐元谓词的端点凸性桥接已由 `Columns.lean`（`nrtl_bound_of_column_oscillation`）与 `Stability.lean`（`nrtl_no_phase_split_of_column_oscillation`、`nrtl_no_common_tangent_of_column_oscillation`）三条公开定理内核证明；$6912$ 条随机方向（种子 $827011,\ n\in\{3,4,7\}$）浮点评测最大比值 $0.8576745$（违例数为 $0$） |
| **对称截面标定与 $\alpha\to 0$ 紧致性**<br>定理 4.1、命题 4.3、图 1 | 对称族 $G_{ii}=1,\ G_{ij}=q=e^{-\alpha t},\ \tau_{ij}=t$ 得 $d=(1-q)/(2q)$、$b=t/(2q)$，判据化为 $t(1+q)<2q^2$；$\alpha\to 0$ 时化为 $t<1$，与二元全域正定区精确重合 | $\alpha=1/5$ 时：$t_{\mathrm{suff}}=0.78721122\ldots$、二元中点旋节线 $t_{\mathrm{bin}}=1.14326710\ldots$、三元中心旋节线 $t_{\mathrm{tern}}=1.55042006\ldots$；覆盖比 $68.9\%$ 与 $50.8\%$；$\tau=3/4$ 已在内核端到端完成证明 |
| **三元三液相平衡（LLLE）非必要见证**<br>命题 5.1、定理 5.2–5.3、表 1 | 物理参数 $\alpha=1/5,\ \tau=5\log 2\approx 3.47$（$G_{ij}=1/2$）下 $2(1+d)b=15\log 2\approx 10.397$，判据失效；自由能精确可分，存在严格内部三相平衡，且等摩尔点 $\mathrm{TPD}<0$、函数非凸 | 存在性为纯解析内核定理（无数值输入）；独立 $160$-bit 区间证书给出对称相 $(0.98788,0.00606,0.00606)$ 循环排列及完全非对称三元 LLLE（Krawczyk 收缩率 $\le 4.61\times 10^{-50}$，未解叶数为 $0$） |
| **伴随经典模型套件**<br>第 6 节、表 2 | **Wilson**：$\Lambda_{ij}>0$ 下全局严格凸与闭式正定 TPD 恒等式；**Tsuboka–Katayama**：等体积退化至 Wilson，不等体积二元见证存在严格内部两相公切；**三元正规溶液**：三次旋节线恒等式、Meijering 岛、对称阈值链、参数充要界及等腰候选三相临界轨迹 | TK 见证 $\Lambda=(\begin{smallmatrix}1&1/64\\1/64&1\end{smallmatrix}),v=(1,8)$；Meijering 岛 $\omega=(-4,1.9,1.9)$ 在 $(1/4,1/4,1/2)$ 处旋节多项式为 $-9/10$；对称临界点 $\omega\le 2,\ <3,\ 4\log 2$，候选三相临界点 $\omega=18/7$；$\omega=11/4$ 具倾斜支撑平面（4 组 $160$-bit 证书） |

---

## 三、证明主线

论文围绕三条紧凑的解析机制构建主定理与反例，整体逻辑链条如下：

```mermaid
flowchart TD
    A["NRTL 混合吉布斯自由能 g^NRTL(x)"] --> B["精确方向二阶导数恒等式 (定理 2.11)"]
    B --> C["理想熵曲率: 尖锐 L1 下界 >= ||v||_1^2 (定理 2.12)"]
    B --> D["超额曲率 E(x,v): 线性泛函 D^(v), N^(v)"]
    E["表列参数列振荡 (d, b) (定义 3.1)"] --> F["内核桥接 -> NRTLConvexityBound (定义 3.2)"]
    F --> G["加权平均解耦估计: |E(x,v)| <= 2(1+d)b||v||_1^2 (定理 3.3)"]
    C --> H["合成曲率下界: (1 - 2(1+d)b)||v||_1^2 > 0 (定理 3.4)"]
    G --> H
    H --> I["开单纯形严格凸 -> 排除任意 k 相分裂与内部公切 (推论 3.5)"]
    A --> J["物理见证 alpha=1/5, tau=5log2 (2(1+d)b = 15log2 > 1)"]
    J --> K["分母坍缩为精确可分和 (命题 5.1)"]
    K --> L["紧致性 + 边界下降 + 偏离中心 + 轮换对称 -> 严格三元 LLLE (定理 5.2)"]
```

### 1. 方向二阶导数的线性泛函坍缩与尖锐 $L^1$ 理想下界（第 2.3 节）
尽管 NRTL 超额自由能是有理函数，沿任意切方向 $v$（满足 $\sum_i v_i=0$）求二阶方向导数后，高阶交叉项精确消去，超额曲率 $\mathcal{E}(x,v)=2\sum_i\bigl(v_i-x_i D_i^{(v)}/D_i\bigr)\bigl(N_i^{(v)}-r_i D_i^{(v)}\bigr)/D_i$ 仅依赖四个关于 $v$ 的线性泛函 $D_i, N_i, D_i^{(v)}, N_i^{(v)}$（定理 2.11）。对理想熵项，由 $\sum_i(|v_i|-Lx_i)^2/x_i\ge 0$ 立即得 $\sum_i v_i^2/x_i\ge \|v\|_1^2$，且在内部点 $x=(1/2,1/4,1/4)$、方向 $v=(1/2,-1/4,-1/4)$ 处精确取等（定理 2.12）。这说明判据中的剩余松弛完全来自超额项上界，而非理想项放缩。

### 2. 内核桥接与解耦列振荡估计（第 3.1–3.2 节）
固定列 $i$ 时，平移函数 $r\mapsto \operatorname{osc}_k\bigl(G_{ki}(\tau_{ki}-r)\bigr)$ 是仿射函数的最大值与最小值之差，因而关于 $r$ 为凸函数，必在闭区间 $[\min_k\tau_{ki},\max_k\tau_{ki}]$ 的两个端点取最大。`Columns.lean` 中的 `nrtl_bound_of_column_oscillation` 已将从显式列振幅到 `NRTLConvexityBound` 的桥接内核化（`Stability.lean` 中的 `nrtl_no_phase_split_of_column_oscillation` 与 `nrtl_no_common_tangent_of_column_oscillation` 给出对应推论），对任意正 $G$、任意非空 `Fin n` 成立，不要求对称。对组成权重 $x_m$ 与 $G_{mi}x_m$ 分别加权平均后，分母变化率 $|D_i^{(v)}/D_i|\le d\|v\|_1$ 与平移分子变化率 $|(N_i^{(v)}-r_i D_i^{(v)})/D_i|\le b\|v\|_1$ 精确解耦，合并给出 $|\mathcal{E}(x,v)|\le 2(1+d)b\|v\|_1^2$（定理 3.3）。当 $2(1+d)b<1$ 时，总二阶导数在每个非零切方向上严格为正，结合开单纯形凸性与定理 2.6，即对所有相数 $k$ 同步排除分相。

### 3. 可分退化与纯解析三元 LLLE 构造（第 5.1 节）
取 $\alpha=1/5,\ \tau=5\log 2$，非对角元 $G_{ij}=e^{-\log 2}=1/2$ 恰好令分母化为 $D_i(x)=(1+x_i)/2$，使 $g^{\mathrm{NRTL}}(x)$ 精确坍缩为三个一维函数之和（命题 5.1）。证明无需任何数值输入：先由紧致性（`closedCompact`）取闭单纯形上的全局极小点；再由 `sep_cont` 与私有引理 `interior_minimum` 经边界微扰下降（`entropy_descent`）证明极小点必落于开单纯形内部；借助 `rich_lower`（$\log 3<\log 4$）排除等摩尔中心点；最后利用内部极小点的拉格朗日驻点条件（`potential_at_minimum`）与三元轮换对称性，得到三个互异相、化学势相等且全域 $\mathrm{TPD}\ge 0$ 的严格三液相平衡（定理 5.2，`nrtl_symmetric_strict_LLLE`）。

---

## 四、Lean 4 形式化与信任边界

全套 Lean 4.36.0 形式化代码位于 [`lean/FormalChemResearch/PhaseEqNRTL/`](../../lean/FormalChemResearch/PhaseEqNRTL/)，共 33 个模块、3,917 行，由 `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` 原生构建，入口为 `FormalChemResearch.PhaseEqNRTL.Main` 与 `FormalChemResearch.PhaseEqNRTL.Audit`（[`Main.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Main.lean)、[`Audit.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Audit.lean)）。模块按主题分组：NRTL 模型与曲率（[`Domain.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Domain.lean)、[`Model.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Model.lean)、[`Differential.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Differential.lean)、[`Curvature.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Curvature.lean)、[`Gradient.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Gradient.lean)、[`Perspective.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Perspective.lean)）、列振荡桥接与判据（[`Columns.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Columns.lean)、[`Stability.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Stability.lean)、[`Bridges.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Bridges.lean)）、对称截面与二元标定（[`Symmetric.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Symmetric.lean)、[`BinaryRegular.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/BinaryRegular.lean)、[`BinarySupport.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/BinarySupport.lean)）、三元 LLLE 见证（[`Witness.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Witness.lean)、[`Coexistence.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Coexistence.lean)）、Wilson / Tsuboka–Katayama 伴随（[`Wilson.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Wilson.lean)、[`WilsonStability.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/WilsonStability.lean)、[`TsubokaKatayama.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/TsubokaKatayama.lean)、[`BinaryTK.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/BinaryTK.lean)）、三元正规溶液伴随（[`Regular.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Regular.lean)、[`RegularStability.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/RegularStability.lean)、[`Faces.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Faces.lean)、[`Parameters.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Parameters.lean)、[`LargePairs.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/LargePairs.lean)、[`FourPhase.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/FourPhase.lean)、[`Exclusion.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Exclusion.lean)、[`Strip.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Strip.lean)）以及运动/几何辅助模块（[`Motion.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Motion.lean)、[`Transverse.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Transverse.lean)、[`Planes.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Planes.lean)、[`Profile.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Profile.lean)、[`Companions.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Companions.lean)）。全套共 218 条定理/引理声明，其中 **209 条公开定理**逐条经 `#print axioms` 审计（`Audit.lean` 的 209 条指令），另有 9 条私有辅助引理；全部源文件零 `sorry`、零 `admit`、零自定义 `axiom`、零 `native_decide`，逐条定理针对编译后的 `.olean` 工件审计其传递公理集，均严格落于标准公理集 `{propext, Classical.choice, Quot.sound}` 之内。

论文严格区分三层证据，并明确披露四项信任与适用边界（备注 3.6、备注 5.4、第 7 节与第 8.2 节）：

1. **内核证明范围**：Lean 4.36.0 已对任意矩阵、无对称假设、任意 $n\ge1$（`[Nonempty (Fin n)]`）内核证明从显式列振幅 $(d,b)$ 到 `NRTLConvexityBound`，并推出严格凸、无有限分相和无内部公切线。导出定理为 `PhaseEqThermo.nrtl_bound_of_column_oscillation`、`PhaseEqThermo.nrtl_no_phase_split_of_column_oscillation`、`PhaseEqThermo.nrtl_no_common_tangent_of_column_oscillation`，仅依赖标准三公理。两张 160-bit 区间数值表（含六份独立证书）仍是 Lean 之外的独立证据。
2. **“充分非必要”与开单纯形的精确边界**：判据 $(\star)$ 是单侧证书，其失效既不意味非凸也不预示分相。例如在 $\alpha=0,\ t=1$ 处，$d=0,\ b=1/2,\ 2(1+d)b=1$ 使严格不等式 $(\star)$ 失效，但二元体系 $g''(x)=(2x-1)^2/[x(1-x)]\ge 0$ 仅在中点取零而在 $(0,1)$ 上仍严格凸，三元对称情形（$\omega=2t=2$）的开单纯形严格凸性也已由内核定理 `regSym_strictConvex` 直接验证；另一方面，在 $\tau=5\log 2$ 处 $(\star)$ 失效且确实存在三元 LLLE。两者合在一起表明，违背 $(\star)$ 仅代表“缺少证书”。同时，全部定理均限定于所有组分严格为正的开单纯形 $\Delta_{\circ}^{n-1}$，边界痕量极限需单独处理。
3. **三层证据严格隔离**：第一层是零数值输入的 Lean 内核定理；第二层是独立于 Lean 内核的 $160$-bit 有向舍入区间证书（使用 Python 标准库 `decimal.Decimal` 编写，输出归档于 [`nrtl_llle_cert.json`](../../studies/phase-eq-nrtl/evidence/certificates/nrtl_llle_cert.json) 与 [`regular_llle_analysis.json`](../../studies/phase-eq-nrtl/evidence/certificates/regular_llle_analysis.json)，其可靠性依赖区间算术实现、Krawczyk 包含与分支定界终止，未形式化进 Lean）；第三层是浮点评测诊断（如 $6912$ 条随机方向扫描及对称正规溶液约 $\omega\approx 2.574$ 处的 1D 凸包扫描），仅作诊断参考，不支撑任何定理或证书。
4. **模型维度与无量纲范围**：严格凸性判据适用于任意组分数 $n\ge 1$（对应 Lean 前提 `[Nonempty (Fin n)]`），而多液相存在性构造仅针对三元（$n=3$）；全文均以无量纲参数 $(\alpha,\tau,\omega)$ 表述，未将参数映射到具体化学体系数据库或基准化运行加速比。

---

## 五、学术意义与快速导读路线

在过程系统工程实践中，判据 $(\star)$ 可直接前置为全局 TPD 求解器的 $O(n^2)$ 代数预筛（第 3.3 节）：在组装 $G$ 矩阵并扫描各列振幅后，若 $2(1+d)b<1$，则无需执行任何迭代、特征值求解或非凸分支定界即可无条件确认单相稳定；若不满足，则无损回退至常规全局 TPD 优化流程。在 $\alpha=1/5$ 的对称截面上，预筛覆盖了二元凸性区间的 $68.9\%$（$t<0.78721$ 立即通过，$0.78721<t<1.14327$ 交回求解器），并在 $\alpha\to 0$ 的正规溶液极限下精确收紧至二元分相阈值 $t=1$。结合 Wilson、Tsuboka–Katayama 与三元正规溶液的伴随形式化套件，本文为多元活度系数模型的凸性域与多相平衡分析提供了可复现、可审计的数学与形式化基础设施。

### 快速导读路线（对应 17 页 [`main.pdf`](paper/main.pdf)）

| 阅读目标 | 推荐章节与页码（`main.pdf`） | 关键图表 / 对应源码与证书 |
|---|---|---|
| 10 分钟掌握主结果、创新边界与工程定位 | 第 1 节（pp. 2–3）、第 8 节（pp. 13–14） | — |
| 理解开单纯形、TPD 等价性、列约定与二阶导数恒等式 | 第 2 节（pp. 3–4）：定理 2.6、备注 2.9、定理 2.11–2.12 | [`Domain.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Domain.lean)、[`Model.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Model.lean)、[`Differential.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Differential.lean)、[`Curvature.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Curvature.lean) |
| 精读 $O(n^2)$ 严格凸性判据、信任边界与预筛流程 | 第 3 节（pp. 5–7）：定义 3.1–3.2（p. 5）、定理 3.3（p. 5）、定理 3.4（p. 6）、推论 3.5、备注 3.6（pp. 6–7） | [`Columns.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Columns.lean)、[`Stability.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Stability.lean) |
| 查看对称截面标定、$\alpha\to 0$ 精确紧致性与随机检验 | 第 4 节（pp. 7–8）：定理 4.1、备注 4.2、命题 4.3 | 图 1（p. 9）、图 2（p. 10）；[`Symmetric.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Symmetric.lean)、[`BinaryRegular.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/BinaryRegular.lean) |
| 精读三元三液相平衡（LLLE）存在证明与 $160$-bit 证书 | 第 5 节（pp. 9–11）：命题 5.1、定理 5.2–5.3、备注 5.4 | 表 1（p. 11）；[`nrtl_llle_cert.json`](../../studies/phase-eq-nrtl/evidence/certificates/nrtl_llle_cert.json) |
| 查阅 Wilson / Tsuboka–Katayama / 三元正规溶液伴随套件 | 第 6 节（pp. 11–13） | 表 2（p. 13）；[`Wilson.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Wilson.lean)、[`WilsonStability.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/WilsonStability.lean)、[`TsubokaKatayama.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/TsubokaKatayama.lean)、[`BinaryTK.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/BinaryTK.lean)、[`Regular.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Regular.lean)、[`RegularStability.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/RegularStability.lean)、[`regular_llle_analysis.json`](../../studies/phase-eq-nrtl/evidence/certificates/regular_llle_analysis.json) |
| 核对验证架构、三层证据与全部定理索引 | 第 7 节（p. 12）、数据与声明（p. 14）、附录 A（p. 16） | 表 3（p. 16）；[`Audit.lean`](../../lean/FormalChemResearch/PhaseEqNRTL/Audit.lean) |
