# 精致 BMV 下界猜想在 $d=3, m=5$ 全阶数 $n\ge 1$ 及五次连续极限的无条件证明

> **一句话核心结论**：尽管 Cha 与 Lee（2026）已在 $3\times 3$ 矩阵与 $(n,m)=(5,5)$ 处否证了精致 Bessis–Moussa–Villani（BMV）猜想的配套上界，本文无条件证明了在 $d=3, m=5$ 整条射线上，均匀分布词不等式 $(E_{n,5})$、指数下界 $(L_{n,5})$ 与对称指数下界 $(L_{5,n})$ 对所有整数 $n\ge 1$ 成立，并由控制收敛定理推出完整的五次连续极限不等式 $0\le \Delta_{\mathrm{cont},5}(H,B)$；全部证明在 Lean 4.36.0 中跨越 2,318 个原生模块（130,222 行、17,957 条定理/引理声明、4,620 条公理审计公开声明）完成形式化验证，仅依赖三条标准公理。

- **英文原题**：*Unconditional Resolution of the Refined Bessis–Moussa–Villani Lower-Bound Conjecture at $d=3$, $m=5$ for All Orders $n\ge 1$ and the Quintic Continuum Limit, Machine-Checked in Lean 4*（FormalChem Collaboration，Preprint，18 pp.）
- **论文正文**：[`main.pdf`](paper/main.pdf)（LaTeX 源码 [`main.tex`](paper/main.tex)，参考文献 [`refs.bib`](paper/refs.bib)）
- **Lean 4 形式化目录**：[`lean/FormalChemResearch/RefinedBMV/`](../../lean/FormalChemResearch/RefinedBMV/)（入口 [`Main.lean`](../../lean/FormalChemResearch/RefinedBMV/Main.lean) 与 [`Audit.lean`](../../lean/FormalChemResearch/RefinedBMV/Audit.lean)；全部 2,318 个模块直接纳入根库）

---

## 一、背景与问题难点

1975 年，Bessis、Moussa 与 Villani 猜想：对任意 Hermitian 矩阵 $H$ 与半正定矩阵 $B$，函数 $t\mapsto \operatorname{Tr}(e^{H-tB})$ 是 $[0,\infty)$ 上某个正 Borel 测度的 Laplace 变换。Lieb 与 Seiringer（2004）证明该解析命题等价于多元多项式系数非负性：对任意 $A,B\in \mathrm{PSD}_d(\mathbb{C})$ 及整数 $p\ge m\ge 0$，所有含 $n=p-m$ 个 $A$ 与 $m$ 个 $B$ 的 $\binom{n+m}{m}$ 个非交换词之和 $S_{n+m,m}(A,B)$ 满足 $\operatorname{Tr} S_{n+m,m}(A,B)\ge 0$。经过低阶代数进展（$p\le 7$ 与 $p\le 13$）后，Stahl（2013）完整证明了经典 BMV 猜想。

经典 BMV 定理仅将归一化词迹平均 $\mathcal{A}_{n,m}(A,B):=\binom{n+m}{m}^{-1}\operatorname{Tr} S_{n+m,m}(A,B)$ 与 $0$ 比较。作为 Open Quantum Problems 第 40 题提出的**精致 BMV 猜想（Refined BMV conjecture）**试图在 Golden–Thompson 不等式 $\operatorname{Tr} e^{\alpha+\beta}\le \operatorname{Tr}(e^\alpha e^\beta)$ 之间建立双侧指数界：
$$\operatorname{Tr}\bigl(e^{n\alpha+m\beta}\bigr) \;\le\; \mathcal{A}_{n,m}(e^\alpha,e^\beta) \;\le\; \operatorname{Tr}\bigl(e^{n\alpha}e^{m\beta}\bigr).$$
2026 年，Cha 与 Lee 在 $(d,n,m)=(3,5,5)$（对应 $S_{10,5}$）处构造了显式单参数 $3\times 3$ 反例，否证了右侧**上界**；相比之下，左侧**下界**迄今未见任何反例，成为 Problem 40 幸存的核心命题。

在 $d\ge 3$ 时，单个正定矩阵非交换词的迹已可能为负（Hillar–Johnson 2002），因此任何有效证明都必须依赖全词平均中的结构性抵消。此前的无条件结果仅覆盖 $d\le 2$（全部 $n,m$）、$\min(n,m)\le 2$（任意维度）以及 $d=3, m=3$ 的有限情形（如 Hägele 2026 对 $S_{6,3}, S_{7,3}$ 的证明）。在 **$d=3, m=5$ 且要求覆盖全部 $n\ge 1$** 时，两重结构障碍同时出现：

1. **不可忽略的复相位几何与 $3\times 3$ 行列式边界**。在 $A$ 的特征基下展开会产生 $3^5=243$ 条长度为 $5$ 的闭游走，其中 $90$ 条携带不定号的三次 Bargmann 循环相位不变量 $t=\operatorname{Re}(B_{01}B_{12}B_{20})$。在 $m=3$ 时舍弃 $\det B\ge 0$ 仍可得到足够强的放缩，但在 $m=5$ 时该松弛已经失效，必须无损保留 $\mathrm{PSD}_3(\mathbb{C})$ 的完整行列式约束。
2. **全阶数无穷族与连续极限的一致控制**。要对所有整数 $n\ge 1$ 统一证明 $(E_{n,5})$ 并进一步取 $n\to\infty$ 得到五次连续极限 $(\mathcal{C}_5)$，不能依靠逐阶检验有限个多项式，因为随 $n$ 增长，谱权的多项式次数与指数增长率都在线性膨胀。

---

## 二、核心结论速览

遵循 Hägele（2026）与本文第 1–2 节的记号，精致 BMV 下界嵌入三层递推不等式结构（其中 $\alpha,\beta,H\in\mathrm{Herm}_d(\mathbb{C})$，$A,B\in\mathrm{PSD}_d(\mathbb{C})$，$m\ge 1$）：

$$
\begin{aligned}
  \mathcal{A}_{n,m}(A,B) &\;:=\; \binom{n+m}{m}^{-1}\operatorname{Tr} S_{n+m,m}(A,B), \\
  \operatorname{Tr}\bigl((A^{n/m}B)^m\bigr) &\;\le\; \mathcal{A}_{n,m}(A,B) \quad (E_{n,m}), \\
  \operatorname{Tr}\bigl(e^{n\alpha+m\beta}\bigr) &\;\le\; \mathcal{A}_{n,m}(e^\alpha,e^\beta) \quad (L_{n,m}), \\
  \Delta_{\mathrm{cont},m}(H,B) &\;:=\; \left.\frac{\mathrm{d}^m}{\mathrm{d}t^m}\right|_{t=0}\operatorname{Tr}\bigl(e^{H+tB}\bigr) - \operatorname{Tr}\bigl((e^{H/m}B)^m\bigr) \;\ge\; 0 \quad (\mathcal{C}_m).
\end{aligned}
$$

本文主定理（**定理 2.3**，见 `main.pdf` 第 4 页）与两条自包含桥接命题（**命题 2.4–2.5**，第 4 页）将 $d=3, m=5$ 射线上的离散与连续结论一并无条件确立：

| 结论编号与地位 | 精确数学陈述（复 $3\times 3$ 矩阵） | 对应 Lean 4 声明（`Main.lean` 等） |
|---|---|---|
| **定理 2.3 (i)**<br>全阶均匀词不等式 $(E_{n,5})$ | 对所有整数 $n\ge 1$ 与 $A,B\in\mathrm{PSD}_3(\mathbb{C})$，$\operatorname{Tr}((A^{n/5}B)^5)\le \mathcal{A}_{n,5}(A,B)$ | `refinedBMV_E_d3_m5`<br>（类型 `FormalChemResearch.RefinedBMV.ConjectureE 3 n 5`） |
| **定理 2.3 (ii)**<br>全阶指数下界 $(L_{n,5})$ | 对所有整数 $n\ge 1$ 与 $\alpha,\beta\in\mathrm{Herm}_3(\mathbb{C})$，$\operatorname{Tr}(e^{n\alpha+5\beta})\le \mathcal{A}_{n,5}(e^\alpha,e^\beta)$（含上界失效点 $n=5$） | `refinedBMV_L_d3_m5`<br>（类型 `FormalChemResearch.RefinedBMV.ConjectureL 3 n 5`） |
| **定理 2.3 (iii)**<br>对称指数下界 $(L_{5,n})$ | 对所有整数 $n\ge 1$ 与 $\alpha,\beta\in\mathrm{Herm}_3(\mathbb{C})$，$\operatorname{Tr}(e^{5\alpha+n\beta})\le \mathcal{A}_{5,n}(e^\alpha,e^\beta)$ | `refinedBMV_L_d3_swap`<br>（类型 `FormalChemResearch.RefinedBMV.ConjectureL 3 5 n`） |
| **定理 2.3 (iv)**<br>五次连续极限 $(\mathcal{C}_5)$ | 对所有 $H\in\mathrm{Herm}_3(\mathbb{C})$ 与 $B\in\mathrm{PSD}_3(\mathbb{C})$，$0\le \Delta_{\mathrm{cont},5}(H,B)$ | `refinedBMV_continuum_d3_m5`<br>（类型 `0 ≤ continuousDefect 5 H B`） |
| **命题 2.4**<br>ALT–Lie–Trotter 桥接 | 对任意 $d,n\in\mathbb{N}, m\ge 1$，$(E_{n,m})\Rightarrow (L_{n,m})\Leftrightarrow (L_{m,n})$，完全从 Schur 三角化与局域指数逆自证 | `conjectureL_of_E`（`Golden.lean`）、`conjectureL_swap`（`Words.lean`） |
| **命题 2.5**<br>离散至连续桥接 | 若 $(E_{n,5})$ 对所有 $n\ge 1$ 成立，取 $A_n=e^{H/n}$ 并结合二项移位与控制收敛定理即得 $(\mathcal{C}_5)$ | `continuum_of_E`（`Continuum.lean:38`），其输入 `word_average_limit` 来自 `TraceLimit.lean:79` |

---

## 三、证明主线：四个核心机制

整套证明通过四段精确代数与解析转换，将复矩阵迹不等式无损化归为可由内核严格检验的有限集合认证问题：

```mermaid
flowchart TD
    A["复 3x3 矩阵不等式 ConjectureE 3 n 5"] --> B["酉对角化 A + 243 条闭 5-游走归并为 18 个多重集权重"]
    B --> C["正增益分解消除 t < 0 复相位余量 (引理 3.1)"]
    C --> D["40 项标准 3-单纯形展开 -> 6 条齐次五次边界行 (命题 3.2)"]
    D --> E["指数谱 (1, e^(5t), e^(5t+5u)) + 四阶差商去分母 + 7 个锥图卡 (引理 4.1)"]
    E --> F["42 张边界图卡非负性 (7 锥 x 6 边界行)"]
    F --> G["有限前缀 1 <= n <= 50: 基数打包三区间认证 (第 5 节)"]
    F --> H["一致尾部 n = 51 + M (M >= 0): 双轴 Newton 指数基 + 四阶轴消去 (第 6.1 节)"]
    H --> I["定期距对数凹性与 5,303 条供体转移 (阶段 51 活跃 659 条, 引理 6.1)"]
    I --> J["双向基数扫描 + Bernstein 单纯形分块关闭 42/42 图卡 (18 直接 / 12 稠密 / 12 混合)"]
    G --> K["合并得到全阶数 ConjectureE 3 n 5 (Charts/Assembly.lean, Main.lean)"]
    J --> K
    K --> L["ALT-Lie-Trotter 桥接 -> (L_(n,5)) 与 (L_(5,n)) (命题 2.4)"]
    K --> M["控制收敛定理 n -> infinity -> 五次连续极限 (C_5) (命题 2.5)"]
```

### 1. 游走轨道归并、正增益复相位消除与 40 项单纯形分解（第 3 节）
利用同时酉共轭不变性将 $A$ 对角化为 $\operatorname{diag}(a_0,a_1,a_2)$ 后，迹差展开为 $243$ 条闭 $5$-游走的加权和，其中谱核 $\delta_{n,5}\ge 0$ 由对称加权 AM–GM 保证非负并在单色游走上为零。按顶点重数将 $243$ 条游走归并为 $18$ 个非负权重 $w_{\alpha_0\alpha_1\alpha_2}$，可将整个和精确写作 $5\,\Omega(w;x,y,z,p,q,r,t)$，仅依赖 $B$ 的 $7$ 个实不变量。当 $t\ge 0$ 时各项显然非负；当 $t<0$ 时，令 $L:=pqr/t^2\ge 1$ 与 $(a,b,c):=(-t/p,-t/q,-t/r)$，**引理 3.1**（`phase_identity` 与 `bonus_nonneg`，`Phase.lean`）给出精确多项式恒等式：
$$\Omega(w;x,y,z,Lbc,Lac,Lab,-Labc) = L\,\Omega(w;x,y,z,bc,ac,ab,-abc) + L(L-1)\,\mathcal{B}(w;x,y,z,a,b,c),$$
其中由 $2\times 2$ 主子式与 AM–GM 可知增益项 $\mathcal{B}\ge 0$。这一步无损消去了全部复相位余量 $L-1\ge 0$，将问题压回实相位切片。随后引入缩放因子 $(X,Y,Z)=(x+a,y+b,z+c)$ 与标准 $3$-单纯形坐标 $(s,\tau,u,v)\in\Delta_3$（$XYZ\cdot v\ge 0$ 精确编码 $3\times 3$ 行列式约束），将 $\Omega$ 展开为 $40$ 项齐次五次式（`simplex_identity`）：其中 $30$ 项系数为 $w^{(X,Y,Z)}$ 的正整数线性组合，$6$ 项边界面系数恰为符号线性形式 $R_{113},\dots,R_{311}$，余下 $4$ 项内部系数均为这 $6$ 条边界行的正有理线性组合（式 (3.14)）。结合特征值排序与连续性即得主归约命题（**命题 3.2**）。

### 2. 指数谱参数化、差商去分母与 42 张边界图卡（第 4 节）
对 $0<a_0<a_1<a_2$ 归一化为 $(1,e^{5t},e^{5t+5u})$（$t,u>0$）后，所有五次方根均化为精确单项式 $x^{\alpha_1+\alpha_2}y^{\alpha_2}$（$x=e^{nt},y=e^{nu}$）。利用四步差商递推并同乘严格正公共因子 $F_n(r,s)=D^4\cdot 24\binom{n+4}{4}$（其中 $D=(b-1)(bc-1)(bc-b)$），全部谱权化为关于 $(n,b,c,x,y)$ 的有界次数多项式。为在 $t\to 0$、$u\to 0$ 与 $n\to\infty$ 处逐阶匹配抵消，将 $\mathbb{R}_{\ge 0}^3$ 的六种排序用 **7 张锥图卡**覆盖（将主锥 $X\ge Y\ge Z$ 沿边对角线拆分为 `first` 与 `second`，余下五种排序对应 `c102`、`c120`、`c201`、`c210`、`c021`，见表 1 与**引理 4.1**），与 $6$ 条边界行配对得到 **$7\times 6=42$ 张边界图卡**。

### 3. 有限阶 $1\le n\le 50$ 的三区间基数打包认证（第 5 节）
令 $X_0=e^t-1>0$、$Y_0=e^u-1>0$，将二元整系数多项式通过 Kronecker 代换按基数 $B=2^{w+1}$ 打包为单个整数 `raw` 并维护严格无进位质量界 $2\cdot\mathrm{mass}<B$，即可用一次位与掩码在内核中判定全部系数非负（`Form.check_sound`）。据此按 $n/5$ 的算术结构分三段完成 $1\le n\le 50$：
- $1\le n\le 24$：直接在 $(X_0,Y_0)$ 中完成 42 图卡认证（546 个 `Check*` 与 162 个 `CheckOrders*` 模块）；
- $5$ 的倍数 $n\in\{25,30,35,40,45,50\}$：$a_i^{n/5}=a_i^m$ 为精确整次幂，无需包络（252 个 `Five*` 模块）；
- 其余非 $5$ 倍数 $26\le n\le 49$：在移位五次幂变量 $U=e^{5t}-1=(1+X_0)^5-1$、$V=e^{5u}-1=(1+Y_0)^5-1$（故 $1+U=a_1=(1+X_0)^5$、$1+V=c=(1+Y_0)^5$）中处理；每个误差项的指数分子为 $m=an$（$a\in\{1,\dots,5\}$）。$5\mid m$ 时为精确整次幂；否则写 $m=5q+r$（$1\le r\le4$，$q=\lfloor m/5\rfloor\ge5$），精确提取 $(1+U)^{q-5}$，仅用公共分母 $\mathrm{den}=11\,250\,000$ 的 5 次下界与 6 次上界广义二项多项式夹逼残余幂 $(1+U)^{5+r/5}$（指数 $5<5+r/5\le5.8<6$），按符号代入构造严格下界多项式（132 个 `Bound*` 模块；`Certificates/Enclosure.lean` 的 `bracket` 表由 `fifth_bounds` 与 `enclose` 验证）。

### 4. 全阶尾部 $n=51+M$（$M\ge 0$）的 Newton 指数基、供体转移与连续极限（第 6 节）
令连续实参数 $M\ge 0$ 且 $n=51+M$，每条边界行成为关于 $(t,u)$ 的二元指数和，其指数率为仿射函数 $r_1 M+r_0$（$0\le r_1\le 10$，$0\le r_0\le 600$）。借助保非负积分算子 $(J_r f)(t)=e^{rt}\int_0^t e^{-ru}f(u)\,\mathrm{d}u$ 构造双轴 Newton 指数基 $\phi_i(xs;t)\phi_j(ys;u)\ge 0$，可将指数和精确展开为枢轴加权和（式 (6.4)–(6.5)）。因去分母因子含 $D^4$，所有 $i<4$ 或 $j<4$ 的边界枢轴恒为零（四阶轴消去，式 (6.6)）。

在 `c102` 与 `c120` 图卡上，部分内部枢轴自身并非逐点非负。**引理 6.1**证明：当率列表前段为等差数列时，Newton 基满足精确对数凹关系 $(k+1)\phi_{k+1}^2=(k+2)\phi_k\phi_{k+2}$，且二次不等式 $\phi_{\mathrm{mid}}^2\le 2\phi_{\mathrm{left}}\phi_{\mathrm{right}}$ 可通过 $J_r$ 向任意前缀与对角步长传播；由此构造出合法的 AM–GM **供体转移（donor transfer）**，从左右相邻格点借出正质量吸收中心负枢轴。全部 42 张率表共包含 **5,303 条**经内核核验的供体转移（`c102` 占 5,195 条、`c120` 占 108 条，其余 30 张图卡为 0 条），其中 stage 51 活跃 **659 条**（`c102` 551 条、`c120` 108 条），并在 23 个特定格点上执行保正齐次缩放 `rescale` 以齐平 $(51+M)$ 幂次。

随后在最大 $83\times 154$ 的网格上执行双向基数打包 Newton 投影扫描（总质量界 $\mathrm{weight}(t)<2^{39}$，正式预算 $2^{39}\cdot 52^{10}\cdot 1024^i\cdot 1024^j$），以三种互补策略全部关闭 **42/42 张图卡**（表 3）：18 张直接条带掩码关闭（`Tail/Closed0`–`Closed5` 调用 `Tail/Closure.lean` 的 `chart_sound` 与 `Tail/Packet.lean` 的 `direct`，`c201`/`c210`/`c021`）、12 张稠密行批端点扫描加次数劈分 Bernstein 单纯形分块关闭（`panel_sound`、`pass_sound`、`area_sound`，`first`/`second`）、12 张混合条带加供体端点关闭（`remove_funded`、`sparse_area`、`interior_box`，`c102`/`c120`）。最后将 $n\le 50$ 与 $n=51+M$ 拼接得到对一切 $n\ge 1$ 成立的 $(E_{n,5})$，再由命题 2.4–2.5 自动导出 $(L_{n,5})$、$(L_{5,n})$ 与五次连续极限 $(\mathcal{C}_5)$。

---

## 四、Lean 4 形式化与信任边界

整个证明原生位于 [`lean/FormalChemResearch/RefinedBMV/`](../../lean/FormalChemResearch/RefinedBMV/)（入口 [`Main.lean`](../../lean/FormalChemResearch/RefinedBMV/Main.lean) 与 [`Audit.lean`](../../lean/FormalChemResearch/RefinedBMV/Audit.lean)），基于 **Lean 4.36.0**、**Mathlib v4.36.0**、**`chemlib@v0.29.0`** 与 **`FormalChem@v0.6.3`** 编译，每模块均开启严格选项 `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`：

- **规模统计（表 2）**：共 **2,318 个 Lean 模块**、**130,222 行源码**、**17,957 条定理/引理声明**、**4,620 条公理审计公开声明**：根目录核心约化/桥接/相位与谱引擎 43 模块（4,305 行）、`Charts/` 5 模块（422 行）、`Discrete/` 1 模块（57 行）、`PhaseOrder/` 9 模块（815 行）、`Certificates/` 63 模块（9,004 行）、`Finite/` 231 模块（13,855 行）、`Tail/` 806 模块（32,405 行）、`Stream/` 1,160 模块（69,359 行）。
- **自动化公理审计**：从仓库根目录执行 `lake build FormalChemResearch.RefinedBMV.Main FormalChemResearch.RefinedBMV.Audit` 与 `python3 -B scripts/verify.py refined-bmv-d3-m5 --in-tree-only`；`Audit.lean`（含 `Tail.Audit`、`Finite.Audit0`–`3`、`Stream.Audit0`–`3` 分片）记录 **4,620 条 `#print axioms` 指令**，全部声明仅依赖 `{propext, Classical.choice, Quot.sound}` 的子集（其中 156 条完全不依赖公理），非标准公理数为 0。
  所有 2,318 个模块均在根库中，无需恢复归档工作区。
- **零捷径承诺**：全仓零 `sorry`、零 `admit`、零自定义 `axiom`、零 `native_decide`、零 `ofReduceBool`；全部基数打包计算均通过内核 `decide +kernel` 或定义归约完成，**不包含任何外部数值预言机**。

### 信任边界与诚实开放边界

1. **机检范围 vs. 人工核对范围**：Lean 4.36.0 内核严格保证了从 `ConjectureE`、`ConjectureL`、`continuousDefect` 的形式化定义到定理 2.3 四项结论之间每一步推理的逻辑正确性；但形式化定义本身是否忠实对应 Open Quantum Problems 第 40 题的数学对象，以及第 1 节文献综述的准确性，属于跨模型审查下的人工语义判断，而非内核证明。
2. **尚未解决的开放问题（第 8 节，不在此主张）**：
   - **问题 8.1（$d=3$ 更高阶 $m\ge 6$）**：从 $m=6$ 起，$3^6=729$ 条闭游走引入 Bargmann 不变量 $t$ 的高次乘积及其虚部，本文机制尚未覆盖；
   - **问题 8.2（更高维度 $d\ge 4$ 与 $m\ge 3$）**：在 $d=4$ 时 $\mathrm{PSD}_4(\mathbb{C})$ 存在多条独立循环相位不变量（4 个 $3$-圈与 3 个 $4$-圈），单不变量比较分解（引理 3.1）不再直接适用；
   - **问题 8.3（偶数 $m\ge 4$ 下一般 Hermitian $B$ 与无维解析证明）**：去掉 $B\succeq 0$ 后 $(E_{n,m})$ 与 $(\mathcal{C}_m)$ 是否成立，以及是否存在不依赖维度的解析或迹联合谱测度证明，仍待进一步研究。

---

## 五、学术意义与快速导读路线

### 学术意义
在精致 BMV 猜想的上界于 $(3,5,5)$ 被否证之后，本文证明了其下界不仅在 $(3,5,5)$ 处成立，而且沿整条 $d=3, m=5$ 射线对所有 $n\ge 1$ 及 $n\to\infty$ 的五次连续极限无条件成立，清晰刻画了该猜想上下界的不对称结构。在方法论层面，本文展示了一套面向参数无穷族非负性问题的可机检范式：以精确代数分解保留半正定锥边界、以双轴 Newton 指数基和定期距供体转移克服非逐点正枢轴、再通过无进位基数打包与度劈分 Bernstein 单纯形分块在定理证明器内核中关闭全参数族。

### 独立复现与快速导读路线（对应 18 页 `main.pdf`）

全部 2,318 个模块直接位于根库，无需恢复任何归档工作区；从仓库根目录运行：

```bash
lake build FormalChemResearch.RefinedBMV.Main FormalChemResearch.RefinedBMV.Audit
python3 -B scripts/verify.py refined-bmv-d3-m5 --in-tree-only
```

即可重编两个入口模块并检查 `Audit.lean` 中的全部 4,620 条公理报告（成功时退出码 `0`）。历史快照仍保留在 git 标签 `v3.0-pre-overhaul-archive` 中，仅作溯源用途。

| 阅读目标 | 推荐章节与页码（`main.pdf`） | 关键结果与对应 Lean 模块 |
|---|---|---|
| 5 分钟掌握主结论与问题定位 | 摘要（p. 1）、第 1 节（pp. 2–3）、第 8 节（pp. 13–14） | 定理 2.3 概览；开放问题 8.1–8.3 |
| 核对形式化陈述与两条自证桥接 | 第 2 节（pp. 3–4）：定义 2.1–2.2、定理 2.3、命题 2.4–2.5；附录 A 表 4（p. 16） | `Main.lean`、`Words.lean`、`Golden.lean`、`Continuum.lean`、`TraceLimit.lean` |
| 精读复相位消除与 40 项单纯形归约 | 第 3 节（pp. 5–7）：引理 3.1、式 (3.13)–(3.14)、命题 3.2 | `Walks.lean`、`Phase.lean`、`Rows.lean`、`MatrixReduction.lean` |
| 了解指数谱去分母与 42 图卡构造 | 第 4 节（pp. 7–8）：表 1（p. 8）、引理 4.1 | `Charts.lean`、`Charts/Divided.lean`、`Charts/Bridge.lean` |
| 精读 $1\le n\le 50$ 三区间基数打包认证 | 第 5 节（pp. 8–9） | `Certificates/Radix.lean`、`Finite/Prefix.lean`、`Certificates/Enclosure.lean`、`Charts/Assembly.lean` |
| 精读 $n\ge 51$ 双轴 Newton 基与供体转移 | 第 6 节（pp. 9–12）：引理 6.1、图 2（p. 11）、表 3（p. 16） | `Tail/Newton.lean`、`Tail/Spacing.lean`、`Tail/Transfer.lean`、`Tail/Boundary.lean` |
| 核查 2,318 模块清单、公理审计与声明索引 | 第 7 节（pp. 12–13，表 2 在 p. 12）、第 9 节（p. 14）、附录 A（pp. 14–16，表 4 在 p. 16）、附录 B（pp. 16–17，表 5 在 p. 17） | `Main.lean`、`Audit.lean`（4,620 条声明审计） |
