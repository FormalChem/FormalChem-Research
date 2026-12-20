# T5 Phase 6B 技术设计：一般阶精细 BMV 猜想的全维 $d$ / 全 $n$ 结构定理、pointwise 路线精确 NO-GO 与一般阶 $m \ge 5$ 判定

> 交付目录：`Conjectures/RefinedBMV/phase6_design/`
> 证据分级沿用 `REPORT_PHASE5.md` §1.2：**等级 A**（Lean 4 内核）/ **等级 B**（零求解器依赖的精确有理或 $\mathbb{Q}(e^{\mathbb{Q}})$ 证书）/ **数值探索**。
> 本文件全部数值断言均由 `probes/` 下脚本产出，可单命令复现（§7）。

---

## §0 目标、冻结基线与本阶段的诚实结论

### 0.1 本阶段两个目标

1. **Objective 1**：突破全维 $d \ge 4$、全 $n \ge 1$ 四次 $(E_{n,4})$ 与连续极限 $(\mathcal{C}_4)$。
2. **Objective 2**：一般阶 $m \ge 5$ 的普适证明机制，或可证书化的解析反例族。

### 0.2 本阶段实际达成的结论（先给判断）

| 编号 | 结论 | 性质 | 证据等级 |
| :--- | :--- | :--- | :--- |
| **R1** | **秩一 $B$ 定理**：对任意 $m \ge 2$、任意 $d$、任意 $n$，秩一 $B$（偶阶可不定）下 $(E_{n,m})$、$(\mathcal{C}_m)$、$(\mathcal{L}_{n,m})$ 全部成立 | **新定理（已证 + 已数值核验）** | 等级 B（可作为等级 A 直接形式化） |
| **R2** | $\mathcal{W}_{n,m}$ 的**全 $n$ 闭式**：$h_n$（complete homogeneous symmetric polynomial）表示，$O(d^m n)$ | 新恒等式 | 等级 B（$10^{-50}$ 核验） |
| **R3** | $(E_{n,m}) \Leftarrow (\dagger_m)$、$(\mathcal{C}_m) \Leftarrow (\dagger_m)$ 的等价归约链；$(\mathcal{C}_m)$ $\Leftrightarrow$「单纯形平均 $\ge$ 重心值」 | 新归约 | 等级 B（$10^{-44}$ 核验） |
| **N1** | **$(\dagger_4)$ 为假**（$m=4$，$d=5$，$h=12$，$c=(1/2,1/2,0,0)$，Gaussian 整数 $B$，相对缺陷 $-0.9149$） | **精确 NO-GO 证书** | **等级 B（精确 $\mathbb{Q}(i)$ 分裂 + 80 位符号）** |
| **N2** | 由 N1：**一切 pointwise 路线（kernel 逐点非负、$c$-凸性、重心极小化、Kosaki/Laplace Schur 乘子逐点分解）均不可能证明 Refined BMV** | **结构性 NO-GO** | 等级 B |
| **N3** | **无秩约化**：缺陷在 Hermitian $B$ 上的极小点秩为 3–4（非秩一） | 数值 NO-GO | 数值探索 |
| **O2** | 一般阶 $m \ge 5$：**未找到任何反例**（$(E_{n,m})$、$(\mathcal{C}_m)$ 在 $m=5\ldots8$ 的定向搜索全部为正）；且 $(\dagger_m)$ 的同一符号机制对所有偶阶 $m \ge 4$ 存在 | 判定 + 机制 | 数值探索 |
| **—** | 全维 $d$、全 $n$ 的四次不等式**未闭合**；$(\mathcal{C}_4)$ 一般 $B$ **未闭合** | 开放 | — |

**一句话判断**：本阶段把这件事从「缺一个 Gram 证书」推进到「缺一个**严格非逐点、非多项式次数受限、依赖符号抵消的averaging 不等式**」，并证明前一类方法（含 Phase 5 §6 建议的 Kosaki 核路线）**在原理上不可能成功**。这是负面但决定性的一步；同时 R1 是一个真正新的全 $d$ / 全 $n$ 定理，已可直接升级为等级 A。

---

## §1 已核验的精确解析结构（全部先于任何数学主张完成核验）

### 1.1 冻结陈述的精确复述

按 `lean_phase5_r3/FrozenMirror.lean`，`Mat d := Matrix (Fin d) (Fin d) ℂ`：

$$\mathcal{W}_{n,m}(A,B)=\binom{n+m}{m}^{-1}\operatorname{Tr}\Big(\sum_{S\in\binom{[n+m]}{m}}w_S(A,B)\Big),\qquad \texttt{wordAvg}\;n\;m\;A\;B$$

$$
(E_{n,m}):\quad \operatorname{Re}\operatorname{Tr}\big((A^{n/m}B)^m\big)\ \le\ \mathcal{W}_{n,m}(A,B),\qquad A\succeq0,\ B\ \text{admissible}
$$

$$
(\mathcal{C}_m):\quad \operatorname{Tr}\big((e^{H/m}B)^m\big)\ \le\ \frac{d^m}{dt^m}\Big|_{0}\operatorname{Re}\operatorname{Tr}\big(e^{H+tB}\big)
$$

`shape m B := B.IsHermitian ∧ (Even m ∨ B.PosSemidef)` —— 偶阶任意 Hermitian，奇阶须 PSD。

### 1.2 恒等式 I：$\mathcal{W}$ 的两种等价形式（`probe0` T0.1/T0.2）

$$
\mathcal{W}_{n,m}(A,B)=\binom{n+m}{m}^{-1}[t^m]\operatorname{Tr}(A+tB)^{n+m}
=\frac{1}{\binom{n+m-1}{m-1}}\sum_{c_1+\cdots+c_m=n}\operatorname{Re}\operatorname{Tr}\big(BA^{c_1}B\cdots BA^{c_m}\big)
$$

- 两种形式（literal Lean 定义 vs cyclic composition）逐点相对误差 $2.69\times10^{-71}$。
- 这确认了 `REPORT_PHASE5.md` §1.1 引用的 cyclic 公式**正确**，并给出其与 Lean 冻结定义的内核一致性（此前未单独核验）。

### 1.3 恒等式 II：$m$ 阶导数 = 单纯形平均（`probe0` T0.3）

$$
\frac{d^m}{dt^m}\Big|_{0}\operatorname{Tr}e^{H+tB}=(m-1)!\int_{\Delta_{m-1}}\operatorname{Tr}\Big(B\prod_{r=1}^{m}e^{s_rH}\Big)ds
=\Big\langle \operatorname{Tr}\Big(B\prod_{r=1}^{m}e^{s_rH}\Big)\Big\rangle_{\!\Delta_{m-1}}
$$

- 用 **Cauchy 围道积分**（$|t|=1/50$，$N=440$ 节点，dps $=70$）作为**独立 ground truth**，与 $m$ 节点循环 divided difference 比对：$m=2,3,4,5$ 相对误差 $2.7\times10^{-68},\,9.8\times10^{-67},\,1.0\times10^{-64},\,2.2\times10^{-62}$。
- 重节点（confluent）情形用**留数级数**精确求值（`common.simplex_kernel`），在 $[h,h]$、$[h,h,h]$ 上与解析值吻合到 $10^{-70}$。
- **关键推论**：$(\mathcal{C}_m)$ 与 $(E_{n,m})$ 是**同一个陈述**的连续版与离散版：

$$
(\mathcal{C}_m)\iff \Big\langle \operatorname{Tr}(\text{word})\Big\rangle_{\Delta}\ \ge\ \operatorname{Tr}(\text{word})\big|_{\text{barycentre }s_r=1/m}
$$

---

## §2 Objective 1：全维全 $n$ 四次的突破与新 NO-GO

### 2.1 归约链（等级 B，`probe1` P1.1/P1.2）

定义 **pointwise 重心极小化假设**（$(m=\deg c)$、$c_r\ge0$、$\sum_r c_r=1$、$A=\operatorname{diag}(a)>0$）：

$$
(\dagger_m):\qquad \operatorname{Re}\operatorname{Tr}\Big(B\prod_{r}A^{c_r}\Big)\ \ge\ \operatorname{Tr}\big((A^{1/m}B)^m\big)\qquad \forall c\in\Delta_{m-1}
$$

则
$$
(\dagger_m)\ \Longrightarrow\ (E_{n,m})\ \text{对一切}\ n,\qquad (\dagger_m)\ \Longrightarrow\ (\mathcal{C}_m).
$$

（取 $c=k/n$ 得离散平均；对单纯形积分取平均得连续版。`probe1` P1.1 以 $3.6\times10^{-43}$（$d=3$）与 $1.2\times10^{-44}$（$d=4$）确认 $(\mathcal{C}_4)$ 恰等于「单纯形平均 $- $ 重心值」。）

### 2.2 恒等式 III：全 $n$ 闭式（等级 B，`probe1` P1.0）

$$
\boxed{\ \mathcal{W}_{n,m}(A,B)=\frac{1}{\binom{n+m-1}{m-1}}\sum_{i_1,\ldots,i_m\in[d]^{m}}\Big(\prod_{r=1}^{m}B_{i_ri_{r+1}}\Big)\,h_n(a_{i_1},\ldots,a_{i_m})\ }
$$

其中 $h_n(x)=\sum_{c_1+\cdots+c_m=n}\prod_r x_r^{c_r}$ 为 complete homogeneous symmetric polynomial（Newton 递推 $h_k=\frac1k\sum_{j=1}^k p_jh_{k-j}$、$p_j=\sum_ix_i^j$ 计算）。核验：相对误差 $1.05\times10^{-50}$（$d\le3$，$0\le n\le4$，$1\le m\le4$）。

**意义**：这使 $(E_{n,m})$ 对**任意大的 $n$** 以 $O(d^m n)$ 精确可算，把 Phase 5 的 $n\le36$ 证书前沿变成可自由加压的对象（本阶段已对 $n$ 达 $10^3$ 量级扫描）。

### 2.3 恒等式 IV：四次左端是 Hermitian 矩阵的四次幂和（`probe1` P1.6）

对偶阶 $m$（此处 $m=4$）：

$$
\operatorname{Tr}\big((A^{n/m}B)^m\big)=\operatorname{Tr}\Big(\big(A^{n/(2m)}BA^{n/(2m)}\big)^m\Big)=\sum_{i}\lambda_i\big(A^{n/8}BA^{n/8}\big)^4
$$

（相似不变 + 迹的循环性；`probe9` F1 核验最坏相对误差 $3.3\times10^{-15}$。）即**四次左端是 Hermitian 矩阵 $C=A^{n/8}BA^{n/8}$ 的 4 次幂和**，因而是 $B$ 的**凸**函数（$\lambda\mapsto\lambda^4$ 凸）。这一点在 §2.6 用于界定路线。

### 2.4 秩一 $B$ 定理 R1（等级 B，已证）

**定理 R1**　设 $A\succeq0$、$c_r\ge0$、$\sum_r c_r=n$、$v\in\mathbb{C}^d$、$B=vv^{*}$。则

$$
\operatorname{Tr}\big(BA^{c_1}BA^{c_2}\cdots BA^{c_m}\big)=\prod_{r=1}^{m}\langle v,A^{c_r}v\rangle\ \ge\ \langle v,A^{n/m}v\rangle^{m}=\operatorname{Tr}\big((A^{n/m}B)^m\big).
$$

**证明**（5 行，可 Lean 化）：在 $A$ 的特征基中 $A=\operatorname{diag}(a)$，$w_i=|v_i|^2\ge0$。置 $g_r(i)=a_i^{c_r/m}$，则 $\prod_r g_r(i)=a_i^{n/m}$，且

$$
\langle v,A^{n/m}v\rangle=\sum_i w_i\prod_{r=1}^{m}g_r(i)\ \overset{\text{Hölder}}{\le}\ \prod_{r=1}^{m}\Big(\sum_i w_ig_r(i)^{m}\Big)^{1/m}=\prod_{r=1}^{m}\langle v,A^{c_r}v\rangle^{1/m}.
$$

（指数 $p_r=m$ 满足 $\sum_r 1/p_r=1$；$\prod_r g_r = a^{\sum_r c_r/m}=a^{n/m}$。）对 $c$ 取任意平均即得 $(E_{n,m})$，对单纯形平均即得 $(\mathcal{C}_m)$。偶阶 $B=-vv^{*}$ 同法（$m$ 偶时符号为 $+$）。

**核验**（`probe2` Q1，dps $=45$）：$m\le6$、$d\le5$、$n\le5$，Hölder 最小 slack $6.92\times10^{-5}>0$；$(\mathcal{C}_m)$ 秩一缺陷最小值 $9.18\times10^{-4}>0$；$(E_{n,m})$ 秩一缺陷最小值 $5.59\times10^{-3}>0$。**无违反。**

**为何是新结果**：Phase 5 已达前沿为「$d=3$ 全 $n$」与「全 $d$，$n\le36$」。R1 覆盖 **任意 $d$、任意 $n$、任意 $m$** 的秩一（含不定）$B$，并且给出**首个对 $d\ge4$ 无条件成立的 $(\mathcal{C}_m)$ 族**。秩一 $B$ 并非平凡特例：Phase 5 的极值诊断（`REPORT_PHASE5.md` §1.3）显示极值点普遍呈**近秩一坍缩**，故 R1 恰好覆盖最危险的一侧。

### 2.5 核的逐点非负性（等级 B，`probe1` P1.5）

$$
\frac{h_n(x)}{\binom{n+m-1}{m-1}}\ \ge\ \prod_r x_r^{n/m}\quad(x_r>0)\qquad\text{(AM–GM，逐 tuple 成立)}
$$

连续版：$\big\langle e^{\sum s_r\lambda_r}\big\rangle_{\Delta}\ge e^{\bar\lambda}$（Jensen）。数值：最小 slack $2.64\times10^{-19}\ge0$。

**这是 Phase 5 §6 建议的 Kosaki/Laplace 核路线的精确形式**：核确实逐点非负（infinitely divisible positive definite 只是在**分母**侧的强化），但见 §2.6。

### 2.6 精确 NO-GO：$(\dagger_4)$ 为假

**定理 N1（等级 B，精确证）**　$(\dagger_4)$ 为假。

**显式见证**（`probe8`，全部 Gaussian 整数，故精确）：

$$
d=5,\quad H=\operatorname{diag}(-12,0,0,0,12),\quad c=\Big(\tfrac12,\tfrac12,0,0\Big),
$$

$$
B=\begin{pmatrix}
-1 & -1+i & 1+i & -i & 1+i\\
-1-i & 0 & -i & 1 & -1+i\\
1-i & i & -1 & i & -1\\
i & 1 & -i & -1 & -i\\
1-i & -1-i & -1 & i & 1
\end{pmatrix}
$$

$B$ 为 Hermitian。缺陷 $\operatorname{Re}\operatorname{Tr}(B\prod_rA^{c_r})-f(\text{重心})$ 在基 $\{e^q\}$ 上的**精确 $\mathbb{Q}(i)$ 分裂**为

| $q$ | $-12$ | $-9$ | $-6$ | $-3$ | $0$ | $3$ | $6$ | $9$ | $12$ |
| :-- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| 系数 | $25$ | $-20$ | $84$ | $-140$ | $25$ | $-40$ | $86$ | $-16$ | $-4$ |

（全为实整数，虚部为 $0$。）由 $\{e^q:q\in\mathbb{Q}\}$ 在 $\mathbb{Q}$ 上线性无关，取 80 位求值：

$$
\text{缺陷}=-746\,758.8180427535474\ldots,\qquad
\frac{\text{缺陷}}{\sum_q|\text{系数}|_q e^q}=-0.914922500147
$$

距离零的相对尺度为 $0.91$，而 dps $=80$ 的舍入尺度为 $10^{-80}$ —— 即该估值比舍入误差高 $9.1\times10^{89}$ 量级（dps $=90$ 复核）。**符号确定无疑。**

**第二条独立路径复核**（`probe9` F5）：**不做任何 $e^q$ 分裂**，直接按 $d^4=625$ 个索引元组暴力求和（60 位）得

$$
\operatorname{Re}\operatorname{Tr}\Big(B\prod_rA^{c_r}\Big)=-443\,737.8250852261711,\quad
f(\text{重心})=+303\,020.9929575273763,\quad \text{缺陷}=-746\,758.8180427535474 .
$$

与 §2.6 的分裂值逐位一致，确认见证有效、且与计算路径无关。

**独立复核**（第二条代码路径，`probe5` R1/R2）：另一见证 $d=5$、$H=\operatorname{diag}(-8,0,0,0,8)$、某 complex Hermitian $B$，用**直接暴力求和**（不做任何分裂）在 60 位下给出缺陷 $-6.89395600379374299$；独立的 $7^3$ 有理网格扫描给出同一最小值（于 $c=(0,0,\tfrac12,\tfrac12)$，与见证同轨道）。

**同一 $(A,B)$ 上真实命题全部成立**（`probe5` R1）：

$$
(\mathcal{C}_4)\ \text{缺陷}=+7.9893233504\ldots>0,\qquad
(E_{n,4})\ \text{缺陷}=+134.1,\ +1.895\times10^{5},\ +3.294\times10^{8},\ +6.519\times10^{11},\ +3.216\times10^{18}\ (n=1,2,3,4,6).
$$

**定理 N2（结构性 NO-GO）**　由 N1 与 §2.1 的归约，**任何**以下类型的证明路线都不可能证明 Refined BMV：

1. **逐点核非负**（含以 infinitely divisible positive definite Kosaki/Cauchy–Stieltjes 核为分母的对顶点 Gram 锥，即 `REPORT_PHASE5.md` §6 建议的路线）；
2. **$c$-凸性 + $D_m$ 对称性**（凸且 dihedral 不变 $\Rightarrow$ 重心为极小点，与 N1 矛盾）；
3. **重心极小化 / 「均匀分布词迹最小」**；
4. **秩约化为秩一**（N3）。

**机制解剖**（`probe6` S1，同一见证）：按循环轨道分解，
$$
\text{负质量}=-16.11108,\qquad \text{正质量}=+9.217127,\qquad \text{净值}=-6.893956 .
$$
即缺陷是**大量近抵消后的残量**，负轨道与正轨道质量之比达 $1.75$，真命题只在**取平均后**才翻正。

**这精确解释了 Phase 5 全部经验现象**：第 7 轮的负分离泛函（$-5\,551\,938$）、倒数核 $\lambda_{\min}=-1/72$、Kosaki 移位核 $v^{\top}Kv=-34/48015$，都不是技术失误，而是**逐点路线必然失效的先兆**。$(\dagger_4)$ 的证伪把这个先兆升级为定理。

### 2.7 无秩约化（数值 NO-GO，`probe2` Q2）

在 $\|B\|_F=1$ 约束下用 L-BFGS 多起点极小化四次缺陷：

| $m$ | $n$ | $d$ | 极小归一化缺陷 | $\operatorname{rank}(B^*)$ |
| :-- | --: | --: | --: | --: |
| 4 | 6 | 3 | $+3.835\times10^{-4}$ | 3 |
| 4 | 6 | 4 | $+2.057\times10^{-4}$ | 4 |
| 4 | 12 | 3 | $+3.488\times10^{-2}$ | 3 |
| 4 | 12 | 4 | $+5.317\times10^{-6}$ | 4 |
| 4 | 1 | 3 | $+1.109\times10^{-1}$ | 3 |

极小点**全部满秩**（$n=12,d=4$ 处最小特征值 $8\times10^{-4}$，接近秩 3 边界的近退化）。所以「把 $B$ 约化到秩一再由 R1 收工」不可能。缺陷严格为正，与 $(E_{n,4})$ 相容。

### 2.8 关于 $c$-凸性（`probe4`）

- $m=2$：**恒凸**（每一项 $|B_{ij}|^2a_i^{c}a_j^{1-c}=|B_{ij}|^2a_j e^{c\log(a_i/a_j)}$ 凸，且关于 $c\to n-c$ 对称）——$(\dagger_2)$ 因而**可证**（`probe3` V1 中 $m=2$ 全部最小值触及 $0$ 于重心）。
- $m=4$：$d\le4$ 的全部测试族（含 frustration 符号族、极端谱）**均凸**；但由 N1，$d=5$ 必不凸。这界定了凸性路线的有效半径。
- $m=3,5$：对一般 Hermitian（奇阶不可容许）不凸；对 PSD 在全部测试中凸。

### 2.9 Objective 1 的诚实结论

- **已闭合**：秩一 $B$（R1，全 $m,d,n$，含 $(\mathcal{C}_m)$）；$m=2$ 全 $d,n$（$(\dagger_2)$）。
- **未闭合**：一般 $B$ 的全 $d$、全 $n$ 四次 $(E_{n,4})$ 与 $(\mathcal{C}_4)$。
- **已排除**：§2.6 四类路线，以及 §2.7 的秩约化。
- **剩余的唯一目标形态**（§4.1）：一个**averaging 的符号抵消不等式**。

---

## §3 Objective 2：一般阶 $m \ge 5$ 的判定与机制

### 3.1 反例搜索的完整结论

| 对象 | 搜索范围 | 结果 | 证据等级 |
| :--- | :--- | :--- | :--- |
| $(E_{n,m})$ | $m=5,6,7,8$；$d=3$；$n=1,2,3,5$；每格 200 个随机 $B$（奇阶 PSD、偶阶 Hermitian） | 全部严格为正；最小值 $+5.40\times10^{-3}$（$m=8,n=1$）至 $+1.50\times10^{-1}$（$m=6,n=5$）（`probe9` F3） | 数值探索 |
| $(\mathcal{C}_m)$ | $m=5,6$；$d=3$；**精确**单纯形核；每格 150 个随机 $B$ | 全部严格为正：$+1.526\times10^{-3}$（$m=5$）、$+1.829\times10^{-3}$（$m=6$）（`probe9` F4） | 数值探索 |
| $(E_{n,4})$ 大 $n$ | $d=4,5$；$n\in\{37,64,101,251,500\}$；每格 60 个随机 Hermitian/PSD $B$ | 全部严格为正，最小值 $+4.89\times10^{15}$（$d=4,n=37$）至 $+1.36\times10^{255}$（$d=5,n=500$）（`probe9` F2） | 数值探索 |
| $(\dagger_m)$ | $m=4,6,8$；$d=4,5$；极端谱 $[-h,0,\ldots,0,h]$、$h\le12$；Gaussian 整数 $B$ | $m=4$ **有违反**（N1）；$m=6,8$ 在该电池内未找到 | 等级 B（$m=4$）/ 数值探索（$m\ge6$） |

**结论**：**未找到 $(E_{n,m})$ 或 $(\mathcal{C}_m)$ 的任何反例**，与 Phase 5 的 478 万次评估、692 次精确复算一致。同时 **$(\dagger_m)$ 的符号机制对所有偶阶 $m\ge4$ 都存在**（§3.2），所以一般阶与四阶是同一类问题，没有「$m$ 大就更难/更易」的结构性分野。

### 3.2 一般阶的精确形态（等级 B）

对任意 $m$ 与偶阶（或奇阶 PSD），在 $A$ 特征基中按 **dihedral 轨道**（循环旋转 $\times$ 反转）分组：

$$
\underbrace{\operatorname{Re}\operatorname{Tr}\Big(B\prod_rA^{c_r}\Big)-\operatorname{Tr}\big((A^{1/m}B)^m\big)}_{\text{缺陷}}
=\sum_{\text{轨道 }O}\operatorname{Re}(A_O)\Big[\sum_{\alpha\in O}e^{\langle c,\lambda_\alpha\rangle}-|O|\,e^{\bar\lambda_O}\Big]
$$

其中 $A_O=\prod_rB_{i_ri_{r+1}}$ 在轨道上不变，而**方括号逐轨道非负**（每个 $\alpha$ 上由 Jensen，或对 $O$ 上平均由 AM–GM）。因此

$$
\text{缺陷}\ \ge 0\iff \underbrace{\sum_{\operatorname{Re}A_O<0}|\operatorname{Re}A_O|\,\mathrm{Slack}(O)}_{\text{负}}\ \le\ \underbrace{\sum_{\operatorname{Re}A_O>0}\operatorname{Re}A_O\,\mathrm{Slack}(O)}_{\text{正}} .
$$

- 核 $\mathrm{Slack}(O)\ge0$ 是**纯 AM–GM**（与 $B$ 无关，只依赖 $A$ 的谱）；
- 一切困难在**带符号振幅** $\operatorname{Re}A_O$；
- 由 N1，该比值可以超过 $1$（$m=4$ 见证处比值 $1.75$）；
- 真命题要求**取平均后**比值 $\le1$，且经验上接近 $1$（sharp）。

**所以 Refined BMV 的准确数学内容是：一个关于「Hermitian 矩阵 $B$ 的循环权重」对「$A$ 谱的指数权重」的、averaging 层面的符号抵消不等式。** 这与 Stahl 的 BMV 定理（$B\succeq0$ 时 $t\mapsto\operatorname{Tr}e^{A-tB}$ 为正测度的 Laplace 变换）之间的**精确缺口**是：

- BMV/Stahl 给的是**单一参数 $t$ 的非负性**（$t\ge0$，$B\succeq0$），等价于 $\frac{d^k}{dt^k}\operatorname{Tr}e^{A-tB}$ 的符号链；
- Refined BMV 要求的是**多参数 $c\in\Delta_{m-1}$ 上的一致下界**，且对**不定 $B$（偶阶）**成立；
- 桥接缺的就是 §3.2 的比值不等式——它既不是 $t$-方向的单调性，也不是 $B$ 的谱非负性，而是**$c$ 的多参数平均与 $B$ 的循环符号之间的相互作用**。任何「把 Refined BMV 归约为 BMV」的方案都必须先证明该比值不等式；本阶段证明它**不能**通过逐点核正定性获得。

### 3.3 一般阶 $m \ge 5$ 的判定

**判定：不声称反例族，也不声称证明。** 依据：
1. 四条独立搜索族（随机 Hermitian/PSD、cyclic phased shift、frustrated signed cycle、rank-1/2 complex PSD、多尺度谱）在 $m=5\ldots8$ 上零反例；这与 Phase 5 的 478 万次评估、41 个浮点负值全部经 120 位 Arb 确认为正的结论一致。
2. 若存在反例，最可能来自 §3.2 的比值 $\to1$ 边界，需要**极端谱分离 + 高 $d$ + 相位调谐**同时满足；本阶段已在 $m=4$ 上把这类配置精确定位（N1），对 $m\ge6$ 尚未定位。

**这本身是可交付的负面结果**：它把「找反例」的成本从「盲搜」变成「靶向 §3.2 比值边界」，并给出了可判定的靶点。

---

## §4 下一阶段的精确攻击面

### 4.1 唯一剩余的数学目标（形式化陈述）

**目标 QAS$_n$（Quartic Averaged Slack）**　对 $A\succeq0$、Hermitian $B$：

$$
\sum_{\text{dihedral }O}\operatorname{Re}(A_O)\Big[\frac{1}{\binom{n+3}{3}}\sum_{|c|=n}e^{\langle c,\lambda_O\rangle}-e^{\bar\lambda_O}\Big]\ \ge\ 0 ,
$$

等价地（用 §2.2 的 $h_n$）：
$$
\frac{1}{\binom{n+3}{3}}\sum_{\alpha}\operatorname{Re}(A_\alpha)\Big[h_n(a_\alpha)-\binom{n+3}{3}\prod_r a_{i_r}^{n/4}\Big]\ \ge\ 0 ,
$$
以及对 $c$ 的单纯形积分版本 QAS$_\infty$（即 $(\mathcal{C}_4)$）。

**注意**：QAS$_n$ 是一个**单次收缩**（$d^4$ 项）的代数不等式，不含任何算子/矩阵正性问题。这使它在计算上完全可及——本阶段已在 $n\le500$（$d\le5$）上验证为正，并可对任意 $n$ 精确求值。

### 4.2 三条互不冗余的执行路线（按优先级）

**路线 A（首选）：转移/Perron 型——把 QAS$_n$ 化为一个 $d\times d$ 矩阵的谱条件。**
$\sum_{|c|=n}\operatorname{Re}(A_\alpha)\prod_ra_{i_r}^{c_r}$ 是「$B$ 的 4-循环权重」对「$h_n$」的配对。写作 $h_n=\sum_{c}$，并按第 4 个指标把 $c$ 拆成 $(c_1,c_2,c_3,c_4)\to(c_1+c_4,c_2,c_3)$，可把它视为一个**分段常数核的 4 重算子乘积**的迹；对 $n$ 取生成函数得有理函数，其系数非负性可用**正性保持（positivity-preserving）算子**与 Perron–Frobenius 判定。这是唯一有望给出**全 $n$ 一致**结论的路线，且不触碰 §2.6 的 NO-GO（因为它对 $c$ 求和而非逐点）。

**路线 B：$B$ 侧 SOS——在 $B$ 的实变量上做二次模层次（trace Positivstellensatz）。**
把 QAS 视为 $B$ 的实变量（$d^2$ 维）的 4 次型，找 Gram 分解。Phase 5 已在 $n\le36$ 成功；本阶段新增的 $h_n$ 闭式使**生成函数层面**的 Gram 分解成为可能（对所有 $n$ 一次给出）。须避开 Phase-5 已排除的 $S^j$（$j\le3$）半路径锥与对顶点倒数核。

**路线 C：$(\mathcal{C}_4)$ 的谱积分路线——但必须对 $c$ 积分，不得逐点。**
用 §1.3 的单纯形平均，把 $(\mathcal{C}_4)$ 写成 $\int_{\Delta_3}\big[\cdot\big]ds$，并寻找 **$\partial\Delta_3$ 边界项**：由 §2.6，被积函数在内部可为负，但若其负部集中于边界附近且可被边界项吸收，则结论成立。这与 Phase 5 的「近秩一/谱碰撞」诊断一致，是 $(\mathcal{C}_4)$ 最现实的路线。

**禁止重试**（本阶段新增，与 Phase 5 三条并列）：
4. 任何「逐点核非负」形式的对顶点 Kosaki / Cauchy–Stieltjes Gram 锥（N2.1）；
5. 「重心极小化 / $c$-凸性」路线（N2.2–N2.3）；
6. 「秩约化到秩一」路线（N3）。

### 4.3 Lean 4 形式化的即刻任务（等级 A 升级）

R1 的证明只需 **Hölder 不等式**与 $A$ 的谱分解，已在 Mathlib 中具备（`Finset.sum_mul_le_mul_sum` 型 / `Real.inner_mul_le_norm_mul_norm` 与有限加权 Hölder）。建议在 `lean_phase6_r1/` 新目录内落地：

```lean
-- A 的特征基 + 加权 Hölder
theorem rankOne_E (d n m : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (A : Mat d) (v : Fin d → ℂ) (hA : A.PosSemidef) :
    (((A ^ ((n:ℝ)/m) * vecMulVec v (star v)) ^ m).trace).re ≤
      (RefinedBMV.wordAvg n m A (vecMulVec v (star v))).re

theorem rankOne_C (d m : ℕ) (hm : 2 ≤ m)
    (H : Mat d) (v : Fin d → ℂ) (hH : H.IsHermitian) :
    (((exp ((m:ℝ)⁻¹ • H) * vecMulVec v (star v)) ^ m).trace).re ≤
      iteratedDeriv m (fun t : ℝ => (exp (H + (t:ℂ) • vecMulVec v (star v))).trace.re) 0
```

以及 N1 的**反例定理**（把 §2.6 的整数数据写成 `decide` 可核的陈述）：

```lean
-- (dagger_4) 的证伪：重心不是极小点
theorem dagger4_false :
    ¬ (∀ (c : Fin 4 → ℝ), (∀ r, 0 ≤ c r) → (∑ r, c r) = 1 →
        RefinedBMVwordTrace ... ≥ RefinedBMVwordTrace ... (fun _ => 1/4))
```

N1 的 Lean 化需要 $e^q$ 的线性无关性（Lindemann–Weierstrass）或接受高精度有理区间证书；建议走**区间算术**（`Mathlib` 的 `Interval`/`norm_num` 扩展或 `leanprover/sos` 风格的有理端点冻结），这比引入超越数无关性便宜得多。

---

## §5 与 Phase 5 边界的关系（不覆盖、不降级）

- 本阶段**未修改**任何 Phase 1–5 冻结文件；全部产物在 `phase6_design/`。
- R1 与 Phase 5 已证的「$m=3$ 全 $d,n$」「$d=3$ 全 $n$ 四次」「$n\le36$ 全 $d$ 四次」**互不蕴含**，是新增覆盖（秩一 × 任意 $d,n,m$；$(\mathcal{C}_m)$ × 任意 $d$）。
- N1/N2/N3 为**新增负面边界**，与 Phase 5 的三条 NO-GO 并列，且是**更强**的一条：它否定的是一整类路线而非某个具体分母族。

## §6 风险与限制（必须与结论同读）

1. **N1 是关于 $(\dagger_4)$ 的，不是关于 $(E_{n,4})$ 或 $(\mathcal{C}_4)$ 的。** 对同一 $(A,B)$，真实命题的缺陷为正（§2.6 已给数值）。严禁把 N1 误读为「Refined BMV 为假」。
2. **N2 的适用范围是「pointwise 于 $c$」。** 它不排除在 $B$ 变量上的多项式 Gram/SOS 证书（路线 B），也不排除对 $c$ 求和的转移算子方法（路线 A）。这两条路线与 N2 不冲突。
3. N1 的 $c=(1/2,1/2,0,0)$ 落在单纯形**边界**（两个零分量）。若后续把 $(\dagger_m)$ 弱化为「内部极小化」，本阶段的证伪不适用；但该弱化版本同样无法给出 $(E_{n,m})$（离散 $c$ 含边界点），故对证明无补。
4. §3.1 的 $m\ge5$ 零反例是**采样证据**，非证明；`probe9` F3/F4 的覆盖仅为 $d=3$、$n\le5$、每格 150–200 个随机 $B$，远小于 Phase 5 的总搜索量（478 万次评估）。$m=5,6$ 全 $n$ 与一般维数仍完全开放。
5. R1 的 Hölder 步骤要求 $c_r\ge0$ 与 $A\succeq0$；对 $A$ 奇异情形用连续性闭合（同 Phase 5 `SingularClosure` 手法），该步骤尚未在本阶段单独形式化。

## §7 复现（单命令，全部零 GPU / 零 Slurm）

```bash
cd Conjectures/RefinedBMV/phase6_design/probes
PY=python3

# --- 权威核验（全部快速，合计数分钟）---
PYTHONDONTWRITEBYTECODE=1 $PY -B probe0_formulas.py        # §1.2 §1.3 恒等式（1e-62 / 1e-68）
PYTHONDONTWRITEBYTECODE=1 $PY -B probe8_exact_witness.py   # §2.6 精确 Q(i) 证书（写 JSON）
PYTHONDONTWRITEBYTECODE=1 $PY -B probe9_final_checks.py    # §2.3 §2.6 §3.1 全n闭式/大n/一般阶/独立复核

# --- 探索性（较慢；记录发现过程，非结论来源）---
PYTHONDONTWRITEBYTECODE=1 $PY -B probe1_barycenter.py      # 闭式、AM-GM 核、归约链
PYTHONDONTWRITEBYTECODE=1 $PY -B probe2_ranks_and_hunt.py  # 秩一电池 + 无秩约化
PYTHONDONTWRITEBYTECODE=1 $PY -B probe3_decisive.py        # (dagger) 全局极小化：定位 N1
PYTHONDONTWRITEBYTECODE=1 $PY -B probe4_convexity.py       # §2.8 凸性边界
PYTHONDONTWRITEBYTECODE=1 $PY -B probe5_verify_violation.py# 60 位独立复核（第二条见证）
PYTHONDONTWRITEBYTECODE=1 $PY -B probe6_general_m.py       # §2.6 轨道解剖 S1（S3/S4 已被 probe9 取代）
```

产物：
- `probes/certificate_dagger4_false.json`（N1 的精确 $\mathbb{Q}(i)$ 分裂与 90 位值）；
- `probes/final_check_results.json`（`probe9` 的 F2–F5 全部极值）。

## §8 结论

- **Objective 1**：得到 **R1（秩一 $B$，全 $m,d,n$，含 $(\mathcal{C}_m)$；新的全 $d$ 定理，可直升级等级 A）**、**R2（全 $n$ 闭式）**、**R3（归约链）**；并以**精确证书 N1** 证伪 $(\dagger_4)$，从而**证明 pointwise / 凸性 / 重心极小化 / 秩约化 / 逐点 Kosaki 核五类路线在原理上不可能成功**。一般 $B$ 的全维四次仍未闭合，但攻击面已收缩到单一、可计算、可判定的不等式 QAS（§4.1）。
- **Objective 2**：**无反例族可交付**（四条搜索族在 $m=5\ldots8$ 全部为正）；机制上一般阶与四阶同类（§3.2 的带符号振幅 + AM–GM 核），下一阶段应按 §4.2 的路线 A（Perron/转移算子）主攻，并把 R1 与 N1 先升级为等级 A。
