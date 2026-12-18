# 精细 Bessis–Moussa–Villani 猜想下界：前沿突破、数值探测与 Lean 4.34.1 形式化验证报告

## 0. 数学表述与记号约定

设矩阵维数 $d \in \mathbb{N}_+$，记 $\mathrm{Herm}_d(\mathbb{C})$ 为 $d \times d$ 复 Hermitian 矩阵空间，$\mathrm{PSD}_d(\mathbb{C})$ 为 $d \times d$ 复半正定（positive semidefinite，记作 $A \succeq 0$）矩阵锥。对非负整数 $n, m \ge 0$，记总词长 $p = n + m$，词和矩阵（word sum matrix）$S_{n+m, m}(A, B)$ 定义为展开式
$$\operatorname{Tr}(A + tB)^{n+m} = \sum_{m=0}^{n+m} t^m \operatorname{Tr} S_{n+m, m}(A, B)$$
中由 $n$ 个字母 $A$ 与 $m$ 个字母 $B$ 构成的全部 $\binom{n+m}{m}$ 个非交换矩阵词之和，其归一化词迹平均（normalized word trace average）定义为
$$\mathcal{A}_{n,m}(A, B) := \binom{n+m}{m}^{-1} \operatorname{Tr} S_{n+m, m}(A, B).$$
当 $m \ge 1$ 时，令 $\mathcal{C}_{n,m} := \{c = (c_1, \dots, c_m) \in \mathbb{N}_0^m : c_1 + \dots + c_m = n\}$（$|\mathcal{C}_{n,m}| = \binom{n+m-1}{m-1}$），由迹的循环不变性有等价合成平均表示
$$\mathcal{A}_{n,m}(A, B) = \frac{1}{|\mathcal{C}_{n,m}|} \sum_{c \in \mathcal{C}_{n,m}} \operatorname{Tr}\big(B A^{c_1} B A^{c_2} \cdots B A^{c_m}\big).$$

原始双边精细 Bessis–Moussa–Villani（Refined BMV）猜想（Open Quantum Problems Problem 40）断言对任意 $\alpha, \beta \in \mathrm{Herm}_d(\mathbb{C})$ 有 $\operatorname{Tr} e^{n\alpha + m\beta} \le \mathcal{A}_{n,m}(e^\alpha, e^\beta) \le \operatorname{Tr}(e^{n\alpha} e^{m\beta})$。其中右侧上界已被 Cha 与 Lee（`arXiv:2603.19927v6`，2026）在 $d = 3, (n,m) = (5,5)$（对应 $S_{10,5}$）处构造反例推翻；左侧下界及其代数强形式构成当前研究的核心命题：

1. **精细 BMV 下界猜想 $(L_{n,m})$**（$n, m \ge 0$，$\alpha, \beta \in \mathrm{Herm}_d(\mathbb{C})$）：
   $$\operatorname{Tr} e^{n\alpha + m\beta} \le \mathcal{A}_{n,m}(e^\alpha, e^\beta). \tag{$L_{n,m}$}$$
   由对称性 $\mathcal{A}_{n,m}(A, B) = \mathcal{A}_{m,n}(B, A)$，恒有 $(L_{n,m}) \iff (L_{m,n})$。
2. **均匀分布词强不等式 $(E_{n,m})$**（Evenly Spread Word Inequality，$m \ge 1, n \ge 0$，$A, B \in \mathrm{PSD}_d(\mathbb{C})$）：
   $$\operatorname{Tr}\big((A^{n/m} B)^m\big) \le \mathcal{A}_{n,m}(A, B). \tag{$E_{n,m}$}$$
   经 Araki–Lieb–Thirring（ALT）单调性与 Lie–Trotter 乘积公式桥接，对任意 $m \ge 1$ 恒有 $\operatorname{Tr} e^{n\alpha + m\beta} \le \operatorname{Tr}((e^{\frac{n}{m}\alpha} e^\beta)^m)$，故 $(E_{n,m}) \implies (L_{n,m})$。

---

## 1. 核心结论与全球前沿定位

依据截至 `2026-12-10`（UTC）对 `arXiv` 预印本库与外部公开形式化仓库的逐源码声明核查（详见 `kernel_general/prior_art_audit.json`），精细 BMV 下界问题的既有证明范围与本次工作的原创贡献严格区分如下。

### 1.1 第一层边界：Daniel Hägele (`arXiv:2611.00129v1`, 2026-10-29) 原文证明范围

Hägele 在 *"On the lower bound of the refined Bessis–Moussa–Villani conjecture: proof of the cases $S_{6,3}$ and $S_{7,3}$ for $3\times 3$ matrices"*（`arXiv:2611.00129v1`）中建立了如下结果：
- **任意维数少量字母情形**：对任意 $d \ge 1, n \ge 0, m \in \{1, 2\}$ 证明了 $(E_{n,m})$（Proposition 1 / Theorem 2；结合 ALT 镜像单调性亦给出 $\min(n,m) \le 2, m \ge 1$），并由此导出任意 $d \ge 1, \min(n,m) \le 2$ 的 $(L_{n,m})$（Theorem 1(a)）。
- **二维矩阵全参数情形**：对 $d \le 2$ 及任意 $n \ge 0, m \ge 1$ 证明了 $(E_{n,m})$，并给出任意 $n, m \ge 0$ 的 $(L_{n,m})$（Proposition 1 / Theorem 1(b)）。
- **三维矩阵词长 $\le 7$ 情形**：通过消去矩阵 $B$ 的倒数比 AM–GM 配对、GM–HM 去根号约化与奇点吹开的三坐标图精确有理 Bernstein 展开，证明了 $d = 3$ 下的 $(E_{3,3})$（$S_{6,3}$）与 $(E_{4,3})$（$S_{7,3}$），进而涵盖 $d \le 3, n + m \le 7$ 的全部 $(L_{n,m})$（Theorem 1(c) / Theorem 2）。
- **原文明确列出的最小未决情形**（Section 1 & Section 7 Remarks (ii)–(iii)）：
  1. $d = 3$、总词长 $n + m = 8$ 的两个首个开放情形：$(n,m) = (5,3)$（$S_{8,3}$ 及其对称情形 $(3,5)$ / $S_{8,5}$）与 $(n,m) = (4,4)$（$S_{8,4}$）；
  2. 一般维数（$d \ge 4$）的最小开放情形：$(n,m) = (3,3)$（$S_{6,3}$）及 $(4,3), (3,4)$（$S_{7,3}$）。

同期（2026 年）检索到的其余 `arXiv` 相关预印本分别聚焦于上界反例（`2603.19927v6`）、上界与 pinching 修正项（`2605.17782v1`、`2610.31851v1`、`2612.04952v1`）、经典 BMV 与 Stieltjes 表示（`2611.03208v1`、`2611.23122v1`）、单一词正性（`2605.02314v2`）及 Hurwitz 乘积算子正性（`2611.37945v1`），均未给出超出 `2611.00129v1` 的无条件 $(E_{n,m})$ 或 $(L_{n,m})$ 证明。

### 1.2 第二层边界：外部公开仓库 `the-omega-institute/trureturing@59f5f1f5` 既有已证范围（去重声明）

截至提交 `59f5f1f5ffd5209b6a422d3a45e927ae9af6dfb5`（`2026-12-10T00:52:33Z`，路径 `D5/S3/Quantum/Analysis/`，基于固定版本源码声明核查），该外部仓库已覆盖以下情形（本次工作在界定原创突破时对其做严格去重）：
- **全维无谱限制 $m = 3$（$3 \le n \le 10$）**：任意有限维 $d$ 下 $n \in \{3, 4, 5, 6, 7, 8, 9, 10\}$ 的 $(E_{n,3})$ 与 $(L_{n,3})$（`RefinedBMV33.lean`、`RefinedBMV43.lean`、`RefinedBMVExtremeAnalytic.lean`、`RefinedBMVExtremeWalk.lean`）；而 $n \ge 11, m = 3$ 在该仓中仅化归至未证假设 `UpperPSD n` 或 `ZeroUpperPSD n`，无任何 $n \ge 11$ 的无条件全维定理。
- **全维无谱限制 $m = 4$ 的离散参数集**：任意有限维 $d$ 下 $(n,m) \in \{(4,4), (5,4), (6,4), (7,4), (8,4), (9,4), (10,4), (13,4), (17,4)\}$ 的 $(E_{n,4})$ 与 $(L_{n,4})$。其中奇数 $n \in \{5, 9, 13, 17\}$ 的 $(E_{n,4})$ 允许 $B$ 为 Hermitian，但 **$(4,4)$（`RefinedBMV44.lean#L466, #L592`）仍严格要求双半正定假设 $A \succeq 0$ 且 $B \succeq 0$**。
- **谱受限情形**：任意维数下当 $A$ 至多含 $3$ 个互异特征值时的 $(E_{n,3})$ 与 $(L_{n,3})$（$n \ge 1$，从而蕴含 $d \le 3$ 的全 $n \ge 1, m = 3$ 情形，`RefinedBMVThreeSpectrumCertificate.lean`）；以及 $\operatorname{spec}(A) \subseteq \{0, r, t\}\ (0 < r < t)$ 时的 $(E_{n,4})$（`ZeroSpectrumProduct.lean`）。
- **明确空白**：该外部仓库与 `arXiv` 文献中**不存在任何 $m = 5, n \ge 3$ 的无条件证明**，**不存在任何 $d \ge 4$（四特征值及以上）下 $n \ge 11, m = 3$ 的无条件证明**，亦**不存在 $A \succeq 0$ 且 $B$ 为一般 Hermitian 矩阵的全维 $(E_{4,4})$ 证明**。

### 1.3 第三层边界：本次工作的三项原创前沿突破与全部 Lean 4.34.1 机器认证成果

针对上述全球公开文献与外部形式化仓库均未覆盖的空白地带，本次工作完成了三项原创数学突破及配套基础定理体系，并全部在 **Lean 4.34.1** 内核中完成零 `sorry`、零 `native_decide` 机器形式化验证：

1. **突破一（首个 $m = 5, n \ge 3$ 严格证明与形式化：三特征值谱任意维及 $d = 3$ 全谱 $(E_{5,5}), (L_{5,5})$，对应 $S_{10,5}$）**：
   - **定理陈述**：对任意维数 $d \in \mathbb{N}$ 及 $A, B \in \mathrm{PSD}_d(\mathbb{C})$，只要 $A$ 至多具有 $3$ 个互异特征值（参数化为 $\operatorname{spec}(A) \subseteq \{s, s + \delta t, s + \delta\}$，$s, \delta \ge 0, t \in [0,1]$），即有 $\operatorname{Tr}((AB)^5) \le \mathcal{A}_{5,5}(A, B)$；对任意 $\alpha, \beta \in \mathrm{Herm}_d(\mathbb{C})$，只要 $\alpha$ 的特征值取值于至多 $3$ 个实数（不限顺序与重数），即有 $\operatorname{Tr} e^{5\alpha + 5\beta} \le \mathcal{A}_{5,5}(e^\alpha, e^\beta)$。特别地，当 $d = 3$ 时无任何附加限制，完整确立 $3 \times 3$ 矩阵的 $(E_{5,5})$ 与 $(L_{5,5})$——这表明在 Cha–Lee 证伪精细 BMV **上界**的同一临界参数点 $(d,n,m) = (3,5,5)$ 处，精细 BMV **下界**依然严格成立。
   - **证明核机制**：在 $A$ 的三值谱分解下，将全部 $3^5 = 243$ 条五步闭合指标路径（含 $90$ 条携带三阶循环相位的三角形重访路径，共分 $39$ 类边重数拓扑型）与 $\binom{10}{5} = 252$ 个平衡词（$126$ 个合成间隙、$756$ 条平移恒等式与 $16,281$ 条循环等式）组装为关于中间谱坐标 $t \in [0,1]$ 的五环有理核；在三维、四维与五维分量上分别对 $t \in [0,1]$ 作 $3$ 段等分，构造 **81 块精确有理分段 Bernstein Gram 半正定矩阵**（系数匹配残差精确为 `0`，见 `frontier_beyond/e55_verification_exact.json`），在 Lean 4.34.1 模块 `E55ThreeSpectrum.lean` 与 `Main.lean` 中完成全内核验证。

2. **突破二（首个无谱数限制的全维 $n > 10, m = 3$ 证明与形式化：任意有限维 $(E_{12,3})$ 与 $(L_{12,3})/(L_{3,12})$，对应 $S_{15,3}$）**：
   - **定理陈述**：对任意有限维 $d \in \mathbb{N}$ 及任意 $A, B \in \mathrm{PSD}_d(\mathbb{C})$，无条件成立 $\operatorname{Tr}((A^4 B)^3) \le \mathcal{A}_{12,3}(A, B)$；进而对任意 $\alpha, \beta \in \mathrm{Herm}_d(\mathbb{C})$ 成立 $(L_{12,3})$ 与 $(L_{3,12})$。
   - **证明核机制**：利用 $3 \mid 12$ 使比较项 $A^{12/3} = A^4$ 免除分数幂立方根代换（`degree = 12, root = 1`，多项式次数上界 $15$，$4096$ 个张量网格点与 $4$ 条边界射线精确核验残差为 `0`，见 `kernel_general/rational_verification.json`），构造精确有理 Gram–Cauchy 核（`G12` 与 `C12`），并通过无平方根精确有理 $L D L^\top$ 分解给出全部非负有理主元（`G12` 主元序列为 $[1, 0, 0, \frac{43}{2}, \frac{33959}{774}, \frac{1225327}{101877}, \frac{105010009}{19605232}]$，`C12` 主元序列为 $[\frac{7}{3}, \frac{53}{7}, \frac{155}{212}]$），在 `AllDimBreakthroughs.lean` 中完成任意维数提升。

3. **突破三（全维 $(E_{4,4})$ 加强至任意 Hermitian 矩阵 $B$，对应 $S_{8,4}$）**：
   - **定理陈述**：对任意有限维 $d \in \mathbb{N}$、半正定矩阵 $A \in \mathrm{PSD}_d(\mathbb{C})$ 与**任意 Hermitian 矩阵 $B \in \mathrm{Herm}_d(\mathbb{C})$**（完全去掉 $B \succeq 0$ 假设），恒有
     $$\operatorname{Tr}\big((AB)^4\big) \le \mathcal{A}_{4,4}(A, B).$$
     取 $B \succeq 0$ 及指数映射后直接蕴含全维标准 $(E_{4,4})$ 与 $(L_{4,4})$。
   - **证明核机制**：由于四步闭合路径中对顶点交叉项共轭成对，仅依赖 $B = B^*$ 即可通过纯对顶点（`opposite_vertices`）半正定核完成分解（清分母后多项式次数上界 $8$，经 $6561$ 个正张量网格点与 $256$ 个非负有理网格点核验，精确系数残差为 `0`，见 `kernel_general/quartic_verification_exact.json`），无需调用 $B \succeq 0$ 的对角或 Schur 乘积正性。

4. **同步完成的独立简短证明与基础形式化架构**：
   - **Hägele 2026 提出的两个 $d = 3$ 词长 $8$ 开放情形之独立简短形式化证明**（`Dim3OpenCases.lean`）：对 $(5,3)$（$S_{8,3}$）给出基于两项谱间距展开的 $1552$ 项全正有理系数证书（`Cert53.lean`，导出 `main_E_d3_5_3`、`main_L_d3_5_3`、`main_L_d3_3_5`）；对 $(4,4)$（$S_{8,4}$）给出单方形双次数 `(8,16)/(8,18)` Bernstein 正系数证书（`Cert44.lean`，导出 `main_E_d3_4_4`、`main_L_d3_4_4`）。
   - **从零构建的矩阵指数迹不等式桥接模块**（`ArakiLiebThirring.lean`）：不依赖外部未证分析引理，基于 Schur 上三角化完整证明半正定矩阵迹平方单调不等式 $\operatorname{Re}\operatorname{Tr}((XY)^{2r}) \le \operatorname{Re}\operatorname{Tr}((X^2 Y^2)^r)$（`trace_pow_two_mul_le`），结合从零形式化的矩阵指数 Lie–Trotter 极限 $\lim_{N\to\infty}(e^{H/N}e^{K/N})^N = e^{H+K}$（`lie_trotter`），确立一般维数蕴含定理 `ConjectureE d n m → ConjectureL d n m`（`conjectureE_implies_conjectureL`）。
   - **Hägele Theorem 1(a)(b) 与无立方根全维 $(E_{6,3})$**：在统一框架内完成 $\min(n,m) \le 2$（`main_L_of_min_le_two`）、$d \le 2$（`main_L_of_d_le_two`）以及无立方根全维 $(6,3)$（$S_{9,3}$：`main_E_allDim_6_3`、`main_L_allDim_6_3`、`main_L_allDim_3_6`）的形式化认证。

### 1.4 三层证明边界对照总表

| 参数族 / 命题范围 | Hägele (`arXiv:2611.00129v1`) | `trureturing@59f5f1f5` | 本次工作（Lean 4.34.1 零 `sorry` 认证） |
| :--- | :--- | :--- | :--- |
| 任意 $d$，$\min(n,m) \le 2$ 或 $d \le 2$ | 已证明（Theorem 1(a)(b), Prop. 1） | 已覆盖基础情形 | 从零形式化（`main_L_of_min_le_two`, `main_L_of_d_le_two`） |
| $d = 3, (n,m) \in \{(5,3), (4,4)\}$（$S_{8,3}, S_{8,4}$） | **列为 $d=3$ 最小开放问题** | 已由全维 $(4,4)$ 与全维/三谱 $(5,3)$ 覆盖 | **独立简短证书形式化**（`Cert53` 1552 项正系数；`Cert44` 单方形 Bernstein） |
| 任意 $d$，$m = 3, 3 \le n \le 10$ | 仅 $d = 3, n \in \{3, 4\}$ | 已证明全维 $3 \le n \le 10$ | 独立实现无立方根全维 $n = 6$（`main_E_allDim_6_3`） |
| **任意 $d$，$m = 3, n = 12$（$S_{15,3}$）** | 未涉及（开放） | **无证明**（$n \ge 11$ 仅留条件假设） | **原创突破并形式化**（`G12`/`C12` 精确 $LDL^\top$：`main_E_allDim_12_3`, `main_L_allDim_12_3`） |
| **任意 $d$，$(E_{4,4})$，$A \succeq 0$ 且 $B$ 为任意 Hermitian** | 未涉及（开放） | **无证明**（`RefinedBMV44` 要求 $B \succeq 0$） | **原创突破并形式化**（纯对顶点 PSD 核：`main_E_allDim_4_4_hermitian`） |
| **任意 $d$ 三特征值谱及 $d=3$ 全谱 $(E_{5,5}), (L_{5,5})$（$S_{10,5}$）** | 未涉及（开放） | **无任何 $m=5, n\ge 3$ 证明** | **原创突破并形式化**（81 块分段 Bernstein 五环核：`main_E_threeSpectrum_5_5`, `main_E_d3_5_5` 等） |

---

## 2. 数值反例探测汇总

为在理论证明之外系统检验更高维数与更高词长情形的真伪，在 $d \in \{3, 4, 5, 6\}$ 上对 **27 组 $(d, n, m)$ 参数对**（每组同时探测强形式模型 `E` 与对数指数模型 `L`，合计 54 条独立优化轨道）执行了大规模实/复域非交换反例搜索（汇总原始数据见 `search/results/campaign/summary.tsv`）：

- **总体搜索规模与复核结果**：
  - 覆盖参数组数：**27 组 $(d, n, m)$**（其中 $d=3$ 共 13 组、$d=4$ 共 8 组、$d=5$ 共 4 组、$d=6$ 共 2 组）；对 $(3,4,4)$、$(3,5,3)$ 与 $(4,3,3)$ 三个基准临界点实施每组逾 $4,280$ 次重启的加密探测，其余每组约 $1,070$ 次重启；
  - 累计随机/多起点优化重启次数：**38,527 次**；
  - 累计目标函数求值次数：**369,706,975 次**；
  - 近零候选点高精度精确复核数：**20,921 个**；
  - **发现反例数：0 个**。全部 54 条轨道的全局无约束最小比值 `minimum_ratio` 均在交换/退化矩阵处取精确零值（原始高精度十进制记录为 `0E+28` 至 `0E+59`），无任何负值出现。

- **非交换约束下的严格正下界**：在施加非交换换位子下界约束（`noncommuting_commutator` $\ge 0.05$）后，全部 27 组 $(d, n, m)$ 在 `E` 与 `L` 两种模型下的最小相对裕度比 `noncommuting_ratio` 均严格为正（跨度从 $1.2399 \times 10^{-4}$ 至 $1.1808 \times 10^{-8}$）。值得注意的是，54 条轨道中有 11 条（如 $(3,5,5)$ 的 `E` 轨道、$(4,3,3)$ 的 `E` 轨道、$(4,4,4)$ 的 `E` 轨道等）的最小非交换裕度由**严格复矩阵（`complex`）**而非实对称矩阵达到，印证了复相位（Bargmann 循环不变量）在非交换极值结构中的实质作用。

### 2.1 27 组 $(d, n, m)$ 反例探测与非交换最小裕度全表

| $(d, n, m)$ | 词和记号 | 重启次数 (`E` / `L`) | 模型 `E` 非交换最小比值（域，秩） | 模型 `L` 非交换最小比值（域，秩） |
| :--- | :--- | :---: | :--- | :--- |
| $(3, 3, 3)$ | $S_{6,3}$ | 537 / 533 | $6.9990 \times 10^{-5}$（`real`, rank 3） | $7.9335 \times 10^{-5}$（`real`, rank 3） |
| $(3, 3, 5)$ | $S_{8,5}$ | 533 / 537 | $1.5841 \times 10^{-6}$（`real`, rank 3） | $1.6098 \times 10^{-6}$（`real`, rank 3） |
| $(3, 3, 6)$ | $S_{9,6}$ | 535 / 535 | $1.5619 \times 10^{-7}$（`real`, rank 3） | $1.5755 \times 10^{-7}$（`real`, rank 3） |
| $(3, 4, 3)$ | $S_{7,3}$ | 533 / 538 | $1.0690 \times 10^{-5}$（`real`, rank 2） | $1.4754 \times 10^{-5}$（`real`, rank 3） |
| $(3, 4, 4)$ | $S_{8,4}$ | 2,139 / 2,141 | $3.9479 \times 10^{-6}$（`real`, rank 2） | $4.2181 \times 10^{-6}$（`real`, rank 3） |
| $(3, 4, 5)$ | $S_{9,5}$ | 535 / 536 | $8.4797 \times 10^{-7}$（`real`, rank 2） | $1.0950 \times 10^{-6}$（`complex`, rank 3） |
| $(3, 4, 6)$ | $S_{10,6}$ | 538 / 532 | $1.0365 \times 10^{-7}$（`real`, rank 2） | $9.2383 \times 10^{-8}$（`real`, rank 3） |
| $(3, 5, 3)$ | $S_{8,3}$ | 2,136 / 2,147 | $1.1517 \times 10^{-6}$（`real`, rank 2） | $1.5762 \times 10^{-6}$（`real`, rank 3） |
| $(3, 5, 4)$ | $S_{9,4}$ | 537 / 533 | $7.1365 \times 10^{-7}$（`real`, rank 2） | $7.2063 \times 10^{-7}$（`real`, rank 3） |
| $(3, 5, 5)$ | $S_{10,5}$ | 535 / 535 | $2.3064 \times 10^{-7}$（`complex`, rank 2） | $2.5543 \times 10^{-7}$（`real`, rank 3） |
| $(3, 6, 3)$ | $S_{9,3}$ | 535 / 535 | $1.2162 \times 10^{-7}$（`real`, rank 3） | $1.6724 \times 10^{-7}$（`real`, rank 3） |
| $(3, 6, 4)$ | $S_{10,4}$ | 537 / 533 | $1.1314 \times 10^{-7}$（`real`, rank 2） | $1.2143 \times 10^{-7}$（`real`, rank 3） |
| $(3, 7, 3)$ | $S_{10,3}$ | 534 / 537 | $1.1808 \times 10^{-8}$（`real`, rank 2） | $1.5593 \times 10^{-8}$（`real`, rank 3） |
| $(4, 3, 3)$ | $S_{6,3}$ | 2,144 / 2,136 | $6.9790 \times 10^{-5}$（`complex`, rank 3） | $7.9599 \times 10^{-5}$（`real`, rank 4） |
| $(4, 3, 4)$ | $S_{7,4}$ | 535 / 535 | $1.5943 \times 10^{-5}$（`real`, rank 2） | $1.6749 \times 10^{-5}$（`real`, rank 4） |
| $(4, 3, 5)$ | $S_{8,5}$ | 535 / 535 | $1.5867 \times 10^{-6}$（`real`, rank 2） | $1.6408 \times 10^{-6}$（`complex`, rank 4） |
| $(4, 4, 3)$ | $S_{7,3}$ | 534 / 535 | $1.4045 \times 10^{-5}$（`complex`, rank 3） | $1.7350 \times 10^{-5}$（`complex`, rank 4） |
| $(4, 4, 4)$ | $S_{8,4}$ | 537 / 533 | $4.6795 \times 10^{-6}$（`complex`, rank 2） | $4.4961 \times 10^{-6}$（`real`, rank 4） |
| $(4, 4, 5)$ | $S_{9,5}$ | 538 / 532 | $1.0790 \times 10^{-6}$（`real`, rank 3） | $1.0093 \times 10^{-6}$（`complex`, rank 4） |
| $(4, 5, 3)$ | $S_{8,3}$ | 534 / 536 | $1.4292 \times 10^{-6}$（`real`, rank 2） | $1.5752 \times 10^{-6}$（`complex`, rank 4） |
| $(4, 5, 4)$ | $S_{9,4}$ | 534 / 536 | $8.5867 \times 10^{-7}$（`real`, rank 3） | $7.6747 \times 10^{-7}$（`complex`, rank 4） |
| $(5, 3, 3)$ | $S_{6,3}$ | 541 / 529 | $6.5615 \times 10^{-5}$（`real`, rank 4） | $1.2399 \times 10^{-4}$（`real`, rank 5） |
| $(5, 3, 4)$ | $S_{7,4}$ | 530 / 541 | $1.5857 \times 10^{-5}$（`real`, rank 2） | $1.6613 \times 10^{-5}$（`real`, rank 5） |
| $(5, 4, 3)$ | $S_{7,3}$ | 528 / 542 | $1.3520 \times 10^{-5}$（`complex`, rank 4） | $1.4436 \times 10^{-5}$（`real`, rank 5） |
| $(5, 4, 4)$ | $S_{8,4}$ | 535 / 536 | $2.8887 \times 10^{-6}$（`real`, rank 4） | $6.0762 \times 10^{-6}$（`real`, rank 5） |
| $(6, 3, 3)$ | $S_{6,3}$ | 533 / 537 | $7.8397 \times 10^{-5}$（`real`, rank 3） | $9.3096 \times 10^{-5}$（`real`, rank 6） |
| $(6, 4, 3)$ | $S_{7,3}$ | 533 / 537 | $1.1699 \times 10^{-5}$（`real`, rank 3） | $1.9471 \times 10^{-5}$（`real`, rank 6） |

---

## 3. Lean 4.34.1 形式化架构与定理清单

全部形式化源码位于 `Conjectures/RefinedBMV/lean/`，开启严格类型选项 `set_option autoImplicit false` 与 `set_option relaxedAutoImplicit false`，在 `Matrix (Fin d) (Fin d) ℂ` 上直接对接 Mathlib 复矩阵范数空间指数 `NormedSpace.exp`、连续函数演算（Continuous Functional Calculus, `cfc_map_spectrum`）与矩阵半正定序。

### 3.1 模块分层架构与实测编译耗时

所有模块均通过 `./scripts/build_queue.sh`（单任务限定 `workers=2`，绑定 4 物理逻辑核）独立编译并经 `./scripts/verify_axioms.sh` 审计通过（原始日志见 `lean/*-verification.log`）：

| 模块文件 | 核心数学职责 | 编译实测耗时（Wall Time） | 模块级公理审计 |
| :--- | :--- | :---: | :--- |
| `Foundation.lean` | 词和 `wordSum`、词迹平均 `wordAvg`、`ConjectureE` 定义；酉不变性与对角化约化；合成计数与 AM–GM 余项核 $\Delta_n \ge 0$；闭合路径展开；$m \in \{1,2\}$ 与 $d \le 2$ 证明；$d=3, m=3$ 配对与去根号框架 | `15s`–`21s` | 23 项核心引理全部仅依赖标准三公理 |
| `ArakiLiebThirring.lean` | `ConjectureL` 定义与对称性 `conjectureL_symm`；基于 Schur 上三角化的迹平方不等式 `trace_pow_two_mul_le`；Lie–Trotter 极限 `lie_trotter`；矩阵指数桥接 `conjectureE_implies_conjectureL` | `14s`（审计 `12s`） | `[verify_axioms] PASS: 4 declaration(s)` |
| `Cert53.lean` / `Cert44.lean` / `Dim3OpenCases.lean` | $d = 3$ 开放情形 $(5,3)$（1552 项正系数两间距证书）与 $(4,4)$（单方形 `(8,16)/(8,18)` Bernstein 证书）及复序等价形式 | `17s` + `29s` + `13s`（审计 `9s`） | `[verify_axioms] PASS: 5 declaration(s)` |
| `AllDimBreakthroughs.lean` | 全维 $(E_{4,4})$ 任意 Hermitian $B$ 加强定理、无立方根全维 $(E_{12,3})$（`G12`/`C12` 精确 $LDL^\top$ 核）与全维 $(E_{6,3})$ | `72s`（审计 `9s`） | `[verify_axioms] PASS: 5 declaration(s)` |
| `E55ThreeSpectrum.lean` | 81 块精确有理分段 Bernstein Gram 五环核，证明任意维三特征值谱 $(E_{5,5})$ 与 $d=3$ 全谱 $(E_{5,5})$ | `331s`（审计 `8s`） | `[verify_axioms] PASS: 3 declaration(s)` |
| `Main.lean` | 顶层汇总入口：利用连续函数演算与特征值排序将三谱 $(E_{5,5})$ 提升至无序三值谱 $(L_{5,5})$，统一导出全部 **20 项公开主定理** | `10s`（审计 `9s`，`#check` `8s`） | **`[verify_axioms] PASS: 20 declaration(s)`** |

### 3.2 `Main.lean` 导出的全部 20 项机器验证定理清单

| 序号 | 导出定理名称（`RefinedBMV.*`） | 精确类型签名 / 数学陈述 | 所属类别 |
| :---: | :--- | :--- | :--- |
| 1 | `main_E_d3_5_5` | `ConjectureE 3 5 5`（$d=3$ 全谱 $\operatorname{Tr}((AB)^5) \le \mathcal{A}_{5,5}(A,B)$） | 突破一（$S_{10,5}$） |
| 2 | `main_L_d3_5_5` | `ConjectureL 3 5 5`（$d=3$ 全谱 $\operatorname{Tr} e^{5\alpha+5\beta} \le \mathcal{A}_{5,5}(e^\alpha,e^\beta)$） | 突破一（$S_{10,5}$） |
| 3 | `main_E_threeSpectrum_5_5` | $\forall d,\ A,B \succeq 0,\ \operatorname{spec}(A) \subseteq \{s, s+\delta t, s+\delta\} \implies \operatorname{Re}\operatorname{Tr}((AB)^5) \le \operatorname{Re}\mathcal{A}_{5,5}(A,B)$ | 突破一（任意维三谱） |
| 4 | `main_L_threeSpectrum_5_5` | $\forall d,\ \alpha,\beta \in \mathrm{Herm}_d(\mathbb{C}),\ \operatorname{spec}(\alpha) \subseteq \operatorname{range}(\mu : \mathrm{Fin}\,3 \to \mathbb{R}) \implies \operatorname{Re}\operatorname{Tr} e^{5\alpha+5\beta} \le \operatorname{Re}\mathcal{A}_{5,5}(e^\alpha,e^\beta)$ | 突破一（任意维三谱） |
| 5 | `main_E_allDim_12_3` | `(d : ℕ) → ConjectureE d 12 3`（任意维 $\operatorname{Tr}((A^4 B)^3) \le \mathcal{A}_{12,3}(A,B)$） | 突破二（全维 $S_{15,3}$） |
| 6 | `main_L_allDim_12_3` | `(d : ℕ) → ConjectureL d 12 3`（任意维 $\operatorname{Tr} e^{12\alpha+3\beta} \le \mathcal{A}_{12,3}(e^\alpha,e^\beta)$） | 突破二（全维 $S_{15,3}$） |
| 7 | `main_L_allDim_3_12` | `(d : ℕ) → ConjectureL d 3 12`（任意维 $\operatorname{Tr} e^{3\alpha+12\beta} \le \mathcal{A}_{3,12}(e^\alpha,e^\beta)$） | 突破二（全维 $S_{15,12}$） |
| 8 | `main_E_allDim_4_4_hermitian` | $\forall d,\ A \succeq 0,\ B \in \mathrm{Herm}_d(\mathbb{C}) \implies \operatorname{Re}\operatorname{Tr}((AB)^4) \le \operatorname{Re}\mathcal{A}_{4,4}(A,B)$ | 突破三（Hermitian $B$） |
| 9 | `main_E_allDim_4_4` | `(d : ℕ) → ConjectureE d 4 4`（任意维双半正定 $(E_{4,4})$） | 突破三推论（$S_{8,4}$） |
| 10 | `main_L_allDim_4_4` | `(d : ℕ) → ConjectureL d 4 4`（任意维 $(L_{4,4})$） | 突破三推论（$S_{8,4}$） |
| 11 | `main_E_d3_5_3` | `ConjectureE 3 5 3`（$d=3$ 开放情形 $(E_{5,3})$） | Hägele $d=3$ 开放情形 |
| 12 | `main_L_d3_5_3` | `ConjectureL 3 5 3`（$d=3$ 开放情形 $(L_{5,3})$） | Hägele $d=3$ 开放情形 |
| 13 | `main_L_d3_3_5` | `ConjectureL 3 3 5`（$d=3$ 对称开放情形 $(L_{3,5})$） | Hägele $d=3$ 开放情形 |
| 14 | `main_E_d3_4_4` | `ConjectureE 3 4 4`（$d=3$ 开放情形 $(E_{4,4})$ 独立 Bernstein 证明） | Hägele $d=3$ 开放情形 |
| 15 | `main_L_d3_4_4` | `ConjectureL 3 4 4`（$d=3$ 开放情形 $(L_{4,4})$） | Hägele $d=3$ 开放情形 |
| 16 | `main_E_allDim_6_3` | `(d : ℕ) → ConjectureE d 6 3`（任意维无立方根 $(E_{6,3})$） | 全维 $S_{9,3}$ |
| 17 | `main_L_allDim_6_3` | `(d : ℕ) → ConjectureL d 6 3`（任意维 $(L_{6,3})$） | 全维 $S_{9,3}$ |
| 18 | `main_L_allDim_3_6` | `(d : ℕ) → ConjectureL d 3 6`（任意维 $(L_{3,6})$） | 全维 $S_{9,6}$ |
| 19 | `main_L_of_min_le_two` | `{d n m : ℕ} → min n m ≤ 2 → ConjectureL d n m` | Hägele Theorem 1(a) |
| 20 | `main_L_of_d_le_two` | `{d n m : ℕ} → d ≤ 2 → ConjectureL d n m` | Hägele Theorem 1(b) |

### 3.3 传递公理审计（Transitive Axiom Audit）

执行 `./scripts/verify_axioms.sh Main <20 项定理全名>`（见 `lean/Main-verification.log` 第 5–68 行），系统对每项导出声明依次核验定理存在性、模块来源、精确类型签名及 `#print axioms` 传递依赖闭包。审计结果为：
- 全部 **20 项定理**的传递公理集合**严格等于** Lean 标准经典逻辑基础三公理：
  `[propext, Classical.choice, Quot.sound]`
- **零 `sorry`（无 `sorryAx`）**，**零编译器信任公理（无 `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`）**，无任何自定义公理或外部未证假设。

---

## 4. 后续仍开放的数学前沿

综合前述理论证明边界与精确有理核验数据，精细 BMV 下界猜想在以下四个方向上仍属未解决的公开数学问题：

1. **任意谱（四特征值及以上，$d \ge 4$）的 $(E_{5,5})$ 与 $(L_{5,5})$**：
   本次工作已完整解决至多 $3$ 个互异特征值（从而涵盖任意 $d \le 3$）的 $(E_{5,5})$ 与 $(L_{5,5})$，并在离散四节点谱 $\{0, \frac{1}{4}, \frac{1}{2}, 1\}$ 上验证了中心双边路径（`centered_two_edge_paths`）4 块半正定核的精确可行性（`1024` 条有序路径等式，最大有理残差为 `0`，见 `frontier_beyond/grid_verification_exact.json`）；但面向任意 $d \ge 4$ 连续四点及更高维任意谱的完整证明尚未建立。

2. **全维 $m = 3$ 在 $n \in \{11, 13, 14, 15\}$ 及更高阶 $n$ 处的无条件证明**：
   目前任意维数无谱限制的 $(E_{n,3})$ 与 $(L_{n,3})$ 已在 $3 \le n \le 10$（外部既有工作）与 $n = 12$（本次工作无立方根 Gram–Cauchy 核）处获证，且 $d \le 3$ 下对全体 $n \ge 1$ 成立；但在 $d \ge 4$（四特征值及以上）时，紧邻 $n = 12$ 两侧的非 $3$ 倍数幂次 $n = 11$（$S_{14,3}$）、$n = 13$（$S_{16,3}$）、$n = 14$（$S_{17,3}$）以及更高阶倍数 $n = 15$（$S_{18,3}$）仍缺乏无条件的全谱半正定核分解。

3. **全维 $(E_{11,4})/(L_{11,4})$ 与 $(E_{12,4})/(L_{12,4})$（对应 $S_{15,4}$ 与 $S_{16,4}$）的连续全谱证明**：
   在 $m = 4$ 序列中，$n = 11$ 与 $n = 12$ 是介于 $n \le 10$ 与 $n \in \{13, 17\}$ 之间最小的全维未证缺口。如 `frontier_beyond/grid_verification_exact.json` 所示，针对离散四点谱网格（$(11,4)$ 在 $\{0, \frac{81}{256}, \frac{2401}{4096}, 1\}$ 上，$(12,4)$ 在 $\{0, \frac{1}{4}, \frac{1}{2}, 1\}$ 上），对顶点核（`opposite_vertices`，10 个半正定块）及对顶点加 Schur 核（`opposite_vertices_and_schur`，11 个半正定块，`256` 条有序路径等式）均已通过精确有理残差 `0` 验证，表明局部四点谱核结构确实存在，但对任意连续谱一致成立的符号代数证明仍待构造。

4. **一般参数 $(n, m)$ 与任意维数 $d$ 的统一解析证明**：
   现有的有理 Bernstein 展开与有限维 Gram–Cauchy $L D L^\top$ 证书均针对固定 $(n, m)$ 构造，多项式次数与路径组合规模随 $n, m$ 增长。能否发展不依赖逐例有限多项式分解的算子代数、矩阵单调函数或非交换积分表示方法，一举给出全体 $d \ge 4, n \ge 3, m \ge 3$ 的 $(L_{n,m})$ 或 $(E_{n,m})$ 统一解析证明，仍是该领域最核心的理论挑战。
