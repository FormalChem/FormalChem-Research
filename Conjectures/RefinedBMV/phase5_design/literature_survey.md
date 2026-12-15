# T5 Phase 5（一般阶 $m \ge 4$ 精细 BMV 猜想）文献与数学工具深度调研

## 0. 问题表述、当前前沿与既有障碍诊断

### 0.1 核心数学命题

设矩阵维数 $d \in \mathbb{N}_+$，$\mathrm{Herm}_d(\mathbb{C})$ 为 $d \times d$ 复 Hermitian 矩阵空间，$\mathrm{PSD}_d(\mathbb{C})$ 为半正定矩阵锥。对 $A \in \mathrm{PSD}_d(\mathbb{C})$ 及 $B \in \mathrm{Herm}_d(\mathbb{C})$（当 $m$ 为奇数时须进一步限制 $B \in \mathrm{PSD}_d(\mathbb{C})$），归一化词迹平均记为
$$\mathcal{W}_{n,m}(A, B) := \binom{n+m}{m}^{-1} \operatorname{Re}\operatorname{Tr}\big([t^m](A + tB)^{n+m}\big) = \frac{1}{\binom{n+m-1}{m-1}} \sum_{\substack{c_1 + \cdots + c_m = n \\ c_j \ge 0}} \operatorname{Re}\operatorname{Tr}\big(B A^{c_1} B A^{c_2} \cdots B A^{c_m}\big).$$
Phase 5 的研究对象对应 `REPORT.md` 第 0 节与 `REPORT_GENERAL_M.md` 第 0 节定义的三族精细 Bessis–Moussa–Villani（Refined BMV）下界不等式：

1. **均匀分布词强不等式 $(E_{n,m})$**：对 $m \ge 1, n \ge 1$，
   $$\mathcal{W}_{n,m}(A, B) \ge \operatorname{Tr}\big((A^{n/m} B)^m\big). \tag{$E_{n,m}$}$$
2. **指数下界猜想 $(L_{n,m})$**：对 $\alpha, \beta \in \mathrm{Herm}_d(\mathbb{C})$，取 $A = e^\alpha, B = e^\beta$，
   $$\mathcal{W}_{n,m}(e^\alpha, e^\beta) \ge \operatorname{Tr}\big(e^{n\alpha + m\beta}\big). \tag{$L_{n,m}$}$$
   由 Araki–Lieb–Thirring（ALT）不等式与 Lie–Trotter 乘积公式，$(E_{n,m}) \implies (L_{n,m})$，且由词平均对称性恒有 $(L_{n,m}) \iff (L_{m,n})$。
3. **连续极限不等式 $(\mathcal{C}_m)$**（取 $A = e^{H/n}$ 并令 $n \to \infty$）：对 $H \in \mathrm{Herm}_d(\mathbb{C})$ 及容许的 $B$，
   $$m!\,[t^m]\operatorname{Tr}\big(e^{H + tB}\big) \ge \operatorname{Tr}\big((e^{H/m} B)^m\big). \tag{$\mathcal{C}_m$}$$

在 $A$ 的特征基中，缺陷 $D := \text{左边} - \text{右边}$ 可表示为全部 $m$ 步闭合指标路径上的加权和，其对称核函数分别为：
- **有限阶核**：$W_{n,m}(a_1, \dots, a_m) = \dfrac{h_n(a_1, \dots, a_m)}{\binom{n+m-1}{m-1}} - \Big(\prod_{j=1}^m a_j\Big)^{n/m} \ge 0$；
- **连续极限核**：$W_{\infty, m}(h_1, \dots, h_m) = (m-1)!\,[h_1, \dots, h_m]\exp - \exp\!\Big(\dfrac{1}{m}\sum_{j=1}^m h_j\Big) \ge 0$，其中 $[h_1, \dots, h_m]\exp$ 为指数函数的 $(m-1)$ 阶差商（由 Hermite–Genocchi 公式等于单纯形 $\Delta_{m-1}$ 上 $\exp(\sum u_j h_j)$ 的积分）。

虽然逐路径核 $W \ge 0$，但闭路乘积 $\operatorname{Re}(B_{i_1 i_2}\cdots B_{i_m i_1})$ 符号不定，这是所有高阶情形的结构性困难。

### 0.2 Phase 5 待攻克的核心目标与第 1–7 轮已证明障碍

综合 `REPORT.md`（第 1 节）、`REPORT_PHASE4A.md`（全维全 $n$ 三次主定理已在 Lean 4.34.1 完成机器验证）与 `REPORT_GENERAL_M.md`（第 1、4、5 节），Phase 5 的核心未决前沿聚焦于四类目标：

- **目标一（全维四次）**：$d \ge 4$、任意 Hermitian $B$ 下的 $(E_{n,4})$（$n \ge 17$）与连续极限 $(\mathcal{C}_4)$（此前已证 $d=3$ 全 $n$ 及 $(\mathcal{C}_4)$，以及全维 $1 \le n \le 16$）。
- **目标二（三维五次全 $n$）**：$d = 3$、任意 $B \succeq 0$ 下的 $(E_{n,5})$（$n \ge 6$）与 $(\mathcal{C}_5)$，核心缺口在于负三角形相位 $\tau < 0$ 且比较量 $u_2 < u_1$ 的扇区。
- **目标三（高维五次 $(E_{5,5})$）**：$A$ 具有 $5$ 个及以上互异特征值（$d \ge 5$）时的 $(E_{5,5})$（此前 $d \le 3$ 已 Lean 验证，$d \le 4$ 四谱三角形已有精确证书）。
- **目标四（全维六次 $(E_{6,6})$）**：任意 Hermitian $B$ 下的全谱 $(E_{6,6})$（此前已证二元谱、三谱中带 $[1/16, 15/16]$ 及若干有限谱邻域）。

第 1–7 轮已经建立的**精确结构障碍**（仅排除特定证明路线，不否定不等式本身；所有数值搜索均未发现反例）为 Phase 5 划定了必须绕开的红线：

| 障碍来源 | 精确障碍结论 | 被排除的证明路线 | 仍开放的绕行空间 |
| :--- | :--- | :--- | :--- |
| 第 7 轮命题 12（`REPORT_GENERAL_M.md` §4.1） | 对 $F = h_6(x_0,\dots,x_5) - 462\prod x_i$ 与分母 $S^j = (\sum x_i)^j$（$j \le 3$），多项式半路径 Gram 锥 $\mathcal{K}_j$ 及合并类均不可行，存在精确整数分离泛函配对值 **$-5\,551\,938$** | 固定分母 $S^j$（$j \le 3$）的 $(E_{6,6})$ 多项式半路径 Gram 分解；结合 Collins–Dykema–Torres-Ayala（2010），亦排除无分母自由循环多项式 SOS | 非 $S^j$ 分母（成对 Cauchy/Stieltjes 分母、更高次或迹多项式分母）、非半路径全循环 ncSOS、非多项式积分核或直接迹论证 |
| 第 6 轮（`REPORT_GENERAL_M.md` §4.2） | 连续四次原始半路径核在固定锚点 $a=c=0$ 处的 $k\times k$ Taylor 矩阵含 $\lfloor k/2 \rfloor$ 个负特征值（有限 $n$ 核 $h_n(0,s,0,t)$ 含 $\lfloor(n+1)/2\rfloor$ 个负特征值） | 对原始半路径核作任何**一致有界秩**加性修正（含有限秩行列中心化） | **无界秩**正积分核（双曲/Stieltjes/Bochner Schur 乘子）与旋转平均锥 |
| 第 1 轮（`REPORT_GENERAL_M.md` §4.2–4.3） | 原始对核在 $(x,x,x,x)$ 与 $(x,y,x,y)$ 处 $2\times 2$ 子式恒负（最优零迹规范亦无效）；单个词迹可为负（Hillar–Johnson）；三色 BMV 系数可负；二块谱 pinching 自身过弱 | 逐词下界、多色 BMV 直接套用、丢弃余项的朴素 pinching | 保留并下界化 pinching 平面正测度余项；利用整体闭合路径相消 |
| 第 6–7 轮（`REPORT_GENERAL_M.md` §4.4） | $d=3$ 五次清分母图表在秩二实 PSD 输入上于 $n=6, 7$ 出现负 Newton 主元；固定 $(z_i, p_{ij})$ 纤维上的相位下端点未必由实秩 $\le 2$ 达到 | 要求单一未配对图表的全部 Newton 主元非负；固定不变量下的秩二归约 | 先做供体加权 AM–GM 吸收负项再检验主元（类比第 5 轮定理 1）；放开 $(z_i, p_{ij})$ 联合变分的极值秩分析 |
| 第 3 轮（`REPORT_GENERAL_M.md` §4.5） | $d=3$ 四次中比值 $\sup \rho = 1$（谱碰撞处达到），且任何正对角占优估计均失败 | 依赖谱一致正裕量 $1 - \rho \ge \varepsilon > 0$ 的松弛估计或正对角占优界 | 必须保留谱碰撞处的精确抵消结构（精确归一化或解析恒等式） |

---

## 1. 五大领域系统文献综述

### 1.1 Stahl–Eremenko–Heinävaara 积分与测度表示体系及多矩阵迹不等式

经典 BMV 猜想（Bessis–Moussa–Villani, 1975）断言：对 Hermitian $A$ 与 $B \succeq 0$，$t \mapsto \operatorname{Tr}(e^{A - tB})$ 是 $[0,\infty)$ 上正 Borel 测度的 Laplace 变换。Lieb 与 Seiringer（2004, `arXiv:math-ph/0210027`, *J. Stat. Phys.* 115:185–190）将其等价改写为多项式系数非负性 $[t^k]\operatorname{Tr}((A + tB)^p) \ge 0$（对一切 $A, B \succeq 0$）。该方向的解析武器已历经三代演进：

1. **第一代：Stahl（2013）与 Eremenko（2015）的黎曼面与 Cauchy 积分证明**
   - **Stahl（2013）**（`arXiv:1107.4875`, *Acta Math.* 211(2):255–290）与 **Eremenko（2015）**（`arXiv:1312.6003`, *Sb. Math.* 206(1):87–92）的简化证明不直接展开非交换词，而是通过预解式（resolvent）Cauchy 积分
     $$\operatorname{Tr}(e^{A - tB}) = \frac{1}{2\pi i} \int_\Gamma e^\lambda \operatorname{Tr}(\lambda I - A + tB)^{-1}\, d\lambda$$
     将特征值 $\lambda(t)$ 视为代数曲线对应的黎曼面 $\mathcal{R}$ 上的多值解析函数。通过构造黎曼面上的特定区域并沿枝切与边界变形积分围道，证明各叶上的复共轭贡献相消，剩余跳变密度在正实轴上逐点非负，从而直接构造出 Laplace 表示测度。
   - **Hansen（2006）**（`arXiv:math/0507018`, *J. Math. Phys.* 47:043504）则从算子单调递减函数出发，建立了一般迹函数 $t \mapsto \operatorname{Tr} f(A + tB)$ 的 Laplace 变换框架。
   - **对精细 BMV 的局限与启示**：Stahl–Eremenko 方法仅直接控制单参数线性矩阵束 $A + tB$ 的标量特征值分支，其输出是 $[t^m]\operatorname{Tr}(A+tB)^{n+m} \ge 0$（与零比较），尚不直接包含右侧非交换乘积项 $\operatorname{Tr}((A^{n/m}B)^m)$ 或 $\operatorname{Tr}(e^{n\alpha + m\beta})$。

2. **第二代：Heinävaara 迹联合谱测度（2025）与 2026 年测度/B-样条新进展**
   - **Heinävaara（2025）**（`arXiv:2310.03227`, *Invent. Math.* 239:505–526, *"Tracial joint spectral measures"*）取得了超越 Stahl 证明的结构性突破：对任意一对 Hermitian 矩阵 $A, B \in M_d(\mathbb{C})$，存在平面 $\mathbb{R}^2$ 上的**正 Borel 测度** $\mu_{A,B}$，且该测度在**原点之外（$\mathbb{R}^2 \setminus \{(0,0)\}$）唯一**（Prop. 3.9；因对一切 $k \ge 1$ 的齐次矩 $(ax+by)^k$ 在原点处为零，其连续部分支撑在联合数值域 $W(A, B) = \{(\langle v, Av\rangle, \langle v, Bv\rangle) : \|v\|=1\}$ 内），使得对一切实数 $x, y$ 与正整数 $k \ge 1$ 成立精确矩恒等式（Theorem 1.4）：
     $$\operatorname{Tr}\big((xA + yB)^k\big) = k(k+1) \int_{\mathbb{R}^2} (ax + by)^k \, d\mu_{A,B}(a, b).$$
     该定理直接推导出 Stahl 定理、高阶导数单调性（若 $f^{(k)} \ge 0$，则 $t \mapsto \operatorname{Tr} f(tA+B)$ 在偶数 $k$ 时对任意 Hermitian $A,B$ 有 $k$ 阶非负导数，奇数 $k$ 时对 $A \succeq 0$ 成立），并解决了 Schatten-$p$ 空间的 Ball–Carlen–Lieb 猜想。
   - 提取 $[x^n y^m]$ 系数即得精细 BMV 左侧词平均的**精确正测度双变量矩表示**：
     $$\mathcal{W}_{n,m}(A, B) = (n+m)(n+m+1) \int_{\mathbb{R}^2} a^n b^m \, d\mu_{A,B}(a, b).$$
     进一步对指数级数逐项求和并提取 $m![t^m]$，可得连续极限 $(\mathcal{C}_m)$ 左侧的平面正测度表示：
     $$m!\,[t^m]\operatorname{Tr}(e^{H + tB}) = \int_{\mathbb{R}^2} \big(a^2 + 2(m+1)a + m(m+1)\big) e^a b^m \, d\mu_{H,B}(a, b).$$
     （可直接在 $d=1$ 标量情形 $d\mu = r^{-1}(1-r)dr$ 沿线段 $r(h, b_0)$ 上分部积分验证恒等式精确无误。）
   - **2026 年紧密相关的三项测度方向新工作**：
     - **Rey-Bellet（2026）**（`arXiv:2611.03208`, *"A Stieltjes representation of order $p$ for $\operatorname{tr}[(A+tB)^{-p}]$: Heinävaara's measure, B-splines, and Stahl's theorem"*）：对 $A \succ 0, B \succeq 0, p \ge 1$ 证明 $\operatorname{Tr}[(A+tB)^{-p}] = \int (1+t\ell)^{-p} d\rho_p(\ell)$，其中正测度 $\rho_p$ 支撑于 $L = A^{-1/2}BA^{-1/2}$ 的谱区间上，且对整数 $p$ 其连续密度显式等于由 Heinävaara 测度导出的 Curry–Schoenberg B-样条之和。
     - **Păunescu–Rădulescu–Thom（2026）**（`arXiv:2611.23122`）：将 Heinävaara 迹联合谱测度推广至任意有限 von Neumann 代数，从而证明了无限维有限迹代数上的 BMV 猜想。
     - **Dinh（2026）**（`arXiv:2605.17782`）、**Dinh–Le–Vuong（2026）**（`arXiv:2610.31851`）与 **Dinh–Le–Ho（2026）**（`arXiv:2612.04952`）：在 Cha–Lee（`arXiv:2603.19927v6`）证伪精细 BMV 右侧上界之后，构造了谱 pinching $\mathcal{E}_A(B)$ 二阶缺陷的紧支撑**正平面测度** $\zeta_{A,B}$，给出精确恒等式
       $$\operatorname{Tr} f(xA + yB) - \operatorname{Tr} f(xA + y\mathcal{E}_A(B)) = y^2 \int_{\mathbb{R}^2} f''(xa + yb)\, d\zeta_{A,B}(a, b),$$
       其总质量为 $\frac{1}{2}\|B - \mathcal{E}_A(B)\|_2^2$；取 $f(z) = z^{n+m}$ 即得 $\mathcal{W}_{n,m}(A, B) = \operatorname{Tr}(A^n \mathcal{E}_A(B)^m) + m(m-1)\int a^n b^{m-2} d\zeta_{A,B}(a,b)$。
   - **同期负向/刚性结果（确认不可走的捷径）**：**Garbe–Wei（2026）**（`arXiv:2605.02314`）完整刻画了单个矩阵词的谱正性与迹正性，确认非对称单个词不具备普遍正性（呼应 Hillar–Johnson 2005, `arXiv:math/0511411`）；**Damase–Khare（2026）**（`arXiv:2611.37945`）证明 Hurwitz 词和矩阵 $S_{m,l}(A,B)$ 对一切 $m \ge l$ 保持算子半正定当且仅当 $AB = BA$，排除了在算子 Loewner 序层面直接加强 $(E_{n,m})$ 的可能。

3. **第三代：多矩阵 Golden–Thompson / ALT / 复插值迹不等式体系**
   - **经典基石**：**Lieb–Thirring（1976）**与 **Araki（1990）**（*Lett. Math. Phys.* 19:167–170）建立的 ALT 不等式 $\operatorname{Tr}((A^{1/2}BA^{1/2})^{rp}) \le \operatorname{Tr}((A^{r/2}B^r A^{r/2})^p)$（$r \ge 1$），以及 **Hiai–Petz（1993）**（*Linear Algebra Appl.* 181:153–185）互补 Golden–Thompson 不等式 $\operatorname{Tr} e^{A+B} \ge \operatorname{Tr}(e^{pA/2} e^{pB} e^{pA/2})^{1/p}$（$p \to 0$ 恢复对数均值，与 $(L_{n,m})$ 同侧但为单因子乘积而非词平均）和 **Audenaert（2008）**（`arXiv:math/0701129`）、**Audenaert（2012）**（`arXiv:1109.3057`）、**Audenaert–Datta（2015）**（`arXiv:1310.7178`）对 ALT 与 McCarthy/Rényi 迹不等式的推广。
   - **多矩阵复插值突破**：**Sutter–Berta–Tomamichel（2017）**（`arXiv:1604.03023`, *Commun. Math. Phys.* 352(1):37–58, *"Multivariate Trace Inequalities"*）结合 Stein–Hirschman 复插值定理与渐近谱 pinching，将 Golden–Thompson 与 ALT 推广至任意 $k$ 个矩阵（含精确四矩阵 Golden–Thompson 扩展与旋转相位积分），**Berta–Sutter–Walter（2023，2018 预印本）**（*Commun. Math. Phys.* 401:1807–1830）将其推广至量子 Brascamp–Lieb 对偶，**Carlen–Lieb（2008）**（*Lett. Math. Phys.* 83:107–126）给出 Minkowski 型迹凹凸性。
   - **关键联系**：Sutter–Berta–Tomamichel 的复插值技术能将形如 $\operatorname{Tr}((e^{H/m}B)^m)$ 的均匀旋转幂与带复相位旋转的算子积 $\int \beta_0(t)\operatorname{Tr}(\prod e^{(1+it)H_j}) dt$ 联系起来，提供了独立于多项式核分解的**纯解析无维数工具**。

---

### 1.2 非多项式、有理、双曲与算子单调 Schur 乘子核分解

针对有限维与连续极限中的多变量差商核，矩阵分析中有一套高度成熟的 **Schur 乘子正性、无穷可分矩阵（infinitely divisible matrices）与 Pick/Stieltjes/Loewner 核理论**：

1. **无穷可分矩阵与双曲正定核（Horn, Bhatia, Kosaki, Hiai）**
   - **Horn（1969）**（*Trans. Amer. Math. Soc.* 136:269–286）与 **Bhatia（2006）**（*Amer. Math. Monthly* 113(3):221–235）、**Bhatia（2007）**（*Positive Definite Matrices*, Princeton Univ. Press）系统建立了 entrywise（Hadamard/Schur）无穷可分矩阵的刻画：$[a_{ij}]$ 无穷可分当且仅当 $[\log a_{ij}]$ 条件半正定（conditionally positive definite）。
   - **Hiai–Kosaki（2003）**（*Means of Hilbert Space Operators*, Springer LNM 1820）与 **Bhatia–Kosaki（2007）**（*Linear Algebra Appl.* 424:36–54, *"Mean matrices and infinite divisibility"*）证明了大量来自算子平均（算术、几何、对数、Heinz、Heron、幂差均值）的比值核在取对数变量 $x_i = \log \lambda_i$ 后化为双曲函数差核，并给出了精确正定与无穷可分判据。
   - **Kosaki（2008）**（*J. Funct. Anal.* 254(1):84–108）、**Kosaki（2011）**（*Mem. Amer. Math. Soc.* 212(997)）与 **Kosaki（2022）**（*Int. J. Math.* 33(7):2250050）系统刻画了下列双曲核的正定性与无穷可分性（以下统一取 Fourier 变换约定 $\widehat{f}(\xi) = \int_{-\infty}^{\infty} e^{i\xi t} f(t)\,dt$，由 Bochner 定理与留数计算给出正定边界）：
     - 倒数双曲余弦与双曲正弦核：$\dfrac{1}{\cosh(c t)}$（对任意 $c > 0$，Fourier 变换为 $\dfrac{\pi}{c\cosh(\pi\xi/(2c))} > 0$）与 $\dfrac{x}{\sinh(x)}$（Fourier 变换为 $\dfrac{\pi^2}{2\cosh^2(\pi\xi/2)} > 0$，在 $(2\pi)^{-1}\int$ 归一化下为 $\dfrac{\pi}{4\cosh^2(\pi\xi/2)} > 0$），二者均严格正定且无穷可分；
     - 双参数双曲组合核：$\dfrac{\sinh(ax)\cosh(bx)}{\sinh(x)}$（对 $a > 0, b \ge 0, a+b \le 1$，正定当且仅当 $b \le 1/2$）；
     - 移位广义余弦核 $\dfrac{1}{\cosh(at)(\cosh t + \beta)}$ 的精确正定边界（**勘正**：初稿曾误称该核对全部 $a \ge 0, \beta > -1$ 正定，该全参数断言**不成立**）：
       - 当 $a = 0$ 时，$f_\beta(t) = \dfrac{1}{\cosh t + \beta}$ 在 $\beta \in (-1, 1]$ 上正定、在 $\beta > 1$ 上**不正定**。具体而言：取 $\beta = \cos\theta \in (-1, 1)$（$\theta \in (0, \pi)$）时，$\widehat{f_\beta}(\xi) = \dfrac{2\pi\sinh(\theta\xi)}{\sin\theta\sinh(\pi\xi)} > 0$；极限情形 $\beta = 1$ 给 $f_1(t) = \dfrac{1}{2\cosh^2(t/2)}$，其 Fourier 变换为 $\widehat{f_1}(\xi) = \dfrac{2\pi\xi}{\sinh(\pi\xi)} > 0$。故对一切 $a \ge 0$ 与 $\beta \in (-1, 1]$，乘积 $\dfrac{1}{\cosh(at)(\cosh t + \beta)}$ 作为两个正定函数（$\dfrac{1}{\cosh(at)}$ 与 $\dfrac{1}{\cosh t + \beta}$）的逐点乘积严格正定。
       - 当 $\beta > 1$（写为 $\beta = \cosh\alpha, \alpha > 0$）时，$\cosh t + \beta = 0$ 在 $|\operatorname{Im} t| = \pi$ 处具有非零实部根 $t = \pm \alpha + i\pi(2k+1)$，致使 $a = 0$ 时的 Fourier 变换 $\widehat{f_\beta}(\xi) = \dfrac{2\pi\sin(\alpha\xi)}{\sinh\alpha\sinh(\pi\xi)}$ 在实轴上无限次变号，因此 $f_\beta$ 对所有 $\beta > 1$ 均非正定（对 $a > 0, \beta > 1$ 则取决于参数 $(a, \beta)$ 的具体区域，并非对一切 $a \ge 0, \beta > -1$ 成立）。精确有理反例：取 $a = 0, \beta = 10$，节点 $t_0 = 0, t_1 = \log 2, t_2 = 2\log 2$（对应 $\cosh 0 = 1,\ \cosh(\log 2) = 5/4,\ \cosh(2\log 2) = 17/8$），核矩阵为 $K = \begin{pmatrix} 1/11 & 4/45 & 8/97 \\ 4/45 & 1/11 & 4/45 \\ 8/97 & 4/45 & 1/11 \end{pmatrix}$，对向量 $v = (1, -2, 1)^\top$ 精确算得 $v^\top K v = -\dfrac{34}{48015} < 0$。
       - **Phase 5 使用范围说明**：上述移位广义余弦核未进入 Phase 5 任何 Lean 4 形式化定理或已认证数学证明。
   - **Bhatia–Sano（2009, 2010）**（*Math. Ann.* 344:703–716; *Positivity* 14:421–430）、**Hiai（2010）**（*Interdiscip. Inform. Sci.* 16:139–248）与 **Hiai–Sano（2012）**（`arXiv:1007.2478`, *J. Math. Soc. Japan* 64(2):343–364）刻画了算子单调/算子凸函数（具有 Stieltjes/Pick 积分表示）对应的 Loewner 矩阵 $L_f(\lambda_i, \lambda_j) = \frac{f(\lambda_i)-f(\lambda_j)}{\lambda_i-\lambda_j}$ 与 Kwong 矩阵 $K_f(\lambda_i, \lambda_j) = \frac{f(\lambda_i)+f(\lambda_j)}{\lambda_i+\lambda_j}$ 的半正定性、条件负定性与无穷可分性（例如对 $f(t) = t^r, 0 \le r \le 1$，$K_f$ 无穷可分）。

2. **多重算子积分（MOI）与高阶 Fréchet 导数 / Koplienko 谱移函数**
   - 连续极限 $(\mathcal{C}_m)$ 的左侧 $m![t^m]\operatorname{Tr}(e^{H+tB})$ 正是泛函 $H \mapsto \operatorname{Tr}(e^H)$ 在方向 $B$ 上的 $m$ 阶 Fréchet 导数，在多重算子积分（Multiple Operator Integrals, MOI）理论中表示为 $(m-1)$ 阶指数差商 $\exp^{[m-1]}(h_1, \dots, h_m)$ 对应的多线性 Schur 乘子（Peller；**Potapov–Skripka–Sukochev 2013**, `arXiv:0912.3056`, *Invent. Math.* 193:501–538）。
   - **重要负面核查（排除错误方向）**：Potapov–Skripka–Sukochev（2013）解决了高阶 Koplienko 谱移函数 $\eta_m$ 的存在性与 $L^1$ 可积性，但在 $m \ge 3$（含 $m = 3, 4$）时，$\eta_m$ **不再具有一致定号性**（不同于一阶 Krein 谱移 $\eta_1$ 与二阶 Koplienko 谱移 $\eta_2 \ge 0$）。因此，不能寄希望于通过高阶 Koplienko 谱移函数的逐点非负性来直接证明 $(\mathcal{C}_4)$ 或 $(\mathcal{C}_m)$。

3. **连续四次核的对顶点双曲分裂恒等式（直接连接上述理论与 $(\mathcal{C}_4)$）**
   - 利用 Hermite–Genocchi 公式 $6[h_0, h_1, h_2, h_3]\exp = 6\int_{\Delta_3} e^{\sum_{r=0}^3 u_r h_r}\, du$，做对顶点配对变量替换 $s = u_0 + u_2 \in [0,1]$，$u_0 = s\theta_1, u_2 = s(1-\theta_1)$，$u_1 = (1-s)\theta_2, u_3 = (1-s)(1-\theta_2)$（Jacobian 精确为 $s(1-s)$），直接得到**精确对顶点双曲积分恒等式**：
     $$6[h_0, h_1, h_2, h_3]\exp = 6 \int_0^1 s(1-s)\, e^{\frac{s}{2}(h_0+h_2) + \frac{1-s}{2}(h_1+h_3)} \cdot \frac{\sinh\!\big(\frac{s}{2}(h_0-h_2)\big)}{\frac{s}{2}(h_0-h_2)} \cdot \frac{\sinh\!\big(\frac{1-s}{2}(h_1-h_3)\big)}{\frac{1-s}{2}(h_1-h_3)}\, ds.$$
   - 该恒等式精确揭示了两层几何结构：其一，当 $s = 1/2$ 时指数前因子恰好等于右侧目标 $e^{(h_0+h_1+h_2+h_3)/4}$；其二，因子 $\frac{\sinh(c\Delta)}{c\Delta}$ 本身不是正定核（它是正定核 $\frac{c\Delta}{\sinh(c\Delta)}$ 的倒数），这与第 6 轮证明原始连续半路径核存在无界多个负特征值完全吻合，同时也直接指明了用 **Kosaki 双曲倒数正定核**作为无界秩分母乘子的自然构造方式。

---

### 1.3 非交换平方和（ncSOS）、迹 Positivstellensatz 与已知次数障碍

自由实代数几何与非交换优化领域围绕 BMV 猜想积累了完整的代数证书与障碍理论：

1. **经典 BMV 词和的无分母循环平方和（SOHS）边界**
   - **Hägele（2007）**（`arXiv:math/0702217`, *J. Stat. Phys.* 127(6):1167–1171）与 **Landweber–Speer（2009）**（`arXiv:0711.0672`, *Linear Algebra Appl.* 431(8):1317–1324）通过显式循环重排给出低阶 $S_{p,k}(A, B)$ 的非负性证明（覆盖 $p \le 7$ 及部分高阶情形）。
   - **Klep–Schweighofer（2008a）**（`arXiv:0710.1074`, *J. Stat. Phys.* 133:739–760, *"Sums of Hermitian squares and the BMV conjecture"*）将 Lieb–Seiringer 命题转化为自由代数中模换位子的 Hermitian 平方和（SOHS）半定规划，证明了 $p \le 13$ 的 BMV 系数非负性，同时首次给出**反例**说明并非每个对一切对称矩阵迹非负的非交换多项式都能表示为 SOHS 加换位子。
   - **Klep–Schweighofer（2008b）**（`arXiv:math/0607615`, *Adv. Math.* 217(4):1816–1837）进一步将迹正性与 Connes 嵌入猜想联系起来。
   - **Burgdorf（2011）**（`arXiv:0802.1153`, *Linear Multilinear Algebra* 59(1):1–9）、**Collins–Dykema–Torres-Ayala（2010）**（`arXiv:0905.0420`, *J. Stat. Phys.* 139:779–799）与 **Cafuta–Klep–Povh（2012）**（`arXiv:1102.4859`, *SIAM J. Optim.* 22(2):363–383）完整划定了无分母循环 SOHS 对 $S_{p,k}(X^2, Y^2)$ 的**失效边界**：
     - $p$ 为奇数且 $5 \le k \le p-5$，或 $p \ge 13$ 奇且 $k=3$，或 $(p,k) = (9,3)$；
     - $p$ 偶、$k$ 奇且 $3 \le k \le p-3$；
     - $p, k$ 均为偶数且 $6 \le k \le p-10$（唯一例外 $(16, 8)$ 经后续研究处理），且特别地对 $(p,k) = (12, 6)$（即与 $(E_{6,6})$ 同阶的 $S_{12,6}(X^2, Y^2)$），无分母自由循环 SOHS 证书不存在。
   - **专著综述**：**Burgdorf–Klep–Povh（2016）**（*Optimization of Polynomials in Non-Commuting Variables*, SpringerBriefs in Mathematics, DOI `10.1007/978-3-319-33338-0`）系统总结了 ncSOS、迹矩问题与 Putinar 型非交换松弛层次。

2. **超越无分母半路径锥的新一代迹 Positivstellensatz（2017–2023）**
   - **迹多项式优化层次（Trace-Polynomial SOS）**：**Klep–Magron–Volčič（2022）**（`arXiv:2006.12510`, *Ann. Henri Poincaré* 23:67–100, *"Optimization over trace polynomials"*）不再仅限于单迹 $\operatorname{Tr}(f)$ 的线性组合，而是系统建立了包含**迹乘积项** $\operatorname{Tr}(p_i^* p_i)\operatorname{Tr}(q_i^* q_i)$ 及约束二次模的迹多项式 Putinar/Lasserre 层次，证明了紧半代数集上的渐近收敛性。对于精细 BMV，这意味着引入正定标量乘子（如 $\operatorname{Tr}(A^r)$ 或对称迹不变量）构成**有理迹多项式证书**在理论上是完备的。
   - **有理迹 Positivstellensatz 与显式分母**：**Klep–Pascoe–Volčič（2017）**（`arXiv:1703.06951`, *J. Lond. Math. Soc.* 95(2):613–632）建立了正则非交换有理函数的正性理论；**Klep–Scheiderer–Volčič（2022）**（`arXiv:2205.05959`, *"Globally trace-positive noncommutative polynomials and the unbounded tracial moment problem"*）利用无界迹矩问题证明了全局迹正多项式在系数 $\ell_1$ 范数下可由 SOHS 加换位子逼近，并对非紧域给出含显式分母（如 $(1+x_j^2)^k$ 等单变量/结构化正则分母）的有理迹正性表示。
   - **与第 7 轮障碍（$-5\,551\,938$）的精确对照**：第 7 轮命题 12 排除了 $(E_{6,6})$ 在**对顶点半路径锥**上仅使用单一总和分母 $S^j$（$j \le 3$）的表示；而上述文献表明，跳出该障碍有三条严格代数路径：（i）改用**成对 Cauchy/Laplace 可分分母** $\prod (x_i + x_j)^{-1}$ 或高次对称分母；（ii）从仅含长度 3 半路径的限制锥提升至**完整循环换位子空间上的高次 ncSOS**；（iii）采用 Klep–Magron–Volčič 意义下的**迹多项式乘子**与有理分母。

---

### 1.4 维数约化、极值秩与谱投影理论

在矩阵迹不等式研究中，能否将任意维数 $d$ 约化到低维或低秩极值点，是决定研究策略的关键分水岭：

1. **Barvinok–Pataki 极值秩界与矩阵矩锥 Carathéodory 定理**
   - **Barvinok（1995）**（*Discrete Comput. Geom.* 13:189–202, DOI `10.1007/BF02574051`）与 **Pataki（1998）**（*Math. Oper. Res.* 23(2):339–358, DOI `10.1287/moor.23.2.339`）证明了半定锥 $\mathcal{S}_d^+$ 与余维数为 $k$ 的仿射子空间相交所得谱面体（spectrahedron）的任意极值点满足 $\frac{r(r+1)}{2} \le k$，即极值秩仅受约束数控制而与环境维数 $d$ 无关。
   - **对固定秩 $B$ 的 $A$-谱 Carathéodory 维数约化**：若固定 $B$ 的秩 $\operatorname{rank}(B) = r$（记 $B = V \Lambda_r V^*$，其中 $V \in \mathbb{C}^{d \times r}$），则 $\mathcal{W}_{n,m}(A, B)$ 与 $\operatorname{Tr}((A^{n/m}B)^m)$ 完全由 $r \times r$ 矩阵矩序列 $M_k := V^* A^k V = \sum_i a_i^k (V^* P_i V)$（$0 \le k \le n$，外加 $V^* A^{n/m} V$）决定。由于每个 $V^* P_i V$ 是 $r \times r$ 半正定矩阵，$(M_0, \dots, M_n, M_{n/m})$ 位于维数不超过 $(n+2)r^2$ 的实向量空间中由秩一 PSD 矩阵生成锥的凸包内；由经典 **Carathéodory 定理**，任何此类矩阵矩元组均可由不超过 $O(n r^2)$ 个互异特征值的 $A$ 精确实现，与环境维数 $d$ 无关。
   - **秩一 $B$ 对一切 $(d, n, m)$ 逐项成立的初等定理**：当 $B = vv^*$ 为秩一半正定矩阵（$\|v\|=1$）时，令随机变量 $X$ 取值于 $A$ 的特征值且概率为 $|v_i|^2$。则每条合成路径给出 $\operatorname{Tr}(B A^{c_1}\cdots B A^{c_m}) = \prod_{j=1}^m \mathbb{E}[X^{c_j}]$。由 Hölder 不等式，$c \mapsto \log \mathbb{E}[X^c]$ 在 $c \ge 0$ 上为凸函数，故对**每一条**满足 $\sum_{j=1}^m c_j = n$ 的合成均有
     $$\prod_{j=1}^m \mathbb{E}[X^{c_j}] \ge \big(\mathbb{E}[X^{n/m}]\big)^m = \operatorname{Tr}\big((A^{n/m} B)^m\big).$$
     即秩一 $B$ 甚至无需对合成取平均即逐项成立。

2. **为何一般任意维 $d$ 抵抗向 $d = 3$ 的朴素提升**
   - 当 $\operatorname{rank}(B)$ 随 $d$ 增长时，$B$ 可同时耦合全部 $d$ 个特征空间，且四次及以上缺陷关于 $B$ 是 $m$ 次非凸齐次多项式（而非关于 $B$ 的线性泛函），因此 $B \succeq 0$ 锥的极值射线（秩一矩阵）不能线性凸组合出任意 $B$ 上的最小值。
   - 这一理论判断与本仓数值证据一致：`REPORT.md` 表 2.1 显示在 $d = 4, 5, 6$ 上多个参数对的最小非交换相对裕度在秩 $3$ 或秩 $4$ 复矩阵处取得；第 7 轮 §4.4 更进一步在 $d = 3$ 五次固定不变量纤维上证明最小值可由满秩矩阵而非秩二矩阵取得。
   - **有效边界**：因此，维数约化不适合作为「把 $d \ge 4$ 四次直接归约到 $d = 3$」的唯一支柱，但对两类问题极具威力：（i）在固定 $d = 3$ 的五次问题中，结合**自由变分下的边界/秩二极值分析**与**带供体配对的 Pólya/Newton 分段证书**（**Powers–Reznick 2001**, *J. Pure Appl. Algebra* 164(1–2):221–229, DOI `10.1016/S0022-4049(00)00155-9`，给出 Pólya 正单纯形乘子次数的定量界）；（ii）对低秩 $B$（如 $\operatorname{rank}(B) = 2$ 或 $3$）建立任意维 $d$ 的无条件定理，作为高维一般情形的探针与基准。

---

### 1.5 紧凑、低 `.olean` 开销的 Lean 4 多项式正性与 SOS 形式化实践

对比本仓 `REPORT_PHASE4A.md` 与 `REPORT.md` 的工程实测可见显著反差：Phase 4A 因将 10,818 个有限盒点展开为 14,481 个独立 `.lean` 文件，顶层构建与审计峰值内存达 $5.8$–$7.0\,\mathrm{GiB}$、累计编译耗时逾 $34\,000\,\mathrm{s}$；而 `AllDimBreakthroughs.lean` 以单一文件、解析 $LDL^\top$ 证书验证 $(E_{12,3})$ 与 Hermitian $(E_{4,4})$，仅耗时 $72\,\mathrm{s}$。近期 Lean 4 社区与文献形成了四项已被验证的紧凑化最佳实践：

1. **有理 $LDL^\top$ 无平方根 SOS 证书与 `leanprover/sos` 范式**
   - **`leanprover/sos`**（Lean Prover Community / Scott Morrison, 2026, `https://github.com/leanprover/sos`）将 John Harrison 的非线性实算术 SOS 决策过程移植至 Lean 4，采用外部 SDP 求解器生成有理化 Gram 矩阵与精确有理 $LDL^\top$ 分解（$\sum c_i p_i^2, c_i \in \mathbb{Q}_{\ge 0}$），再通过 `sos_witness` 冻结证书并由单一可验证内核归约（`decide`）检验，彻底避免编译期重复调用外部求解器。
   - **Magron–Safey El Din（2018）**（`arXiv:1805.02201`, *ACM Commun. Comput. Algebra* 52(2):34–37, `RealCertify`）确立了精确有理化与混合符号-数值 SOS/Putinar 证书生成的标准流程（带严格扰动边界的有理投影）。

2. **可计算稀疏多项式反射（Proof by Reflection）替代巨量分文件定理**
   - **Shen–Guo–Liu–Zhi（2026）**（`arXiv:2604.13514`, *"Automated Tactics for Polynomial Reasoning in Lean 4"*）指出了 Mathlib 默认 `MvPolynomial` 不可计算导致内核归约开销巨大的根源，并通过外部 CAS 生成证书 + 轻量级可计算多项式结构（如 `CMvPolynomial` / 稀疏单项式列表与 Horner 展开）在 Lean 4 内核内验证恒等式，显著压低证明项体积与 `.olean` 膨胀（相比已弃用的 Lean 3 `polyrith`，该路线不依赖外部在线服务且证书完全自包含）。
   - **LeanCert**（`https://github.com/alerad/leancert`）针对含超越函数（`exp`, `log`）的局部区间与连续极限不等式（如 $(\mathcal{C}_4)$ 的解析尾估计），提供了经验证的实区间算术基础设施；同时 Lean 4.22+ 核心内置的 `grind` 与 `grobner` 进一步降低了小规模代数桥接引理的样板代码量。

3. **保持严格三公理信任基（零 `native_decide`）的反射架构要点**
   - 本仓要求全部形式化结果保持 `[propext, Classical.choice, Quot.sound]` 三公理闭包、严禁 `native_decide`。因此，在 Phase 5 形式化任何高阶结果时，应遵循「**一核多数据**」原则：编写一个精简的、带严格 soundness 证明的稀疏多项式/Bernstein/Putinar 分裂树检验器（单一模块），利用二面体与循环群对称性将证书压缩至商空间轨道（$m=4$ 约压缩 $8\times$，$m=6$ 约压缩 $12\times$），再以扁平整数/有理数组承载证书载荷，避免每网格点生成独立定理与 `.lean` 文件。

---

## 2. 文献工具族到 Phase 5 精确目标的映射矩阵

| 文献工具族 | 代表文献 | 目标一：全维四次 $(E_{n,4})/(\mathcal{C}_4)$ | 目标二：$d=3$ 五次 $n\ge 6$ 与 $(\mathcal{C}_5)$ | 目标三：高维 $(E_{5,5})$（$d\ge 5$） | 目标四：全维 $(E_{6,6})$（Hermitian $B$） | 形式化适配性（Lean 4） |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **A. 双曲/Stieltjes 无穷可分 Schur 乘子核** | Bhatia–Kosaki (2007), Kosaki (2008/2011/2022), Hiai–Kosaki (2003), Bhatia–Sano (2009) | **极高**：对顶点双曲分裂恒等式直指 $(\mathcal{C}_4)$ 与大 $n$ 一致核，直接绕开第 6 轮有界秩障碍 | 中：奇数阶缺少偶数对顶点配对，需中心 $B$ 加权 | 中高：可构造中心 $B$ 加权的 Cauchy/Stieltjes 无界秩核 | **高**：用成对 Cauchy/Stieltjes 分母取代 $S^j$，绕开第 7 轮障碍 | 极佳：解析恒等式短，无需巨量网格 |
| **B. 迹联合谱测度 + B-样条 + 复插值** | Heinävaara (2025), Rey-Bellet (2026), Dinh–Le–Vuong (2026), Sutter–Berta–Tomamichel (2017) | **高**：有望建立与 $d, n$ 无关的直接 $(L_{n,4})$ 或 $(\mathcal{C}_4)$ 证明 | 高：直接给出 $m![t^m]\operatorname{Tr} e^{H+tB}$ 正测度表示，避开 Newton 主元符号问题 | 高：完全与维数 $d$ 无关 | 高：平面测度在偶数 $m$ 下自动适应任意 Hermitian $B$ | 中：解析框架需先形式化测度/复插值引理（可先出等级 B 严格解析证明） |
| **C. 广义有理/全循环 ncSOS 与迹多项式优化** | Klep–Schweighofer (2008), Burgdorf–Klep–Povh (2016), Klep–Magron–Volčič (2022), Klep–Scheiderer–Volčič (2022) | 中高：可继续推进有限阶 $n \ge 17$ 并探索 $(x_i+x_j)^{-1}$ 统一有理核 | 低中：$d=3$ 全 $n$ 需参数化 $n$，纯固定阶 SDP 不足 | **高**：结合 $B=Y^2$ 约束的迹 Putinar 层次是 $d\ge 5$ $(E_{5,5})$ 最直接工具 | **极高**：非 $S^j$ 分母与全循环/迹多项式 SOS 精准绕开 `-5,551,938` | 极佳：精确有理 $LDL^\top$ 可直接接入紧凑反射校验器 |
| **D. 极值秩、供体 AM–GM 吸收与分段 Pólya/Newton** | Barvinok (1995), Pataki (1998), Powers–Reznick (2001) | 低中：固定低秩 $B$ 可得 Carathéodory 约化，但无法朴素提升至满秩高维 $B$ | **极高**：针对 $u_2 < u_1$ 扇区引入供体 AM–GM 吸收负项 + 联合变分极值秩分析 | 中：可先打通任意维低秩 $B$（如 $\operatorname{rank}(B) \le 3$）情形 | 低中：对三谱端部区间 $(0, 1/16)$ 与 $(15/16, 1)$ 吹开有效 | 高：一旦化为有限个有理/整数数组或分裂树，可用单一反射器验证 |
| **E. 紧凑反射 Lean 4 证书架构** | `leanprover/sos` (2026), Shen–Guo–Liu–Zhi (2026), Magron–Safey El Din (2018), `LeanCert` | 支撑全维 $(E_{n,4})$（$1\le n\le 16$ 及后续）单文件快速形式化 | 支撑第 5 轮型/新五次证书的低内存形式化 | 支撑四谱/全谱 $(E_{5,5})$ 证书压缩 | 支撑有理 $LDL^\top$ 证书零膨胀验证 | 核心基础设施 |

---

## 3. Phase 5 Track 5A 优选数学攻击假设（按优先级排序，互不冗余）

以下五条假设严格针对不同数学机制设计，彼此不存在路线重复，且每一条均明确指出了绕开第 6–7 轮障碍的机理与 Track 5A 首个可证伪的轻量级检验实验。

### 排名 1：基于对顶点双曲/Cauchy–Stieltjes 无界秩 Schur 乘子核的全维连续四次 $(\mathcal{C}_4)$ 与大 $n$ 四次 $(E_{n,4})$ 攻击

- **主攻目标**：全维、任意 Hermitian $B$ 下的连续极限 $(\mathcal{C}_4)$ 及全体 $n \ge 17$ 的 $(E_{n,4})$。
- **核心数学构造**：
  1. 以第 1.2 节导出的精确对顶点双曲分裂恒等式为起点，在变量 $a = (h_0, h_2)$、$b = (h_1, h_3)$ 上分析旋转平均缺陷核
     $$\widetilde{W}_{\text{cont}}(h_0, h_1, h_2, h_3) := 6[h_0, h_1, h_2, h_3]\exp - e^{(h_0+h_1+h_2+h_3)/4}.$$
  2. 考察三类**无界秩正定分母乘子**（均保持对顶点半路径锥的半正定性，且对任意维数 $d$ 一致有效）：
     - **Kosaki 双曲乘子**：乘以 $\Phi_\alpha(h_0-h_2, h_1-h_3) = \dfrac{1}{\cosh(\alpha(h_0-h_2))\cosh(\alpha(h_1-h_3))}$ 或 $\dfrac{\alpha(h_0-h_2)}{\sinh(\alpha(h_0-h_2))}\cdot\dfrac{\alpha(h_1-h_3)}{\sinh(\alpha(h_1-h_3))}$（二者均由 Kosaki 2008/2011 保证正定且无穷可分）；
     - **高斯热核 / Bochner 乘子**：乘以 $\exp\!\big(-\tau[(h_0-h_2)^2 + (h_1-h_3)^2]\big)$（其逆操作对应高斯卷积）；
     - **有限 $n$ 阶的成对 Cauchy/Stieltjes 分母**：用 $\prod_{r=0}^3 (x_r + x_{r+1})^{-1} = \int_{\mathbb{R}_+^4} \exp(-\sum t_r (x_r + x_{r+1}))\,dt$ 或对角对分母 $(x_0 + x_2)^{-p}(x_1 + x_3)^{-p}$ 取代此前在 $n \to \infty$ 时退化的单一总和分母 $S^{-1}$。
  3. 检验在引入上述无界秩正定核（加上旋转平均分配函数 $\theta(h_0, h_1, h_2, h_3) + \theta(h_1, h_2, h_3, h_0) = 1$）后，修正对顶点核能否在整个 $(h_0, h_1, h_2, h_3) \in \mathbb{R}^4$ 上成为条件/绝对正定积分核。
- **如何绕开第 6–7 轮障碍**：
  - 第 6 轮 §4.2 仅证明原始连续半路径核的负特征值个数无界，排除了**有界秩**加性修正；上述双曲与 Cauchy–Stieltjes 乘子均为**无穷秩**（全谱正定）积分核，完全不在第 6 轮排除范围内。
  - 同时，第 6 轮明确指出**旋转平均锥的对偶障碍尚未存在**，因此联合优化旋转分配 $\theta$ 与无界秩正定乘子具有清晰可行空间。
- **Track 5A 首个可证伪检验**：在 $k = 5, 6, 8$ 个等距与非均匀对数谱节点（例如 $\{0, 1, \dots, k-1\}$ 与指数分级谱 $\{0, 1, 4, 16, 64\}$）上，用数值 SDP 求解带 Kosaki 核 $\frac{1}{\cosh(\alpha\Delta)}$ 或成对 Cauchy 核加权的旋转平均对顶点分解，检验最小特征值是否一致转正且不随节点数 $k$ 恶化；若在 $k \le 8$ 上可行，则提取解析连续核函数并用 Bochner/Stieltjes 积分给出任意维无条件证明。

---

### 排名 2：超越 $S^j$ 半路径锥的广义有理/全循环 ncSOS 与迹多项式分解（专攻 $(E_{6,6})$ 与高维 $(E_{5,5})$）

- **主攻目标**：任意维、任意 Hermitian $B$ 下的 $(E_{6,6})$，以及 $d \ge 5$ 的全谱 $(E_{5,5})$。
- **核心数学构造**：
  1. 针对 $(E_{6,6})$ 的目标 $F = h_6(x_0,\dots,x_5) - 462\prod_{i=0}^5 x_i$，沿三条严格越出第 7 轮锥边界的方向构造扩展证书：
     - **方向 2a（成对 Cauchy / 边和分母半路径锥）**：以 $\prod_{i=0}^5 (x_i + x_{i+1})$ 或三对顶点和 $(x_0+x_3)(x_1+x_4)(x_2+x_5)$（甚至 $S^4$ 与混合分母 $S \cdot e_2(x)$）清分母。注意每个 $(x_i + x_j)^{-1} = \int_0^\infty e^{-t x_i} e^{-t x_j} dt$ 在切分半路径后仍严格保持半正定性，但其在多项式理想中引入了远强于 $S^j$ 的边界消失结构（特别改善了三谱端部 $(0, 1/16)$ 与 $(15/16, 1)$ 的渐近行为）。
     - **方向 2b（非半路径的全循环高次 ncSOS）**：放弃「锚点仅限于对顶点 $(x_0, x_3)$ 且基元长度固定为 $3$」的限制，在完整自由代数循环等价商空间 $\mathbb{R}\langle A, B \rangle / [\cdot, \cdot]$ 上求解次数提升（degree-lifted，乘以 $(I + A)^2$ 或 $(I + A^2)$）的 SOHS + 换位子分解（Klep–Scheiderer–Volčič 2022）。
     - **方向 2c（Klep–Magron–Volčič 迹多项式乘子）**：对 $(E_{5,5})$（$B = Y^2 \succeq 0$）与 $(E_{6,6})$ 引入带正定约束的迹多项式二次模（如 $\operatorname{Tr}(A^r)$ 加权或 $B$-半正定 Schur 乘子块），检验其是否消解自由 SOHS 障碍。
- **如何绕开第 7 轮障碍**：
  - 第 7 轮的整数分离泛函 $-5\,551\,938$ 严格作用于分母 $S^j$（$j \le 3$）的半路径 Gram 锥；Collins–Dykema–Torres-Ayala（2010）严格作用于无分母的 $S_{12,6}(X^2, Y^2)$ 自由循环 SOHS。方向 2a（更换为成对 Cauchy 分母）、方向 2b（有分母全循环高次 ncSOS）与方向 2c（迹多项式二次模）全部严格位于这两项负面定理的集合之外。
- **Track 5A 首个可证伪检验**：首先将第 7 轮的分离矩表直接测试在成对 Cauchy 分母 $(x_0+x_3)(x_1+x_4)(x_2+x_5)$ 与边和分母 $\prod(x_i+x_{i+1})$ 对应的半路径块上（几秒内即可判定该分离泛函是否立刻失效）；若失效，则在六元对称商空间上以 SDP 搜索最小可行的有理 $LDL^\top$ 证书，同时在 $d \ge 5$ 的 $(E_{5,5})$ 符号空间测试带 $B$-PSD 约束的 1 阶迹 Putinar 松弛。

---

### 排名 3：供体加权 AM–GM 吸收负项 + 极值秩边界分析攻克 $d = 3$ 五次全 $n \ge 6$ 与 $(\mathcal{C}_5)$

- **主攻目标**：$d = 3$、任意 $B \succeq 0$ 下全部 $n \ge 6$ 的 $(E_{n,5})$ 与连续极限 $(\mathcal{C}_5)$，消除第 7 轮定理 7 中残留的 $\tau < 0, u_2 < u_1$ 缺口。
- **核心数学构造**：
  1. **联合变分极值秩判定（先做几何归约）**：第 7 轮仅否定了「固定 $(z_i, p_{ij})$ 纤维上的极小值必为实秩 $\le 2$」，但并未排除「在归一化约束 $\operatorname{Tr} B = 1$ 下允许 $(z_i, p_{ij}, \tau)$ 联合变分时，实比较矩阵 $C \succeq 0$（非对角元 $\le 0$）的全局非交换极小点满足 $\det C = 0$（即秩 $2$）」这一更强命题。结合 Barvinok–Pataki 边界几何与 $3 \times 3$ 实非正非对角矩阵锥（M-矩阵锥的精确参数化 $C = \operatorname{diag}(u) - g g^\top$ 或加权 Laplace 加非负对角 $C = L(w) + \operatorname{diag}(d_0, d_1, d_2)$），显式检验关于对角增量 $d_i \ge 0$ 的导数单调性：若 $\partial D / \partial d_i \ge 0$ 在有效扇区成立（或经重标化成立），即可将全部满秩 $C \succeq 0$ 严格归约至秩二边界 $d_i = 0$ 或更少自由度！
  2. **移植第 5 轮定理 1 的「供体加权 AM–GM + 仿射 Newton 湮灭算子」范式**：在 M-矩阵坐标 $C = \operatorname{diag}(d) + L(w)$ 或 $u_i$ 参数化下，将 $u_2 < u_1$ 扇区的五次缺陷展开为关于 $(w_0, w_1, w_2, d_0, d_1, d_2)$ 的齐次五次多项式。不要求每个单项式系数在原始图表上单独非负，而是仿照第 5 轮定理 1 对三元五次型 $P(p)$ 的处理方式，为少量符号不定的混合单项式构造中点供体配对 $a C_u q^u + c C_v q^v \ge 2\sqrt{ac C_u C_v} q^b$，使配对后的每个组合数组在 $(s, t) \in [0, \infty)^2$ 上成为仿射速率指数多项式，再用二维 Newton 湮灭算子与 Powers–Reznick 型 Pólya 乘子对全部 $n \ge 6$ 与 $n = \infty$ 做零间隙认证。
- **如何绕开第 6–7 轮障碍**：
  - 第 6 轮 §4.4 在 $n = 6, 7$ 发现负 Newton 主元，根源在于要求**未经供体吸收的单个总缺陷多项式**的全体 Newton 系数逐项非负（正如第 2 轮已证明 $d=3$ 四次 $P(p)$ 本身含巨大负单项式系数 $-1.52 \times 10^{16}$，但第 5 轮通过 3 组供体 AM–GM 配对后全部 9 个组合数组的 $3.7 \times 10^7$ 个主元全非负！）。
  - 同时，改用联合变分下 $C = L(w) + \operatorname{diag}(d)$ 的正参数化（而非固定 $(z_i, p_{ij})$ 纤维），正面绕开第 7 轮固定不变量反例。
- **Track 5A 首个可证伪检验**：在 $n = 6, 7, 8$ 与 $n = \infty$ 上，对实对称 M-矩阵参数化 $C = L(w) + \operatorname{diag}(d)$（$w \ge 0, d \ge 0$）精确展开 $D(A, C)$，一方面数值与符号检验 $\det C > 0$ 是否存在任何内部严格局部极小点，另一方面识别在 $u_2 < u_1$ 扇区中实际取负的单项式列表，用线性规划搜索紧的供体 AM–GM 配对矩阵并检验配对后二维 Newton 主元是否全部转非负。

---

### 排名 4：Heinävaara 迹联合谱测度 + Dinh–Le–Vuong 平面 pinching 测度 + Sutter–Berta–Tomamichel 复插值的全维解析直攻通道

- **主攻目标**：直接建立任意维数 $d$、一般阶 $m \ge 4$ 的 $(L_{n,m})$ 与 $(\mathcal{C}_m)$ 统一解析下界（同时探索 $(E_{n,m})$ 的测度比较桥梁）。
- **核心数学构造**：
  1. **平面正测度矩框架**：利用 Heinävaara（2025, Theorem 1.4）将左侧写作纯正测度矩：
     $$\mathcal{W}_{n,m}(e^\alpha, e^\beta) = (n+m)(n+m+1) \int_{\mathbb{R}_{\ge 0}^2} a^n b^m \, d\mu_{e^\alpha, e^\beta}(a, b),$$
     以及连续极限
     $$m!\,[t^m]\operatorname{Tr}(e^{H+tB}) = \int_{\mathbb{R}^2} \big(a^2 + 2(m+1)a + m(m+1)\big) e^a b^m \, d\mu_{H,B}(a, b).$$
     这立刻赋予序列 $(n, m) \mapsto \frac{\mathcal{W}_{n,m}(A,B)}{(n+m)(n+m+1)}$ 完整的二维 Hausdorff/Stieltjes 矩锥结构（包括各阶 Hankel 正定性与对数凸性）。
  2. **两条具体解析桥接子路线**：
     - **子路线 4a（Pinching 正余项定量下界）**：由 Dinh–Le–Vuong（2026, `arXiv:2610.31851`）知 $\mathcal{W}_{n,m}(A, B) = \operatorname{Tr}(A^n \mathcal{E}_A(B)^m) + m(m-1)\int a^n b^{m-2} d\zeta_{A,B}(a, b)$。第 1 轮已证明仅靠第一项 $\operatorname{Tr}(A^n \mathcal{E}_A(B)^m)$ 严格不足以控制 $\operatorname{Tr}((A^{n/m}B)^m)$；新路线利用 Rey-Bellet（2026, `arXiv:2611.03208`）对 Heinävaara 测度 B-样条密度的显式结构及总质量恒等式 $\zeta_{A,B}(\mathbb{R}^2) = \frac{1}{2}\|B - \mathcal{E}_A(B)\|_2^2$，为正平面积分 $m(m-1)\int a^n b^{m-2} d\zeta_{A,B}$ 建立下界，与 $\operatorname{Tr}((A^{n/m}B)^m) - \operatorname{Tr}(A^n \mathcal{E}_A(B)^m)$ 进行精确比较。
     - **子路线 4b（多矩阵复插值与 $(L_{n,m})$ 直接对比）**：研究 Sutter–Berta–Tomamichel（2017）的 Stein–Hirschman 复插值（带旋转相位测度 $\beta_0(t) = \frac{\pi/2}{\cosh(\pi t)+1}$）能否把 $\operatorname{Tr} e^{n\alpha + m\beta}$ 直接夹在词平均 $\mathcal{W}_{n,m}(e^\alpha, e^\beta)$ 之下，或把 $\operatorname{Tr}((e^{H/m}B)^m)$ 与 Dyson 积分 $\int_{\Delta_{m-1}} \operatorname{Tr}(\prod e^{u_j H} B) du$ 通过复条带 $z \in [0,1] + i\mathbb{R}$ 上的三线定理建立单调桥梁。
- **如何绕开第 1、6、7 轮障碍**：完全脱离固定次数的多项式半路径 Gram 锥（第 7 轮）、有界秩半路径修正（第 6 轮）以及丢弃余项的朴素 pinching（第 1 轮），直接操作维数无关的算子函数与正 Borel 测度。
- **Track 5A 首个可证伪检验**：在 $d = 3, 4$ 临界谱与近碰撞矩阵对上，数值重构 Heinävaara 密度与 Dinh–Le–Vuong 平面测度 $\zeta_{A,B}$，检验：（i）在 $\mathcal{W}_{n,m}(A,B) - \operatorname{Tr}((A^{n/m}B)^m)$ 趋近零的极值对上，正平面积分 $m(m-1)\int a^n b^{m-2} d\zeta_{A,B}$ 与缺口 $\operatorname{Tr}((A^{n/m}B)^m) - \operatorname{Tr}(A^n \mathcal{E}_A(B)^m)$ 的比值下确界；（ii）复插值上界 $\int \beta_0(t)\operatorname{Tr}(\dots)\,dt$ 与 $\mathcal{W}_{n,m}$ 的精确大小关系（确认不等式方向是否吻合，避免方向相反的无用功）。

---

### 排名 5：低秩 $B$ 全维 Carathéodory 约化 + 紧凑反射型 Lean 4 证书架构（横向探测与形式化底座）

- **主攻目标**：（a）作为高维一般情形的解析探针，先攻克任意维 $d$、固定低秩 $B$（$\operatorname{rank}(B) = 2$ 或 $3$）的 $(E_{n,4})/(\mathcal{C}_4)$ 与 $(E_{n,5})$；（b）为 Phase 5 产出的所有精确证书（含已有的全维四次 $n \le 16$ 与 $d=3$ 四次零间隙定理）建立紧凑、低 `.olean` 开销的 Lean 4 形式化验证框架。
- **核心数学与工程构造**：
  1. **秩二 $B$ 全维约化**：对任意维 $d$ 的半正定 $A$ 与秩二 Hermitian $B = \lambda_1 u u^* + \lambda_2 v v^*$，由第 1.4 节矩阵矩锥分析，全部词迹仅依赖于 $2 \times 2$ 正矩阵值测度 $d\Sigma(a) = V^* dE_A(a) V$ 的矩，且当 $B$ 为秩一（任意 $d, n, m$）时不等式已由对数凸性逐项获证。秩二情形将任意维问题压缩为 $2 \times 2$ 矩阵值 Stieltjes 矩问题，可作为检验假设 1 与假设 4 在高维 $A$ 谱（$d \gg 4$）上行为的精确试验床。
  2. **紧凑 Lean 4 证书架构**：采纳 `leanprover/sos`（2026）的有理 $LDL^\top$ 冻结模式与 `arXiv:2604.13514` 的可计算稀疏多项式反射思想，在 Lean 4 中仅实现**单一**经三公理验证的稀疏多项式/Bernstein 反射检验器（严禁 `native_decide`，严禁为每个网格点生成独立 `.lean` 文件），配合循环/二面体对称商空间压缩，将全维四次 $n \in \{5,6,7,9,10,13,14,15\}$ 的 $320$ 个有理主元与 Phase 5 新增证书控制在分钟级编译、低 `.olean` 体积与 $< 2\,\mathrm{GiB}$ 内存预算内。
- **Track 5A 首个可证伪检验**：在 $d = 4, 5, 6$ 上先用 $2 \times 2$ 矩阵值测度检验秩二 Hermitian $B$ 的 $(\mathcal{C}_4)$ 是否存在初等解析证明；并行地以第 6 轮全维四次 $n = 5, 6, 7$ 证书为样本，在单个 `.lean` 模块中原型验证稀疏反射 $LDL^\top$ 检验器的编译耗时与 `.olean` 大小。

---

## 4. 经核验的完整参考文献清单

### 4.1 经典 BMV、精细 BMV 与 2026 年前沿预印本

1. **Lieb, E. H. & Seiringer, R. (2004).** *Equivalent forms of the Bessis–Moussa–Villani conjecture.* Journal of Statistical Physics, 115(1–2), 185–190. `arXiv:math-ph/0210027`, DOI: `10.1023/B:JOSS.0000019811.15510.27`.
2. **Hillar, C. J. & Johnson, C. R. (2005).** *Eigenvalues of words in two positive definite letters.* `arXiv:math/0511411`, URL: `https://arxiv.org/abs/math/0511411`.
3. **Hansen, F. (2006).** *Trace functions as Laplace transforms.* Journal of Mathematical Physics, 47, 043504. `arXiv:math/0507018`, DOI: `10.1063/1.2186925`.
4. **Hägele, D. (2007).** *Proof of the cases $p \le 7$ of the Lieb–Seiringer formulation of the Bessis–Moussa–Villani conjecture.* Journal of Statistical Physics, 127(6), 1167–1171. `arXiv:math/0702217`, DOI: `10.1007/s10955-007-9327-8`.
5. **Landweber, P. S. & Speer, E. R. (2009).** *On D. Hägele's approach to the Bessis–Moussa–Villani conjecture.* Linear Algebra and its Applications, 431(8), 1317–1324. `arXiv:0711.0672`, DOI: `10.1016/j.laa.2009.05.006`.
6. **Stahl, H. R. (2013).** *Proof of the BMV conjecture.* Acta Mathematica, 211(2), 255–290. `arXiv:1107.4875`, URL: `https://arxiv.org/abs/1107.4875`.
7. **Eremenko, A. (2015).** *Herbert Stahl's proof of the BMV conjecture.* Sbornik: Mathematics, 206(1), 87–92. `arXiv:1312.6003`, URL: `https://arxiv.org/abs/1312.6003`.
8. **Heinävaara, O. (2025).** *Tracial joint spectral measures.* Inventiones Mathematicae, 239, 505–526. `arXiv:2310.03227`, URL: `https://arxiv.org/abs/2310.03227`.
9. **Cha, H. & Lee, J. (2026).** *One-parameter counterexamples to the refined Bessis–Moussa–Villani conjecture.* `arXiv:2603.19927`, URL: `https://arxiv.org/abs/2603.19927`.
10. **Garbe, F. & Wei, F. (2026).** *A characterization for spectral and trace positivity of matrix words.* `arXiv:2605.02314`, URL: `https://arxiv.org/abs/2605.02314`.
11. **Dinh, T. H. (2026).** *On the failure of the upper bound in the refined BMV conjecture and a pinching correction.* `arXiv:2605.17782`, URL: `https://arxiv.org/abs/2605.17782`.
12. **Dinh, T. H., Le, C. T. & Vuong, T. D. (2026).** *Positive planar measures for spectral pinching and the corrected BMV conjecture.* `arXiv:2610.31851`, URL: `https://arxiv.org/abs/2610.31851`.
13. **Hägele, D. (2026).** *On the lower bound of the refined Bessis–Moussa–Villani conjecture: proof of the cases $S_{6,3}$ and $S_{7,3}$ for $3\times 3$ matrices.* `arXiv:2611.00129v1`, URL: `https://arxiv.org/abs/2611.00129v1`.
14. **Rey-Bellet, L. (2026).** *A Stieltjes representation of order $p$ for $\operatorname{tr}[(A+tB)^{-p}]$: Heinävaara's measure, B-splines, and Stahl's theorem.* `arXiv:2611.03208`, URL: `https://arxiv.org/abs/2611.03208`.
15. **Păunescu, L., Rădulescu, F. & Thom, A. (2026).** *The Bessis Moussa Villani conjecture in finite von Neumann algebras.* `arXiv:2611.23122`, URL: `https://arxiv.org/abs/2611.23122`.
16. **Damase, S. S. & Khare, A. (with Appendix by V. P. Pingali) (2026).** *Strong Bessis–Moussa–Villani property, commutation of operators, and applications.* `arXiv:2611.37945`, URL: `https://arxiv.org/abs/2611.37945`.
17. **Dinh, T. H., Le, C. T. & Ho, M. T. (2026).** *The corrected BMV conjecture and centrality in finite von Neumann algebras.* `arXiv:2612.04952`, URL: `https://arxiv.org/abs/2612.04952`.

### 4.2 多矩阵迹不等式、复插值与多重算子积分

18. **Lieb, E. H. & Thirring, W. E. (1976).** *Inequalities for the moments of the eigenvalues of the Schrödinger Hamiltonian and their relation to Sobolev inequalities.* In *Studies in Mathematical Physics: Essays in Honor of Valentine Bargmann*, Princeton Univ. Press, pp. 269–303.
19. **Araki, H. (1990).** *On an inequality of Lieb and Thirring.* Letters in Mathematical Physics, 19(2), 167–170. DOI: `10.1007/BF00403612`.
20. **Hiai, F. & Petz, D. (1993).** *The Golden–Thompson trace inequality is complemented.* Linear Algebra and its Applications, 181, 153–185. DOI: `10.1016/0024-3795(93)90315-V`.
21. **Audenaert, K. M. R. (2008).** *On the Araki–Lieb–Thirring inequality.* International Journal of Information and Systems Sciences, 4(1), 78–83. `arXiv:math/0701129`.
22. **Carlen, E. A. & Lieb, E. H. (2008).** *A Minkowski type trace inequality and strong subadditivity of quantum entropy II: Convexity and concavity.* Letters in Mathematical Physics, 83(2), 107–126. DOI: `10.1007/s11005-008-0223-1`.
23. **Audenaert, K. M. R. (2012).** *Complementary McCarthy trace inequalities.* Linear Algebra and its Applications, 437(2), 601–611. `arXiv:1109.3057`.
24. **Potapov, D., Skripka, A. & Sukochev, F. (2013).** *Spectral shift function of higher order.* Inventiones Mathematicae, 193, 501–538. `arXiv:0912.3056`.
25. **Audenaert, K. M. R. & Datta, N. (2015).** *$\alpha$-$z$-Rényi relative entropies.* Journal of Mathematical Physics, 56(2), 022202. `arXiv:1310.7178`, DOI: `10.1063/1.4908132`.
26. **Sutter, D., Berta, M. & Tomamichel, M. (2017).** *Multivariate trace inequalities.* Communications in Mathematical Physics, 352(1), 37–58. `arXiv:1604.03023`, DOI: `10.1007/s00220-016-2778-5`.
27. **Berta, M., Sutter, D. & Walter, M. (2023).** *Quantum Brascamp–Lieb dualities.* Communications in Mathematical Physics, 401, 1807–1830. DOI: `10.1007/s00220-023-04678-w`.

### 4.3 无穷可分矩阵、双曲 Schur 乘子核与算子单调/Loewner 理论

28. **Horn, R. A. (1969).** *The theory of infinitely divisible matrices and kernels.* Transactions of the American Mathematical Society, 136, 269–286. DOI: `10.1090/S0002-9947-1969-0237554-7`.
29. **Hiai, F. & Kosaki, H. (2003).** *Means of Hilbert Space Operators.* Lecture Notes in Mathematics, Vol. 1820, Springer Berlin Heidelberg. DOI: `10.1007/b93910`.
30. **Bhatia, R. (2006).** *Infinitely divisible matrices.* The American Mathematical Monthly, 113(3), 221–235. DOI: `10.1080/00029890.2006.11920300`.
31. **Bhatia, R. (2007).** *Positive Definite Matrices.* Princeton University Press.
32. **Bhatia, R. & Kosaki, H. (2007).** *Mean matrices and infinite divisibility.* Linear Algebra and its Applications, 424(1), 36–54. DOI: `10.1016/j.laa.2006.12.015`.
33. **Kosaki, H. (2008).** *On infinite divisibility of positive definite functions arising from operator means.* Journal of Functional Analysis, 254(1), 84–108. DOI: `10.1016/j.jfa.2007.09.021`.
34. **Bhatia, R. & Sano, T. (2009).** *Loewner matrices and operator convexity.* Mathematische Annalen, 344, 703–716.
35. **Bhatia, R. & Sano, T. (2010).** *Positivity and conditional positivity of Loewner matrices.* Positivity, 14, 421–430.
36. **Hiai, F. (2010).** *Matrix analysis: matrix monotone functions, matrix means, and majorization.* Interdisciplinary Information Sciences, 16(2), 139–248. DOI: `10.4036/iis.2010.139`.
37. **Kosaki, H. (2011).** *Positive definiteness of functions with applications to operator norm inequalities.* Memoirs of the American Mathematical Society, Vol. 212, No. 997. DOI: `10.1090/memo/0997`.
38. **Hiai, F. & Sano, T. (2012).** *Loewner matrices of matrix convex and monotone functions.* Journal of the Mathematical Society of Japan, 64(2), 343–364. `arXiv:1007.2478`, DOI: `10.2969/jmsj/06420343`.
39. **Horn, R. A. & Johnson, C. R. (2013).** *Matrix Analysis* (2nd ed.). Cambridge University Press.
40. **Hiai, F. & Petz, D. (2014).** *Introduction to Matrix Analysis and Applications.* Springer International Publishing. DOI: `10.1007/978-3-319-04150-6`.
41. **Kosaki, H. (2022).** *On positive definiteness and infinite divisibility of functions of $\cosh x$.* International Journal of Mathematics, 33(7), 2250050. DOI: `10.1142/S0129167X22500501`.

### 4.4 非交换平方和（ncSOS）、迹 Positivstellensatz 与维数/极值秩理论

42. **Barvinok, A. I. (1995).** *Problems of distance geometry and convex properties of quadratic maps.* Discrete & Computational Geometry, 13, 189–202. DOI: `10.1007/BF02574051`.
43. **Pataki, G. (1998).** *On the rank of extreme matrices in semidefinite programs and the multiplicity of optimal eigenvalues.* Mathematics of Operations Research, 23(2), 339–358. DOI: `10.1287/moor.23.2.339`.
44. **Powers, V. & Reznick, B. (2001).** *A new bound for Pólya's theorem with applications to polynomials positive on polyhedra.* Journal of Pure and Applied Algebra, 164(1–2), 221–229. DOI: `10.1016/S0022-4049(00)00155-9`.
45. **Klep, I. & Schweighofer, M. (2008a).** *Sums of Hermitian squares and the BMV conjecture.* Journal of Statistical Physics, 133, 739–760. `arXiv:0710.1074`, URL: `https://arxiv.org/abs/0710.1074`.
46. **Klep, I. & Schweighofer, M. (2008b).** *Connes' embedding conjecture and sums of Hermitian squares.* Advances in Mathematics, 217(4), 1816–1837. `arXiv:math/0607615`, DOI: `10.1016/j.aim.2007.09.016`.
47. **Collins, B., Dykema, K. J. & Torres-Ayala, F. (2010).** *Sum-of-squares results for polynomials related to the Bessis–Moussa–Villani conjecture.* Journal of Statistical Physics, 139, 779–799. `arXiv:0905.0420`, URL: `https://arxiv.org/abs/0905.0420`.
48. **Burgdorf, S. (2011).** *Sums of Hermitian squares as an approach to the BMV conjecture.* Linear and Multilinear Algebra, 59(1), 1–9. `arXiv:0802.1153`, DOI: `10.1080/03081080903119137`.
49. **Cafuta, K., Klep, I. & Povh, J. (2012).** *Constrained polynomial optimization problems with noncommuting variables.* SIAM Journal on Optimization, 22(2), 363–383. `arXiv:1102.4859`, DOI: `10.1137/110830733`.
50. **Burgdorf, S., Klep, I. & Povh, J. (2016).** *Optimization of Polynomials in Non-Commuting Variables.* SpringerBriefs in Mathematics, Springer. DOI: `10.1007/978-3-319-33338-0`.
51. **Klep, I., Pascoe, J. E. & Volčič, J. (2017).** *Regular and positive noncommutative rational functions.* Journal of the London Mathematical Society, 95(2), 613–632. `arXiv:1703.06951`, DOI: `10.1112/jlms.12023`.
52. **Klep, I., Magron, V. & Volčič, J. (2022).** *Optimization over trace polynomials.* Annales Henri Poincaré, 23, 67–100. `arXiv:2006.12510`, DOI: `10.1007/s00023-021-01103-y`.
53. **Klep, I., Scheiderer, C. & Volčič, J. (2022).** *Globally trace-positive noncommutative polynomials and the unbounded tracial moment problem.* `arXiv:2205.05959`, URL: `https://arxiv.org/abs/2205.05959`.

### 4.5 紧凑 Lean 4 多项式正性与 SOS 证书形式化文献

54. **Magron, V. & Safey El Din, M. (2018).** *RealCertify: a Maple package for certifying non-negativity.* ACM Communications in Computer Algebra, 52(2), 34–37. `arXiv:1805.02201`, URL: `https://arxiv.org/abs/1805.02201`.
55. **Lean Prover Community / Morrison, S. (2026).** *`leanprover/sos`: Sum-of-squares decision procedure for Lean 4 (after J. Harrison).* GitHub repository: `https://github.com/leanprover/sos`.
56. **Shen, H., Guo, J., Liu, J. & Zhi, L. (2026).** *Automated tactics for polynomial reasoning in Lean 4.* `arXiv:2604.13514`, URL: `https://arxiv.org/abs/2604.13514`.
57. **LeanCert (2026).** *Certified numerics and interval arithmetic library for Lean 4.* GitHub repository: `https://github.com/alerad/leancert`.
