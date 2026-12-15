# Hägele (arXiv:2611.00129v1) 精细 BMV 猜想下界证明提取与扩展分析

**文献来源**：Daniel Hägele, *"On the lower bound of the refined Bessis–Moussa–Villani conjecture: proof of the cases $S_{6,3}$ and $S_{7,3}$ for $3\times 3$ matrices"*, `arXiv:2611.00129v1`（附属代码：`bmv_certificate.py`、`sympy_crosscheck.py`、`numerical_checks.py`）。

**陈述边界约定**：本文档严格区分两类内容——第 1 至第 3 节（及第 4 节各小节的“原论文陈述”）完全忠实提取自 `bmv_lower.tex`、`bmv_lower.bbl` 与三个附属 Python 脚本；第 4 节的“独立扩展分析”与第 5 节的“升级攻关路线”为我们基于原论文代数结构所作的独立推导与精确计算验证。

---

## 1. 核心符号体系、精确定义与辅助不等式（原论文已核实内容）

### 1.1 矩阵空间、词和矩阵 $S_{p,m}(A,B)$ 与迹平均 $\mathcal{A}_{n,m}(A,B)$

设矩阵阶数为 $d \in \mathbb{N}_+$。全文固定两类矩阵变量：
- $\alpha, \beta \in \mathrm{Herm}_d(\mathbb{C})$：$d \times d$ 复 Hermitian 矩阵；
- $A, B \in \mathrm{PSD}_d(\mathbb{C})$（记作 $A, B \succeq 0$）：$d \times d$ 复半正定（positive semidefinite）矩阵；实幂 $A^s$（$s \ge 0$）由谱定理定义，并约定标量幂 $0^0 = 1$。

**词和矩阵（Word Sum Matrix）**：对非负整数 $p \ge m \ge 0$，展开多项式
$$\operatorname{Tr}(A + tB)^p = \sum_{m=0}^p t^m \operatorname{Tr} S_{p,m}(A,B),$$
其中 $S_{p,m}(A,B)$ 定义为由 $p - m$ 个字母 $A$ 与 $m$ 个字母 $B$ 组成的全部 $\binom{p}{m}$ 个长度为 $p$ 的非交换矩阵词（words）之和。
- **下标约定对照**：若外部文献记作 $S_{M,k}(A,B)$，则第一下标 $M = p = n + m$ 表示总词长，第二下标 $k = m$ 表示字母 $B$ 的出现次数，$n = M - k = p - m$ 表示字母 $A$ 的出现次数。例如 $S_{6,3}$ 对应 $(n,m) = (3,3)$，$S_{7,3}$ 对应 $(n,m) = (4,3)$，$S_{8,3}$ 对应 $(n,m) = (5,3)$，$S_{8,4}$ 对应 $(n,m) = (4,4)$。
- **类型区分**：$S_{p,m}(A,B)$ 是 $d \times d$ **矩阵**；下文的 $\mathcal{A}_{n,m}(A,B)$ 已取迹（$\operatorname{Tr}$），是**实/复标量**。

**归一化词迹平均（Normalized Word Trace Average）**：对 $n, m \ge 0$，定义
$$\mathcal{A}_{n,m}(A,B) := \binom{n+m}{m}^{-1} \operatorname{Tr} S_{n+m, m}(A,B).$$

**合成平均表示（Average over Compositions，Lemma 3）**：对 $m \ge 1$，令 $n$ 拆分为 $m$ 个非负整数部分的合成（composition）集合为
$$\mathcal{C}_{n,m} := \big\{c = (c_1, \dots, c_m) \in \mathbb{N}_0^m : c_1 + \dots + c_m = n\big\}, \qquad |\mathcal{C}_{n,m}| = \binom{n+m-1}{m-1}.$$
记循环迹 $t(c) := \operatorname{Tr}\big(B A^{c_1} B A^{c_2} \cdots B A^{c_m}\big)$。任意含 $m$ 个 $B$ 的词 $W = A^{c_0} B A^{c_1} B \cdots A^{c_{m-1}} B A^{c'_m}$ 经迹的循环不变性归并为 $t(c_1, \dots, c_m)$（其中 $c_m = c_0 + c'_m$），每个合成 $c$ 恰好来自 $c_m + 1$ 个词；对 $c$ 的 $m$ 个循环移位取平均后权重化为常数 $\frac{n}{m} + 1 = \frac{n+m}{m}$，结合 $\frac{n+m}{m}\binom{n+m-1}{m-1} = \binom{n+m}{m}$ 得精确恒等式：
$$\operatorname{Tr} S_{n+m,m}(A,B) = \frac{n+m}{m} \sum_{c \in \mathcal{C}_{n,m}} t(c), \qquad \mathcal{A}_{n,m}(A,B) = \frac{1}{|\mathcal{C}_{n,m}|} \sum_{c \in \mathcal{C}_{n,m}} t(c).$$

### 1.2 核心不等式：双边精细 BMV 猜想、$(L_{n,m})$ 与 $(E_{n,m})$

1. **原始精细 BMV 双边猜想**（Eq. `(1)`，Open Quantum Problems Problem 40）：对任意维数 $d$ 的 Hermitian 矩阵 $\alpha, \beta$，
   $$\operatorname{Tr} e^{n\alpha + m\beta} \ \le\ \mathcal{A}_{n,m}(e^\alpha, e^\beta) \ \le\ \operatorname{Tr}\big(e^{n\alpha} e^{m\beta}\big).$$
   其中右侧上界已被 Cha 与 Lee 在 $d = 3, n = m = 5$ 时构造反例推翻；左侧下界仍为公开猜想。

2. **精细 BMV 下界猜想 $(L_{n,m})$**：对 $n, m \ge 0$ 及 $d \times d$ Hermitian 矩阵 $\alpha, \beta$，
   $$\mathcal{A}_{n,m}(e^\alpha, e^\beta) \ \ge\ \operatorname{Tr} e^{n\alpha + m\beta}. \tag{$L_{n,m}$}$$
   由 **Lemma 1（对称性）**，$\mathcal{A}_{n,m}(A,B) = \mathcal{A}_{m,n}(B,A)$，故 $(\alpha,\beta)$ 的 $(L_{n,m})$ 与 $(\beta,\alpha)$ 的 $(L_{m,n})$ 完全等价：$(L_{n,m}) \iff (L_{m,n})$。

3. **均匀分布词强不等式 $(E_{n,m})$**（Evenly Spread Word Inequality）：对 $m \ge 1, n \ge 0$ 及 $d \times d$ 半正定矩阵 $A, B \succeq 0$，将全部词的平均迹与单一“均匀分布词” $(A^{n/m} B)^m$ 的迹作比较：
   $$\mathcal{A}_{n,m}(A, B) \ \ge\ \operatorname{Tr}\big(A^{n/m} B\big)^m. \tag{$E_{n,m}$}$$
   - **不对称性与镜像单调蕴含（结合 Lemma 2 的 ALT 单调性）**：当 $n \neq m$ 时，$(E_{n,m})$ 与 $(E_{m,n})$ 形式不对称：在 $(E_{m,n})$ 中互换 $A \leftrightarrow B$ 得到镜像不等式 $\mathcal{A}_{n,m}(A,B) = \mathcal{A}_{m,n}(B,A) \ge \operatorname{Tr}(B^{m/n} A)^n$。但当 $1 \le n < m$ 时，由 Lemma 2 中 Araki–Lieb–Thirring 单调性（对 $F(r) := \operatorname{Tr}(e^{rK/2}e^{rH}e^{rK/2})^{1/r}$ 取 $H = n\alpha, K = m\beta$ 有 $F(1/m) \le F(1/n)$，或直接对 $Y = A, X = B^{m/n}, r = n/m \in (0,1), q = m$ 用 ALT 不等式并经连续性延拓至 $A,B \succeq 0$），恒有
     $$\operatorname{Tr}\big(B^{m/n} A\big)^n \ \ge\ \operatorname{Tr}\big(A^{n/m} B\big)^m \qquad (1 \le n < m).$$
     即 **$n < m$ 时镜像下界严格更强**，故 $(E_{m,n})$ 直接蕴含 $(E_{n,m})$。特别地，尽管 Hägele 的 Theorem 2 未显式列出，$(E_{4,3})$ 的镜像由 $F(1/4) \le F(1/3)$ 立即给出 $d = 3$ 下的直接 $(E_{3,4})$；同理，Theorem 2 的 $1 \le m \le 2$ 定理亦立即给出任意维数 $d$ 下 $\min(n,m) \le 2$（$m \ge 1$；$n = 0$ 在 $0^0 = 1$ 约定下为等号）的直接 $(E_{n,m})$。

### 1.3 辅助不等式与约化核函数

1. **Golden–Thompson 不等式**：当 $n = m = 1$ 时，$(L_{1,1})$ 即 $\operatorname{Tr}(e^\alpha e^\beta) \ge \operatorname{Tr} e^{\alpha+\beta}$。
2. **Araki–Lieb–Thirring (ALT) 不等式与 Lie–Trotter 桥接（Lemma 2：$(E_{n,m}) \implies (L_{n,m})$）**：
   对 $X, Y \succeq 0$、$0 < r \le 1$、$q > 0$，ALT 不等式给出
   $$\operatorname{Tr}\big(Y^{r/2} X^r Y^{r/2}\big)^q \ \le\ \operatorname{Tr}\big(Y^{1/2} X Y^{1/2}\big)^{rq}.$$
   由此对 Hermitian 矩阵 $H, K$，函数 $r \mapsto \operatorname{Tr}\big(e^{rK/2} e^{rH} e^{rK/2}\big)^{1/r}$ 在 $(0,\infty)$ 上单调不减，且由 Lie–Trotter 乘积公式在 $r \downarrow 0$ 时收敛于 $\operatorname{Tr} e^{H+K}$。取 $r = 1/m \le 1$、$H = n\alpha$、$K = m\beta$ 并利用迹循环性，得
   $$\operatorname{Tr}\big(e^{n\alpha/m} e^\beta\big)^m = \operatorname{Tr}\big(e^{\beta/2} e^{n\alpha/m} e^{\beta/2}\big)^m \ \ge\ \operatorname{Tr} e^{n\alpha + m\beta}.$$
   故对 $A = e^\alpha, B = e^\beta$ 成立的 $(E_{n,m})$ 直接蕴含 $(L_{n,m})$。
3. **对称合成核 $\kappa_n(x)$ 与 AM–GM 余项核 $\Delta_n(x)$（Eq. `(3)`，Lemma 4）**：
   对 $x = (x_1, \dots, x_m) \in [0,\infty)^m$，定义
   $$\kappa_n(x) := \frac{1}{|\mathcal{C}_{n,m}|} \sum_{c \in \mathcal{C}_{n,m}} \prod_{j=1}^m x_j^{c_j}, \qquad \Delta_n(x) := \kappa_n(x) - \left(\prod_{j=1}^m x_j\right)^{n/m}.$$
   $\kappa_n$ 与 $\Delta_n$ 关于 $x_1,\dots,x_m$ 全对称、连续且为 $n$ 次齐次函数。对 $|\mathcal{C}_{n,m}|$ 个非负单项式 $\prod_{j=1}^m x_j^{c_j}$ 应用算术—几何均值不等式（AM–GM），由于对称性保证各分量平均指数 $\bar{c}_j = |\mathcal{C}_{n,m}|^{-1}\sum_{c} c_j = \frac{n}{m}$，恒有
   $$\Delta_n(x) \ge 0 \qquad \forall x \in [0,\infty)^m,$$
   且当 $x_1 = \dots = x_m$ 时 $\Delta_n(x) = 0$。
   *（补充显式核表达式，供 $n=3, m=3$ 计算核对：$|\mathcal{C}_{3,3}| = 10$，两变量重合时对角核可精确因式分解为 $\Delta_3(x,x,z) = \frac{1}{10}(x-z)^2(4x+z)$，严格满足 $x \neq z$ 且 $(x,z)\neq(0,0)$ 时 $\Delta_3(x,x,z) > 0$，且 $\Delta_3(0,0,1) = \frac{1}{10}$，$\Delta_3(1,1,0) = \frac{4}{10}$。）*
4. **闭合路径非负性判据（Proposition 1）**：
   在 $A = \operatorname{diag}(a_1,\dots,a_d)$（$a_i \ge 0$）的特征基下，记长度 $m$ 的闭合指标路径 $i_1 \to i_2 \to \dots \to i_m \to i_1$ 的权重为 $w(i) = B_{i_1 i_2} B_{i_2 i_3} \cdots B_{i_m i_1}$，则有精确路径差展开（Eq. `(4)`）：
   $$\mathcal{A}_{n,m}(A,B) - \operatorname{Tr}\big(A^{n/m} B\big)^m = \sum_{i_1,\dots,i_m=1}^d w(i)\,\Delta_n(a_{i_1},\dots,a_{i_m}).$$
   当 $B \succeq 0$ 且满足 $m \le 2$（任意 $d$：$m=1$ 时 $w=B_{i_1 i_1}\ge 0$；$m=2$ 时 $w=|B_{i_1 i_2}|^2\ge 0$）或 $d \le 2$（任意 $m$：二元图上任何闭合路径从 $1 \to 2$ 与从 $2 \to 1$ 的有向边步数必相等，故 $w = (\text{对角元乘积})\cdot |B_{12}|^{2k} \ge 0$）时，所有路径权重 $w(i) \ge 0$，配合 $\Delta_n \ge 0$ 逐路径立得 $(E_{n,m})$。
5. **$d=3, m=3$ 的特征值配对函数 $G_n(x)$ 与去根号多项式函数 $P_n(x,y)$（Eq. `(6)`，Lemma 5–6）**：
   对 $x = (x_1, x_2, x_3) \in [0,\infty)^3$，记 $\Delta_{pq}(x) := \Delta_n(x_p, x_p, x_q)$，定义
   $$G_n(x) := \sum_{k=1}^3 \sqrt{\Delta_{ik}(x)\Delta_{jk}(x)} - \Delta_n(x_1, x_2, x_3), \qquad \{i,j,k\} = \{1,2,3\}.$$
   归一化至 $0 \le x \le y < 1$（取 $x_3 = 1$）后，通过 $S_1 + S_2 \ge \sqrt{S_1^2 + S_2^2}$ 与几何—调和均值不等式（GM–HM）构造无平方根函数 $P_n(x,y)$（详见第 3.4 节），使得 $P_n(x,y) \ge 0\ (\forall\,0 \le x \le y < 1) \implies G_n \ge 0 \implies (E_{n,3})\ (d=3)$。

---

## 2. 已知结果、已证伪命题与最小未决情形全表（原论文已核实内容）

### 2.1 相关命题与参数范围状态总表

| 命题 / 不等式 | 维数 $d$ 与参数 $(n,m)$（总词长 $p=n+m$） | 状态 | 依据 / 文献来源 |
| :--- | :--- | :--- | :--- |
| **原始 BMV / Lieb–Seiringer 非负性**：$\operatorname{Tr} S_{p,m}(A,B) \ge 0\ (A,B \succeq 0)$ | 任意 $d \ge 1$，任意 $p \ge m \ge 0$ | **已证明** | $p \le 7$: Hägele (2007); $p \le 13$: Klep–Schweighofer (2008); 一般情形: Stahl (2013) |
| **单个词迹下界**：$\operatorname{Tr} W(e^\alpha,e^\beta) \ge \operatorname{Tr} e^{n\alpha+m\beta}$ | $d \ge 3$，一般单一词 $W$ | **不成立（已证伪）** | Hillar–Johnson (2002)：两个正定字母的单一词甚至可具负迹，故证明必须依赖词平均 |
| **精细 BMV 上界**：$\mathcal{A}_{n,m}(e^\alpha, e^\beta) \le \operatorname{Tr}(e^{n\alpha}e^{m\beta})$ | $d = 3$，$(n,m) = (5,5)$（词和 $S_{10,5}$） | **不成立（已证伪）** | Cha–Lee (`arXiv:2603.19927v6`, 2026) 构造 $3\times 3$ 单参数反例；亦见 Dinh (`arXiv:2605.17782`, 2026) |
| **平凡等号情形**：$(L_{n,m})$ | $d = 1$（任意 $n,m$）或 $\min(n,m) = 0$（任意 $d$） | **恒等成立** | 交换标量或单一矩阵幂 |
| **Golden–Thompson 不等式**：$(L_{1,1})$ | 任意 $d \ge 1$，$(n,m) = (1,1)$（$S_{2,1}$） | **已证明** | Golden (1965), Thompson (1965) |
| **强形式 $(E_{n,m})$**：少量字母情形 | 任意 $d \ge 1$，$1 \le m \le 2$（论文显式列出）；并由此推出 $\min(n,m) \le 2, m \ge 1$（$n=0$ 为等号） | **已证明** | Hägele Theorem 2 / Proposition 1；$1 \le n \le 2 < m$ 由 $(E_{m,n})$ 的镜像经 Lemma 2 ALT 单调性直接导出 |
| **下界 $(L_{n,m})$**：$\min(n,m) \le 2$ | 任意 $d \ge 1$，$\min(n,m) \le 2$ | **已证明** | Hägele Theorem 1(a)：由 $m \le 2$ 的 $(E_{n,m})$、Lemma 2 (ALT) 及 Lemma 1 对称性导出 |
| **强形式 $(E_{n,m})$ 与下界 $(L_{n,m})$**：二维矩阵 | $d \le 2$，任意 $n \ge 0, m \ge 1$（$(L)$ 含 $m=0$） | **已证明** | Hägele Theorem 2 & Theorem 1(b)（二元闭合路径交叉边成对出现，权重非负） |
| **强形式 $(E_{3,3})$**：$\frac{1}{20}\operatorname{Tr} S_{6,3}(A,B) \ge \operatorname{Tr}(AB)^3$ | $d = 3$，$(n,m) = (3,3)$（词长 $6$，$S_{6,3}$） | **已证明** | Hägele Theorem 2 / Lemma 7（三坐标图精确有理 Bernstein 证书） |
| **强形式 $(E_{4,3})$**：$\frac{1}{35}\operatorname{Tr} S_{7,3}(A,B) \ge \operatorname{Tr}(A^{4/3}B)^3$ | $d = 3$，$(n,m) = (4,3)$（词长 $7$，$S_{7,3}$） | **已证明** | Hägele Theorem 2 / Lemma 7（三坐标图精确有理 Bernstein 证书） |
| **下界 $(L_{3,4})$ 与强形式 $(E_{3,4})$** | $d = 3$，$(n,m) = (3,4)$（词长 $7$，$S_{7,4}$） | **均已证明**（Theorem 1(c) 列 $(L_{3,4})$；$(E_{3,4})$ 为直接推论） | $(E_{4,3})$ 镜像给出 $\mathcal{A}_{3,4}(A,B) \ge \operatorname{Tr}(B^{4/3}A)^3$，再由 Lemma 2 单调性 $\ge \operatorname{Tr}(A^{3/4}B)^4 \ge \operatorname{Tr} e^{3\alpha+4\beta}$ |
| **下界 $(L_{n,m})$ 汇总定理** | $d \le 3$ 且总词长 $n + m \le 7$ 的全部 $(n,m)$ | **已证明** | Hägele Theorem 1(c) |

### 2.2 Hägele 在文中明确指出的最小未决（Open）情形

截至该论文，**精细 BMV 下界 $(L_{n,m})$ 与强形式 $(E_{n,m})$ 尚无任何已知反例**。作者在 Section 1 与 Section 7 Remarks (ii)–(iii) 中明确界定的最小开放情形如下：

1. **一般维数（始于 $d = 4$）的最小未决情形**：
   - **$(n,m) = (3,3)$（词和 $S_{6,3}$，总词长 $6$），$d \ge 4$**（最小具体维数为 $d = 4$）；
   - 作者同时指出 **$(n,m) = (4,3)$ 与 $(3,4)$（词长 $7$）在 $d \ge 4$ 时亦悬而未决**。
2. **三维矩阵（$d = 3$）的最小未决情形（总词长 $n + m = 8$）**：
   - **$(n,m) = (5,3)$（词和 $S_{8,3}$）及其对称情形 $(3,5)$（词和 $S_{8,5}$）**；
   - **$(n,m) = (4,4)$（词和 $S_{8,4}$）**。

---

## 3. $d = 3$ 下 $S_{6,3}$ 与 $S_{7,3}$ 的逐步证明解剖与代码证书结构（原论文与附属代码已核实内容）

> **方法定性说明**：Hägele 原论文对 $S_{6,3}$ 与 $S_{7,3}$ 的证明**并未使用**半定规划（SDP）、平方和（SOS）分解或对称 Schur 多项式正性，而是通过六步初等代数约化，将矩阵迹不等式化归为三角形区域上的二元有理多项式非负性，最终由**奇点吹开的三盒张量积 Bernstein 基精确有理数展开**完成认证。

### 3.1 第一步：酉对角化（Unitary Diagonalization）与路径差展开

不等式 $(E_{n,3})$ 两端在共同酉共轭 $(A,B) \mapsto (U A U^*, U B U^*)$（$U \in \mathrm{U}(3)$）下不变。因 $A \succeq 0$，不失一般性取 $A = \operatorname{diag}(a_1, a_2, a_3)$（$a_1, a_2, a_3 \ge 0$），而保持 $B \in \mathrm{PSD}_3(\mathbb{C})$ 为一般 $3\times 3$ 半正定矩阵。此时 $N = |\mathcal{C}_{n,3}| = \binom{n+2}{2}$（$n=3$ 时 $N=10$；$n=4$ 时 $N=15$），核函数为
$$\Delta(x,y,z) = \Delta_n(x,y,z) = \frac{1}{N} \sum_{\substack{c_1+c_2+c_3=n \\ c_j \ge 0}} x^{c_1} y^{c_2} z^{c_3} - (xyz)^{n/3} \ge 0.$$

### 3.2 第二步：指标三元组分层与唯一循环相位不变量（Proposition 2）

将 Eq. `(4)` 中全部 $3^3 = 27$ 个指标三元组 $(i_1, i_2, i_3) \in \{1,2,3\}^3$ 按互异指标个数精确分层：
1. **单指标三元组（$3$ 项）**：$i_1 = i_2 = i_3 = p$，因 $\Delta(a_p, a_p, a_p) = 0$，贡献恒为 $0$。
2. **双指标三元组（$18$ 项）**：指标 $p$ 出现两次、$q \neq p$ 出现一次。对每个有序对 $(p,q)$（共 $6$ 对），三个循环移位 $(p,p,q), (p,q,p), (q,p,p)$ 具有相同的实非负权重 $B_{pp} B_{pq} B_{qp} = B_{pp} |B_{pq}|^2 \ge 0$ 与对称核 $\Delta(a_p, a_p, a_q)$。
3. **三互异指标（“三角形”）三元组（$6$ 项）**：$(1,2,3)$ 的三个正向循环移位权重同为 $T := B_{12} B_{23} B_{31}$，三个反向移位权重同为 $\overline{T}$，核均为 $\Delta(a_1, a_2, a_3)$，合并贡献为 $6 \operatorname{Re}(B_{12} B_{23} B_{31})\,\Delta(a_1, a_2, a_3)$。

由此得到对任意对角阵 $A \ge 0$ 与 Hermitian 阵 $B$ 成立的**精确恒等式**（Proposition 2，Eq. `(5)`）：
$$\mathcal{A}_{n,3}(A,B) - \operatorname{Tr}\big(A^{n/3}B\big)^3 = 3 \sum_{1 \le p \neq q \le 3} B_{pp}|B_{pq}|^2\,\Delta(a_p,a_p,a_q) + 6\,\operatorname{Re}(B_{12}B_{23}B_{31})\,\Delta(a_1,a_2,a_3).$$

**相位规范约化（Phase Gauge Reduction）视角**：在与对角阵 $A$ 对易的对角酉规范变换 $D = \operatorname{diag}(e^{i\phi_1}, e^{i\phi_2}, e^{i\phi_3})$ 下，$B_{pq} \mapsto e^{i(\phi_p - \phi_q)} B_{pq}$，$B_{pp}$、$|B_{pq}|$ 以及唯一的三阶循环 Bargmann 不变量 $T = B_{12} B_{23} B_{31} = |B_{12}||B_{23}||B_{31}| e^{i\Phi}$（其中总循环相位 $\Phi = \arg B_{12} + \arg B_{23} + \arg B_{31}$）保持不变。在 $d=3$ 中，仅此一项可取负值。Hägele 直接采用最坏相位界 $\cos\Phi \ge -1$（即 $\operatorname{Re} T \ge -|T|$），等价于通过规范变换将 $B_{12}, B_{23}$ 旋转为非负实数后将 $\operatorname{Re} B_{31}$ 放缩至 $-|B_{31}|$，**完全舍弃了 $3\times 3$ 行列式约束 $\det B \ge 0$，仅保留 $B \succeq 0$ 的对角元非负与三个 $2\times 2$ 主子式非负约束**。

### 3.3 第三步：倒数比 AM–GM 配对完全消去矩阵 $B$（Lemma 5）

若某个对角元 $B_{pp} = 0$，由 $B \succeq 0$ 知第 $p$ 行与第 $p$ 列全为 $0$，故 $T = 0$，上式显然 $\ge 0$。现设 $\beta_p := B_{pp} > 0$（$p=1,2,3$），记 $\Pi := \beta_1 \beta_2 \beta_3 > 0$，并引入归一化非对角模
$$u_{pq} := \frac{|B_{pq}|}{\sqrt{\beta_p \beta_q}} \in [0, 1] \qquad (p \neq q),$$
其中 $u_{pq} \le 1$ 来自 $B$ 的 $2\times 2$ 主子式 $\beta_p \beta_q - |B_{pq}|^2 \ge 0$。对 $\{p,q,r\} = \{1,2,3\}$，有
$$B_{pp}|B_{pq}|^2 = \beta_p^2 \beta_q u_{pq}^2 = \Pi\, u_{pq}^2 \frac{\beta_p}{\beta_r}, \qquad \operatorname{Re} T \ge -|T| = -\Pi\, u_{12} u_{13} u_{23}.$$
将 $6$ 个有序对 $(p,q)$ **按第二指标 $k \in \{1,2,3\}$ 分成三组** $\{ (i,k), (j,k) \}$（其中 $\{i,j,k\}=\{1,2,3\}$）。同一组内两项恰好携带互为倒数的对角比 $\beta_i/\beta_j$ 与 $\beta_j/\beta_i$。应用二元 AM–GM 及 $u_{\ell m} \in [0,1]$（从而 $u_{ik} u_{jk} \ge u_{12} u_{13} u_{23}$）：
$$u_{ik}^2 \Delta_{ik} \frac{\beta_i}{\beta_j} + u_{jk}^2 \Delta_{jk} \frac{\beta_j}{\beta_i} \ \ge\ 2 u_{ik} u_{jk} \sqrt{\Delta_{ik}\Delta_{jk}} \ \ge\ 2 u_{12} u_{13} u_{23} \sqrt{\Delta_{ik}\Delta_{jk}}.$$
对 $k = 1, 2, 3$ 求和，矩阵 $B$ 的全部参数被整体提因子消去：
$$\mathcal{A}_{n,3}(A,B) - \operatorname{Tr}\big(A^{n/3}B\big)^3 \ \ge\ 6\,\Pi\,u_{12}u_{13}u_{23}\,G_n(a_1, a_2, a_3).$$
于是原矩阵不等式完全化归为三变量特征值不等式 $G_n(a) \ge 0$（$\forall a \in [0,\infty)^3$）。

### 3.4 第四步：齐次归一化与 GM–HM 去平方根约化（Lemma 6）

因 $G_n$ 对称、连续、$n$ 次齐次，且任意两分量相等时 $G_n = 0$（例如 $x_1 = x_2$ 时，$k=3$ 项等于 $\Delta(x_1,x_1,x_3) = \Delta(x_1,x_2,x_3)$，其余两项含因子 $\Delta(x_1,x_1,x_1) = 0$），只需对 $0 \le x \le y < 1$ 证明 $G_n(x, y, 1) \ge 0$。

对 $(x_1, x_2, x_3) = (x, y, 1)$，记：
$$\delta_x := \Delta(x,x,1), \qquad \delta_y := \Delta(y,y,1) > 0\ (y < 1), \qquad \Delta_0 := \Delta(x,y,1),$$
$$S_1 := \sqrt{\Delta(y,y,x)\Delta(1,1,x)}, \qquad S_2 := \sqrt{\Delta(x,x,y)\Delta(1,1,y)}, \qquad S_3 := \sqrt{\delta_x \delta_y},$$
$$Q := S_1^2 + S_2^2 = \Delta(y,y,x)\Delta(1,1,x) + \Delta(x,x,y)\Delta(1,1,y),$$
$$D := \Delta_0^2 - \delta_x \delta_y, \qquad T' := \Delta_0(\delta_x + \delta_y) + 2\delta_x \delta_y.$$
利用两步初等代数下界消除全部三个平方根 $S_1, S_2, S_3$：
1. 由 $S_1, S_2 \ge 0$，有 $(S_1 + S_2)^2 = S_1^2 + S_2^2 + 2 S_1 S_2 \ge Q \implies S_1 + S_2 \ge \sqrt{Q}$，故 $G_n(x,y,1) \ge \sqrt{Q} - (\Delta_0 - S_3)$。
2. 若 $D \le 0$，则 $\Delta_0 \le S_3$，$G_n(x,y,1) \ge \sqrt{Q} \ge 0$ 自动成立。若 $D > 0$，则 $\Delta_0 > 0$ 且 $\delta_x + \delta_y \ge \delta_y > 0$，利用几何—调和均值不等式（GM–HM）$S_3 = \sqrt{\delta_x \delta_y} \ge \frac{2\delta_x \delta_y}{\delta_x + \delta_y}$ 得：
   $$\Delta_0 - S_3 = \frac{\Delta_0^2 - S_3^2}{\Delta_0 + S_3} \ \le\ \frac{D}{\Delta_0 + \frac{2\delta_x \delta_y}{\delta_x + \delta_y}} = \frac{D(\delta_x + \delta_y)}{T'}.$$
   因此当 $\sqrt{Q}\,T' \ge D(\delta_x + \delta_y)$ 时必有 $G_n(x,y,1) \ge 0$；因 $D > 0$ 时两端均非负，平方后化归为无平方根准则：
   $$P_n(x,y) := Q\,T'^2 - D^2(\delta_x + \delta_y)^2 \ge 0 \qquad \forall\, 0 \le x \le y < 1.$$
   *（注：作者在 Section 4 末特别指出，若用粗糙界 $S_3 \ge 0$ 替代 GM–HM，所得条件 $Q\Delta_0^2 - D^2 \ge 0$ 在边界 $x = 0, y \gtrsim 0.45$ 处对 $n=3$ 与 $n=4$ 均会失效变为负值。）*

### 3.5 第五步：有理化幂代换与边界重根因子整除（Lemma 7(a)）

令 $k = 1$（当 $3 \mid n$，如 $n = 3$）或 $k = 3$（当 $3 \nmid n$，如 $n = 4$），在闭三角形域
$$\Theta := \big\{(X,Y) \in \mathbb{R}^2 : 0 \le X \le Y \le 1\big\}$$
上作代换 $x = X^k, y = Y^k$。此时 $(xyz)^{n/3} = (XYZ)^{kn/3}$ 化为整数次单项式，所有 $\Delta$ 项及
$$\mathcal{P}_n(X,Y) := P_n(X^k, Y^k) \in \mathbb{Q}[X,Y]$$
均成为有理系数二元多项式，总次数为 $\deg \mathcal{P}_n = 6 k n$（$n=3$ 时为 $18$；$n=4$ 时为 $72$）。
- 在斜边 $X = Y$ 上，$x = y \implies D = 0$ 且 $Q$ 中含因子 $\Delta(x,x,x) = 0$（事实上 $\Delta(x,x,z)$ 在 $x=z$ 处具有二阶零点），故 $\mathcal{P}_n$ 含重因子 $(Y - X)^2$；
- 在顶边 $Y = 1$ 上，$y = 1 \implies \delta_y = 0$、$D = \Delta_0^2$、$T' = \Delta_0 \delta_x$、$Q = \Delta(1,1,x)^2 + \Delta(x,x,1)\Delta(1,1,1) = \Delta_0^2$，两端精确抵消且一阶导亦为零，故 $\mathcal{P}_n$ 含重因子 $(1 - Y)^2$。

在 $\mathbb{Q}[X,Y]$ 上做精确多项式除法（余式严格为零），得
$$\mathcal{P}_n(X,Y) = (Y - X)^2 (1 - Y)^2 R_n(X,Y), \qquad R_n \in \mathbb{Q}[X,Y], \quad \deg R_n = 6kn - 4.$$

### 3.6 第六步：三坐标图角点吹开（Three-Chart Blow-up）与张量积 Bernstein 正性证书（Lemma 7(b)）

商多项式 $R_n(X,Y)$ 在 $\Theta$ 的内部及边上严格为正，但在两个顶点 $(0,0)$ 与 $(1,1)$ 处仍分别具有 $\omega_0$ 阶与 $\omega_1$ 阶零点。若直接在包含这两个顶点的矩形上作 Bernstein 展开，顶点处的 Bernstein 系数必为 $0$，且高阶退化会导致邻近内部控制系数出现负值。为此，Hägele 将 $\Theta$ 划分为三个覆盖子域，并在两个奇异顶点处引入爆破（blow-up）坐标消去零点因子：

1. **Chart I（右上角邻域 $X \ge \frac{1}{2}$，消去 $(1,1)$ 处 $\omega_1$ 阶零点）**：
   令 $a = Y - X \ge 0$，$b = 1 - Y \ge 0$（即 $X = 1 - a - b, Y = 1 - b$）。将 $R_n$ 改写为 $(a,b)$ 的多项式，其最低总次数即为 $(1,1)$ 处的零点阶数 $\omega_1$。作极坐标式扇形吹开代换：
   $$a = s t, \qquad b = s(1 - t), \qquad (s, t) \in \left[0, \tfrac{1}{2}\right] \times [0, 1]$$
   （对应 $s = a + b = 1 - X \in [0, \frac{1}{2}]$，$t = \frac{Y-X}{1-X} \in [0, 1]$），约去因子 $s^{\omega_1}$ 得到多项式
   $$R_{n,\mathrm{I}}(s, t) := s^{-\omega_1} R_n\big(1 - s,\, 1 - s(1 - t)\big) \in \mathbb{Q}[s, t], \qquad (s, t) \in \left[0, \tfrac{1}{2}\right] \times [0, 1].$$
2. **Chart II（左下角邻域 $Y \le \frac{1}{2}$，消去 $(0,0)$ 处 $\omega_0$ 阶零点）**：
   记 $R_n(X,Y)$ 的最低总次数为 $\omega_0$。作吹开代换 $X = r Y$，约去因子 $Y^{\omega_0}$ 得到多项式
   $$R_{n,\mathrm{II}}(r, Y) := Y^{-\omega_0} R_n(r Y, Y) \in \mathbb{Q}[r, Y], \qquad (r, Y) \in [0, 1] \times \left[0, \tfrac{1}{2}\right].$$
3. **Chart III（左上矩形域 $X \le \frac{1}{2} \le Y$，远离两奇异角点）**：
   无需坐标变换，直接考察 $R_{n,\mathrm{III}}(X, Y) := R_n(X, Y)$ 在盒域 $\left[0, \frac{1}{2}\right] \times \left[\frac{1}{2}, 1\right]$ 上的取值（注意该盒完全落在 $\Theta$ 内，因 $X \le \frac{1}{2} \le Y \implies X \le Y$）。

对任意 $(X,Y) \in \Theta$，必有 $Y \le \frac{1}{2}$（Chart II）、$X \le \frac{1}{2} \le Y$（Chart III）或 $X \ge \frac{1}{2}$（Chart I）三者之一成立。

**盒域张量积 Bernstein 原理**：对盒 $[u_0, u_1] \times [v_0, v_1]$ 上双次数为 $(\mu, \nu)$ 的多项式 $p(u,v)$，先作仿射重标度 $\tilde{p}(\tilde{u}, \tilde{v}) := p(u_0 + (u_1 - u_0)\tilde{u},\, v_0 + (v_1 - v_0)\tilde{v}) = \sum_{i=0}^\mu \sum_{j=0}^\nu a_{ij} \tilde{u}^i \tilde{v}^j$（$(\tilde{u},\tilde{v}) \in [0,1]^2$），再展开为张量积 Bernstein 基：
$$\tilde{p}(\tilde{u}, \tilde{v}) = \sum_{I=0}^\mu \sum_{J=0}^\nu b_{IJ} \binom{\mu}{I}\tilde{u}^I (1-\tilde{u})^{\mu-I} \binom{\nu}{J}\tilde{v}^J (1-\tilde{v})^{\nu-J},$$
其中控制系数矩阵 $(b_{IJ})$ 由两个一维下三角有理线性变换的张量积唯一确定：
$$b_{IJ} = \sum_{i=0}^I \sum_{j=0}^J \frac{\binom{I}{i}}{\binom{\mu}{i}} \frac{\binom{J}{j}}{\binom{\nu}{j}} a_{ij}.$$
因 $[0,1]^2$ 上所有 Bernstein 基函数非负且总和恒为 $1$，故 $\tilde{p}(\tilde{u},\tilde{v}) \ge \min_{I,J} b_{IJ}$。当三个坐标图的 $\min_{I,J} b_{IJ}$ 均严格大于 $0$ 时，即严格证明 $R_n \ge 0$（进而在 $\Theta \setminus \{(0,0),(1,1)\}$ 上 $R_n > 0$）。

### 3.7 作者附属代码源码架构与独立脚本复现数据表

通过直接审读 `arXiv-2611.00129v1/` 下原始附属文件源码（保持原文件零修改），作者三个附属脚本的职责与内部算法结构如下：

1. **`bmv_certificate.py`（作者原始零外部依赖精确证明程序，仅用标准库 `fractions.Fraction` 与 `math.comb`）**：
   - **多项式表示**：稀疏字典 `{(i, j): Fraction}`，表示 $\sum c_{ij} X^i Y^j$。
   - **核构造 `Fcube(e1, e2, e3)`**：直接对单项式指数对 `(e[0], e[1])` 遍历 $0 \le i \le n, 0 \le j \le n - i, l = n - i - j$ 累加 $\frac{1}{N}$，再减去指数 `c = k_ * n // 3` 的几何均值单项式，依次组装 `u` ($\delta_x$)、`v` ($\delta_y$)、`F0` ($\Delta_0$)、`Q`、`D`、`T` ($T'$) 与 `P` ($\mathcal{P}_n$)。
   - **精确整除 `div_linear(p, root_is_X)`**：将二元多项式按 $Y$ 的幂次整理为以 $\mathbb{Q}[X]$ 为系数的单变量多项式，对 $(Y - X)$ 与 $(1 - Y)$ 各执行两次综合除法（synthetic division），断言每次余式 `rem == {}` 为空，并反向乘回 `(Y-X)^2 (1-Y)^2` 校验与 `P` 完全相等（第 78–83 行）。
   - **坐标图吹开**：Chart II 直接作指数平移 `(i, j) -> (i, i + j - L)`（其中 `L = min(i + j)` 即 $\omega_0$）；Chart I 先在二维稠密网格 `grid(R)` 上用就地 Horner 位移算法 `shift(row, 1, 1)` 将 $(X,Y)$ 在 $(1,1)$ 处作 Taylor 展开 $(X,Y) = (1+X', 1+Y')$，再代入 $X' = -(a+b), Y' = -b$ 构造字典 `AB`，取 `md = min(i + j)` 即 $\omega_1$，最后按二项式展开 $a^p b^q = s^{p+q} t^p (1-t)^q$ 约去 $s^{\omega_1}$ 得到字典 `ST`。
   - **Bernstein 极小值 `bernstein_min(p, u0, u1, v0, v1)`**：对稠密网格先逐列执行 `shift(..., u0, u1 - u0)` 与一维变换 `bern(a)`，再逐行执行 `shift(..., v0, v1 - v0)` 与 `bern(row)`，取全部控制点精确分数的最小值。
2. **`sympy_crosscheck.py`（作者原始 SymPy 独立重建与逐项交叉核验脚本）**：
   - 使用 `sympy.Poly`、`div`、`subs`、`cancel` 从符号定义独立构造 $\mathcal{P}_n$、商 $R_n$、$\omega_0, \omega_1$ 与三个坐标图有理简化表达式；
   - 动态加载同目录下的 `bmv_certificate.py` 并在 `print` 前截断执行，逐个单项式比对两边生成的 $R_n$ 有理系数是否完全一致（`same == True`），再独立计算三图最小 Bernstein 系数。
3. **`numerical_checks.py`（作者原始双精度浮点抽检脚本，非证明组成部分）**：
   - 随机生成复 Gaussian Gram 半正定矩阵 $M M^*$（带尺度因子 $\{0.3, 1, 3\}$）：(1) 对 $d=3, n \in \{3,4\}$ 各抽样 $300$ 对，直接遍历全部 $\binom{n+3}{3}$ 个矩阵词求迹平均，与 Proposition 2 右端比对机器精度相对误差（约 $10^{-15}$）并记录最小正裕度；(2) 对 $d=2, 1 \le n,m \le 5$ 抽样 $200$ 对检验 Proposition 1。

**精确有理数证书完整数据表**（由本工作区独立整数算术重建脚本 `Conjectures/RefinedBMV/paper/bernstein_m3_certificate.py` 复现论文 Table 1 数据，并补全精确分数与极小值控制点下标 `(I, J)`，同时与 `bmv_certificate.py` 输出逐项核对一致）：

| 证书指标 | $n = 3$（词和 $S_{6,3}$，$(3,3)$） | $n = 4$（词和 $S_{7,3}$，$(4,3)$） |
| :--- | :--- | :--- |
| 幂代换参数 $k$（$x = X^k, y = Y^k$） | $k = 1$（$x = X$） | $k = 3$（$x = X^3$） |
| 合成总数 $N = \binom{n+2}{2}$ | $10$ | $15$ |
| $\deg \mathcal{P}_n$ / $\deg R_n$ | $18$ / $14$ | $72$ / $68$ |
| $R_n(X,Y)$ 的非零有理项个数 | $116$ | $2283$ |
| 角点零点阶数 $(\omega_0, \omega_1)$ | $(1, 8)$ | $(10, 8)$ |
| **Chart I** $\min b_{IJ}$ 及指标 `(I, J)` | $\dfrac{1227249}{88000000} \approx 1.394601 \times 10^{-2}$ `(6, 9)` | $\dfrac{370875581460626333}{112589990684262400000} \approx 3.294037 \times 10^{-3}$ `(60, 0)` |
| **Chart II** $\min b_{IJ}$ 及指标 `(I, J)` | $\dfrac{729}{3200000} = 2.278125 \times 10^{-4}$ `(14, 13)` | $\dfrac{32}{759375} \approx 4.213992 \times 10^{-5}$ `(0, 0)` |
| **Chart III** $\min b_{IJ}$ 及指标 `(I, J)` | $\dfrac{1227249}{22528000000} \approx 5.447661 \times 10^{-5}$ `(14, 9)` | $\dfrac{1032430871303871331}{4377498837804122112000000} \approx 2.358495 \times 10^{-7}$ `(0, 0)` |

*（注：对 $n=3$，Chart III 的最小 Bernstein 控制系数落在指标 `(14, 9)` 处，不在盒顶点，且与 Chart I 的最小系数相差 $2^{\omega_1} = 2^8 = 256$ 倍；对 $n=4$，Chart III 的最小 Bernstein 系数落在指标 `(0, 0)`，即论文 Section 7 Remark (i) 所指出的盒顶点值 $R_4(0, \frac{1}{2})$。）*

---

## 4. 向三个最小未决情形推广的精确数学瓶颈（原论文陈述与独立扩展分析）

### 4.1 $d = 3,\ (n,m) = (5,3)$ [$S_{8,3}$]（及对称项 $(3,5)$ [$S_{8,5}$]）

- **原论文陈述（Section 7 Remark (ii)）**：Proposition 2、Lemma 5 与 Lemma 6 对**任意** $n \ge 1$ 均严格成立；只要 $P_n(x,y) \ge 0$ 在 $0 \le x \le y < 1$ 上成立，即得 $d = 3$ 下的 $(E_{n,3})$、$(L_{n,3})$ 与 $(L_{3,n})$。作者仅写明“We have not treated $n \ge 5$ here”。
- **独立精确有理数验证（已执行认证）**：
  在不修改作者原始附属文件的前提下，通过独立精确整数算术脚本实际执行：
  `python3 -B Conjectures/RefinedBMV/paper/bernstein_m3_certificate.py`
  （一次依次验证 $n = 3, 4, 5$，总耗时约 $4\text{ s}$，末尾输出 `CERTIFIED`）。其中 $n = 5$（$k = 3$，$N = \binom{7}{2} = 21$）的三坐标图最小精确有理 Bernstein 系数全部严格为正：
  - **Chart I**（指标 `(78, 0)`）：$\dfrac{47672808761155505}{295147905179352825856} \approx 1.615218 \times 10^{-4} > 0$；
  - **Chart II**（指标 `(0, 0)`）：$\dfrac{32}{4084101} \approx 7.835262 \times 10^{-6} > 0$；
  - **Chart III**（指标 `(0, 0)`）：$\dfrac{154783828147140684629}{25715495566739201182534729728} \approx 6.019088 \times 10^{-9} > 0$；
  - 多项式规模：$\deg \mathcal{P}_5 = 90$，整除 $(Y-X)^2(1-Y)^2$ 后 $\deg R_5 = 86$，$R_5(X,Y)$ 含 $3616$ 个非零有理项，角点零点阶数 $(\omega_0, \omega_1) = (13, 8)$。
  由此在精确有理算术下已证明 $d = 3$ 的 $(E_{5,3})$（并经第 1.2 节 ALT 镜像单调性同时给出 $(E_{3,5})$，以及 $(L_{5,3}), (L_{3,5})$）。
- **向更高 $n \ge 6$ 推进的计算与理论瓶颈（扩展分析）**：
  1. **非 $3$ 倍数时的次数跃升与稠密有理运算膨胀**：当 $3 \nmid n$ 时必须取 $k = 3$，使 $\deg \mathcal{P}_n = 18n$（如 $n=6$ 时 $k=1 \implies \deg \mathcal{P}_6 = 36$，而 $n=5$ 达 $90$ 次、$n=7$ 达 $126$ 次），稠密二项式网格上的大整数有理变换开销随 $n$ 快速增大。
  2. **Chart III 观测裕度缩小与有限检验局限**：在目前已算出的三个样本 $n \in \{3, 4, 5\}$ 中，Chart III 最小控制系数（$n=3$ 落在 `(14, 9)`，$n=4, 5$ 落在顶点 `(0, 0)`）依次为 $5.45\times 10^{-5}$、$2.36\times 10^{-7}$、$6.02\times 10^{-9}$；对更大的 $n$，固定粗盒 $[0,\frac{1}{2}]\times[\frac{1}{2},1]$ 未必继续保持全正控制系数（可能需引入自适应盒细分），且逐个 $n$ 的有限计算无法替代全体 $n \in \mathbb{N}$ 的统一解析证明。

### 4.2 $d = 3,\ (n,m) = (4,4)$ [$S_{8,4}$]

- **原论文陈述（Section 7 Remark (iii)）**：被列为 $d = 3$ 下首批未覆盖的情形之一（$m = 4 > 3$，不再适用第 4 节针对三个字母 $B$ 的公式）。
- **独立路径展开与精确代数瓶颈（扩展分析）**：
  在 $A = \operatorname{diag}(a_1, a_2, a_3)$（$a_i \ge 0$）的特征基下，$|\mathcal{C}_{4,4}| = \binom{7}{3} = 35$，四元余项核为
  $$\Delta_4(x_1,x_2,x_3,x_4) = \frac{1}{35}\sum_{c_1+c_2+c_3+c_4=4} x_1^{c_1}x_2^{c_2}x_3^{c_3}x_4^{c_4} - x_1 x_2 x_3 x_4 \ge 0.$$
  *（有利代数特征：因 $n/m = 4/4 = 1$ 为整数，$\Delta_4$ 本身已是 $(a_1,a_2,a_3)$ 的四次有理多项式，无需任何分数幂代换 $x = X^k$。）*
  将全部 $3^4 = 81$ 条四步闭合路径 $(i_1,i_2,i_3,i_4) \in \{1,2,3\}^4$ 按拓扑结构精确归类（经 $200$ 组 Gaussian-integer $3\times 3$ Gram 矩阵及随机半正定输入逐一核验与直接路径求和完全相等）：
  - 单指标 $(p,p,p,p)$（$3$ 条）：$\Delta_4 = 0$；
  - $3+1$ 型双指标 $(p,p,p,q)$ 的循环移位（$24$ 条）：权重 $B_{pp}^2 |B_{pq}|^2 \ge 0$；
  - $2+2$ 邻接型 $(p,p,q,q)$（$12$ 条）与交替型 $(p,q,p,q)$（$6$ 条）：权重分别为 $B_{pp}B_{qq}|B_{pq}|^2 \ge 0$ 与 $|B_{pq}|^4 \ge 0$；
  - 三指标对角重访“8 字形”路径 $(p,q,p,r)$ 的移位（$12$ 条）：权重 $B_{pq}B_{qp}B_{pr}B_{rp} = |B_{pq}|^2 |B_{pr}|^2 \ge 0$；
  - 三指标邻接重访路径 $(p,p,q,r)$ 与 $(p,p,r,q)$ 的移位（$24$ 条）：权重分别为 $B_{pp} B_{12}B_{23}B_{31}$ 与其共轭。
  合并得 $d = 3, m = 4, n = 4$ 的**精确路径差恒等式**（其中后两项求和内 $\{q,r\} = \{1,2,3\}\setminus\{p\}$）：
  $$\begin{aligned}
  \mathcal{A}_{4,4}(A,B) - \operatorname{Tr}(AB)^4 &= 4 \sum_{1 \le p \neq q \le 3} B_{pp}^2 |B_{pq}|^2\,\Delta_4(a_p,a_p,a_p,a_q) \\
  &\quad + \sum_{1 \le p < q \le 3} \big(4 B_{pp}B_{qq}|B_{pq}|^2 + 2|B_{pq}|^4\big)\,\Delta_4(a_p,a_p,a_q,a_q) \\
  &\quad + 4 \sum_{p=1}^3 |B_{pq}|^2 |B_{pr}|^2\,\Delta_4(a_p,a_p,a_q,a_r) \\
  &\quad + 8\,\operatorname{Re}(B_{12}B_{23}B_{31}) \sum_{p=1}^3 B_{pp}\,\Delta_4(a_p,a_p,a_q,a_r).
  \end{aligned}$$
  尽管由抽屉原理 $d=3$ 中不存在四互异指标环，唯一可负项仍由单一三角形实部 $\operatorname{Re}(B_{12}B_{23}B_{31})$ 驱动，但 Hägele 的 Lemma 5 单步消元机制在此直接受阻：**$B$ 的四次齐次项结构分化，破坏了单一倒数比消元**。提取 $\Pi = \beta_1\beta_2\beta_3$ 后，负项上界为 $8\Pi |u_{12}u_{23}u_{31}\cos\Phi| \sum_{p=1}^3 \beta_p \Delta_4(a_p,a_p,a_q,a_r)$（线性依赖于 $\beta_1, \beta_2, \beta_3$），而正项混合了不同量纲比与模幂次：$\frac{\beta_p^2}{\beta_r} u_{pq}^2$、$\frac{\beta_p\beta_q}{\beta_r}(4u_{pq}^2 + 2u_{pq}^4)$ 以及 $\beta_p u_{pq}^2 u_{pr}^2$。它们不再归结为与特征值无关的三组纯倒数比 $\frac{\beta_i}{\beta_j} + \frac{\beta_j}{\beta_i}$，也无法借 $u_{ik}u_{jk} \ge u_{12}u_{13}u_{23}$ 将 $B$ 整体提因子消去。

### 4.3 $d = 4,\ (n,m) = (3,3)$ [$S_{6,3}$]

- **原论文陈述（Section 7 Remark (iii)）**：Lemma 5 依赖于 $d = 3$ 时每条无向边 $\{p,q\}$ 恰好属于唯一指标三角形；当 $d \ge 4$ 时，多个指标三角形共享同一条边，直接配对无法照搬。
- **独立代数证明：规范独立相位自由度与 $2\times 2$ 主子式放缩的有理反例（扩展分析）**：
  对任意 $d \ge 3, m = 3$，Proposition 2 的一般维精确路径差恒等式为
  $$\mathcal{A}_{n,3}(A,B) - \operatorname{Tr}\big(A^{n/3}B\big)^3 = 3 \sum_{1 \le p \neq q \le d} B_{pp}|B_{pq}|^2\,\Delta_n(a_p,a_p,a_q) + 6 \sum_{1 \le p < q < r \le d} \operatorname{Re}(B_{pq}B_{qr}B_{rp})\,\Delta_n(a_p,a_q,a_r).$$
  在 $d = 4$ 中，稠密 Hermitian 阵 $B$ 对应完全图 $K_4$ 的 $\binom{4}{2} = 6$ 条无向边（被 $\binom{4}{3} = 4$ 个指标三角形共享，每条边属于 $2$ 个三角形）；对角酉相位规范变换可消去 $4 - 1 = 3$ 个边相位，剩余 **$|E| - |V| + 1 = 6 - 4 + 1 = 3$ 个规范独立的循环相位**（四个三角形循环相位满足上边缘恒等式 $\Phi_{123} - \Phi_{124} + \Phi_{134} - \Phi_{234} \equiv 0 \pmod{2\pi}$）。更本质的障碍在于：**在 $d = 3$ 中即使丢弃 $\det B \ge 0$、仅保留 $2\times 2$ 主子式约束 $u_{pq} \in [0,1]$ 并令 $\operatorname{Re} T = -|T|$，不等式依然成立；但在 $d = 4, n = 3$ 中，若仅保留全部 $2\times 2$ 主子式约束 $u_{pq} \in [0,1]$ 并允许四个三角形同时取 $\operatorname{Re}(B_{pq}B_{qr}B_{rp}) = -|B_{pq}B_{qr}B_{rp}|$（上述相位约束在 $\Phi_{pqr} = \pi$ 时相容），所得放松不等式严格不成立！**

  **显式精确有理反例**：令 $\beta = (\beta_1, \beta_2, \beta_3, \beta_4) = \left(2, \frac{3}{2}, \frac{3}{2}, 1\right)$，构造 $4\times 4$ 实对称矩阵 $M_{pq} = s_{pq}\sqrt{\beta_p \beta_q}$，其中符号矩阵 $S = (s_{pq})$ 为
  $$S = \begin{pmatrix} 1 & 1 & -1 & 1 \\ 1 & 1 & 1 & -1 \\ -1 & 1 & 1 & 1 \\ 1 & -1 & 1 & 1 \end{pmatrix} = D\big(2I_4 - \mathbf{1}\mathbf{1}^\top\big)D, \qquad D = \operatorname{diag}(1, -1, 1, -1).$$
  不难核验：
  1. $M$ 的全部对角元 $\beta_p > 0$，全部 $2\times 2$ 主子式均为 $\beta_p\beta_q(1 - (\pm 1)^2) = 0 \ge 0$（即对所有 $p \neq q$ 有 $u_{pq} = 1 \in [0,1]$）；
  2. $M$ 的**全部四个指标三角形**乘积均为负：
     $$s_{12}s_{23}s_{31} = s_{12}s_{24}s_{41} = s_{13}s_{34}s_{41} = s_{23}s_{34}s_{42} = -1 \implies M_{pq}M_{qr}M_{rp} = -\beta_p\beta_q\beta_r.$$
  3. 取对角阵 $A = \operatorname{diag}\left(0, \frac{2}{3}, \frac{2}{3}, 1\right)$，代入 $n = 3$ 的路径差公式做精确有理数计算，正项之和为 $\frac{533}{60}$，负项之和为 $-\frac{149}{12}$，合计为
     $$3 \sum_{1 \le p \neq q \le 4} M_{pp}|M_{pq}|^2\,\Delta_3(a_p,a_p,a_q) + 6 \sum_{1 \le p < q < r \le 4} M_{pq}M_{qr}M_{rp}\,\Delta_3(a_p,a_q,a_r) = \frac{533}{60} - \frac{149}{12} = -\frac{53}{15} < 0.$$
  4. $M$ 之所以不构成 $(E_{3,3})$ 的真实反例，恰在于 $S$ 对角符号相似于 $2I_4 - \mathbf{1}\mathbf{1}^\top$，其特征值为 **$2$（重数 $3$）与 $-2$（重数 $1$）**，且每个 $3\times 3$ 主子式行列式均为 $\det M_{\hat{k},\hat{k}} = -4\prod_{i\neq k}\beta_i < 0$，违反了 $3\times 3$ 主子矩阵半正定性！

  **核心结论**：对 $d \ge 4, m = 3$，任何仅将正项按边拆分并用 $2\times 2$ 主子式界 $u_{pq} \le 1$ 独立抵消各三角形模 $|B_{pq}B_{qr}B_{rp}|$ 的 AM–GM 方案在数学上必然失败；**证明必须实质性引入 $B$ 的 $3\times 3$（或 $4\times 4$）主子矩阵半正定性，以约束四个三角形之间的循环相位相关性。**

---

## 5. 升级 Hägele 证书方法的可执行技术路线（独立扩展分析与规划）

### 5.1 已完成的 $d = 3,\ (5,3)$ [$S_{8,3}$] 认证与高阶 $n \ge 6$ 自适应盒细分

1. **已完成 $(E_{5,3})$（含 $(E_{3,5})$ 及 $(L_{5,3}), (L_{3,5})$）的独立精确有理认证**：
   本任务已保留作者原始附属文件不变，通过独立整数算术脚本实际运行 `python3 -B Conjectures/RefinedBMV/paper/bernstein_m3_certificate.py`（耗时约 $4\text{ s}$，输出 `CERTIFIED`），完成了 $d = 3$ 下 $n = 5$（词和 $S_{8,3}$）的精确有理三坐标图 Bernstein 认证（精确最小分数见第 4.1 节）。至此，$d = 3$ 下词长 $8$ 的未决情形仅余 $(n,m) = (4,4)$ [$S_{8,4}$]。
2. **面向 $n \ge 6$ 的自适应盒细分（Adaptive Dyadic Box Subdivision）与低次 SOS 替代**：
   针对更高 $n$（尤其 $3 \nmid n$）下粗盒控制点可能出现负值及高次稠密二项式变换变慢的问题，可将固定三盒升级为队列驱动的二进盒二分法（仅对 $\min b_{IJ} \le 0$ 的子盒借 de Casteljau 算法对半剖分），或在三个吹开坐标图上改用稀疏有理 Putinar SOS 证书。

### 5.2 攻克 $d = 4,\ (3,3)$ [$S_{6,3}$]：基于 Schur 乘积定理的半定核分配框架（精确恒等式与充分条件）

针对第 4.3 节揭示的“必须调用 $3\times 3$ 主子矩阵半正定性”这一本质要求，建立如下**独立推导的 Schur–Hadamard 半定分解路线**：

- **精确代数恒等式**：设 $d \ge 3$，固定对角谱 $A = \operatorname{diag}(a_1, \dots, a_d)$（$a_i \ge 0$）。对每个指标 $k \in \{1, \dots, d\}$，记删去第 $k$ 行与第 $k$ 列所得的 $(d-1)\times(d-1)$ 主子矩阵为 $B_{\hat{k},\hat{k}} := (B_{ij})_{i\neq k,\, j\neq k}$，列向量为 $v_k := (B_{ik})_{i\neq k} \in \mathbb{C}^{d-1}$，并引入以 $\{1,\dots,d\}\setminus\{k\}$ 为行列指标的 $(d-1)\times(d-1)$ 实对称矩阵 $K^{(k)} = \big(K^{(k)}_{ij}\big)_{i,j \neq k}$。若矩阵族 $\{K^{(k)}\}_{k=1}^d$ 满足如下线性分配约束：
  $$\begin{aligned}
  K^{(k)}_{ii} &= 3\,\Delta_n(a_i, a_i, a_k) \qquad &&\forall\, k \in \{1,\dots,d\},\ i \neq k, \\
  K^{(k)}_{ij} + K^{(i)}_{jk} + K^{(j)}_{ki} &= 3\,\Delta_n(a_i, a_j, a_k) \qquad &&\forall\, 1 \le i < j < k \le d,
  \end{aligned}$$
  则展开 $\overline{(v_k)_i}\, B_{ij} K^{(k)}_{ij} (v_k)_j = B_{ki} B_{ij} B_{jk} K^{(k)}_{ij}$（对角项 $i=j$ 给出 $B_{ii}|B_{ik}|^2 K^{(k)}_{ii}$，非对角项 $\{i,j\}$ 合并给出 $2 K^{(k)}_{ij}\operatorname{Re}(B_{ij}B_{jk}B_{ki})$），对 $k = 1,\dots,d$ 求和即得**精确恒等式**：
  $$\mathcal{A}_{n,3}(A,B) - \operatorname{Tr}\big(A^{n/3}B\big)^3 = \sum_{k=1}^d v_k^* \Big(B_{\hat{k},\hat{k}} \circ K^{(k)}\Big) v_k,$$
  其中 $\circ$ 表示矩阵 Hadamard（逐元）乘积。
- **基于 Schur Product Theorem 的充分条件**：
  当 $B \succeq 0$ 时，每个主子矩阵 $B_{\hat{k},\hat{k}} \succeq 0$。若对给定谱 $a = (a_1,\dots,a_d)$ 存在满足上述线性约束的**半正定实对称矩阵族 $K^{(k)} \succeq 0\ (k=1,\dots,d)$**，则由 **Schur product theorem** 知 $B_{\hat{k},\hat{k}} \circ K^{(k)} \succeq 0$，从而每一项二次型 $v_k^*(B_{\hat{k},\hat{k}} \circ K^{(k)})v_k \ge 0$，直接推出 $(E_{n,3})$ 对该谱 $a$ 与任意 $B \succeq 0$ 成立！
  - **$d = 3$ 退化一致性**：当 $d = 3$ 时，每个 $K^{(k)}$ 为 $2\times 2$ 实对称阵，$K^{(k)} \succeq 0 \iff |K^{(k)}_{ij}| \le 3\sqrt{\Delta_{ik}(a)\Delta_{jk}(a)}$；满足 $K^{(3)}_{12} + K^{(1)}_{23} + K^{(2)}_{31} = 3\Delta_n(a_1,a_2,a_3)$ 的半正定解存在**当且仅当** Hägele 的 $G_n(a) \ge 0$ 成立。
  - **$d = 4$ 跨三角形耦合机制**：当 $d = 4$（如 $n = 3$，$S_{6,3}$）时，共有 $4$ 个 $3\times 3$ 实对称阵 $K^{(1)}, K^{(2)}, K^{(3)}, K^{(4)} \succeq 0$（含 $4 \times 3 = 12$ 个非对角实自由变量，受 $4$ 个三角形和式线性约束，剩余 $8$ 个连续自由度），在多三角形共享边之间自适应调配权重，并自动引入了 $3\times 3$ 主子阵 $B_{\hat{k},\hat{k}} \succeq 0$ 的相位约束（例如第 4.3 节的反例矩阵 $M$ 因 $M_{\hat{k},\hat{k}} \nsucceq 0$ 而被自然排除）。
- **分阶段实施与证伪边界（重要提醒：上述可行性目前仅为待验充分条件，尚未证明泛谱成立）**：
  1. **阶段一（单形网格高精度内点法 SDP 扫描）**：利用齐次性与对称性将 $d=4, n=3$ 的特征值约化至三维有序单形 $0 \le a_1 \le a_2 \le a_3 \le a_4 = 1$（包括退化边界面 $a_1=0$、$a_i=a_j$ 邻域），用高精度 SDP 求解器（如 Clarabel / MOSEK / SDPA-GMP）求解最大化 $\min_k \lambda_{\min}(K^{(k)})$ 的可行性问题。*注：若在某谱点严格不可行，仅排除该四块 $3\times 3$ Hadamard 分解充分条件，不否定 $(E_{3,3})$ 本身（届时需升级至包含 $4\times 4$ 整体 $B \succeq 0$ 约束的四次 Gram SOS）。*
  2. **阶段二（参数化有理矩阵证书构造）**：若泛谱可行，通过构造 $8$ 个自由非对角元关于 $(a_1,a_2,a_3,a_4)$ 的齐次有理/多项式参数化，将四个 $3\times 3$ 矩阵 $K^{(k)}(a) \succeq 0$ 的半正定性转化为其各阶主子式（因 $n=3 \implies k=1$ 无分数幂，均为关于 $a$ 的有理函数/多项式）在三维有序单形上的多变量 Bernstein 或 SOS 正性证书。

### 5.3 攻克 $d = 3,\ (4,4)$ [$S_{8,4}$] 与退化谱反例排除：精确相位下界与 Cholesky SOS 路线

1. **通用与特定维度的 $(E_{n,m})$ 退化边界排除条件（缩小搜索与认证域）**：
   - **秩 $1$ 矩阵排除（任意 $d, n, m$）**：若 $\operatorname{rank}(B) \le 1$（$B = v v^*$），则在 $A$ 的特征基下所有闭合路径权重 $w(i) = \prod_{j=1}^m |v_{i_j}|^2 \ge 0$，由 Proposition 1 立得 $(E_{n,m})$；若 $\operatorname{rank}(A) \le 1$（$A = \lambda u u^*$，$\lambda \ge 0, \|u\|_2 = 1$，$n \ge 1$），则每个合成迹 $t(c)$ 按非零指数切分为 $\lambda^n \prod_{\nu=1}^l (u^* B^{r_\nu} u)$（$r_\nu \ge 1, \sum_\nu r_\nu = m$），由 $B \succeq 0$ 谱分布上的幂函数凸性（Jensen 不等式 $u^* B^r u \ge (u^* B u)^r$）逐项给出 $t(c) \ge \lambda^n (u^* B u)^m = \operatorname{Tr}(A^{n/m}B)^m$。故任何反例必满足 $\operatorname{rank}(A) \ge 2$ 且 $\operatorname{rank}(B) \ge 2$。
   - **$d = 4, m = 3$ 的双特征值谱排除**：若 $A \succeq 0$ 至多只有**两种互异特征值**（如重数 $3+1$ 或 $2+2$），可在 $A$ 的各个特征子空间内部作分块酉变换将 $B$ 的对应主对角块对角化，使一切满足 $a_p = a_q\ (p \neq q)$ 的非对角元 $B_{pq} = 0$。由抽屉原理，任何互异三元组 $\{p,q,r\}$ 必含至少一对相同特征值指标，从而三角形权重 $B_{pq}B_{qr}B_{rp} = 0$ 恒消失，余下二指标项全非负，$(E_{n,3})$ 自动成立。

2. **$d = 3, (4,4)$ 的精确 $3\times 3$ 半正定相位下界与分域代数约化**：
   对 $d = 3, (n,m) = (4,4)$，记归一化模 $(u, v, w) := (u_{12}, u_{23}, u_{31}) \in [0,1]^3$ 与归一化三角形实部 $t := \frac{\operatorname{Re}(B_{12}B_{23}B_{31})}{\Pi} = u v w \cos\Phi$。联合 $\cos\Phi \ge -1$ 与 $3\times 3$ 行列式非负约束 $\frac{\det B}{\Pi} = 1 - u^2 - v^2 - w^2 + 2t \ge 0$，在固定 $(\beta_1,\beta_2,\beta_3)$ 与 $(u,v,w)$ 下，$t$ 的**精确可达下端点**由两支分段代数函数给出：
   $$t \ \ge\ \max\!\left(-u v w,\ \frac{u^2 + v^2 + w^2 - 1}{2}\right).$$
   将此精确下界代入第 4.2 节四步路径差恒等式（因 $n/m = 1$，关于特征值 $(a_1,a_2,a_3)$ 无分数幂），可直接在两支半代数域 $\big\{u^2+v^2+w^2 + 2uvw \le 1\big\}$ 与 $\big\{u^2+v^2+w^2 + 2uvw \ge 1,\ \text{且 } 1 - u^2 - v^2 - w^2 + 2uvw \ge 0\big\}$ 上分别检验并构造关于 $(\beta, u, v, w, a)$ 的分域多项式 SOS 证书。

3. **无分段全局多项式方案（Cholesky 参数化）**：
   若需避免上述 `max` 分支，可令 $B = L L^*$，利用对角酉相位规范将前两个非对角元旋为实数：
   $$L = \begin{pmatrix} \ell_{11} & 0 & 0 \\ \ell_{21} & \ell_{22} & 0 \\ \ell_{31} & \ell_{32} + i\,\omega_{32} & \ell_{33} \end{pmatrix}, \qquad \ell_{11}, \ell_{22}, \ell_{33}, \ell_{21}, \ell_{31}, \ell_{32}, \omega_{32} \in \mathbb{R}.$$
   矩阵 $L$ 含 $7$ 个实参数，利用 $B$ 的四次齐次性固定一项独立尺度归一后约化为 $6$ 个自由实变量（且 $\omega_{32}$ 在迹差展开式中仅以偶次幂 $\omega_{32}^2$ 出现）。需注意：不同于消去 $B$ 后的三特征值函数 $G_n$，保留 $B$ 的路径差在两特征值重合（如 $a_1 = a_2 \neq a_3$）时并不恒为零（因含正项 $\Delta_4(a_1,a_1,a_3,a_3) > 0$），故**不能**全局提取 $(a_i - a_j)^2$ 因子，应直接基于 Newton 多面体剪枝与块对角 SDP 求解有理 SOS 分解。

### 5.4 精确有理化证书恢复（Exact Rational Recovery）与形式化衔接原则

1. **从浮点 SDP 到精确有理 $L D L^\top$ / SOS 证书的通用恢复流程**：
   - 当待证多项式（或矩阵值多项式）在紧半代数域或吹开坐标图上具有严格正定 Gram 矩阵 $\tilde{G} \succ 0$（满足系数匹配线性约束 $\mathcal{L}(G) = p$）时，将浮点解 $\tilde{G}$ 近似为对称有理矩阵 $G_0$，在约束仿射子空间上做精确有理投影修正线性残差 $G = G_0 + \mathcal{L}^\dagger(p - \mathcal{L}(G_0))$，再对 $G$ 执行无平方根精确有理 $L D L^\top$ 分解；只要对角有理主元全部严格为正（$d_r \in \mathbb{Q}_{>0}$），即得无近似误差的有理平方和恒等式 $p = \sum_r d_r q_r^2$。
   - 若原多项式在边界或角点存在高阶退化零点导致 Gram 矩阵无严格正定内点，须先如 Hägele 第 3.5–3.6 节那样在 $\mathbb{Q}$ 上精确整除边界零因子并对奇异角点做吹开代换（blow-up chart），在严格正的商多项式上再执行有理 Bernstein 展开或有理 SOS 恢复。
2. **形式化中的整数幂解耦**：
   - 对 $n = m$ 情形（如 $d \in \{3,4\}$ 的 $(E_{3,3})$ 与 $d=3$ 的 $(E_{4,4})$），不等式 $\binom{2m}{m}^{-1}\operatorname{Tr} S_{2m,m}(A,B) \ge \operatorname{Tr}(AB)^m$ 仅含矩阵整数次乘法；对 $m = 3, 3 \nmid n$ 情形（如 $(E_{4,3}), (E_{5,3})$），亦可令 $A = C^3\ (C \succeq 0)$ 等价改写为纯整数幂矩阵不等式 $\mathcal{A}_{n,3}(C^3, B) \ge \operatorname{Tr}(C^n B)^3$。由此可将纯代数矩阵迹定理 $(E_{n,m})$ 的形式化认证与矩阵指数分析引理（Lemma 2 的 Araki–Lieb–Thirring 及 Lie–Trotter 极限）完全解耦。
