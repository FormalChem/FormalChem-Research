# 全局 Perdew–Sun 精确交换上界（$F_x < 1.174$ 与 $C/2^{1/3} < 0.867$）的全秩与紧算子 Lean 4 机器证明

> **一句话核心结论**：针对三维空间 $L^2(\mathbb{R}^3,\mathbb{C})$ 上任意满足泡利不相容原理 $0 \le T \le 1$ 的费米子单粒子约化密度矩阵——涵盖有限秩、可数秩、迹类以及一般紧正自伴算子（经由显式谱表示与谱密度形式化）——我们在 **Lean 4.36.0 内核中零外部数值预言机地证毕**单自旋精确交换常数满足 $C < 1.09235112$，给出 $C/2^{1/3} < 0.86699966 < 0.867$，并由此直接蕴含略宽的全局增强因子基准 $F_x = C/C_{\mathrm{Dirac}} < 1.17390748 < 1.174$，将 Lewin–Lieb–Seiringer（2022）到 Lane–Emden 猜想常数 $C_1$ 之间的差距缩减了 **$99.660\%$**。与同期 Ye Li 预印本（`arXiv:2612.19596v2`，报告 $C \le 1.091840$ 及全部双电子 Slater 行列式的 $C_1$ 尖锐界，尚待同行评审及其计算证书的独立核验）相比，本文的独特贡献在于**纯 Lean 4.36.0 内核端到端全链认证**（5,237 模块、122,460 条审计声明）以及**面向连续算子与四类嵌套 1-RDM 的显式泛函形式化**。
>
> - **英文原题**：*Unconditional Machine-Checked Proof of the Global Perdew–Sun Exact-Exchange Bounds ($F_x < 1.174$ and $C / 2^{1/3} < 0.867$) for All Finite-Rank, Trace-Class, and Compact One-Body Density Matrices*（20 页，[阅读全文 `main.pdf`](paper/main.pdf) | [LaTeX 源码 `main.tex`](paper/main.tex)）
> - **Lean 4 形式化目录**：[`studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/`](../../studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/)（含 25 个前置解析模块与 5,212 个核心证明模块，严格仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`）
> - **Stage 8 已合并进展**：[`studies/perdew-sun-exact-exchange/workspaces/Stage8N2Sharp/`](../../studies/perdew-sun-exact-exchange/workspaces/Stage8N2Sharp/) 给出双电子尖锐界（`sharp_constants : C2 = C1 ∧ 1091817185 / 10^9 < C1`，19 个模块、476 条审计声明），[`studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/`](../../studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/) 给出通用 $D=128$ 轮廓证书的无条件证明（`C < 1091996806736 / 10^12`，即 $C < 1.091996806736$，$F_x < 1.173526710847$；204 个 Stage 8 模块），两者均仅依赖标准三公理。更一般的高维轮廓（如 $D=512$）尚未形式化，本文不作宣称。

---

## 一、背景与横亘四十年的“加性包络高墙”

在量子化学与凝聚态物理的密度泛函理论（DFT）中，用电子密度 $\rho(x)$ 的局域积分直接控制非局域库仑交换能，是构造非经验半局域泛函（如 PBE 与 SCAN）的理论基石。这一领域有两项密切相关但数学定义截然不同的普适常数，必须严格区分：

1. **多体间接库仑 Lieb–Oxford 常数 $C_{\mathrm{LO}}$**：约束任意关联 $N$ 电子波函数或混合态的总间接库仑能（直接 Hartree 排斥能减去完整多体电子间排斥能）。
2. **Kohn–Sham（Slater / Hartree–Fock）精确交换常数 $C_{\mathrm{pol}}$**：约束单自旋通道费米子单粒子约化密度矩阵（1-RDM）$0 \le T \le 1$（积分核为 $\gamma(x,y)$，密度为 $\rho(x) = \gamma(x,x)$）的纯 Fock 精确交换能幅值：

$$-E_x[\gamma] \;:=\; \frac{1}{2}\iint_{\mathbb{R}^3\times\mathbb{R}^3} \frac{\lvert\gamma(x,y)\rvert^2}{\lvert x-y\rvert}\,\mathrm{d}x\,\mathrm{d}y \;\le\; C_{\mathrm{pol}} \int_{\mathbb{R}^3} \rho(x)^{4/3}\,\mathrm{d}x.$$

本文专门研究上式中的精确交换常数 $C_{\mathrm{pol}}$，以及与其等价的两个标准归一化口径：自旋非极化（闭壳层）常数 $C_{\mathrm{unpol}} = C_{\mathrm{pol}}/2^{1/3}$，以及相对于 Dirac 均匀电子气交换常数 $C_{\mathrm{Dirac}} = \frac{3}{4}(6/\pi)^{1/3} \approx 0.9305257363$ 的全局交换增强因子 $F_x = C_{\mathrm{pol}}/C_{\mathrm{Dirac}}$。

在非经验泛函设计中，Perdew、Ruzsinszky、Sun 与 Burke（2014）及 Sun 等人（2015）在 SCAN 泛函中将单轨道极值作为关键精确约束，提出全局增强因子阈值 $F_x = 1.174$（对应 $C_{\mathrm{PS}} \approx 1.0924372$）；Perdew 与 Sun（2022）及 Crisostomo 等人（2023）进一步给出略更严格的非极化十进制基准 $C_{\mathrm{unpol}} = 0.867$（对应 $C_{0.867} = 0.867\cdot 2^{1/3} \approx 1.0923516$，$F_x \approx 1.17390794$），并猜想单轨道（$N=1$）Lane–Emden $n=3$ 多方球常数 $C_1 \approx 1.0918171858$（$F_x(C_1) \approx 1.1733337$）就是一切电子基态的最优普适上界。需要强调的是，$0.867$ 与 $1.174$ 并非两条独立的物理阈值，而是同一单自旋不等式的两种相近数值归一化口径：由于 $C_{0.867}$ 比 $C_{\mathrm{PS}}$ 紧约 $8.57\times 10^{-5}$，证明 $C/2^{1/3} < 0.867$ 即直接蕴含 $F_x = C/C_{\mathrm{Dirac}} < 1.174$。

然而，严格的数学证明长期被一堵结构性高墙挡在门外。经典交换不等式仅用到交换空穴 $P(x,y) := \lvert\gamma(x,y)\rvert^2$ 的标量性质——逐点界 $0 \le P(x,y) \le \rho(x)\rho(y)$ 与边际求和规则 $\int P(x,y)\,\mathrm{d}y \le \rho(x)$。Lewin、Lieb 与 Seiringer（2022）指出，任何只依赖单点加性控制函数去上界化 $1/\lvert x-y\rvert$ 的方法，在均匀电子气处必然触及**负关联加性包络势垒**：

$$C_{\mathrm{barrier}} \;=\; \frac{3}{2}\left(\frac{\pi}{6}\right)^{1/3} \;\approx\; 1.2089939655 \qquad (F_x \approx 1.2992590).$$

因此，已发表的同行评审一般密度上界——Lewin–Lieb–Seiringer（2022）的 $C_{\mathrm{pol}} \le 1.2490$（$F_x \le 1.3423$）以及 Ye Li（Phys. Rev. A, 2026）的 $C_{\mathrm{pol}} \le 1.2097$（$F_x \approx 1.3000$）——均严格位于这堵高墙之上。与此同时，在 2026 年 12 月的公开预印本中，Ye Li（`arXiv:2612.19596`：v1 于 2026 年 12 月 12 日报告 $C \le 1.0935$；v2 于 2026 年 12 月 15 日报告 $C \le 1.091840$，即 $C - C_1 < 2.3\times 10^{-5}$，并建立了全部双电子 Slater 行列式含同自旋双轨道情形的 $C_1$ 尖锐界）给出了数值上更紧的界；该预印本目前尚待同行评审及其计算证书的独立核验。

---

## 二、核心结论速览

在 Lean 4.36.0 内核中，本文构造并严格验证了具有 55 位分子与 54 位分母的精确有理常数 $C := \texttt{Stage7C.C} = 1.0923511199999999\ldots$（论文式 (2.7)），证明对 $L^2(\mathbb{R}^3,\mathbb{C})$ 上全部四类嵌套 1-RDM（任意有限秩、可数秩、迹类及经谱表示刻画的紧正自伴算子 $0 \le T \le 1$，论文 Theorems 2.5–2.8；其中广义实数形式无需任何可积性假设，有限实值 Bochner 形式假设 $\rho^{4/3}\in L^1(\mathbb{R}^3)$ 且在非迹类可数秩情形保留 $\rho^\infty$ 几乎处处有限条件），精确交换不等式成立且满足：

$$C < 1.09235112, \qquad \frac{C}{2^{1/3}} < 0.86699966 < 0.867 \;\Longrightarrow\; F_x = \frac{C}{C_{\mathrm{Dirac}}} < 1.17390748 < 1.174.$$

该结果相对 $C_{0.867}$ 留出 $4.303\times 10^{-7}$ 的严格余量，相对 $C_{\mathrm{PS}}$ 留出 $8.609\times 10^{-5}$ 的严格余量，将 Lewin–Lieb–Seiringer（$1.2490$）到 $C_1$ 之间的差距缩减了 $(1.2490 - C)/(1.2490 - C_1) = 99.6603\%$。下表与 `main.pdf` Table 1 逐行对应，汇总了精确交换常数的演进脉络与各自验证基础：

| 上界来源 / 基准 | 单自旋 $C_{\mathrm{pol}}$ | 非极化 $C_{\mathrm{unpol}}$ | 增强因子 $F_x$ | 验证基础 |
| :--- | ---: | ---: | ---: | :--- |
| Lewin–Lieb–Seiringer (2022) | $1.2490$ | $0.99133$ | $1.3423$ | 已发表解析证明 |
| Ye Li (PRA 2026) | $1.2097$ | $0.96014$ | $1.3000$ | 已发表解析 + 证书 |
| 加性包络势垒 $C_{\mathrm{barrier}}$ | $1.2089940$ | $0.9595792$ | $1.2992590$ | 均匀电子气加性极限 |
| 早期 `M1MellinCertified` (`studies/perdew-sun-exact-exchange/workspaces/SchurPSD/lean/`) | $1.1410331$ | $0.9056386$ | $1.2262241$ | Lean 4 内核（有限/迹类） |
| 伴随工作 `lean/Conjectures/PerdewSunFx/Sub120/`（5 通道） | $1.1158556$ | $0.8856552$ | $1.1991668$ | Lean 4 内核（有限秩） |
| 全局 SCAN 基准 $F_x = 1.174$ | $1.0924372$ | $0.8670680$ | $1.1740000$ | 对比目标线 |
| 非极化十进制基准 $0.867$ | $1.0923516$ | $0.8670000$ | $1.1739079$ | 对比目标线（强于 $1.174$） |
| **本文（`studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/`）** | **$< 1.09235112$** | **$< 0.86699966$** | **$< 1.17390748$** | **Lean 4.36.0 内核（全秩与紧算子）** |
| 独立 C++17/`Arb` 记录（`6a_break_0867`） | $\le 1.0922911$ | $\le 0.8669520$ | $\le 1.1738430$ | 非 Lean SSE2 + `Arb` |
| Ye Li (2026 年 12 月预印本，`arXiv:2612.19596v2`) | $\le 1.091840$ | $\le 0.8665940$ | $\le 1.1733582$ | 公开预印本（计算证书待同行评审与独立核验） |
| 猜想最优值 $C_1$（Lane–Emden $n=3$） | $1.0918172$ | $0.8665759$ | $1.1733337$ | 单轨道极值（$N \ge 3$ 与一般 $0 \le T \le 1$ 尚未证毕） |

*(注：经典多体间接库仑 Lieb–Oxford 常数 $C_{\mathrm{LO}}$ 属于另一问题，例如 Lieb–Oxford（1981）、Chan–Handy（1999）、Lewin–Lieb–Seiringer（2022）与 Pálsson（2026）突破离子球值的多体进展均针对关联多体间接库仑能，不与上表的单粒子精确交换常数混排。)*

---

## 三、证明的灵魂：四项环环相扣的核心思想

要翻越 $C_{\mathrm{barrier}} \approx 1.208994$ 并一直推进到距 $C_1$ 仅剩 $5.34\times 10^{-4}$ 的位置，再将全部数值认证与泛函延拓装入 Lean 内核，论文依靠四个层次分明的数学与算法支柱。下图展示了从三维算子约束到全秩内核主定理的完整逻辑链：

```mermaid
flowchart TD
    A["1. 复 Hermitian Schur-Bochner 正定对偶 (Sec. 3)"] --> B["2. 无间隙二维切片划分与直接非正化 u*R(t,u) <= 0 (Sec. 4)"]
    B --> C1["小尺度条带: 58 块径向面板 (Small.lean)"]
    B --> C2["大半径尾部: 134/134 尾板与孤立负向最慢 Yukawa 通道 (Direct/TailClosure)"]
    B --> C3["紧内部区域: 133 时间带与 18,057 叶盒 (Cover00-Cover13)"]
    C3 --> D1["带 0..70 (71 带): 六阶段反射算术级联 (SignPrefix.lean)"]
    C3 --> D2["带 71..132 (62 带): 80 位定点 + 基数打包 + 变阶 Lobatto (Sign80)"]
    C1 --> E["3. 有限秩零假设主定理 (Theorem 2.6, Unconditional.lean)"]
    C2 --> E
    D1 --> E
    D2 --> E
    E --> F["4. 有限秩截断 + Fatou 引理 + L2 谱定理 (Sec. 6, TraceClass.lean)"]
    F --> G["全秩与紧正自伴算子主定理 (Theorems 2.7-2.8, C < 1.09235112)"]
```

### 1. 用“复相干滤波器”打破加性势垒：Schur 正定对偶与 37 块谱分解（Section 3）
为什么经典加性方法卡在 $1.208994$？物理上，把交换空穴 $P(x,y)$ 当作普通非负函数处理，等于丢掉了费米子波函数之间的**相位相干性**。实际上，由于 $\gamma$ 是半正定核，其逐点模平方（Hadamard / Schur 积）$P(x,y) = \gamma(x,y)\overline{\gamma(x,y)}$ 必然仍是半正定积分核。这意味着只要在主对偶不等式（式 (3.2)）中引入满足 $\iint F(x,y)P(x,y)\,\mathrm{d}x\,\mathrm{d}y \ge 0$ 的对称核 $F$，即便 $F(x,y)$ 在空间大片区域取**负值**，整个积分依然非负——就像一组精准调谐的声学反相滤波器，专门抵消库仑势 $1/(2\lvert x-y\rvert)$ 在中长程振荡区间多出来的正余量。

本文构造了尺度协变的**复 Hermitian Schur–Bochner 证书** `Stage7C.certificate`，共包含 **37 个半正定谱块**（无任何残余正则化参数 $\varepsilon$）：
- **30 个 Laguerre–Mellin 块（102 行，每块秩 $\le 8$）**：覆盖 $8$ 个高斯宽度 $p_i \in [1/25, 800]$、径向配对次数达 $12$ 的半整数 Laguerre 多项式，并乘以复 Mellin 相因子 $t^{i\omega}$（$\omega = k/8$）。引入复数振幅同时激活了反对称的 $\sin(\omega\log t)$ 通道与对称的 $\cos(\omega\log t)$ 通道，这是将核验证上界推进至 $C/2^{1/3} < 0.867$（从而满足 $F_x < 1.174$）的关键一步；
- **7 个 Yukawa 块（21 行，每块秩 $\le 6$）**：覆盖 $14$ 个指数衰减率（最慢通道 $y_0 = 1/256$，其余 13 个在 $[1/32, 500]$）；
- **1,997 节点（1,996 段）分段线性径向轮廓 $h(u)$**：支撑在 $[0, 1024]$ 上，其精确有理矩 $\int_0^\infty u\,h(u)\,\mathrm{d}u$ 与阻尼项 $\alpha$、接触代价 $c_0$ 之和在精确有理算术中恒等于 `Stage7C.C`（Table 2）。由此，三维无限维算子不等式严格化归为 $(t,u) \in (0,1]\times(0,\infty)$ 上的二维切片不等式（式 (3.7)）。

### 2. 直接非正化与全域无间隙三分解（Section 4）
直接处理切片残差会在 $u \to 0^+$ 处遭遇 $1/u$ 库仑奇点。论文将其乘以 $u > 0$，改写为光滑的**直接非正性不等式** $u\,\widetilde{\mathcal{R}}(t,u) \le 0$（式 (4.2)），使领头库仑项 $t^3/u$ 化为光滑多项式 $t^3$，并沿精确有理边界将 $(0,1]\times(0,\infty)$ 无缝切分为三部分：
- **小尺度条带** $(0, 2^{-25}]\times(0, 768]$：由 $t^3$ 因子压制残差，切分为 **58 块径向面板**（`Small.lean`）并在内核用正下界轮廓一次性证毕；
- **134 块大半径尾部厚板**（`TailClosure.lean`、`TailSlabs00`–`TailSlabs16`）：133 块正端点尾板靠阻尼项与指数衰减直接控制；最棘手的零端点尾板（$t \in (0, 2^{-25}], u \ge 768$）因 $tu$ 可任意小而无法统一指数衰减，论文在 `Direct.lean` 中巧妙地只让最慢 Yukawa 列 $y_0 = 1/256$ 在零频块的最后一行非零（精确系数 $-1/8$ 与 $1/32768$），产生精确负向直接贡献 $-1/2^{34} = -1/17179869184$，完全压倒所有更快衰减列的总和（$\le 4\times 10^{-11}$）；
- **紧内部区域**（`Cover00`–`Cover13`）：由 **133 条二进时间带**与 **18,057 个有理叶盒**精确铺满。

### 3. 80 位有符号径向引擎、基数打包与变阶 Lobatto 配置（Section 5）
在零 `native_decide`、零外部浮点预言机的前提下，要在 Lean 内核里逐一核验 18,057 个二维超越函数不等式，核心瓶颈在于高 $t$ 区域（带 $71\dots 132$，共 62 条时间带）区间算术的相关性膨胀。前 71 条时间带（带 $0\dots 70$）由六阶段反射算术级联（`SignPrefix.lean`）逐层扫清；后 62 条最难时间带则由 `Sign80` 引擎凭借三项关键算法彻底攻克：
1. **80 位定点与指数截断 64**：实数以 $2^{-80}$ 精度表示，凡满足 $x \ge 64$ 的指数衰减直接利用 $e^{-64} \le 2^{-80}$ 一步返回 $[0, 2^{-80}]$，省去尾部的全部级数展开；
2. **基数 $2^{1664}$ 打包多项式单次取模求值**：利用同余恒等式 $X \equiv x \pmod{X-x}$，将每个 12 次 Laguerre 径向多项式预打包为单个超大自然数（正负端点分离为四个非负累加器以消除内层减法），整个 12 次多项式求值在 Lean 内核里退化为**单次 GMP 取模运算** `Nat.mod word (base - x)`，速度较 Horner 法提升一个数量级；
3. **变阶 Chebyshev–Lobatto 配置与全纯余项**：将分段线性轮廓用精确割线下界分离，仅对光滑核部分在 $(m+1)\times(n+1)$ Lobatto 节点网格上配置（偶阶 $2, 4, \dots, 16$，复用 979 个共享相位帧模块 `Sign80Nodes*`），并以复平面 Cauchy 全纯包络严格控制插值误差，一举证毕 60 条高阶带（另 2 条带 `Band075`、`Band125` 由定阶打包求值直接证毕）。

### 4. 从有限秩向全秩与紧正自伴算子的无条件延拓（Section 6）
真实量子体系（如具有无穷多自然轨道的关联态或连续谱投影截断）并不限于有限秩。论文在 `TraceClass.lean` 与 `UnconditionalTraceClass.lean` 中，完全在 Lean 内核内完成了四级跃升：
- **截断与 Fatou 传递**：对任意可数秩 1-RDM $\gamma$ 取前 $N$ 项截断 $\gamma_N$，密度 $\rho_N$ 单调递增至 $\rho^\infty$，而非对角核 $\gamma_N(x,y)$ 存在复干涉并不单调；借助 Cauchy–Schwarz 证明逐点绝对收敛 $\gamma_N \to \gamma$，再由 Fatou 引理完成无条件广义实数（$\mathbb{R}_{\ge 0}^\infty$）传递；
- **防范 `ENNReal.toReal` 的 $\top = 0$ 语义陷阱**：Mathlib 中将 $\top$ 投影到实数 $0$，若不加区分可能在正测度集上遗漏 $\rho^\infty = \top$。论文证明了精确定义域等价定理 `countable_moment_ne_top_iff`（Remark 2.3），在可数秩 Bochner 形式中显式保留几乎处处有限假设，并在迹类 1-RDM 上用 Tonelli 定理自动消除该假设；同时仅凭轨道交叠可积性（无需单个轨道可测），用单位模相位构造出保持轨道代表元逐点不变的单射嵌入；
- **$L^2(\mathbb{R}^3,\mathbb{C})$ 谱定理**：证明任意紧正自伴算子 $0 \le T \le 1$ 存在可数希尔伯特特征基与满足 $0 \le \mu_n \le 1$ 的谱表示（迹类算子进一步满足 $\sum_n \mu_n < \infty$），从而将精确交换上界无条件推广至算子层面（Theorem 2.8）。

---

## 四、Lean 4.36.0 形式化规模与诚实的信任边界

整个形式化工程归档于 `studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/`（连同同目录下的 `SchurPSD/lean/` 与 `Stage7BridgeRepair/` 中的 25 个解析前置模块），在 **Lean 4.36.0 + Mathlib v4.36.0** 下以严格编译标志（`-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`）构建，并由 `verify.py` 执行静态源码扫描、隔离临时目录冷编译与全环境 `Lean.collectAxioms` 审计：

- **规模与公理基**：共 **5,237 个 Lean 模块**（**227,270 行**代码）与 **122,460 条**经内核审计的声明（其中有限秩主链冷编译涵盖 5,235 模块 / 122,317 声明，算子延拓层 `TraceClass.lean` 与 `UnconditionalTraceClass.lean` 新增 143 声明）；全局零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`、零 `ofReduceBool`、零 `trustCompiler`，全部声明的公理并集严格限于标准三公理 **`{propext, Classical.choice, Quot.sound}`**。
- **独立复现与算力开销**：在预编译 Mathlib v4.36.0 环境下，纯 CPU（零 GPU）执行 `python3 -B verify.py ../../../../.lake/packages -j 32`，32 核从零冷编译并审计全链耗时约 **2.7 小时**（9,802 s），单进程峰值常驻内存 **10.81 GiB**；增量编译算子延拓层并重跑全量公理审计仅需单核约 **42 秒**。
- **验证口径严格区分**：我们在论文 Section 1、Table 1 与 Section 7.4 中将 Lean 4.36.0 内核证毕的 `Stage7C.C`（$< 1.09235112$）与独立的非 Lean C++17/`Arb` 数值记录（66 块 / 222 行 / 463,961 叶，$C \le 1.0922910773$，$F_x \le 1.1738430$）严格区分，并在 Section 1、Table 1 与 Section 8（Problem 8.1）中将其与 Ye Li 2026 年 12 月预印本（`arXiv:2612.19596v2`，$C \le 1.091840$，尚待同行评审与计算证书独立核验）逐项对照，绝不混为一谈。
- **诚实的信任边界与三大开放问题（Section 8）**：Lean 内核保证了从形式化定义到 Theorems 2.5–2.8 的全部逻辑与数值推理无懈可击；至于形式化定义与 DFT 物理对象的一致性及文献对照，则由人类作者与跨模型审查共同负责。以下三个问题仍属**尚未解决且本文未宣称证明**的开放边界：
  1. **$N \ge 3$ 与一般算子 $0 \le T \le 1$ 在 $C_1$ 处的尖锐达到性，以及 $1.091840$ 级别更紧上界的纯 Lean 4 内核形式化（Problem 8.1）**：针对 $N=2$，Ye Li 的 2026 年 12 月预印本（`arXiv:2612.19596v2`）给出了全部双电子 Slater 行列式在 $C_1$ 处的尖锐上界，并报告一般密度上界 $C \le 1.091840$（$C - C_1 < 2.3\times 10^{-5}$）；在本仓库已合并的 Stage 8 进展中，双电子尖锐界（$C_2 = C_1 > 1.091817185$）已在 `Stage8N2Sharp` 完成纯 Lean 4.36.0 无条件证明，通用 $D=128$ 轮廓上界（$C < 1.091996806736$）已在 `Stage8Universal` 完成纯 Lean 4.36.0 无条件证明。对一般 $N \ge 3$ 行列式及所有 $0 \le T \le 1$ 算子的 $C_1$ 尖锐达到性，以及将更高维轮廓（如 $D=512$）与 $1.091840$ 级别更紧上界完全装入纯 Lean 4 内核形式化，仍属开放问题。
  2. **逐点局域 SCAN 不等式（Problem 8.2）**：本文证明的是全局积分不等式，并不蕴含依赖能量密度规范选取的逐点局域约束 $F_x(\mathbf{r}) \le 1.174$。
  3. **多体间接库仑 Lieb–Oxford 常数 $C_{\mathrm{LO}}$（Problem 8.3）**：本文定理仅适用于 Kohn–Sham / 1-RDM 精确交换泛函，不直接适用于关联 $N$ 电子波函数的多体间接库仑能。

---

## 五、学术意义与快速导读路线

在数学物理、密度泛函理论与形式化验证的交叉层面，本文的核心价值集中在两个互补方向：其一，实现了**零外部数值预言机的端到端纯 Lean 4.36.0 内核认证**（5,237 模块、122,460 条声明，严格依赖 `{propext, Classical.choice, Quot.sound}`），将复 Hermitian Schur–Bochner 对偶、80 位精确有符号定点算术、基数打包多项式单次取模求值与变阶 Lobatto 全纯配置完整装入定理证明器内核，无条件证毕 $C/2^{1/3} < 0.867$（从而直接蕴含 $F_x < 1.174$）；其二，提供了**显式的连续算子形式化框架**，经由单调收敛 / Fatou 传递与内核证毕的 $L^2(\mathbb{R}^3,\mathbb{C})$ 谱定理，将有限秩结果推广至可数秩、迹类与紧正自伴算子 $0 \le T \le 1$，并清晰区分广义实数零假设、有限 Bochner $\rho^{4/3}\in L^1$ 假设与谱密度表述。

以下导读表按读者需求精准对应最终 20 页 `main.pdf` 的章节页码与核心 Lean 4 文件：

| 读者关注点 | 推荐阅读章节（`main.pdf`） | 关键 Lean 4 源码文件 |
| :--- | :--- | :--- |
| **快速掌握物理背景、常数对比与结论** | Sec. 1（pp. 2–4）与 Table 1（p. 5）、Sec. 2.2–2.3（pp. 6–8） | `Objective.lean`、`Unconditional.lean` |
| **精读四类 1-RDM 精确定义与主定理** | Sec. 2（pp. 4–8，Defs. 2.1, 2.2, 2.4，Rem. 2.3，Thms. 2.5–2.8） | `SchurPSDDuality.lean`、`TraceClass.lean`、`UnconditionalTraceClass.lean` |
| **理解复 Schur–Bochner 对偶与 37 块证书** | Sec. 3（pp. 8–10，Table 2） | `S6ComplexGram.lean`、`S6YukawaUniform.lean`、`Certificate.lean`、`Profile.lean` |
| **查看二维区域划分与最慢 Yukawa 尾板** | Sec. 4（pp. 10–11） | `S7Assembly.lean`、`Direct.lean`、`Small.lean`、`TailClosure.lean`、`Cover00`–`13` |
| **深入了解 80 位打包引擎与变阶 Lobatto** | Sec. 5（pp. 11–13） | `SignPrefix.lean`、`Sign80Packed.lean`、`Sign80Interpolation.lean`、`Sign80.lean` |
| **研读 Fatou 延拓、`toReal` 与谱定理** | Sec. 6（pp. 13–14） | `TraceClass.lean`、`UnconditionalTraceClass.lean` |
| **核查模块清单、公理审计与开放边界** | Sec. 7–8（pp. 14–17，Table 3）、Appendix A（pp. 18–19，Table 4 在 p. 19） | `verify.py`、`Unconditional.lean`、`UnconditionalTraceClass.lean` |
