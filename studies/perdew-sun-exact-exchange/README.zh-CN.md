# 全局 Perdew–Sun 精确交换上界（$F_x < 1.174$ 与 $C/2^{1/3} < 0.867$）的全秩与紧算子 Lean 4 机器证明

> **一句话核心结论**：针对三维空间 $L^2(\mathbb{R}^3,\mathbb{C})$ 上任意满足泡利不相容原理 $0 \le T \le 1$ 的费米子单粒子约化密度矩阵——涵盖有限秩、可数秩、迹类以及一般紧正自旋收缩算子（经由显式谱表示与谱密度形式化；对紧正收缩算子，结论针对谱表示给出的扩展实值交换与密度泛函，未在所述可积性假设之外断言有限迹或有限 Bochner 泛函）——我们在 **Lean 4.36.0 内核中**形式化了 Ye Li 预印本（`arXiv:2612.19596v2`，六位小数舍入上界 $C \le 1.091840$；其式 S41 给出 $1.091839180624$）的通用构造（复编码其 Gram 因子并配以新的分段五次 Bernstein 轮廓见证与严格误差预算）与二电子论证，并将通用上界从 Slater 行列式推广至上述四类正收缩算子。**v4 根库 `lean/FormalChemResearch/PerdewSunFx/`（1,235 模块、87,134 行、6,905 条定理声明（含 124 条私有）、6,781 条公理审计声明：9 条无公理、6,772 条仅标准三公理）已无条件闭证 $D=128$ 通用上界 $C < 1.091996806736$、$C/2^{1/3} < 0.866718439880 < 0.867$、$F_x < 1.173526710847 < 1.174$，同时无条件证明 `Sub120.exchange_of_interior`（$C_{\mathrm{pol}} \le 1.1158556$，$F_x < 1.20$）与双电子尖锐界 `Sharp.sharp_constant`（$C_2 = C_1 > 1.091817185$）。更紧的 3,555-模块 $D=512$ 高分辨率伴随件（$C < 1.091839549855$、$C/2^{1/3} < 0.866593625011 < 0.867$、$F_x < 1.173357712963 < 1.174$）完整保留在不可变归档标签 `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive` 中，未在 v4 根库重跑。**
>
> - **英文原题**：*Unconditional Machine-Checked Proof of the Global Perdew–Sun Exact-Exchange Bounds ($F_x < 1.174$ and $C / 2^{1/3} < 0.867$) for All Finite-Rank, Trace-Class, and Compact Spectral Densities of Positive Contractions*（30 页，[阅读全文 `main.pdf`](paper/main.pdf) | [LaTeX 源码 `main.tex`](paper/main.tex)）
> - **v4 根库（当前在树主结果）**：[`lean/FormalChemResearch/PerdewSunFx/`](../../lean/FormalChemResearch/PerdewSunFx/)（1,235 模块、87,134 行、6,905 条定理声明（含 124 条私有）、6,781 条 `#print axioms` 审计声明）——`Main.lean` 无条件给出 $D=128$ 全秩与紧算子界，`Sharp/Lower.lean` 的 `Sharp.sharp_constant` 给出 $C_2=C_1>1.091817185$，`Sub120/Tail.lean` 的 `Sub120.exchange_of_interior` 给出子 120 界；工具链 Lean 4.36.0 · Mathlib v4.36.0 · `chemlib@v0.29.0` · `FormalChem@v0.6.3`。
> - **归档 $D=512$ 高分辨率伴随件（未在 v4 重跑）**：`studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/`（3,768 文件、92 MB，归档于标签 `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive`，见同级指针 `workspaces/Stage8Universal.ARCHIVE.md`）给出 $D=512$ 轮廓证书（3,585 个 Lean 4.36.0 模块的闭包：3,555 个 $D=512$ 模块与 30 个共享前置模块；248,610 条内核审计声明）及 $D=128$ 中间证书（204 个 Stage 8 模块、21,498 条审计声明），两者均仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`；`studies/perdew-sun-exact-exchange/workspaces/Stage8N2Sharp/` 给出双电子尖锐界（`sharp_constants : C2 = C1 ∧ 1091817185 / 10^9 < C1`，19 个模块、476 条审计声明）。
> - **Stage 7C 框架（早期里程碑，归档未在 v4 重跑）**：`studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/`（含 25 个前置解析模块与 5,212 个核心证明模块，5,237 个模块、122,460 条审计声明；完整闭包与验证脚本归档于标签 `v2.0-pre-cleanup-archive`，当前目录仅保留 `TraceClass.lean`）给出 $C < 1.09235112$、$C/2^{1/3} < 0.86699966 < 0.867$ 与 $F_x < 1.17390748 < 1.174$，建立了复 Hermitian Schur–Bochner 对偶与全秩/紧算子延拓框架；其数值上界已被 Stage 8 严格改进。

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

因此，已发表的同行评审一般密度上界——Lewin–Lieb–Seiringer（2022）的 $C_{\mathrm{pol}} \le 1.2490$（$F_x \le 1.3423$）以及 Ye Li（Phys. Rev. A, 2026）的 $C_{\mathrm{pol}} \le 1.2097$（$F_x \approx 1.3000$）——均严格位于这堵高墙之上。与此同时，在 2026 年 12 月的公开预印本中，Ye Li（`arXiv:2612.19596`：v1 于 2026 年 12 月 12 日报告 $C \le 1.0935$；v2 于 2026 年 12 月 15 日报告 $C \le 1.091840$，即 $C - C_1 < 2.3\times 10^{-5}$，并建立了全部双电子 Slater 行列式含同自旋双轨道情形的 $C_1$ 尖锐界）给出了数值上更紧的界；该预印本目前尚待同行评审及其计算证书的独立核验。v4 根库在 Lean 4.36.0 内核中形式化 Li 的通用构造（$D=128$），无条件给出 $C < 1.091996806736$、$C/2^{1/3} < 0.866718439880 < 0.867$、$F_x < 1.173526710847 < 1.174$，并将适用范围从 Slater 行列式推广到有限秩、可数秩和迹类 Pauli 1-RDM，以及全部紧正收缩算子 $0 \le S \le 1$ 的谱密度；更紧的 $D=512$ 伴随件（$C < 1.091839549855 < 1.091840$）归档于 `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive`，未在 v4 重跑。

---

## 二、核心结论速览

### 1. v4 根库：$D=128$ 通用上界与双电子尖锐常数（无条件）；$D=512$ 高分辨率伴随件（归档）

**v4 根库（当前在树、未归档）**：在 Lean 4.36.0 内核中，`FormalChemResearch.PerdewSunFx`（1,235 模块、87,134 行、6,905 条定理声明（含 124 条私有）、6,781 条公理审计声明：9 条无公理、6,772 条仅标准三公理）无条件给出 $D=128$ 轮廓证书（`Main.lean`：`D128.global_bound`、`D128.certified_constants`、`D128.exchange`、`D128.fx_lt_1174_unconditional`、`D128.spectral`、`D128.trace_class`、`D128.compact` 等）：

$$C < \frac{1091996806736}{10^{12}} = 1.091996806736, \qquad \frac{C}{2^{1/3}} < \frac{866718439880}{10^{12}} = 0.866718439880 < 0.867, \qquad F_x < \frac{1173526710847}{10^{12}} = 1.173526710847 < 1.174.$$

同一根库还无条件证明子 120 伴随界 `Sub120.exchange_of_interior`（$C_{\mathrm{pol}} \le 1.1158556$，$F_x < 1.20$）与双电子尖锐常数 `Sharp.sharp_constant`（`Sharp/Lower.lean`；`Sharp/Cutoff.lean` 的 `Sharp.C2_eq_C1`、`Sharp/Lower.lean` 的 `Sharp.C1_gt_1091817185`）：

$$C_2 = C_1 \quad\land\quad \frac{1091817185}{10^9} < C_1,$$

覆盖任意复正交归一轨道对（满足 $L^2$、正交归一与 $\rho^{4/3}\in L^1(\mathbb{R}^3)$ 假设）、非径向同自旋行列式以及双占据态。所有结论均覆盖四类嵌套 1-RDM（任意有限秩、可数秩、迹类及经谱表示刻画的紧正收缩算子 $0 \le S \le 1$，论文 Theorems 2.9–2.10）。

**归档 $D=512$ 高分辨率伴随件（未在 v4 重跑）**：归档的 `Stage8Universal` 针对 $D=512$ 轮廓证书构造实常数 $C_D = \mathrm{cost}\,\alpha\,I$（其定义参数为精确有理数 `limit = 1091839549855/10^{12}`；$C_D$ 本身不是精确有理数），并证明（零证书假设，论文 Theorem 2.10、Section 7、Appendix A Table 4）：

$$C < \frac{1091839549855}{10^{12}} = 1.091839549855 < 1.091840, \qquad \frac{C}{2^{1/3}} < \frac{866593625011}{10^{12}} = 0.866593625011 < 0.867, \qquad F_x < \frac{1173357712963}{10^{12}} = 1.173357712963 < 1.174.$$

该证明的模块闭包共 3,585 个 Lean 4.36.0 模块（3,555 个 $D=512$ 模块：3,429 个 Core 模块含 1,248 个 `LeavesD512`、135 个 `ProfileD512`、2,046 个其余 Core 模块，125 个 Analytic 模块与 1 个 Main 模块；外加 30 个共享前置模块），共 248,610 条内核审计声明（另对 76 条主定理声明重新审计），仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。归档伴随件的 $D=128$ 中间证书（204 个 Stage 8 模块、21,498 条审计声明）与 v4 根库的 $D=128$ 结论一致。该 $D=512$ 伴随件保留在不可变标签 `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive` 中，未在 v4 根库重跑。

### 2. Stage 7C 全秩与紧算子框架（早期里程碑）

Stage 7C 在 Lean 4.36.0 内核中构造并严格验证了具有 55 位分子与 54 位分母的精确有理常数 $C := \texttt{Stage7C.C} = 1.0923511199999999\ldots$（论文式 (2.7)），证明对全部四类嵌套 1-RDM 精确交换不等式成立且满足（论文 Theorems 2.5–2.8）：

$$C < 1.09235112, \qquad \frac{C}{2^{1/3}} < 0.86699966 < 0.867 \;\Longrightarrow\; F_x = \frac{C}{C_{\mathrm{Dirac}}} < 1.17390748 < 1.174.$$

Stage 7C 的规模为 5,237 个模块（227,270 行）与 122,460 条审计声明，建立了复 Hermitian Schur–Bochner 对偶、80 位有符号定点与变阶 Lobatto 内核引擎，以及向可数秩、迹类与紧算子的 Fatou 延拓；其完整闭包归档于标签 `v2.0-pre-cleanup-archive`，未在 v4 根库重跑，其数值上界已被 Stage 8 严格改进。下表与 `main.pdf` Table 1（p. 6）逐行对应，汇总了精确交换常数的演进脉络与各自验证基础：

| 上界来源 / 基准 | 单自旋 $C_{\mathrm{pol}}$ | 非极化 $C_{\mathrm{unpol}}$ | 增强因子 $F_x$ | 验证基础 |
| :--- | ---: | ---: | ---: | :--- |
| Lewin–Lieb–Seiringer (2022) | $1.2490$ | $0.99133$ | $1.3423$ | 已发表解析证明 |
| Ye Li (PRA 2026) | $1.2097$ | $0.96014$ | $1.3000$ | 已发表解析 + 证书 |
| 加性包络势垒 $C_{\mathrm{barrier}}$ | $1.2089940$ | $0.9595792$ | $1.2992590$ | 均匀电子气加性极限 |
| 早期 `M1MellinCertified` (`studies/perdew-sun-exact-exchange/workspaces/SchurPSD/lean/`，`audit_prebuilt` 需预编译 `.olean`) | $1.1410331$ | $0.9056386$ | $1.2262241$ | Lean 4 内核（有限/迹类） |
| v4 根库 `lean/FormalChemResearch/PerdewSunFx/Sub120/`（`Sub120.exchange_of_interior`，无条件） | $1.1158556$ | $0.8856552$ | $1.1991668$ | Lean 4 内核（有限秩） |
| 全局 SCAN 基准 $F_x = 1.174$ | $1.0924372$ | $0.8670680$ | $1.1740000$ | 对比目标线 |
| 非极化十进制基准 $0.867$ | $1.0923516$ | $0.8670000$ | $1.1739079$ | 对比目标线（强于 $1.174$） |
| **归档 $D=512$ 伴随件（`studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/`，标签 `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive`，未在 v4 重跑）** | **$< 1.09183955$** | **$< 0.86659363$** | **$< 1.17335772$** | **Lean 4.36.0 内核（全秩与紧算子）** |
| **v4 根库 $D=128$（`lean/FormalChemResearch/PerdewSunFx/Main.lean`，无条件）** | **$< 1.09199681$** | **$< 0.86671844$** | **$< 1.17352672$** | **Lean 4.36.0 内核（全秩与紧算子）** |
| Stage 7C（`studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/`，标签 `v2.0-pre-cleanup-archive`，未在 v4 重跑） | $< 1.09235112$ | $< 0.86699966$ | $< 1.17390748$ | Lean 4.36.0 内核（全秩与紧算子） |
| 独立 C++17/`Arb` 记录（`6a_break_0867`） | $\le 1.0922911$ | $\le 0.8669521$ | $\le 1.1738430$ | 非 Lean SSE2 + `Arb` |
| Ye Li (2026 年 12 月预印本，`arXiv:2612.19596v2`) | $\le 1.091840$ | $\le 0.8665940$ | $\le 1.1733582$ | 公开预印本（计算证书待同行评审与独立核验） |
| 双电子尖锐界（v4 根库 `Sharp.sharp_constant`；归档 `Stage8N2Sharp/`） | $C_2 = C_1$ | $0.8665759$ | $1.1733337$ | Lean 4.36.0 内核（$N=2$ 精确） |
| 猜想最优值 $C_1$（Lane–Emden $n=3$） | $1.0918172$ | $0.8665759$ | $1.1733337$ | 单轨道极值（$N \ge 3$ 与一般紧算子尚未证毕） |

*(注：经典多体间接库仑 Lieb–Oxford 常数 $C_{\mathrm{LO}}$ 属于另一问题，例如 Lieb–Oxford（1981）、Chan–Handy（1999）、Lewin–Lieb–Seiringer（2022）与 Pálsson（2026）突破离子球值的多体进展均针对关联多体间接库仑能，不与上表的单粒子精确交换常数混排。)*

---

## 三、证明结构：从 Stage 7C 对偶框架到 Stage 8 通用证书

### 1. Stage 7C 框架的四项支柱（论文 Sections 3–6）

要翻越 $C_{\mathrm{barrier}} \approx 1.208994$，必须保留 $0 \le T \le 1$ 的非标量推论：由于 $\gamma$ 半正定，其 Hadamard（Schur）平方 $P(x,y) = \lvert\gamma(x,y)\rvert^2$ 仍为半正定积分核。Stage 7C 由此建立四层结构：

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
    F --> G["Stage 7C 全秩与紧正自伴算子主定理 (Theorems 2.7-2.8, C < 1.09235112)"]
```

- **复 Hermitian Schur–Bochner 对偶（Section 3）**：`Stage7C.certificate` 包含 37 个半正定谱块（30 个 Laguerre–Mellin 块、7 个 Yukawa 块，无残余正则化参数 $\varepsilon$）与 1,997 节点分段线性径向轮廓 $h(u)$；精确有理预算 `Stage7C.budget` 在 $\mathbb{Q}$ 中恒等于 `Stage7C.C`（Table 2，p. 13）。
- **直接非正化与三分解（Section 4）**：将 $1/u$ 奇点吸收为光滑不等式 $u\,\widetilde{\mathcal{R}}(t,u) \le 0$（式 (4.2)），并划分为 58 块小尺度面板、134 块大半径尾板（含零端点尾板上的孤立负向最慢 Yukawa 列 $-1/2^{34}$）与 133 条时间带、18,057 个有理叶盒。
- **80 位有符号径向引擎（Section 5）**：前 71 条时间带由六阶段反射算术级联（`SignPrefix.lean`）完成；后 62 条最难时间带由 `Sign80` 以 80 位定点、基数 $2^{1664}$ 打包多项式单次取模求值与变阶 Chebyshev–Lobatto 全纯配置完成（60 条带由 Lobatto 完成，2 条带由定阶打包求值直接完成）。
- **向全秩与紧算子的无条件延拓（Section 6）**：`TraceClass.lean` 与 `UnconditionalTraceClass.lean` 在 Lean 内核内完成截断单调性、Cauchy–Schwarz 与 Fatou 传递、`ENNReal.toReal` 的 $\top = 0$ 语义陷阱处理，以及 $L^2(\mathbb{R}^3,\mathbb{C})$ 上紧正自伴算子 $0 \le T \le 1$ 的谱表示定理。

### 2. Stage 8 双电子尖锐常数 $C_2 = C_1$（Section 7.1）

`Stage8N2Sharp` 建立 $C_1$（单位密度上的 Hartree 能量与密度矩之比的上确界 `oneSet`）与 $C_2$（满占据秩 2 的 1-RDM 的上确界 `twoSet`）之间的变分等价：

- `C2_as_pairs` 将 $C_2$ 改写为复正交归一轨道对 $\psi$（满足 $\psi_i \in L^2(\mathbb{R}^3)$、$\int \overline{\psi_i}\psi_j = \delta_{ij}$ 以及 $\rho^{4/3} \in L^1(\mathbb{R}^3)$ 可积假设）的 $\mathrm{negExchange}(\psi)/\mathrm{densityMoment}(\mathrm{pairDensity}\,\psi)$ 上确界；
- `laneEmden_C1` 给出上比较 $C_2 \le C_1$（`C2_le_C1`，经由 `rank2_sharp` 与 `rank2_exchange_le`）；下比较 $C_1 \le C_2$（`C1_le_C2`）由 `ratio_le_C2` 的截断极限（在球上积分并归一化）完成；
- 四个代数与测度论支柱：`scalarS54`（单位球面 $s \in \mathbb{R}^3$ 上 $\sum_{i=1}^3(\lvert 1+\sqrt{3}s_i\rvert^{8/3}+\lvert 1-\sqrt{3}s_i\rvert^{8/3}) \le 3\cdot 4^{4/3}$）、`fillmore3D`（任意迹为 2 的实对称 $3\times 3$ 矩阵正交相似于一个三个对角元均等于 $2/3$ 的实对称矩阵，即等对角约化）、`signedCoulomb` 与 `balance`（零均值三通道场旋转至等通道矩 $2/3$）、`hartree_identity`；
- 定量下界 `C1_gt_1091817185` 来自显式 Bernstein 多项式径向试探密度（`TrialData`、`TrialIntegrals`、`TrialRatio`、`C1LowerBound`）及其精确有理积分；
- 复轨道对与非径向同自旋情形由 `complex_pair_le`、`complex_pair_sharp` 覆盖；双占据态与自旋非极化由 `unpolarized`、`doubly_occupied`、`spin_exchange` 覆盖。

### 3. Stage 8 通用 $D=128$ / $D=512$ 证书（Section 7.2）

`Stage8Universal` 以 Fourier–Laguerre–Bochner 精确 Gram/Laguerre 级数约化取代 Stage 7C 的分段线性轮廓与 80 位 Lobatto 引擎，并用分段五次 Bernstein 轮廓见证完成叶节点认证：

1. **精确 Gram/Laguerre 级数约化**：`gram_exact` 证明打包整数 Gram 矩阵元等于 $\mathrm{rawGram}\,i\,(j+3)\,(-2)^{i+j}$ 且无进位；`kernel_eq` 证明 `Laguerre.G` 等于有限级数核 `Laguerre.seriesKernel D ...`；`exchange_of_series_charts`、`exchange_of_matrix`、`exchange_of_table_charts` 将 `ExchangeBound C` 归约为带误差项的级数上界函数 `matrixUpper D Ctab`（即 $\mathrm{roundedSeries}\,D\,\code{Ctab}\,(\arccos((y-x)/(x+y)))\,(6xy/(x+y))+((D+2)(2D+2))/2^{56}$）上的 `ChartsHold`。
2. **解析包络与精确有理预算**：Laurent 展开、收缩误差、轴/根/叶界与转移定理将 `ChartsHold` 化为 `ExchangeBound C`；$D=512$ 的收缩预算为 $\frac{(512+2)(2\cdot 512+2)}{2^{56}} + \mathrm{contractionError} \le \frac{220}{2^{44}}$（`contraction_budget`）；`C_lt`、`spin_lt`、`Fx_lt` 给出三条十进制基准。
3. **精确区域划分与叶证书**：$D=128$ 划分为 $24 \times 50 = 1{,}200$ 个盒与树、4,316 个叶（652 个简单叶，`simple_count` 内核判定）；$D=512$ 划分为 $96 \times 194 = 18{,}624$ 个盒与树、39,315 个叶（10,533 个简单叶）。每个根携带径向与角向整数表（元素界 $2^{60}+1$，中间乘积界 $2^{61}$），由 `all_certified_boxes` 与 `exchange` 装配为 `ExchangeBound C`。
4. **分段五次 Bernstein 轮廓见证**：每个轮廓片段以六个整数 Bernstein 系数 $(a,b,c,d,e,f)$ 表示
   $$P_p(x,y) = a y^5 + 5 b x y^4 + 10 c x^2 y^3 + 10 d x^3 y^2 + 5 e x^4 y + f x^5, \qquad x = n - l d,\quad y = r d - n,$$
   由 `QuinticForm` 证明表示精确；在模块 `Analytic/ProfileReduction.lean` 中，`quintic_floor` 证明 $p.\mathrm{floor}/V \le \mathrm{quintic}\,p\,x$，`segment_integral`、`H_integral` 与 `g_integral` 证明精确轮廓积分；`ProfileLower`、`ProfileSurface`、`ProfileScore`、`ProfileMargin` 与 `ProfileCertificate` 完成全部轮廓叶。该五次 Bernstein 见证在 $D=128$ 下为 4,316 个内核检验叶，在 $D=512$ 下为 18,624 个根盒上的 39,315 个内核检验叶。

### 4. Stage 8 的来源与新增贡献（Section 7.3）

- **数值界**：$D=512$ 证明 $C < 1.091839549855 < 1.091840$，形式化 Ye Li 的 $C\le 1.091840$ 构造；未舍入数值并不相同：`arXiv:2612.19596v2` 式 S41 给出 $1.091839180624$，比本文的 $1.091839549855$ 紧 $0.000000369231$；本文界距 $C_1$ 尚余 $1.091839549855 - C_1 \approx 2.24 \times 10^{-5}$。
- **证书数据**：两档 $D$ 的 Gram 因子均取自 Li 的公开有理数证书，改用 Laguerre 基编码后在 Lean 中精确重算并验证。通用证书采用新的分段五次 Bernstein 轮廓和严格误差预算，不以 Li 的分段线性轮廓表作证明输入。
- **信任基础**：全部证明由 Lean 4.36.0 内核在 Mathlib v4.36.0 上以标准三公理检验，可信计算基础中不含外部浮点预言机、C++17 程序或 `Arb` 库；Ye Li 预印本的计算证书基于 C++17 辅助的整数与有理算术，尚待同行评审与独立核验。
- **算子类**：Stage 8 定理适用于 $L^2(\mathbb{R}^3,\mathbb{C})$ 上全部紧正收缩算子 $0 \le S \le 1$（含可数秩、迹类与无穷秩谱密度），而预印本的尖锐双电子结论针对有限秩 Slater 行列式。`Stage8N2Sharp` 形式化 Li 的 $C_2=C_1$ 证明，并另给出 Bernstein 试探密度下界。

---

## 四、Lean 4.36.0 形式化规模、复现与诚实的信任边界

所有开发均在 **Lean 4.36.0 + Mathlib v4.36.0**（v4 根库上游另为 `chemlib@v0.29.0` 与 `FormalChem@v0.6.3`）下以严格编译标志（`-DautoImplicit=false -DwarningAsError=true`；归档伴随件另用 `-j1 -DrelaxedAutoImplicit=false`）构建，并由各自隔离的 `verify.py` 驱动完成静态源码扫描、临时目录冷编译与全环境 `Lean.collectAxioms` 审计。

### 1. 模块与声明规模

- **v4 根库 `FormalChemResearch.PerdewSunFx`（在树，无条件）**：1,235 个模块、87,134 行、6,905 条定理声明（含 124 条私有）（顶层 204 模块 21,918 行；`Blocks/` 371 模块 12,284 行；`Replay/` 374 模块 20,048 行；`Leaves/` 14 模块 3,608 行；`Sub120/` 260 模块 27,412 行；`Sharp/` 12 模块 1,864 行）；`Audit.lean`（743 行）对 6,781 条声明执行 `#print axioms`（9 条无公理、6,772 条仅标准三公理）；全局零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`、零 `ofReduceBool`、零 `unsafe`。
- **归档 Stage 8 `Stage8Universal` $D=512$（未在 v4 重跑）**：3,585 个模块的闭包（3,555 个 $D=512$ 模块：3,429 个 Core 模块含 1,248 个 `LeavesD512`、135 个 `ProfileD512` 与 2,046 个其余 Core 模块，125 个 Analytic 模块与 1 个 Main 模块；外加 30 个共享前置模块），3,582 个 Stage 8 模块的 248,610 条审计声明（另对 76 条主定理声明重新审计）；全局零 `sorry`、零 `admit`、零自定义公理、零 `native_decide`、零 `ofReduceBool`、零 `Lean.trustCompiler`、零 `unsafe`，公理并集严格为 **`{propext, Classical.choice, Quot.sound}`**，`nonstandard=0`。
- **Stage 8 `Stage8Universal` $D=128$**：204 个 Stage 8 模块（3 个共享前置模块，扫描 207 个 Lean 文件）、21,498 条审计声明；1,200 个盒与树、4,316 个叶（652 个简单叶）；冷编译 worker-wall 16,445.7 s，峰值 worker RSS 7.0 GiB，完整验证运行 wall time 1,120.50 s（24 workers）。
- **Stage 8 `Stage8N2Sharp`**：19 个审计模块、476 条声明、4 个前置模块（扫描 23 个 Lean 文件）；验证 wall time 154.56 s（8 workers）。
- **Stage 7C `Stage7CClosure`（已归档）**：5,237 个模块（227,270 行，含 25 个前置解析模块）、122,460 条审计声明；32 核纯 CPU 冷编译约 2.7 小时（9,802 s），峰值单进程 RSS 10.81 GiB；增量算子延拓约 42 s。完整闭包与验证脚本归档于标签 `v2.0-pre-cleanup-archive`，当前目录仅保留 `TraceClass.lean`。

### 2. 独立复现命令（在仓库根目录执行）

v4 根库（在树）直接运行：

```bash
lake build FormalChemResearch.PerdewSunFx.Main FormalChemResearch.PerdewSunFx.Audit
python3 -B scripts/verify.py perdew-sun-exact-exchange --in-tree-only
```

归档伴随件 `Stage8N2Sharp` 与 `Stage8Universal` 保留原有驱动（未在 v4 重跑）。先运行归档的 `Stage8N2Sharp`：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8N2Sharp/verify.py .lake/packages
```

`workspaces/Stage8Universal/`（3,768 文件、92 MB）已归档于标签 `v3.0-pre-overhaul-archive` / `v3.2-legacy-archive`（同级指针 `workspaces/Stage8Universal.ARCHIVE.md`），需先恢复再运行：

```bash
git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal
PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify.py .lake/packages
PYTHONDONTWRITEBYTECODE=1 python3 -B studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/verify_d512.py .lake/packages -j 6
```

`scripts/verify.py perdew-sun-exact-exchange` 在运行归档命令前校验完整 3,768 文件集合，缺失或部分恢复时非零退出并打印恢复命令；`--in-tree-only` 仅运行 v4 根库的 `lake build FormalChemResearch.PerdewSunFx.Main FormalChemResearch.PerdewSunFx.Audit`。`workspaces/SchurPSD/lean/` 登记为 `audit_prebuilt`，其 `verify_all.sh` 依赖预编译 `.olean`，并非无条件从零现地重跑。

对应的验证记录保留于 `evidence/Stage8Universal/Verification.txt`（$D=128$）、`evidence/Stage8Universal/Verification.D512.txt`（$D=512$）与 `Stage8N2Sharp/Verification.txt`（完整 Stage 7C 闭包及其验证脚本归档于标签 `v2.0-pre-cleanup-archive`）。$D=128$ 具有完整的端到端冷编译记录（冷编译 worker-wall 16,445.7 s，完整验证运行 wall time 1,120.50 s，24 workers）。$D=512$ 并非单次端到端冷编译，而是分阶段缓存构建（worker-wall 分别为 1,217.2 s（LeavesD512 + AllBases，-j10）、67,724.4 s（ProfileD512 + AllProfiles，-j5）与 144.0 s（其余 Analytic 与 Main，-j6），整体峰值 worker RSS 为 15.98 GiB），随后执行一次缓存完整验证与公理审计（`build_worker_wall_s=0.000`，wall time 21.55 s，`nonstandard=0`）。

### 3. 诚实的信任边界与开放问题（论文 Section 9）

Lean 内核保证了从形式化定义到 Stage 8 Theorems 2.9–2.10 与 Stage 7C Theorems 2.5–2.8 的全部逻辑与数值推理；形式化定义与 DFT 物理对象的一致性及文献对照则由人类作者与跨模型审查共同负责。以下三个问题仍属**尚未解决且本文未宣称证明**的开放边界：

1. **$N \ge 3$ 与全部紧算子 $0 \le T \le 1$ 在 $C_1$ 处的尖锐达到性，以及剩余间隙（Problem 9.1）**：双电子尖锐界（$C_2 = C_1 > 1.091817185$）已在 v4 根库 `Sharp.sharp_constant` 完成纯 Lean 4.36.0 无条件证明；$D=128$ 通用上界（$C < 1.091996806736$）已在 v4 根库 `Main.lean` 无条件证明；更紧的 $D=512$ 上界（$C < 1.091839549855$）保存在归档伴随件中（未在 v4 重跑）。对一般 $N \ge 3$ 行列式及全部紧 $0 \le T \le 1$ 算子的 $C_1$ 尖锐达到性，以及把上界到 $C_1$ 的间隙继续压缩，仍属开放问题。
2. **逐点局域 SCAN 不等式（Problem 9.2）**：本文证明的是全局积分不等式，并不蕴含依赖能量密度规范选取的逐点局域约束 $F_x(\mathbf{r}) \le 1.174$。
3. **多体间接库仑 Lieb–Oxford 常数 $C_{\mathrm{LO}}$（Problem 9.3）**：本文定理仅适用于 Kohn–Sham / 1-RDM 精确交换泛函，不直接适用于关联 $N$ 电子波函数的多体间接库仑能。

---

## 五、学术意义与快速导读路线

在数学物理、密度泛函理论与形式化验证的交叉层面，本研究的核心价值集中在三个互补方向：其一，v4 根库在 **零外部数值预言机的纯 Lean 4.36.0 内核**中无条件证毕 $D=128$ 通用上界 $C < 1.091996806736$、$C/2^{1/3} < 0.866718439880 < 0.867$ 与 $F_x < 1.173526710847 < 1.174$（更紧的 $D=512$ 伴随件 $C < 1.091839549855$ 归档保留），通用构造来自 Ye Li 的预印本（其式 S41 的未舍入值 $1.091839180624$ 略紧），同时以纯内核认证覆盖全部紧正收缩算子 $0 \le S \le 1$；其二，v4 根库 `Sharp.sharp_constant` 在 Lean 4.36.0 中形式化 Li 的双电子等式 $C_2=C_1$，并另证 $C_1>1.091817185$；其三，归档的 Stage 7C 建立了复 Hermitian Schur–Bochner 对偶、80 位 Lobatto 引擎与显式连续算子形式化框架，并经单调收敛 / Fatou 传递与内核证毕的 $L^2(\mathbb{R}^3,\mathbb{C})$ 谱定理覆盖四类嵌套 1-RDM。

以下导读表按读者需求精准对应最终 30 页 `main.pdf` 的章节页码与核心 Lean 4 文件：

| 读者关注点 | 推荐阅读章节（`main.pdf`） | 关键 Lean 4 源码文件 |
| :--- | :--- | :--- |
| **快速掌握物理背景、常数对比与结论** | Sec. 1（pp. 3–5）与 Table 1（p. 6）、Sec. 2.2–2.4（pp. 9–10） | v4 根库 `Main.lean`、`Sharp/Lower.lean`；归档 `Stage8Universal/D512/Main.lean`、`Stage8N2Sharp/Main.lean` |
| **精读四类 1-RDM 定义与 Stage 7C/Stage 8 主定理** | Sec. 2（pp. 6–10，Defs. 2.1–2.4，Thms. 2.5–2.10） | `SchurPSDDuality.lean`、`TraceClass.lean`、`UnconditionalTraceClass.lean`、`Stage8Universal/Main.lean` |
| **理解 Stage 8 双电子尖锐界 $C_2 = C_1$** | Sec. 7.1（p. 17） | `Stage8N2Sharp/VariationalC1.lean`、`ScalarS54.lean`、`Fillmore3D.lean`、`Balance.lean` |
| **理解 Stage 8 $D=128$ / $D=512$ 通用证书与五次 Bernstein 见证** | Sec. 7.2（pp. 17–19）、Table 4（p. 21） | `Stage8Universal/D512/Main.lean`、`Analytic/QuinticForm.lean`、`Analytic/ProfileReduction.lean`、`D512/Core/Partition.lean` |
| **查看 Stage 8 与 Ye Li 预印本的对照** | Sec. 7.3（p. 19） | `evidence/Stage8Universal/Verification.D512.txt`（工作区源码 `Stage8Universal/` 归档于 `v3.0-pre-overhaul-archive`） |
| **理解 Stage 7C 复 Schur–Bochner 对偶与 37 块证书** | Sec. 3（pp. 11–13，Table 2 在 p. 13） | `S6ComplexGram.lean`、`S6YukawaUniform.lean`、`Certificate.lean`、`Profile.lean` |
| **查看 Stage 7C 二维区域划分与最慢 Yukawa 尾板** | Sec. 4（pp. 13–14） | `S7Assembly.lean`、`Direct.lean`、`Small.lean`、`TailClosure.lean`、`Cover00`–`13` |
| **深入了解 Stage 7C 高精度定点与变阶 Lobatto 引擎** | Sec. 5（pp. 14–15） | `SignPrefix.lean`、`Sign80Packed.lean`、`Sign80Interpolation.lean`、`Sign80.lean` |
| **研读 Fatou 延拓、`toReal` 与谱定理** | Sec. 6（pp. 15–16） | `TraceClass.lean`、`UnconditionalTraceClass.lean` |
| **核查模块清单、公理审计与开放边界** | Sec. 8–9（pp. 20–25，Table 3 在 p. 20，Table 4 在 p. 21，Figure 2 在 p. 22）、Appendix A（pp. 26–28，Table 5 在 p. 28）、Appendix B（pp. 28–30，Table 6 在 p. 29） | v4 根库 `Audit.lean`、`scripts/verify.py`；归档 `verify.py`、`verify_d512.py`、`Unconditional.lean`、`UnconditionalTraceClass.lean` |
