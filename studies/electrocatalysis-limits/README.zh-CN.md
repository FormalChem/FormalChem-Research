# 非平衡多步电催化中的严格全局极限：静态天花板、周期脉冲包络与宏观极化曲线无参排伪

> **一句话核心结论**：对任意理想 $m$ 步单环电催化机理，Christiansen 分母本质上是关于过电位的 Gibbs 指数族；由此可证明三套相互印证的全局极限与诊断理论——静态 Sabatier/线性标度/Tafel 曲率/竞争数选择性极限（Part I）、周期脉冲包络与纯电势 No-Go、结合能调控、平均极限与电容频率截止（Part II）、以及从宏观极化曲线无参排伪机理族的输运耦合 Tafel 曲率、Frumkin 阈值与端到端两步反演、无 RDS 阶数–传递系数锥与生成树响应盒（Part III）。全部核心定理均在 Lean 4.36.0 中通过内核验证；本长文整合为单一原生套件 `FormalChemResearch.ElectrocatalysisLimits`（48 个模块、18,442 行、911 条定理/引理，其中 197 条公开声明由 `Audit.lean` 逐条经 `#print axioms` 审计），基于 `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` 原生构建，零警告。

- **英文原题**：*Strict Global Limits in Nonequilibrium Multi-Step Electrocatalysis: Static Ceilings, Periodic Envelopes, and Parameter-Free Mechanism Falsification from Macroscopic Polarization Curves*
- **整合来源**：本综合长文整合原三篇独立预印本 aiXiv `2612.09682`（静态极限，Part I）、`2612.09695`（周期动态极限，Part II）、`2612.09700`（宏观曲线无参排伪，Part III）；三篇分篇快照完整保留于不可变标签 `v3.1-pre-consolidation-archive`。全部核心定理、精确常数、量词前提与信任边界均予保留，跨篇记号统一见 `paper/sec_models.tex`（PDF 表 1，p. 12）。
- **论文正文**：[`main.pdf`](paper/main.pdf)（72 页，A4；源码入口 [`main.tex`](paper/main.tex)）
- **Lean 4 形式化源码**：[`lean/FormalChemResearch/ElectrocatalysisLimits/`](../../lean/FormalChemResearch/ElectrocatalysisLimits/)（单一原生套件；入口 [`Main.lean`](../../lean/FormalChemResearch/ElectrocatalysisLimits/Main.lean) 与审计 [`Audit.lean`](../../lean/FormalChemResearch/ElectrocatalysisLimits/Audit.lean)：`Part1*` 覆盖 Part I，`Part2*` 覆盖 Part II，`Part3*` 与 `TreeKernel*` 覆盖 Part III，`Common.lean` 为共享基础设施）
- **工具包**：[`tools/dynamic_electrocatalysis/`](tools/dynamic_electrocatalysis/)（8 个文件）与 [`tools/mechanism_falsify/`](tools/mechanism_falsify/)（9 个文件），说明见 [`tools/README.md`](tools/README.md)

---

## 一、统一理论主线

三部分并非三个独立应用，而是同一微动力学结构的三个投影。对理想 $m$ 步单环机理，Christiansen 分母 $\mathcal{Z}(\eta)$ 是电化学长度 $X(i,j)$ 上有限测度的 Laplace 变换，稳态电流为 Nernst 因子 $1-e^{-n_ef\eta}$ 除以 $\mathcal{Z}(\eta)$。由此：

1. **Part I（静态极限）**：在单位电子步 $n_i=1$ 下，热力学极限反映该测度的支撑——无构型依赖的 Sabatier 与双对角调和天花板、氧化物线性标度约束下的极限 $2e^{-\beta\delta/4}\approx1/670$ 动力学折损，以及单项截断误差严格大于 2 倍的下界；对任意实电子数，负方差恒等式给出单环 Tafel 斜率严格递增的禁行定理；双分子 $\mathrm{CO_2RR}(\mathrm{C_1}/\mathrm{C_2})/\mathrm{HER}$ 网络给出紧致竞争数上限与弹性压缩律。
2. **Part II（周期动态）**：任意周期占据测度被逐点速率包络处的静态单环通量控制（定理 II.U），与波形、周期、频率和步数无关；纯电势控制下得到含静态 Sabatier/异质调和天花板的 No-Go（推论 II.1）；结合能调控下得到显式包络、精确两步线性标度闭式与静态可实现性 No-Go（推论 II.2）；平均极限 II.A1–II.A3 给出精确凸性阈值 $u_c=2\ln[(1-\alpha)/\alpha]$；慢脉冲选择性由电流加权平均控制（II.C1）；器件能效与自发电池净功率给出频率截止（II.D2、II.D2b）。
3. **Part III（宏观曲线无参排伪）**：Tafel 曲率符号、吸引 Frumkin 相互作用的反演下界、反应级数–传递系数锥构成三个宏观曲线不变量，无需速率决定步或拟合微观速率常数。定理 III.A 证明任意理想可逆单环耦合一级多物种 Nernst 边界层与串联电阻 $R_u\ge0$ 时 $\dd^2\ln j/\dd\eta^2\le0$（含光滑边界层版本与单向保守的 M7 规则）；定理 III.B 给出准平衡与两步全动力学的精确 Frumkin 阈值、端到端隐式支验证及峰值曲率反演；定理 III.C 给出无 RDS 的阶数–传递系数锥、并联选择性斜率盒与曲率逃逸，以及任意线性网络的生成树响应盒与射线方差恒等式。

---

## 二、核心结论速览（对应 72 页 `main.pdf`）

| 部分与定理 | 核心数学结论 | 物理化学含义与关键定量常数 |
|---|---|---|
| **基础框架**<br>Part I：引理 I.C0、定理 I.C1–I.C3（pp. 11–13） | 稳态存在唯一性；$\mathcal{Z}(\eta)$ 的指数族表示；$m=4$ 时与 16 项 OER 基准严格恒等 | 分子 $1-e^{-n_ef\eta}$ 仅含 Nernst 驱动力，全部机理信息封装于 $m^2$ 项配分函数 $\mathcal{Z}$ |
| **Part I 定理族 1：Sabatier 与线性标度极限**<br>定理 I.1A、I.1A-het、I.1B（pp. 13–17） | 单位电子步 $n_i=1$ 下均质 $\alpha$ 全局上限 $J\le\frac{\bar\nu_G}{m}e^{-\beta\bar E_a}e^{\alpha u}(1-e^{-u})$；非均质 $\alpha_i\in(0,1)$ 双对角调和上限；四步 OER 标度约束 $G_3^0-G_1^0=\delta$ 下双区上限在 $u_\times=\frac D2-\frac{\ln(2c(\alpha))}{\alpha}$ 相交 | $\eta_\times=\eta_{\rm TD}\iff\alpha=\tfrac12$；$\delta=0.74$ eV、$298.15$ K 时 $\alpha=\tfrac12$ 统一上限高过电位比值饱和于 $2e^{-\beta\delta/4}\approx1/670.07$；中心标度族中单项截断在所有 $\eta>0$ 下高估电流 $>2$ 倍（峰值 $3.99993$） |
| **Part I 定理族 2：Tafel 曲率禁行与并联逃逸**<br>定理 I.2A–I.2C（pp. 16–20） | 全局包络 $\alpha_{\min}\le\widetilde\alpha_{\rm app}\le m-1+\alpha_{\max}$；精确负方差恒等式 $\frac1f\widetilde\alpha_{\rm app}'=-V$ 与 $V=0\iff m=1$；严格对数凹性 $\frac{1}{f^2}(\ln J)''=-V-\frac{n_e^2e^{n_ef\eta}}{(e^{n_ef\eta}-1)^2}<0$；双通道并联恒等式 $\frac{1}{f^2}(\ln(J_1+J_2))''=\varpi_1c_1+\varpi_2c_2+\varpi_1\varpi_2(a_1-a_2)^2$ | 只要 $\alpha_{\rm app}>0$（$n_i,\alpha_i\ge0$ 时对整个 $(0,\infty)$ 成立），任意理想单环 Langmuir 机理的 Tafel 斜率必严格递增；双热中性环路解析见证在 $\eta_0=\ln64$ 处达到正曲率 $+\frac1{16}-\frac{64}{63^2}\approx+0.046375$ |
| **Part I 定理族 3：双分子 CO$_2$RR 选择性**<br>定理 I.3A–I.3C（pp. 19–22） | 七步网络正稳态唯一；竞争数 $\chi=\frac{k_2k_A^+}{k_1^2(1+r_H)}$ 控制紧致上限 $R<\frac{2\chi}{1+\sqrt{1+8\chi}}$ 且 $\eps$-可达；弹性压缩恒等式 $\frac1f(\ln c^\star)'=-\frac{(1-\gamma_{\rm nl})q_1'+\gamma_{\rm nl}q_2'}{1+\gamma_{\rm nl}}$ | 碳选择性 $S_{\mathrm{C_2}}<1-\frac{2}{1+\sqrt{1+8\chi}}$（严格大于同条件 $\mathrm{FE}_{\mathrm{C_2}}$）；高 $\chi$ 区上限呈 $\sqrt{\chi/2}$ 亚线性增长；二聚权重 $\gamma_{\rm nl}\in(0,1)$ 将共同电位敏感度压缩为 $(1+\gamma_{\rm nl})^{-1}\in(\tfrac12,1)$ |
| **Part II 定理族 U 与推论 1–2**<br>引理 II.L、定理 II.U、推论 II.1–II.2、命题 II.1（pp. 24–28） | 任意周期占据测度满足 $J\le J_{\rm ss}(K^+,K^-)$（逐点包络速率）；纯电势脉冲满足 $\bar J\le J_{\rm ss}(\eta_{\max})$，并受一般 $n$ Sabatier/异质调和天花板控制；结合能调控包络及两步线性标度闭式 $\frac{q_0}{2}\psi_\alpha(u+\beta A_x)$ | 纯电势脉冲无法超过 $\eta_{\max}$ 处静态电流（单向 No-Go）；静态可实现性 No-Go 表明打破静态顶需要混合符号 LSR 斜率或离开线性单点模型；两步 LSR 示例最大放大界 $\psi_\alpha(2)/\psi_\alpha(1)=2.255$，快极限 $0.5876$（$1.1276\times$ 静态顶） |
| **Part II 平均极限、选择性与器件截止**<br>定理 II.A1–II.A3、II.A2$'$、II.C1、II.D2、II.D2b（pp. 28–32） | 慢脉冲 No-Go；快极限精确公式与等号条件；凸性阈值 $u_c=2\ln[(1-\alpha)/\alpha]$；异质快脉冲界；慢脉冲 FE 为静态 FE 的电流加权平均；$f_{\rm sw}\le f_{\max}(\epsilon_{\rm e,t})=\frac{n_{\rm tot}eJ_{\max}(E_{\rm thermo}/\epsilon_{\rm e,t}-E_{\rm cell})}{C_{\rm dl}(\Delta E)^2}$ | $\alpha\ge\tfrac12$ 时快脉冲相对平均电势严格 Jensen 增益；$\alpha<\tfrac12$ 且相位位于 $(0,u_c)$ 时严格 Jensen 损失；D2 截止需 $\epsilon_{\rm e,t}<E_{\rm thermo}/E_{\rm cell}$；D1/D2/D7 示例截止分别 $0$ / $26.29$ / $119.20$ Hz（标称 $C_{\rm dl}=20~\mu\mathrm{F\,cm^{-2}}$） |
| **Part III 定理族 A：输运耦合曲率 No-Go**<br>定理 III.A1–III.A4、III.A3$'$（pp. 38–41） | 对数通量核联合凹性 $\nabla^2\mathcal{G}=-\frac{e^u}{(e^u-1)^2}aa^\top-\mathrm{Cov}_w(M)\preceq0$；耦合一级多物种边界层恒等式；Koutecký–Levich 与常阶数推论；欧姆降恒等式 $\frac{\dd^2M}{\dd E_{\rm meas}^2}=\frac{\kappa'-R_uj\kappa^3}{(1+R_uj\kappa)^3}$ | 任意理想可逆单环 + 一级 Nernst 输运 + $R_u\ge0$ 均有非正 Tafel 曲率；测得正曲率可单向排伪整个机理族；$R_u$ 只具单向保守性（M7：正曲率仍是有效证据，负曲率不能排除被掩盖的真正曲率） |
| **Part III 定理族 B：Frumkin 阈值与反演**<br>定理 III.B1–III.B3、III.B2$'$（pp. 41–43） | 排斥 $g\ge0$ 严格负曲率；吸引 $g=-\Gamma$ 准平衡正曲率充要条件 $\Gamma>1/\max(\gamma,1-\gamma)\in[1,2]$；两步全动力学（全局稳定前提 $0<\Gamma(\gamma_1+\gamma_2)<4$ 且 $\alpha_1\ne\alpha_2$）正曲率充要条件 $\Gamma>1/\max(\gamma_1,\gamma_2)$，$\alpha_1=\alpha_2$ 恒为零；峰值曲率反演 $\Gamma\ge\Gamma_{\min}(\mathfrak{m})$ 与三次下界 $\Gamma_{\rm lo}(\mathfrak{m})=4(1-y_*)$，$4\mathfrak{m}y^3+4y-3=0$ | 反演为条件下界：若仍尝试用单环准平衡 Frumkin 模型解释正曲率，则吸引强度至少为 $\Gamma_{\rm lo}(\mathfrak{m})$；对任意有限正峰值 $\mathfrak{m}>0$ 均有唯一反演值 $\Gamma\in(1,4)$ 且稳定性分母严格为正，故 $\Gamma$ 接近 $4$ 仅表明所需相互作用接近临界区，本身不能仅靠数学定理排除 Frumkin 模型，需独立物理/实验上界 $|\Gamma|\le\Gamma_{\max}<4$ 或其他不相容证据；表 4（p. 43）高精度核验偏差 $\le5.0\times10^{-11}$ |
| **Part III 定理族 C：阶数–$\alpha$ 锥与线性网络**<br>定理 III.C1–III.C3（pp. 43–47） | 全电化学单环 $r_-^{(k)}\alpha_{\rm app}\le p_k\le r_+^{(k)}\alpha_{\rm app}$，$r_-^{(k)}=\min_i\varsigma_{i,k}/n_i$，$r_+^{(k)}=\max_i\varsigma_{i,k}/(\alpha_i n_i)$；并联曲率恒等式与选择性斜率盒；任意强连通线性网络生成树盒 $\Delta_{\rm tree}(T_{\min})\le F_{\rm vec}\le\Delta_{\rm tree}(T_{\max})$，射线导数 $=\mathrm{Var}(\Delta_{\rm tree})$ 且受 Popoviciu 界控制 | 零电子化学步或 $\alpha_i>1$ 破坏 C1 锥（明确反例）；并联支路以方差项逃逸曲率 No-Go；C3 桥接至主方程平稳律并给出 `responseBox` 外的精确排伪；主优势族极限不断言取到盒端点（$K_3$ 反例） |

---

## 三、证明主线与关键结构

整套理论不依赖数值拟合，而依赖三个代数与统计物理结构：

```mermaid
flowchart TD
    A["多步电催化微动力学方程"] --> B["单环 m 步网络 (I.C1-C2)"]
    A --> C["七步双分子 CO2RR/HER 网络 (I.3A)"]
    A --> D["周期占据测度 / 有限相位轨道 (II.U)"]
    A --> E["多反应物单环 + 一级 Nernst 层 + Frumkin (III.A-B)"]

    B --> F["Christiansen 分母 Z(eta) = 指数族配分函数"]
    F --> G["按路径长度 d 分组 + Jensen / 调和权重消元"]
    G --> H["Sabatier / 调和 / ≈1/670 标度折损 (I.1A-1B)"]
    F --> I["-ln Z 二阶导数 = 负方差 -V(eta)"]
    I --> J["单环严格对数凹性与 Tafel 禁行 (I.2A-2B)"]
    J --> K["并联方差竞争项 (I.2C, III.C2)"]

    C --> L["二次位点守恒 Q2 c^2 + Q1 c = 1"]
    L --> M["剥离正松弛项 -> R + 2R^2 < chi (I.3B)"]
    L --> N["隐函数对数微分 -> (1+gamma_nl)^(-1) 弹性压缩 (I.3C)"]

    D --> O["符号传播引理 + 占据测度包络"]
    O --> P["纯电势 No-Go / 结合能包络 / 平均极限 / D2 截止 (II.1-2, A1-A3, D2)"]

    E --> Q["联合凹性 + 耦合边界层恒等式 + M7"]
    Q --> R["Frumkin 阈值与反演 / 阶数-α 锥 / 生成树盒 (III.A-C)"]
```

- **路径长度分组与零自由度消元（Part I, Suite 1）**：均质 $\alpha$ 下按循环步距 $d=d(j,i)$ 将 $m^2$ 项分母分成 $m$ 条对角线，循环闭合 $\sum_i\Delta G_i^0=0$ 使每条对角线上的中间体自由能算术平均精确抵消，再施加带等号条件的指数加权 Jensen 不等式（引理 I.C0），得到不依赖任何中间体能量的全局 Sabatier 上限。异质 $\alpha_i\in(0,1)$ 时改用倒数权重构造位移指数，在 $d=0$ 与 $d=m-1$ 两条不相交对角线上消去所有 $G_i^0$，自然导出调和平均 $\bar\alpha_H$。四步 OER 施加 $G_3^0-G_1^0=\delta$ 后仅剩一个自由描述符，三项加权几何平均消去 $x$，得到高、低过电位两段上限及其在 $\alpha=\tfrac12$ 的统一闭式；中心标度族中精确加倍恒等式保证 $\mathcal{Z}/\mathcal{M}>2$ 恒成立。
- **负对数配分函数二阶导数即负方差（Part I, Suite 2；Part III, Theorem III.A）**：$\mathcal{Z}(\eta)=\sum_{i,j}\exp(L_0(i,j)-X(i,j)f\eta)$ 是以 $u=f\eta$ 为逆温度、以电化学长度 $X(i,j)$ 为“能量”的有限配分函数；$-\ln\mathcal{Z}$ 的一阶导数为 Gibbs 均值 $\widetilde\alpha_{\rm app}=\langle X\rangle$，二阶导数精确等于负方差 $-V(\eta)\le0$。多反应物情形进一步给出联合凹性 Hessian 恒等式与边界层耦合曲率恒等式，并证明一级 Nernst 输运与串联电阻只向保守方向推动曲率。
- **二次位点守恒与松弛项剥离（Part I, Suite 3）**：七步双分子网络消元为关于 ${}^{*}\mathrm{CO}$ 覆盖率 $c^\star$ 的二次位点守恒方程 $Q_2(c^\star)^2+Q_1c^\star=1$，按 $(k_1,k_2)$ 重组为 $\chi^{-1}(R+2R^2)+\mathrm{slack}=1$，由 $\mathrm{slack}>0$ 得紧致上限，并由 $k_1=k_{1d}=M$、$k_2=k_{2d}=\chi_0M^2$ 的 $M\to\infty$ 极限证明 $\eps$-可达。隐函数对数微分产生额外因子 $2$，使分母变为 $1+\gamma_{\rm nl}$，给出自缓冲负反馈与敏感度压缩。
- **周期占据测度包络与符号传播（Part II）**：若 $J>J^*$ 则 $\delta=\mu-\theta^*$ 满足 $\sum_i\delta_i=0$ 且每条边 $K_i^+\delta_i-K_i^-\delta_{i+1}>0$，符号传播引理 II.L 迫使 $\delta=0$ 矛盾；该论证对任意 $m$、任意波形、周期和频率成立。连续时间版本以显式闭合 $C^1$ 周期轨道假设结构为条件，不假设周期 ODE 解的存在唯一性。
- **宏观曲线不变量与前提门控（Part III）**：正曲率单向排伪“理想单环 + 一级输运 + 排斥 Frumkin”族；若仍尝试单环准平衡 Frumkin 解释，反演给出吸引强度的条件下界；反应级数轴给出独立的 C1 锥。所有定理前提在 Python 诊断中一一对应为三态前提门（`satisfied`/`unknown`/`violated`），缺失前提绝不输出 `falsified`。

---

## 四、Lean 4 形式化与信任边界

全部核心定理在 **Lean 4.36.0 + Mathlib** 中形式化并整合为单一原生套件 `FormalChemResearch.ElectrocatalysisLimits`，以 `Main.lean` 统一导出、以 `Audit.lean`（197 条 `#print axioms` 指令）逐条审计；构建开启 `warningAsError = true`，零 `sorry`、零 `native_decide`、零自定义公理，全部声明仅依赖标准三条公理 `propext`、`Classical.choice`、`Quot.sound`。

| 组件 | 模块数 | 总行数 | 声明数 / 导出方式 |
|---|---:|---:|---|
| `Part1*`（Part I，静态） | 8 | 4,294 | 51 条顶层陈述由 `Main.lean` 转导出（I.C0–I.C3、I.1A、I.1A-het、I.1B、I.2A–I.2C、I.3A–I.3C）；`Common.lean`（408 行、38 条）提供共享基础设施 |
| `Part2*`（Part II，动态） | 8 | 3,229 | `Main.lean` 转导出 9 条动态别名（Part2Defs 253、Part2Envelope 769、Part2EnvelopeOrbit 483、Part2EnvelopeGenHet 334、Part2Monotonicity 730、Part2Selectivity 174、Part2SlowModulation 183、Part2SlowSelectivity 303） |
| `Part3*`（Part III，机理） | 17 | 7,263 | 253 条定理/引理（含 Part3Transport* 7 模块、Part3Frumkin* 3 模块、Part3ReactantOrders* 2 模块、Part3Selectivity、Part3TreeResponse、Part3CTMCTreeBridge、Part3Defs、Part3ChannelSelectivity） |
| `TreeKernel*`（Part III，树核） | 12 | 2,603 | 165 条定理/引理（含 `AllNSI1` 子模块与 `all_N_si1`） |
| `Main` / `Audit` | 2 | 645 | 51 条顶层静态定理与 9 条动态别名导出；197 条公理审计指令 |
| **合计** | **48** | **18,442** | **911 条定理/引理；197 条公开声明经审计** |

- **声明–定理对照**：附录 C（p. 58 起）逐条列出 Part I 的 51 条陈述（全部位于 `Main.lean`，证明内容位于 `Part1*` 与 `Common` 模块）；附录 D（p. 59 起；表 13–14 在 pp. 61–62）列出 Part II 模块与 `Part2*` 声明对照；附录 E（p. 62 起；表 15–17 在 pp. 65–67）列出 Part III 模块架构与 `Part3*`/`TreeKernel*` 定理清单。全部标识符与行号已与当前 `.lean` 源码逐条核对。
- **相对原预印本的源码更新**：原三套独立目录（`ElectrocatalysisGlobalLimits`、`DynamicElectrocatalysis`、`MechanismFalsification`）已合并为单一原生套件 `lean/FormalChemResearch/ElectrocatalysisLimits/`（48 个模块，18,442 行）；原 `Statement.lean` 索引由 `Main.lean` + `Audit.lean` 取代，原 `ChannelSelectivity.lean` 成为 `Part3ChannelSelectivity.lean`（78 行，3 条定理），由 `Main.lean` 导入并纳入同一审计。

### 清晰的信任边界（什么已被内核证明，什么在内核之外）

1. **连续时间周期动态的条件性**：Lean 不形式化非自治 ODE 周期解的存在唯一性（也不形式化 Floquet 理论）。连续时间陈述以显式 `ContinuousPeriodicOrbit` 假设结构（单纯形上的闭合 $C^1$ 轨道、循环律、$\theta$ 与边通量可积）为条件；慢调制极限还依赖一族周期无界（$T_n\to\infty$）的闭合轨道及准静态占据几乎处处收敛，由 Mathlib 控制收敛定理证明 $\lim\bar J_{i,T}=\int_0^1J_{\rm ss}(\Delta G(s))\,\dd s\le\max J_{\rm ss}$。有限相位轨道（`FinitePeriodOrbit`、`BindingEnergyPulse`）给出无条件定理。
2. **CO$_2$RR 选择性与 D2 截止的模型前提**：II.C1 慢脉冲选择性 No-Go 要求每个活跃脉冲相的总电子通量非负（$D_{{\rm tot},k}>0$），脉冲跨越阳极氧化/剥离区间时不得调用；II.D2 截止假设理想无能量回收方波电容模型 $P_{\rm cap}=C_{\rm dl}(\Delta E)^2f_{\rm sw}$ 且 $\epsilon_{\rm e,t}<E_{\rm thermo}/E_{\rm cell}$，省略 $R_sC_{\rm dl}$ 滤波与电容能量回收，因而只是该模型下的必要设计参考。
   - **静态混合值与任意频率静态上界**：超过慢极限占空比加权静态混合值 $\sum_k w_kJ_{\rm ss}(\eta_k)$ 在理想纯电势单环模型的有限频率下即可发生（三步见证的混合值 $0.304677$、有限周期峰 $0.315400$、而 $J_{\rm ss}(\eta_{\max})=0.659483$）；只有超过匹配的静态最大电势上界 $J_{\rm ss}(\eta_{\max})$ 才严格排伪固定 $G^0$ 单环模型。D1–D8 图谱缺少匹配的 $J_{\rm ss}(\eta_{\max})$ 基线，因此其“超过静态混合值”的条目仅属现象演示，而非严格 No-Go 排伪。
   - **快慢平均的形式化范围**：Lean 证明的是有限权重平均不等式、有限相位平均速率通量 `fastLimitFlux` 及其上界；未形式化周期 ODE 轨线在 $T\to0$ 时收敛到平均速率模型（也未形式化 Floquet 理论），该识别属于内核之外的建模/分析步骤。
3. **机制排伪定理的前提边界**：III.A 要求理想可逆单环、产物活度缓冲、$n_i\ge0$、$\varsigma_{i,k}\ge0$、一级 Nernst 层、$j<j_{L,k}$、$u>0$、$\varkappa_k=\partial_\sigma\mathcal{G}\ge0$（排除毒化型负反应级数）；正曲率仅在前提满足且数据位于正电流阳极支时构成排伪。产物累积仅在抽象对数通量核层面以分离的 reactant/product 符号覆盖。III.B 反演以单环准平衡 Frumkin 解释为条件；对任意有限正峰值 $\mathfrak{m}>0$ 均有唯一反演值 $\Gamma\in(1,4)$ 且稳定性分母严格为正（如 $\Gamma=3.999$ 时 $M_{\max}\approx1.29\times10^8$），因此 $\Gamma$ 接近 $4$ 仅表明所需相互作用接近临界区，本身不能仅靠数学定理排除 Frumkin 模型；排除该模型需要独立的物理/实验上界 $|\Gamma|\le\Gamma_{\max}<4$ 或其他不相容观测证据。III.C1 锥要求 $n_i>0$、$0<\alpha_i\le1$、$\varsigma_{i,k}\ge0$、$u>0$；零电子步与 $\alpha_i>1$ 有明确反例。III.C3 仅针对线性网络，主优势族极限不断言取到盒端点（$K_3$ 反例）。
4. **内核之外的计算与统计层**：图 1–9 的全部数值曲线、$2700$/$2200$ 组随机参数扫描、合成验证场景、Monte Carlo 假阳性率、文献特征级演示以及认证闭式的十进制代入（如 $1/670.07$、$0.37$ V、$\beta=38.9217~\mathrm{eV}^{-1}$、$D=28.802$、截断峰值 $3.99993$）均在 Lean 内核之外计算。Part III 诊断的局部三次回归、数据驱动带宽选择与同时 sup-$t$ 95% 置信带属于 Python 统计层，不是 Lean 证明对象；零曲率边界零模型在 2% 噪声、120 点/浓度下的 200 次 Monte Carlo 经验假阳性率为 4.0%（A3）、4.0%（B1）、4.5%（C1）与 7.0%（任一族），相应 95% Wilson 区间见正文表 7（p. 48）。全部验证曲线均为确定性合成真值，三条文献条目为特征级演示（`raw_curve_digitized=false`），不伪造离散曲线或置信区间。
5. **物理模型边界**：Part I/II 的基线为理想 Langmuir 热力学（单一活性位点、恒定 Butler–Volmer 传递系数、无侧向相互作用），Part III 则显式纳入 Frumkin 侧向相互作用与一级多物种 Nernst 传质边界层及欧姆降，Part II 的 D2 电容截止与实验图谱讨论双电层充电、局部 pH、重构与传质等模型外机制；Tafel 禁行与曲率排伪均为**单向排除**（观测到斜率变小或正曲率可否定整个理想单环族，但无法单独证实 LOM，仍须结合 $^{18}\mathrm{O}$ 同位素标记等独立证据）；$u_\times$ 是两条**理论上限**的交点而非实验 Tafel 拐点预测；定理 I.3B 约束的是碳选择性 $S_{\mathrm{C_2}}$，而非含 HER 分流与电子数加权（乙烯 $6e^-$/C 对甲烷 $8e^-$/C）的法拉第效率 $\mathrm{FE}_{\mathrm{C_2}}$。

---

## 五、工具包与复现

工具目录为 [`studies/electrocatalysis-limits/tools/`](tools/)，包含两套仅用标准库 + NumPy/SciPy/Matplotlib、纯 CPU、无网络访问的工具（从原分篇目录原样复制，未含 `__pycache__`/`.pyc`；总说明见 [`tools/README.md`](tools/README.md)）：

- **`dynamic_electrocatalysis/`（8 个文件）**：定理 II.U、推论 II.1–II.2、II.A2 凸性阈值、II.D2/II.D2b 截止、五物种 CO$_2$RR/HER 周期打靶与 D1–D8 实验图谱；命令行设计计算器 `pulsed_design_calculator.py` 与全流程 `run_benchmark.py`。
- **`mechanism_falsify/`（9 个文件）**：定理 III.A–III.C 的前提门控诊断；局部三次回归/同时 sup-$t$ 置信带、Frumkin 反演、合成真值验证与文献特征级演示；CLI `falsify.py` 与验证入口 `validate.py`。

在仓库根目录运行：

```bash
# Part II 工具：命令行设计计算器与自检
PYTHONPATH=studies/electrocatalysis-limits/tools \
python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator --self-test

# Part II 全流程（CO2RR 扫描 + D1-D8 图谱 + 图 + CLI 自检）
PYTHONPATH=studies/electrocatalysis-limits/tools \
python3 -B -m dynamic_electrocatalysis.run_benchmark --output-dir /path/to/exp_benchmark

# Part III 诊断 CLI
PYTHONPATH=studies/electrocatalysis-limits/tools \
python3 -B -m mechanism_falsify.falsify --help

# Part III 完整验证套件
PYTHONPATH=studies/electrocatalysis-limits/tools PYTHONDONTWRITEBYTECODE=1 \
python3 -B -m mechanism_falsify.validate \
  --outdir /path/to/exp_validation --bootstrap 500 --mc-bootstrap 200 \
  --mc-trials 30 --zero-curv-trials 200
```

Lean 形式化验证命令：

```bash
lake build FormalChemResearch.ElectrocatalysisLimits.Main FormalChemResearch.ElectrocatalysisLimits.Audit
python3 -B scripts/verify.py electrocatalysis-limits --in-tree-only
```

可选公理审计（标准公理配置；`scripts/verify_axioms.sh` 要求给出模块与至少一个声明名）：

```bash
./scripts/verify_axioms.sh --profile standard_only \
  FormalChemResearch.ElectrocatalysisLimits.Main \
  thm1a_sabatier_global_ceiling universal_dynamic_envelope_bound \
  markovChainTree stationary_response rayScore_bounds c3_excludes_response \
  log_rate_ratio_slope fitted_slope_constraint rate_difference_response
```

---

## 六、科学意义与开放问题

- **定量设计准则与代理模型正则化**：Part I 的三套定理转化为可操作的筛选规则——用受限上限而非无约束 Sabatier 上限评估氧化物 OER；在 CO$_2$RR 中抑制 C$_1$ 速率 $k_1$（因 $\chi\propto k_1^{-2}$）的对数杠杆是加速二聚 $k_2$ 的两倍；将全局包络、对数凹性与选择性斜率包络作为凸投影硬约束嵌入机器学习电催化代理模型，并在昂贵 DFT 之前用机检禁行定理预筛机理。
- **周期动态设计规则**：Part II 的实验前检查清单（匹配静态基线含 $\eta_{\max}$、分离结合能调控与纯电势控制、快脉冲凸性阈值检验、显式电容能量预算、完整报告脉冲参数）与 D1–D8 图谱表明，最大报道增益（D1 $20\times$、D4 $33\times$、D7 $480\%$、D8 $1.4$–$2.5\times$）超过占空比加权静态混合值，但这些案例缺少匹配的静态最大电势上界 $J_{\rm ss}(\eta_{\max})$ 基线，因此只能作为现象演示而非严格排伪；严格排伪需在相同最大过电位下超过匹配的 $J_{\rm ss}(\eta_{\max})$（或由独立参数给出其上界）。D2 的 C$_2$H$_4$/乙醇增益温和而 CH$_4$ 增益伴随重构与局部 pH 变化；D5 为传质/重构，D6 为非法拉第过程。
- **无参排伪与开放问题**：Part III 将问题从“哪个机理产生此 Tafel 斜率”转为“哪些机理族与整条曲线的曲率符号和阶数–$\alpha$ 锥不相容”。未来方向包括：将单点方差恒等式推广至空间耦合多活性位点（位点内方差 + 位点间协方差分解）；将竞争数上限推广至乙醇、乙酸等其他 C$_2$ 产物；刻画偏离精确线性标度等式后的“破标度空间”几何；为周期包络加入循环守恒约束以收紧界并给出有限频率内点共振的尖锐判据；以及带公开来源的数字化实验案例、零电子步的锥推广与非线性网络推广。

---

## 七、页码导读（72 页 `main.pdf`）

| 阅读目标 | 推荐章节与页码（`main.pdf`） | 关键图表 / 对应 Lean 模块 |
|---|---|---|
| 10 分钟把握统一动机、三部分结构与溯源 | 第 1 节（pp. 4–7） | — |
| 统一模型与跨篇记号调和 | 第 2 节（pp. 7–12）；表 1（p. 12） | — |
| Part I：通用指数族与 OER 基准兼容 | 第 3 节（pp. 11–13）：引理 I.C0、定理 I.C1–I.C3 | `Common.lean`、`Part1CompatOER.lean` |
| Part I：Sabatier 上限、≈1/670 折损与截断误差 | 第 4 节（pp. 13–17）：定理 I.1A、I.1A-het、I.1B；附录 A（p. 57） | 图 1（p. 17）；`Part1Sabatier.lean`、`Part1SabatierOER.lean` |
| Part I：Tafel 负方差禁行与并联逃逸 | 第 5 节（pp. 16–20）：定理 I.2A–I.2C | 图 2（p. 20）；`Part1TafelCore.lean`、`Part1TafelParallel.lean` |
| Part I：七步 CO$_2$RR/HER 竞争数与弹性压缩 | 第 6 节（pp. 19–22）：定理 I.3A–I.3C | 图 3（p. 22）；`Part1CO2RRCore.lean`、`Part1CO2RRBV.lean`、`Part1CO2RRBVElasticity.lean` |
| Part II：动态设定、No-Go 定位与三问 | 第 7 节（pp. 22–24） | — |
| Part II：通用包络、纯电势 No-Go 与结合能包络 | 第 8 节（pp. 24–28）：引理 II.L、定理 II.U、推论 II.1–II.2、命题 II.1 | 图 4（p. 33）；`Part2Envelope.lean`、`Part2EnvelopeOrbit.lean`、`Part2EnvelopeGenHet.lean`、`Part2SlowModulation.lean` |
| Part II：平均极限、慢脉冲选择性与电容截止 | 第 9–10 节（pp. 28–32）：定理 II.A1–II.A3、II.C1、II.D2–II.D2b | 表 2（p. 32）；`Part2Monotonicity.lean`、`Part2Selectivity.lean`、`Part2SlowSelectivity.lean` |
| Part II：D1–D8 图谱与周期打靶 | 第 11 节（pp. 32–37） | 图 5–6（pp. 33, 35）；表 3（p. 34） |
| Part III：模型、记号与定理清单 | 第 12 节（pp. 37–38） | — |
| Part III：输运耦合曲率 No-Go 与 M7 | 第 13 节（pp. 38–41）：定理 III.A1–III.A4、III.A3$'$ | `Part3TransportCore.lean`、`Part3TransportCalculus.lean`、`Part3TransportBoundary1–3.lean`、`Part3TransportSigned.lean`、`Part3TransportOhmic.lean` |
| Part III：Frumkin 阈值与端到端两步反演 | 第 14 节（pp. 41–43）：定理 III.B1–III.B3、III.B2$'$ | 表 4（p. 43）、图 7（p. 44）；`Part3FrumkinCurvature.lean`、`Part3FrumkinThreshold.lean`、`Part3FrumkinEnvelope.lean` |
| Part III：阶数–$\alpha$ 锥、并联盒与生成树响应 | 第 15 节（pp. 43–47）：定理 III.C1–III.C3 | 图 9（p. 51）；`Part3ReactantOrdersCore.lean`、`Part3ReactantOrdersBounds.lean`、`Part3Selectivity.lean`、`Part3TreeResponse.lean`、`Part3CTMCTreeBridge.lean`、`Part3ChannelSelectivity.lean`、`TreeKernel/` |
| Part III：诊断架构、合成验证与文献演示 | 第 16 节（pp. 47–49）；第 17 节（pp. 49–52）；第 18 节（p. 52） | 表 5–9（pp. 47–50）、图 8（p. 49） |
| 综合设计规则、代理约束与三套件审计 | 第 19 节（pp. 53–56）；第 20 节（p. 56） | 表 10（p. 55） |
| 声明索引与附录 | 附录 A–F（pp. 57–64） | 表 11–12（p. 58）、表 13–14（pp. 61–62）、表 15–17（pp. 65–67）；参考文献 p. 68 |
