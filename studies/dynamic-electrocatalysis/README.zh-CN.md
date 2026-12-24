# 中文摘要导读：脉冲电催化的严格极限与设计法则

**论文标题**：Strict Limits and Design Rules for Pulsed Electrocatalysis: A Machine-Checked Envelope Theory from Pure-Potential No-Go to Capacitive Frequency Cutoffs

**署名**：FormalChem Collaboration（项目发起与学术监督：Keqin Hu (Oasis Era)，hkq@lvzhou.tech）

- **论文正文**：[`main.pdf`](paper/main.pdf)（27 页，A4；源码 [`main.tex`](paper/main.tex)、参考文献 [`references.bib`](paper/references.bib)）
- **Lean 4 形式化源码**：[`lean/Conjectures/DynamicElectrocatalysis/`](../../lean/Conjectures/DynamicElectrocatalysis/)（6 模块、2,934 行；`SlowModulation.lean` 173 行，`Statement.lean` 175 行、77 条 alias）
- **开源设计计算器**：[`studies/dynamic-electrocatalysis/tools/dynamic_electrocatalysis/`](tools/dynamic_electrocatalysis/)（8 文件；命令行入口 `PYTHONPATH=studies/dynamic-electrocatalysis/tools python3 -B -m dynamic_electrocatalysis.pulsed_design_calculator`）
- **公开归档**：[`github.com/FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research)，包含连续慢调制模块 `SlowModulation.lean` 与 `Statement.lean`。

---

## 1. 面向实验化学家的三条主线结论

### （1）纯电势脉冲什么时候不可能超越静态 Sabatier 火山？

- **定理 U（Universal Dynamic Envelope Bound）**：任意周期占据测度 $(\mu,J)$（$\mu_i\ge0$、$\sum_i\mu_i=1$，且逐边满足 $J\le K_i^+\mu_i-K_i^-\mu_{i+1}$），对任意步数 $m$、任意波形、任意周期与频率，都有
  $$\bar J\le \operatorname{unicyclicNetFlux}(K^+,K^-).$$
- **推论 1（纯电势脉冲 No-Go）**：固定 $G^0$、任意非负步电子数 $n_i\ge0$（覆盖纯化学步 $n_i=0$ 与多电子步 $n_i\ge2$，且 $\sum_i n_i>0$）、$0\le\alpha_i\le1$、$\eta(t)\le\eta_{\max}$ 时，
  $$\bar J\le p.\mathrm{flux}\,\eta_{\max},$$
  等 $\alpha$ 时进一步不超过一般 $n$ 形式的 $\mathrm{sabatierCeilingGen}$ 上界，异质 $\alpha$（$m\ge2$）时不超过一般 $n$ 异质调和上界 $\mathrm{hetCeilingGen}$；两者在 $n_i=1$ 时精确退化回原单位电子天花板 $p.\mathrm{sabatierCeiling}\,\alpha\,\eta_{\max}$ 与异质调和上界。也就是说：**纯电势脉冲不可能超过窗口最大过电势处的静态通量，更不可能超过静态火山顶**。要突破必须离开该模型（结合能调制、覆盖度依赖能垒、多活性位/双分子步、传质/局域 pH/表面重构等）。连续时间版本通过条件式 `ContinuousPeriodicOrbit` 结构已形式化：仅假设轨道在周期 $T>0$ 后闭合（$\theta(T)=\theta(0)$）、停留于单纯形、满足循环律且边通量可积，波形 $\eta(t)\in[\eta_{\min},\eta_{\max}]$ 无需额外连续性/周期性假设，且不假设 ODE 周期解存在性。
- **推论 2（Dauenhauer 结合能调制包络）**：对 $\Delta G_i(t)\in[\Delta G_i^{\min},\Delta G_i^{\max}]$ 的周期调制，
  $$\bar J\le \operatorname{unicyclicNetFlux}(K^+,K^-),$$
  其中 $K^\pm$ 在 $\Delta G_i^{\min}$ 取值。等 $\alpha$ 两步 LSR 闭式给出有效过电势 $u_{\rm eff}=u+\beta A_x$ 处的静态 Sabatier 顶：
  $$\bar J\le\frac{A_0}{2}\left[e^{\alpha(u+\beta A_x)}-e^{-(1-\alpha)(u+\beta A_x)}\right]=\frac{A_0}{2}g(u+\beta A_x),$$
  最大放大倍数上界为 $g(u+\beta A_x)/g(u)$。
- **静态可实现 No-Go**：若存在单一允许构型 $G^*$ 同时实现所有边最小值 $\Delta G_i^{\min}=G^*_{i+1}-G^*_i$，则包络退化为 $G^*$ 的静态通量，无法超越静态顶。一维 LSR 有 $\sum_i\lambda_i=0$，任何非恒定调制必有混合符号斜率（存在 $\lambda_i<0<\lambda_j$）；因此破墙至少需要“包络构型非热力学一致（混合符号）”或“离开线性单活性位模型”之一。

### （2）什么时候脉冲在平均电势下反而严格亏损？

- **A1 慢脉冲 No-Go**：慢极限下 $\bar J_{\rm slow}=\sum_k w_k p.\mathrm{flux}\,\eta_k\le\max_k p.\mathrm{flux}\,\eta_k$。它可以超过固定平均电势处的静态通量（凸性所致），但绝不超过窗口最大电势处的静态值。
- **A2 快极限精确公式与凸性阈值**：$n_i=1$、$0<\alpha<1$、$\eta_k>0$ 时，
  $$\bar J_{\rm fast}=\Phi\,J_{\rm ss}(u_{\rm eff};k_0,G^0)\le C(A_+-A_-),$$
  等号条件（$m\ge2$）为所有 $G_i^0$ 相等且所有 $\nu_i e^{-\beta E_{a,i}}$ 相等。令 $g(u)=e^{\alpha u}-e^{-(1-\alpha)u}$，则
  $$g''(0)=2\alpha-1,\qquad u_c=2\ln\frac{1-\alpha}{\alpha}.$$
  $\alpha\ge1/2$ 时 $g$ 在 $(0,\infty)$ 严格凸（正过电势下快脉冲相对平均电势有 Jensen 增益）；$0<\alpha<1/2$ 时 $g$ 在 $(0,u_c)$ 严格凹，脉冲落在该区间时 **快脉冲严格低于静态平均电势**（Jensen 亏损）。
- **A3 异质 $\alpha$ 快脉冲**：平均速率受端点速率包络控制，由速率单调性引理得 $\bar J_{\rm fast}\le p.\mathrm{flux}\,\eta_{\max}$，再套等 $\alpha$ 或异质调和上界。速率单调性导数已修正为 $J(\lambda)=(\lambda-R)/(\lambda D_0+D_1)$、$J'(\lambda)=(D_1+RD_0)/(\lambda D_0+D_1)^2>0$ 与 $J(\mu)=(1-\mu R)/(D_0+\mu D_1)$、$J'(\mu)=-(RD_0+D_1)/(D_0+\mu D_1)^2<0$（含 $m=1$ 边界核验）。

### （3）高频双电层电容损耗什么时候吃光效率增益？

- **C1 慢脉冲选择性 No-Go**：$\mathrm{FE}_{\rm slow}=\frac{\sum_k w_kD_k\,\mathrm{FE}_{\rm ss}(\eta_k)}{\sum_k w_kD_k}\le\max_k\mathrm{FE}_{\rm ss}(\eta_k)$。
- **D2 电解池效率截止频率**：在理想阶跃、无能量回馈的电容模型 $P_{\rm cap}=C_{\rm dl}(\Delta E)^2 f_{\rm sw}$ 下，
  $$\varepsilon=\frac{e\,n_{\rm tot}\bar J\,E_{\rm thermo}}{e\,n_{\rm tot}\bar J\,E_{\rm cell}+C_{\rm dl}(\Delta E)^2 f_{\rm sw}}\in(0,1),$$
  对目标效率 $\varepsilon_t>0$（要求 $E_{\rm thermo}/\varepsilon_t-E_{\rm cell}>0$），$\varepsilon\ge\varepsilon_t$ 的必要条件为
  $$f_{\rm sw}\le f_{\max}(\varepsilon_t)=\frac{n_{\rm tot}\,e\,J_{\max}(E_{\rm thermo}/\varepsilon_t-E_{\rm cell})}{C_{\rm dl}(\Delta E)^2}.$$
  Galvanic/燃料电池模式另给净输出功率截止 $f_{\rm sw}\le n_{\rm tot}eJ_{\max}(E_{\rm thermo}-\bar\eta)/[C_{\rm dl}(\Delta E)^2]$。该截止是在明确理想阶跃模型下的必要条件，对平滑波形/能量回馈电路是保守设计参考。

---

## 2. 核心定理与 Lean 4.36 形式化（第 9 节 Table 3–4 摘要）

环境：`leanprover/lean4:v4.36.0`、`chemlib v0.20.0`、`mathlib v4.36.0`；当前共 6 个模块、2,934 行（其中新增 `SlowModulation.lean` 173 行、`Statement.lean` 175 行并含 77 条 alias）；**0 `sorry`、0 `native_decide`**；公理审计 `nonstandard=0`、`unsafe=0`、`axioms=0`，全部定理仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。锁定的 `ElectrocatalysisGlobalLimits` 模块只读导入、未修改。

| 结论 | 精确 Lean 声明 | 模块:行号 | 信任边界 |
|---|---|---|---|
| 引理 L（符号传播） | `sign_propagation_lemma` | `EnvelopeNoGo.lean:34` | 条件：$K^\pm>0$、$\sum\delta=0$、逐边流 $\ge0$ |
| 定理 U（占据形式） | `universal_dynamic_envelope_bound` | `EnvelopeNoGo.lean:64` | 条件：`PeriodicOccupation`；不假设 ODE 周期解存在 |
| 定理 U（轨道形式） | `finitePeriodOrbit_envelope_bound` | `EnvelopeNoGo.lean:103` | 对 `FinitePeriodOrbit` 无条件成立 |
| 推论 1（纯电势 No-Go） | `pure_potential_pulsing_nogo_general_n`（单位电子特例 `pure_potential_pulsing_nogo`） | `EnvelopeNoGo.lean:886`, `:200` | $n_i\ge0$、$\sum_i n_i>0$、$0\le\alpha_i\le1$、$\eta_{\max}>0$（`:200` 处为 $n_i=1$） |
| 推论 1（等 $\alpha$ 顶） | `pure_potential_pulsing_nogo_general_n_equal_alpha`（单位电子特例 `pure_potential_pulsing_nogo_equal_alpha`） | `EnvelopeNoGo.lean:1144`, `:220` | 加 $n_i\ge0$、$\sum_i n_i>0$、$\alpha_i\equiv\alpha\in[0,1]$；调用 `sabatier_global_ceiling_general_n`（`:220` 处 $n_i=1$、$0<\alpha<1$，调用锁定 `thm1a_sabatier_global_ceiling`） |
| 推论 1（异质调和顶） | `pure_potential_pulsing_nogo_general_n_het`（单位电子特例 `pure_potential_pulsing_nogo_het`） | `EnvelopeNoGo.lean:1426`, `:234` | $m\ge2$、$n_i\ge0$、$\sum_i n_i>0$、$0<\alpha_i<1$；调用 `sabatier_het_global_ceiling_general_n`（`:234` 处 $n_i=1$，调用锁定 `thm1a_het_global_ceiling`） |
| 连续周期轨道结构 | `ContinuousPeriodicOrbit` | `Defs.lean:109` | 条件式闭合 $C^1$ 轨道：$\theta(T)=\theta(0)$、单纯形、循环律与边通量可积；不假设 ODE 周期解存在 |
| 连续周期轨道平均通量 | `ContinuousPeriodicOrbit.avgFlux_sub_adjacent` | `EnvelopeNoGo.lean:703` | 相邻边平均通量相等（对闭合可积轨道） |
| 连续轨道到占据测度 | `ContinuousPeriodicOrbit.toPeriodicOccupation` | `EnvelopeNoGo.lean:825` | 构造 `PeriodicOccupation` |
| 连续包络定理 | `continuousPeriodicOrbit_envelope_bound` | `EnvelopeNoGo.lean:837` | 闭合 $C^1$ 轨道；$K^\pm>0$；$\eta$ 仅需有界 |
| 连续纯电势 No-Go | `continuous_pure_potential_pulsing_nogo` | `EnvelopeNoGo.lean:901` | $n_i\ge0$、$\sum n_i>0$、$0\le\alpha_i\le1$、$\eta(t)\in[\eta_{\min},\eta_{\max}]$；闭合 $C^1$ 轨道 |
| 一般 $n$ 纯电势 No-Go | `pure_potential_pulsing_nogo_general_n` | `EnvelopeNoGo.lean:886` | $n_i\ge0$、$\sum n_i>0$、$0\le\alpha_i\le1$、$\eta_{\max}>0$；占据测度 |
| 一般 $n$ Sabatier 顶 | `sabatierCeilingGen` / `sabatier_global_ceiling_general_n` | `EnvelopeNoGo.lean:947` / `:1130` | $n_i\ge0$、等 $\alpha$；$n_i=1$ 退化见 `sabatierCeilingGen_of_n_eq_one` `:951` |
| 一般 $n$ 异质调和顶 | `hetCeilingGen` / `sabatier_het_global_ceiling_general_n` | `EnvelopeNoGo.lean:1371` / `:1405` | $m\ge2$、$n_i\ge0$、$0<\alpha_i<1$；$n_i=1$ 退化见 `hetCeilingGen_of_n_eq_one` `:1439` |
| 推论 2（结合能包络） | `bindingEnergy_envelope_bound` | `EnvelopeNoGo.lean:296` | $0\le\alpha_i\le1$、$n_i\ge0$、$\Delta G_i\ge\Delta G_i^{\min}$ |
| 推论 2（轨道形式） | `dauenhauer_binding_energy_envelope_bound` | `EnvelopeNoGo.lean:317` | 对 `BindingEnergyPulse` 无条件成立 |
| 推论 2（两步 LSR 闭式） | `dauenhauer_two_step_lsr_closed_form` | `EnvelopeNoGo.lean:431` | $m=2$、等 $\alpha,\nu,E_a$、$x\in[x_{\min},x_{\max}]$ |
| 推论 2（两步包络） | `dauenhauer_two_step_lsr_envelope_bound` | `EnvelopeNoGo.lean:548` | 上界为 $u_{\rm eff}=u+\beta A_x$ 处静态顶 |
| 推论 2（最大放大） | `dauenhauer_two_step_lsr_amplification` | `EnvelopeNoGo.lean:617` | 比值上界 $g(u+\beta A_x)/g(u)$ |
| 推论 2（静态可实现） | `static_realizable_nogo` | `EnvelopeNoGo.lean:680` | 若 $\Delta G_i^{\min}=G^*_{i+1}-G^*_i$ |
| LSR 混合符号 | `lsr_mixed_sign_of_ne_zero` | `EnvelopeNoGo.lean:659` | 非恒定一维 LSR $\Rightarrow\exists i,j:\lambda_i<0<\lambda_j$ |
| A3 速率单调性 | `unicyclicNetFlux_strictMono_kFwd` / `unicyclicNetFlux_strictAnti_kRev` | `MonotonicityAndLimits.lean:160` / `:173` | 对每个正/逆向速率严格单调；$m=1$ 检查见 `:185` |
| A1 慢脉冲 No-Go | `slow_pulse_sabatier_nogo` / `_le_etaMax` / `_ceiling` | `MonotonicityAndLimits.lean:235` / `:243` / `:256` | 有限相位占空比加权平均 |
| A2 快极限上界 | `fast_limit_sabatier_ceiling` | `MonotonicityAndLimits.lean:451` | $n_i=1$、$0<\alpha<1$、$\eta_k>0$ |
| A2 等号条件 | `fast_limit_eq_iff` | `MonotonicityAndLimits.lean:472` | $m\ge2$；当且仅当 $G^0$ 全相等且 $\nu_i e^{-\beta E_{a,i}}$ 全相等 |
| A2 凸性阈值 | `fast_limit_convexity_threshold` | `MonotonicityAndLimits.lean:661` | $u_c=2\ln[(1-\alpha)/\alpha]$，凸/凹区间 |
| A2 Jensen 增益/亏损 | `sabatierG_jensen_gain` / `_gain_strict` / `_loss` | `MonotonicityAndLimits.lean:697` / `:708` / `:722` | 有限相位权重 |
| C1 慢脉冲 FE No-Go | `slow_pulse_co2rr_fe_nogo` / `_bv` | `SelectivityAndCapacitive.lean:44` / `:62` | $D$ 加权平均 $\le\max_k\mathrm{FE}_{\rm ss}(\eta_k)$ |
| D2 效率范围 | `electrolyzerEfficiency_mem_Ioo` | `SelectivityAndCapacitive.lean:81` | 正参数、$E_{\rm thermo}\le E_{\rm cell}$ |
| D2 效率截止 | `electrolyzer_efficiency_freq_cutoff` | `SelectivityAndCapacitive.lean:103` | $J\le J_{\max}$、$\varepsilon_t>0$、$E_{\rm thermo}/\varepsilon_t-E_{\rm cell}>0$ |
| D2b galvanic 截止 | `galvanic_net_power_freq_cutoff` | `SelectivityAndCapacitive.lean:154` | $E_{\rm thermo}>\bar\eta$、$P_{\rm out}\ge0$ |

**连续时间 ODE 的信任边界**：Lean 通过条件式 `ContinuousPeriodicOrbit` 结构形式化连续时间周期积分桥接：仅要求轨道在一个周期 $T>0$ 后闭合（$\theta(T)=\theta(0)$）、停留于单纯形、满足循环律 $\dot\theta_i=J_{i-1}-J_i$、$\theta$ 与边通量可积，由此推出 `toPeriodicOccupation`、`continuousPeriodicOrbit_envelope_bound` 与 `continuous_pure_potential_pulsing_nogo`（对任意非负 $n_i\ge0$ 与任意有界波形 $\eta(t)\in[\eta_{\min},\eta_{\max}]$，波形无需连续性/周期性）。Lean 不形式化一般非自治 ODE 的周期解存在性/唯一性或 Floquet 理论（不假设 ODE 解存在）；离散有限相位周期轨道（`FinitePeriodOrbit`、`BindingEnergyPulse`）为无条件定理。显式 Sabatier 与异质调和天花板已在任意非负步电子数 $n_i\ge0$（含 $n_i=0$ 纯化学步与 $n_i\ge2$ 多电子步）下证毕，并在 $n_i=1$ 时精确退化回原单位电子结论。

---

**慢调制连续极限（Lean 4.36.0）**：`SlowModulation.lean` 在 `BindingEnergyWaveform`、闭合的 `ContinuousPeriodicOrbit` 族，其周期无界（$T_n\to\infty$），且正、逆速率在归一化相位 $T_ns$ 精确匹配同一波形，并假设准静态占据几乎处处收敛，调用 Mathlib 控制收敛定理严格证明 $\lim\bar J_{i,T}=\int_0^1 J_{\rm ss}(\Delta G(s))\,ds\le\max J_{\rm ss}$。该结论仍为条件式，不假设周期 ODE 解的存在唯一性。

## 3. 实验与计算图谱结论

### 5D CO₂RR/HER 周期打靶（图 3）

- 网格：25 个频率（$10^{-3}$–$10^3$ Hz）× 17 个占空比 $\delta\in[0.1,0.9]$；固定窗口 $\eta_1=0.1225$ V、$\eta_2=0.2708$ V。
- 静态窗口最大 FE：$0.6091$（$\eta=0.16477$ V）；快极限（$\delta=0.5$）$0.7712$；慢极限（$\delta=0.5$）$0.2815$。
- 网格最优点：$\mathrm{FE}=0.8455$，$\delta=0.80$，$f_{\rm sw}=1000$ Hz，为静态窗口最大值的 **$1.388\times$**。
- 该占空比下 $\mathrm{FE}_{\rm best}/\mathrm{FE}_{\rm fast}=0.999974$，**不超越快极限**；随频率增加单调趋近快极限。
- 扩展电势窗口扫描（$\eta_1=0.08$ V、$\eta_2=0.32$ V）最高 $\mathrm{FE}=0.9187$，为静态窗口最大值的 **$1.5085\times$**（即约 $1.51\times$），同样趋近快极限（$0.99998$）。
- 数值验证：425 个网格点全部收敛，最大周期残差 $9.18\times10^{-12}$；最优点 BDF/Radau 与 LSODA 差异分别为 $1.7\times10^{-12}$、$1.4\times10^{-15}$，周期残差 $5.3\times10^{-13}$、$5.6\times10^{-14}$；慢极限验证误差 $1.9\times10^{-5}$，快极限 $9.7\times10^{-10}$。

### D1–D8 公开实验体系图谱（图 2 与 Table 2）

- 判定统计：4 个体系超过静态混合界（D1、D4、D7、D8），1 个混合（D2，强 CH₄ 增益超出静态；该比较针对静态混合基线，D2 在 $E_{\rm an}=1.2$ V 含阳极氧化相，按 C1 后前提不属 C1 选择性 No-Go 的适用实例），1 个公开基线不足（D3），1 个属传质/重构机制（D5），1 个属非法拉第动态促进（D6）。
- D2 截止频率可定量计算的体系：D1、D2、D7（$\varepsilon_t=0.5$，标称 $C_{\rm dl}=20\ \mu\mathrm{F\,cm^{-2}}$，灵敏度带 $10$–$40\ \mu\mathrm{F\,cm^{-2}}$）：
  - **D1**（Pt 甲酸氧化，100 Hz，$\Delta E=0.8$ V）：$f_{\max}=0$ Hz（括号 $-0.0020$ V），$\varepsilon_t=0.5$ 不可行；$\varepsilon_t=0.3$ 时 $f_{\max}=131.85$ Hz（带 [65.92, 263.69] Hz）。
  - **D2**（Cu CO₂RR，0.5 Hz，$\Delta E=1.6$ V 为报道摆幅，模型 $E_{\rm cell}=1.6$ V 为假设）：$f_{\max}=26.29$ Hz（带 [13.14, 52.57] Hz），0.5 Hz 远低于截止，**双电层电容不是该实验的限制因素**。
  - **D7**（Ir 氧化物 OER，频率待 SI）：$f_{\max}=119.20$ Hz（带 [59.60, 238.40] Hz），实验频率待 SI 确认。
- 其他体系：D5（Ag/Cu，0.05 Hz，$\Delta E=1.8/1.7$ V）、D6（Pd/C 非法拉第，0.1 Hz，$\Delta E=0.8$ V）、D8（Huang 2023：0.222 Hz，$\Delta E=0.7$ V）的每活性位电容功率约 $10^{-21}$–$10^{-22}$ W；D3/D4/D8 的缺失公开参数逐项标为 `null`/pending，**未虚构任何数值**。所有假设参数（D1 的 $E_{\rm cell}=0.4$ V、D2 的 $E_{\rm thermo}=1.15$ V 与 $J_{\max}=1$ s⁻¹、D7 的 $E_{\rm cell}=1.53$ V/$\Delta E=0.5$ V/$J_{\max}=1$ s⁻¹ 等）在正文与图表中均显式标注为 assumed/illustrative。

---

## 4. 图表说明

- **图 1**（`fig1_envelope_vs_resonance.pdf`）：(a) 两步等 $\alpha$ LSR 结合能调制：静态顶 $0.5211$、慢极限 $0.4621$、快极限 $0.5876$、定理 U 包络 $1.1752$（$u_{\rm eff}=2.00$）、最大放大倍数 $g(2)/g(1)=2.255$；(b) 三步异质结合能共振：静态顶 $0.1220$、内点峰 $0.1311$（$T=0.8558$，比静态高 $7.5\%$）、包络 $0.3350$；(c) 纯电势脉冲推论 1 No-Go：慢 $0.3047$、快 $0.3056$、内点峰 $0.3154$（$T=1.149$，比更大极限高 $3.19\%$），远低于 No-Go 顶 $p.\mathrm{flux}\,\eta_{\max}=0.6595$。
- **图 2**（`fig2_d2_capacitive_atlas.pdf`）：(a) D2 电解池效率截止边界在 $(\Delta E,f)$ 平面的分布（D1 型 $\varepsilon_t=0.3$、D2 型 $\varepsilon_t=0.5/0.7$、D7 示意 $\varepsilon_t=0.5$），叠加 D1/D2/D5/D6/D8 实验工作点与 $C_{\rm dl}=10$–$40\ \mu\mathrm{F\,cm^{-2}}$ 阴影带；(b) 实验 $\Delta E$ 下 $f_{\max}(\varepsilon_t)$ 对 $C_{\rm dl}$ 的灵敏度（标称 $20\ \mu\mathrm{F\,cm^{-2}}$ 虚线）。
- **图 3**（`fig3_co2rr_her_selectivity_map.pdf`）：五物种 CO₂RR/HER 周期打靶：(a) 绝对 FE 热图；(b) 相对静态窗口最优点的动态增益热图，最优点 $\mathrm{FE}=0.8455$（$\delta=0.80$，$10^3$ Hz，$1.388\times$），$\mathrm{FE}_{\rm best}/\mathrm{FE}_{\rm fast}=0.99997$，未超过快极限。

---

## 5. 页码导读（27 页 `main.pdf`）

| 内容 | 页码 |
|---|---|
| 摘要 / 引言 / 模型与记号 | p. 1 / p. 3 / p. 5 |
| 定理 U / 推论 1（纯电势 No-Go）/ 推论 2（结合能调制） | p. 7 / p. 8 / p. 9 |
| 平均极限 A1–A3 / 选择性 C1 / 定理 D2 与表 1 | p. 11 / p. 13 / p. 14–15 |
| 图 1 / 图 2 / 表 2 / 图 3 | p. 16 / p. 17 / p. 17 / p. 18 |
| 讨论 / 结论 / 形式化验证与声明对照（表 3–4） | p. 18 / p. 20 / p. 20（表 3–4 为 pp. 22–23） |

## 6. 编译与引用质量

- 在 `paper/` 目录使用 `tectonic main.tex`（基于 `formalchem-paper.sty` 样式包）编译，生成 `main.pdf`（27 页，A4）。
- 编译统计：**0 Error**、**0 Undefined references/citations**、**0 hyperref PDF string warning**、**0 严重 Overfull `\hbox`**（无 $>5\mathrm{pt}$ 溢出）、0 缺失字符；仅有若干轻微 Underfull `\hbox` 提示（不影响排版）。
- `references.bib`：共 **54 条**文献（均经 Crossref/arXiv 元数据核对），正文 `\cite` 覆盖率 **100%**（0 条未引用、0 条缺失）。

---

## 7. 归档状态与复现说明

- Lean 4.36 模块（[`lean/Conjectures/DynamicElectrocatalysis/`](../../lean/Conjectures/DynamicElectrocatalysis/)，当前 6 模块、2,934 行；`nonstandard=0`）与开源工具（[`studies/dynamic-electrocatalysis/tools/dynamic_electrocatalysis/`](tools/dynamic_electrocatalysis/)，8 文件）位于公开仓库 [`github.com/FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research)。
- 从仓库检出复现时，计算器与图谱脚本将输出写入用户指定的 `<outdir>`；`lake build Conjectures.DynamicElectrocatalysis.Statement` 可复核形式化声明。
- 数据缺口与保留假设（归档说明）：D7 实验频率/电位窗口需查原文 SI；D3/D4 的频率与电位窗口、D8 的槽压/TOF 需补公开 SI；D2 文献报道的 1.6 V 是单工作电极相对 RHE 的电位摆幅 $\Delta E$，模型槽压 $E_{\rm cell}=1.6$ V（数值等于 $\Delta E$）、$E_{\rm thermo}=1.15$ V 与 $J_{\max}=1$ s⁻¹ 目前为显式假设，如原文给出实测值应替换并重算；所有 $C_{\rm dl}$ 数值均按 10–40 $\mu\mathrm{F\,cm^{-2}}$ 灵敏度带报告。
