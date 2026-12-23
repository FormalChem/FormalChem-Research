# 非平衡多步电催化中的严格全局动力学–热力学极限

> **一句话核心结论**：任意理想 $m$ 步单环电催化机理的 Christiansen 分母本质上是关于过电位的 Gibbs 指数族；由此可证明三套全局极限——单位电子步（$n_i=1$）下任意步数与线性标度律下的绝对活性上限（非均质调和界另需 $m\ge2$、$\alpha_i\in(0,1)$）、任意实电子数下单环路 Tafel 斜率单调递增的负方差禁行定理，以及七步双分子 $\mathrm{CO_2RR}(\mathrm{C_1}/\mathrm{C_2})/\mathrm{HER}$ 网络的紧致竞争数选择性上限与非线性弹性压缩律，全部 51 条顶层定理声明均在 Lean 4.36.0 中通过内核验证。

- **英文原题**：*Strict Global Kinetic–Thermodynamic Limits in Nonequilibrium Multi-Step Electrocatalysis*（FormalChem Collaboration, Preprint, 19 pp.）
- **论文正文**：[`main.pdf`](paper/main.pdf)（源码入口 [`main.tex`](paper/main.tex)）
- **Lean 4 形式化源码**：[`lean/Conjectures/ElectrocatalysisGlobalLimits/`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/)（顶层审计入口 [`Statement.lean`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/Statement.lean)）

---

## 一、背景与三道理论障碍

电催化反应速率同时受两类信息支配：**平衡热力学**决定了催化剂表面能储存多少中间体自由能，而**非平衡动力学**决定了在有限驱动力（过电位 $\eta$）下表面循环能运转多快。长期以来，两者被割裂在两套互不相通的语言中，给析氧反应（OER）和二氧化碳电还原（$\mathrm{CO_2RR}$）留下了三道顽固的理论障碍：

1. **氧化物 OER 的线性标度高墙与单项截断误差**。在经典的四步氧化物 OER 机理（$*\to {}^{*}\mathrm{OH}\to {}^{*}\mathrm{O}\to {}^{*}\mathrm{OOH}\to *$）中，DFT 计算揭示了近乎普适的吸附能线性标度关系 $\Delta G_{*\mathrm{OOH}}-\Delta G_{*\mathrm{OH}}\approx 3.20\ \mathrm{eV}$。扣除平衡电位 $U_{\rm eq}=1.23\ \mathrm{V}$（vs. RHE）下两步质子–电子转移的理想可逆功 $2eU_{\rm eq}=2.46\ \mathrm{eV}$，仍剩余不可消除的超额跨度 $\delta = 0.74\ \mathrm{eV}$，即经典热力学壁垒 $\eta_{\rm TD}=\delta/(2e)=0.37\ \mathrm{V}$。但这只是平衡态（$\eta=0$）的陈述：在 $\eta=0.8\ \mathrm{V}$ 等真实工作过电位下，这道热力学壁垒会造成多大的**动力学电流折损**？此外，微动力学稳态电流由包含 $m^2$ 项的 Christiansen 分母控制，学界常用最大单项截断（如能跨模型启发式）来近似它——这种近似在最关键的标度律构型上究竟会产生多大系统性误差？
2. **Tafel 斜率弯曲的机理归因争议**。在氧化物 OER 实验中，高过电位下经常观察到 Tafel 斜率 $b(\eta)$ 向下弯曲（变小），研究者常将其解释为晶格氧参与机制（LOM）开启的信号。但逻辑上需要一个严格的边界判断：单凭一条理想单环吸附物演化路径（无论多少步、如何分配每步电子数与能垒），到底有没有可能通过参数调优“凑”出随过电位递减的 Tafel 斜率？
3. **铜催化 $\mathrm{CO_2}$ 还原的非线性选择性瓶颈**。铜电极上向 $\mathrm{C_2}$ 产物（如乙烯）转化的关键步骤涉及两个吸附 ${}^{*}\mathrm{CO}$ 的质子耦合二聚。由于速率与 ${}^{*}\mathrm{CO}$ 覆盖率呈二次关系，体系脱离了线性 Markov 跳变过程的响应框架：如何给出不依赖参数拟合的 $\mathrm{C_2}/\mathrm{C_1}$ 分支比绝对上限，以及覆盖率竞争对电位敏感度的定量调制规律？

本文证明，热力学标度律与非平衡微动力学之间的落差并非难以估算的经验因子，而是可以直接写成精确闭式定理的数学结构。

---

## 二、核心结论速览

将 Butler–Volmer 速率代入任意 $m$ 步单环稳态解（定理 C1–C2），可将 Christiansen 分母写作关于无量纲过电位 $u=f\eta$（其中 $f=F/(RT)$）的指数和：

$$
J(\eta) \;=\; \frac{1 - e^{-n_e f\eta}}{\displaystyle\sum_{i=0}^{m-1}\sum_{j=0}^{m-1}\exp\!\big(L_0(i,j) - X(i,j)\,f\eta\big)},
\qquad
\frac{1}{f}\frac{\mathrm{d}\widetilde\alpha_{\rm app}}{\mathrm{d}\eta} \;=\; -V(\eta) \;\le\; 0 .
$$

这里 $X(i,j)=N(j\to i)+\alpha_i n_i$ 是路径 $j\to i$ 的有效电化学长度，$V(\eta)$ 是 $X(i,j)$ 在归一化 Christiansen 权重 $w_{ij}=\mathcal{T}_{ij}/\mathcal{Z}$ 下的 Gibbs 方差。整篇论文的三大定理族均由此生长出来（与 19 页 `main.pdf` 一一对应）：

| 模块与定理 | 核心数学结论 | 物理化学含义与关键定量常数 |
|---|---|---|
| **基础框架**<br>引理 C0、定理 C1–C3 | 稳态存在唯一性；$\mathcal{Z}(\eta)$ 的指数族表示；$m=4$ 时与 16 项 OER 基准严格恒等 | 分子 $1-e^{-n_e f\eta}$ 仅含 Nernst 驱动力，全部机理信息封装于 $m^2$ 项配分函数 $\mathcal{Z}$ |
| **定理族 1：Sabatier 与线性标度极限**<br>定理 1A、1A-het、1B（单位电子步 $n_i=1$；非均质界需 $m\ge2,\ \alpha_i\in(0,1)$） | 均质 $\alpha$ 下全局上限 $J\le\frac{\bar\nu_G}{m}e^{-\beta\bar E_a}e^{\alpha u}(1-e^{-u})$（$m\ge2$ 等号当且仅当所有 $G_i^0$ 及 $\nu_ie^{-\beta E_{a,i}}$ 简并）；非均质 $\alpha_i\in(0,1)$ 退化为双对角调和上限；四步 OER 标度约束下双区上限在 $u_\times=\frac{D}{2}-\frac{\ln(2c(\alpha))}{\alpha}$ 相交 | $\eta_\times=\eta_{\rm TD}\iff\alpha=\tfrac12$；在 $\delta=0.74\ \mathrm{eV}$、$298.15\ \mathrm{K}$ 时，$\alpha=\tfrac12$ 统一上限在所有过电位下均低于无约束上限，高过电位比值饱和于 $2e^{-\beta\delta/4}\approx 1/670.07$；中心标度族中单项截断在所有 $\eta>0$ 下高估电流 $>2$ 倍（$\ell=2u$ 处峰值 $3.99993$） |
| **定理族 2：Tafel 曲率禁行与并联逃逸**<br>定理 2A、2B、2C | 全局包络 $\alpha_{\min}\le\widetilde\alpha_{\rm app}\le m-1+\alpha_{\max}$（$n_i\equiv 1$ 时）；精确负方差恒等式 $\frac1f\widetilde\alpha_{\rm app}'=-V$ 与无分支二分法 $V=0\iff m=1$；严格对数凹性 $\frac{1}{f^2}(\ln J)''=-V-\frac{n_e^2 e^{n_e f\eta}}{(e^{n_e f\eta}-1)^2}<0$；双通道并联恒等式 $\frac{1}{f^2}(\ln(J_1+J_2))''=p_1c_1+p_2c_2+p_1p_2(a_1-a_2)^2$ | 只要 $\alpha_{\rm app}>0$（当 $n_i,\alpha_i\ge0$ 时对整个 $(0,\infty)$ 全局成立），任意理想单环 Langmuir 机理的 Tafel 斜率必严格递增，绝不可能向下弯曲；双热中性环路解析见证在 $\eta_0=\ln 64$ 处达到正曲率 $+\frac{1}{16}-\frac{64}{63^2}\approx +0.046375$ |
| **定理族 3：双分子 $\mathrm{CO_2RR}$ 选择性**<br>定理 3A、3B、3C | 七步 $\mathrm{CO_2RR}(\mathrm{C_1}/\mathrm{C_2})/\mathrm{HER}$ 网络正稳态唯一；竞争数 $\chi=\frac{k_2 k_A^+}{k_1^2(1+r_H)}$ 控制紧致上限 $R=\frac{J_{\mathrm{C_2}}}{J_{\mathrm{C_1}}}<\frac{2\chi}{1+\sqrt{1+8\chi}}$ 且在正速率下 $\varepsilon$-可达；弹性压缩恒等式 $\frac1f(\ln c^\star)'=-\frac{(1-\gamma_{\rm nl})q_1'+\gamma_{\rm nl}q_2'}{1+\gamma_{\rm nl}}$ | 碳选择性满足 $S_{\mathrm{C_2}}<1-\frac{2}{1+\sqrt{1+8\chi}}$（且严格大于同条件下的 $\mathrm{FE}_{\mathrm{C_2}}$）；高 $\chi$ 区上限呈 $\sqrt{\chi/2}$ 亚线性增长；二聚权重 $\gamma_{\rm nl}=Q_2(c^\star)^2\in(0,1)$ 将共同电位敏感度压缩为 $(1+\gamma_{\rm nl})^{-1}\in(\tfrac12,1)$ |

---

## 三、证明主线：三个关键动力学机制

整套理论并不依赖繁复的数值拟合，而是抓住三个简洁的代数与统计物理结构：

```mermaid
flowchart TD
    A["多步电催化微动力学方程"] --> B["单环路 m 步网络 (定理 C1-C2)"]
    A --> C["七步双分子 CO2RR/HER 网络 (定理 3A)"]

    B --> D["Christiansen 分母 Z(eta) = 指数族配分函数"]
    D --> E["按路径长度 d 分组 + Jensen / 调和权重消元"]
    E --> F["Sabatier 全局上限与 1/670 标度律折损 (定理 1A, 1A-het, 1B)"]

    D --> G["负对数配分函数二阶导数 = 负方差 -V(eta)"]
    G --> H["单环严格对数凹性与 Tafel 禁行定理 (定理 2A-2B)"]
    H --> I["双通道并联方差竞争项 p1*p2*(a1-a2)^2 > 0 (定理 2C)"]

    C --> J["位点守恒二次方程 Q2*c^2 + Q1*c = 1"]
    J --> K["剥离正松弛项 -> R + 2*R^2 < chi (定理 3B)"]
    J --> L["隐函数对数微分 -> (1 + gamma_nl)^(-1) 弹性压缩 (定理 3C)"]
```

### 1. 路径长度分组与“零自由度”消元（Suite 1）
本节均在单位电子步 $n_i=1$ 下进行（Suite 2 的 Tafel 代数结论保留任意实 $n_i$；非均质调和界另需 $m\ge2$、$\alpha_i\in(0,1)$）。在均质传递系数 $\alpha$ 下，将 $m^2$ 项分母按循环步距 $d=d(j,i)$ 分成 $m$ 条对角线。由于循环闭合条件 $\sum_i\Delta G_i^0=0$，每条对角线上所有中间体自由能 $G_i^0$ 在求算术平均时**精确抵消**；再对每条对角线施加带严格等号条件的指数加权 Jensen 不等式（引理 C0），立刻得到不依赖任何中间体能量的全局 Sabatier 上限——并明确给出了“破除标度律”的物理边界：改变吸附能只能把催化剂推向简并最优点，无法抬高由 $(\bar\nu_G,\bar E_a,\alpha)$ 决定的天花板。当 $\alpha_i$ 异质时，改用倒数权重 $p_i^{(0)}\propto 1/\alpha_i$ 构造位移指数，同样在 $d=0$ 与 $d=m-1$ 两条不相交对角线上消去所有 $G_i^0$，自然导出调和平均 $\bar\alpha_H$——就像串联电阻由电导的调和平均决定一样。

在四步 OER 施加 $G_3^0-G_1^0=\delta$ 后，仅剩一个自由描述符 $x=\beta(G_2^0-G_1^0)$。选取分母中的三项 $\{\mathcal{T}_{1,1},\mathcal{T}_{2,1},\mathcal{T}_{2,2}\}$ 做加权几何平均，就能将 $x$ 精确消去，分别得到高、低过电位两段上限及其在 $\alpha=\tfrac12$ 处的统一闭式上限；而在中心标度族中，精确恒等式 $\mathcal{T}_{1,1}+\mathcal{T}_{2,1}=\mathcal{T}_{2,2}=B$ 使得仅靠这三项便贡献了 $2B$，从而在 $\ell\le 2u$ 与 $\ell>2u$ 两个区间内严格压制单项截断，保证 $\mathcal{Z}/M>2$ 恒成立。

### 2. 负对数配分函数二阶导数即负方差与并联竞争逃逸（Suite 2）
从统计力学视角看，$\mathcal{Z}(\eta)=\sum_{i,j}\exp(L_0(i,j)-X(i,j)f\eta)$ 就是以 $u=f\eta$ 为逆温度、以电化学长度 $X(i,j)$ 为“能量”的有限配分函数。因此 $-\ln\mathcal{Z}$ 对 $f\eta$ 的一阶导数给出均值 $\widetilde\alpha_{\rm app}=\langle X\rangle$，而 $\widetilde\alpha_{\rm app}$ 对 $f\eta$ 的导数（即 $-\ln\mathcal{Z}$ 的二阶导数）精确等于**负方差** $-V(\eta)\le 0$（等价地，$\ln\mathcal{Z}$ 的二阶导数为 $+V(\eta)\ge 0$，正如正则系综比热恒非负一样）。更妙的是，只要步数 $m\ge 2$ 且总电子数 $n_e>0$，必存在某个 $n_k\ne 0$，令 $i=k+1\ne k$ 即可直接构造 $X(i,k)-X(i,i)=n_k\ne 0$，无需任何电子数符号假设便证明 $V(\eta)>0\iff m\ge 2$。叠加 Nernst 逆反应极点的严格负二阶导数，单环体系的对数电流必然严格凹。

要打破这一负方差约束，就必须脱离单配分函数结构。当两个独立位点群体并联输出总电流 $I=J_1+J_2$ 时，总对数电流的二阶导数多出一个非负的**通道间方差竞争项** $p_1p_2(a_1-a_2)^2$——在两条通道电流相当的过渡区，快通道权重上升产生正的通道间方差项，从而压过单通道的负曲率，使表观斜率变陡（Tafel 斜率变小）。

### 3. 松弛项剥离与二次覆盖率守恒（Suite 3）
在七步双分子 $\mathrm{CO_2RR}/\mathrm{HER}$ 网络中，消元将五种表面物种归结为关于 ${}^{*}\mathrm{CO}$ 覆盖率 $c^\star$ 的二次位点守恒方程 $Q_2(c^\star)^2+Q_1c^\star=1$。将该恒等式按 $(k_1,k_2)$ 重组，可精确拆分为 $\chi^{-1}(R+2R^2)+\mathrm{slack}=1$：由于解吸、空位与下游中间体组成的松弛项 $\mathrm{slack}$ 严格为正，立刻得到 $R+2R^2<\chi$ 及平方根上限；进一步令 $k_1=k_{1d}=M$、$k_2=k_{2d}=\chi_0 M^2$（$M\to\infty$），松弛项趋于零而所有速率保持严格为正，证明该上限在物理允许域内紧致可达。

对 $Q_2(c^\star)^2+Q_1c^\star=1$ 两边取电位对数微分时，二次项的导数系数产生额外因子 $2$，使分母由 $1$ 变为 $Q_1c^\star+2Q_2(c^\star)^2=1+\gamma_{\rm nl}$。这相当于一种**自缓冲负反馈**：当二聚占据主导（$\gamma_{\rm nl}\to 1$）时，表面每生成一个 ${}^{*}\mathrm{OCCOH}$ 会同步消耗两个 ${}^{*}\mathrm{CO}$，从而把 ${}^{*}\mathrm{CO}$ 覆盖率对外部电位的弹性响应精确减半。

---

## 四、Lean 4 形式化与信任边界

本工作在 **Lean 4.36.0 + Mathlib** 中构建了与论文结构严格一一对应的形式化库，共包含 **51 条顶层定理声明**，由 [`Statement.lean`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/Statement.lean) 统一导出（本归档仓库通过 [`scripts/check_statement_hashes.py`](../../scripts/check_statement_hashes.py) 锁定声明摘要；并以 [`scripts/verify_axioms.sh`](../../scripts/verify_axioms.sh) 执行公理审计）：

- **模块分布**：`Core`（5 条）、`CompatOER`（3 条）、`SabatierLSR`（18 条）、`TafelNoGo`（16 条）、`NonlinearCO2RR`（9 条），总计 $5+3+18+16+9=51$ 条。
- **公理与编译洁净度**：全程开启 `-DwarningAsError=true`，零 `sorry`、零 `admitAx`、零自定义公理，全部声明仅依赖 Lean 标准三条公理（`propext`、`Classical.choice`、`Quot.sound`）。所有定量不等式均在连续实参数空间上全称量化，不含拟合常数，并在需要处将 $n_i\ge 0$、$\alpha_i\in[0,1]$ 等物理前提显式写入定理类型签名（如定理 2A(iii)、3B、3C）。

### 清晰的信任边界（什么已被内核证明，什么在内核之外）

1. **双环路并联逃逸的解析见证边界**：在定理 2C(ii) 中，两个热中性四步环路 $P_1(\alpha_1=\tfrac14,\nu_1=1)$ 与 $P_2(\alpha_2=\tfrac34,\nu_2=\tfrac18)$ 在单点 $\eta_0=\ln 64$ 处各自严格对数凹（曲率 $-64/63^2$），而并联总电流达到精确正曲率 $\frac{1}{16}-\frac{64}{63^2}>0$。该单点恒等式与正号在 `Statement.lean` 中确已作为第 42 号声明（`thm2c_parallel_two_cycle_positive_curvature_witness`）经 Lean 内核检验；但从科学边界看，它是一个针对**两个互不竞争位点的独立通道的存在性解析见证**，不代表特定真实催化剂必然实现该结构，也不适用于共享位点的多路径网络；同时，图 2(b) 中曲线的数值最大值 $+0.053$（$\eta\simeq 5.05$）为双精度数值结果，并非内核证明值。
2. **数值曲线与随机采样位于内核之外**：图 1–3 中的数值曲线、$2700$ 组（图 2a）与 $2200$ 组（图 3a）随机参数扫描、以及图 3(b) 的铜类示例火山参数均在 Lean 内核之外由认证闭式解用双精度计算得到（并通过线性求解、有限差分及 5 维 Newton–Raphson 独立交叉校验，残差 $\sim 10^{-16}$）。同样，将认证闭式解代入物理常数得到的十进制数值（如 $1/670.07$、$0.37\ \mathrm{V}$、$\beta=38.9217\ \mathrm{eV}^{-1}$、$D=28.802$、截断峰值 $3.99993$）属于核外数值评估；Lean 声明只包含精确表达式及其极限。
3. **物理模型假设边界**：三套定理均基于理想 Langmuir 热力学（单一活性位点、恒定 Butler–Volmer 传递系数、无侧向相互作用、不含双电层/局部 pH 与传质耗尽）；Tafel 禁行定理是**单向排除**（观测到斜率变小可否定所有理想单环模型，但无法单独证实 LOM，仍须结合 $^{18}\mathrm{O}$ 同位素标记）；$u_\times$ 是两条**理论上限**的交点而非实验 Tafel 拐点预测；定理 3B 约束的是碳选择性 $S_{\mathrm{C_2}}$，而非含 $\mathrm{HER}$ 分流与电子数加权（乙烯 $6e^-$/C 对甲烷 $8e^-$/C）的法拉第效率 $\mathrm{FE}_{\mathrm{C_2}}$。

---

## 五、科学意义、开放问题与快速导读路线

### 意义与开放问题
- **定量设计准则与代理模型正则化**：论文第 6 节将三套定理转化为可操作的筛选规则——例如用受限上限而非无约束 Sabatier 上限评估氧化物 OER；在 $\mathrm{CO_2RR}$ 中抑制 $\mathrm{C_1}$ 速率 $k_1$（因 $\chi\propto k_1^{-2}$）的对数杠杆是加速二聚 $k_2$ 的两倍；同时可将全局包络、对数凹性与选择性斜率包络作为凸投影硬约束嵌入机器学习电催化代理模型，并在运行昂贵的 DFT 计算之前用机检禁行定理预筛机理。
- **三个自然延伸方向**：(1) 将单点方差恒等式推广至空间耦合多活性位点，分解为“位点内方差 + 位点间协方差”；(2) 将竞争数上限推广至乙醇、乙酸等其他 $\mathrm{C_2}$ 产物；(3) 刻画偏离精确线性标度等式后的“破标度空间”几何，并纳入覆盖率依赖吸附能 $G_i^0(\theta)$ 与传质耦合效应。

### 快速导读路线（对应 19 页 `main.pdf`）

| 阅读目标 | 推荐章节与页码（`main.pdf`） | 关键图表 / 对应 Lean 模块 |
|---|---|---|
| 10 分钟把握物理动机与全局脉络 | 第 1 节（pp. 1–3）、第 7 节（p. 16） | — |
| 理解通用 $m$ 步指数族与 OER 基准兼容 | 第 2 节（pp. 3–4）：引理 C0、定理 C1–C3 | [`Core.lean`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/Core.lean)、[`CompatOER.lean`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/CompatOER.lean) |
| 精读 Sabatier 上限、1/670 折损与截断误差 | 第 3 节（pp. 5–8）：定理 1A、1A-het、1B；附录 A（p. 17） | 图 1（p. 8）；[`SabatierLSR.lean`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/SabatierLSR.lean) |
| 精读 Tafel 负方差禁行定理与并联逃逸 | 第 4 节（pp. 8–11）：定理 2A–2C | 图 2（p. 11）；[`TafelNoGo.lean`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/TafelNoGo.lean) |
| 精读七步 $\mathrm{CO_2RR}/\mathrm{HER}$ 竞争数与弹性压缩 | 第 5 节（pp. 10–14）：定理 3A–3C | 图 3（p. 14）；[`NonlinearCO2RR.lean`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/NonlinearCO2RR.lean) |
| 催化剂设计准则、代理模型约束与形式化审计 | 第 6 节（pp. 14–16）、附录 B–C（pp. 17–18） | 表 1（p. 15）、表 2（p. 17）、51 条声明索引（p. 18）；[`Statement.lean`](../../lean/Conjectures/ElectrocatalysisGlobalLimits/Statement.lean) |
