# 对一切核电荷的无条件显式渐近中性界：$N_c(Z) \le Z + 160\,Z^{6/7}$ 与 Lean 4 机器验证

**一句话核心结论：** 对非相对论、自旋 $\frac{1}{2}$、无穷重原子核的库仑原子体系，本文证明了对任意正整数核电荷 $Z \ge 1$ 一律成立无条件显式界 $N_c(Z) \le Z + 160\,Z^{6/7}$（等价地，凡 $N > Z + 160\,Z^{6/7}$ 均有 $E(N,Z)=E(N-1,Z)$ 且阈值及以下无非零 $L^2$ 本征函数）；完整证明已在 Lean 4.36.0 内核中核验，主定理签名仅含 `Z : ℕ` 与 `1 ≤ Z`，不携带任何解析前提，仅依赖三条标准内核公理。

- **英文原题：** *Unconditional Asymptotic Neutrality with an Explicit Excess: $N_c(Z)\le Z+160\,Z^{6/7}$ for Every Nuclear Charge, Machine-Checked in Lean 4*
- **论文 PDF：** [main.pdf](paper/main.pdf)（16 页；源文件 [main.tex](paper/main.tex)）
- **Lean 4 形式化目录：** [`lean/FormalChemResearch/UniversalIonization/`](../../lean/FormalChemResearch/UniversalIonization/)（入口 [`Main.lean`](../../lean/FormalChemResearch/UniversalIonization/Main.lean) 与 [`Audit.lean`](../../lean/FormalChemResearch/UniversalIonization/Audit.lean)；15 个 Stage 9 模块位于 [`Neutrality/`](../../lean/FormalChemResearch/UniversalIonization/Neutrality/)）

---

## 一、背景与问题难点

在 Hartree 原子单位下，核电荷为 $Z$ 的无穷重原子核与 $N$ 个自旋 $\frac{1}{2}$ 电子组成的非相对论库仑哈密顿量为

$$H_{N,Z} = \sum_{i=1}^{N}\left(-\frac{1}{2}\Delta_{x_i} - \frac{Z}{|x_i|}\right) + \sum_{1 \le i < j \le N}\frac{1}{|x_i - x_j|},$$

作用在 $L^2(\mathbb{R}^{3N};\mathbb{C}^{2^N})$ 的反对称费米子子空间上。记谱底 $E(N,Z)=\inf\sigma(H_{N,Z})$（约定 $E(0,Z)=0$），最大严格束缚电子数定义为

$$N_c(Z) = \sup\{N \ge 1 : E(N,Z) < E(N-1,Z)\}.$$

量子多体电离问题追问原子核最多能稳定束缚多少电子。历史上该问题经历了三条主要推进脉络：Lieb（1984）用初等线性权重证明了对一切 $Z$ 成立的 $N_c(Z) < 2Z + 1$，确立了正确的一次项量级；Lieb–Sigal–Simon–Thirring（1988）证明了渐近中性 $N_c(Z)/Z \to 1$（$Z \to \infty$）；Fefferman–Seco（1990）与 Seco–Sigal–Solovej（1990）借助微局域相空间分析将其推进到 $N_c(Z) \le Z + C Z^{5/7}$ 与 $Z + O(Z^{5/7})$，但其中的常数 $C$ 并非显式。在有限 $Z$ 方向，Nam（2012）给出了全 $Z$ 显式界 $N_c(Z) < 1.22\,Z + 3Z^{1/3}$，而面向任意 $Z$ 的“电离猜想”$N_c(Z) \le Z + 1$（或 $Z + O(1)$）至今仍是公开难题。

这一格局留下了一个长期空白：**能否在不依赖未形式化微局域分析、Thomas–Fermi 能量或相干态迹界的前提下，给出对所有正整数 $Z \ge 1$ 成立、首项系数严格为 $1$、次项指数显著低于既有形式化框架下限且常数完全显式、经定理证明器内核验证的渐近中性界？** 同一形式化项目此前基于均匀壳层涂抹模板得到的无条件界停在 $N_c(Z) \le Z + 180\,Z^{8/9}$；论文第 3.2 节证明，该均匀模板在最优参数下存在刚性下限 $8/9$，单靠调参无法继续压低指数。

---

## 二、核心结论速览

主定理（论文 Theorem 1.1）指出：对每个正整数 $Z \ge 1$，

$$N_c(Z) \le Z + 160\,Z^{6/7}.$$

等价地，对任意 $Z \ge 1$ 与满足 $N > Z + 160\,Z^{6/7}$ 的整数 $N$，有 $E(N,Z) = E(N-1,Z)$ 且 $H_{N,Z}$ 在能量 $\le E(N-1,Z)$ 处不存在非零 $L^2$ 本征函数。由此直接推出 $N_c(Z)/Z \to 1$，且对一切 $Z \ge 1$ 严格改进此前的 $Z + 180\,Z^{8/9}$（Lean 定理 `strict_gain` 核验了 $Z + 160\,Z^{6/7} < Z + \frac{16077}{100}Z^{6/7} < Z + 180\,Z^{8/9}$）。

| 来源 | 束缚电子数上界 | 性质与定位 |
|---|---|---|
| Lieb（1984） | $N_c(Z) < 2Z + 1$ | 全 $Z$ 成立，初等证明 |
| Lieb–Sigal–Simon–Thirring（1988） | $N_c(Z)/Z \to 1$ | 纯渐近中性 |
| Fefferman–Seco（1990） | $N_c(Z) \le Z + C\,Z^{5/7}$ | 渐近最优已知指数，$C$ 非显式，微局域分析 |
| Seco–Sigal–Solovej（1990） | $N_c(Z) \le Z + O(Z^{5/7})$ | 渐近界，常数非显式 |
| Nam（2012） | $N_c(Z) < 1.22\,Z + 3Z^{1/3}$ | 全 $Z$ 显式界，首项系数 $> 1$ |
| 同项目已形式化显式动能界 | $N < \frac{100000}{94807}Z + \frac{34}{5}Z^{1/3}$ | 全 $Z$ 显式界，有限 $Z$ 数值更紧 |
| 同项目已形式化均匀壳层涂抹界 | $N_c(Z) \le Z + 180\,Z^{8/9}$ | 全 $Z$ 显式、无条件、Lean 核验 |
| **本文（Theorem 1.1）** | **$N_c(Z) \le Z + 160\,Z^{6/7}$** | **全 $Z$ 显式、无条件、Lean 4.36.0 内核核验** |

关于适用区间须如实定位：第一，本文并未改进解析文献的 $5/7$ 指数；第二，在数值大小上，由于次项系数为 $160$ 且 $Z^{6/7}$ 增长缓慢，同项目已形式化的显式动能界 $N < \frac{100000}{94807}Z + \frac{34}{5}Z^{1/3}$ 在 $Z \approx 10^{24}$ 以下均严格更小（例如在 $Z = 10^6$ 时分别给出约 $1.06 \times 10^6$ 与 $2.3 \times 10^7$）。本文的价值在于首项系数精确为 $1$ 的无条件机器验证谱系中，突破均匀涂抹模板的 $8/9$ 下限并获得显式常数 $160$。

---

## 三、证明主线：单一标度与“只动超额电荷”机制

证明沿用既有谱库中的外部估计（Lemma 2.3，`State.exterior`），保持其中所有常数不变（包括径向偏差预算 $K = 8Z^{11/6}$ 与涂抹半径 $\delta = \frac{1}{4}Z^{-5/6}$），但引入单一标度变量 $x = Z^{1/42}$（从而 $Z = x^{42}$、目标超额为 $Z^{6/7} = x^{36}$），通过三项相互耦合的机制将两个分支的超额分别压至 $159.92\,x^{36}$ 与 $156.5\,x^{36}$：

1. **场平衡唯一决定截断半径，并绕过 $8/9$ 均匀涂抹下限（第 3 节）。** 外部估计中的局域化场项为 $14\sqrt{uK}$。令截断半径 $R = 2x^{-5} = 2Z^{-5/42}$，恰有唯一平衡关系

   $$K \cdot R = 8Z^{11/6} \cdot 2Z^{-5/42} = 16\,Z^{12/7} = 16\,(Z^{6/7})^2, \qquad 14\sqrt{RK} = 56\,x^{36}.$$

   在原有均匀壳层涂抹模板中，局域化指数 $\rho$（$u = Z^{-\rho}$）同时受制于场项 $\frac{11}{6} - \rho$ 与涂抹自能项 $\frac{5}{3} + \rho$，其极小极大下限被锁死在 $\rho = 1/18$ 处的 $8/9$；若直接将半径移至 $\rho = 5/42$，涂抹项反而恶化至 $25/28 > 8/9$（Table 3）。因此，在新半径处必须彻底取消全局壳层涂抹，使总指数仅由场项 $\frac{1}{2}(\frac{11}{6}-\frac{5}{42})=6/7$ 决定。

2. **近核分支：只移除超额质量 $\Delta = N - Z$（第 4 节）。** 当中性跨越半径 $a$（满足 $m_F(a) = Z$）落在 $a \le 5R$ 内时，用宽度 $w = a/(12x^6)$ 的 IMS 径向截断掏空薄环，使保留密度总质量恰好为 $Z$。Lemma 4.1 指出，任意半径内被移除的累计质量均不超过超额 $\Delta = N - Z$（而非总电子数 $N$），从而 Hartree 过渡项由旧版的 $2ZNw/a^2$ 变为与 $\Delta$ 呈线性的 $2Z\Delta w/a^2$。乘以 $10a$ 后，过渡项精确化为与 $a$ 无关的 $\frac{5}{3}x^{36}\Delta$，与场项（$\le 800x^{72}$）、掏空动能（$\le 84x^{72}$）及 $u=a$ 处外部误差（$14\sqrt{5RK} \le \frac{251}{2}x^{36}$ 加误差项 $\le \frac{1}{2}x^{36}$ 合计 $126x^{36}$）联立，把 $y = \Delta/x^{36}$ 归结为二次不等式 $y^2 - (253 + \frac{2}{3})y + 14992 \le 0$，较大实根为 $159.9195\ldots < 160$（Proposition 4.6）。

3. **远区分支：按占据率 $\alpha = (Z - M)/Z \le \Delta_r/Z$ 填充矩形壳层模式与几何塔递推（第 5 节）。** 当 $m_F(5R) < Z$ 时，在薄环 $r + \frac{r}{100} < \|y\| < \frac{6}{5}r$ 内构造 $Z$ 个与截断态支撑分离的标准正交矩形盒子模式（径向 1 维（$m$ 个模式）与两个横向坐标（各 $6m$ 个模式、边长 $6r/10$）的张量积，单模式动能上界 $153.6\,x^{28}/r^2 \le 154\,x^{28}/r^2$，Lemma 5.1），并以共同占据率 $\alpha = (Z - M)/Z \le \Delta_r/Z$（其中 $M = \int \rho_{r,r/100} \ge m_F(r)$）精确补足中性总电荷 $Z$。这一占据因子将原先满占据（$\alpha = 1$）时的模式动能 $4480\,Z^{5/3}/r^2$ 压低为线性的 $154\,Z^{2/3}\Delta_r/r^2$（Lemma 5.1）。借助配方法得到单层代价上界 $82\beta^2 + \frac{13}{60}(dr)^2$（$\beta = 2x^{31} = Rx^{36}$，Lemma 5.2），再以公比 $19/20$ 向内构造层测试几何塔（Lemma 5.3），将截断亏空锁死在 $Z - m_F(R) \le \sqrt{2430}\,x^{36} \approx 49.29\,x^{36} \le 50\,x^{36}$（Proposition 5.4）。代回 $u = R$ 处的外部估计，三项之和为 $2 \times 50 + 56 + \frac{1}{2} = 156.5 < 160$。

4. **小电荷归并到上确界（第 6 节）。** 两分支要求 $Z^{1/14} = x^3 \ge 50$；对 $Z^{1/14} \le 50$，Lemma 6.1 直接用已有显式界 $\frac{100000}{94807}Z + \frac{34}{5}Z^{1/3} \le Z + 160\,Z^{6/7}$ 覆盖。随后由阈值本征函数界（`eigen_bound`）经纯阈值蕴含过渡到严格束缚上确界（`critical_of_eigen`），完成全 $Z \ge 1$ 装配。

```mermaid
flowchart TD
    A["输入正整数 Z >= 1"] --> B{"判断规模 Z^(1/14) <= 50 ?"}
    B -- "是（小电荷区间）" --> C["复用已形式化显式界 (Lemma 6.1, small_scale)"]
    B -- "否（大电荷区间, x = Z^(1/42), R = 2x^(-5)）" --> D["构造阈值基态 F 并调用外部估计 (Lemma 2.3)"]
    D --> E{"径向质量 m_F(5R) >= Z ?"}
    E -- "是（近核分支, 第4节）" --> F["宽度 w = a/(12x^6) 掏空环, 仅移除超额 Delta"]
    F --> G["二次不等式 y^2 - (253+2/3)y + 14992 <= 0，解得 y <= 159.92"]
    E -- "否（远区分支, 第5节）" --> H["矩形壳层模式按占据率 alpha = (Z-M)/Z <= Delta_r/Z 填充"]
    H --> I["19/20 几何塔递推，得 Z - m_F(R) <= 50 x^36"]
    I --> J["外部估计汇总: 2*50 + 56 + 0.5 = 156.5 x^36"]
    C --> K["本征值界 eigen_bound 与上确界过渡 critical_of_eigen"]
    G --> K
    J --> K
    K --> L["主定理 Theorem 1.1: N_c(Z) <= Z + 160 Z^(6/7)"]
```

---

## 四、Lean 4 形式化与信任边界

整个开发在 **Lean 4.36.0**、**Mathlib v4.36.0**、**`chemlib@v0.29.0`** 与 **`FormalChem@v0.6.3`** 上以严格选项（`-DwarningAsError=true`、`-DautoImplicit=false`、`-DrelaxedAutoImplicit=false`）构建，原生位于 [`lean/FormalChemResearch/UniversalIonization/`](../../lean/FormalChemResearch/UniversalIonization/)，共 **727 个模块、229,326 行、9,133 条定理/引理声明**，入口为 [`Main.lean`](../../lean/FormalChemResearch/UniversalIonization/Main.lean) 与 [`Audit.lean`](../../lean/FormalChemResearch/UniversalIonization/Audit.lean)。库直接消费上游 `Chemlib.QuantumChemistry.Operators.HamiltonianClass`、`Chemlib.QuantumChemistry.HydrogenSpectrum` 与 `FormalChem.QuantumChemistry.VirialTheorem`（以及 `Chemlib.QuantumChemistry.VariationalPrinciple`、`FormalChem.QuantumChemistry.CoordinateScaling.Dilation`、`FormalChem.QuantumChemistry.ThomasFermi.Energy`）。15 个 Stage 9 模块位于 [`Neutrality/`](../../lean/FormalChemResearch/UniversalIonization/Neutrality/)（1,687 行、93 个声明）：其中前 6 个模块（`Scales`、`Near`、`Far`、`Box`、`Critical`、`Main`，共 45 个声明）承载主定理的无条件证明；后 9 个模块保留了一条独立的条件型自适应壳层 Thomas–Fermi 路线作为指数 $6/7$ 的交叉检验。

主定理的无条件签名不含任何解析假设或自定义结构参数：

- `UniversalIonization.universal_ionization_67_refined`：仅以 `(Z : ℕ)` 与 `(hz : 1 ≤ Z)` 为前提，证得 `(ionizationNumber Z : ℝ) ≤ Z + 160 * (Z : ℝ)^((6:ℝ)/7)`；
- `UniversalIonization.nonbinding`：逆否形式，给定 `Z + 160 * Z^(6/7) < N` 推出 `E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N`；\n- 同入口还导出 `UniversalIonization.threshold_bound`（本征值界）与 `UniversalIonization.universal_ionization_67`（常数 $16077/100$）。

**公理审计与信任边界：** 从仓库根目录执行 `lake build FormalChemResearch.UniversalIonization.Main FormalChemResearch.UniversalIonization.Audit` 与 `python3 -B scripts/verify.py universal-ionization-67 --in-tree-only`，即可重编入口模块并检查 [`Audit.lean`](../../lean/FormalChemResearch/UniversalIonization/Audit.lean) 中的 238 条 `#print axioms` 指令。审计结果显示公理并集恰好为标准三公理：

$$[\texttt{propext},\ \texttt{Classical.choice},\ \texttt{Quot.sound}],$$

非标准公理数为 0，源码中无任何 `sorry`、`admit`、`axiom`、`native_decide` 或 `ofReduceBool`。HVZ 定理、多体极小极大原理、库仑二次型定义域与 IMS 局域化已在同一 727 模块库内证明，未作为公理引入。

必须明确区分以下三层边界：

1. **条件型路线与主定理严格隔离：** 第 7.3 节记录的 Thomas–Fermi 路线（`critical_via_tf`，常数 $16077/100$）依赖 9 项尚未消去的解析输入（含 Thomas–Fermi 密度可容许性、局部方程、Sommerfeld 尾界、屏蔽势 Dirichlet 界、`FrameLower`、维里恒等式与相干态估计等）；这些对象均未进入 Theorem 1.1 的证明链。
2. **形式化与物理语义的人类审计边界：** Lean 内核保证了全部逻辑推演与三公理闭合性，但不能自动担保形式定义 `AtomicIonization.RealHamiltonian.E`、`HasEigenLeThreshold`、`criticalNumber` 与物理文献中的 Hartree 单位库仑哈密顿量定义一致，亦不能核验 Table 1 中的文献归属；这两项由人工与跨模型复核承担。
3. **诚实开放边界：** 本机制下近远两分支均保留 $Z$ 的正幂次，无法触及电离猜想 $N_c(Z) \le Z + 1$ 或 $Z + O(1)$；要将显式 Lean 界推进到 $Z + C Z^{5/7}$，需先形式化带精确 Weyl 首项系数与显式余项的一体迹界及 $O(Z^{5/3})$ 阶 Scott 抵消；有限轻核如 $\mathrm{Be}^{2-}$（$N_c(4) \le 5$）亦未解决（同项目独立工作目前证明了 $N_c(4) \le 6$，并记录了四面体逃逸通道障碍 $3\sqrt{6}-8<0$）。

---

## 五、学术意义与快速导读路线

在方法论上，本文不仅将全 $Z \ge 1$ 无条件机器验证的渐近中性界从 $Z + 180\,Z^{8/9}$ 严格收紧到 $Z + 160\,Z^{6/7}$，而且通过精确刻画均匀壳层涂抹的 $8/9$ 刚性下限与新半径处涂抹退化至 $25/28$ 的现象，揭示了“仅对超额电荷做移除与占据加权填充”这一结构性机制；同时，两分支常数 $159.92$ 与 $156.5$ 均贴近最终常数 $160$（差距在 $2.3\%$ 以内），明确表明仅靠常数优化已不足以继续压低指数。

以下导读表严格对应改后 16 页版 [`main.pdf`](paper/main.pdf) 的最终章节与页码：

| 内容 | 位置（16 页版） | 核心要点 |
|---|---|---|
| 标题与摘要 | p.1 | 一页总览主定理、三步机制、公理足迹与范围边界 |
| 第 1 节：引言、主定理与范围定位 | 第 1 节（p.2–4） | 1.1 历史与 Table 1 界对比（Figure 1 p.3）；1.2 Theorem 1.1 与四条范围边界；1.3 三步机制总览 |
| 第 2 节：哈密顿量设定与外部恒等式 | 第 2 节（p.4–6） | 2.1 阈值本征函数、电离数与阈值态定义、层饼公式；2.2 外部估计 Lemma 2.3 |
| 第 3 节：单一标度与绕过 $8/9$ 下限 | 第 3 节（p.6–7） | 3.1 标度词典（Table 2）与场平衡 $K\cdot R = 16Z^{12/7}$；3.2 均匀涂抹指数下界 $8/9$ 与 $25/28$ 退化对比（Table 3） |
| 第 4 节：近核分支（只移除超额） | 第 4 节（p.7–8） | 4.1 掏空环与 Lemma 4.1；4.2 层损失、过渡代价与近区估计（Lemmas 4.2–4.4）；4.3 近分支常数与二次方程（Lemma 4.5、Proposition 4.6，根 $159.92$） |
| 第 5 节：远区分支（占据加权填充） | 第 5 节（p.9–10） | 5.1 占据加权填充与矩形模式（Lemma 5.1）；5.2 远区代价、$19/20$ 几何塔与 $50x^{36}$ 尾界（Lemmas 5.2–5.3, Proposition 5.4） |
| 第 6 节：全局装配与常数账本 | 第 6 节（p.10–11；Table 4 p.12） | 6.1 小电荷 Lemma 6.1 与状态界 Theorem 6.2；6.2 本征值界、上确界过渡（Theorem 6.3）、严格改进比较与常数账本（Table 4 p.12） |
| 第 7 节：形式验证与声明对应 | 第 7 节（p.12–15） | 7.1 15 模块清单（Table 5 p.12）、7 个主声明（Table 6 p.13）与声明对应表（Table 7 p.13）；7.2 公理审计与信任边界；架构图（Figure 2 p.14）；7.3 条件型 Thomas–Fermi 路线与 9 项输入（p.15） |
| 第 8 节：开放问题与结构障碍 | 第 8 节（p.15） | 8.1 电离猜想、有限 $Z$ 与 $\mathrm{Be}^{2-}$；8.2 通往显式 $Z + C Z^{5/7}$ 的两道障碍 |
| 第 9 节：AI 辅助研究披露与参考文献 | 第 9 节（p.16）、Ref.（p.16） | Claude/Gemini/GPT 协作分工、人工学术责任与 10 篇参考文献 |
