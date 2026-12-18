# 二维无截断 $(12,6)$ Lennard–Jones 结晶定理的纯 Lean 4 内核形式化证明研究报告

## 1. 核心定理与总览

针对自由密度下的二维无截断物理 $(12,6)$ Lennard–Jones 对势
$$V_{\mathrm{LJ}}(r) = r^{-12} - 2 r^{-6} \quad (r > 0, \quad V_{\mathrm{LJ}}(1) = -1),$$
本工作在纯 **Lean 4.36.0 内核**中完成了全链路无条件形式化证明（共 **33 个生产模块**、**26,728 行代码**、**1,488 条 Lean 环境非内部公开定理**与 **224 条公开数据定义**；通过 **10/10 条零额外假设精确签名核验**，仅依赖 `propext`、`Classical.choice`、`Quot.sound` 三项标准基础公理，零 `ofReduceBool`、零 benchmark 导入、`dep_skews = 0`、零外部数值预言机）。

主论文见 [main.tex](paper/main.tex) 与 [main.pdf](paper/main.pdf)，主定理对应旗舰形式化文件 [FinalUnconditionalTheorem.lean](Lean/FinalUnconditionalTheorem.lean) 与 [FinalStage4CrystallizationTheorem.lean](Lean/FinalStage4CrystallizationTheorem.lean)，具体涵盖以下四个无条件结论：

1. **普适体能下界与精确热力学极限**（`lj2d_unconditional_exact_crystallization`）：对任意 $N \ge 1$ 及任意 $N$ 点无碰撞构型 $X = \{x_1, \dots, x_N\} \subset \mathbb{R}^2$，
   $$\frac{E_{\mathrm{LJ}}(X)}{N} \;\ge\; e_{\mathrm{tri}} \;=\; -\frac{Z_{A_2}(6)^2}{2 Z_{A_2}(12)} \;=\; -3.3821234786110663\ldots,$$
   且自由密度基态单粒子能量满足 $\lim_{N \to \infty} E_{\mathrm{LJ}}^*(N)/N = e_{\mathrm{tri}}$，由平衡间距 $a^* = (Z_{A_2}(12)/Z_{A_2}(6))^{1/6} = 0.990193636287355\ldots$ 的三角晶格 $a^* A_2$ 的有限团簇渐近达到。
2. **无条件严格周期全局唯一性**（`lj2d_unconditional_periodic_global_uniqueness`）：设 $\mathcal{P} \subset \mathbb{R}^2$ 为任意具有秩 2 周期晶格与有限基元的周期构型，若其单粒子能量等于 $e_{\mathrm{tri}}$，则存在欧氏等距变换 $T$ 使得 $\mathcal{P} = T(a^* A_2)$。该定理不预设任何对距离类或晶格间距假设。
3. **无条件定量有限 $N$ 结构结晶与经验 Palm 测度弱收敛**：对**任意**满足 $\lim_{N \to \infty} E_{\mathrm{LJ}}(X_N)/N = e_{\mathrm{tri}}$ 的有限无碰撞构型序列 $(X_N)_{N \ge 1}$（包含全体有限 $N$ 全局基态序列），有：
   - **定量离壳层对距离集中与硬核排斥**（`lj2d_unconditional_pair_excess_concentration`、`lj2d_unconditional_pair_excess_tendsto_zero`）：对任意固定的 $R_0 > 0, \delta > 0$，存在 $c = c(R_0,\delta) > 0$ 使得所有满足 $i \neq j$、$|x_i-x_j| \le R_0$ 且距全部允许模 36 壳层 $a^*\sqrt{m}$ 均不少于 $\delta$ 的有序对总数不超过 $\frac{2N}{c}\eta_N = O_{R_0,\delta}(N\eta_N)$（其中 $\eta_N := E_{\mathrm{LJ}}(X_N)/N - e_{\mathrm{tri}}$），从而沿任意渐近最优序列呈 $o(N)$ 消失；特别地，当 $R_0 \ge a^*$ 时，除至多 $o(N)$ 个例外粒子外，其余全部粒子对均满足硬核排斥 $|x_i-x_j| \ge a^* - \delta$。
   - **$(1 - o(1))$ 粒子的局域构型收敛**（`lj2d_unconditional_local_crystallization_nonshell`、`lj2d_unconditional_local_crystallization_collar`）：
     - 对任意非壳层半径 $R \notin \{|p| : p \in a^* A_2\}$ 与任意 $\varepsilon > 0$，存在比例趋于 $1$ 的粒子 $i$，其半径 $R$ 闭球邻域与某个刚体拷贝 $Q_i(a^* A_2 \cap \overline{B}_R(0))$（$Q_i \in O(2)$）之间存在精确双射且逐点偏差 $< \varepsilon$（从而 Hausdorff 距离 $< \varepsilon$ 且零空位、零间隙）；
     - 对**任意** $R > 0$ 与 $0 < \varepsilon < a^*/4$，允许边界 $\varepsilon$-领口（$\varepsilon$-collar，即在 $R - \varepsilon$ 闭球与 $R + \varepsilon$ 闭球之间选取匹配子集 $S$）后，同样有 $(1 - o(1))$ 比例粒子存在零空位、零间隙且逐点偏差 $< \varepsilon$ 的精确双射（对于精确壳层半径 $R = a^*\sqrt{q}$，例如均匀膨胀序列 $(1+1/N)a^* A_2$ 表明边界领口不可省去）。
   - **经验 Palm 泛函弱收敛**（`lj2d_unconditional_palm_o2_invariant`、`lj2d_unconditional_palm_so2_averaged`、`lj2d_lattice_palm_so2_eq_o2`）：将每个构型平移使参考粒子 $x_i$ 位于原点（$0 \in X_N - x_i$）得到有根经验 Palm 分布——该分布不具有 $E(2)$ 平移不变性，且未经旋转平均时亦未必具有 $O(2)$ 旋转不变性（例如固定取向的三角晶格团簇序列，其未平均经验 Palm 极限集中在单一固定取向晶格上）。因此，对任意连续紧支测试函数 $\varphi_1,\dots,\varphi_m \in C_c(\mathbb{R}^2)$ 与有界连续函数 $F : \mathbb{R}^m \to \mathbb{R}$，若 $F$ 沿三角晶格的 $O(2)$ 轨道不变，则经验 Palm 均值直接收敛至有根三角晶格轨道值；而对一般有界连续柱状可观测量 $F$，**经 $SO(2)$ 旋转平均后**收敛至有根 $O(2)$-不变三角晶格 Palm 分布（由 $x$ 轴反射对应的晶格对合 $(m,n) \mapsto (m+n,-n)$，三角晶格的 $SO(2)$ 平均精确等于其完整 $O(2)$ 平均）。
4. **一维精确闭式伴随定理**（[LJ1DExactZeroGap.lean](Lean/LJ1DExactZeroGap.lean)）：在纯 Lean 4 内核中给出了一维无截断 $(12,6)$ LJ 势的显式 13 次有理多项式带限谱魔术函数，无条件证明 $E_1(X)/N \ge -\zeta(6)^2/\zeta(12) = -715/691$ 及其精确松弛因式分解。

---

## 2. 前置文献划界与本工作的精确贡献边界

### 2.1 与 OpenAI (2026) 及 Colbrook (2026) 的精确划界

- **OpenAI (2026 年 9 月)**（*An atomic certificate for triangular-lattice universal optimality*，OpenAI Math Preprint #090）建立了单位密度下二维三角晶格 $A_2$ 对**完全单调势**的普适最优性，并引入了模 36 原子高斯插值框架与 Lean 4 形式化；但由于 $V_{\mathrm{LJ}}(r) = r^{-12} - 2r^{-6}$ 是两个完全单调函数的差（拉普拉斯权重 $\tilde{w}(\alpha) = C_{\mathrm{pos}}\alpha^5 - C_{\mathrm{neg}}\alpha^2$ 变号）且结晶问题处于自由密度，完全单调普适最优性不能直接推出 $(12,6)$ LJ 结晶。
- **Matthew J. Colbrook (2026 年 10 月 31 日)**（Department of Applied Mathematics and Theoretical Physics, University of Cambridge, *"The bulk energy of the planar Lennard–Jones potential"*, Zenodo 预印本 <https://zenodo.org/records/23835694>，公开预印本，尚待同行评议与学界独立核验）将 OpenAI (2026-09) 的三角晶格原子高斯插值族与 $(12,6)$ LJ 势的变号 Laplace 密度结合构造正定 minorant，并借助外部计算机辅助区间算术验证程序与 Fourier 正性不等式，给出了平面 $(12,6)$ LJ 势对任意有限点集的精确体能下界与热力学极限。本工作同样沿用了源自 OpenAI (2026) 并见于 Colbrook (2026) 的核心解析骨架（模 36 允许剩余类、双阻尼率、有限周期加非周期尾部基、$[14.5, 23)$ 与 $[23, \infty)$ 尾部切分以及固定 $f(0)$ 的 Poisson 缩放导数恒等式），不对这些共享的解析结构主张原创性。

### 2.2 本工作的不可替代贡献与严格边界

1. **纯 Lean 4.36.0 内核零外部数值 TCB**：不同于依赖外部计算机辅助数值脚本作为可信计算基（TCB）的验证，本工作在纯 Lean 4.36.0 内核中完成了**全链路端到端形式化证明**（仅依赖 `propext`、`Classical.choice`、`Quot.sound` 三项标准公理，零 `ofReduceBool`、零外部数值预言机；33 个生产模块；两套独立 Python 区间验证程序严格位于 TCB 之外，仅作为外部独立交叉核验）。
2. **无条件严格周期全局唯一性**：超越体能下界，在纯 Lean 4.36.0 内核中无条件证明了任意达到平衡体能 $e_{\mathrm{tri}}$ 的周期构型必与 $a^* A_2$ 等距同构，完全消除了距离类与晶格间距预设假设。
3. **无条件定量有限 $N$ 结构结晶与经验 Palm 测度弱收敛**：在纯 Lean 4.36.0 内核中，对**任意**满足 $E_{\mathrm{LJ}}(X_N)/N \to e_{\mathrm{tri}}$ 的有限碰撞自由构型序列（含全体有限 $N$ 全局基态序列），无条件证明了对任意固定 $(R_0, \delta > 0)$ 的离壳层对距离集中（除至多 $o(N)$ 个例外粒子外满足硬核排斥 $|x_i - x_j| \ge a^* - \delta$）、$(1 - o(1))$ 粒子的局域构型收敛（非壳层精确双射与任意半径 $\varepsilon$-领口双射）以及经验 Palm 泛函弱收敛（沿三角晶格 $O(2)$ 轨道不变的可观测量直接收敛至有根三角晶格轨道值，一般紧支测试函数的有界连续柱状可观测量经 $SO(2)$ 旋转平均后收敛至有根 $O(2)$-不变三角晶格 Palm 分布，且由晶格反射对称性其 $SO(2)$ 平均等于完整 $O(2)$ 平均）。
4. **有限 $N$ 结构结晶的诚实范围边界**：上述局域/统计结晶与经验 Palm 弱收敛定理中的局域取向 $Q_i \in O(2)$ 允许随参考粒子 $i$ 变化，因而**允许有限 $N$ 构型包含不同取向的宏观多晶畴（polycrystalline grains）以及 $o(N)$ 比例的边界与晶界缺陷（boundary and grain-boundary defects）**。本工作**不宣称**单个有限 $N$ 全局极小点在全平面上构成无缺陷的全局刚性单晶；全局无缺陷单晶刚性（global defect-free monocrystalline rigidity）以及精确的 $O(\sqrt{N})$ Wulff 周界表面能渐近与涨落律仍属开放问题。

---

## 3. 纯内核形式化架构与核验统计

全部 33 个 Lean 4.36.0 生产模块按功能分为五个层次，经 `lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false` 编译并通过全量传递公理审计（零额外公理，零依赖偏移 `dep_skews = 0`）：

| 子系统 | 模块数 | 公开定理数 | 代码行数 | 代表模块与核心内容 |
|---|---:|---:|---:|---|
| 基础框架、Bochner 核、一维闭式定理与早期基准 | 5 | 209 | 3,290 | `LJBochnerKernel` (23), `LJMod36AtomicCert` (58), `LJ1DExactZeroGap` (57), `LJ2DExplicitCertSoundness` (33), `LJ2DAnalyticBridgeAndUniqueness` (38) |
| 160-bit 内核区间引擎、Ewald 拆分与晶格常数 | 5 | 290 | 4,459 | `LJKernelIV` (168；$2^{-160}$ 整数区间与 $K=94$ 缩放指数积分 $F_n(x)=e^x E_n(x)$), `LJA2ThetaPoisson` (59), `LJEwaldData` (16), `LJEwaldSpectral` (12), `LJEwaldConstants` (35；常数盒宽 $\le 1.5\times 10^{-39}$，证明 $a^* \ge 98/100$) |
| 模 36 谱、21 维加尾部压缩不动点与 $L^1$ Poisson 桥 | 6 | 727 | 11,884 | `LJMod36Spectral` (233), `LJMod36Operators` (325), `LJMod36PoissonDeriv` (37), `LJMod36RawPoissonBridge` (10), `LJOperatorWitnessData` (224 条公开数据定义), `LJOperatorNumericCert` (122) |
| 内核盒证书、正弦壁垒与无条件体能/周期唯一组装 | 12 | 150 | 5,034 | `LJBoxCerts.Common` (112), `CollapsedData` (2), `Shard0`–`Shard6` (8；原点 40 子区间 + $[0.04, 14.5]$ 全部 257 个内核验证盒), `LJSineBarrier` (8；$[14.5,23)$ 壁垒 $3$，$[23,\infty)$ 壁垒 $54/1000$), `LJPeriodicUniquenessBridge` (17), `FinalUnconditionalTheorem` (3) |
| 有限 $N$ 统计、局域构型与经验 Palm 结晶 | 5 | 112 | 2,061 | `LJStage4Defs` (33), `LJFiniteExcessAndPacking` (43), `LJLocalRigidityAndVacancy` (16), `LJEmpiricalPalmConvergence` (11), `FinalStage4CrystallizationTheorem` (9) |
| **合计（全部 PASS，仅 3 项标准公理）** | **33** | **1,488** | **26,728** | 另含 **224** 条公开数据定义；`dep_skews = 0`；**10/10** 精确签名通过；零 benchmark 导入 |

在 TCB 之外，两套零特殊函数预言机的独立外向舍入 Python 区间验证程序（55 位十进制 / 186-bit 区间实现，覆盖 1,122 盒、耗时 162.66 s；以及无第三方库的 200-bit 纯整数二进有理实现，自有覆盖 249 盒、重验发布下界 275 盒、总耗时 10.58 s）独立交叉核验了全部常数、算子范数、原点斜率、14 个半胞下界与尾部安全比（最小安全比 $\ge 1.5927$）。

---

## 4. 伴随数值诊断与对比研究（非主定理依赖）

以下数值调研均与主定理形式化证明相互独立，不进入任何定理的逻辑依赖链：

1. **传统局域方法的定量障碍**：在双精度网格与 `L-BFGS-B` 搜索下，Theil 压强补偿 Delaunay 泛函在物理 $(12,6)$ 势处存在显式扁平三角形反例 $(1,1,2)$（超额 $-0.10267$，搜索局域极小 $-0.10272$），而在所测指数 $m \in \{7, 8, 9, 10, 11, 12, 14, 16, 20, 30\}$ 上均未见负超额；素朴连续高斯叠加方案亦在截断浮点数值测试中出现符号违背或破坏平衡条件 $\widehat{f}(0) = 0$。
2. **$(2m, m)$ 势族数值观测**：仅 $m = 6$ 具有完整的无限尾严格证明；对 $m \in \{4, 5, 7, 8, 10\}$，仅在 40 位有效数字下检验了有限块 239 个采样点 $s \in \{0.1, \dots, 23.9\}$ 上的非负性与壁垒系数 $C_2(m) > 0$，属于有限块数值观测而非定理。
3. **三维无截断 $(12,6)$ LJ 诊断**：三维平衡态中 $e_{\mathrm{HCP}} = -8.61107118 < e_{\mathrm{FCC}} = -8.61020023$（差值 $+0.000871$）；有限基 `float64` 二点 Fourier 线性规划止步于 $-9.131572$，较 $e_{\mathrm{HCP}}$ 存在 $0.52050$ 的缺口，三维结晶问题依然开放。

---

## 5. 开放问题

1. **三维无截断 $(12,6)$ Lennard–Jones 结晶**（HCP 与 FCC 堆垛竞争及高阶多点正定松弛）。
2. **有限 $N$ 全局基态的全局单晶刚性与精确 $O(\sqrt{N})$ Wulff 周界表面能渐近**（突破多晶畴与 $o(N)$ 缺陷框架，建立与短程模型平行的宏观 Wulff 形状与 $O(N^{3/4})$ 边界涨落律）。
3. **正温度相变与非周期零超额平稳点过程**（二维无截断 $(12,6)$ 势的正温度晶态/六角相变，以及零温下是否存在非周期平移不变零超额点过程）。
4. **其他 $(p, q)$ 指数对的严格证明与高压缩区 $\rho > \rho^*$ 固定密度最优性**。
