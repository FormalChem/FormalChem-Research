<div align="center">

# FormalChem-Research

**化学形式化研究成果的整合归档仓库（Lean 4）——论文套件、前沿猜想攻关与经典对照挑战。**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.5.0" src="https://img.shields.io/badge/chemlib-v0.5.0-6f42c1?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<sub>English: [`README.md`](README.md)。以英文页为准；两页在同一次提交内维护。</sub>

</div>

---

## 本仓库是什么

**FormalChem-Research** 是一个独立、可编译的归档仓库，把 FormalChem 项目的形式化研究成果集中到一处：
各论文的形式化套件、前沿猜想攻关，以及最小依赖的经典对照挑战。它锁定与上游平台相同的工具链与依赖版本，
因此根 [`lakefile.toml`](lakefile.toml) 声明的四个库合计覆盖 **1,451 个标准模块**——`Conjectures` 1,306、
`GACPersistence` 71、`Papers` 66、`ComparatorChallenges` 8——均可在固定的 `chemlib`/`mathlib` 版本下从仓库根的
干净检出直接重新编译；`Conjectures/` 下另有 13 个自包含工作区（2,037 个 Lean 文件）由各自的脚本单独编译
（见「仓库布局与构建范围」）。

### 三层定位

| 层级 | 仓库 | 角色 |
|---|---|---|
| 核心库 | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | 严格审核、以人把关的基础库（双盲评审）。其余一切都依赖它。 |
| 平台 | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | 开放、高吞吐的孵化平台，在 `chemlib` 之上形式化新的化学，成熟成果再回流上游。 |
| 研究归档 | **`FormalChem-Research`**（本仓库） | 把项目的研究交付物——论文套件、前沿猜想攻关、对照挑战——整合为一个自洽、可引用的 Lean 包。 |

这一分工对应 Lean 生态中 `mathlib ↔ 下游项目` 的关系：`chemlib` 是缓慢、经审核的基座；`FormalChem` 是
快速平台；本归档则把由此产出的研究成果集中保存，便于编译、阅读与引用。

---

## 状态标注约定

每个条目按其所在目录自身记录的状态标注，而非预测：

- **`proved`（已证）**——登记陈述经内核验证、零 `sorry`，且仅使用标准公理（`propext`、`Classical.choice`、`Quot.sound`）。
- **`statement_audited`（陈述已审）**——陈述已形式化并经独立复核确认为忠实且仍开放的目标，证明被有意留空（`pending_proof`）。
- **`staged`（阶段性）**——前沿攻关，内核验证了一族**已陈述**的定理或部分结果，而底层一般问题在目录所记录的若干范围内仍然开放。
- **`in-progress`（在途）**——开放猜想攻关，携带经认证的部分结果与探索性数值证书/探针；标题猜想**未**被宣称已证。

---

## `Papers/` —— 形式化套件（8 套）

每套以零 `sorry` 的逐篇论文形式化在仓内归档，附手稿与对齐说明。完整陈述集与状态见各目录的 `README.md`。

| 套件 | 主题 |
|---|---|
| [`ComplexBalancedGAC/`](Papers/ComplexBalancedGAC/) | 复平衡全局吸引子猜想 |
| [`DeficiencyTheory/`](Papers/DeficiencyTheory/) | 亏数零与亏数一定理 |
| [`ElectrocatalysisHER_OER/`](Papers/ElectrocatalysisHER_OER/) | HER / OER 电催化微观动力学 |
| [`ElectrocatalysisScalingWall/`](Papers/ElectrocatalysisScalingWall/) | 四电子 OER/ORR 的普适标度墙 |
| [`FrumkinMultistationarity/`](Papers/FrumkinMultistationarity/) | Frumkin/Temkin 侧向相互作用表面网络 |
| [`NH3SynthesisDeepTheory/`](Papers/NH3SynthesisDeepTheory/) | 氨合成深层理论 |
| [`NH3SynthesisMechanisms/`](Papers/NH3SynthesisMechanisms/) | 氨合成机理 |
| [`NonIdealCRNT/`](Papers/NonIdealCRNT/) | 非理想复平衡网络 |

---

## `Conjectures/` —— 前沿猜想工作

### 登记在册的猜想条目

这些是从平台沿袭下来的目录条目：**14 项对其登记陈述给出了内核验证的证明或反驳，1 项为已审的开放陈述。**
各条目的定理数与完整细节见 [`Conjectures/README.md`](Conjectures/README.md)。

| 条目 | 领域 | 状态 |
|---|---|---|
| [`UniversalIonization/`](Conjectures/UniversalIonization/) | QuantumChemistry | `proved`（登记陈述）——另见下方阶段性的 `Stage7/`、`Stage8*/` |
| [`ElectrocatalysisGlobalLimits/`](Conjectures/ElectrocatalysisGlobalLimits/) | Electrochemistry | `proved` |
| [`LowerEndotacticPersistence/`](Conjectures/LowerEndotacticPersistence/) | Kinetics | `proved` |
| [`PerdewSunFx/`](Conjectures/PerdewSunFx/) | QuantumChemistry | `proved` |
| [`LJ8GlobalMin/`](Conjectures/LJ8GlobalMin/) | Structure | `proved` |
| [`BeIonization/`](Conjectures/BeIonization/) | QuantumChemistry | `proved` |
| [`MullerQ2Atomic/`](Conjectures/MullerQ2Atomic/) | QuantumChemistry | `proved` |
| [`MorseAnd2DLJ/`](Conjectures/MorseAnd2DLJ/) | Structure | `proved`（登记 + `Morse8Lean/` **100% 无条件证毕 $M_8(3.0)$**）——另见下方 `m8_engine/` |
| [`CatalysisHopfERK/`](Conjectures/CatalysisHopfERK/) | Kinetics | `proved` |
| [`PhaseEqThermo/`](Conjectures/PhaseEqThermo/) | Thermodynamics | `proved` |
| [`FancherHorowitz/`](Conjectures/FancherHorowitz/) | StatisticalMechanics | `proved` |
| [`Mohar/`](Conjectures/Mohar/) | Structure | `proved` |
| [`ZZUnimodality/`](Conjectures/ZZUnimodality/) | OrganicAndInorganic | `proved` |
| [`ComplexBalancedGAC.lean`](Conjectures/ComplexBalancedGAC.lean) | Kinetics | `proved`（经 `Papers/ComplexBalancedGAC` 适配器） |
| [`SquareLatticeSAW.lean`](Conjectures/SquareLatticeSAW.lean) | PolymerAndSoftMatter | `statement_audited`（哈希锁定的开放目标） |

### 前沿攻关（扩展）

在登记目录之外，本归档还收录以下前沿攻关。它们是如实的在途工作：经内核验证的 Lean 模块只证明其所陈述的定理，
而标题开放问题在各目录所记录的范围内仍然开放。

| 攻关 | 状态 | 概述 |
|---|---|---|
| [`CoulombHKVRep/`](Conjectures/CoulombHKVRep/) | `staged` | 三维库仑体系的定量 Hohenberg–Kohn 稳定性与 Sobolev 域 $v$-可表示性。内核验证的 Lean 4 证书套件（9 个核心模块、114 个公开声明，仅标准公理，`-DwarningAsError=true`），附手稿与纯 CPU 数值脚本；连续 PDE 支柱在独立的伴随仓库中形式化；一般 $N$-可表示范围按目录分类仍开放。 |
| [`RefinedBMV/`](Conjectures/RefinedBMV/) | `in-progress` | 精细 Bessis–Moussa–Villani 下界猜想（Open Quantum Problems 40）。为结构性与部分结果提供经认证的 Lean 4 模块——[`Phase6QmALT/`](Conjectures/RefinedBMV/Phase6QmALT/)、[`Phase6R1N1/`](Conjectures/RefinedBMV/Phase6R1N1/)、[`Phase7AsymptoticAndD3M5/`](Conjectures/RefinedBMV/Phase7AsymptoticAndD3M5/)（11 个模块，覆盖 $d=3$、$m=5$ 的仿射约化、极小点落在下端点，以及 $\sigma \ge \mathrm{diag\ prod}$ 下的无条件不等式），以及独立工作区 [`Phase7D3M5AllN/`](Conjectures/RefinedBMV/Phase7D3M5AllN/)（5,100 个模块、36,844 条声明，仅标准公理，42/42 边界图卡全证毕：**无条件**证毕 $d=3, m=5$ 复 Hermitian PSD **全部正整数 $n \ge 1$** 及 **$m=5$ 连续谱极限**，导出零假设顶层定理 `quinticClaims`、`conjectureE_d3_all_n_5`、`conjectureL_d3_all_n_5`、`conjectureL_d3_5_all_n` 与 `continuum_d3_m5`）——大量纯 CPU 精确证书，以及一份详尽研究报告；$d=3, m=5$ 以外的一般 $(d,m)$ 情形仍开放。 |
| [`CoupledCluster/`](Conjectures/CoupledCluster/) | `proved`（登记陈述） | 耦合簇工作：277 个根层 `CC*.lean` 支撑模块（真实分子分支追踪与积分证书）、[`Stage10Closure/`](Conjectures/CoupledCluster/Stage10Closure/) 中 CCD 完全交分类（33 个生产模块）、[`Stage11CCSD/`](Conjectures/CoupledCluster/Stage11CCSD/) 中 CCSD 完全交分类（42 个模块，`Audit.lean` 打印公理基），以及 [`Stage12CCdeg/`](Conjectures/CoupledCluster/Stage12CCdeg/)（17 个可根构建模块、390 条声明，仅标准公理：CCSD 图根数约化、`CCdeg(3,3)=3`、`(3,4)` 首项非正则、不可约分量数 `(1,1,1,2)`、CCD `(4,4)` 反例 `2 ≠ 73` 区分 `naiveFultonCICCdeg` 与 `CCdeg`、150 条整数恒等式平面 $L\subset Z(4,10)$，以及面向特征零 $b=8$ $4060\times 4060$ Pfaffian 切片证书的条件化桥接）。[`stage10_design/`](Conjectures/CoupledCluster/stage10_design/) 下的设计骨架按设计含 `sorry` 占位，不属于已验证的闭合结果。 |
| [`PerdewSunFx/SchurPSD/`](Conjectures/PerdewSunFx/SchurPSD/) | `proved` | 精确交换紧界套件，由 `SchurPSD/lean/` 下 48 个模块（34 个冻结基线 + 14 个连续分析桥）、[`Stage7BridgeRepair/`](Conjectures/PerdewSunFx/Stage7BridgeRepair/) 与 [`Stage7CClosure/`](Conjectures/PerdewSunFx/Stage7CClosure/) 组成（**5,237 个 Lean 4.36.0 模块** = 25 个前置模块 + 5,212 个 Stage 7C 模块、**122,460 条审计声明**，零 `sorry`/`native_decide`/`ofReduceBool`，仅标准三公理）：**100% 无条件**内核证毕 $C < 1.09235112$、$C/2^{1/3} < 0.86699966 < 0.867$、$F_x < 1.17390748 < 1.174$（闭合 Lewin–Lieb–Seiringer 至 $C_1$ 间隙的 $99.660\%$），完整覆盖全部 **133/133 时间带**、**18,057/18,057 内部叶**、**134/134 `TailChecks` 尾区间**与 **58 个小尺度面板**（基于直接非正性与 80 位带符号径向/变阶 Lobatto 面板，截断 `64`），并由 `TraceClass.lean` 与 `UnconditionalTraceClass.lean` 无条件推广至全部有限秩（`FiniteRankRDM N`）、可数秩（`CountableRankRDM`）、迹类（`TraceClassRDM`）及 $L^2(\mathbb{R}^3,\mathbb{C})$ 上紧与迹类正自伴算子 $0 \le T \le 1$。另行独立运行的非 Lean 定向舍入 C++17/`Arb` 搜索纪录为 $C \le 1.0922910773$（$C/2^{1/3} \le 0.8669520026$、$F_x \le 1.173843$）。Lane–Emden $n=3$ 锐常数 $C_1 \approx 1.0918172$ 的可达性、SCAN 逐点局部不等式 $F_x(\mathbf{r}) \le 1.174$ 及多体间接库仑 Lieb–Oxford 常数仍开放。 |
| [`MorseAnd2DLJ/Morse8Lean/`](Conjectures/MorseAnd2DLJ/Morse8Lean/) | `proved` | 三维未截断八粒子 Morse 团簇 $M_8(3.0)$ 全局最优性与唯一性（模 $\mathrm{E}(3) \times S_8$）的 **100% 无条件 Lean 4.36.0 内核证明**（`Morse8.unique_unconditional`，$D_{2d}$ 扭棱锲形体 `Morse8.criticalPoint`，$E_8 < -22.04290079$；共 **9,280 个模块**［86 个核心源码 + 9,194 个生成模块］、**2,253,101 条内核声明**、**336,127 条导出定理**、**2,300,620 个传递依赖**，覆盖全部 **40/40** 七点图 `seven_floor` 与 **436/436** 八点弱对图［425 直接排除 + 10 高次删除 + 1 候选局部化 `graph_390`］、**56,426** 枚二次证书［八粒子 $57\times 57$ 共 55,908 枚 + 七粒子 $43\times 43$ 共 518 枚］、**54,737** 次对称复用、$R = 15/512$ 上 32 切片积分 Hessian 证书，公理严格限于 `[propext, Classical.choice, Quot.sound]`，零 `sorry`/`native_decide`/`ofReduceBool`/`unsafe`/`partial`，完整审计见 [`phase15_kernel.log`](Conjectures/MorseAnd2DLJ/Morse8Lean/phase15_kernel.log)；仓库归档 83 个手写核心源码、生成脚本、388 份 JSON 与审计日志，完整 9,280 模块再生需外部 `morse3d` 证书归档并运行 `verify.py --archives ... --clusters ...`；配套论文见 [`papers/morse8-global-optimality-arxiv/main.pdf`](papers/morse8-global-optimality-arxiv/main.pdf) 与 [中文解读](papers/morse8-global-optimality-arxiv/README.zh-CN.md)）。$M_8(6.0)$ 的无条件全局最优性与精确相变点 $\rho_c \in (3,6)$ 仍开放。 |
| [`MorseAnd2DLJ/m8_engine/`](Conjectures/MorseAnd2DLJ/m8_engine/) | 支撑 | 支撑 Morse 与二维 Lennard-Jones 全局极小工作的验证引擎（分离 / 计数 / SDP / 分支定界，附 Lean 可靠性内核）。 |
| [`UniversalIonization/Stage7/`、`Stage8*/`](Conjectures/UniversalIonization/) | `staged` | 向仍开放的原子电离界 $N_c(Z) \le Z+1$ 推进。[`Stage8Sublinear67/`](Conjectures/UniversalIonization/Stage8Sublinear67/) 携带经认证的显式亚线性排除界 $N > Z + 180\,Z^{8/9}$；对所有 $Z$ 的一般界仍开放。 |

### 新并入旗舰成果（可从根构建）

| 成果 | 状态 | 概述 |
|---|---|---|
| [`LJCrystallization/`](Conjectures/LJCrystallization/) | `proved` | 二维未截断物理 $(12,6)$ Lennard-Jones 结晶，附一维闭式伴随定理。33 个生产 Lean 4 模块（26,728 行）、1,488 个公开定理、10/10 无条件顶层签名，仅标准公理，`-DwarningAsError=true`，零 `ofReduceBool`。 |
| [`LJCrystallization/Stage5SurfaceEnergy/`](Conjectures/LJCrystallization/Stage5SurfaceEnergy/) | `proved` | 6 个模块，给出最优三角格点有限片在未截断二维 Lennard-Jones 势下表面能的精确壳层 $O(\sqrt{N})$ 下界：对固定格点上的任意有限 $T$，$E_{\mathrm{LJ}}(T) - N e_{\mathrm{LJ}} \ge 3.9053398016173\sqrt{N} - 0.52322$，在 $N=1$ 处精确到 $3.68\times10^{-6}$。审计记录固定 `"off_lattice": false`；没有给出离格点或三维结论。 |
| [`UniversalIonization/Stage9Unconditional67/`](Conjectures/UniversalIonization/Stage9Unconditional67/) | `proved` | 15 个模块证明：对每个整数 $Z \ge 1$，$N_c(Z) \le Z + 160\,Z^{6/7}$，不依赖任何解析假设——主声明只取 `Z : ℕ` 与 `1 ≤ Z`，其传递闭包的公理并集恰为 `propext`、`Classical.choice`、`Quot.sound`。 |
| [`CoupledCluster/Stage11CCSD/`](Conjectures/CoupledCluster/Stage11CCSD/) | `proved` | 42 个模块：对任意特征零代数闭域上的所有 $3 \le d \le v$，判定 CCSD 截断簇恰在 $(3,3)$、$(3,4)$、$(3,5)$、$(4,4)$ 处为完全交，并给出五电子纤维矩阵的两个整系数秩证书。 |
| [`EnzymeCRNT/`](Conjectures/EnzymeCRNT/) | `proved` | 解决酶催化 CRNT 中 Joshi–Nguyen 猜想 9.1 与 Vassena 猜想 3.1。85 个证明模块（267,980 行），零自定义公理，公理闭包为 `{propext, Classical.choice, Quot.sound}`。 |
| [`ZZUnimodality/UnconditionalCatacondensed/`](Conjectures/ZZUnimodality/UnconditionalCatacondensed/) | `proved` | 全部顺接（catacondensed）苯系物 Clar（Zhang–Zhang）覆盖多项式弱单峰性的零假设无条件定理（`catacondensed_zzPoly_unimodal_unconditional`，无顶点数上限）。95 个可根构建 Lean 4.36.0 模块（在 `Conjectures.ZZUnimodality.Main` 下共 1,745 个环境常量、1,713 个经公理审计的非 `unsafe` 常量，仅标准公理），在内核中完整证毕两条既有冻结假设（全部 18 面板 / 9,727 单元格 `BlockEnclosureCertificateHolds` 与 `LVZGeneralTheorem56`）。一般近环稠合（pericondensed）苯系物单峰性仍开放。 |
| [`FancherHorowitz/FixedWDAndSI1/`](Conjectures/FancherHorowitz/FixedWDAndSI1/) | `proved` | 扩展 `FancherHorowitz/` 的固定 $(W,d)$ 结构定理与内核验证 SI-1 支配证书：15 个可根构建 Lean 4.36.0 文件（总入口 `FixedWDAndSI1.lean`、13 个模块与 `Audit.lean`；1,263 行、94 条源码公开定理、17 条私有辅助定理、59 条公开定义，经 `Lean.collectAxioms` 仅标准公理，零 `native_decide`）。证毕 Gibbs 多重集类分解（`F_vec_eq_sum_classMass`）、$|C| \ge 2$ 非唯一类非顶点定理（`not_mem_extremePoints_of_class_card_ge_two`、`not_isVertex_of_class_card_ge_two`）、对数线性射线面平均极限（`tendsto_F_vec_faceAverage`、`faceAverage_mem_convexHull_of_one_class`）、类充分门限与无条件 $\mathcal{U}=\mathcal{F} \implies \mathrm{C}$（`conjectureC_of_classwise_mod_const`、`conjectureC_of_all_unique`）、逐根严格支配与多重集暴露精确等价（`strict_family_iff_per_root`、`isDominant_iff_exposed`），以及五张图全部 642/642 条逐根 SI-1 内核整数证书（`perRootSI1_642`）。一般 $N \ge 5$ 图的固定 $(W,d)$ 猜想 C 与一般 $N \ge 6$ 图的 SI 定理 1 仍开放。 |

---

## `ComparatorChallenges/` —— 经典对照陈述（8 套）

最小依赖的经典陈述，外部读者无需 `chemlib` 即可独立重证：**1 项已证，7 项陈述已审。**
见 [`ComparatorChallenges/README.md`](ComparatorChallenges/)。

---

## `papers/` —— arXiv 投稿级稿件（21 篇）

[`papers/`](papers/) 为上述每项前沿猜想工作收录一篇已编译的完整稿件：**共 21 个 PDF、437 页**，
每篇在同一目录内附带 LaTeX 源文件（`main.tex`、参考文献、配图源文件或绘图数据）以及独立的中文深度解读
（`README.zh-CN.md`）。每个包单独用 `tectonic` 即可复现编译，不含任何 TeX 构建中间产物。这里是论文成稿，
不是 Lean 形式化层——形式化套件位于 `Papers/` 与 `Conjectures/`。

以下按科学问题体量、理论广度与形式化完整度将 21 篇稿件组织为四个梯队。逐篇范围边界、Lean 目录入口与构建说明见索引
[`papers/README.md`](papers/README.md)。

### Tier 1 — 旗舰突破（2 篇，55 页）

| # | 稿件 | 页数 | 核心科学贡献 |
|---|---|---:|---|
| 1 | [二维未截断 Lennard–Jones (12,6) 势的零间隙结晶定理](papers/lj2d-crystallization-arxiv/main.pdf) · [中文解读](papers/lj2d-crystallization-arxiv/README.zh-CN.md) | 36 | 纯 Lean 4.36.0 内核证明（零外部数值预言机）：在 Colbrook 独立给出的体能量与热力学极限突破基础上，证毕三角格点 $a^\star A_2$ 的无条件严格周期唯一性以及有限 $N$ 局部、统计与 Palm 结晶。 |
| 2 | [全局 Perdew–Sun 精确交换上界（$F_x < 1.174$ 与 $C/2^{1/3} < 0.867$）](papers/perdew-sun-exact-exchange-arxiv/main.pdf) · [中文解读](papers/perdew-sun-exact-exchange-arxiv/README.zh-CN.md) | 19 | 5,237 个 Lean 4.36.0 模块无条件证毕 $C < 1.09235112$ 与 $F_x < 1.17390748$（闭合至 $C_1$ 间隙的 $99.660\%$），覆盖全部有限秩、可数秩、迹类与紧自伴单粒子密度矩阵 $0 \le T \le 1$。 |

### Tier 2 — 重大猜想解决与基础理论进展（5 篇，129 页）

| # | 稿件 | 页数 | 核心科学贡献 |
|---|---|---:|---|
| 3 | [任意维下端向反应网络的有界轨迹一致持久性](papers/lower-endotactic-persistence-arxiv/main.pdf) · [中文解读](papers/lower-endotactic-persistence-arxiv/README.zh-CN.md) | 21 | 在先验轨迹上界下对任意维度 $d \ge 1$ 建立对初态、速率历程与时间一致的物种持久下界，并构造 7 反应有限时间爆破反例证明该上界条件不可去除。 |
| 4 | [Mohar 中位数特征值猜想的完整解决与定量谱隙](papers/mohar-median-eigenvalues-arxiv/main.pdf) · [中文解读](papers/mohar-median-eigenvalues-arxiv/README.zh-CN.md) | 19 | 对全部最大度 $\le d$（$d \ge 2$）有限图证毕 $|\lambda_h|,|\lambda_\ell| \le \sqrt{d-1}$，反驳平均度松弛版本，并给出定量谱隙（$d=11$ 依赖于不存在 10 阶射影平面）。 |
| 5 | [三维库仑体系的定量 Hohenberg–Kohn 反演与纯态 $v$-可表示性](papers/coulomb-hk-vrep-arxiv/main.pdf) · [中文解读](papers/coulomb-hk-vrep-arxiv/README.zh-CN.md) | 60 | 建立响应算子本质谱理论、三维环面 $\mathbb{T}^3$ 上的全局系综 $v$-可表示性及两电子单态纯态微分同胚（连续 PDE 核心在正文中解析证明，配套阶段性 Lean 证书套件）。 |
| 6 | [酶催化化学反应网络理论两项公开猜想的机器验证解答](papers/enzyme-crnt-arxiv/main.pdf) · [中文解读](papers/enzyme-crnt-arxiv/README.zh-CN.md) | 13 | 内核完整证毕任意环长的 Joshi–Nguyen 猜想 9.1 与无质量作用约束的全 16 参数双无效循环 Vassena 猜想 3.1。 |
| 7 | [精细 BMV 下界猜想在 $d=3, m=5$ 全阶数 $n \ge 1$ 及五次连续极限的无条件证明](papers/refined-bmv-d3-m5-all-n-arxiv/main.pdf) · [中文解读](papers/refined-bmv-d3-m5-all-n-arxiv/README.zh-CN.md) | 16 | 5,100 个 Lean 4.36.0 模块无条件证毕 $d=3, m=5$ 全正整数阶 $n \ge 1$ 及五次连续极限的精细 BMV 下界不等式，覆盖全部 $3\times 3$ 复 Hermitian 与半正定矩阵对。 |

### Tier 3 — 重要专题突破与通用方法（9 篇，165 页）

| # | 稿件 | 页数 | 核心科学贡献 |
|---|---|---:|---|
| 8 | [物理自旋 $q=2$ 下 Müller 下界猜想的显式反例](papers/muller-q2-atomic-arxiv/main.pdf) · [中文解读](papers/muller-q2-atomic-arxiv/README.zh-CN.md) | 22 | 构造覆盖全部 $Z \ge 933\,035\,176\,847$ 的类氖单核原子反例、CHF 双侧连续反证及锐指数 $\alpha_c = 1/2$（连续算子链在正文解析证明，有限维不等式层经 Lean 内核检验）。 |
| 9 | [三维八粒子 Morse 团簇（$\rho = 3$）全局最优性与唯一性的全内核证明](papers/morse8-global-optimality-arxiv/main.pdf) · [中文解读](papers/morse8-global-optimality-arxiv/README.zh-CN.md) | 25 | 9,280 个模块全内核无条件证毕 $D_{2d}$ 扭棱锲形体的全局唯一最优性，含 56,426 枚二次证书（完整再生需外部 `morse3d` 归档）。 |
| 10 | [CCD 截断耦合簇代数簇的完全交分类](papers/coupled-cluster-ccd-classification-arxiv/main.pdf) · [中文解读](papers/coupled-cluster-ccd-classification-arxiv/README.zh-CN.md) | 17 | 完整分类 $4 \le d \le v$ 的 $Z(d,v)$ 完全交性，无条件确定临界情形 $Z(4,11)$ 及其形式 Fulton–Segre 差和 $93\cdot 2^{35}-1$、给出四次 CCSD 分岔边界，并界定五电子边界（$Z(5,11)$ 在任意特征零域上可约，在 $\mathbb{C}$ 上非等维，分量维数 $80,80,79$）。 |
| 11 | [Fancher–Horowitz 非平衡响应猜想的尖锐阈值与伴随三线性对偶](papers/fancher-horowitz-tur-arxiv/main.pdf) · [中文解读](papers/fancher-horowitz-tur-arxiv/README.zh-CN.md) | 19 | 证毕 $N \le 4$ 与无 $K_4$-子式图的纯速率猜想并反驳 $N \ge 5$，扩展固定 $(W,d)$ 结构定理及五张图 642/642 条内核验证的逐根 SI-1 证书。 |
| 12 | [对一切核电荷的无条件显式渐近中性界 $N_c(Z) \le Z + 160\,Z^{6/7}$](papers/universal-ionization-67-arxiv/main.pdf) · [中文解读](papers/universal-ionization-67-arxiv/README.zh-CN.md) | 14 | 零假设、仅标准三公理的 Lean 4 证明，对全部核电荷 $Z \ge 1$ 确立显式超额界 $N_c(Z) \le Z + 160\,Z^{6/7}$。 |
| 13 | [完整 ERK 双位点磷酸化网络中的三稳态与五个正稳态](papers/catalysis-hopf-erk-arxiv/main.pdf) · [中文解读](papers/catalysis-hopf-erk-arxiv/README.zh-CN.md) | 16 | 构造显式 $(5,3)$ 三稳态见证反驳 Obatake–Shiu–Tang–Torres 猜想 5.10，并证毕完整网络 $(5,3)$ 与 $k_{\mathrm{on}}=0$ 子网 $(3,2)$ 的精确上界。 |
| 14 | [苯系烃 Clar 覆盖多项式的对数凹性无界失效与顺接系统无条件单峰性](papers/zz-unimodality-log-concavity-arxiv/main.pdf) · [中文解读](papers/zz-unimodality-log-concavity-arxiv/README.zh-CN.md) | 15 | 在梳状家族上证毕对数凹性无界失效，并无条件内核证毕全部顺接苯系物的弱单峰性（一般近环稠合体系仍开放）。 |
| 15 | [CCSD 截断耦合簇代数簇的完全交分类](papers/ccsd-complete-intersection-arxiv/main.pdf) · [中文解读](papers/ccsd-complete-intersection-arxiv/README.zh-CN.md) | 18 | 在任意特征零代数闭域上判定 $Z_{\mathrm{CCSD}}(d,v)$ 恰在 $(3,3),(3,4),(3,5),(4,4)$ 处为完全交，并给出五电子 $60\times 60$ 纤维矩阵的两枚整系数秩证书。 |
| 16 | [非平衡多步电催化中的严格全局动力学–热力学极限](papers/electrocatalysis-limits-arxiv/main.pdf) · [中文解读](papers/electrocatalysis-limits-arxiv/README.zh-CN.md) | 19 | 确立单环 Sabatier/标度上限、单环 Tafel 曲率禁行定理与 $\eta_0 = \ln 64$ 处经内核验证的双环并行正曲率逃逸见证，以及 7 步 CO₂RR/HER 选择性上限（理想动力学框架）。 |

### Tier 4 — 专项成果与严格基准（5 篇，88 页）

| # | 稿件 | 页数 | 核心科学贡献 |
|---|---|---:|---|
| 17 | [铍原子改进严格电离界（$N_c(4) \le 6$）](papers/be-ionization-arxiv/main.pdf) · [中文解读](papers/be-ionization-arxiv/README.zh-CN.md) | 24 | 以 $N$-一致常数屏蔽论证与 $+49/200$ Ha 占据余量将 Lieb 1984 界从 $8$ 收紧至 $N_c(4) \le 6$（Lean 定理相对正文中解析证明的五字段谱接口验证）。 |
| 18 | [八粒子三维 Lennard–Jones 团簇的精确全局最优性与唯一性](papers/lj8-global-optimality-arxiv/main.pdf) · [中文解读](papers/lj8-global-optimality-arxiv/README.zh-CN.md) | 18 | 证明 $C_s$ 加帽五角双锥的唯一全局最优性，能量区间宽度 $9.31\times 10^{-46}$（Lean 抽象蕴含层 + 无求解器精确有理数重放）。 |
| 19 | [二维未截断 Lennard–Jones 团簇（$N=5,6,7$）的严格全局最优性与唯一性](papers/lj2d-clusters-and-morse-arxiv/main.pdf) · [中文解读](papers/lj2d-clusters-and-morse-arxiv/README.zh-CN.md) | 12 | 借助精确谱 Gram 松弛证毕平面未截断 $(12,6)$ 团簇在 $N=5,6,7$ 时模 $\mathrm{E}(2)\times S_N$ 的全局最优性与唯一性。 |
| 20 | [二维未截断 Lennard–Jones 有限三角晶格片的壳层分解 $O(\sqrt{N})$ 表面能下界](papers/lj2d-surface-energy-arxiv/main.pdf) · [中文解读](papers/lj2d-surface-energy-arxiv/README.zh-CN.md) | 19 | 纯内核证毕固定三角格点 $a^\star\mathfrak{T}$ 上的表面能下界 $E_{\mathrm{LJ}}(T) - N e_{\mathrm{LJ}} \ge 3.9053398016173\sqrt{N} - 0.52322$（`"off_lattice": false`，离格点刚性仍开放）。 |
| 21 | [通用 $n$ 组分 NRTL 混合吉布斯自由能严格凸性的机器验证充分判据](papers/phase-eq-nrtl-arxiv/main.pdf) · [中文解读](papers/phase-eq-nrtl-arxiv/README.zh-CN.md) | 15 | 给出任意 $n$ 组分显式 $O(n^2)$ 闭式充分判据以排除分相，并附内核验证的三元三液见证说明其非必要条件。 |

各篇完整范围声明、精确 Lean 目录链接、状态标签与 `tectonic` 编译命令，详见 [`papers/README.md`](papers/README.md)。

---

## `vendor/`

[`vendor/openai-math-persistence/`](vendor/openai-math-persistence/) 是一个只读、Apache-2.0 的有界持久性证明底座，
由部分猜想工作使用，编译为 `GACPersistence` 库。复平衡全局吸引子猜想的在先工作——包括
[`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean)（MIT）——在相关目录 README 中致谢；本归档不复现也不依赖该工作。

---

## 仓库布局与构建范围

工具链：**Lean `v4.36.0`**、**Mathlib `v4.36.0`**（`fc4f59e5`）、**`chemlib@v0.5.0`**，锁定于
[`lean-toolchain`](lean-toolchain) 与 [`lake-manifest.json`](lake-manifest.json)。

根 [`lakefile.toml`](lakefile.toml) 声明四个库——`GACPersistence`、`Papers`、`Conjectures`、
`ComparatorChallenges`——且不设默认目标，因此裸 `lake build` 不构建任何东西：请显式指定模块或库。

### 可直接由根 `lakefile.toml` 构建

| 库 / 子树 | 模块 |
|---|---|
| `GACPersistence` | [`vendor/openai-math-persistence/lean`](vendor/openai-math-persistence/) |
| `Papers.*` | 全部 8 套论文 |
| `Conjectures.*` | 登记在册的猜想条目；`CoulombHKVRep.*`；`EnzymeCRNT.*`；`LJCrystallization.*`（含 `Stage5SurfaceEnergy.*`）；`RefinedBMV.Phase6R1N1.*`；`RefinedBMV.Phase6QmALT.*`；`RefinedBMV.Phase7AsymptoticAndD3M5.*`；`UniversalIonization.*`（含 `Stage7`、`Stage8Sublinear67` 与 `Stage9Unconditional67`）；`CoupledCluster.Stage10Closure.*`；`CoupledCluster.Stage11CCSD.*`；`CoupledCluster.Stage12CCdeg.*`；`MorseAnd2DLJ.*` |
| `ComparatorChallenges.*` | 8 个对照挑战 |

[`lakefile.toml`](lakefile.toml) 中 `Conjectures` 的 globs 显式枚举上述子树，因此 `lake build Conjectures`
正好编译它们。

### 独立开发工作区（不属于根构建）

以下目录是自包含的 Lean 开发工作区，各自使用非根模块顶端（例如 `import Foundation`、`import AllNCubicCore`、
`import W4_CoupledCluster`）。它们由本地 `verify.sh` 驱动、以原始 `lean` + `LEAN_PATH` 脚手架编译，**不经**根
`lakefile.toml`，并已从 `Conjectures` 的 globs 中排除。各 `verify.sh` 从脚本自身位置（`SCRIPT_DIR`）定位仓库根，
可在任意目录执行。

| 目录 | 入口命令 |
|---|---|
| `Conjectures/RefinedBMV/lean/` | 基础模块树；提供被其他工作区消费的 `.olean_ew` 构建（无本地 `verify.sh`） |
| `Conjectures/RefinedBMV/lean_alln/` | `bash verify.sh` |
| `Conjectures/RefinedBMV/lean_alln_box/` | `bash verify.sh` |
| `Conjectures/RefinedBMV/lean_alln_finite/` | 先 `bash build.sh`，再 `bash verify.sh` |
| `Conjectures/RefinedBMV/lean_alln_interior_core/` | `bash verify.sh` |
| `Conjectures/RefinedBMV/lean_alln_master/` | `bash verify.sh` |
| `Conjectures/RefinedBMV/lean_alln_sparse/` | `bash verify.sh` |
| `Conjectures/RefinedBMV/lean_phase5_r3/` | `bash verify.sh` |
| `Conjectures/RefinedBMV/lean_phase5_r5/` | `bash verify.sh` |
| `Conjectures/RefinedBMV/Phase7D3M5AllN/` | `python3 -B verify.py ../../../.lake/packages [workers]`（自包含裸模块工作区：5,100 个模块、36,844 条声明、42/42 图卡全闭合、无条件 $d=3, m=5$ 全 $n \ge 1$ 与连续谱 `AllN.lean`；严禁与 `lean/`、`lean_phase5_r3/`、`Phase7AsymptoticAndD3M5/` 共用 `LEAN_PATH`） |
| `Conjectures/RefinedBMV/phase4a_design/` | 设计原型；`bash run_lean.sh` |
| `Conjectures/RefinedBMV/phase5_design/` | 设计探针（仅 Lean 源码） |
| `Conjectures/CoupledCluster/stage10_design/lean_skeletons/` | 设计骨架（按设计含 `sorry` 占位） |
| `Conjectures/PerdewSunFx/SchurPSD/` | `bash lean/verify_all.sh`（模块顶端 `PerdewSunSchurPSD`、`PerdewSunSchurPSD6`） |
| `Conjectures/PerdewSunFx/Stage7BridgeRepair/` | Stage 7 解析桥修复独立模块（`S7DirectTailDecay`、`S7SmallScaleSplit`、`S7Assembly`）与 `replay_record.py`，基于 `SchurPSD/lean` 编译 |
| `Conjectures/PerdewSunFx/Stage7CClosure/` | `python3 -B verify.py ../../../.lake/packages -j 32`（5,212 个 Stage 7C 模块 + 25 个前置模块 = 5,237 模块、122,460 条审计声明，仅标准三公理；**100% 无条件**证毕 $C < 1.09235112$、$C/2^{1/3} < 0.86699966 < 0.867$、$F_x < 1.17390748 < 1.174$，覆盖全部 133/133 时间带、18,057/18,057 内部叶、134/134 `TailChecks`、58 个小尺度面板，以及有限秩、可数秩、迹类与紧自伴 $0 \le T \le 1$ 全部 1-RDM 类） |

这些 `verify.sh` 依赖原始工程的构建脚手架（`scripts/build_queue.sh`、`scripts/verify_axioms.sh`），本归档**未携带**。
缺失时脚本以明确诊断退出（退出码 2），而非报“文件不存在”。Lean 源码本身逐字保留。

---

## 编译与验证

```bash
# 解析依赖（首次运行会拉取锁定的 mathlib 与 chemlib）。
lake exe cache get        # 可选：若有则拉取 mathlib 预编译 olean

# 内核编译任一库中的模块
lake build Conjectures.CoupledCluster.Stage10Closure.CCGeneralClassificationComplete
```

本仓提供三个自洽的验证入口，均不依赖 `chemlib` 的 CI 工具：

1. **内核编译**——`lake build <Module>`。Lean 内核逐条核对证明与陈述类型；四个库在本工具链下可编译
   （`GACPersistence`、`Papers.*`、`Conjectures.*` 可构建子树、`ComparatorChallenges.*`）。
2. **声明锁**——[`scripts/statement_hashes.json`](scripts/statement_hashes.json) 固定了每个受审陈述文件的 SHA-256：

   ```bash
   python3 -B scripts/check_statement_hashes.py
   ```

   逐文件打印一行，仅当全部摘要一致时退出码为 `0`。
3. **审计归档**——[`docs/AUDIT_ARCHIVE.md`](docs/AUDIT_ARCHIVE.md) 是已证条目独立双盲语义审计记录的只读归档。

登记条目目录见 [`formalization.yaml`](formalization.yaml)。

---

## 许可

Apache-2.0——见 [`LICENSE`](LICENSE)。`vendor/` 下的第三方代码保留其各自上游许可（见该目录说明）。

