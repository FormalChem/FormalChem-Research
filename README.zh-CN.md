<div align="center">

# FormalChem-Research

**化学形式化研究成果的整合归档仓库（Lean 4）——论文套件、前沿猜想攻关与经典对照挑战。**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.19.0" src="https://img.shields.io/badge/chemlib-v0.19.0-6f42c1?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<sub>English: [`README.md`](README.md)。以英文页为准；两页在同一次提交内维护。</sub>

</div>

---

## 本仓库是什么

**FormalChem-Research** 是一个独立、可编译的归档仓库，把 FormalChem 项目的形式化研究成果集中到一处：
各论文的形式化套件、前沿猜想攻关，以及最小依赖的经典对照挑战。它锁定与上游平台相同的工具链与依赖版本，
根 [`lakefile.toml`](lakefile.toml) 采用 `srcDir = "lean"`（`GACPersistence` 采用 `srcDir = "vendor/openai-math-persistence/lean"`），
声明的四个库合计覆盖 **1,656 个可根构建的 Lean 模块**——`Conjectures` 1,511、`GACPersistence` 71、
`Papers` 66、`ComparatorChallenges` 8——均可在固定的 `chemlib`/`mathlib` 版本下从仓库根的干净检出直接重新编译；
[`lean/Conjectures/CoupledCluster/`](lean/Conjectures/CoupledCluster/) 下另有 277 个 Stage 1–9 根命名空间模块由
[`evidence/CoupledCluster/scripts/verify_all.sh`](evidence/CoupledCluster/scripts/verify_all.sh) 验证，
[`workspaces/`](workspaces/) 下另有 18 个自包含裸模块工作区（**12,286 个 Lean 文件**）登记于
[`registry/workspaces.json`](registry/workspaces.json)（见 [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)、
[`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) 与「仓库布局与构建范围」）。

### 三层定位

| 层级 | 仓库 | 角色 |
|---|---|---|
| 核心库 | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | 严格审核、以人把关的基础库（双盲评审）；`v0.19.0` 含 **193 个模块**、**175 条 proved 目录条目**、**3,338 条内核验证定理**与 **12 条 `Chemlib.Foundations.Premises` 声明**。其余一切都依赖它。 |
| 平台 | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | 开放、高吞吐的孵化平台，在 `chemlib@v0.19.0` 之上形式化新的化学，成熟成果再回流上游；含 **362 条 proved 条目**与 **7,328 条内核验证定理**（核心双仓合计 **537 条 proved 条目 / 10,666 条定理**），并提供 [`COORDINATION.md`](https://github.com/FormalChem/FormalChem/blob/main/COORDINATION.md)、[`roadmap/open_tasks.yaml`](https://github.com/FormalChem/FormalChem/blob/main/roadmap/open_tasks.yaml) 中的 **25 条可认领开放任务**，以及内置 [`tools/worker/`](https://github.com/FormalChem/FormalChem/tree/main/tools/worker) CLI。 |
| 研究归档 | **`FormalChem-Research`**（本仓库） | 把项目的研究交付物——论文套件、前沿猜想攻关、对照挑战——整合为一个自洽、可引用的 Lean 包（**31 条研究条目 / 1,118 条已登记声明**，锁定 `chemlib@v0.19.0`），并与独立 PDE 轨 [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) 并行。 |

这一分工对应 Lean 生态中 `mathlib ↔ 下游项目` 的关系：`chemlib` 是缓慢、经审核的基座；`FormalChem` 是
快速平台；本归档与 `FormalChem-PDE` 则承载由此产出的研究成果，便于编译、阅读与引用。公开门户为
[`FormalChem/formalchem.github.io`](https://github.com/FormalChem/formalchem.github.io)。

### 公开门户

本归档全部 **31 条研究条目**——8 篇伴随论文、15 条前沿猜想与 8 项经典对照挑战（23 条 `proved`、8 条
`statement_audited`，共 **1,118** 条已登记内核验证声明）——以及
[`lean/Conjectures/README.md`](lean/Conjectures/README.md) 中的开放猜想列表，已作为独立伴随研究档案
发布于公开门户 [`formalchem.github.io`](https://formalchem.github.io/)。

### 版本锚点

本仓库将 [`lakefile.toml`](lakefile.toml) 锁定于
[`FormalChem/chemlib@v0.19.0`](https://github.com/FormalChem/chemlib/tree/v0.19.0) 与 Lean `v4.36.0`，
以保证既有的猜想与论文在当前经审核的核心版本上原样复现。活跃的核心双仓栈（[`FormalChem/chemlib`](https://github.com/FormalChem/chemlib)
与 [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem)）以 `chemlib@v0.19.0` 为共同基线；
人类与 AI 的并发协作遵循 `FormalChem/FormalChem` 中的
[`COORDINATION.md`](https://github.com/FormalChem/FormalChem/blob/main/COORDINATION.md)，
[`roadmap/open_tasks.yaml`](https://github.com/FormalChem/FormalChem/blob/main/roadmap/open_tasks.yaml)
中的任务通过在对应开放 Issue（`#102`–`#126`）评论认领，或使用内置
[`tools/worker/`](https://github.com/FormalChem/FormalChem/tree/main/tools/worker) CLI
（`uv tool install "git+https://github.com/FormalChem/FormalChem.git#subdirectory=tools/worker"`，
随后执行 `formalchem claim acquire TASK-01`）。

---

## 状态标注约定

每个条目按其所在目录自身记录的状态标注，而非预测：

- **`proved`（已证）**——登记陈述经内核验证、零 `sorry`，且仅使用标准公理（`propext`、`Classical.choice`、`Quot.sound`）。
- **`statement_audited`（陈述已审）**——陈述已形式化并经独立复核确认为忠实且仍开放的目标，证明被有意留空（`pending_proof`）。
- **`staged`（阶段性）**——前沿攻关，内核验证了一族**已陈述**的定理或部分结果，而底层一般问题在目录所记录的若干范围内仍然开放。
- **`in-progress`（在途）**——开放猜想攻关，携带经认证的部分结果与探索性数值证书/探针；标题猜想**未**被宣称已证。

---

## `lean/Papers/` —— 形式化套件（8 套）

每套以零 `sorry` 的逐篇论文形式化在仓内归档（经 `srcDir = "lean"` 编译为 `Papers.*` 库）。完整陈述集与状态见各目录的 `README.md`；历史手稿草稿归档于 `evidence/Papers/`。

| 套件 | 主题 |
|---|---|
| [`ComplexBalancedGAC/`](lean/Papers/ComplexBalancedGAC/) | 复平衡全局吸引子猜想 |
| [`DeficiencyTheory/`](lean/Papers/DeficiencyTheory/) | 亏数零与亏数一定理 |
| [`ElectrocatalysisHER_OER/`](lean/Papers/ElectrocatalysisHER_OER/) | HER / OER 电催化微观动力学 |
| [`ElectrocatalysisScalingWall/`](lean/Papers/ElectrocatalysisScalingWall/) | 四电子 OER/ORR 的普适标度墙 |
| [`FrumkinMultistationarity/`](lean/Papers/FrumkinMultistationarity/) | Frumkin/Temkin 侧向相互作用表面网络 |
| [`NH3SynthesisDeepTheory/`](lean/Papers/NH3SynthesisDeepTheory/) | 氨合成深层理论 |
| [`NH3SynthesisMechanisms/`](lean/Papers/NH3SynthesisMechanisms/) | 氨合成机理 |
| [`NonIdealCRNT/`](lean/Papers/NonIdealCRNT/) | 非理想复平衡网络 |

---

## `lean/Conjectures/` 与 `workspaces/` —— 前沿猜想工作

### 登记在册的猜想条目

这些是从平台沿袭下来的目录条目：**14 项对其登记陈述给出了内核验证的证明或反驳，1 项为已审的开放陈述。**
各条目的定理数与完整细节见 [`lean/Conjectures/README.zh-CN.md`](lean/Conjectures/README.zh-CN.md)（英文 [`lean/Conjectures/README.md`](lean/Conjectures/README.md)）。

| 条目 | 领域 | 状态 |
|---|---|---|
| [`UniversalIonization/`](lean/Conjectures/UniversalIonization/) | QuantumChemistry | `proved`（登记陈述）——另见下方阶段性的 `Stage7/`、`Stage8*/` |
| [`ElectrocatalysisGlobalLimits/`](lean/Conjectures/ElectrocatalysisGlobalLimits/) | Electrochemistry | `proved` |
| [`LowerEndotacticPersistence/`](lean/Conjectures/LowerEndotacticPersistence/) | Kinetics | `proved` |
| [`PerdewSunFx/`](lean/Conjectures/PerdewSunFx/) | QuantumChemistry | `proved` |
| [`LJ8GlobalMin/`](lean/Conjectures/LJ8GlobalMin/) | Structure | `proved` |
| [`BeIonization/`](lean/Conjectures/BeIonization/) | QuantumChemistry | `proved` |
| [`MullerQ2Atomic/`](lean/Conjectures/MullerQ2Atomic/) | QuantumChemistry | `proved` |
| [`MorseAnd2DLJ/`](lean/Conjectures/MorseAnd2DLJ/) | Structure | `proved`（登记 + `Morse8Lean/` **100% 无条件证毕 $M_8(3.0)$**）——另见下方 `evidence/MorseAnd2DLJ/m8_engine/` |
| [`CatalysisHopfERK/`](lean/Conjectures/CatalysisHopfERK/) | Kinetics | `proved` |
| [`PhaseEqThermo/`](lean/Conjectures/PhaseEqThermo/) | Thermodynamics | `proved` |
| [`FancherHorowitz/`](lean/Conjectures/FancherHorowitz/) | StatisticalMechanics | `proved` |
| [`Mohar/`](lean/Conjectures/Mohar/) | Structure | `proved` |
| [`ZZUnimodality/`](lean/Conjectures/ZZUnimodality/) | OrganicAndInorganic | `proved` |
| [`ComplexBalancedGAC.lean`](lean/Conjectures/ComplexBalancedGAC.lean) | Kinetics | `proved`（经 `lean/Papers/ComplexBalancedGAC` 适配器） |
| [`SquareLatticeSAW.lean`](lean/Conjectures/SquareLatticeSAW.lean) | PolymerAndSoftMatter | `statement_audited`（哈希锁定的开放目标） |

### 前沿攻关（扩展）

在登记目录之外，本归档还收录以下前沿攻关。它们是如实的在途工作：经内核验证的 Lean 模块只证明其所陈述的定理，
而标题开放问题在各目录所记录的范围内仍然开放。

| 攻关 | 状态 | 概述 |
|---|---|---|
| [`CoulombHKVRep/`](lean/Conjectures/CoulombHKVRep/) | `staged` | 三维库仑体系的定量 Hohenberg–Kohn 稳定性与 Sobolev 域 $v$-可表示性。内核验证的 Lean 4 证书套件（9 个核心模块、114 个公开声明，仅标准公理，`-DwarningAsError=true`），附手稿与纯 CPU 数值脚本；连续 PDE 支柱在独立的伴随仓库中形式化；一般 $N$-可表示范围按目录分类仍开放。 |
| [`RefinedBMV/`](lean/Conjectures/RefinedBMV/) | `in-progress` | 精细 Bessis–Moussa–Villani 下界猜想（Open Quantum Problems 40）。为结构性与部分结果提供经认证的 Lean 4 模块——[`Phase6QmALT/`](lean/Conjectures/RefinedBMV/Phase6QmALT/)、[`Phase6R1N1/`](lean/Conjectures/RefinedBMV/Phase6R1N1/)、[`Phase7AsymptoticAndD3M5/`](lean/Conjectures/RefinedBMV/Phase7AsymptoticAndD3M5/)（11 个模块，覆盖 $d=3$、$m=5$ 的仿射约化、极小点落在下端点，以及 $\sigma \ge \mathrm{diag\ prod}$ 下的无条件不等式），以及独立工作区 [`workspaces/RefinedBMV/Phase7D3M5AllN/`](workspaces/RefinedBMV/Phase7D3M5AllN/)（5,100 个模块、36,844 条声明，仅标准公理，42/42 边界图卡全证毕：**无条件**证毕 $d=3, m=5$ 复 Hermitian PSD **全部正整数 $n \ge 1$** 及 **$m=5$ 连续谱极限**，导出零假设顶层定理 `quinticClaims`、`conjectureE_d3_all_n_5`、`conjectureL_d3_all_n_5`、`conjectureL_d3_5_all_n` 与 `continuum_d3_m5`）——大量纯 CPU 精确证书，以及一份详尽研究报告；$d=3, m=5$ 以外的一般 $(d,m)$ 情形仍开放。 |
| [`CoupledCluster/`](lean/Conjectures/CoupledCluster/) | `proved`（登记陈述） | 耦合簇工作：277 个根层 `CC*.lean` 支撑模块（真实分子分支追踪与积分证书，由 [`evidence/CoupledCluster/scripts/verify_all.sh`](evidence/CoupledCluster/scripts/verify_all.sh) 验证）、[`Stage10Closure/`](lean/Conjectures/CoupledCluster/Stage10Closure/) 中 CCD 完全交分类（33 个生产模块）、[`Stage11CCSD/`](lean/Conjectures/CoupledCluster/Stage11CCSD/) 中 CCSD 完全交分类（42 个模块，`Audit.lean` 打印公理基），以及 [`Stage12CCdeg/`](lean/Conjectures/CoupledCluster/Stage12CCdeg/)（17 个可根构建模块、390 条声明，仅标准公理：CCSD 图根数约化、`CCdeg(3,3)=3`、`(3,4)` 首项非正则、不可约分量数 `(1,1,1,2)`、CCD `(4,4)` 反例 `2 ≠ 73` 区分 `naiveFultonCICCdeg` 与 `CCdeg`、150 条整数恒等式平面 $L\subset Z(4,10)$，以及面向特征零 $b=8$ $4060\times 4060$ Pfaffian 切片证书的条件化桥接）。[`workspaces/CoupledCluster/stage10_design/`](workspaces/CoupledCluster/stage10_design/) 下的设计骨架按设计含 `sorry` 占位，不属于已验证的闭合结果。 |
| [`workspaces/PerdewSunFx/SchurPSD/`](workspaces/PerdewSunFx/SchurPSD/) | `proved` | 精确交换紧界套件，由 `SchurPSD/lean/` 下 48 个模块（34 个冻结基线 + 14 个连续分析桥）、[`workspaces/PerdewSunFx/Stage7BridgeRepair/`](workspaces/PerdewSunFx/Stage7BridgeRepair/) 与 [`workspaces/PerdewSunFx/Stage7CClosure/`](workspaces/PerdewSunFx/Stage7CClosure/) 组成（**5,237 个 Lean 4.36.0 模块** = 25 个前置模块 + 5,212 个 Stage 7C 模块、**122,460 条审计声明**，零 `sorry`/`native_decide`/`ofReduceBool`，仅标准三公理）：**100% 无条件**内核证毕 $C < 1.09235112$、$C/2^{1/3} < 0.86699966 < 0.867$、$F_x < 1.17390748 < 1.174$（闭合 Lewin–Lieb–Seiringer 至 $C_1$ 间隙的 $99.660\%$），完整覆盖全部 **133/133 时间带**、**18,057/18,057 内部叶**、**134/134 `TailChecks` 尾区间**与 **58 个小尺度面板**（基于直接非正性与 80 位带符号径向/变阶 Lobatto 面板，截断 `64`），并由 `TraceClass.lean` 与 `UnconditionalTraceClass.lean` 无条件推广至全部有限秩（`FiniteRankRDM N`）、可数秩（`CountableRankRDM`）、迹类（`TraceClassRDM`）及 $L^2(\mathbb{R}^3,\mathbb{C})$ 上紧与迹类正自伴算子 $0 \le T \le 1$。另行独立运行的非 Lean 定向舍入 C++17/`Arb` 搜索纪录为 $C \le 1.0922910773$（$C/2^{1/3} \le 0.8669520026$、$F_x \le 1.173843$）。Lane–Emden $n=3$ 锐常数 $C_1 \approx 1.0918172$ 的可达性、SCAN 逐点局部不等式 $F_x(\mathbf{r}) \le 1.174$ 及多体间接库仑 Lieb–Oxford 常数仍开放。 |
| [`MorseAnd2DLJ/Morse8Lean/`](lean/Conjectures/MorseAnd2DLJ/Morse8Lean/) | `proved` | 三维未截断八粒子 Morse 团簇 $M_8(3.0)$ 全局最优性与唯一性（模 $\mathrm{E}(3) \times S_8$）的 **100% 无条件 Lean 4.36.0 内核证明**（`Morse8.unique_unconditional`，$D_{2d}$ 扭棱锲形体 `Morse8.criticalPoint`，$E_8 < -22.04290079$；共 **9,280 个模块**［86 个核心源码 + 9,194 个生成模块］、**2,253,101 条内核声明**、**336,127 条导出定理**、**2,300,620 个传递依赖**，覆盖全部 **40/40** 七点图 `seven_floor` 与 **436/436** 八点弱对图［425 直接排除 + 10 高次删除 + 1 候选局部化 `graph_390`］、**56,426** 枚二次证书［八粒子 $57\times 57$ 共 55,908 枚 + 七粒子 $43\times 43$ 共 518 枚］、**54,737** 次对称复用、$R = 15/512$ 上 32 切片积分 Hessian 证书，公理严格限于 `[propext, Classical.choice, Quot.sound]`，零 `sorry`/`native_decide`/`ofReduceBool`/`unsafe`/`partial`，完整审计见 [`phase15_kernel.log`](evidence/MorseAnd2DLJ/logs/phase15_kernel.log)；仓库归档 83 个手写核心源码、生成脚本、388 份 JSON 与审计日志，完整 9,280 模块再生需外部 `morse3d` 证书归档并运行 `verify.py --archives ... --clusters ...`；配套论文见 [`manuscripts/morse8-global-optimality-arxiv/main.pdf`](manuscripts/morse8-global-optimality-arxiv/main.pdf) 与 [中文解读](manuscripts/morse8-global-optimality-arxiv/README.zh-CN.md)）。$M_8(6.0)$ 的无条件全局最优性与精确相变点 $\rho_c \in (3,6)$ 仍开放。 |
| [`evidence/MorseAnd2DLJ/m8_engine/`](evidence/MorseAnd2DLJ/m8_engine/) | 支撑 | 支撑 Morse 与二维 Lennard-Jones 全局极小工作的验证引擎（分离 / 计数 / SDP / 分支定界，附 Lean 可靠性内核）。 |
| [`UniversalIonization/Stage7/`、`Stage8*/`](lean/Conjectures/UniversalIonization/) | `staged` | 向仍开放的原子电离界 $N_c(Z) \le Z+1$ 推进。[`Stage8Sublinear67/`](lean/Conjectures/UniversalIonization/Stage8Sublinear67/) 携带经认证的显式亚线性排除界 $N > Z + 180\,Z^{8/9}$；对所有 $Z$ 的一般界仍开放。 |

### 新并入旗舰成果（可从根构建）

| 成果 | 状态 | 概述 |
|---|---|---|
| [`LJCrystallization/`](lean/Conjectures/LJCrystallization/) | `proved` | 二维未截断物理 $(12,6)$ Lennard-Jones 结晶，附一维闭式伴随定理。33 个生产 Lean 4 模块（26,728 行）、1,488 个公开定理、10/10 无条件顶层签名，仅标准公理，`-DwarningAsError=true`，零 `ofReduceBool`。 |
| [`LJCrystallization/Stage5SurfaceEnergy/`](lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/) | `proved` | 6 个模块，给出最优三角格点有限片在未截断二维 Lennard-Jones 势下表面能的精确壳层 $O(\sqrt{N})$ 下界：对固定格点上的任意有限 $T$，$E_{\mathrm{LJ}}(T) - N e_{\mathrm{LJ}} \ge 3.9053398016173\sqrt{N} - 0.52322$，在 $N=1$ 处精确到 $3.68\times10^{-6}$。审计记录固定 `"off_lattice": false`；没有给出离格点或三维结论。 |
| [`UniversalIonization/Stage9Unconditional67/`](lean/Conjectures/UniversalIonization/Stage9Unconditional67/) | `proved` | 15 个模块证明：对每个整数 $Z \ge 1$，$N_c(Z) \le Z + 160\,Z^{6/7}$，不依赖任何解析假设——主声明只取 `Z : ℕ` 与 `1 ≤ Z`，其传递闭包的公理并集恰为 `propext`、`Classical.choice`、`Quot.sound`。 |
| [`CoupledCluster/Stage11CCSD/`](lean/Conjectures/CoupledCluster/Stage11CCSD/) | `proved` | 42 个模块：对任意特征零代数闭域上的所有 $3 \le d \le v$，判定 CCSD 截断簇恰在 $(3,3)$、$(3,4)$、$(3,5)$、$(4,4)$ 处为完全交，并给出五电子纤维矩阵的两个整系数秩证书。 |
| [`EnzymeCRNT/`](lean/Conjectures/EnzymeCRNT/) | `proved` | 解决酶催化 CRNT 中 Joshi–Nguyen 猜想 9.1 与 Vassena 猜想 3.1。85 个证明模块（267,980 行），零自定义公理，公理闭包为 `{propext, Classical.choice, Quot.sound}`。 |
| [`ZZUnimodality/UnconditionalCatacondensed/`](lean/Conjectures/ZZUnimodality/UnconditionalCatacondensed/) | `proved` | 全部顺接（catacondensed）苯系物 Clar（Zhang–Zhang）覆盖多项式弱单峰性的零假设无条件定理（`catacondensed_zzPoly_unimodal_unconditional`，无顶点数上限）。95 个可根构建 Lean 4.36.0 模块（在 `Conjectures.ZZUnimodality.Main` 下共 1,745 个环境常量、1,713 个经公理审计的非 `unsafe` 常量，仅标准公理），在内核中完整证毕两条既有冻结假设（全部 18 面板 / 9,727 单元格 `BlockEnclosureCertificateHolds` 与 `LVZGeneralTheorem56`）。一般近环稠合（pericondensed）苯系物单峰性仍开放。 |
| [`FancherHorowitz/FixedWDAndSI1/`](lean/Conjectures/FancherHorowitz/FixedWDAndSI1/) | `proved` | 扩展 `FancherHorowitz/` 的固定 $(W,d)$ 结构定理与内核验证 SI-1 支配证书：15 个可根构建 Lean 4.36.0 文件（总入口 `FixedWDAndSI1.lean`、13 个模块与 `Audit.lean`；1,263 行、94 条源码公开定理、17 条私有辅助定理、59 条公开定义，经 `Lean.collectAxioms` 仅标准公理，零 `native_decide`）。证毕 Gibbs 多重集类分解（`F_vec_eq_sum_classMass`）、$|C| \ge 2$ 非唯一类非顶点定理（`not_mem_extremePoints_of_class_card_ge_two`、`not_isVertex_of_class_card_ge_two`）、对数线性射线面平均极限（`tendsto_F_vec_faceAverage`、`faceAverage_mem_convexHull_of_one_class`）、类充分门限与无条件 $\mathcal{U}=\mathcal{F} \implies \mathrm{C}$（`conjectureC_of_classwise_mod_const`、`conjectureC_of_all_unique`）、逐根严格支配与多重集暴露精确等价（`strict_family_iff_per_root`、`isDominant_iff_exposed`），以及五张图全部 642/642 条逐根 SI-1 内核整数证书（`perRootSI1_642`）。一般 $N \ge 5$ 图的固定 $(W,d)$ 猜想 C 与一般 $N \ge 6$ 图的 SI 定理 1 仍开放。 |

---

## `lean/ComparatorChallenges/` —— 经典对照陈述（8 套）

最小依赖的经典陈述，外部读者无需 `chemlib` 即可独立重证：**1 项已证，7 项陈述已审。**
见 [`lean/ComparatorChallenges/README.zh-CN.md`](lean/ComparatorChallenges/README.zh-CN.md)（英文 [`lean/ComparatorChallenges/README.md`](lean/ComparatorChallenges/README.md)）。

---

## `manuscripts/` —— arXiv 投稿级稿件（21 篇）

[`manuscripts/`](manuscripts/) 为上述每项前沿猜想工作收录一篇已编译的完整稿件：**共 21 个 PDF、437 页**，
每篇在同一目录内附带 LaTeX 源文件（`main.tex`、参考文献、配图源文件或绘图数据）以及独立的中文深度解读
（`README.zh-CN.md`）。每个包单独用 `tectonic` 即可复现编译，不含任何 TeX 构建中间产物。这里是论文成稿，
不是 Lean 形式化层——形式化套件位于 `lean/Papers/`、`lean/Conjectures/` 与 `workspaces/`。

以下按科学问题体量、理论广度与形式化完整度将 21 篇稿件组织为四个梯队。逐篇范围边界、Lean 目录入口与构建说明见索引
[`manuscripts/README.md`](manuscripts/README.md)。

### Tier 1 — 旗舰突破（2 篇，56 页）

| # | 稿件 | 页数 | 核心科学贡献 |
|---|---|---:|---|
| 1 | [二维未截断 Lennard–Jones (12,6) 势的零间隙结晶定理](manuscripts/lj2d-crystallization-arxiv/main.pdf) · [中文解读](manuscripts/lj2d-crystallization-arxiv/README.zh-CN.md) | 37 | 纯 Lean 4.36.0 内核证明（零外部数值预言机）：在 Colbrook 独立给出的体能量与热力学极限突破基础上，证毕三角格点 $a^\star A_2$ 的无条件严格周期唯一性以及有限 $N$ 局部、统计与 Palm 结晶。 |
| 2 | [全局 Perdew–Sun 精确交换上界（$F_x < 1.174$ 与 $C/2^{1/3} < 0.867$）](manuscripts/perdew-sun-exact-exchange-arxiv/main.pdf) · [中文解读](manuscripts/perdew-sun-exact-exchange-arxiv/README.zh-CN.md) | 19 | 5,237 个 Lean 4.36.0 模块全内核无条件证毕 $C < 1.09235112$（$C/2^{1/3} < 0.867 \implies F_x < 1.174$），覆盖全部有限秩、可数秩、迹类与紧自伴单粒子密度矩阵 $0 \le T \le 1$（正文逐项对照 Ye Li 2026-12 预印本 `arXiv:2612.19596v2`）。 |

### Tier 2 — 重大猜想解决与基础理论进展（5 篇，129 页）

| # | 稿件 | 页数 | 核心科学贡献 |
|---|---|---:|---|
| 3 | [任意维下端向反应网络的有界轨迹一致持久性](manuscripts/lower-endotactic-persistence-arxiv/main.pdf) · [中文解读](manuscripts/lower-endotactic-persistence-arxiv/README.zh-CN.md) | 21 | 在先验轨迹上界下对任意维度 $d \ge 1$ 建立对初态、速率历程与时间一致的物种持久下界，并构造 7 反应有限时间爆破反例证明该上界条件不可去除。 |
| 4 | [Mohar 中位数特征值猜想的完整解决与定量谱隙](manuscripts/mohar-median-eigenvalues-arxiv/main.pdf) · [中文解读](manuscripts/mohar-median-eigenvalues-arxiv/README.zh-CN.md) | 19 | 对全部最大度 $\le d$（$d \ge 2$）有限图证毕 $|\lambda_h|,|\lambda_\ell| \le \sqrt{d-1}$，反驳平均度松弛版本，并给出定量谱隙（$d=11$ 依赖于不存在 10 阶射影平面）。 |
| 5 | [三维库仑体系的定量 Hohenberg–Kohn 反演与纯态 $v$-可表示性](manuscripts/coulomb-hk-vrep-arxiv/main.pdf) · [中文解读](manuscripts/coulomb-hk-vrep-arxiv/README.zh-CN.md) | 60 | 建立响应算子本质谱理论、三维环面 $\mathbb{T}^3$ 上的全局系综 $v$-可表示性及两电子单态纯态微分同胚（连续 PDE 核心在正文中解析证明，配套阶段性 Lean 证书套件）。 |
| 6 | [酶催化化学反应网络理论两项公开猜想的机器验证解答](manuscripts/enzyme-crnt-arxiv/main.pdf) · [中文解读](manuscripts/enzyme-crnt-arxiv/README.zh-CN.md) | 13 | 内核完整证毕任意环长的 Joshi–Nguyen 猜想 9.1 与无质量作用约束的全 16 参数双无效循环 Vassena 猜想 3.1。 |
| 7 | [精细 BMV 下界猜想在 $d=3, m=5$ 全阶数 $n \ge 1$ 及五次连续极限的无条件证明](manuscripts/refined-bmv-d3-m5-all-n-arxiv/main.pdf) · [中文解读](manuscripts/refined-bmv-d3-m5-all-n-arxiv/README.zh-CN.md) | 16 | 5,100 个 Lean 4.36.0 模块无条件证毕 $d=3, m=5$ 全正整数阶 $n \ge 1$ 及五次连续极限的精细 BMV 下界不等式，覆盖全部 $3\times 3$ 复 Hermitian 与半正定矩阵对。 |

### Tier 3 — 重要专题突破与通用方法（9 篇，164 页）

| # | 稿件 | 页数 | 核心科学贡献 |
|---|---|---:|---|
| 8 | [物理自旋 $q=2$ 下 Müller 下界猜想的显式反例](manuscripts/muller-q2-atomic-arxiv/main.pdf) · [中文解读](manuscripts/muller-q2-atomic-arxiv/README.zh-CN.md) | 22 | 构造覆盖全部 $Z \ge 933\,035\,176\,847$ 的类氖单核原子反例、CHF 双侧连续反证及锐指数 $\alpha_c = 1/2$（连续算子链在正文解析证明，有限维不等式层经 Lean 内核检验）。 |
| 9 | [三维八粒子 Morse 团簇（$\rho = 3$）全局最优性与唯一性的全内核证明](manuscripts/morse8-global-optimality-arxiv/main.pdf) · [中文解读](manuscripts/morse8-global-optimality-arxiv/README.zh-CN.md) | 24 | 9,280 个模块全内核无条件证毕 $D_{2d}$ 扭棱锲形体的全局唯一最优性，含 56,426 枚二次证书（完整再生需外部 `morse3d` 归档）。 |
| 10 | [CCD 截断耦合簇代数簇的完全交分类](manuscripts/coupled-cluster-ccd-classification-arxiv/main.pdf) · [中文解读](manuscripts/coupled-cluster-ccd-classification-arxiv/README.zh-CN.md) | 17 | 完整分类 $4 \le d \le v$ 的 $Z(d,v)$ 完全交性，无条件确定临界情形 $Z(4,11)$ 及其形式 Fulton–Segre 差和 $93\cdot 2^{35}-1$、给出四次 CCSD 分岔边界，并界定五电子边界（$Z(5,11)$ 在任意特征零域上可约，在 $\mathbb{C}$ 上非等维，分量维数 $80,80,79$）。 |
| 11 | [Fancher–Horowitz 非平衡响应猜想的尖锐阈值与伴随三线性对偶](manuscripts/fancher-horowitz-tur-arxiv/main.pdf) · [中文解读](manuscripts/fancher-horowitz-tur-arxiv/README.zh-CN.md) | 19 | 证毕 $N \le 4$ 与无 $K_4$-子式图的纯速率猜想并反驳 $N \ge 5$，扩展固定 $(W,d)$ 结构定理及五张图 642/642 条内核验证的逐根 SI-1 证书。 |
| 12 | [对一切核电荷的无条件显式渐近中性界 $N_c(Z) \le Z + 160\,Z^{6/7}$](manuscripts/universal-ionization-67-arxiv/main.pdf) · [中文解读](manuscripts/universal-ionization-67-arxiv/README.zh-CN.md) | 14 | 零假设、仅标准三公理的 Lean 4 证明，对全部核电荷 $Z \ge 1$ 确立显式超额界 $N_c(Z) \le Z + 160\,Z^{6/7}$。 |
| 13 | [完整 ERK 双位点磷酸化网络中的三稳态与五个正稳态](manuscripts/catalysis-hopf-erk-arxiv/main.pdf) · [中文解读](manuscripts/catalysis-hopf-erk-arxiv/README.zh-CN.md) | 16 | 构造显式 $(5,3)$ 三稳态见证反驳 Obatake–Shiu–Tang–Torres 猜想 5.10，并证毕完整网络 $(5,3)$ 与 $k_{\mathrm{on}}=0$ 子网 $(3,2)$ 的精确上界。 |
| 14 | [苯系烃 Clar 覆盖多项式的对数凹性无界失效与顺接系统无条件单峰性](manuscripts/zz-unimodality-log-concavity-arxiv/main.pdf) · [中文解读](manuscripts/zz-unimodality-log-concavity-arxiv/README.zh-CN.md) | 15 | 在梳状家族上证毕对数凹性无界失效，并无条件内核证毕全部顺接苯系物的弱单峰性（一般近环稠合体系仍开放）。 |
| 15 | [CCSD 截断耦合簇代数簇的完全交分类](manuscripts/ccsd-complete-intersection-arxiv/main.pdf) · [中文解读](manuscripts/ccsd-complete-intersection-arxiv/README.zh-CN.md) | 18 | 在任意特征零代数闭域上判定 $Z_{\mathrm{CCSD}}(d,v)$ 恰在 $(3,3),(3,4),(3,5),(4,4)$ 处为完全交，并给出五电子 $60\times 60$ 纤维矩阵的两枚整系数秩证书。 |
| 16 | [非平衡多步电催化中的严格全局动力学–热力学极限](manuscripts/electrocatalysis-limits-arxiv/main.pdf) · [中文解读](manuscripts/electrocatalysis-limits-arxiv/README.zh-CN.md) | 19 | 确立单环 Sabatier/标度上限、单环 Tafel 曲率禁行定理与 $\eta_0 = \ln 64$ 处经内核验证的双环并行正曲率逃逸见证，以及 7 步 CO₂RR/HER 选择性上限（理想动力学框架）。 |

### Tier 4 — 专项成果与严格基准（5 篇，88 页）

| # | 稿件 | 页数 | 核心科学贡献 |
|---|---|---:|---|
| 17 | [铍原子改进严格电离界（$N_c(4) \le 6$）](manuscripts/be-ionization-arxiv/main.pdf) · [中文解读](manuscripts/be-ionization-arxiv/README.zh-CN.md) | 24 | 以 $N$-一致常数屏蔽论证与 $+49/200$ Ha 占据余量将 Lieb 1984 界从 $8$ 收紧至 $N_c(4) \le 6$（Lean 定理相对正文中解析证明的五字段谱接口验证）。 |
| 18 | [八粒子三维 Lennard–Jones 团簇的精确全局最优性与唯一性](manuscripts/lj8-global-optimality-arxiv/main.pdf) · [中文解读](manuscripts/lj8-global-optimality-arxiv/README.zh-CN.md) | 18 | 证明 $C_s$ 加帽五角双锥的唯一全局最优性，能量区间宽度 $9.31\times 10^{-46}$（Lean 抽象蕴含层 + 无求解器精确有理数重放）。 |
| 19 | [二维未截断 Lennard–Jones 团簇（$N=5,6,7$）的严格全局最优性与唯一性](manuscripts/lj2d-clusters-and-morse-arxiv/main.pdf) · [中文解读](manuscripts/lj2d-clusters-and-morse-arxiv/README.zh-CN.md) | 12 | 借助精确谱 Gram 松弛证毕平面未截断 $(12,6)$ 团簇在 $N=5,6,7$ 时模 $\mathrm{E}(2)\times S_N$ 的全局最优性与唯一性。 |
| 20 | [二维未截断 Lennard–Jones 有限三角晶格片的壳层分解 $O(\sqrt{N})$ 表面能下界](manuscripts/lj2d-surface-energy-arxiv/main.pdf) · [中文解读](manuscripts/lj2d-surface-energy-arxiv/README.zh-CN.md) | 19 | 纯内核证毕固定三角格点 $a^\star\mathfrak{T}$ 上的表面能下界 $E_{\mathrm{LJ}}(T) - N e_{\mathrm{LJ}} \ge 3.9053398016173\sqrt{N} - 0.52322$（`"off_lattice": false`，离格点刚性仍开放）。 |
| 21 | [通用 $n$ 组分 NRTL 混合吉布斯自由能严格凸性的机器验证充分判据](manuscripts/phase-eq-nrtl-arxiv/main.pdf) · [中文解读](manuscripts/phase-eq-nrtl-arxiv/README.zh-CN.md) | 15 | 给出任意 $n$ 组分显式 $O(n^2)$ 闭式充分判据以排除分相，并附内核验证的三元三液见证说明其非必要条件。 |

各篇完整范围声明、精确 Lean 目录链接、状态标签与 `tectonic` 编译命令，详见 [`manuscripts/README.md`](manuscripts/README.md)。

---

## `vendor/`

[`vendor/openai-math-persistence/`](vendor/openai-math-persistence/) 是一个只读、Apache-2.0 的有界持久性证明底座，
由部分猜想工作使用，编译为 `GACPersistence` 库。复平衡全局吸引子猜想的在先工作——包括
[`marpaia/crnt-lean`](https://github.com/marpaia/crnt-lean)（MIT）——在相关目录 README 中致谢；本归档不复现也不依赖该工作。

---

## 仓库布局与构建范围

工具链：**Lean `v4.36.0`**、**Mathlib `v4.36.0`**（`fc4f59e5`）、**`chemlib@v0.19.0`**（`edecf69b`），锁定于
[`lean-toolchain`](lean-toolchain) 与 [`lake-manifest.json`](lake-manifest.json)。

本仓库采用八层顶层布局——[`lean/`](lean/)、[`workspaces/`](workspaces/)、[`manuscripts/`](manuscripts/)、
[`evidence/`](evidence/)、[`registry/`](registry/)、[`scripts/`](scripts/)、[`docs/`](docs/) 与 [`vendor/`](vendor/)——消除大小写不敏感文件系统上的路径冲突，同时保持全部 Lean 模块名与 19 份陈述文件的 SHA-256 摘要逐字节不变。完整设计见 [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)。

根 [`lakefile.toml`](lakefile.toml) 为 `Papers`、`Conjectures`、`ComparatorChallenges` 设置 `srcDir = "lean"`，
声明四个库（`GACPersistence`、`Papers`、`Conjectures`、`ComparatorChallenges`）且设置 `defaultTargets = []`，
因此裸 `lake build` 不构建任何目标：请显式指定模块或库，或运行 [`scripts/build_all.sh`](scripts/build_all.sh)。

### 可直接由根 `lakefile.toml` 构建（1,656 个模块）

| 库 | 源码路径 | 模块 |
|---|---|---|
| `GACPersistence` | [`vendor/openai-math-persistence/lean`](vendor/openai-math-persistence/) | 71 个第三方持久性模块 |
| `Papers.*` | [`lean/Papers/`](lean/Papers/) | 全部 8 套论文（66 个模块） |
| `Conjectures.*` | [`lean/Conjectures/`](lean/Conjectures/) | 1,511 个模块：登记在册的猜想条目；`CoulombHKVRep.*`；`EnzymeCRNT.*`；`LJCrystallization.*`（含 `Stage5SurfaceEnergy.*`）；`RefinedBMV.Phase6R1N1.*`；`RefinedBMV.Phase6QmALT.*`；`RefinedBMV.Phase7AsymptoticAndD3M5.*`；`UniversalIonization.*`（含 `Stage7`、`Stage8Sublinear67` 与 `Stage9Unconditional67`）；`CoupledCluster.Stage10Closure.*`；`CoupledCluster.Stage11CCSD.*`；`CoupledCluster.Stage12CCdeg.*`；`MorseAnd2DLJ.*` |
| `ComparatorChallenges.*` | [`lean/ComparatorChallenges/`](lean/ComparatorChallenges/) | 8 个对照挑战 |

[`lakefile.toml`](lakefile.toml) 中 `Conjectures` 的 globs 显式枚举上述子树，因此 `lake build Conjectures`
正好编译它们。[`lean/Conjectures/CoupledCluster/`](lean/Conjectures/CoupledCluster/) 下的 277 个 Stage 1–9 顶层模块（`CC*.lean`）由 [`evidence/CoupledCluster/scripts/verify_all.sh`](evidence/CoupledCluster/scripts/verify_all.sh) 单独增量编译与公理审计。

### 独立工作区（`workspaces/`，不属于根 Lake 构建）

使用非根（无前缀）模块顶端的自包含 Lean 开发工作区统一位于 [`workspaces/`](workspaces/)，并在 [`registry/workspaces.json`](registry/workspaces.json) 中登记，以隔离的 `LEAN_PATH` 独立编译，不经根 `lakefile.toml`：

| 工作区 | 入口命令（在仓库根目录执行） |
|---|---|
| [`workspaces/PerdewSunFx/Stage7CClosure/`](workspaces/PerdewSunFx/Stage7CClosure/) | `PYTHONDONTWRITEBYTECODE=1 python3 -B workspaces/PerdewSunFx/Stage7CClosure/verify.py .lake/packages`（5,237 个模块 = 25 个前置模块 + 5,212 个 Stage 7C 模块、122,460 条审计声明，仅标准三公理） |
| [`workspaces/PerdewSunFx/SchurPSD/`](workspaces/PerdewSunFx/SchurPSD/) | `bash workspaces/PerdewSunFx/SchurPSD/lean/verify_all.sh --log .lake/schur-audit.log`（48 模块工作区；另附 `verify_stage6_bridge.sh` 与 `verify_stage6_cert.sh`） |
| [`workspaces/PerdewSunFx/Stage7BridgeRepair/`](workspaces/PerdewSunFx/Stage7BridgeRepair/) | `PYTHONDONTWRITEBYTECODE=1 python3 -B workspaces/PerdewSunFx/Stage7BridgeRepair/replay_record.py evidence/PerdewSunFx/SchurPSD/stage6_track_6a_break_0867/record_cert_0867.json` |
| [`workspaces/RefinedBMV/Phase7D3M5AllN/`](workspaces/RefinedBMV/Phase7D3M5AllN/) | `PYTHONDONTWRITEBYTECODE=1 python3 -B workspaces/RefinedBMV/Phase7D3M5AllN/verify.py .lake/packages`（5,100 个模块、36,844 条声明、42/42 边界图卡全闭合；与 `workspaces/RefinedBMV/lean*` 使用互斥的隔离 `LEAN_PATH`） |
| [`workspaces/RefinedBMV/`](workspaces/RefinedBMV/)（`lean/` … `lean_phase5_r5/`） | `PYTHONDONTWRITEBYTECODE=1 python3 -B workspaces/RefinedBMV/verify.py {core,r3,r5-sample,r5,alln}`（`lean*` 工作区统一运行脚本；各子目录的独立 `verify.sh` 亦登记于 [`registry/workspaces.json`](registry/workspaces.json)） |
| [`workspaces/RefinedBMV/phase4a_design/`](workspaces/RefinedBMV/phase4a_design/)、[`phase5_design/`](workspaces/RefinedBMV/phase5_design/) | 设计原型（`bash workspaces/RefinedBMV/phase4a_design/run_lean.sh PackedIdentity`）与纯源码探针 |
| [`workspaces/CoupledCluster/stage10_design/`](workspaces/CoupledCluster/stage10_design/) | 设计阶段骨架（`lean_skeletons/`，按设计含 `sorry` 占位） |

---

## 编译与验证

仓库级验证脚本已完整随仓提供于 [`scripts/`](scripts/)。完整复现步骤（含重型根验证器与外部证书归档说明）见 [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md)。

```bash
# 1. 拉取锁定依赖（可选：若有则获取 mathlib 预编译 olean）。
lake exe cache get

# 2. 校验全部 19 份声明锁 SHA-256 摘要（仅依赖 Python 标准库）。
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py

# 3. 执行仓库结构完整性检查（注册表路径、大小写冲突、相对链接、PDF 与 TeX 中间文件）。
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms

# 4. 构建全部四个根 Lake 库（或使用 `lake build <Module>` 单独编译）。
bash scripts/build_all.sh

# 5. 对全部 1,118 条登记声明执行 Lean 实时公理审计。
scripts/verify_axioms.sh --all-registered
```

每次推送到 `main` 以及每个面向 `main` 的拉取请求，都会由 CI
（[`.github/workflows/ci.yml`](.github/workflows/ci.yml)，Python 3.12 + `pyyaml`）运行
`python3 -B scripts/check_statement_hashes.py` 与
`python3 -B scripts/check_repo.py --skip-axioms`。这些检查校验 19 份声明锁摘要、31 个目录条目与
独立工作区引用的注册表路径、21 份手稿 PDF 且不含 TeX 中间产物、大小写冲突、相对链接以及 Lake
`srcDir` 条目；实时公理审计仍作为独立的本地步骤。

关键文档、脚本与注册表：

1. **架构与复现指南**——[`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) 与 [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md)。
2. **可执行验证脚本**——[`scripts/check_statement_hashes.py`](scripts/check_statement_hashes.py)、[`scripts/check_repo.py`](scripts/check_repo.py)、[`scripts/verify_axioms.sh`](scripts/verify_axioms.sh)、[`scripts/build_all.sh`](scripts/build_all.sh) 与 [`scripts/build_queue.sh`](scripts/build_queue.sh)。
3. **机读注册表**——[`registry/formalization.yaml`](registry/formalization.yaml)（31 个登记条目）、[`registry/workspaces.json`](registry/workspaces.json)（根库、独立工作区、根验证器与外部归档目录）以及 [`registry/statement_hashes.json`](registry/statement_hashes.json)（19 份哈希锁定陈述文件）。
4. **冻结审计归档**——[`docs/AUDIT_ARCHIVE.md`](docs/AUDIT_ARCHIVE.md) 只读保存已证条目的独立双盲语义审计历史记录。

---

## 许可

Apache-2.0——见 [`LICENSE`](LICENSE)。`vendor/` 下的第三方代码保留其各自上游许可（见该目录说明）。

