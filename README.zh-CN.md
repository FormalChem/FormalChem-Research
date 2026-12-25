<div align="center">

# FormalChem-Research

**Lean 4 形式化化学研究档案 —— 26 项自包含研究，每项均包含已编译论文、机器验证的证明、验证证据与中文深度导读。**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.20.0" src="https://img.shields.io/badge/chemlib-v0.20.0-6f42c1?style=flat-square">
  <img alt="License Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<p>
  <a href="https://formalchem.github.io">门户</a> ·
  <a href="#featured-highlights">代表性成果</a> ·
  <a href="#research-studies-26">研究项目（26）</a> ·
  <a href="#quick-start">快速开始</a> ·
  <a href="docs/CATALOG.md">完整目录</a> ·
  <a href="#citation">引用</a>
</p>

<sub>English: [`README.md`](README.md)</sub>

</div>

---

## 一览

- **26 项自包含研究**位于 [`studies/`](studies/) —— 共 **633 页已编译论文**，每项研究均配有中文深度导读，在树共 **2,681 个 `.lean` 文件**：其中 **2,452** 个位于根 [`lean/`](lean/) Lake 库（`Papers` 66、`ComparatorChallenges` 8、`Conjectures` 2,378），**158** 个位于 `studies/`，另有 **71** 个随仓库引入的 `GACPersistence` 模块（根 Lake 模块合计 **2,523** 个）。全仓共跟踪 **3,382 个文件**；`studies/` 精简至 **772 个文件 / 43.7 MB**（按 Git 跟踪 blob 字节数计，$1\text{ MB}=10^6\text{ B}$）。
- **验证标准：** 每条经内核检验的定理均无 `sorry`、无自定义公理，且仅依赖 `{propext, Classical.choice, Quot.sound}`。每项研究均明确其信任边界 —— 哪些结论由 Lean 内核证明、哪些由精确算术重放认证、哪些在论文中解析证明。全部 **19/19** 份经审计的声明文件按字节锁定于 [`registry/statement_hashes.json`](registry/statement_hashes.json)。

| 仓库 | 定位 |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | 经审计的核心库，提供官方化学领域名称与共享定义。 |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | 在 `chemlib` 之上开展新化学形式化的开放孵化平台。 |
| **`FormalChem-Research`**（本仓库） | 研究成果、前沿猜想进展与经典对照挑战的可引用汇总档案。 |
| [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) | 连续偏微分方程对应仓库，形式化与离散证明互补的解析层面。 |
| [`formalchem.github.io`](https://formalchem.github.io) | 公开研究门户与可浏览目录。 |

<a id="featured-highlights"></a>
## 代表性成果

- **三维八粒子 Lennard–Jones 团簇：纯 Lean 4 无条件证明（v4）** —— 100% 纯 Lean 4.36.0 无条件证毕 $C_s$ 帽五角双锥的全局最优性与 $E(3) \times S_8$ 唯一性，零外部数学前提，最小能量封闭于宽度 $2 \times 10^{-48}$ 的区间内；不可信证书生成器给出的全部 1,055/1,055 棵非候选树（4,826/4,826 叶节点）均由 Lean 内核直接编译审计（主干无条件入口审计：1,854 模块、165,310 声明、163,187 依赖、仅标准三公理、0 运行时依赖），Zenodo 归档 `10.5281/zenodo.25583006` 保留作独立 Python 交叉复核。[研究主页](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文解读](studies/lj8-global-optimality/README.zh-CN.md)
- **Fancher–Horowitz 猜想 C：环流极小极大、全 $N$ 二值切割与完整五状态解决（Study #26）** —— 固定 $(W,d)$ 猜想 C 理论，新增 66 个 Lean 4 模块（15,814 行、544 条公开定理）：环流极小极大对偶与 $\le 2N-2$ 弧稀疏归约、任意左侧规模的 $\mathrm{MixedAt}\,k \iff \mathrm{BoundedHead}\,k\,(4k-3)$ 有界头归约与 Gate 2、零权子图汇分量归纳无条件证毕全 $N$ 全部 $2^N-2$ 二值切割、五状态无条件解决（34,059 带标号 / 306 个 $S_5$ 轨道 / 62/62 有效轨道内核认证），以及全 $N$ 循环对齐、单源边际、单非常值行与局部支撑界；外部六状态精确算术证据单独报告，不属于 Lean 内核。[研究主页](studies/fancher-horowitz-conjecture-c/) · [PDF](studies/fancher-horowitz-conjecture-c/paper/main.pdf) · [中文解读](studies/fancher-horowitz-conjecture-c/README.zh-CN.md)
- **脉冲电催化：严格极限与设计法则** —— 面向周期操作的机器验证包络理论：任意周期占据测度的通用动态包络界、纯电势脉冲的 No-Go 定理、含两步线性标度闭式与凸性阈值 $u_c = 2\ln[(1-\alpha)/\alpha]$ 的结合能调控包络、慢脉冲选择性界，以及电解槽电容频率截止。[研究主页](studies/dynamic-electrocatalysis/) · [PDF](studies/dynamic-electrocatalysis/paper/main.pdf) · [中文解读](studies/dynamic-electrocatalysis/README.zh-CN.md)
- **电催化机理的无参排伪** —— 直接由宏观极化曲线排伪机理的曲率、反演与阶数–传递系数理论：光滑耦合边界层的 Tafel 曲率 No-Go 定理、端到端两步 Frumkin 反演的精确曲率阈值、无 RDS 假设的反应阶数–传递系数锥，以及任意线性网络的生成树响应盒界。[研究主页](studies/mechanism-falsification/) · [PDF](studies/mechanism-falsification/paper/main.pdf) · [中文解读](studies/mechanism-falsification/README.zh-CN.md)
- **Perdew–Sun 精确交换上界** —— 对全部有限秩、迹类与紧单粒子约化密度矩阵无条件证毕全局 Perdew–Sun 精确交换上界：$C < 1.09183955 < 1.091840$、$C/2^{1/3} < 0.867$ 与 $F_x < 1.17335772 < 1.174$，并证毕精确双电子常数 $C_2 = C_1 > 1.091817185$。[研究主页](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文解读](studies/perdew-sun-exact-exchange/README.zh-CN.md)
- **精细 Bessis–Moussa–Villani 猜想 $d = 3, m = 5$** —— 对一切阶数 $n \ge 1$ 及五次连续极限的无条件证明。[研究主页](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文解读](studies/refined-bmv-d3-m5/README.zh-CN.md)
- **酶促化学反应网络理论** —— 两项公开猜想的机器验证解答：任意环长的 Joshi–Nguyen 猜想 9.1，以及全 16 参数正象限上的 Vassena 猜想 3.1。[研究主页](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文解读](studies/enzyme-crnt/README.zh-CN.md)
- **Mohar 中位数特征值猜想** —— 对最大度不超过 $d$ 的任意图及任意整数 $d \ge 2$，证明 $|\lambda_h|, |\lambda_l| \le \sqrt{d-1}$，并给出平均度松弛的反例与定量谱隙。[研究主页](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文解读](studies/mohar-median-eigenvalues/README.zh-CN.md)

## v3.0 出版规范与仓库瘦身

- **统一出版模板：** 全部 26 个 `studies/<slug>/paper/` 目录均附带与 [`templates/formalchem-paper.sty`](templates/formalchem-paper.sty) 逐字节一致的副本（`\fcPaperMeta` 结构化元数据、信任边界框、统一章节与页眉页脚样式）。插图与 TikZ 架构图遵循共享 [`templates/formalchem_figstyle.py`](templates/formalchem_figstyle.py) 色板与样式；操作约定见 [`templates/README.md`](templates/README.md)。
- **正文证明数学化：** 17 篇此前在正文证明中夹杂 Lean 的论文均已在正文给出层级 B 数学证明，声明–定理对照表统一移至文末。
- **工具按研究归置：** 配套 Python 工具位于 `studies/<slug>/tools/`（`dynamic-electrocatalysis`、`fancher-horowitz-tur`、`mechanism-falsification`、`mlip-mechanism-faithfulness`）。公开仓不再有顶层 `tools/` 目录，此前未启用的搜索工具目录已移出。
- **精简目录树、无损归档：** 相对不可变标签 `v3.0-pre-overhaul-archive`（`cf85a86c`），全仓跟踪文件由 **11,628 降至 3,382**（`-70.9%`），`studies/` 按 Git 跟踪 blob 计由 **9,900 个文件 / 442.7 MB 降至 772 个文件 / 43.7 MB**（文件数 `-92.2%`，体积 `-90.1%`）。19/19 条语句锁未改动且校验通过。三个超重型非根目录无损归档于该标签，均在原位置同级保留 `.ARCHIVE.md` 指针：
  - `studies/morse8-global-optimality/evidence/morse8_data/orbits/` —— 385 个文件 / 286 MB（[`orbits.ARCHIVE.md`](studies/morse8-global-optimality/evidence/morse8_data/orbits.ARCHIVE.md)）：`git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits`
  - `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/` —— 3,768 个文件 / 92 MB（[`Stage8Universal.ARCHIVE.md`](studies/perdew-sun-exact-exchange/workspaces/Stage8Universal.ARCHIVE.md)）：`git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal`
  - `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` —— 5,101 个文件 / 33 MB（[`Phase7D3M5AllN.ARCHIVE.md`](studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN.ARCHIVE.md)）：`git checkout v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN && git restore --staged studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN`

<a id="research-studies-26"></a>
## 研究项目（26）

严格按 [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) 官方领域名称分组。验证口径：**纯 Lean 内核** = 主要结果经内核证明；**Lean 内核 + 精确有理重放** = Lean 健全性内核加无求解器精确有理证书重放；**Lean 证书 + 论文解析** = 内核检验的证书层，解析证明在论文中。

### QuantumChemistry（7）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`be-ionization`](studies/be-ionization/) · [PDF](studies/be-ionization/paper/main.pdf) · [中文](studies/be-ionization/README.zh-CN.md) | Lean 证书 + 论文解析 | 铍电离界 $N_c(4) \le 6$ |
| [`ccsd-complete-intersection`](studies/ccsd-complete-intersection/) · [PDF](studies/ccsd-complete-intersection/paper/main.pdf) · [中文](studies/ccsd-complete-intersection/README.zh-CN.md) | 纯 Lean 内核 | CCSD 截断簇代数的完全交分类 |
| [`coulomb-hk-vrep`](studies/coulomb-hk-vrep/) · [PDF](studies/coulomb-hk-vrep/paper/main.pdf) · [中文](studies/coulomb-hk-vrep/README.zh-CN.md) | Lean 证书 + 论文解析 | 三维库仑系统的定量 Hohenberg–Kohn 反演 |
| [`coupled-cluster-ccd`](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文](studies/coupled-cluster-ccd/README.zh-CN.md) | 纯 Lean 内核 | CCD 截断簇代数的完全交分类 |
| [`muller-q2-atomic`](studies/muller-q2-atomic/) · [PDF](studies/muller-q2-atomic/paper/main.pdf) · [中文](studies/muller-q2-atomic/README.zh-CN.md) | Lean 证书 + 论文解析 | 物理自旋 $q = 2$ 下 Müller 下界猜想的条件性单核反例（依赖外部 $Z^0$ 端点）、CHF 双侧失效与 He 类（$N = 2$）临界指数 $\alpha_c = 1/2$ |
| [`perdew-sun-exact-exchange`](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](studies/perdew-sun-exact-exchange/README.zh-CN.md) | 纯 Lean 内核 | 全局 Perdew–Sun 精确交换上界 $C < 1.09183955 < 1.091840$、$F_x < 1.17335772 < 1.174$ 与 $C_2 = C_1 > 1.091817185$ |
| [`universal-ionization-67`](studies/universal-ionization-67/) · [PDF](studies/universal-ionization-67/paper/main.pdf) · [中文](studies/universal-ionization-67/README.zh-CN.md) | 纯 Lean 内核 | 对一切核电荷 $Z \ge 1$ 的 $N_c(Z) \le Z + 160\,Z^{6/7}$ |

### Structure（5）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`lj2d-clusters-and-morse`](studies/lj2d-clusters-and-morse/) · [PDF](studies/lj2d-clusters-and-morse/paper/main.pdf) · [中文](studies/lj2d-clusters-and-morse/README.zh-CN.md) | 纯 Lean 内核 | 二维 Lennard–Jones 团簇 $N = 4, 5, 6, 7$ 的 100% 纯 Lean 4 无条件全局最优性与唯一性 |
| [`lj8-global-optimality`](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文](studies/lj8-global-optimality/README.zh-CN.md) | 纯 Lean 内核 | 三维八粒子 Lennard–Jones 团簇的 100% 纯 Lean 4 无条件全局最优性与 $E(3) \times S_8$ 唯一性（$C_s$ 帽五角双锥；能量区间宽度 $2 \times 10^{-48}$；208 个在树模块 / 140,826 行；Zenodo `10.5281/zenodo.25583006` 保留作独立 Python 交叉复核） |
| [`lj9-global-optimality`](studies/lj9-global-optimality/) · [PDF](studies/lj9-global-optimality/paper/main.pdf) · [中文](studies/lj9-global-optimality/README.zh-CN.md) | Lean 内核 + 精确有理重放 | 三维九原子 Lennard-Jones 团簇（3D $\mathrm{LJ}_9$，$C_{2v}$ 三帽三棱柱）全局最优性与唯一性（能量宽度 $795/2^{157}$，中心约 $-24.11336043364718\ldots$，aiXiv:2612.10218）：Lean 4.36.0 6 模块 / 782 行 / 38 条公开定理（仅标准三公理，`lake build Conjectures.LJ9GlobalMin.Audit`）与纯 Python 标准库五层公开归档（Zenodo DOI `10.5281/zenodo.25597237`：8,863/8,863 非候选弱图排除、109,176 枚精确有理证书、41 节点候选树、0 失败、0 开叶、0 GPU）；$L_5, L_6, L_7$ 已在伴随 `LJ8GlobalMin` 模块由纯 Lean 4 无条件证毕，唯一上游前提为伴随三维 $\mathrm{LJ}_8$（Zenodo DOI `10.5281/zenodo.25583006`）的保守下界 $L_8 \ge -19821489193/10^9$ |
| [`mohar-median-eigenvalues`](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文](studies/mohar-median-eigenvalues/README.zh-CN.md) | 纯 Lean 内核 | Mohar 中位数特征值猜想的解决与定量谱隙 |
| [`morse8-global-optimality`](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文](studies/morse8-global-optimality/README.zh-CN.md) | 纯 Lean 内核 | 三维八粒子 Morse 团簇在 $\rho = 3$ 处的全局最优性与唯一性 |

### Kinetics（3）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`catalysis-hopf-erk`](studies/catalysis-hopf-erk/) · [PDF](studies/catalysis-hopf-erk/paper/main.pdf) · [中文](studies/catalysis-hopf-erk/README.zh-CN.md) | 纯 Lean 内核 | 完整 ERK 网络中的三稳态与五个正稳态：猜想 5.10 的光谱/Hurwitz 证书反例与尖锐上界 |
| [`enzyme-crnt`](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文](studies/enzyme-crnt/README.zh-CN.md) | 纯 Lean 内核 | 酶促化学反应网络理论两项公开猜想的机器验证解答 |
| [`lower-endotactic-persistence`](studies/lower-endotactic-persistence/) · [PDF](studies/lower-endotactic-persistence/paper/main.pdf) · [中文](studies/lower-endotactic-persistence/README.zh-CN.md) | 纯 Lean 内核 | 任意维下端向反应网络中有界轨迹的一致持久性 |

### MaterialsAndSolidState（2）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`lj2d-crystallization`](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文](studies/lj2d-crystallization/README.zh-CN.md) | 纯 Lean 内核 | 二维未截断 Lennard–Jones (12,6) 势的精确零间隙结晶定理 |
| [`lj2d-surface-energy`](studies/lj2d-surface-energy/) · [PDF](studies/lj2d-surface-energy/paper/main.pdf) · [中文](studies/lj2d-surface-energy/README.zh-CN.md) | 纯 Lean 内核 | 三角晶格有限补丁的壳层分解 $O(\sqrt{N})$ 表面能下界 |

### StatisticalMechanics（3）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`fancher-horowitz-conjecture-c`](studies/fancher-horowitz-conjecture-c/) · [PDF](studies/fancher-horowitz-conjecture-c/paper/main.pdf) · [中文](studies/fancher-horowitz-conjecture-c/README.zh-CN.md) | 纯 Lean 内核 | Fancher–Horowitz 猜想 C 的环流极小极大对偶、全 $N$ 二值切割与完整五状态解决（新增 66 个模块 / 15,814 行 / 544 条公开定理；外部六状态精确算术证据单独报告，不属于 Lean 内核） |
| [`fancher-horowitz-tur`](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文](studies/fancher-horowitz-tur/README.zh-CN.md) | 纯 Lean 内核 | Fancher–Horowitz 非平衡响应猜想的尖锐阈值与机器验证 |
| [`refined-bmv-d3-m5`](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](studies/refined-bmv-d3-m5/README.zh-CN.md) | 纯 Lean 内核 | 精细 BMV 下界猜想 $d = 3, m = 5$ 全阶数 $n \ge 1$ 与连续极限 |

### Electrochemistry（4）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`electrocatalysis-limits`](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文](studies/electrocatalysis-limits/README.zh-CN.md) | 纯 Lean 内核 | 非平衡多步电催化中的严格全局动力学–热力学极限 |
| [`dynamic-electrocatalysis`](studies/dynamic-electrocatalysis/) · [PDF](studies/dynamic-electrocatalysis/paper/main.pdf) · [中文](studies/dynamic-electrocatalysis/README.zh-CN.md) | 纯 Lean 内核 | 脉冲电催化的严格极限与设计法则：连续周期轨道桥接与一般 $n_i\ge0$ 天花板 |
| [`mlip-mechanism-faithfulness`](studies/mlip-mechanism-faithfulness/) · [PDF](studies/mlip-mechanism-faithfulness/paper/main.pdf) · [中文](studies/mlip-mechanism-faithfulness/README.zh-CN.md) | 纯 Lean 内核 | MLIP 势能面误差向鞍点保持、OER/HER 排序与物理速率控制度的机器验证迁移界 |
| [`mechanism-falsification`](studies/mechanism-falsification/) · [PDF](studies/mechanism-falsification/paper/main.pdf) · [中文](studies/mechanism-falsification/README.zh-CN.md) | 纯 Lean 内核 | 从宏观极化曲线无参排伪电催化机理：无 `hF2` 光滑边界层、端到端两步 Frumkin `deriv` 与一般 $n$ 选择性盒界 |

### Thermodynamics（1）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`phase-eq-nrtl`](studies/phase-eq-nrtl/) · [PDF](studies/phase-eq-nrtl/paper/main.pdf) · [中文](studies/phase-eq-nrtl/README.zh-CN.md) | 纯 Lean 内核 | 通用 $n$ 组分 NRTL 混合吉布斯自由能严格凸性的充分判据（附论文级表列参数闭式归约） |

### OrganicAndInorganic（1）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`zz-unimodality-log-concavity`](studies/zz-unimodality-log-concavity/) · [PDF](studies/zz-unimodality-log-concavity/paper/main.pdf) · [中文](studies/zz-unimodality-log-concavity/README.zh-CN.md) | 纯 Lean 内核 | Clar 多项式的对数凹性无界失效与顺接苯系物无条件单峰性 |

<a id="quick-start"></a>
## 快速开始

```bash
# 1. 阅读一项研究（主页、已编译论文、中文深度导读）
ls studies/ && cat studies/lj2d-crystallization/README.md

# 2. 验证一项研究（先打印命令，再执行）
python3 -B scripts/verify.py lj2d-crystallization --dry-run
python3 -B scripts/verify.py lj2d-crystallization

# 3. 检查仓库完整性（不调用 Lean）
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

`check_repo.py --skip-axioms` 默认执行 v3 论文校验（26/26 份样式副本与 `templates/formalchem-paper.sty` 逐字节一致，26/26 份 PDF 的 `Title`/`Author` 元数据齐备）；`--require-v3-papers` 为兼容 no-op，`--skip-v3-papers` 仅供调试跳过。`python3 -B scripts/verify.py --list` 按 `chemlib` 领域列出全部 26 项研究及其验证命令。五分钟上手指南见 [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md)。

## 仓库布局与文档

```text
studies/    26 项自包含研究：paper/、README.md、README.zh-CN.md、evidence/、workspaces/、tools/（如适用）
lean/       2,452 个根 Lake 模块：Papers/（66）、ComparatorChallenges/（8）、Conjectures/（2,378）
templates/  formalchem-paper.sty · formalchem_figstyle.py · README.md（v3.0 出版规范）
docs/       GETTING_STARTED.md · CATALOG.md · ARCHITECTURE.md · REPRODUCIBILITY.md
registry/   studies.json · workspaces.json · formalization.yaml · statement_hashes.json
scripts/    verify.py · check_repo.py · check_statement_hashes.py · verify_axioms.sh · build_all.sh · build_queue.sh
vendor/     openai-math-persistence（71 个模块，Apache-2.0）
```

- **文档：** [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) · [`docs/CATALOG.md`](docs/CATALOG.md) —— 完整目录同时收录基础 `lean/Papers/` 论文形式化与 `lean/ComparatorChallenges/` 经典对照挑战。
- **不可变归档标签：** `v3.0-pre-overhaul-archive`（`cf85a86c`）保存瘦身前的 v3.0 完整目录树，包含上列三个归档目录及全部验证资产；`v2.0-pre-cleanup-archive` 保存清理前的完整目录树，包含已取代的探索性工作区与论文归档；`v1.0-chemlib-v0.5.0-archive` 保存 `chemlib@v0.9.0` 之前的历史快照。任一标签均可通过 `git checkout <tag> -- <path>` 取回（同级 `.ARCHIVE.md` 指针同时给出隔离临时 worktree 的取回方式）。
- **工具链：** Lean `v4.36.0`、Mathlib `v4.36.0`、[`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) `v0.20.0`，锁定于 [`lean-toolchain`](lean-toolchain) 与 [`lake-manifest.json`](lake-manifest.json)。

<a id="citation"></a>
## 许可与引用

代码与论文采用 Apache-2.0 许可（[`LICENSE`](LICENSE)）；`vendor/openai-math-persistence/` 第三方证明库保留其上游 Apache-2.0 署名。引用元数据见 [`CITATION.cff`](CITATION.cff)。

```bibtex
@misc{formalchem_research,
  author       = {Hu, Keqin and {FormalChem Collaboration}},
  title        = {{FormalChem-Research}: Machine-Checked Chemistry in Lean 4},
  year         = {2026},
  howpublished = {\url{https://github.com/FormalChem/FormalChem-Research}},
  note         = {Apache-2.0; see CITATION.cff}
}
```

引用单项研究时，请同时引用 `studies/<slug>/paper/` 下的已编译论文，并注明本仓库的固定提交。
