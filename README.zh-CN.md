<div align="center">

# FormalChem-Research

**Lean 4 形式化化学研究档案 —— 19 项自包含研究，每项均包含已编译论文、机器验证的证明、验证证据与中文深度导读。**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.20.0" src="https://img.shields.io/badge/chemlib-v0.20.0-6f42c1?style=flat-square">
  <img alt="License Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<p>
  <a href="https://formalchem.github.io">门户</a> ·
  <a href="#featured-highlights">代表性成果</a> ·
  <a href="#research-studies-19">研究项目（19）</a> ·
  <a href="#quick-start">快速开始</a> ·
  <a href="docs/CATALOG.md">完整目录</a> ·
  <a href="#citation">引用</a>
</p>

<sub>English: [`README.md`](README.md)</sub>

</div>

---

## 一览

- **19 项自包含研究**位于 [`studies/`](studies/) —— 共 **643 页已编译论文**，每项研究均配有中文深度导读，在树共 **2,681 个 `.lean` 文件**：其中 **2,452** 个位于根 [`lean/`](lean/) Lake 库（`Papers` 66、`ComparatorChallenges` 8、`Conjectures` 2,378），**158** 个位于 `studies/`，另有 **71** 个随仓库引入的 `GACPersistence` 模块（根 Lake 模块合计 **2,523** 个）。全仓共跟踪 **3,358 个文件**；`studies/` 精简至 **748 个文件 / 42.9 MB**（按 Git 跟踪 blob 字节数计，$1\text{ MB}=10^6\text{ B}$）。
- **合并收敛：** 当前 19 项研究由 26 项研究通过 5 篇深度合并旗舰长文精炼收敛而成；合并前全部 26 项独立研究（含被吸收的 7 个研究目录）的完整快照无损保存在不可变标签 **`v3.1-pre-consolidation-archive`**（`e5212f93`）中，可用 `git checkout v3.1-pre-consolidation-archive -- studies/<slug>` 取回任一目录。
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

### 五篇合并旗舰长文

以下五篇研究各自将多篇原预印本统一为一篇权威长文；被吸收的合并前快照保存在不可变标签 `v3.1-pre-consolidation-archive`（`e5212f93`）中，可用 `git checkout v3.1-pre-consolidation-archive -- studies/<slug>` 取回任一目录。

- **非平衡多步电催化的严格全局极限（3 合 1）** —— 71 页，纯 Lean 内核。合并 `electrocatalysis-limits` + `dynamic-electrocatalysis` + `mechanism-falsification` 为一套理论：静态 Sabatier/线性标度天花板与 Tafel 曲率 No-Go（Part I）；周期与脉冲驱动的包络、纯电势 No-Go、结合能调控与电容频率截止（Part II）；由宏观极化曲线无参排伪机理、Frumkin 阈值与生成树响应盒界（Part III）。附研究级 `tools/`（`dynamic_electrocatalysis`、`mechanism_falsify`）。[研究主页](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文解读](studies/electrocatalysis-limits/README.zh-CN.md)
- **Fancher–Horowitz 非平衡响应猜想体系（2 合 1）** —— 44 页，纯 Lean 内核。合并 `fancher-horowitz-tur` + `fancher-horowitz-conjecture-c`：纯速率 A/B 尖锐阈值与伴随对偶，以及固定 $(W,d)$ 猜想 C 的环流极小极大对偶、全 $N$ 二值切割与完整五状态解决（126 模块 / 40,832 行 / 1,006 行首 / 1,023 条公开定理）。[研究主页](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文解读](studies/fancher-horowitz-tur/README.zh-CN.md)
- **二维未截断 Lennard-Jones (12,6) 势的完整变分理论（3 合 1）** —— 70 页，纯 Lean 内核。合并 `lj2d-crystallization` + `lj2d-surface-energy` + `lj2d-clusters-and-morse`：100% 纯 Lean 4 证毕有限团簇 $N = 4, 5, 6, 7$ 的全局最优性与唯一性、壳层分解 $O(\sqrt{N})$ 表面能下界，以及精确零间隙结晶。[研究主页](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文解读](studies/lj2d-crystallization/README.zh-CN.md)
- **三维 Lennard-Jones 团簇 LJ8 与 LJ9 的精确全局最优性与唯一性（2 合 1）** —— 55 页，纯 Lean 内核（LJ8）+ Lean 内核与精确有理重放（LJ9）。合并三维 $\mathrm{LJ}_8$（100% 纯 Lean 4，能量宽度 $2 \times 10^{-48}$，零外部前提；Zenodo `10.5281/zenodo.25583006`）与三维 $\mathrm{LJ}_9$（Lean 4.36 条件总装 + 纯标准库 Zenodo 重放 `10.5281/zenodo.25597237`，能量宽度 $795/2^{157}$）；Part I 纯 Lean 下界在数学推导与重放常数层面解除 $L_8$ 前提，无跨模块 Lean 导入。[研究主页](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文解读](studies/lj8-global-optimality/README.zh-CN.md)
- **截断耦合簇簇流形的完全交分类：CCD 与 CCSD（2 合 1）** —— 48 页，纯 Lean 内核。合并 `coupled-cluster-ccd` + `ccsd-complete-intersection`：全部 6 对 CCD 与 4 对 CCSD 的完全交分类、临界 CCD 情形 $Z_{\mathrm{CCD}}(4,11)$、五电子整数秩证书，以及向任意代数闭特征零域的推广。[研究主页](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文解读](studies/coupled-cluster-ccd/README.zh-CN.md)

### 其他代表性成果

- **Perdew–Sun 精确交换上界** —— 对全部有限秩、迹类与紧单粒子约化密度矩阵无条件证毕全局 Perdew–Sun 精确交换上界：$C < 1.09183955 < 1.091840$、$C/2^{1/3} < 0.867$ 与 $F_x < 1.17335772 < 1.174$，并证毕精确双电子常数 $C_2 = C_1 > 1.091817185$。[研究主页](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文解读](studies/perdew-sun-exact-exchange/README.zh-CN.md)
- **精细 Bessis–Moussa–Villani 猜想 $d = 3, m = 5$** —— 对一切阶数 $n \ge 1$ 及五次连续极限的无条件证明。[研究主页](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文解读](studies/refined-bmv-d3-m5/README.zh-CN.md)
- **酶促化学反应网络理论** —— 两项公开猜想的机器验证解答：任意环长的 Joshi–Nguyen 猜想 9.1，以及全 16 参数正象限上的 Vassena 猜想 3.1。[研究主页](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文解读](studies/enzyme-crnt/README.zh-CN.md)
- **Mohar 中位数特征值猜想** —— 对最大度不超过 $d$ 的任意图及任意整数 $d \ge 2$，证明 $|\lambda_h|, |\lambda_l| \le \sqrt{d-1}$，并给出平均度松弛的反例与定量谱隙。[研究主页](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文解读](studies/mohar-median-eigenvalues/README.zh-CN.md)

## v3.1 合并收敛、出版规范与仓库瘦身

- **收敛至 19 项研究：** 26 项研究通过 5 篇统一旗舰长文合并为 19 项（吸收 7 个研究目录）。合并前全部 26 项研究的完整快照无损保存在不可变标签 **`v3.1-pre-consolidation-archive`**（`e5212f93`）中；可用 `git checkout v3.1-pre-consolidation-archive -- studies/<slug>` 取回任一目录。
- **统一出版模板：** 全部 19 个 `studies/<slug>/paper/` 目录均附带与 [`templates/formalchem-paper.sty`](templates/formalchem-paper.sty) 逐字节一致的副本（`\fcPaperMeta` 结构化元数据、信任边界框、统一章节与页眉页脚样式）。插图与 TikZ 架构图遵循共享 [`templates/formalchem_figstyle.py`](templates/formalchem_figstyle.py) 色板与样式；操作约定见 [`templates/README.md`](templates/README.md)。
- **正文证明数学化：** 此前在正文证明中夹杂 Lean 的论文均已在正文给出层级 B 数学证明，声明–定理对照表统一移至文末。
- **工具按研究归置：** 配套 Python 工具仅位于 **3** 项研究的 `studies/<slug>/tools/` 下：`electrocatalysis-limits`（含被吸收的 `dynamic_electrocatalysis` 与 `mechanism_falsify` 工具）、`fancher-horowitz-tur` 与 `mlip-mechanism-faithfulness`。公开仓不再有顶层 `tools/` 目录，此前未启用的搜索工具目录已移出。
- **精简目录树、无损归档：** 相对不可变标签 `v3.0-pre-overhaul-archive`（`cf85a86c`），全仓跟踪文件由 **11,628 降至 3,358**（`-71.1%`），`studies/` 按 Git 跟踪 blob 计由 **9,900 个文件 / 442.7 MB 降至 748 个文件 / 42.9 MB**（文件数 `-92.4%`，体积 `-90.3%`）。19/19 条语句锁未改动且校验通过。三个超重型非根目录无损归档于该标签，均在原位置同级保留 `.ARCHIVE.md` 指针：
  - `studies/morse8-global-optimality/evidence/morse8_data/orbits/` —— 385 个文件 / 286 MB（[`orbits.ARCHIVE.md`](studies/morse8-global-optimality/evidence/morse8_data/orbits.ARCHIVE.md)）：`git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits`
  - `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/` —— 3,768 个文件 / 92 MB（[`Stage8Universal.ARCHIVE.md`](studies/perdew-sun-exact-exchange/workspaces/Stage8Universal.ARCHIVE.md)）：`git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal`
  - `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` —— 5,101 个文件 / 33 MB（[`Phase7D3M5AllN.ARCHIVE.md`](studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN.ARCHIVE.md)）：`git checkout v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN && git restore --staged studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN`

<a id="research-studies-19"></a>
## 研究项目（19）

严格按 [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) 官方领域名称分组。验证口径：**纯 Lean 内核** = 主要结果经内核证明；**Lean 内核 + 精确有理重放** = Lean 健全性内核加无求解器精确有理证书重放；**Lean 证书 + 论文解析** = 内核检验的证书层，解析证明在论文中。

### QuantumChemistry（6）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`be-ionization`](studies/be-ionization/) · [PDF](studies/be-ionization/paper/main.pdf) · [中文](studies/be-ionization/README.zh-CN.md) | Lean 证书 + 论文解析 | 铍电离界 $N_c(4) \le 6$ |
| [`coupled-cluster-ccd`](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文](studies/coupled-cluster-ccd/README.zh-CN.md) | 纯 Lean 内核 | CCD + CCSD 合并旗舰（48 页）：截断 CCD 与 CCSD 簇流形的完全交分类（6 对 CCD、4 对 CCSD）、五电子整数秩证书与特征零域推广 |
| [`coulomb-hk-vrep`](studies/coulomb-hk-vrep/) · [PDF](studies/coulomb-hk-vrep/paper/main.pdf) · [中文](studies/coulomb-hk-vrep/README.zh-CN.md) | Lean 证书 + 论文解析 | 三维库仑系统的定量 Hohenberg–Kohn 反演 |
| [`muller-q2-atomic`](studies/muller-q2-atomic/) · [PDF](studies/muller-q2-atomic/paper/main.pdf) · [中文](studies/muller-q2-atomic/README.zh-CN.md) | Lean 证书 + 论文解析 | 物理自旋 $q = 2$ 下 Müller 下界猜想的条件性单核反例（依赖外部 $Z^0$ 端点）、CHF 双侧失效与 He 类（$N = 2$）临界指数 $\alpha_c = 1/2$ |
| [`perdew-sun-exact-exchange`](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](studies/perdew-sun-exact-exchange/README.zh-CN.md) | 纯 Lean 内核 | 全局 Perdew–Sun 精确交换上界 $C < 1.09183955 < 1.091840$、$F_x < 1.17335772 < 1.174$ 与 $C_2 = C_1 > 1.091817185$ |
| [`universal-ionization-67`](studies/universal-ionization-67/) · [PDF](studies/universal-ionization-67/paper/main.pdf) · [中文](studies/universal-ionization-67/README.zh-CN.md) | 纯 Lean 内核 | 对一切核电荷 $Z \ge 1$ 的 $N_c(Z) \le Z + 160\,Z^{6/7}$ |

### Structure（3）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`lj8-global-optimality`](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文](studies/lj8-global-optimality/README.zh-CN.md) | 纯 Lean 内核（LJ8）+ Lean 内核与精确有理重放（LJ9） | 三维 $\mathrm{LJ}_8$ + $\mathrm{LJ}_9$ 合并旗舰（55 页）：纯 Lean 4 证毕 $\mathrm{LJ}_8$ 的全局最优性与 $E(3) \times S_8$ 唯一性（$C_s$ 帽五角双锥；能量宽度 $2 \times 10^{-48}$；零外部前提）与 $\mathrm{LJ}_9$ 的精确全局最优性与 $E(3) \times S_9$ 唯一性（$C_{2v}$ 三帽三棱柱；能量宽度 $795/2^{157}$；Zenodo `10.5281/zenodo.25597237` 纯标准库重放） |
| [`mohar-median-eigenvalues`](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文](studies/mohar-median-eigenvalues/README.zh-CN.md) | 纯 Lean 内核 | Mohar 中位数特征值猜想的解决与定量谱隙 |
| [`morse8-global-optimality`](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文](studies/morse8-global-optimality/README.zh-CN.md) | 纯 Lean 内核 | 三维八粒子 Morse 团簇在 $\rho = 3$ 处的全局最优性与唯一性 |

### Kinetics（3）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`catalysis-hopf-erk`](studies/catalysis-hopf-erk/) · [PDF](studies/catalysis-hopf-erk/paper/main.pdf) · [中文](studies/catalysis-hopf-erk/README.zh-CN.md) | 纯 Lean 内核 | 完整 ERK 网络中的三稳态与五个正稳态：猜想 5.10 的光谱/Hurwitz 证书反例与尖锐上界 |
| [`enzyme-crnt`](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文](studies/enzyme-crnt/README.zh-CN.md) | 纯 Lean 内核 | 酶促化学反应网络理论两项公开猜想的机器验证解答 |
| [`lower-endotactic-persistence`](studies/lower-endotactic-persistence/) · [PDF](studies/lower-endotactic-persistence/paper/main.pdf) · [中文](studies/lower-endotactic-persistence/README.zh-CN.md) | 纯 Lean 内核 | 任意维下端向反应网络中有界轨迹的一致持久性 |

### MaterialsAndSolidState（1）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`lj2d-crystallization`](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文](studies/lj2d-crystallization/README.zh-CN.md) | 纯 Lean 内核 | 二维 LJ 3 合 1 合并旗舰（70 页）：100% 纯 Lean 4 证毕有限团簇 $N = 4, 5, 6, 7$ 的全局最优性与唯一性、壳层分解 $O(\sqrt{N})$ 表面能下界，以及未截断 Lennard–Jones (12,6) 势的精确零间隙结晶 |

### StatisticalMechanics（2）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`fancher-horowitz-tur`](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文](studies/fancher-horowitz-tur/README.zh-CN.md) | 纯 Lean 内核 | Fancher–Horowitz A/B + 猜想 C 合并旗舰（44 页）：纯速率尖锐阈值与伴随对偶，以及环流极小极大对偶、全 $N$ 二值切割与完整五状态解决（126 模块 / 40,832 行 / 1,006 行首 / 1,023 条公开定理） |
| [`refined-bmv-d3-m5`](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](studies/refined-bmv-d3-m5/README.zh-CN.md) | 纯 Lean 内核 | 精细 BMV 下界猜想 $d = 3, m = 5$ 全阶数 $n \ge 1$ 与连续极限 |

### Electrochemistry（2）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`electrocatalysis-limits`](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文](studies/electrocatalysis-limits/README.zh-CN.md) | 纯 Lean 内核 | 电催化 3 合 1 合并旗舰（71 页）：严格静态动力学–热力学极限、周期/脉冲驱动包络，以及由宏观极化曲线无参排伪机理；含研究级 `tools/` |
| [`mlip-mechanism-faithfulness`](studies/mlip-mechanism-faithfulness/) · [PDF](studies/mlip-mechanism-faithfulness/paper/main.pdf) · [中文](studies/mlip-mechanism-faithfulness/README.zh-CN.md) | 纯 Lean 内核 | MLIP 势能面误差向鞍点保持、OER/HER 排序与物理速率控制度的机器验证迁移界 |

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

`check_repo.py --skip-axioms` 默认执行 v3 论文校验（19/19 份样式副本与 `templates/formalchem-paper.sty` 逐字节一致，19/19 份 PDF 的 `Title`/`Author` 元数据齐备）；`--require-v3-papers` 为兼容 no-op，`--skip-v3-papers` 仅供调试跳过。`python3 -B scripts/verify.py --list` 按 `chemlib` 领域列出全部 19 项研究及其验证命令。五分钟上手指南见 [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md)。

## 仓库布局与文档

```text
studies/    19 项自包含研究：paper/、README.md、README.zh-CN.md、evidence/、workspaces/、tools/（3 项研究）
lean/       2,452 个根 Lake 模块：Papers/（66）、ComparatorChallenges/（8）、Conjectures/（2,378）
templates/  formalchem-paper.sty · formalchem_figstyle.py · README.md（v3.0 出版规范）
docs/       GETTING_STARTED.md · CATALOG.md · ARCHITECTURE.md · REPRODUCIBILITY.md
registry/   studies.json · workspaces.json · formalization.yaml · statement_hashes.json
scripts/    verify.py · check_repo.py · check_statement_hashes.py · verify_axioms.sh · build_all.sh · build_queue.sh
vendor/     openai-math-persistence（71 个模块，Apache-2.0）
```

- **文档：** [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) · [`docs/CATALOG.md`](docs/CATALOG.md) —— 完整目录同时收录基础 `lean/Papers/` 论文形式化与 `lean/ComparatorChallenges/` 经典对照挑战。
- **不可变归档标签：** `v3.1-pre-consolidation-archive`（`e5212f93`）保存 5 组旗舰长文合并为 19 项研究之前的全部 26 项研究，含 7 个被吸收的研究目录；`v3.0-pre-overhaul-archive`（`cf85a86c`）保存瘦身前的 v3.0 完整目录树，包含上列三个归档目录及全部验证资产；`v2.0-pre-cleanup-archive` 保存清理前的完整目录树，包含已取代的探索性工作区与论文归档；`v1.0-chemlib-v0.5.0-archive` 保存 `chemlib@v0.9.0` 之前的历史快照。任一标签均可通过 `git checkout <tag> -- <path>` 取回（同级 `.ARCHIVE.md` 指针同时给出隔离临时 worktree 的取回方式）。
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
