<div align="center">

# FormalChem-Research

**Lean 4 形式化化学研究档案 —— 23 项自包含研究，每项均包含已编译论文、机器验证的证明、验证证据与中文深度导读。**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.20.0" src="https://img.shields.io/badge/chemlib-v0.20.0-6f42c1?style=flat-square">
  <img alt="License Apache-2.0" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<p>
  <a href="https://formalchem.github.io">门户</a> ·
  <a href="#featured-highlights">代表性成果</a> ·
  <a href="#research-studies-23">研究项目（23）</a> ·
  <a href="#quick-start">快速开始</a> ·
  <a href="docs/CATALOG.md">完整目录</a> ·
  <a href="#citation">引用</a>
</p>

<sub>English: [`README.md`](README.md)</sub>

</div>

---

## 一览

- **23 项自包含研究**位于 [`studies/`](studies/) —— 共 **514 页已编译论文**，每项研究均配有中文深度导读，并包含 **10,550 个自研 Lean 4 文件**：其中 **1,536** 个位于根 [`lean/`](lean/) Lake 库（`Papers` 66、`ComparatorChallenges` 8、`Conjectures` 1,462），**9,014** 个位于各研究的独立工作区与验证证据目录，另有 **71** 个随仓库引入的 `GACPersistence` 模块（根 Lake 模块合计 **1,607** 个）。
- **验证标准：** 每条经内核检验的定理均无 `sorry`、无自定义公理，且仅依赖 `{propext, Classical.choice, Quot.sound}`。每项研究均明确其信任边界 —— 哪些结论由 Lean 内核证明、哪些由精确算术重放认证、哪些在论文中解析证明。19 份经审计的声明文件按字节锁定于 [`registry/statement_hashes.json`](registry/statement_hashes.json)。

| 仓库 | 定位 |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | 经审计的核心库，提供官方化学领域名称与共享定义。 |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | 在 `chemlib` 之上开展新化学形式化的开放孵化平台。 |
| **`FormalChem-Research`**（本仓库） | 研究成果、前沿猜想进展与经典对照挑战的可引用汇总档案。 |
| [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) | 连续偏微分方程对应仓库，形式化与离散证明互补的解析层面。 |
| [`formalchem.github.io`](https://formalchem.github.io) | 公开研究门户与可浏览目录。 |

<a id="featured-highlights"></a>
## 代表性成果

- **二维 Lennard–Jones 结晶** —— 二维未截断 (12,6) 势的精确零间隙结晶定理：三角晶格 $a^\star A_2$ 处的周期全局唯一性、有限 $N$ 局域结晶，以及零外部数值预言机的纯 Lean 内核证明。[研究主页](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文解读](studies/lj2d-crystallization/README.zh-CN.md)
- **Perdew–Sun 精确交换上界** —— 对全部有限秩、迹类与紧单粒子约化密度矩阵无条件证毕全局 Perdew–Sun 精确交换上界：$C < 1.09183955 < 1.091840$、$C/2^{1/3} < 0.867$ 与 $F_x < 1.17335772 < 1.174$，并证毕精确双电子常数 $C_2 = C_1 > 1.091817185$。[研究主页](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文解读](studies/perdew-sun-exact-exchange/README.zh-CN.md)
- **三维 Morse $M_8(3.0)$** —— 三维八粒子 Morse 团簇在 $\rho = 3$ 处的无条件全局最优性与唯一性：模 $\mathrm{E}(3)\times S_8$ 的唯一全局极小点为 $D_{2d}$ 对称的扭棱锲形体。[研究主页](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文解读](studies/morse8-global-optimality/README.zh-CN.md)
- **精细 Bessis–Moussa–Villani 猜想 $d = 3, m = 5$** —— 对一切阶数 $n \ge 1$ 及五次连续极限的无条件证明。[研究主页](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文解读](studies/refined-bmv-d3-m5/README.zh-CN.md)

<a id="research-studies-23"></a>
## 研究项目（23）

严格按 [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) 官方领域名称分组。验证口径：**纯 Lean 内核** = 主要结果经内核证明；**Lean 内核 + 精确有理重放** = Lean 健全性内核加无求解器精确有理证书重放；**Lean 证书 + 论文解析** = 内核检验的证书层，解析证明在论文中。

### QuantumChemistry（7）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`be-ionization`](studies/be-ionization/) · [PDF](studies/be-ionization/paper/main.pdf) · [中文](studies/be-ionization/README.zh-CN.md) | Lean 证书 + 论文解析 | 铍电离界 $N_c(4) \le 6$ |
| [`ccsd-complete-intersection`](studies/ccsd-complete-intersection/) · [PDF](studies/ccsd-complete-intersection/paper/main.pdf) · [中文](studies/ccsd-complete-intersection/README.zh-CN.md) | 纯 Lean 内核 | CCSD 截断簇代数的完全交分类 |
| [`coulomb-hk-vrep`](studies/coulomb-hk-vrep/) · [PDF](studies/coulomb-hk-vrep/paper/main.pdf) · [中文](studies/coulomb-hk-vrep/README.zh-CN.md) | Lean 证书 + 论文解析 | 三维库仑系统的定量 Hohenberg–Kohn 反演 |
| [`coupled-cluster-ccd`](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文](studies/coupled-cluster-ccd/README.zh-CN.md) | 纯 Lean 内核 | CCD 截断簇代数的完全交分类 |
| [`muller-q2-atomic`](studies/muller-q2-atomic/) · [PDF](studies/muller-q2-atomic/paper/main.pdf) · [中文](studies/muller-q2-atomic/README.zh-CN.md) | Lean 证书 + 论文解析 | 物理自旋 $q = 2$ 下 Müller 下界猜想不成立 |
| [`perdew-sun-exact-exchange`](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](studies/perdew-sun-exact-exchange/README.zh-CN.md) | 纯 Lean 内核 | 全局 Perdew–Sun 精确交换上界 $C < 1.09183955 < 1.091840$、$F_x < 1.17335772 < 1.174$ 与 $C_2 = C_1 > 1.091817185$ |
| [`universal-ionization-67`](studies/universal-ionization-67/) · [PDF](studies/universal-ionization-67/paper/main.pdf) · [中文](studies/universal-ionization-67/README.zh-CN.md) | 纯 Lean 内核 | 对一切核电荷 $Z \ge 1$ 的 $N_c(Z) \le Z + 160\,Z^{6/7}$ |

### Structure（4）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`lj2d-clusters-and-morse`](studies/lj2d-clusters-and-morse/) · [PDF](studies/lj2d-clusters-and-morse/paper/main.pdf) · [中文](studies/lj2d-clusters-and-morse/README.zh-CN.md) | Lean 内核 + 精确有理重放 | 二维 Lennard–Jones 团簇 $N = 5, 6, 7$ 的全局最优性与唯一性 |
| [`lj8-global-optimality`](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文](studies/lj8-global-optimality/README.zh-CN.md) | Lean 内核 + 精确有理重放 | 三维八粒子 Lennard–Jones 团簇的全局最优性与唯一性 |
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

### StatisticalMechanics（2）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`fancher-horowitz-tur`](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文](studies/fancher-horowitz-tur/README.zh-CN.md) | 纯 Lean 内核 | Fancher–Horowitz 非平衡响应猜想的尖锐阈值与机器验证 |
| [`refined-bmv-d3-m5`](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](studies/refined-bmv-d3-m5/README.zh-CN.md) | 纯 Lean 内核 | 精细 BMV 下界猜想 $d = 3, m = 5$ 全阶数 $n \ge 1$ 与连续极限 |

### Electrochemistry（3）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`electrocatalysis-limits`](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文](studies/electrocatalysis-limits/README.zh-CN.md) | 纯 Lean 内核 | 非平衡多步电催化中的严格全局动力学–热力学极限 |
| [`dynamic-electrocatalysis`](studies/dynamic-electrocatalysis/) · [PDF](studies/dynamic-electrocatalysis/paper/main.pdf) · [中文](studies/dynamic-electrocatalysis/README.zh-CN.md) | 纯 Lean 内核 | 脉冲电催化的严格极限与设计法则：连续周期轨道桥接与一般 $n_i\ge0$ 天花板 |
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

`python3 -B scripts/verify.py --list` 按 `chemlib` 领域列出全部 23 项研究及其验证命令。五分钟上手指南见 [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md)。

## 仓库布局与文档

```text
studies/    23 项自包含研究：paper/、README.md、README.zh-CN.md、evidence/、workspaces/
lean/       1,536 个根 Lake 模块：Papers/（66）、ComparatorChallenges/（8）、Conjectures/（1,462）
docs/       GETTING_STARTED.md · CATALOG.md · ARCHITECTURE.md · REPRODUCIBILITY.md
registry/   studies.json · workspaces.json · formalization.yaml · statement_hashes.json
scripts/    verify.py · check_repo.py · check_statement_hashes.py · verify_axioms.sh · build_all.sh
vendor/     openai-math-persistence（71 个模块，Apache-2.0）
```

- **文档：** [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) · [`docs/CATALOG.md`](docs/CATALOG.md) —— 完整目录同时收录基础 `lean/Papers/` 论文形式化与 `lean/ComparatorChallenges/` 经典对照挑战。
- **不可变归档标签：** `v1.0-chemlib-v0.5.0-archive` 保存 `chemlib@v0.9.0` 之前的历史快照；`v2.0-pre-cleanup-archive` 保存清理前的完整目录树，包含已取代的探索性工作区与论文归档（可用 `git checkout v2.0-pre-cleanup-archive -- <path>` 取回）。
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
