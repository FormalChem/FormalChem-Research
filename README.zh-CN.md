<div align="center">

# FormalChem-Research

**Lean 4 形式化化学研究档案 —— 21 项自包含研究，每项均包含已编译论文、机器验证的证明、验证证据与中文深度导读。**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.19.0" src="https://img.shields.io/badge/chemlib-v0.19.0-6f42c1?style=flat-square">
  <img alt="License" src="https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square">
</p>

<sub>English: [`README.md`](README.md)</sub>

</div>

---

## 一览

- **本仓库交付什么：** [`studies/`](studies/) 下的 21 项研究 —— 共 444 页已编译论文、1,863 个 Lean 4 源文件、独立证明工作区与验证证据 —— 覆盖电子结构、分子几何、反应网络理论、统计力学、热力学、电催化与数学化学。
- **在 FormalChem 体系中的定位：**

  | 仓库 | 角色 |
  |---|---|
  | [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | 经审计的核心库，提供官方领域名称与共享定义。 |
  | [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | 在 `chemlib` 之上开展新化学形式化的开放孵化平台。 |
  | **`FormalChem-Research`**（本仓库） | 研究成果、前沿猜想进展与经典对照挑战的可引用汇总档案。 |

- **验证标准：** 每条经内核检验的定理均无 `sorry`、无自定义公理，且仅依赖标准公理 `{propext, Classical.choice, Quot.sound}`。每项研究都明确其信任边界 —— 哪些结论由 Lean 内核证明、哪些由精确算术重放认证、哪些在论文中解析证明。

## 代表性成果

- **二维 Lennard–Jones 结晶** —— 二维未截断 (12,6) 势的精确零间隙结晶定理：三角晶格 $a^\star A_2$ 处的周期全局唯一性、有限 $N$ 局域结晶，以及零外部数值预言机的纯内核证明（33 个模块、1,488 条定理）。[研究主页](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文解读](studies/lj2d-crystallization/README.zh-CN.md)
- **Perdew–Sun 精确交换上界** —— 对全部有限秩、迹类与紧单粒子约化密度矩阵无条件证毕 $F_x < 1.174$ 与 $C/2^{1/3} < 0.867$：Stage 8 $D=512$ 证明 $C < 1.091839549855 < 1.091840$（$F_x < 1.173357712963$，3,585 个模块的闭包、248,610 条审计声明），与 Ye Li 2026 年 12 月预印本的六位小数舍入标题（$\le 1.091840$）一致并覆盖全部紧正收缩算子；`Stage8N2Sharp` 证毕双电子尖锐常数 $C_2 = C_1 > 1.091817185$。[研究主页](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文解读](studies/perdew-sun-exact-exchange/README.zh-CN.md)
- **三维 Morse $M_8(3.0)$** —— 三维八粒子 Morse 团簇在 $\rho = 3$ 处的无条件全局最优性与唯一性（`Morse8.unique_unconditional`；9,280 个模块）。[研究主页](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文解读](studies/morse8-global-optimality/README.zh-CN.md)
- **精细 BMV 猜想 $d = 3, m = 5$** —— 对一切阶数 $n \ge 1$ 及五次连续极限的无条件证明（5,100 个模块，42/42 边界图卡）。[研究主页](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文解读](studies/refined-bmv-d3-m5/README.zh-CN.md)

## 研究项目（21）

严格按 [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) 官方领域名称分组。验证口径：**Full Lean Kernel** = 主要结果经内核证明；**Lean Kernel + Exact-Rational Replay** = Lean 健全性内核加无求解器精确有理证书重放；**Lean Cert + Analytic Paper** = 内核检验的证书层，解析证明在论文中。

| 研究 · 论文 · 中文 | 领域 | 验证口径 | 结果 |
|---|---|---|---|
| [`lj2d-crystallization`](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文](studies/lj2d-crystallization/README.zh-CN.md) | `MaterialsAndSolidState` | Full Lean Kernel | 二维未截断 Lennard–Jones (12,6) 势的精确零间隙结晶定理 |
| [`lj2d-surface-energy`](studies/lj2d-surface-energy/) · [PDF](studies/lj2d-surface-energy/paper/main.pdf) · [中文](studies/lj2d-surface-energy/README.zh-CN.md) | `MaterialsAndSolidState` | Full Lean Kernel | 三角晶格有限补丁的壳层分解 $O(\sqrt{N})$ 表面能下界 |
| [`perdew-sun-exact-exchange`](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](studies/perdew-sun-exact-exchange/README.zh-CN.md) | `QuantumChemistry` | Full Lean Kernel | 全局 Perdew–Sun 精确交换上界 $F_x < 1.174$ 与 $C/2^{1/3} < 0.867$（Stage 8 $D=512$：$C < 1.091839549855$；$C_2 = C_1$） |
| [`coulomb-hk-vrep`](studies/coulomb-hk-vrep/) · [PDF](studies/coulomb-hk-vrep/paper/main.pdf) · [中文](studies/coulomb-hk-vrep/README.zh-CN.md) | `QuantumChemistry` | Lean Cert + Analytic Paper | 三维库仑系统的定量 Hohenberg–Kohn 反演 |
| [`muller-q2-atomic`](studies/muller-q2-atomic/) · [PDF](studies/muller-q2-atomic/paper/main.pdf) · [中文](studies/muller-q2-atomic/README.zh-CN.md) | `QuantumChemistry` | Lean Cert + Analytic Paper | 物理自旋 $q = 2$ 下 Müller 下界猜想不成立 |
| [`universal-ionization-67`](studies/universal-ionization-67/) · [PDF](studies/universal-ionization-67/paper/main.pdf) · [中文](studies/universal-ionization-67/README.zh-CN.md) | `QuantumChemistry` | Full Lean Kernel | 对一切核电荷 $Z \ge 1$ 的 $N_c(Z) \le Z + 160\,Z^{6/7}$ |
| [`be-ionization`](studies/be-ionization/) · [PDF](studies/be-ionization/paper/main.pdf) · [中文](studies/be-ionization/README.zh-CN.md) | `QuantumChemistry` | Lean Cert + Analytic Paper | 铍电离界 $N_c(4) \le 6$ |
| [`coupled-cluster-ccd`](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文](studies/coupled-cluster-ccd/README.zh-CN.md) | `QuantumChemistry` | Full Lean Kernel | CCD 截断簇代数的完全交分类 |
| [`ccsd-complete-intersection`](studies/ccsd-complete-intersection/) · [PDF](studies/ccsd-complete-intersection/paper/main.pdf) · [中文](studies/ccsd-complete-intersection/README.zh-CN.md) | `QuantumChemistry` | Full Lean Kernel | CCSD 截断簇代数的完全交分类 |
| [`morse8-global-optimality`](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文](studies/morse8-global-optimality/README.zh-CN.md) | `Structure` | Full Lean Kernel | 三维八粒子 Morse 团簇在 $\rho = 3$ 处的全局最优性与唯一性 |
| [`lj2d-clusters-and-morse`](studies/lj2d-clusters-and-morse/) · [PDF](studies/lj2d-clusters-and-morse/paper/main.pdf) · [中文](studies/lj2d-clusters-and-morse/README.zh-CN.md) | `Structure` | Lean Kernel + Exact-Rational Replay | 二维 Lennard–Jones 团簇 $N = 5, 6, 7$ 的全局最优性与唯一性 |
| [`lj8-global-optimality`](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文](studies/lj8-global-optimality/README.zh-CN.md) | `Structure` | Lean Kernel + Exact-Rational Replay | 三维八粒子 Lennard–Jones 团簇的全局最优性与唯一性 |
| [`mohar-median-eigenvalues`](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文](studies/mohar-median-eigenvalues/README.zh-CN.md) | `Structure` | Full Lean Kernel | Mohar 中位数特征值猜想的解决与定量谱隙 |
| [`lower-endotactic-persistence`](studies/lower-endotactic-persistence/) · [PDF](studies/lower-endotactic-persistence/paper/main.pdf) · [中文](studies/lower-endotactic-persistence/README.zh-CN.md) | `Kinetics` | Full Lean Kernel | 任意维下端向反应网络的一致持久性 |
| [`enzyme-crnt`](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文](studies/enzyme-crnt/README.zh-CN.md) | `Kinetics` | Full Lean Kernel | 酶促化学反应网络理论两项公开猜想的机器验证解答 |
| [`catalysis-hopf-erk`](studies/catalysis-hopf-erk/) · [PDF](studies/catalysis-hopf-erk/paper/main.pdf) · [中文](studies/catalysis-hopf-erk/README.zh-CN.md) | `Kinetics` | Full Lean Kernel | 完整 ERK 网络中的三稳态与五个正稳态 |
| [`electrocatalysis-limits`](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文](studies/electrocatalysis-limits/README.zh-CN.md) | `Electrochemistry` | Full Lean Kernel | 非平衡多步电催化中的严格全局动力学–热力学极限 |
| [`refined-bmv-d3-m5`](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](studies/refined-bmv-d3-m5/README.zh-CN.md) | `StatisticalMechanics` | Full Lean Kernel | 精细 BMV 下界猜想 $d = 3, m = 5$ 全阶数 $n \ge 1$ 与连续极限 |
| [`fancher-horowitz-tur`](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文](studies/fancher-horowitz-tur/README.zh-CN.md) | `StatisticalMechanics` | Full Lean Kernel | Fancher–Horowitz 非平衡响应猜想的尖锐阈值与机器验证 |
| [`phase-eq-nrtl`](studies/phase-eq-nrtl/) · [PDF](studies/phase-eq-nrtl/paper/main.pdf) · [中文](studies/phase-eq-nrtl/README.zh-CN.md) | `Thermodynamics` | Full Lean Kernel | 通用 $n$ 组分 NRTL 混合吉布斯自由能严格凸性的充分判据 |
| [`zz-unimodality-log-concavity`](studies/zz-unimodality-log-concavity/) · [PDF](studies/zz-unimodality-log-concavity/paper/main.pdf) · [中文](studies/zz-unimodality-log-concavity/README.zh-CN.md) | `OrganicAndInorganic` | Full Lean Kernel | Clar 多项式的对数凹性无界失效与顺接苯系物无条件单峰性 |

## 快速开始

```bash
# 1. 阅读一项研究（主页、已编译论文、中文深度导读）
ls studies/ && cat studies/lj2d-crystallization/README.md

# 2. 验证一项研究（先打印命令，再执行）
python3 -B scripts/verify.py perdew-sun-exact-exchange --dry-run
python3 -B scripts/verify.py lj2d-crystallization

# 3. 检查仓库完整性（不调用 Lean）
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

`python3 -B scripts/verify.py --list` 按 `chemlib` 领域列出全部 21 项研究及其验证命令。五分钟上手指南见 [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md)。

## 仓库布局与文档

```text
studies/    21 项自包含研究：paper/、README.md、README.zh-CN.md、evidence/、workspaces/
lean/       Lean 4 库：Papers/（8 套）、ComparatorChallenges/（8 个）、Conjectures/
docs/       GETTING_STARTED.md · CATALOG.md · ARCHITECTURE.md · REPRODUCIBILITY.md · AUDIT_ARCHIVE.md
registry/   studies.json · formalization.yaml · workspaces.json · statement_hashes.json
scripts/    verify.py · check_repo.py · check_statement_hashes.py · verify_axioms.sh · build_all.sh
vendor/     openai-math-persistence（Apache-2.0）
```

- **文档：** [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) · [`studies/README.md`](studies/README.md)
- **完整目录：** [`docs/CATALOG.md`](docs/CATALOG.md) —— 包含 8 套基础 `lean/Papers/` 论文形式化、8 项 `lean/ComparatorChallenges/` 经典对照挑战以及哈希锁定的开放目标 `SquareLatticeSAW`，同样按 `chemlib` 官方领域分组。
- **声明锁与审计：** 19 份经审计的声明文件按字节锁定于 [`registry/statement_hashes.json`](registry/statement_hashes.json)；历史双盲语义审计记录保存于 [`docs/AUDIT_ARCHIVE.md`](docs/AUDIT_ARCHIVE.md)。
- **工具链：** Lean `v4.36.0`、Mathlib `v4.36.0`、[`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) `v0.19.0`，锁定于 [`lean-toolchain`](lean-toolchain) 与 [`lake-manifest.json`](lake-manifest.json)。

## 许可与引用

代码与论文采用 Apache-2.0 许可（[`LICENSE`](LICENSE)）；`vendor/openai-math-persistence/` 第三方证明库保留其上游 Apache-2.0 署名。引用本档案时，请引用 `studies/<slug>/paper/` 下对应研究的已编译论文，并注明本仓库的固定提交。
