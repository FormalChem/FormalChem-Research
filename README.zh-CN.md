<div align="center">

# FormalChem-Research

**Lean 4 形式化化学研究档案 —— 19 项自包含研究，每项均包含已编译论文、机器验证的证明、验证证据与中文深度导读。**

<p>
  <img alt="Lean 4.36.0" src="https://img.shields.io/badge/Lean-4.36.0-2f4f4f?style=flat-square">
  <img alt="Mathlib v4.36.0" src="https://img.shields.io/badge/Mathlib-v4.36.0-1f6feb?style=flat-square">
  <img alt="chemlib v0.29.0" src="https://img.shields.io/badge/chemlib-v0.29.0-6f42c1?style=flat-square">
  <img alt="FormalChem v0.6.3" src="https://img.shields.io/badge/FormalChem-v0.6.3-2ea44f?style=flat-square">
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

- **v4.0.0 洁净原生重写：** 全部 19 项研究统一编译为位于 [`lean/`](lean/) 下的单个根 Lake 库 `FormalChemResearch`，共 **6,823 个模块 / 931,552 行**（含根聚合模块 `FormalChemResearch.lean`、上游审计模块、共享 `Common/` 基础设施与 19 棵研究模块树）。每项研究均自带 `Main.lean` 与 `Audit.lean`。
- **机器验证规模：** **54,545** 条显式定理与引理声明，经 **15,155** 条 `#print axioms` 指令审计 —— 其中 **238** 条不依赖任何公理，**14,917** 条仅依赖标准三公理 `{propext, Classical.choice, Quot.sound}`。单文件最长 **787 行**（0 个文件超过 800 行），禁用标记扫描为 **0**（`sorry`、`admit`、`axiom`、`native_decide`、`ofReduceBool`、`unsafe`、`implemented_by`、`CSimp`、`allowNonModules`、`Conjectures.`）。
- **19 项自包含研究**位于 [`studies/`](studies/) —— 共 **648 页已编译论文**，每项研究均配有中文深度导读，`studies/` 精简至 **566 个跟踪文件 / 39.6 MB**（按 Git 跟踪 blob 字节数计，$1\text{ MB}=10^6\text{ B}$）。全仓共跟踪 **7,438 个文件**。
- **锁定上游：** [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) `v0.29.0`（`cffec9b3`）与 [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) `v0.6.3`（`f8c2089a`），基于 `mathlib@v4.36.0`（`fc4f59e5`）与 Lean `v4.36.0`（`leanprover/lean4:v4.36.0`）。覆盖全部 19 项研究与 `Common/`（20 份审计账本）的上游压力测试确认所消费的上游声明存在 **0** 项数学或逻辑缺陷；升级至 `chemlib@v0.29.0` 与 `FormalChem@v0.6.3` 无需任何上游 API 修复。
- **验证标准：** 每条经内核检验的定理均无 `sorry`、无自定义公理，且仅依赖 `{propext, Classical.choice, Quot.sound}`（或不依赖任何公理）。每项研究均明确其信任边界 —— 哪些结论由 Lean 内核证明、哪些由精确算术重放认证、哪些在论文中解析证明。全部 **19/19** 个 `Main.lean` 入口按字节锁定于 [`registry/statement_hashes.json`](registry/statement_hashes.json)。

| 仓库 | 定位 |
|---|---|
| [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) | 经审计的核心库，提供官方化学领域名称与共享定义。 |
| [`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) | 在 `chemlib` 之上开展新化学形式化的开放孵化平台。 |
| **`FormalChem-Research`**（本仓库） | 研究成果及其原生 Lean 4 开发的可引用汇总档案。 |
| [`FormalChem/FormalChem-PDE`](https://github.com/FormalChem/FormalChem-PDE) | 连续偏微分方程对应仓库，形式化与离散证明互补的解析层面。 |
| [`formalchem.github.io`](https://formalchem.github.io) | 公开研究门户与可浏览目录。 |

<a id="featured-highlights"></a>
## 代表性成果

### 五篇合并旗舰长文

以下五篇研究各自将多篇原预印本统一为一篇权威长文；被吸收的合并前快照保存在不可变标签 `v3.1-pre-consolidation-archive`（`e5212f93`）中，可用 `git checkout v3.1-pre-consolidation-archive -- studies/<slug>` 取回任一目录。

- **非平衡多步电催化的严格全局极限（3 合 1）** —— 72 页，纯 Lean 内核。合并 `electrocatalysis-limits` + `dynamic-electrocatalysis` + `mechanism-falsification` 为一套理论：静态 Sabatier/线性标度天花板与 Tafel 曲率 No-Go（Part I）；周期与脉冲驱动的包络、纯电势 No-Go、结合能调控与电容频率截止（Part II）；由宏观极化曲线无参排伪机理、Frumkin 阈值与生成树响应盒界（Part III）。附研究级 `tools/`（`dynamic_electrocatalysis`、`mechanism_falsify`）。[研究主页](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文解读](studies/electrocatalysis-limits/README.zh-CN.md)
- **Fancher–Horowitz 非平衡响应猜想体系（2 合 1）** —— 41 页，纯 Lean 内核。合并 `fancher-horowitz-tur` + `fancher-horowitz-conjecture-c`：纯速率 A/B 尖锐阈值与伴随对偶，以及固定 $(W,d)$ 猜想 C 的环流极小极大对偶、全 $N$ 二值切割与完整五状态解决。[研究主页](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文解读](studies/fancher-horowitz-tur/README.zh-CN.md)
- **二维未截断 Lennard-Jones (12,6) 势的完整变分理论（3 合 1）** —— 70 页，纯 Lean 内核。合并 `lj2d-crystallization` + `lj2d-surface-energy` + `lj2d-clusters-and-morse`：100% 纯 Lean 4 证毕有限团簇 $N = 4, 5, 6, 7$ 的全局最优性与唯一性、壳层分解 $O(\sqrt{N})$ 表面能下界，以及精确零间隙结晶。[研究主页](studies/lj2d-crystallization/) · [PDF](studies/lj2d-crystallization/paper/main.pdf) · [中文解读](studies/lj2d-crystallization/README.zh-CN.md)
- **三维 Lennard-Jones 团簇 LJ8 与 LJ9 的精确全局最优性与唯一性（2 合 1）** —— 58 页，纯 Lean 内核（LJ8）+ Lean 内核与精确有理重放（LJ9）。合并三维 $\mathrm{LJ}_8$（100% 纯 Lean 4，能量宽度 $2 \times 10^{-48}$，零外部前提；Zenodo `10.5281/zenodo.25583006`）与三维 $\mathrm{LJ}_9$（Lean 4.36 条件总装 + 纯标准库 Zenodo 重放 `10.5281/zenodo.25597237`，能量宽度 $795/2^{157}$）；Part I 纯 Lean 下界解除 $L_8$ 前提；顶层 `LJ9.lean` 导入 Part I 的 `Assembly` 与 `SubclusterFloors` 并在 Lean 内关闭删除上界，5 个文件的 `Unconditional/LJ9/` 层不导入 Part I，其余 $N=9$ 层保持显式 `Replay` 接口。[研究主页](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文解读](studies/lj8-global-optimality/README.zh-CN.md)
- **截断耦合簇簇流形的完全交分类：CCD 与 CCSD（2 合 1）** —— 48 页，纯 Lean 内核。合并 `coupled-cluster-ccd` + `ccsd-complete-intersection`：全部 6 对 CCD 与 4 对 CCSD 的完全交分类、临界 CCD 情形 $Z_{\mathrm{CCD}}(4,11)$、五电子整数秩证书，以及向任意代数闭特征零域的推广。[研究主页](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文解读](studies/coupled-cluster-ccd/README.zh-CN.md)

### 其他代表性成果

- **Perdew–Sun 精确交换上界** —— 对全部有限秩、迹类与紧单粒子约化密度矩阵，v4 根库无条件证毕全局 Perdew–Sun 精确交换上界（$D=128$）：$C < 1.091996806736$、$C/2^{1/3} < 0.866718439880 < 0.867$ 与 $F_x < 1.173526710847 < 1.174$，并证毕精确双电子常数 $C_2 = C_1 > 1.091817185$。更紧的 $D=512$ 常数（$C < 1.091839549855$、$F_x < 1.173357712963$）为归档于 `v3.0-pre-overhaul-archive` 的 v3 高分辨率伴随件，v4 未重跑。[研究主页](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文解读](studies/perdew-sun-exact-exchange/README.zh-CN.md)
- **精细 Bessis–Moussa–Villani 猜想 $d = 3, m = 5$** —— 对一切阶数 $n \ge 1$ 及五次连续极限的无条件证明。[研究主页](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文解读](studies/refined-bmv-d3-m5/README.zh-CN.md)
- **酶促化学反应网络理论** —— 两项公开猜想的机器验证解答：任意环长的 Joshi–Nguyen 猜想 9.1，以及全 16 参数正象限上的 Vassena 猜想 3.1。[研究主页](studies/enzyme-crnt/) · [PDF](studies/enzyme-crnt/paper/main.pdf) · [中文解读](studies/enzyme-crnt/README.zh-CN.md)
- **Mohar 中位数特征值猜想** —— 对最大度不超过 $d$ 的任意图及任意整数 $d \ge 2$，证明 $|\lambda_h|, |\lambda_l| \le \sqrt{d-1}$，并给出平均度松弛的反例与定量谱隙。[研究主页](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文解读](studies/mohar-median-eigenvalues/README.zh-CN.md)

## v4.0.0 原生架构、出版规范与归档边界

- **单一根 Lake 库：** [`lakefile.toml`](lakefile.toml) 声明版本 `4.0.0`，仅含一个库 `FormalChemResearch`（`srcDir = "lean"`、`roots = ["FormalChemResearch"]`、`globs = ["FormalChemResearch.*"]`、`defaultTargets = ["FormalChemResearch"]`）。每项研究位于 `lean/FormalChemResearch/<Study>/`，均自带 `Main.lean` 与 `Audit.lean`；仓内无 `vendor/` 目录、无 `allowNonModules` 选项、无 `Conjectures.*` 命名空间。全项目强制 `warningAsError = true`、`autoImplicit = false` 与 `relaxedAutoImplicit = false`。
- **schema v2 注册表：** [`registry/formalization.yaml`](registry/formalization.yaml) 共 **21** 条目（`upstream-audit`、`common` 与 19 项研究；20 个审计目标，产生 15,141 条登记审计报告）；[`registry/studies.json`](registry/studies.json) 收录 19 项研究；[`registry/workspaces.json`](registry/workspaces.json) 记录单一根库、19 个 rooted verifier 与 3 个外部证书归档（`morse3d`、`lj2d`、`lj8`）；[`registry/statement_hashes.json`](registry/statement_hashes.json) 锁定全部 19 个 `Main.lean` 入口的 SHA-256 摘要。
- **验证入口：** `scripts/verify.py <slug> [--in-tree-only | --full-replay]`、`scripts/verify_axioms.sh --all-registered`、`scripts/build_all.sh` 与 `scripts/v4_link_cache.sh`（可选辅助脚本，将 worktree 本地的 `.lake/packages` 链接到共享的预编译依赖缓存）。
- **统一出版模板：** 全部 19 个 `studies/<slug>/paper/` 目录均附带与 [`templates/formalchem-paper.sty`](templates/formalchem-paper.sty) 逐字节一致的副本（`\fcPaperMeta` 结构化元数据、信任边界框、统一章节与页眉页脚样式）。插图与 TikZ 架构图遵循共享 [`templates/formalchem_figstyle.py`](templates/formalchem_figstyle.py) 色板与样式；操作约定见 [`templates/README.md`](templates/README.md)。
- **正文证明数学化：** 此前在正文证明中夹杂 Lean 的论文均已在正文给出层级 B 数学证明，声明–定理对照表统一移至文末。
- **工具按研究归置：** 配套 Python 工具仅位于 **3** 项研究的 `studies/<slug>/tools/` 下：`electrocatalysis-limits`（含被吸收的 `dynamic_electrocatalysis` 与 `mechanism_falsify` 工具）、`fancher-horowitz-tur` 与 `mlip-mechanism-faithfulness`。公开仓无顶层 `tools/` 目录。
- **历史归档以 Git 标签与 Zenodo 永久归档为准，而非仓内路径：** 完整 v3 目录树（含 `lean/Papers/`、`lean/ComparatorChallenges/`、`lean/Conjectures/`、`vendor/openai-math-persistence/` 以及各研究 `workspaces/` 目录及其 `.ARCHIVE.md` 指针）保存在不可变标签 **`v3.2-legacy-archive`**（`953dd5fb`）中。三个超重型非根目录仍归档于 **`v3.0-pre-overhaul-archive`**（`cf85a86c`）：
  - `studies/morse8-global-optimality/evidence/morse8_data/orbits/` —— 385 个文件 / 286 MB：`git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits`
  - `studies/perdew-sun-exact-exchange/workspaces/Stage8Universal/` —— 3,768 个文件 / 92 MB（v3 `D=128` / `D=512` 验证器）：`git checkout v3.0-pre-overhaul-archive -- studies/perdew-sun-exact-exchange/workspaces/Stage8Universal && git restore --staged studies/perdew-sun-exact-exchange/workspaces/Stage8Universal`
  - `studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN/` —— 5,101 个文件 / 33 MB：`git checkout v3.0-pre-overhaul-archive -- studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN && git restore --staged studies/refined-bmv-d3-m5/workspaces/Phase7D3M5AllN`
  - 外部证书归档永久保存于 Zenodo：`10.5281/zenodo.25580820`（`morse8`，10,710,694,065 字节）、`10.5281/zenodo.25583006`（`lj8`）、`10.5281/zenodo.25597237`（`lj9`）与 `10.5281/zenodo.25580806`（`lj2d` 团簇）。

<a id="research-studies-19"></a>
## 研究项目（19）

严格按 [`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) 官方领域名称分组。验证口径：**纯 Lean 内核** = 主要结果经内核证明；**Lean 内核 + 精确有理重放** = Lean 健全性内核加无求解器精确有理证书重放；**Lean 证书 + 论文解析** = 内核检验的证书层，解析证明在论文中。各项研究的模块数、行数、定理数、公理审计与验证命令见 [`docs/CATALOG.md`](docs/CATALOG.md)。

### QuantumChemistry（6）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`be-ionization`](studies/be-ionization/) · [PDF](studies/be-ionization/paper/main.pdf) · [中文](studies/be-ionization/README.zh-CN.md) | Lean 证书 + 论文解析 | 铍电离界 $N_c(4) \le 6$ |
| [`coupled-cluster-ccd`](studies/coupled-cluster-ccd/) · [PDF](studies/coupled-cluster-ccd/paper/main.pdf) · [中文](studies/coupled-cluster-ccd/README.zh-CN.md) | 纯 Lean 内核 | CCD + CCSD 合并旗舰（48 页）：截断 CCD 与 CCSD 簇流形的完全交分类（6 对 CCD、4 对 CCSD）、五电子整数秩证书与特征零域推广 |
| [`coulomb-hk-vrep`](studies/coulomb-hk-vrep/) · [PDF](studies/coulomb-hk-vrep/paper/main.pdf) · [中文](studies/coulomb-hk-vrep/README.zh-CN.md) | Lean 证书 + 论文解析 | 三维库仑系统的定量 Hohenberg–Kohn 反演 |
| [`muller-q2-atomic`](studies/muller-q2-atomic/) · [PDF](studies/muller-q2-atomic/paper/main.pdf) · [中文](studies/muller-q2-atomic/README.zh-CN.md) | Lean 证书 + 论文解析 | 物理自旋 $q = 2$ 下 Müller 下界猜想的条件性单核反例（依赖外部 $Z^0$ 端点）、CHF 双侧失效与 He 类（$N = 2$）临界指数 $\alpha_c = 1/2$ |
| [`perdew-sun-exact-exchange`](studies/perdew-sun-exact-exchange/) · [PDF](studies/perdew-sun-exact-exchange/paper/main.pdf) · [中文](studies/perdew-sun-exact-exchange/README.zh-CN.md) | 纯 Lean 内核 | 全局 Perdew–Sun 精确交换上界 $C < 1.091996806736$、$C/2^{1/3} < 0.866718439880 < 0.867$、$F_x < 1.173526710847 < 1.174$ 与 $C_2 = C_1 > 1.091817185$（v4 根库 $D=128$ 结果；更紧的 $D=512$ 常数 $C < 1.091839549855$、$F_x < 1.173357712963$ 为归档于 `v3.0-pre-overhaul-archive` 的 v3 伴随件，v4 未重跑） |
| [`universal-ionization-67`](studies/universal-ionization-67/) · [PDF](studies/universal-ionization-67/paper/main.pdf) · [中文](studies/universal-ionization-67/README.zh-CN.md) | 纯 Lean 内核 | 对一切核电荷 $Z \ge 1$ 的 $N_c(Z) \le Z + 160\,Z^{6/7}$ |

### Structure（3）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`lj8-global-optimality`](studies/lj8-global-optimality/) · [PDF](studies/lj8-global-optimality/paper/main.pdf) · [中文](studies/lj8-global-optimality/README.zh-CN.md) | 纯 Lean 内核（LJ8）+ Lean 内核与精确有理重放（LJ9） | 三维 $\mathrm{LJ}_8$ + $\mathrm{LJ}_9$ 合并旗舰（58 页）：纯 Lean 4 证毕 $\mathrm{LJ}_8$ 的全局最优性与 $E(3) \times S_8$ 唯一性（$C_s$ 帽五角双锥；能量宽度 $2 \times 10^{-48}$；零外部前提）与 $\mathrm{LJ}_9$ 的精确全局最优性与 $E(3) \times S_9$ 唯一性（$C_{2v}$ 三帽三棱柱；能量宽度 $795/2^{157}$；Zenodo `10.5281/zenodo.25597237` 纯标准库重放） |
| [`mohar-median-eigenvalues`](studies/mohar-median-eigenvalues/) · [PDF](studies/mohar-median-eigenvalues/paper/main.pdf) · [中文](studies/mohar-median-eigenvalues/README.zh-CN.md) | 纯 Lean 内核 | Mohar 中位数特征值猜想的解决与定量谱隙 |
| [`morse8-global-optimality`](studies/morse8-global-optimality/) · [PDF](studies/morse8-global-optimality/paper/main.pdf) · [中文](studies/morse8-global-optimality/README.zh-CN.md) | 纯 Lean 内核 | 三维八粒子 Morse 团簇在 $\rho = 3$ 处的全局最优性与唯一性；v4 树内验证覆盖 111 模块核心、113 个动态覆盖分片以及归档分片样本 `7_0.json` / `8_390.json`，完整 10.7 GB Zenodo 数据集重放（9,194 分片，`--full-replay`）未在 v4 重跑（原始完整重放记录保留于 v3 归档） |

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
| [`fancher-horowitz-tur`](studies/fancher-horowitz-tur/) · [PDF](studies/fancher-horowitz-tur/paper/main.pdf) · [中文](studies/fancher-horowitz-tur/README.zh-CN.md) | 纯 Lean 内核 | Fancher–Horowitz A/B + 猜想 C 合并旗舰（41 页）：纯速率尖锐阈值与伴随对偶，以及环流极小极大对偶、全 $N$ 二值切割与完整五状态解决 |
| [`refined-bmv-d3-m5`](studies/refined-bmv-d3-m5/) · [PDF](studies/refined-bmv-d3-m5/paper/main.pdf) · [中文](studies/refined-bmv-d3-m5/README.zh-CN.md) | 纯 Lean 内核 | 精细 BMV 下界猜想 $d = 3, m = 5$ 全阶数 $n \ge 1$ 与连续极限 |

### Electrochemistry（2）

| 研究 · 论文 · 中文 | 验证口径 | 成果 |
|---|---|---|
| [`electrocatalysis-limits`](studies/electrocatalysis-limits/) · [PDF](studies/electrocatalysis-limits/paper/main.pdf) · [中文](studies/electrocatalysis-limits/README.zh-CN.md) | 纯 Lean 内核 | 电催化 3 合 1 合并旗舰（72 页）：严格静态动力学–热力学极限、周期/脉冲驱动包络，以及由宏观极化曲线无参排伪机理；含研究级 `tools/` |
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

# 2. 验证一项研究的原生模块（先打印命令，再执行）
python3 -B scripts/verify.py lj2d-crystallization --dry-run
python3 -B scripts/verify.py lj2d-crystallization --in-tree-only

# 3. 构建整个库并审计全部登记声明
bash scripts/build_all.sh
scripts/verify_axioms.sh --all-registered

# 4. 检查仓库完整性（不调用 Lean）
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_statement_hashes.py
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_repo.py --skip-axioms
```

`check_repo.py --skip-axioms` 校验 19 个 `Main.lean` 入口锁、注册表路径、归档路径、研究注册表、原生模块映射、大小写冲突、被跟踪缓存文件、相对链接零断链、v3 论文校验（19/19 份样式副本与 `templates/formalchem-paper.sty` 逐字节一致，19/19 份 PDF 的 `Title`/`Author` 元数据齐备）、零 TeX 中间文件与 Lake `srcDir`；去掉 `--skip-axioms` 还会执行 `scripts/verify_axioms.sh --all-registered`。`python3 -B scripts/verify.py --list` 按 `chemlib` 领域列出全部 19 项研究及其验证命令。五分钟上手指南见 [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md)。

## 仓库布局与文档

```text
studies/    19 项自包含研究：paper/、README.md、README.zh-CN.md、evidence/、tools/（3 项研究）
lean/       单一根 Lake 库 FormalChemResearch：6,823 个模块（根聚合模块、UpstreamAudit、Common/、19 棵研究模块树）
templates/  formalchem-paper.sty · formalchem_figstyle.py · README.md（v3.0 出版规范）
docs/       GETTING_STARTED.md · CATALOG.md · ARCHITECTURE.md · REPRODUCIBILITY.md
registry/   studies.json · workspaces.json · formalization.yaml · statement_hashes.json（schema v2）
scripts/    verify.py · check_repo.py · check_statement_hashes.py · verify_axioms.sh · build_all.sh · build_queue.sh · v4_link_cache.sh
```

- **文档：** [`docs/GETTING_STARTED.md`](docs/GETTING_STARTED.md) · [`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md) · [`docs/REPRODUCIBILITY.md`](docs/REPRODUCIBILITY.md) · [`docs/CATALOG.md`](docs/CATALOG.md) —— 完整目录逐项列出每项研究的原生 Lean 模块树、实测规模、公理审计与验证命令，并收录共享 `Common/` 基础设施与上游审计模块。
- **不可变归档标签：** `v3.2-legacy-archive`（`953dd5fb`）保存 v4 原生重写之前的最后一版 v3 目录树，含 `lean/Papers/`、`lean/ComparatorChallenges/`、`lean/Conjectures/`、`vendor/openai-math-persistence/` 与全部研究的 `workspaces/` 目录；`v3.1-pre-consolidation-archive`（`e5212f93`）保存 5 组旗舰长文合并为 19 项研究之前的全部 26 项研究，含 7 个被吸收的研究目录；`v3.0-pre-overhaul-archive`（`cf85a86c`）保存瘦身前的 v3.0 完整目录树，包含上列三个归档目录及全部验证资产；`v2.0-pre-cleanup-archive` 保存清理前的完整目录树，包含已取代的探索性工作区与论文归档；`v1.0-chemlib-v0.5.0-archive` 保存 `chemlib@v0.9.0` 之前的历史快照。任一标签均可通过 `git checkout <tag> -- <path>` 取回。
- **工具链：** Lean `v4.36.0`、Mathlib `v4.36.0`（`fc4f59e5`）、[`FormalChem/chemlib`](https://github.com/FormalChem/chemlib) `v0.29.0`（`cffec9b3`）、[`FormalChem/FormalChem`](https://github.com/FormalChem/FormalChem) `v0.6.3`（`f8c2089a`），锁定于 [`lean-toolchain`](lean-toolchain) 与 [`lake-manifest.json`](lake-manifest.json)。

<a id="citation"></a>
## 许可与引用

代码与论文采用 Apache-2.0 许可（[`LICENSE`](LICENSE)）；锁定的依赖（`chemlib`、`FormalChem`、Mathlib）保留其各自上游许可。引用元数据见 [`CITATION.cff`](CITATION.cff)。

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
