# 三维八粒子 Morse 团簇（$\rho = 3$）全局最优性与唯一性的全内核机器证明

> **一句话核心结论**：在无截断、无平滑化假设的三维连续空间 $(\mathbb{R}^3)^8$ 中，八粒子 Morse 势能（作用程参数 $\rho = 3$）在精确的 $D_{2d}$ 对称扭棱锲形体（十二面体）构型处取得严格全局极小，且在三维欧氏群 $\mathrm{E}(3) = \mathrm{O}(3) \ltimes \mathbb{R}^3$ 与粒子置换群 $S_8$ 意义下**全局唯一**；从可达性、分离界、全部 436 张弱对图的穷举与排除，到候选构型局部化与 32 切片 Hessian 刚性，全流程均在 **Lean 4.36.0 内核中零假设证毕**，不再保留任何外部数值重放环节。
>
> - **英文原题**：*Unconditional Machine-Checked Proof of Global Optimality and Uniqueness for the Eight-Particle Three-Dimensional Morse Cluster at $\rho = 3$*（25 页，[阅读全文 `main.pdf`](paper/main.pdf) | [LaTeX 源码 `main.tex`](paper/main.tex)）
> - **核心 Lean 4 定理**：`Morse8.unique_unconditional`（完整重放生成的定理；依赖公理严格限于 `[propext, Classical.choice, Quot.sound]`）。v4 仓内包 [`lean/FormalChemResearch/Morse8GlobalMin/`](../../lean/FormalChemResearch/Morse8GlobalMin/) 共 111 模块 / 13,768 行 / 695 定理，`Audit.lean` 含 45 条 `#print axioms` 条目；现地条件总装定理为 `Morse8.unique_of_replay`，审计日志位于 [`evidence/logs/`](evidence/logs/)
> - **归档轨道数据**：`evidence/morse8_data/orbits/`（385 文件，286 MB）已从工作树剥离并保存在标签 `v3.0-pre-overhaul-archive`，见同级指针 [`evidence/morse8_data/orbits.ARCHIVE.md`](evidence/morse8_data/orbits.ARCHIVE.md)；现地保留 `cell_coefficients.json`、`orbit_coefficients.json`、`projection_coefficients.json`。
> - **外置证书归档（Zenodo）**：DOI [`10.5281/zenodo.25580820`](https://doi.org/10.5281/zenodo.25580820)，文件 `morse8_certificates_v1.tar.zst`（10,710,694,065 字节，内含 545 份 M8 证书归档与 385 份轨道数据），仅完整重建 `--full-replay` 需要，步骤见下文“验证命令”。

---

## 一、问题背景与主要证明障碍

原子团簇的基态构型问题，是物理化学、计算材料与非凸全局优化交界处最经典的难题之一：把 $N$ 个相同的粒子放进三维空间，让它们两两之间按给定的对势相互作用，总势能最低的几何构型究竟长什么样？

1929 年，Philip M. Morse 提出了描述双原子分子振动的指数型对势：

$$V_\rho(r) = \bigl(e^{\rho(1-r)} - 1\bigr)^2 - 1 = e^{-2\rho(r-1)} - 2e^{-\rho(r-1)}, \qquad r \ge 0.$$

与大家更熟悉的 Lennard–Jones $(12,6)$ 势相比，Morse 势多了一个可调的“作用程参数” $\rho > 0$：$\rho$ 越大，势阱越窄、作用越短程（在平衡距离 $r=1$ 附近，$\rho=6$ 与 Lennard–Jones 势具有相同的二阶曲率）；$\rho$ 越小，势阱越宽、长程吸引越强。对于三维空间中的 $N$ 个粒子 $X = (x_1,\dots,x_N) \in (\mathbb{R}^3)^N$，体系总能量为全部 $\binom{N}{2}$ 对粒子的无截断对势之和：

$$E_{N,\rho}(X) = \sum_{1 \le i < j \le N} V_\rho\bigl(\|x_i - x_j\|\bigr).$$

当 $N \le 4$ 时，所有粒子两两之间都能同时保持在理想键长 $r = 1$（二聚体、正三角形、正四面体），不存在几何阻挫，基态能量无条件等于 $-\binom{N}{2}$。从 $N = 5$ 开始，三维欧氏空间无法再容纳全部边长为 $1$ 的完全图，几何阻挫正式登场。到了 $N = 8$，Doye、Wales 与 Berry（1995）通过能量面探索发现了一个极具代表性的**结构相变**：
- 在短程区（如 $\rho = 6$），基态与 $\mathrm{LJ}_8$ 一致，是低对称性的 $C_s$ 戴帽五角双锥；
- 在长程区（如 $\rho = 3$），柔和的长程吸引让体系偏爱整体更紧凑的几何结构，基态跃迁为高对称性的 **$D_{2d}$ 扭棱锲形体**（snub disphenoid / 8 顶点十二面体），能量约为 $-22.04290079$。

然而，在 24 维连续构型空间（扣除 6 个刚体自由度后仍有 18 维）里，“用盆地跳跃等启发式算法搜到过最低能量”与“给出数学上无懈可击的全局最优性与唯一性证明”，中间隔着三堵极难翻越的墙：

1. **重合处有限值与较软排斥核**：Lennard–Jones 势在 $r \to 0$ 时以 $r^{-12}$ 剧烈发散，天然阻止粒子靠得太近；而 $V_3(0) = (e^3 - 1)^2 - 1 \approx 363.258$ 是有限数，排斥壁远没有 $r^{-12}$ 陡峭，想要证明任何极小构型的最小间距不会过小，难度显著更高。
2. **强烈的长程多体耦合**：在 $\rho = 3$ 下，即便两粒子相距 $r \approx 1.6$，对势仍有 $V_3(1.6) \approx -0.30$（相比之下 Lennard–Jones 势在此处仅约 $-0.115$）。远距离粒子之间依然强耦合，仅靠粗略的近邻计数会留下数百张难以分辨的拓扑竞争图。
3. **超越函数与“外部脚本信任缺口”**：$V_3(\sqrt{q})$ 关于距离平方 $q = \|x_i - x_j\|^2$ 是超越函数而非有理函数。此前针对 $N = 5, 6, 7, 8$ 团簇的严格计算机辅助证明（包括本团队的二维 $\mathrm{LJ}_{5\text{--}7}$ 与三维 $\mathrm{LJ}_8$ 论文，以及近期关于 $\mathrm{LJ}_{6,7}$ 的工作），通常只在证明助手里核验抽象组装框架，而把庞大的分支定界与区间算术证书留在证明助手之外用独立脚本重放。

本论文针对三维八粒子长程 Morse 团簇 $M_8(3.0)$ 解决了上述障碍：将**每一条解析引理、每一张图的组合分类、每一枚半正定二次证书以及最终的局部刚性证明全部纳入 Lean 4.36.0 内核**，完成了零假设、无外部数值重放的三维八粒子团簇全局最优性与唯一性机器证明。

---

## 二、核心结论速览

论文主定理（论文 Theorem 1.1，`Morse8.unique_unconditional`）的精确形式化陈述为：

$$\texttt{GlobalMinimizer}\; E_8\; Y^\star \;\wedge\; \forall X \in (\mathbb{R}^3)^8,\;\bigl(\texttt{GlobalMinimizer}\; E_8\; X \;\leftrightarrow\; X \sim Y^\star\bigr).$$

其中 $Y^\star$（`Morse8.criticalPoint`）是由四参数 $D_{2d}$ 轨道模型经压缩映射严格构造出的无碰撞、质心居中、梯度严格为零的精确临界构型，$\sim$ 表示在全欧氏群 $\mathrm{E}(3)$（含反射）与粒子置换群 $S_8$ 作用下的全等关系。下表汇总了论文中由 Lean 内核直接认证的关键常数与结构指标（与 `main.pdf` 正文及 Table 1–Table 6 一致，十进制列为四舍五入值）：

| 核心指标 | 论文中的精确有理数 / 认证值 | 十进制近似值 | 对应论文位置与 Lean 声明 |
| :--- | :--- | :--- | :--- |
| 能量上界目标 $U_8$ | $-2204290079 / 10^8$ | $-22.042900790$ | Sec. 1.2 / 2.3，`Morse8.target`、`archived_upper` |
| 精确基态能量 $E_8(Y^\star)$ | $< U_8$（余量 $\approx 8.689 \times 10^{-10}$） | $\approx -22.042900790869$ | Sec. 2.2，Table 2，`Morse8.criticalPoint` |
| 七粒子保留能量下界 $L_7$ | $-4388240251 / 250000000$ | $-17.552961004$ | Sec. 3.2，`Morse8.seven_floor`（覆盖全部 40/40 张图） |
| 初始 / 强最小间距下界 | $1367/2000 \;\to\; 3987/5000$ | $0.6835 \;\to\; 0.7974$ | Sec. 3.3，`initial_separation`、`separation_of_seven` |
| 弱对截断半径与强对上限 | $160397/100000$、$401/250$ | $1.60397$、$1.60400$ | Sec. 3.3，`weakRadius`、`strongMax` |
| 八粒子团簇直径上界 | $< 1265 / 512$ | $< 2.470703125$ | Sec. 3.1，`diameter_eight` |
| 弱对图穷举与排除 | $436 = 425(\text{直接}) + 10(\text{高次}) + 1(\text{候选})$ | 100% 互不相交覆盖 | Sec. 4，Table 3，`census_complete`、`candidate_only` |
| 候选图 $G_{390}$ 局部化误差 | $\texttt{boxError} \le 0.00212363$ | $< 0.00410565$（容限） | Sec. 6.1，`Orbit8_390`、`localizedBox_sound` |
| 临界 Gram 特征值下界 $\lambda_0$ | $5205831 / 4194304$ | $1.241166830$ | Sec. 2.2 / 6.2，`critical_gram` |
| 局部刚性球半径 $R$ 与 Hessian 积分 | $R = 15/512$；积分 $= 91167/1024000$ | $0.029297$；$0.089030 > 0$ | Sec. 6.3，`local_certificate`、`total_positive` |

## 验证命令

v4 仓内构建、公理审计与动态验证（`chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0`）：

```bash
lake build FormalChemResearch.Morse8GlobalMin.Main FormalChemResearch.Morse8GlobalMin.Audit
python3 -B scripts/verify.py morse8-global-optimality --in-tree-only

# 现地 113 个分片（动态分离覆盖 + 45 个投影系数分组）
python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py --jobs 8

# 归档样本 7_0.json：19 个分片，语义排除定理 Morse8.septet_0
python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py \
  --sample-orbit studies/morse8-global-optimality/evidence/morse8_data/orbits/7_0.json --jobs 8
```

默认现地模式不生成 `CombinedResult`，也不检查主定理 `unique_unconditional`；它编译 Stage 1 与 `Full/` 模块以及分离/Gram 覆盖和 45 个投影系数分组。

完整主定理验证（`--full-replay`）在 Lean 内核中端到端重建 `Morse8.unique_unconditional`（重新生成全部 9,194 个分片模块，共 9,280 个模块），v4 未重跑该 10.7 GB 全量重放。它需要外置证书数据，该数据已作为开放获取（CC-BY-4.0）数据集公开发布于 Zenodo：DOI [`10.5281/zenodo.25580820`](https://doi.org/10.5281/zenodo.25580820)（<https://zenodo.org/records/25580820>）。

| 项目 | 内容 |
|---|---|
| 文件 | `morse8_certificates_v1.tar.zst`（单一文件） |
| 大小 | 10,710,694,065 字节 |
| MD5 | `96781ffd452b1d91c9654d0de53bd26f` |
| SHA-256 | `da911b217d50b2851963f2eafb29759274853c1891b28d0eb40d7f46dfb80fae` |
| 内容 | 解包后共 1,093 个文件：545 份 M8 证书归档（`morse3d/results_m8_rho3/archives/`，10,492,616,750 字节）；48 份用于小团簇临界盒与七粒子普查的团簇文件（`morse3d/results_base/` 3 份、`morse3d/results_m7_rho3/` 45 份）；385 份轨道数据（与标签 `v3.0-pre-overhaul-archive` 逐字节一致）；`Morse8Lean/` 源码与生成脚本；3 个共享基础模块；`m8_engine/` 源码；3 个系数 JSON；`lean-toolchain` 与 `lake-manifest.json`；`SHA256SUMS.txt` 清单 |

在仓库根目录的干净检出中（`.lake/packages` 已有预编译 Mathlib）依次执行：下载并校验归档、解包并逐文件校验、从标签恢复轨道数据、设置两个目录变量、运行完整重建：

```bash
Z=$HOME/morse8-zenodo; F=morse8_certificates_v1.tar.zst; mkdir -p "$Z"
H=da911b217d50b2851963f2eafb29759274853c1891b28d0eb40d7f46dfb80fae
curl -fL -o "$Z/$F" \
  "https://zenodo.org/api/records/25580820/files/$F/content"
echo "$H  $Z/$F" | sha256sum -c -
tar --zstd -xf "$Z/$F" -C "$Z"
(cd "$Z/morse8_certificates_v1" && sha256sum --quiet -c SHA256SUMS.txt)
O=studies/morse8-global-optimality/evidence/morse8_data/orbits
git checkout v3.0-pre-overhaul-archive -- "$O" && git restore --staged "$O"
M=$Z/morse8_certificates_v1/morse3d
export MORSE3D_ROOT="$M" MORSE8_ARCHIVES="$M/results_m8_rho3/archives"
python3 -B scripts/verify.py morse8-global-optimality --full-replay
python3 -B lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py \
  --full-replay --archives "$MORSE8_ARCHIVES" --clusters "$MORSE3D_ROOT" --jobs 8
```

`scripts/verify.py morse8-global-optimality` 不加参数时仅执行现地命令；`--full-replay` 会先校验完整 385 文件轨道集合与 `$MORSE8_ARCHIVES` / `$MORSE3D_ROOT` 路径，再运行 `lake build` 与 `lean/FormalChemResearch/Morse8GlobalMin/scripts/verify.py --full-replay --archives "$MORSE8_ARCHIVES" --clusters "$MORSE3D_ROOT" --jobs 8`。缺少 `orbits/` 时 `scripts/orbit_data.py` 会抛出带恢复命令的 `FileNotFoundError`，不会静默返回空集。

解包后的归档（v3 目录布局）包含全部所需研究源码、证书与轨道数据（仅需由本地 Lean 环境提供预编译 Mathlib 的 `.lake/packages`），可使用 Zenodo 记录中给出的命令在解包目录内执行：

```bash
cd "$HOME/morse8-zenodo/morse8_certificates_v1"
python3.12 -B studies/morse8-global-optimality/workspaces/Morse8Lean/verify.py \
  /path/to/FormalChem-Research/.lake/packages \
  --archives morse3d/results_m8_rho3/archives --clusters morse3d -j 1
```

---

## 三、证明架构：四大核心几何与代数思想

这篇 25 页论文的核心在于通过四个相互衔接的数学构造，把 24 维非凸连续优化问题逐步化约为机器内核可以高效核验的有限代数结构。

```mermaid
flowchart TD
    A["1. 坐标间隙压缩与见证构造<br/>(Attainment / Critical / Witness)<br/>无条件可达 + E8 < -22.04290079 + 弱边 <= 8"] --> B["2. 归纳子团簇下界<br/>(RankFive / Seven / SeptetCatalogue)<br/>40/40 张七顶点图全部证毕 -> seven_floor"]
    B --> C["3. 虚拟粒子维里分离<br/>(Virtual / SeparationTails / Strong)<br/>r_min 从 0.6835 跃升至 0.7974"]
    C --> D["4. 单边递推弱对图普查<br/>(Census / Catalogue)<br/>4,695 次单边扩张覆盖全部 436 张图"]
    D --> E["5. 435 张非候选图互不相交排除<br/>(Stress / Gram / Rank / Projected / OrbitOctets)<br/>57维投影力二次证书 + 56位打包Gram + 轨道复用"]
    D --> F["6. 候选图 G_390 局部化<br/>(Orbit8_390 / LocalizedBox)<br/>741 叶 = 718 二次证书 + 22 对称复用 + 1 局部盒"]
    E --> G["7. 定量 Procrustes 粘合与 32 切片 Hessian<br/>(Rigidity / GeneralRigidityUniqueness / Local)<br/>进入 18 维刚性切片球 R=15/512 -> 严格局部极小"]
    F --> G
    G --> H["主定理（完整重放，Phase 15 记录）: Morse8.unique_unconditional<br/>(9,280 模块 / 2,253,101 声明 / 仅标准三公理)"]
```

### 1. 坐标间隙压缩：不靠归纳下界直接证全局可达（Section 2.1）
处理无界空间中的团簇极小值，传统做法要先证明子团簇能量严格次可加，防止粒子“逃逸到无穷远”。本文在 `Attainment.lean` 中给出了一个简洁的几何构造：对任意构型的三个坐标轴分别做**间隙压缩**（Lemma 2.1，`compress_axis`）——凡是相邻排序粒子之间超过 $1$ 的坐标间隙都被压缩到至少 $1$ 且不超过原间隙（满足 $\min(1, x_j - x_i) \le y_j - y_i \le x_j - x_i$），而不大于 $1$ 的坐标差则保持原样。几何上，这保证了任何距离真正缩小的粒子对，压缩之后间距仍然 $\ge 1$。由于 $V_3(r)$ 在 $[1,\infty)$ 上单调递增，总能量必然单调不升，从而直接把全局极小点限制在紧立方体 $[0,n]^{3n}$ 中，省去了复杂的逃逸分析。

### 2. 虚拟粒子维里分离：把最小间距从 $0.6835$ 推到 $0.7974$（Section 3.2–3.3）
仅靠“删去一个顶点、利用七粒子下界 $L_7$”的星形预算，只能得到较松的最小间距 $r_{\min} > 1367/2000 = 0.6835$，不足以支撑后续图根上的快速排除。为了把这根门槛推高到 $3987/5000 = 0.7974$，论文结合了驻点的一阶**维里恒等式**、**轴向力平衡**以及“虚拟粒子融合”技巧：
- 先用内核完整证毕七粒子团簇的全部 40 张弱对图（其中唯一的 $D_{5h}$ 五角双锥候选图 $G_{2380}$ 借助 21 维距离平方空间的后验 Newton 收缩被锁死在半径 $10^{-23}$ 的管状邻域内），得到近乎锐利的七粒子下界 $L_7 = -17.552961004$（`seven_floor`）；
- 随后，针对任意驻点构型中最紧的一对粒子 $(i,j)$，把整团簇按 $23/24$ 略微收缩，并将 $(x_i, x_j)$ 融合成一个位于 $\frac{23}{24}(\frac{7}{10} x_i + \frac{3}{10} x_j)$ 处的“虚拟粒子”，构造成两个新的无碰撞七粒子团簇并分别套用 $L_7$。这一步把背景 15 条边的复杂相互作用全部吸收进精确的一维径向比较与三维三角形比较中（尾部 $r \ge 5$ 与 $a/r \ge 18/5$ 纯解析封口，紧核心区域由 $1{,}238 + 3{,}272 = 4{,}510$ 个区间网格在内核中一次性证毕），直接排除任何间距小于 $0.7974$ 的驻点构型。

### 3. 57 维投影力二次证书、56 位打包 Gram 与自同构轨道复用（Section 4–5）
强分离成立后，凡是能量不超过 $U_8$ 的构型最多只有 8 条“弱边”（$V_3(r) \ge -3/10$，必然满足 $r \ge 1.60397$）。通过 4,695 次单边扩张校验，内核独立确认 436 张弱对图构成了全部 8 顶点 $\le 8$ 边无标号图的完备普查（无需信任外部图规范化程序）。

这 436 张图被划分为 9 个互不相交的家族：前四类轻量方法加上高次顶点删除（共五类，对应 Table 3 的 rows 1–4 和 8）直接排除了 355 张图，余下 81 张较难的图（包括全强边空图 $G_0$、单弱边图 $G_1$ 和候选图 $G_{390}$）存在非平凡的三维刚性阻碍。论文为此构造了运行在 **$(1 + 2\binom{N}{2})$ 维提升空间**（八粒子为 57 维，七粒子为 43 维）$\{1\} \cup \{q_e\} \cup \{\gamma_e\}$ 上的**投影力二次证书**（`QuadProof`）：
- 将每个驻点满足的投影力平衡 $\sum_j \gamma_{ij}(q_{ij}+q_{ik}-q_{jk}) = 0$ 编码成整数双线性恒等式，并与三维无迹边张量的半正定性叠加；
- 全文共使用 **56,487 枚**不同的投影力二次证书。其中 **56,426 枚**仅指轨道树（orbit-tree）普查内的二次证书（八粒子 $57\times 57$ 共 55,908 枚、七粒子 $43\times 43$ 共 518 枚，即 Table 5 中的 `QuadProof` 一列）；其余 61 枚在轨道树之外单独检查：33 枚八粒子根级证书与 $G_{8752}$ 的 14 个二次单元（均 $57\times 57$），以及 12 枚七粒子根级证书与图 198 的 2 个二次单元（均 $43\times 43$）。为了让 Lean 内核能够验证这些证书，论文把因子矩阵按每项 56 位有偏整数打包进大整数，内核只做精确整数内积比对（`PackedGram.lean`），允许不超过 $5\times 10^{14}$ 的逐项误差并在物理盒 $|q_e|,|\gamma_e|\le 8$ 上统一扣减 $-1.1\times 10^{-4}$；同时把重复出现的二进半径区间抽取为与系数无关的共享样本（`SharedCurve.lean`）；
- 在分支定界中，每当某一轨道代表边在右支被排除，利用图自同构群对称性即可在左支**一次性收紧整条稳定子轨道上的所有边**（`OrbitCut.split`）；若不同分支下出现对称同构的子盒，直接通过 `refutes_move` 复用已有反驳——仅对称复用一项就省去了 110,646 个八粒子终端中的 **54,737 个（49.5%）**。

### 4. 跨越“局部非正定陷阱”的 32 切片积分 Hessian 严格极小（Section 6）
排除全部 435 张非候选图后，只剩下弱边构成四环 $C_4$ 的候选图 $G_{390}$（自同构群阶为 192）。它的轨道搜索树共有 741 个终端：718 枚二次证书（最紧余量 $+3.224 \times 10^{-6}$）和 22 次对称复用排除了全部外部区域，唯一幸存的盒终端经 `LocalizedBox` 认证，与参考中心的距离平方误差不超过 $0.002124$，远小于定量正交 Procrustes 粘合所需的上限 $0.004106$。

Procrustes 对齐把任意极小构型映射到精确临界点 $Y^\star$ 的 18 维刚性切片球内，半径 $R = 15/512 \approx 0.029297$。这里存在一个关键分析现象：**在 $R = 15/512$ 球的边缘附近，势能的逐点 Hessian 矩阵已不再正定**（端点下界为 $-9.494$）。但 Taylor 余项公式真正需要的是带权重 $(1-t)$ 的**路径积分 Hessian**：

$$E_8(Y^\star + D) - E_8(Y^\star) = \int_0^1 (1-t)\,D^2 E_8(Y^\star + tD)[D,D]\,\mathrm{d}t.$$

把 $[0,1]$ 等分为 32 个切片，利用起止两端点（$s=0$ 下界 $+5.366$，$s=1$ 下界 $-9.494$）的显式整数 Cholesky 因子与仿射插值，带权求和得到的积分标量依然严格为正（$91167 / 1024000 \approx 0.089030 > 0$，`total_positive`），由此直接证得严格局部极小性与全局唯一性。

---

## 四、Lean 4.36.0 形式化规模与诚实的信任边界

v4 仓内包 `lean/FormalChemResearch/Morse8GlobalMin/` 共 **111 个 Lean 模块**（13,768 行、695 条定理与引理：根目录 21 个 Stage 1 模块、`Full/` 89 个模块、`Certificates/Pilot.lean`），`Audit.lean` 含 **45 条 `#print axioms` 条目**，全部仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`，零 `sorry`、零 `native_decide`、零 `ofReduceBool`、零 `unsafe`、零 `partial`。v4 驱动 `scripts/verify.py` 已在 v4 实际运行：默认模式生成并编译 **113 个分片**（动态分离覆盖与 45 个现地投影系数分组；`Lean.collectAxioms modules=113 declarations=932`，仅标准公理）；`--sample-orbit` 对归档样本 `7_0.json` 生成并编译 **19 个分片**（`Orbit7_0` 加 18 个 cell 模块），证明语义排除定理 `Morse8.septet_0`（仅标准公理）。完整 385-orbit / 9,194-shard 重放（构建 `Morse8.unique_unconditional`）通过 `scripts/verify.py --full-replay --archives ... --clusters ...` 从 Zenodo 10.7 GB 数据集端到端重建；**v4 未重跑该 10.7 GB 全量重放**。下表 Phase 15 记录来自 v3 全量重放（`logs/phase15_kernel.log`）：9,280 个模块（86 个手写核心模块 + 9,194 个生成分片）、2,253,101 条内核声明、336,127 条导出命名定理，主定理传递依赖 2,300,620 个常量，两次独立审计输出一致的 SHA-256 摘要（`14a42860...e6b25f`），19/19 声明锁哈希校验通过。

- **关于 `Projected.support` 的透明说明**：在依赖图中，直接证明根集合（`eightCells_excluded`、`graph_390`、`seven_floor`）对 `Projected.support` 的引用数严格为 `0`；主定理 `unique_unconditional` 的传递依赖中出现 `1` 次 `Projected.support`，纯粹是因为它经由通用析取接口 `Remaining` / `Excluded` 装配，该分支在全部 435 张图已被直接排除后属于数学上不可达的死分支，且 `Projected.support` 本身是零公理的普通归纳谓词（详见论文 Section 7.1）。
- **仓库归档范围与信任边界**：v4 git 仓库包含 `lean/FormalChemResearch/Morse8GlobalMin/` 下的 111 个模块与 12 个验证脚本（`scripts/verify.py` 等），共享底座 `lean/FormalChemResearch/Common/Clusters/`（9 模块 / 3,593 行 / 243 定理，与 LJ2D、LJ8 共用），以及 `studies/morse8-global-optimality/evidence/` 下的单图 JSON 汇总（`morse8_data/`：现地保留 `cell_coefficients.json`、`orbit_coefficients.json`、`projection_coefficients.json` 三个系数文件；385 份轨道分片 `orbits/`（286 MB）已归档至标签 `v3.0-pre-overhaul-archive`，同级指针 `evidence/morse8_data/orbits.ARCHIVE.md`，恢复命令 `git checkout v3.0-pre-overhaul-archive -- studies/morse8-global-optimality/evidence/morse8_data/orbits && git restore --staged studies/morse8-global-optimality/evidence/morse8_data/orbits`）、`m8_engine/` 源码与 v3 Phase 15 审计日志（`logs/phase15_kernel.log`、`logs/phase15_octamer_counts.tsv`）；9,194 个生成的分片模块由 `verify.py --full-replay` 在每次完整重建时重新生成，不纳入 git；545 份 M8 证书归档（`*.json.gz`）与 48 份团簇文件因体量未纳入 git，已作为 Zenodo 开放数据集公开发布（DOI `10.5281/zenodo.25580820`，文件 `morse8_certificates_v1.tar.zst`），端到端重跑完整 9,280 模块生成（`verify.py --full-replay --archives ... --clusters ...`）的命令见上文“验证命令”。在数学层面，机器内核保证从 `morsePair 3`、`Morse8.E`、`GlobalMinimizer`、`congruent` 的形式化定义到 Theorem 1.1 的每一步推理与数值不等式无误；“这些形式化定义是否忠实对应物理化学中的三维 Morse 团簇问题”以及文献综述判断，则属于经跨模型审查的人类学术判断。

---

## 五、学术意义与尚未解决的开放问题

在科学意义上，本文以无条件机器定理的形式确认了 $M_8(3.0)$ 的 $D_{2d}$ 基态结构与唯一性，也把此前仅停留在“半条件化”的 $N = 8$ Morse 结构相变定理（`morse8_structural_phase_transition`）的 $\rho = 3$ 这一半推进为无条件定理；在方法论上，56 位打包 Gram 检查、共享二进样本与自同构轨道复用为高维非凸几何优化的“全内核认证”提供了一套可迁移的工程范式。

与此同时，论文 Section 7.2 明确划定了三个仍待攻克的开放问题（Problems 7.1–7.3）：
1. **短程端 $M_8(6.0)$ 与相变临界点 $\rho_c$**：在 Lean 中无条件证明 $\rho = 6$ 处 $C_s$ 戴帽五角双锥的全局最优性与唯一性，从而补全 $\rho = 3 \to \rho = 6$ 结构相变的另一半，并严格夹逼精确相变点 $\rho_c \in (3, 6)$。
2. **更大规模 Morse 团簇（$N \ge 9$）**：随着粒子数增加，弱对图普查规模迅速膨胀，竞争构型能量差更加接近，需要进一步强化对称约化与高阶松弛。
3. **三维 $\mathrm{LJ}_8$ 的全内核化**：将本文的 56 位打包 Gram 与轨道复用内核引擎迁移至伴随论文的三维八粒子 Lennard–Jones 团簇，消除其剩余的外部有理数重放层。

---

## 六、按读者需求的快速导读路线

| 你的关注点 | 推荐阅读论文章节（`main.pdf`） | 关键 Lean 4 源码文件 |
| :--- | :--- | :--- |
| **只想快速看懂结论与物理意义** | Sec. 1（pp. 2–4）、Sec. 7.2（p. 19） | `Assembly.lean`、`Full/Symmetry.lean` |
| **关注分析技巧（可达性、七粒子下界与虚拟粒子分离）** | Sec. 2.1（pp. 5–6）、Sec. 3（pp. 8–10） | `Attainment.lean`、`Full/RankFive.lean`、`Full/Seven.lean`、`Full/SevenNewton.lean`、`Full/Virtual.lean`、`Full/Strong.lean` |
| **关注半正定松弛、投影力证书与组合图普查** | Sec. 4–5（pp. 10–13；Table 3 在 p. 11、Table 5 在 p. 23） | `Census.lean`、`Full/Stress.lean`、`Full/ProjectedForm.lean`、`Full/PackedGram.lean`、`Full/SharedCurve.lean`、`Full/OrbitCells.lean`、`Full/OrbitReuse.lean` |
| **关注局部刚性、Procrustes 粘合与 32 切片 Hessian** | Sec. 2.2（pp. 6–7）、Sec. 6（pp. 14–16） | `Critical.lean`、`Full/LocalizedBox.lean`、`Rigidity.lean`、`Procrustes.lean`、`SlicedHessian.lean`、`Full/Local.lean` |
| **关注形式化审计、复现与声明索引** | Sec. 7.1（pp. 16–18，Table 4 在 p. 18）、Appendix A（pp. 22–23，Table 5 在 p. 23）、Appendix B（pp. 23–24，Table 6 在 p. 24；pp. 24–25 参考文献） | `scripts/verify.py`、`Audit.lean`、`phase15_kernel.log`、`phase15_octamer_counts.tsv` |
