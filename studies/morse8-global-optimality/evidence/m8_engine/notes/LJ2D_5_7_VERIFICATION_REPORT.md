# 二维经典未截断 $(12,6)$ Lennard–Jones 团簇（$N = 5, 6, 7$）全局最优性与唯一性验证报告

**文档性质**：里程碑技术验证报告  
**研究对象**：二维欧氏空间 $\mathbb{R}^2$ 中未截断 $(12,6)$ Lennard–Jones 势 $v_{\mathrm{LJ}}(r) = r^{-12} - 2r^{-6}$（极小值 $-1$ 取于 $r = 1$）下的团簇基态构型  
**核心核验来源**：[master_lj2d_4_7_report.json](../lj2d/results_4_7/master_lj2d_4_7_report.json)、[manifest.json](../lj2d/results_4_7/manifest.json)、[verify_lj2d_4_7.py](../lj2d/verify_lj2d_4_7.py) 及 Lean 4.34.1 形式化套件

---

## 1. 核心结论与首创边界

### 1.1 定理陈述与首创范围界定

本里程碑确立的核心首创结论如下：

> **定理（二维经典未截断 $(12,6)$ Lennard–Jones 团簇 $N = 5, 6, 7$ 的全局最优性与唯一性）**  
> 在二维欧氏空间 $\mathbb{R}^2$ 中，针对未截断 $(12,6)$ Lennard–Jones 势能
> $$E_N(X) = \sum_{1 \le i < j \le N} \left(\|x_i - x_j\|^{-12} - 2\|x_i - x_j\|^{-6}\right), \qquad X = (x_1, \dots, x_N) \in (\mathbb{R}^2)^N,$$
> 粒子数 $N = 5, 6, 7$（含二维幻数中心正六边形团簇 $\mathrm{LJ}_7$，点群 $C_{6v}$）各自存在唯一的全局能量极小构型（模平面刚体运动群与粒子置换群 $\mathrm{E}(2) \times S_N$），且其精确全局极小能量严格落入表 1 所列的 160-bit 精确有理 Krawczyk 驻点能量区间内。

**先行工作与首创边界声明**：

- 二维未截断 $(12,6)$ $\mathrm{LJ}_4$ 的全局最优性与唯一性已由 **Senping Luo (`arXiv:2611.16990`)** 率先严格证明。**本工作不主张 $\mathrm{LJ}_4$ 的首创性**。
- 本工作仅从精确已知基底 $L_2 = -1$、$L_3 = -3$（单位正三角形，已在 Lean 4 内核 [LJ2DSeparationAndWitness.lean](../Lean/LJ2DSeparationAndWitness.lean#L138-L179) 中严格证明）出发，在独立重放流水线内自包含地重新证明 $N = 4$，从而确保归纳下界链
  $$L_3 = -3 \longrightarrow L_4 \longrightarrow L_5 \longrightarrow L_6 \longrightarrow L_7$$
  在全链路中不引入任何外部论文常数依赖。

### 1.2 $N = 4, 5, 6, 7$ 端到端实测验证汇总

以下全部实测数据直接读取自无 Clarabel 独立重放总报告 [master_lj2d_4_7_report.json](../lj2d/results_4_7/master_lj2d_4_7_report.json)（弱边能量阈值统一取 $\tau = 1/10$；总重放状态 `status = "verified"`，`clarabel_imported = false`，`total_failures = 0`，端到端总耗时 `443.15 s`，总峰值 RSS `150,580 KiB` $\approx 147.05\text{ MiB} / 154.19\text{ MB}$）。

#### 表 1：能量阈值、Krawczyk 精确驻点能量区间与几何分离界

| 指标 | $N = 4$（自包含重证） | $N = 5$（首创） | $N = 6$（首创） | $N = 7$（首创，2D 幻数） |
|---|---|---|---|---|
| 报告认证点群（`point_group`）[^pg] | `null`（参考构型：$C_{2v}$ 菱形） | `null`（参考构型：$C_s$ 双行梯形） | `null`（参考构型：$C_s$ 六点六角片） | **`C6v`**（中心正六边形） |
| 见证能量阈值 $U_N$（精确有理） | `-101468417169/20000000000` | `-717802375449/100000000000` | `-935827434899/100000000000` | `-1253486651767/100000000000` |
| 见证能量阈值 $U_N$（十进制） | `-5.07342085845` | `-7.17802375449` | `-9.35827434899` | `-12.53486651767` |
| Krawczyk 驻点能量区间（十进制近似）[^kr] | `[-5.07342085846279163605, -5.07342085846279163605]` | `[-7.17802375450776616355, -7.17802375450776616355]` | `[-9.35827434900505826316, -9.35827434900505826316]` | `[-12.53486651768694296269, -12.53486651768694296266]` |
| Krawczyk 区间宽度 | $9.87 \times 10^{-26}$ | $5.70 \times 10^{-24}$ | $3.65 \times 10^{-21}$ | $3.74 \times 10^{-20}$ |
| 已证向下取整全局下界 $L_N$ | `-5073420859/1000000000` (`-5.073420859`) | `-1435604751/200000000` (`-7.178023755`) | `-187165487/20000000` (`-9.358274350`) | `-6267433259/500000000` (`-12.534866518`) |
| 最小间距下界 $r_{\min}$（分离层级） | `2237/2500` (`0.8948`, Tier 3) | `2237/2500` (`0.8948`, Tier 3) | `2237/2500` (`0.8948`, Tier 3) | `2237/2500` (`0.8948`, Tier 3) |
| 直径上界 $D_N$ | `443/256` (`1.73046875`) | `589/256` (`2.30078125`) | `1373/512` (`2.681640625`) | `1225/512` (`2.392578125`) |
| 刚性球半径 $R_{\max}$ | `1/32` (`0.03125`) | `1/32` (`0.03125`) | `1/32` (`0.03125`) | `1/32` (`0.03125`) |

[^pg]: 在 [master_lj2d_4_7_report.json](../lj2d/results_4_7/master_lj2d_4_7_report.json) 中，仅 $N = 7$ 在 [verify_lj2d_4_7.py](../lj2d/verify_lj2d_4_7.py#L561-L596) 的 `verify_centered_hexagon` 中通过 12 个轮图自同构映射到唯一 Krawczyk 驻点盒内而给出严格认证点群 `C6v`；$N = 4, 5, 6$ 的 `point_group` 字段如实记录为 `null`，括号内几何构型名称仅作背景参考（见 [ARCHITECTURE.md](./ARCHITECTURE.md#L21-L24)）。

[^kr]: 各级 $r_{\min} = 2237/2500 = 0.8948$ 均严格大于 $\tau = 1/10$ 对应的短弱根上界 `short_root_upper = 163462865855240083253959927380945451626207808515 / 182687704666362864775460604089535377456991567872`（$\approx 0.89476665194172462620$），从而在全部四级上彻底排除短弱边分支。

#### 表 2：160-bit 精确有理 Krawczyk 驻点能量区间（`[stationary_energy_lower, stationary_energy_upper]`）

以下精确有理端点原样摘自 [master_lj2d_4_7_report.json](../lj2d/results_4_7/master_lj2d_4_7_report.json#L44-L129)（绝不以有理近似值替代精确区间或解析值）：

| $N$ | `stationary_energy_lower` | `stationary_energy_upper` |
|---:|---|---|
| 4 | `-3707406445756062523506384791979164012543806663367 / 730750818665451459101842416358141509827966271488` | `-1853703222878031261753192359933170271727934842325 / 365375409332725729550921208179070754913983135744` |
| 5 | `-5245346735006607692273654684333333227160674405343 / 730750818665451459101842416358141509827966271488` | `-10490693470013215384547301043246780006409633386099 / 1461501637330902918203684832716283019655932542976` |
| 6 | `-854820830228917641520402216290924131878735013163 / 91343852333181432387730302044767688728495783936` | `-6838566641831341132160547706773819156880213150701 / 730750818665451459101842416358141509827966271488` |
| 7 | `-9159863969661890251748712303312507404974310629445 / 730750818665451459101842416358141509827966271488` | `-18319727939323780503442805424103105586708002915811 / 1461501637330902918203684832716283019655932542976` |

**关于 $\mathrm{LJ}_7$ 精确解析能量的专项说明**：
- 通用证明链的直接输出为上述 160-bit 精确有理 Krawczyk 区间；Lean 4 中用于证明能量上界的 `centeredHexagonConfig`（半径 `0.996435`，见 [LJ2DSeparationAndWitness.lean](../Lean/LJ2DSeparationAndWitness.lean#L273-L300)）仅为有理近似见证上界，并非精确极小值。
- 仅在 $N = 7$ 处，[verify_lj2d_4_7.py](../lj2d/verify_lj2d_4_7.py#L561-L596) 进一步证明：弱边补图（6-轮图）的全部 12 个自同构将 Krawczyk 临界盒映射回其唯一解目标盒内，从而迫使唯一全局极小构型具有精确 $C_{6v}$ 中心正六边形对称性（12 条距离 $R$、6 条距离 $\sqrt{3}R$、3 条距离 $2R$）。在此单尺度对称构型族上对 $R^{-6}$ 精确配方极小化，得到闭合有理能量值
  $$E_7^* = -\frac{\left(12 + \frac{6}{3^3} + \frac{3}{4^3}\right)^2}{12 + \frac{6}{3^6} + \frac{3}{4^6}} = -\frac{149827467}{11952857} \approx -12.53486651768694296267,$$
  且重放器已精确核验该值严格满足 `stationary_energy_lower <= E_7^* <= stationary_energy_upper`（`master_lj2d_4_7_report.json` 中记录为 `E_N_exact = "-149827467/11952857"`；而 $N = 4, 5, 6$ 无单参数有理闭合表达式，`E_N_exact = null`）。

#### 表 3：弱图枚举、非候选排除、局部化与独立重放资源统计

| 指标 | $N = 4$ | $N = 5$ | $N = 6$ | $N = 7$ | 合计 / 全局 |
|---|---:|---:|---:|---:|---:|
| 最大弱边数 $m_{\max}(\tau = 0.1)$ | 1 | 3 | 6 | 9 | — |
| Burnside 原始弱图数（`graphs_raw`） | 2 | 8 | 54 | 374 | 438 |
| 顶点删除筛除数（`deletion_exclusions`） | 0 | 1 | 12 | 231 | 244 |
| 筛后保留弱图数（`graphs_filtered`） | 2 | 7 | 42 | 143 | 194 |
| 非候选排除树数（`non_candidate_excluded`） | 1 | 6 | 41 | 142 | **190** |
| 剩余未排除非候选图（`remaining_non_candidate`） | 0 | 0 | 0 | 0 | **0** |
| 排除树总节点数（`exclusion_nodes`） | 9 | 166 | 1,841 | 770 | **2,786** |
| 局部化总叶数 / 命中叶数 / 开放叶数 | 14 / 1 / 0 | 68 / 2 / 0 | 92 / 1 / 0 | 148 / 8 / 0 | **322 / 12 / 0** |
| 有序参考轨道数（`reference_orbits_ordered`） | 1 | 1 | 1 | 1 | 全为 1 |
| 图局部化与唯一性认证标志 | `true` / `true` | `true` / `true` | `true` / `true` | `true` / `true` | 全部通过 |
| 独立无 Clarabel 重放耗时（s） | 1.83 | 16.60 | 208.27 | 207.76 | **443.15**[^wall] |
| 独立无 Clarabel 峰值 RSS（KiB / MiB） | 31,004 / 30.3 | 38,824 / 37.9 | 71,704 / 70.0 | 150,580 / 147.1 | **150,580 KiB**（`147.05 MiB` / `154.19 MB`） |

[^wall]: 端到端总耗时 `443.151 s` 包含四级重放（合计 `434.464 s`）以及前置的 198 项 SHA-256 清单校验、`row_family_soundness` 压力核验（`7.739 s`）与 `separation_identities` 恒等式核验（`0.687 s`）。

---

## 2. 信任边界对照表（Trust Boundary Table）

为精确界定本证明体系中形式化内核、独立精确计算重放与外部依赖的职责范围，下表将全部证明组件按三层信任边界逐项核实列出。

| 信任层级 | 覆盖范围与核心产物 | 已核验证据与量化规模 | 边界限制与诚实声明 |
|---|---|---|---|
| **A. Lean 4.34.1 内核形式化层**<br>工具链：`leanprover/lean4:v4.34.1`<br>选项：`-DautoImplicit=false -DrelaxedAutoImplicit=false` | 1. [GeneralSoundnessKernel.lean](../Lean/GeneralSoundnessKernel.lean)（867 行，**31 条公开定理** + 24 条私有引理）：维度一般化 $(d, N)$ 无迹张量 Gram 半正定（含 $d=2, 3$ 特化）、中心化 Gram 与双中心距离矩阵半正定、秩-$d$ 距离矩与中心化距离矩不等式、Shor 提升半正定、LP/SDP 对偶与 Farkas 不可行性健全性（含零残差形式）、`CollisionFree` 弱边计数与 $k$-顶点删除能量下界。<br>2. [GeneralRigidityUniqueness.lean](../Lean/GeneralRigidityUniqueness.lean)（1,183 行，**33 条公开定理**，含 `congruent_collisionFree`、`isOpen_collisionFree`、`congruent_globalMinimizer`）：投影 Frobenius 收缩、正交 Procrustes 存在性与刚体切片对齐、Gram 误差到 Procrustes 位移界、对称不变性、二阶 Taylor 积分余项与 $K$-切片强制性、Gershgorin 正定性、`SlicedHessianCertificate` 严格局部极小性，以及两条严格限定于 `CollisionFree` 的抽象全局最优与唯一性总装定理（`global_optimality_and_uniqueness_assembly`、`global_optimality_and_uniqueness_of_stationary_gluing`）。<br>3. [LJ2DSeparationAndWitness.lean](../Lean/LJ2DSeparationAndWitness.lean)（559 行，**19 条公开定理** + 11 条私有引理）：LJ 对势单调性与短弱分支排除、精确 2D $\mathrm{LJ}_3$ 全局最优与唯一性及正三角形见证、$N=4\text{--}8$ 有理见证能量上界（含 $N=7$ 中心正六边形上界见证）、子水平星预算 $r_{\min}$ 界、驻点轴向力平衡与维里恒等式、平面四点最大平方距离引理。 | 三份二维相关模块均已以 `-DautoImplicit=false -DrelaxedAutoImplicit=false` 独立重编通过（`exit=0`），并经 `scripts/verify_axioms.sh` 全量审计通过（`PASS: 31 / 33 / 19 declaration(s)`，合计 **83 条公开定理**；连同下游 `MorseSeparationAndTransition.lean` 23 条共 106 条全过）：仅依赖 Lean/Mathlib 标准公理 `[propext, Classical.choice, Quot.sound]`，**0 `sorry`、0 `native_decide`、0 自定义 `axiom`**。 | 1. **计算机辅助证明定性**：具体 $N = 5, 6, 7$（及自包含重证 $N = 4$）的全局最优性与唯一性结论属于**计算机辅助证明（Python 精确有理 / 160-bit 重放）+ Lean 4 形式化基础引理与抽象总装框架**，尚未在 Lean 4 内核中对具体 $N = 4, 5, 6, 7$ 逐图实例化。<br>2. **`CollisionFree` 限定范围核实**：[GeneralSoundnessKernel.lean](../Lean/GeneralSoundnessKernel.lean#L26-L27)、[GeneralRigidityUniqueness.lean](../Lean/GeneralRigidityUniqueness.lean#L1091-L1178) 与 [LJ2DSeparationAndWitness.lean](../Lean/LJ2DSeparationAndWitness.lean#L138-L521) 中的 `GlobalMinimizer`、`hexclude`、能量下界、弱边计数、$N=3$ 唯一性、见证上界与驻点微分定理均已严格限定于 `CollisionFree` 无碰撞构型，彻底排除 Mathlib `0⁻¹ = 0` 碰撞退化漏洞。 |
| **B. 无 Clarabel 独立精确 `Fraction` + 160-bit Python 重放层**<br>入口：[verify_lj2d_4_7.py](../lj2d/verify_lj2d_4_7.py) | 使用 `python3 -B -S`（屏蔽第三方 `site-packages`）并在 `sys.meta_path` 首位加载 `NoClarabel` 导入拦截器；全程仅使用 Python 标准库精确有理数 `fractions.Fraction` 与自包含 160-bit 外向舍入二进区间算术，离线独立重放全部 $N = 4, 5, 6, 7$ 见证上界、Tier 3 分离与直径、Burnside 弱图枚举与顶点删除、190 棵非候选排除树（LP/SDP 对偶与 Farkas 证书）、4 棵候选局部化树（含 Krawczyk 唯一驻点盒与 32-切片 Hessian 刚性球），以及 $N=7$ 中心正六边形对称认证。 | - `status = "verified"`，`clarabel_imported = false`，`total_failures = 0`；<br>- 端到端重放耗时 `443.15 s`（4 进程），峰值 RSS `150,580 KiB`（`147.05 MiB` / `154.19 MB`）；<br>- **198 项** SHA-256 证书校验零失配；<br>- `row_family_soundness`（1,024 组物理构型与轨道平均提升，耗时 `7.74 s`）：**0 违规**；<br>- `separation_identities`（128 组构型，轴向力 1,536 / 轴向几何 3,072 / 场松弛 512 等，耗时 `0.69 s`）：**0 违规**；<br>- `archive_box_audit`（全部认证盒确定性角点与端点核验，累计 **8,718,016** 次检查）：**0 违规**。 | 依赖 CPython 解释器及其标准库整数/`Fraction` 算术实现，以及重放脚本与核心区间/模型构建代码的正确性；数值求解器 Clarabel 仅用于离线生成证书，不进入验证信任基（TCB）。 |
| **C. 外部论文定理依赖层** | **无（零外部论文常数依赖）**。 | 全部归纳下界由精确基底 $L_2 = -1$、$L_3 = -3$ 逐级自包含导出：$L_3 \to L_4 \to L_5 \to L_6 \to L_7$（见 `N4..N7/level.json` 中逐级锁定的 `prior_lower_bounds`）。 | 与三维 $\mathrm{LJ}_8$ 需引用外部文献的 $L_5, L_6, L_7$ 下界不同，本二维序列不引用任何外部论文数值或未在本仓重放的外部定理常数。 |

---

## 3. 可复现重放命令与 Zenodo 证书归档清单（198 份证书）

### 3.1 端到端无 Clarabel 独立重放命令

在仓库根目录下，使用纯 Python 标准库环境（`-B` 禁止生成字节码，`-S` 禁止自动导入 `site-packages`，同时固定底层线程数为 1）执行如下单条命令，即可离线全量校验全部 198 份 SHA-256 锁定证书、重放 $N = 4 \to 5 \to 6 \to 7$ 全部证明树并复现 [master_lj2d_4_7_report.json](../lj2d/results_4_7/master_lj2d_4_7_report.json)：

```bash
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 \
PYTHONPATH=. python3 -B -S -m attempts.Conjectures.MorseAnd2DLJ.lj2d.verify_lj2d_4_7 --workers 4
```

*注：如需单进程确定性复核，可将 `--workers 4` 改为 `--workers 1`；脚本内部同时设置 `RLIMIT_AS` 内存上限（`1.1875 GiB` / 进程）并在起止阶段断言 `clarabel` 未被导入。*

### 3.2 `manifest.json` 证书归档统计（198 份 SHA-256 锁定证书）

经直接核查 [manifest.json](../lj2d/results_4_7/manifest.json) 与磁盘目录 `attempts/Conjectures/MorseAnd2DLJ/lj2d/results_4_7/`，全部 **198 份** SHA-256 锁定证书文件均完整存在、零缺失、零符号链接，按层级与文件类型统计如下：

| 层级 | `level.json`（数 / 体积） | `localization.json.gz`（数 / 体积） | `exclusion/*.json.gz`（数 / 子类 / 体积） | 层级小计（文件数 / 磁盘体积） |
|---|---:|---:|---:|---:|
| **$N = 4$** | 1 / `1,906 B` (`1.9 KiB`) | 1 / `34,934 B` (`34.1 KiB`) | 1（standard: 1） / `17,850 B` (`17.4 KiB`) | **3** / `54,690 B` (`53.4 KiB`) |
| **$N = 5$** | 1 / `2,769 B` (`2.7 KiB`) | 1 / `486,559 B` (`475.2 KiB`) | 6（standard: 6） / `495,739 B` (`484.1 KiB`) | **8** / `985,067 B` (`962.0 KiB`) |
| **$N = 6$** | 1 / `9,667 B` (`9.4 KiB`) | 1 / `2,708,963 B` (`2.58 MiB`) | 41（standard: 27, tight: 14） / `15,545,224 B` (`14.83 MiB`) | **43** / `18,263,854 B` (`17.42 MiB`) |
| **$N = 7$** | 1 / `113,369 B` (`110.7 KiB`) | 1 / `8,494,331 B` (`8.10 MiB`) | 142（planar: 142） / `13,007,768 B` (`12.41 MiB`) | **144** / `21,615,468 B` (`20.61 MiB`) |
| **合计（SHA-256 锁定证书）** | **4** / `127,711 B` (`0.12 MiB`) | **4** / `11,724,787 B` (`11.18 MiB`) | **190** / `29,066,581 B` (`27.72 MiB`) | **198** / **`40,919,079 B`**（`39.02 MiB` / `40.92 MB`） |

连同校验清单 [manifest.json](../lj2d/results_4_7/manifest.json)（`21,073 B`）与汇总报告 [master_lj2d_4_7_report.json](../lj2d/results_4_7/master_lj2d_4_7_report.json)（`7,215 B`），上述核心证书与校验元数据共 **200 份文件**，总磁盘占用 **`40,947,367 B`**（`39.05 MiB` / `40.95 MB`，不含构建过程残留的中间 `.checkpoint.gz` 与日志）。

### 3.3 Zenodo 公开数据发布说明

后续 **Zenodo 公开数据发布包**将原样随附上述全部 **198 份已重放证书文件**（4 份 `level.json`、4 份 `localization.json.gz`、190 份 `exclusion/*.json.gz`）、[manifest.json](../lj2d/results_4_7/manifest.json) SHA-256 校验清单、[master_lj2d_4_7_report.json](../lj2d/results_4_7/master_lj2d_4_7_report.json) 及独立重放源码，支持任意第三方在不安装 Clarabel 或任何第三方商业/开源数值求解器的标准 Python 环境下，通过 3.1 节的单条命令完成离线全量复核。
