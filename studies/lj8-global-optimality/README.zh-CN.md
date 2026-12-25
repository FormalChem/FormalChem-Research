# 八粒子三维 Lennard–Jones 团簇的精确全局最优性与唯一性：v4 无条件 Lean 4 证明导读

**结论。** 三维八粒子 Lennard–Jones 团簇存在无碰撞全局极小构型；在欧氏等距变换（含反射）和粒子置换下，所有全局极小构型都与 $C_s$ 对称的加帽五角双锥全等。最低能量约为 $-19.8214891921547606$，所用闭区间的宽度恰为 $2\times10^{-48}$，即
\[
[-19.821489192154760636229140601244399040831505628955,\;-19.821489192154760636229140601244399040831505628953].
\]
整条定理在 Lean 4.36.0 内核中无条件证毕：零外部数学前提、零 `sorry`、零 `native_decide`、无自定义公理，仅依赖标准三公理。唯一性针对**全局极小构型**：轻微缩放就能给出能量仍低于截断值、但不与极小点全等的构型。

[论文 PDF](paper/main.pdf)（共 21 页） · [TeX 源码](paper/main.tex) · [English guide](README.md) · [Lean 4 源码](../../lean/Conjectures/LJ8GlobalMin/)

## 验证概览

主仓源码库存为 208 个模块 / 140,826 行：

- **4 个登记核心模块**（`LJ8SoundnessKernel`、`LJ8UpperAndSeparation`、`LJ8SparseGraphExclusion`、`LJ8RigidityUniqueness`），3,634 行，导出 78 条经内核验证的定理。
- **85 个无条件三维子团簇模块**（`Pure3DSubclusters` 15 个 / 1,271 行，`Pure3DLJ6` 14 个 / 1,789 行，`Pure3DLJ7` 56 个 / 8,344 行；合计 11,404 行，0.703 CPUh）以及 `UnconditionalSubclusters.lean`（66 行），在内核中证明 $L_5,L_6,L_7$ 与次水平集分离界。
- **118 个 `Pure3DLJ8` 核心模块**，125,722 行：`Diameter`、`Attainment`、`StationarySeparation` 及 6 个配套模块、`Deletion`、`Rigidity`（16 个模块）、`Census`（16 个）、`OutsideRow`、`CandidateFull`（35 个）、`Assembly` 与共享重放基础设施。

`Pure3DLJ8.Assembly` 导入闭包含 **90 个 `Pure3DLJ8` 模块**，`Conjectures` 总闭包 **186 个模块**：另含 4 个核心模块、85 个子团簇模块、1 个导出模块与 6 个 `MorseAnd2DLJ` 支持模块。其余 `Pure3DLJ8` 源码模块为主仓内试点树与共享重放基础设施，不被总装导入。

非候选树由不可信的生成脚本 `studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/verify.py` 基于公开 Zenodo v2 证书归档生成 Lean 证明项，再由真实 Lean 4.36.0 内核独立编译并逐项复核每个行、标量界、残差、分裂与叶。生成器**不可信**：它会对归档权重执行筛选、重新量化、残差吸收与 LP 重拟合；归档的 $2^{-44}$、$2^{-88}$ 缩放只是生成器约定，不是内核常数。候选外域使用固定的向外舍入有理行，其在参考误差至少为 $D_{\max}$ 的每个构型上的有效性由 Lean 直接证明。

两组审计数据严格分列，不可混写。

**完整 1,055 树独立编译（commit `c9133c97`）：**

| 验证项 | 结果 |
|---|---|
| 编译源码模块 | 1,779 个（1,636 个树分片 + 27 个批次 + 116 个共享/汇总）；审计覆盖 1,778 个 |
| 源码行数 | 584,050 行（树 560,530 行，生成 563,628 行） |
| Lean CPU / 墙钟 / GPU | **19.021 CPUh** / **1 小时 31 分 24 秒**（5,483.58 s，16 核）/ **0** |
| 峰值 RSS / `.olean` | 树分片 8.04 GiB，审计 8.84 GiB / 2.09 GiB |
| 树覆盖 | **1,055/1,055** 棵树；8,597 节点；4,826 叶 = 4,785 dual + 22 Farkas + 19 序矛盾 |
| 审计声明 | 156,995 条 |
| 非候选定理依赖 | 155,026 条（传递）；运行期依赖 **0** |
| 非标准公理 / 禁止构造 | **0** / **0** |
| 审计公理行 | `Lean.collectAxioms modules=1778 declarations=156995 trees=1055 axioms=#[propext, Classical.choice, Quot.sound] nonstandard=0` |

**主干无条件入口审计（commit `126a6621`）：**

| 验证项 | 结果 |
|---|---|
| 工作区 | `Pure3DLJ8Replay/` 共 **11 个文件 / 1,285 行**，含 22 行的 `Unconditional.lean` |
| 暂存闭包 | `Assembly` 导入闭包：90 个 `Pure3DLJ8` 模块，`Conjectures` 总闭包 186 个模块 |
| 复用产物 | 复用既有树 `.olean` 与 `Assembly` 缓存；编译 `Unconditional.lean` 4.35 s，运行审计 67.95 s |
| 审计模块 / 声明 | **1,854** 个模块 / **165,310** 条声明 |
| 定理依赖 | 非候选定理 **155,026**；无条件定理 **163,187** |
| 树 / 运行期依赖 / 非标准公理 | 1,055 / **0** / **0** |
| 端到端定理 | `Unconditional.lj8_global_optimality_and_uniqueness_unconditional`；公理 `[propext, Classical.choice, Quot.sound]` |
| 外部数学前提 | **无** |

## 各层内核结果

| 层 | v4 内核结果 |
|---|---|
| 1. 见证与刚性 | 围绕精化 dyadic 中心（区别于归档参考点）的 160-bit Krawczyk 包围与 $10^{-102}$ 平方 Frobenius 球上的 Banach 收缩；认证盒内唯一驻点；$C_s$ 对称（镜面换位 $(0\ 1)(2\ 4)$ 固定共面的粒子 $3,5,6,7$）；逐对二次支撑与精确平方配方给出半径 $R=1/25$ 切片严格极小；精确能量区间宽 $2\times10^{-48}$，较 v3 区间收紧 465.5 倍。 |
| 2. 分离与直径 | 驻点次水平集上 $r_{\min}>9013/10000$ 由 7 个模块的四粒子轴向力平衡证明给出（57.03 CPU-s，无逐盒重放）；全体次水平集上 $D_8<24827/10000$ 由 $[1,D/2]$ 上的 24 段有理双中心划分给出（25 个格元，最小裕度 $2.2445\times10^{-8}$，反证总裕度 $6.94\times10^{-6}$，7.64 CPU-s）；极小值存在性 6.00 CPU-s。 |
| 3. 弱图普查 | 24,821,333 个带标签弱图；1,501 个同构类 = 第 0–10 层并集（仅第 10 层 663 类）；关联过滤 $4,7,9$（删除集表述；保留对 21/15/10，关联对 7/13/18）删去 445 类，余 1,056 个存活类（候选 `153240326` / 规范 `304679` + 1,055 个非候选）。 |
| 4. 非候选排除 | 1,055 棵树全部经内核检查：8,597 节点、4,826 叶（4,785 dual、22 Farkas、19 序矛盾）、3,771 次分裂；最小对偶余量约 $1.087\times10^{-5}$（由独立 Python 交叉核验在同一数据上报告）。 |
| 5. 候选外域 | 248 次分裂、249/249 个外域叶闭合；含刚性、普查与 249 叶共 1.27 CPUh。 |
| 总装 | `Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate` 与 `AllNonCandidate.all_1055_non_candidate_excluded` 合成零前提定理。 |

## 信任边界与公开归档

可信计算基为 Lean 4.36.0 内核、Mathlib v4.36.0 与主仓 Lean 源码；生成的树分片由同一内核编译检查。证书生成器与 Zenodo 归档不在信任基内。生成器对归档权重的筛选、重新量化、残差吸收与 LP 重拟合均属不可信预处理，只有经内核检查的 Lean 项才进入证明。候选外域行是固定且向外舍入的有理行，其有效性在 Lean 中直接证明。

[Zenodo 数据集 DOI **10.5281/zenodo.25583006**](https://zenodo.org/records/25583006) 保留为证书输入数据集与独立 Python 交叉核验。归档 `lj8_certificates_v2.tar.gz` 为 177,329,224 字节，共 1,080 个文件（含 `README.md`、`LICENSE`、`SHA256SUMS.txt`），SHA-256 为 `7e1bc530502327071de34ba51d2da3676941ec10b3c13644518374b3c3c8eee4`。解压后执行

```bash
python3 -B -I -S verify_lj8_all.py
```

参考运行使用 16 个 CPU 进程、仅 Python 标准库，耗时 **434.69 秒**，**0 失败、0 开放叶**（9,094 节点、5,075 叶）。该交叉核验是独立证据，不是 Lean 证明的前提。

Li (2026, arXiv:2611.37098v1) 在小团簇能量界与直径端点方法上的先驱工作已致谢；v4 中 $L_5,L_6,L_7$、$D_8<24827/10000$、分离、刚性、普查与排除全部在 Lean 内核中独立证明，无外部数学前提。

## 复现

```bash
# 主仓 Lean 构建
lake build Conjectures.LJ8GlobalMin.Main
lake build Conjectures.LJ8GlobalMin.Pure3DLJ8.Assembly

# 完整重放闭包（不可信生成器 + 真实 Lean 4.36.0 内核 + 审计）
python3 -B -u studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/verify.py \
  /path/to/lj8_certificates_v2 /fresh/external/path \
  --packages /path/to/checkout/.lake/packages --core-jobs 2 -j 16

# 在解压的 Zenodo 归档目录中运行独立 Python 交叉核验
python3 -B -I -S verify_lj8_all.py
```

重放工作区仅含轻量驱动、生成与审计脚本以及端到端入口模块 `Unconditional.lean`（主干 commit `126a6621` 下共 11 个文件、1,285 行），不提交任何证书主体。
