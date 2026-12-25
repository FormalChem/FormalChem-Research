# 八粒子三维 Lennard–Jones 团簇的精确全局最优性与唯一性：v4 无条件 Lean 4 证明导读

**结论。** 三维八粒子 Lennard–Jones 团簇存在无碰撞全局极小构型；在欧氏等距变换（含反射）和粒子置换下，所有全局极小构型都与 $C_s$ 对称的加帽五角双锥全等。最低能量约为 $-19.8214891921547606$，所用闭区间的宽度恰为 $2\times10^{-48}$，即
\[
[-19.821489192154760636229140601244399040831505628955,\;-19.821489192154760636229140601244399040831505628953].
\]
整条定理在 Lean 4.36.0 内核中无条件证毕：零外部数学前提、零 `sorry`、零 `native_decide`、无自定义公理，仅依赖标准三公理。唯一性针对**全局极小构型**：轻微缩放就能给出能量仍低于截断值、但不与极小点全等的构型。

[论文 PDF](paper/main.pdf)（共 19 页） · [TeX 源码](paper/main.tex) · [English guide](README.md) · [Lean 4 源码](../../lean/Conjectures/LJ8GlobalMin/)

## 验证概览

主仓中的 Lean 开发包括：

- **4 个登记核心模块**（`LJ8SoundnessKernel`、`LJ8UpperAndSeparation`、`LJ8SparseGraphExclusion`、`LJ8RigidityUniqueness`），3,634 行，导出 78 条经内核验证的定理。
- **85 个无条件三维子团簇模块**（`Pure3DSubclusters` 15 个 / 1,271 行，`Pure3DLJ6` 14 个 / 1,789 行，`Pure3DLJ7` 56 个 / 8,344 行；合计 11,404 行，0.703 CPUh）以及 `UnconditionalSubclusters.lean`（66 行），在内核中证明 $L_5,L_6,L_7$ 与次水平集分离界。
- **118 个 `Pure3DLJ8` 核心模块**，125,722 行：`Diameter`、`Attainment`、`StationarySeparation` 及 6 个配套模块、`Deletion`、`Rigidity`（16 个模块）、`Census`（16 个）、`OutsideRow`、`CandidateFull`（35 个）、`Assembly` 与共享重放基础设施。

非候选树由不可信的生成脚本 `studies/lj8-global-optimality/workspaces/Pure3DLJ8Replay/verify.py` 基于公开 Zenodo v2 证书归档生成 Lean 证明项，再由真实 Lean 4.36.0 内核独立编译并逐项复核每个行、标量界、残差、分裂与叶。

| 验证项 | v4 实测结果 |
|---|---|
| 主仓 Lean 模块 | 4 核心 + 85 子团簇 + 1 导出 + 118 `Pure3DLJ8` = 208 个模块，140,826 行 |
| 生成重放闭包 | 1,636 个树分片模块 + 27 个汇总批次；共编译 1,779 个模块、584,050 行 |
| 完整干净构建 | **19.021 CPUh**，16 核，墙钟 **1 小时 31 分 24 秒**（5,483.58 s），**0 GPU** |
| 峰值内存 / 产物 | 树分片峰值 RSS **8.04 GiB**，审计峰值 **8.84 GiB**，`.olean` **2.09 GiB** |
| 审计 | 156,995 条声明；155,026 条项目依赖；**运行期依赖 0**；**非标准公理 0** |
| 树覆盖 | **1,055/1,055** 棵树；8,597 节点；4,826 叶 = 4,785 dual + 22 Farkas + 19 序矛盾 |
| 端到端定理 | `Unconditional.lj8_global_optimality_and_uniqueness_unconditional`；exit 0；公理 `[propext, Classical.choice, Quot.sound]` |
| 外部数学前提 | **无** |

## 各层内核结果

| 层 | v4 内核结果 |
|---|---|
| 1. 见证与刚性 | 160-bit Krawczyk 包围与 $10^{-102}$ 平方 Frobenius 球上的 Banach 收缩；认证盒内唯一驻点；$C_s$ 对称；半径 $R=1/25$ 切片严格极小；精确能量区间宽 $2\times10^{-48}$，较 v3 区间收紧 465.5 倍。 |
| 2. 分离与直径 | 驻点次水平集上 $r_{\min}>9013/10000$ 由 7 个模块的四粒子轴向力平衡证明给出（57.03 CPU-s，无逐盒重放）；全体次水平集上 $D_8<24827/10000$ 由 24 段有理双中心划分给出（25 个格元，最小裕度 $2.2445\times10^{-8}$，反证总裕度 $6.94\times10^{-6}$，7.64 CPU-s）；极小值存在性 6.00 CPU-s。 |
| 3. 弱图普查 | 24,821,333 个带标签弱图；1,501 个同构类由逐边增广见证核验；关联过滤 $4,7,9$ 删去 445 类，余 1,056 个存活类（候选 `153240326` / 规范 `304679` + 1,055 个非候选）。 |
| 4. 非候选排除 | 1,055 棵树全部经内核检查：8,597 节点、4,826 叶（4,785 dual、22 Farkas、19 序矛盾）、3,771 次分裂；最小对偶余量约 $1.087\times10^{-5}$（由独立 Python 交叉核验在同一数据上报告）。 |
| 5. 候选外域 | 248 次分裂、249/249 个外域叶闭合；含刚性、普查与 249 叶共 1.27 CPUh。 |
| 总装 | `Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate` 与 `AllNonCandidate.all_1055_non_candidate_excluded` 合成零前提定理。 |

## 信任边界与公开归档

可信计算基为 Lean 4.36.0 内核、Mathlib v4.36.0 与主仓 Lean 源码；生成的树分片由同一内核编译检查。证书生成器与 Zenodo 归档不在信任基内。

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

重放工作区仅含轻量驱动、生成与审计脚本（10 个文件、1,235 行，外加端到端入口模块 `Unconditional.lean`），不提交任何证书主体。
