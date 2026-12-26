# 三维 Lennard–Jones 团簇 LJ8 与 LJ9 的精确全局最优性与唯一性：无条件 Lean 4 内核证明与全盒精确有理重放导读（合并版 v4.0.0）

本专著把三维 Lennard–Jones 团簇 $N=8$ 与 $N=9$ 的精确全局最优性与唯一性纳入同一套五层验证架构，并严格区分两层验证口径：

- **Part I（$\mathrm{LJ}_8$，100% Full Lean Kernel）。** 三维八粒子团簇存在无碰撞全局极小构型；在欧氏等距变换（含反射）和粒子置换下，所有全局极小构型都与 $C_s$ 对称的加帽五角双锥全等。最低能量位于宽度恰为 $2\times10^{-48}$ 的精确闭区间
  \[
  [-19.821489192154760636229140601244399040831505628955,\;-19.821489192154760636229140601244399040831505628953]
  \]
  内。整条定理在 Lean 4.36.0 内核中无条件证毕：零外部数学前提、零 `sorry`、零 `native_decide`、无自定义公理，仅依赖标准三公理。唯一性针对**全局极小构型**，而不是整个能量子水平集。
- **Part II（$\mathrm{LJ}_9$，Lean 4.36 健全性总装 + 公开纯 Python 标准库五层精确有理全量重放）。** 三维九粒子团簇存在无碰撞全局极小构型；在 $\mathrm{E}(3)$（含反射）与粒子置换下，所有全局极小构型都与 $C_{2v}$ 对称的三帽三棱柱全等。最低能量位于宽度恰为 $795/2^{157}\approx 4.3517\times10^{-45}$ 的精确有理闭区间
  \[
  \left[-\frac{35241715755325566388987067308714664768102783122191}{2^{160}},\;-\frac{35241715755325566388987067308714664768102783115831}{2^{160}}\right]
  \]
  内，中心值约为 $-24.113360433647181097\ldots$。Lean 侧是**条件健全性总装**：主定理显式接收 `Replay Y R K basis` 前提，**Lean 内核内没有构造 `Replay` 项**；五层数值算术由公开、无求解器、纯 Python 标准库的精确有理全盒验证器 `verify_lj9.py` 基于 Zenodo 归档完成。

**合并后的关键数学闭环。** 在原独立 $\mathrm{LJ}_9$ 预印本中，唯一上游数学前提是保守界 $L_8\ge -19821489193/10^9$。在本合并旗舰中，Part I 的 100% 纯 Lean 4 无条件 $\mathrm{LJ}_8$ 定理（认证能量下端点 $-19.821489192154760636\ldots > -19.821489193$，裕度约 $8.45239\times10^{-10}$）连同已由纯 Lean 4 证毕的 $L_5,L_6,L_7$ 消除了原 $\mathrm{LJ}_9$ 唯一上游前提 $L_8$，从而使整篇论文的 $\mathrm{LJ}_8$ 与 $\mathrm{LJ}_9$ 均实现**零外部数学前提**。这一闭环分两层：5 个文件的迁移 `Unconditional/LJ9/` 层（命名空间 `LJ9GlobalMin`）不导入 Part I 模块，其 `deletion_bound` 仍以显式前提 `hl` 接收子团簇下界；顶层 `LJ9.lean`（命名空间 `FormalChemResearch.LJ9GlobalMin`）导入 Part I 的 `Assembly` 与 `SubclusterFloors`（经由后者传递导入 `UnconditionalSubclusters`），由 `lj8_floor_of_assembly` 导出 `lj9_l8_floor`，并在 `deletion_bound_with_lj8` 中用 Part I 的 $|S|=1,2,3$ 界消去 `hl`。模板入口 `Replay/Unconditional.lean.in` 再经 `lj9_deletion_bound_v4_unconditional` 在 Lean 内直接无下界前提关闭删除上界 $4,8,10$（其 `hLJ8` 参数由 `lj8_global_optimality_and_uniqueness_v4_unconditional` 提供）。删除上界之外的 $N=9$ 候选/重放层仍采用显式 `Replay` 接口，内核中不构造 `Replay` 项。两层验证口径绝不可混淆：Part I 是完整内核证明；Part II 仍是 Lean 条件总装加不嵌入内核的精确有理重放——**严禁把 $\mathrm{LJ}_9$ 写成纯 Lean 内核证明。**

[论文 PDF](paper/main.pdf)（共 58 页） · [TeX 源码](paper/main.tex) · [English guide](README.md) · [v4 Lean 源码](../../lean/FormalChemResearch/LJ8GlobalMin/)（LJ8 与 LJ9 同属一个包：465 模块 / 150,043 行 / 1,860 定理 / 89 条 `#print axioms` 条目；`chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0`） · [LJ9 模块](../../lean/FormalChemResearch/LJ8GlobalMin/Unconditional/LJ9/)

## 整合来源

本合并版整合、扩展并取代两篇独立预印本：

1. *Exact Global Optimality and Uniqueness of the Eight-Particle Three-Dimensional Lennard–Jones Cluster: An Unconditional Lean 4 Proof*，aiXiv **2612.09670v4**（原 Part I）；
2. *Exact Global Optimality and Uniqueness of the Nine-Particle Three-Dimensional Lennard–Jones Cluster: A Computer-Assisted Proof*，aiXiv **2612.10218v1**（原 Part II）。

两篇原独立论文的合并前快照存于 git tag `v3.1-pre-consolidation-archive`（commit `e5212f93`）。相对原独立论文，实质性新增内容是 $L_8$ 的逻辑闭环：Part I 的无条件内核证明移除了 Part II 原先唯一的上游数学前提。

## Part I：$\mathrm{LJ}_8$（100% Full Lean Kernel）验证内容

v4 仓内包 `lean/FormalChemResearch/LJ8GlobalMin/` 共 **465 个模块 / 150,043 行 / 1,860 条定理与引理**，构建于 `chemlib@v0.29.0`、`FormalChem@v0.6.3`、`mathlib@v4.36.0` 与 Lean 4.36.0；`Audit.lean` 含 **89 条 `#print axioms` 条目**（全部仅标准公理）。共享底座 `FormalChemResearch.Common.Clusters`（9 模块 / 3,593 行 / 243 定理）与 LJ2D、Morse8 研究共用。

- **包根 17 个 Stage 1 模块**（`Model`、`PairBounds`、`Forces`、`Cuts`、`Lift`、`Scalar`、`Graph`、`Witness`、`Sublevel`、`Checker`、`Rigidity`、`Assembly`、`SubclusterFloors`、`Bridge`、`LJ9`、`Main`、`Audit`），4,510 行，216 条定理。
- **`Unconditional/` 下 444 个迁移的无条件模块**，145,057 行，1,579 条定理：`Pure3DSubclusters`（14 / 1,297 / 81）、`Pure3DLJ6`（13 / 1,812 / 110）、`Pure3DLJ7`（57 / 8,563 / 202）、`Pure3DLJ8`（331 / 128,904 / 876）、`LJ8SoundnessKernel`、`LJ8UpperAndSeparation`、`LJ8SparseGraphExclusion`、`LJ8RigidityUniqueness`、`UnconditionalSubclusters`、`Support`、`LJ9` 与顶层导出。
- **`Replay/` 下 3 个重放框架模块**，461 行，65 条定理（`CompactReplay`、`OrderRows`、`Weights`），模板 `Unconditional.lean.in`，以及六个 Python 脚本（`verify.py`、`generate.py`、`geometry.py`、`refit.py`、`build.py`、`audit.py`）；另有 `tools/` 下一个试点模块（15 行）。

非候选树由不可信的生成脚本 `lean/FormalChemResearch/LJ8GlobalMin/Replay/verify.py` 基于公开 Zenodo v2 证书归档生成 Lean 证明项，再由真实 Lean 4.36.0 内核独立编译并逐项复核每个行、标量界、残差、分裂与叶。生成器**不可信**：它会对归档权重执行筛选、重新量化、残差吸收与 LP 重拟合；归档的 $2^{-44}$、$2^{-88}$ 缩放只是生成器约定，不是内核常数。候选外域使用固定的向外舍入有理行，其在参考误差至少为 $D_{\max}$ 的每个构型上的有效性由 Lean 直接证明。

两组审计数据严格分列，不可混写。

**v4 端到端 1,055 树重放（`Replay/verify.py`）：** v4 重放驱动已在干净外部重放根上端到端实跑：**1,055/1,055** 棵归档树全部重新生成并经内核复核（8,597 节点、4,826 叶 = 4,785 dual + 22 Farkas + 19 序矛盾、3,771 次分裂；0 禁止构造、0 非标准公理、0 运行期依赖；26.33 CPU 小时，墙钟 6,580 s，32 路并行）。v4 合并审计覆盖 **2,061 个模块 / 166,688 条声明**，四个目标（`AllNonCandidate.all_1055_non_candidate_excluded`、`Unconditional.lj8_global_optimality_and_uniqueness_unconditional`、`Unconditional.lj8_global_optimality_and_uniqueness_v4_unconditional`、`Unconditional.lj9_deletion_bound_v4_unconditional`）均报告 `trees=1055`、`runtime_dependencies=0`、`nonstandard=0`，公理为 `[propext, Classical.choice, Quot.sound]`。

以下两组 v3 审计数据仅作沿革保留，数值不可与 v4 数据混写。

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

**v3 主干无条件入口审计（commit `126a6621`）：**

| 验证项 | 结果 |
|---|---|
| 工作区 | `Pure3DLJ8Replay/` 共 **11 个文件 / 1,285 行**，含 22 行的 `Unconditional.lean` |
| 暂存闭包 | v3 `Assembly` 导入闭包：90 个 `Pure3DLJ8` 模块，共 186 个模块 |
| 复用产物 | 复用既有树 `.olean` 与 `Assembly` 缓存；编译 `Unconditional.lean` 4.35 s，运行审计 67.95 s |
| 审计模块 / 声明 | **1,854** 个模块 / **165,310** 条声明 |
| 定理依赖 | 非候选定理 **155,026**；无条件定理 **163,187** |
| 树 / 运行期依赖 / 非标准公理 | 1,055 / **0** / **0** |
| 端到端定理 | `Unconditional.lj8_global_optimality_and_uniqueness_unconditional`；公理 `[propext, Classical.choice, Quot.sound]` |
| 外部数学前提 | **无** |

### 各层 $\mathrm{LJ}_8$ 内核结果

| 层 | v4 内核结果 |
|---|---|
| 1. 见证与刚性 | 围绕精化 dyadic 中心（区别于归档参考点）的 160-bit Krawczyk 包围与 $10^{-102}$ 平方 Frobenius 球上的 Banach 收缩；认证盒内唯一驻点；$C_s$ 对称（镜面换位 $(0\ 1)(2\ 4)$ 固定共面的粒子 $3,5,6,7$）；逐对二次支撑与精确平方配方给出半径 $R=1/25$ 切片严格极小；精确能量区间宽 $2\times10^{-48}$，较 v3 区间收紧 465.5 倍。 |
| 2. 分离与直径 | 驻点次水平集上 $r_{\min}>9013/10000$ 由 7 个模块的四粒子轴向力平衡证明给出（57.03 CPU-s，无逐盒重放）；全体次水平集上 $D_8<24827/10000$ 由 $[1,D/2]$ 上的 24 段有理双中心划分给出（25 个格元，最小裕度 $2.2445\times10^{-8}$，反证总裕度 $6.94\times10^{-6}$，7.64 CPU-s）；极小值存在性 6.00 CPU-s。 |
| 3. 弱图普查 | 24,821,333 个带标签弱图；1,501 个同构类 = 第 0–10 层并集（仅第 10 层 663 类）；关联过滤 $4,7,9$（删除集表述；保留对 21/15/10，关联对 7/13/18）删去 445 类，余 1,056 个存活类（候选 `153240326` / 规范 `304679` + 1,055 个非候选）。 |
| 4. 非候选排除 | 1,055 棵树全部经内核检查：8,597 节点、4,826 叶（4,785 dual、22 Farkas、19 序矛盾）、3,771 次分裂；最小对偶余量约 $1.087\times10^{-5}$（由独立 Python 交叉核验在同一数据上报告）。 |
| 5. 候选外域 | 248 次分裂、249/249 个外域叶闭合；含刚性、普查与 249 叶共 1.27 CPUh。 |
| 总装 | `Pure3DLJ8.lj8_global_optimality_and_uniqueness_of_non_candidate` 与 `AllNonCandidate.all_1055_non_candidate_excluded` 合成零前提定理。 |

### $\mathrm{LJ}_8$ 信任边界与公开归档

可信计算基为 Lean 4.36.0 内核、Mathlib v4.36.0 与主仓 Lean 源码；生成的树分片由同一内核编译检查。证书生成器与 Zenodo 归档不在信任基内。生成器对归档权重的筛选、重新量化、残差吸收与 LP 重拟合均属不可信预处理，只有经内核检查的 Lean 项才进入证明。候选外域行是固定且向外舍入的有理行，其有效性在 Lean 中直接证明。

[Zenodo 数据集 DOI **10.5281/zenodo.25583006**](https://zenodo.org/records/25583006) 保留为证书输入数据集与独立 Python 交叉核验。归档 `lj8_certificates_v2.tar.gz` 为 177,329,224 字节，共 1,080 个文件（含 `README.md`、`LICENSE`、`SHA256SUMS.txt`），SHA-256 为 `7e1bc530502327071de34ba51d2da3676941ec10b3c13644518374b3c3c8eee4`。解压后执行 `python3 -B -I -S verify_lj8_all.py`，参考运行使用 16 个 CPU 进程、仅 Python 标准库，耗时 **434.69 秒**，**0 失败、0 开放叶**（9,094 节点、5,075 叶）。该交叉核验是独立证据，不是 Lean 证明的前提。

Li (2026, arXiv:2611.37098v1) 在小团簇能量界与直径端点方法上的先驱工作已致谢；v4 中 $L_5,L_6,L_7$、$D_8<24827/10000$、分离、刚性、普查与排除全部在 Lean 内核中独立证明，无外部数学前提。

## Part II：$\mathrm{LJ}_9$（Lean 4.36 健全性总装 + 纯 Python 标准库精确有理重放）验证内容

能量截断为 $U_9=-24113360433/10^9=-24.113360433$。Lean 有理试探构型 `c2vConfig` 无碰撞且满足 $E_9(\texttt{c2vConfig})=-24.113360433646457023\ldots<U_9$（低于 $U_9$ 约 $6.46457\times10^{-10}$），但它**不是驻点**（维里和约 $-2.88677\times10^{-7}$）；真实驻点 $Y$ 是 160-bit Krawczyk 球内唯一的驻点，唯一性定理指向该真实驻点。平移规范：论文默认质心归零规范 $\sum_i x_i=0$，Lean 的 `sublevel` 使用原点钉扎规范 $X_0=0$；映射 $X\mapsto(x_i-x_0)_{i=0}^8$ 保持所有成对平方距离与能量。

### Lean 4.36 健全性总装

v4 的 Part II Lean 套件位于 `FormalChemResearch.LJ8GlobalMin` 包内：顶层 `LJ9.lean`（350 行，14 条定理，命名空间 `FormalChemResearch.LJ9GlobalMin`）与迁移的 `Unconditional/LJ9/` 层（5 个模块，760 行，49 条定理，命名空间 `LJ9GlobalMin`）：`LJ9UpperAndWitness.lean`（89 行，6 条定理）、`RouteS2Separation.lean`（414 行，28 条定理）、`LJ9WeakGraph.lean`（141 行，11 条定理）、`LJ9AttainmentAndAssembly.lean`（108 行，4 条定理）、`Main.lean`（8 行，0 条定理）。源码不含 `sorry`、`native_decide` 或公理声明；包级 `Audit.lean` 含 89 条 `#print axioms` 条目（其中顶层 `LJ9.lean` 主定理 6 条、迁移 `Unconditional/LJ9/` 主定理 12 条），要求每条声明仅依赖 `{propext, Classical.choice, Quot.sound}`。编译与审计整包：`lake build FormalChemResearch.LJ8GlobalMin.Main FormalChemResearch.LJ8GlobalMin.Audit` 或 `python3 -B scripts/verify.py lj8-global-optimality --in-tree-only`。

**严格边界（不可夸大）：**

- 主定理 `lj9_global_optimality_and_uniqueness` 形式为 `Replay Y R K basis → …`；Lean 内核内**没有构造 `Replay` 项**。独立纯 Python 标准库验证器核验用于满足这些字段的数学证书，Lean 内核核验的是蕴含关系。
- 5 个文件的迁移 `Unconditional/LJ9/` 层（命名空间 `LJ9GlobalMin`）不导入 Part I 模块；弱图删点定理 `deletion_bound` 仍以显式子团簇下界前提 `hl` 为条件，`deletion_bound_with_lj8` 从迁移的 Part I 子团簇下界消去 `hl`，并把 Part I 总装结论作为显式参数 `hLJ8` 接收。顶层 `LJ9.lean`（命名空间 `FormalChemResearch.LJ9GlobalMin`）导入 Part I 的 `Assembly` 与 `SubclusterFloors`（传递导入 `UnconditionalSubclusters`），由 `lj8_floor_of_assembly` 导出 `lj9_l8_floor` 并在 `deletion_bound_with_lj8` 中消去 `hl`；模板入口 `Replay/Unconditional.lean.in` 经 `lj9_deletion_bound_v4_unconditional` 在 Lean 内无条件关闭删除上界 $4,8,10$。删除上界之外，$L_5,L_6,L_7,L_8$ 也用于数学论证与 Python 重放。
- `Bounds` 量词覆盖原点钉扎（等价于中心化）无碰撞**整个子水平集**，不只驻点集。紧致性可使用纯能量一致间距 $q_{ij}>1/2$ 与纯能量直径界 $D_9=623/256$；更紧的驻点分离 $r_{\min}=4479/5000$ 是第 1 层驻点结果，不是全子水平集界，只用于排除层。
- 区域能量下界 $-24.103360433662242\ldots$（分离排除分支）与 $-24.11310786046397\ldots$（直径违例区域）是被排除区域上构型的能量下界，不是 $E_9$ 的全局下界；它们严格大于 $U_9$，故排除相应区域。
- 真实驻点 $Y$ 的点群独立于见证坐标认证：在规范标号下，由 $\sigma_1=(0\,1)(2\,3)(6\,7)$ 与 $\sigma_2=(0\,2)(1\,3)(4\,5)$ 生成的 4 个图自同构全部通过 `core/localization.py` 的有序作用包含检查（重排后的距离区间落入以 160-bit 中心为中心、半宽 $2^{-40}$ 的 Krawczyk 盒）；固定三元组 $\{4,5,8\}$ 与 $\{6,7,8\}$ 不共线且 $|\operatorname{Aut}(G)|=4$，故点群恰为阶 4 的 $C_{2v}$。

### 公开纯 Python 标准库五层重放

发布归档已公开于 Zenodo，DOI 为 **10.5281/zenodo.25597237**（[https://doi.org/10.5281/zenodo.25597237](https://doi.org/10.5281/zenodo.25597237)；记录页：[https://zenodo.org/records/25597237](https://zenodo.org/records/25597237)），文件 `lj9_certificates_v1.tar.gz` 为 7,614,244,977 字节（约 7.09 GiB），以 29 份 256 MiB 分片 `lj9_certificates_v1.tar.gz.part00`–`part28` 及 `lj9_certificates_v1.tar.gz.sha256` 共 30 个文件发布；合并归档 SHA-256 为 `9e10ff9733a9f85c64130da71ba2d68fdbe43eed488fe1d82762ea3d34d751b6`。解压后 `lj9_certificates_v1` 共 27,382 个文件；`manifest_sha256.json` 锁定 27,377 个核心证明输入与脚本，外层 `SHA256SUMS.txt` 共 27,381 行。参考重放写入 `verify_summary.json`：`sha256_verified=true`、`files_verified=27377`、`workers=32`、`excluded=8863`、`certificates=109176`、`failures=0`、`open_leaves=0`、`clarabel_imported=false`、`wall_ms=1714798`（1,714.798 s，即 28 分 34.8 秒）、`cpu_ms=54175670`（15.049 CPU 小时）。

| 层 | 最终参考重放结果 |
|---|---|
| 1. 分离与直径 | 弱阈值 $\tau=1/8$ 下 $r_{\min}=4479/5000=0.8958$、$D_9=623/256=2.43359375$；111 个任务、808 个分支、69,519 个盒、101 个直径叶；分离排除区域能量下界 $-24.103360433662242\ldots$、直径违例区域能量下界 $-24.11310786046397\ldots$，均严格大于 $U_9$；耗时 1.764 s。 |
| 2. 弱图普查 | 9 顶点图（至多 15 条边）的同构类 59,924 个 → 13 条弱边上限下 22,376 个 → 删点筛选后 8,864 个轨道 = 8,863 个非候选类 + 唯一候选 `78223701`（$|\mathrm{Aut}|=4$，13 条弱边）；耗时 7.269 s。 |
| 3. 候选唯一类 | Krawczyk 驻点包围低于 $U_9$；160-bit 区间、32 个 Taylor 切片；外刚性球 $R=1/32$，内粘合球 $R=49/2048$；外域树 41 个节点（20 次分裂、20 个能量叶、1 个粘合叶、0 个开放叶）；耗时 3.326 s。 |
| 4. 非候选图逐图排除（1–9 轮） | 8,790 / 8,863 个非候选类由 87,392 枚精确有理证书排除；各轮证书数为 7,126 / 26 / 0 / 3,396 / 263 / 2,705 / 692 / 5,929 / 67,255；耗时 1,475.028 s。 |
| 5. 阈值细化 | 最后 73 张超稠密非候选弱图由 16,793 个阈值子问题、18,559 个 packet（16,793 个分片 + 1,766 个续片）、21,784 枚精确有理证书全部排除；73/73 闭合，0 失败，0 开放叶；耗时 218.280 s。 |
| 合计 | 8,863 / 8,863 个非候选弱图全部排除；109,176 枚证书；0 失败；0 开放叶；32 个 CPU 进程，0 GPU。 |

整盒验证不采用抽样或浮点判定：每次分裂都必须严格位于父区间内部，每个终端盒都由精确有理 Bernstein 下界、局部 Gram 正半定锥、McCormick/RLT 乘积行、删点能量行与整数 PSD 因子严格核验。阈值表共有 16 个元素 $T_0,\ldots,T_{15}$（$T_0$ 为下端哨兵，$T_{15}=17/8$ 为上端哨兵），使用 15 个相邻区间 $[T_k,T_{k+1}]$（$0\le k\le14$）。阈值细化属于非候选覆盖层：部分弱边集合只有在边数不超过 7 且是 73 张残余非候选弱图向下闭包的规范子图时才被接受；叶盒允许覆盖额外构型，证书在整个盒上成立即可。候选弱图 `78223701`（13 条弱边）不由该非候选路径处理，其唯一性由第 3 层 Krawczyk 刚性球与局部唯一性论证完成。整数 `78223701` 也标记一张 $k=13$ 阈值图；该阈值子树含 109 个证书叶，计入第 5 层的 21,784 枚证书及非候选重放层总计 109,176 枚证书（纯非候选掩码 109,067 枚 + 该阈值子树 109 枚），与第 3 层刚性证书分开计量。

### $\mathrm{LJ}_9$ 信任边界与 $L_8$ 闭环

$N\le7$ 的三个子团簇下界 $L_5\ge-71123847/7812500$、$L_6=-3267/257$、$L_7\ge-165053841681/10^{10}$ 已在 Part I 的 `FormalChemResearch.LJ8GlobalMin`（`Unconditional/` 层：`Pure3DSubclusters`、`Pure3DLJ6`、`Pure3DLJ7`、`UnconditionalSubclusters`）中由纯 Lean 无条件证毕；不再依赖 Li (2026) 的任何小团簇常数。原独立 $\mathrm{LJ}_9$ 论文唯一的上游数学前提 $L_8\ge-19821489193/10^9$，现由 Part I 的纯 Lean 定理消除：认证下端点 $-19.821489192154760636229140601244399040831505628955$ 比 $L_8=-19.821489193$ 高约 $8.45239\times10^{-10}$（合并版定理 2.1）。因此 $\mathrm{LJ}_8$ 与 $\mathrm{LJ}_9$ 均零外部数学前提。顶层 `LJ9.lean` 导入 Part I 的 `Assembly` 与 `SubclusterFloors`（传递导入 `UnconditionalSubclusters`），并在 Lean 内关闭删除上界 $4,8,10$（`lj9_l8_floor`、`deletion_bound_with_lj8` 与 `Replay/Unconditional.lean.in` 中的 `lj9_deletion_bound_v4_unconditional`）；5 个文件的 `Unconditional/LJ9/` 层不导入 Part I，删点界仍以显式前提 `hl` 为条件。内核不构造 `Replay` 项；Part II 的信任边界仍是 Lean 4.36 条件总装加精确有理重放。

## 目录内容

- `paper/main.tex` — 合并版论文源码（共 58 页）；`paper/main.pdf` — 编译 PDF；`paper/references.bib` — 合并去重后的参考文献。
- `paper/formalchem-paper.sty` — 与 `templates/formalchem-paper.sty` 逐字节一致的样式副本。
- `paper/figures/` — 两篇合并的全部图源：`fig_unified_architecture.tex`（统一五层架构）、`fig_lj8_architecture.tex`（Part I 架构）、`fig_lj9_architecture.tex`（Part II 架构，$L_8$ 标为由 Part I 证明并由顶层 `LJ9.lean` 经 `lj9_l8_floor` 与 `lj9_deletion_bound_v4_unconditional` 在 Lean 内关闭删除上界；主定理以「Lean 条件总装 + Python 精确有理重放」组合样式标示）。
- `README.md`、`README.zh-CN.md` — 本导读与英文导读。
- [`../../lean/FormalChemResearch/LJ8GlobalMin/`](../../lean/FormalChemResearch/LJ8GlobalMin/) — v4 Lean 包（Stage 1 根模块、`Unconditional/`、`Replay/`、`tools/`、`Audit.lean`）。
- [`../../lean/FormalChemResearch/LJ8GlobalMin/LJ9.lean`](../../lean/FormalChemResearch/LJ8GlobalMin/LJ9.lean) 与 [`Unconditional/LJ9/`](../../lean/FormalChemResearch/LJ8GlobalMin/Unconditional/LJ9/) — Part II Lean 模块（`LJ9.lean`、`LJ9UpperAndWitness.lean`、`RouteS2Separation.lean`、`LJ9WeakGraph.lean`、`LJ9AttainmentAndAssembly.lean`、`Main.lean`）。

## 按问题阅读正文

以下页码按最终编译 PDF（共 58 页）实测。

- **为什么需要五层架构、主定理是什么、$L_8$ 闭环如何消除外部前提？** §1（第 6–11 页），定理 1.1、图 1（第 8 页）、表 1（第 9 页）、表 2（第 10 页）、§1.3 $L_8$ 闭环；§1.5 来源与路线图第 9–11 页。
- **Part I — $\mathrm{LJ}_8$：** Part I 摘要与 §2 主定理与证明架构（图 2，第 14 页）第 12–15 页；§3 设定、存在性与形式总装第 15–16 页；§4 第 1 层见证、刚性与精确能量（表 3，第 17 页）第 16–20 页；§5 第 2 层分离与直径第 20–23 页；§6 第 3 层弱图普查第 23 页；§7 第 4 层非候选排除（表 4，第 25 页）第 24–26 页；§8 第 5 层候选外域与总装第 26 页；§9 形式验证、信任边界、审计与复现（表 5–7，第 27–29 页）第 26–31 页；§10 讨论第 31 页。
- **Part II — $\mathrm{LJ}_9$：** Part II 摘要与 §11 主定理与证明架构（图 3，第 35 页）第 32–35 页；§12 设定、存在性与 Lean 总装接口第 35–38 页；§13 验证总览与信任边界（表 8–9，第 38–40 页）第 38–39 页；§14 第 1 层分离与直径（表 10，第 41 页）第 39–41 页；§15 第 2 层弱图普查（表 11，第 42 页）第 41–42 页；§16 第 3 层候选局部化、Krawczyk 区间、21 维刚性切片与粘合（表 12–13，第 43–44 页）第 42–45 页；§17 L4–L5 精确排除与阈值细化（表 14–15，第 46–47 页）第 45–47 页；§18 Lean 4 形式验证（表 16，第 48 页）第 47–49 页；§19 复现、归档与讨论第 49–50 页。
- **附录：** A $\mathrm{LJ}_8$ 精确有理数据第 52 页；B $\mathrm{LJ}_8$ Lean 声明清单第 52–53 页；C $\mathrm{LJ}_9$ 精确有理数据第 54 页；D $\mathrm{LJ}_9$ 源码目录与重放映射第 54–55 页（表 17，第 55 页）；E $\mathrm{LJ}_9$ Lean 声明清单第 56 页；参考文献第 57–58 页。

## 复现

```bash
# v4 整包：主仓 Lean 构建与公理审计（chemlib@v0.29.0 + FormalChem@v0.6.3 + Lean 4.36.0）
lake build FormalChemResearch.LJ8GlobalMin.Main FormalChemResearch.LJ8GlobalMin.Audit
python3 -B scripts/verify.py lj8-global-optimality --in-tree-only

# Part I：完整重放闭包（不可信生成器 + 真实 Lean 4.36.0 内核 + 审计）
python3 -B -u lean/FormalChemResearch/LJ8GlobalMin/Replay/verify.py \
  /path/to/lj8_certificates_v2 /fresh/external/path \
  --packages /path/to/checkout/.lake/packages --core-jobs 2 -j 16

# Part I：在解压的 Zenodo 归档目录中运行独立 Python 交叉核验
python3 -B -I -S verify_lj8_all.py

# Part II：发布归档（合并分片、校验、解压、重放）
cat lj9_certificates_v1.tar.gz.part* > lj9_certificates_v1.tar.gz
sha256sum -c lj9_certificates_v1.tar.gz.sha256
tar -xzf lj9_certificates_v1.tar.gz
cd lj9_certificates_v1
sha256sum --quiet -c SHA256SUMS.txt
env -i CUDA_VISIBLE_DEVICES="" /usr/bin/python3 -B -I -S verify_lj9.py --workers 32
```

v4 重放框架位于 `lean/FormalChemResearch/LJ8GlobalMin/Replay/`（3 个 Lean 模块、模板 `Unconditional.lean.in`、6 个 Python 脚本），不提交任何证书主体。Part II 的 `verify_lj9.py` 仅使用 Python 标准库（Python 3.10+，Unix-like 系统，保持断言开启；无需 NumPy、SciPy、Clarabel、GPU 或网络）。

## 先驱工作与背景

- Lennard-Jones (1924)，对势。
- Hoare & Pal (1971)；Northby (1987)；Wales & Doye (1997)，盆地跳跃与 Cambridge Cluster Database（九粒子 $C_{2v}$ 三帽三棱柱出现在 $-24.113360$ 附近）；Wales (2003)。
- Maranas & Floudas (1994)；Locatelli & Schoen (2002)；Kuznetsov & Sahinidis (2025)，Lennard–Jones 团簇确定性全局优化界与建模。
- Li (2026, arXiv:2611.37098v1) 与 Shen (2026, arXiv:2611.09925v1)，六、七粒子精确结果与图几何方法。
- FormalChem Collaboration：两篇源预印本 aiXiv:2612.09670v4 与 aiXiv:2612.10218v1（快照 tag `v3.1-pre-consolidation-archive`）、平面 $\mathrm{LJ}_4$–$\mathrm{LJ}_7$（Zenodo DOI 10.5281/zenodo.25580806）以及三维八粒子 Morse 团簇（Zenodo DOI 10.5281/zenodo.25580820）。
- Blanc & Lewin (2015)；Bétermin & Zhang (2015)；Bétermin (2023)，无穷体积势的结晶与格点最优性背景。
