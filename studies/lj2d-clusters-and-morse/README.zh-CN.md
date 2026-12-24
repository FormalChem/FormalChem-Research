# 二维未截断 Lennard–Jones 团簇（$N=5,6,7$）的严格全局最优性与唯一性：精确谱 Gram 松弛与 Lean 4 形式化

**一句话核心结论：** 对二维未截断 $(12,6)$ Lennard–Jones 势，$N=4,5,6,7$ 的全局极小构型在平面等距变换与粒子置换商 $\mathrm{E}(2)\times S_N$ 意义下存在且唯一，且这一结论已在 Lean 4.36.0 内核中无条件证明：8 条顶层定理 `MorseAnd2DLJ.ljN_global_minimizer_{exists,unique}`（$N=4,5,6,7$）除陈述本身外不带任何假设，只依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无 `native_decide`、不调用外部重放。魔数团簇 $N=7$ 的全局极小构型在 Lean 中被证明全等于 $C_{6v}$ 中心正六边形，基态能量为精确有理数 $E_7^*=-149827467/11952857$。原 198 份精确有理重放证书已公开发布为 Zenodo 数据集 [10.5281/zenodo.25580806](https://doi.org/10.5281/zenodo.25580806)（198/198 匹配、0 失败），作为独立对照与证书生成记录保留，不在主定理的信任基内；$N=5,6$ 的 160-bit Krawczyk 区间宽度 $5.70\times10^{-24}$ 与 $3.65\times10^{-21}$ 来自该归档重放。

- **英文原题：** *Rigorous Global Optimality and Uniqueness of Two-Dimensional Untruncated Lennard–Jones Clusters for $N = 5, 6, 7$ via Exact Spectral Gram Relaxations*
- **论文 PDF：** [main.pdf](paper/main.pdf)（19 页；源文件 [main.tex](paper/main.tex)）
- **Lean 4 形式化目录：** [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/)
- **证书归档：** Zenodo DOI [10.5281/zenodo.25580806](https://doi.org/10.5281/zenodo.25580806)，`lj2d_certificates_v1.tar.gz`（215 个文件，40,963,937 B；SHA-256 `7cd5e61626ab40ca848be9c693b0005a4722b25c5e2f00c24ef79e19eb101839`）

## 一、背景与问题难点

无量纲 $(12,6)$ Lennard–Jones 两体势
$$v_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6}=(r^{-6}-1)^2-1$$
在平衡距离 $r=1$ 处取唯一极小值 $-1$，是描述非极性范德华作用、稀有气体聚集体与胶体单层的标准原子模型。二维无限体系的宏观结晶已有严格理论：Theil 证明 Lennard–Jones 类相互作用在热力学极限下收敛到三角晶格，Bétermin–Zhang 证明三角晶格在全部二维 Bravais 晶格中最优。然而有限未截断团簇的严格全局最优性长期困难：势能面强非凸、粒子碰撞处奇异、具有连续的 $\mathrm{E}(2)$ 平移旋转不变性与离散的 $S_N$ 置换不变性，且每一对粒子都通过长程 $-2r^{-6}$ 吸引尾耦合。盆地跳跃与多起点数值搜索虽能可靠找到候选基态，却无法排除遗漏的异构体或狭窄漏斗。

小 $N$ 的势能面已显出微妙结构：$N=6$ 的候选基态是带一个环空位的六格六边形片（参考对称性 $C_s$），仅比竞争的 $C_{3v}$ 六原子三角形低 $\Delta E_6\approx0.04443$；到 $N=7$ 填满第一配位壳，得到 $C_{6v}$ 中心正六边形这一“魔数”团簇，与次低局域极小之间的能隙骤增至 $\Delta E_7\approx1.03358$，最小非刚性 Hessian 本征值也从 $N=6$ 的约 $20.25$ 跳到 $N=7$ 的约 $63.80$。三维情形中，Li 已用不变谱 Gram 半正定松弛证明三维 $\mathrm{LJ}_6$（正八面体）与 $\mathrm{LJ}_7$（五角双锥）的严格最优性；二维四粒子问题由 Luo 严格解决并证明 $(12,6)$ 平面极小构型为唯一菱形。本文把二维严格认证推进到 $N=5,6,7$。

## 二、核心结论速览

| 项目 | $N=5$ | $N=6$ | $N=7$（魔数） |
|---|---|---|---|
| 构型（参考对称性） | 两行梯形（$C_s$） | 六格六边形片（$C_s$） | $C_{6v}$ 中心正六边形 |
| 最近邻键数 | $7$ | $9$ | $12$ |
| 见证上界 $U_N$ | $-7.17802375449$ | $-9.35827434899$ | $-12.53486651767$ |
| 严格下界 $L_N$ | $-7.178023755$ | $-9.358274350$ | $-12.534866518$ |
| Krawczyk 区间宽度（归档重放） | $5.70\times10^{-24}$ | $3.65\times10^{-21}$ | $3.74\times10^{-20}$ |
| 精确基态能量 | 无单尺度有理形式 | 无单尺度有理形式 | $-149827467/11952857$ |
| 分离界 $r_{\min}$ / 直径 $D_N$（归档重放，子水平集驻点） | $2237/2500$ / $589/256$ | $2237/2500$ / $1373/512$ | $2237/2500$ / $1225/512$ |
| 分离界 / 直径界（Lean 内核，仅全局极小元） | $2237/2500$ / $589/256$ | $2237/2500$ / $1373/512$ | $2237/2500$ / $12/5$ |

主定理（Theorem 1）断言：对每个 $N\in\{5,6,7\}$，$E_N$ 在无碰撞构型集 $\mathcal{C}_N$ 上达到全局极小，且极小构型 $X^{(N)*}$ 在 $\mathrm{E}(2)\times S_N$ 下唯一。对 $N=7$，中心粒子到六个外粒子的半径与能量为
$$R^*=\left(\frac{11952857}{12211776}\right)^{1/6}\approx0.9964346372553197,\qquad
E_7^*=-\frac{\left(12+\frac{6}{3^3}+\frac{3}{4^3}\right)^2}{12+\frac{6}{3^6}+\frac{3}{4^6}}=-\frac{149827467}{11952857}\approx-12.53486651768694.$$

**优先权与自包含范围：** 本文原创优先权严格限定在 $N=5,6,7$。二维四粒子问题 $\mathrm{LJ}_4$ 已由 Luo（arXiv:2611.16990）严格证明；本文仅从初等基 $L_2=-1$、$L_3=-3$（单位等边三角形，已在 Lean 4 中形式化）重新证明 $N=4$（区间宽度 $9.87\times10^{-26}$，$L_4=-5.073420859$），目的只是构造 $L_3\to L_4\to L_5\to L_6\to L_7$ 的自包含归纳下界链，使链条不依赖任何未经验证的外部文献常数。只有 $N=7$ 的极小构型在 Lean 中被证明全等于中心正六边形（`lj7_global_minimizer_shape`），认证报告中也只有 $N=7$ 带点群标签 `C6v`；$N=4,5,6$ 的 `point_group` 均为 `null`，表中 $C_s$ 仅描述数值参考构型的对称性。

## 三、证明主线

整个证明按 $N=4,5,6,7$ 归纳推进，每个层级由六个相互衔接的机制组成，可概括为四条主线：

1. **精确见证与对称性提升（3.1 节）。** 每个 $N$ 给出显式有理平面见证 $X^{(N)}$，在 160-bit 向外舍入二进区间算术中验证 $E_N(X^{(N)})<U_N$，从而把全局极小限制在非空子水平集 $\mathcal{S}_N$ 内（能量平移不变，$\mathcal{S}_N$ 本身无界，固定平移自由度、例如令粒子 0 位于原点后才有界）。对 $N=7$，候选弱图的补图被组合验证为 6-轮图 $W_6$（$|\operatorname{Aut}(W_6)|=12$）；Krawczyk 盒的唯一不动点与全部 12 个轮图自同构下的区间包含推出 $C_{6v}$ 对称性，能量随之化为 $t=R^{-6}$ 的严格凸二次函数，最小值即 $E_7^*$。

2. **Tier-1 紧致存在性与 Tier-3 驻点分离（3.2 节）。** 存在性与驻点性首先由纯能量 Tier-1 界与有限直径给出：固定粒子 0 于原点消去平移自由度后，子水平集内的极小化序列有界，从而得到紧致性（不依赖驻点假设，避免循环论证），随后开集光滑性推出极小元满足驻点方程 $\nabla_{x_i}E_N=0$。在此基础上，因弱边阈值 $\tau=1/10$ 在势阱两侧各有一根、且 Tier-1 界略低于短分支根 $r_{\mathrm{short}}(1/10)\approx0.89477$，再对驻点应用 Tier-3 驻点分离：在最近粒子对连线上投影力平衡得精确轴向力恒等式，配合 1024 格两体场下界与归纳背景界 $L_{N-2}$，用区间分支定界一致证明 $r_{\min}=2237/2500=0.8948>r_{\mathrm{short}}(1/10)$（归档重放对子水平集全部驻点给出该界；Lean 对 $N=5,6,7$ 只对全局极小元证明，见第四节），从而所有弱对必落入长程吸引尾 $r\ge r_{\mathrm{weak}}(1/10)\approx1.64043$。

3. **Burnside 弱图普查与二维秩-2 谱 Gram 松弛（3.3–3.4 节）。** 由 $v_{\mathrm{LJ}}\ge-1$ 得弱边数上界 $m_{\max}=1,3,6,9$，用整数位掩码枚举全部非同构弱图并以 Burnside 轨道-稳定子恒等式验证完备性，得 $438$ 个原始类；$k$-顶点删除过滤（$k\le3$）解析排除 $244$ 个，余下 $194$ 个中 $190$ 个非候选图需分支定界排除。二维专用松弛包含三个精确半正定锥：无迹方向张量 Gram $K^{(2)}(W)\succeq0$（公分母 $M_2=4$，三维为 $M_3=12$）、中心化 Gram 与 Shor 提升；以及二维秩-2 距离矩不等式（比三维对应式严格更紧）、三维压缩谱割、势能包络、维里耦合与平面距离投影。离线用 Clarabel 求数值对偶后，把每个对偶半正定块舍入为 44-bit 整数外积因子 $Z_{\mathrm{exact}}=2^{-88}\sum_\ell v_\ell v_\ell^\top$，再用精确 `Fraction` 计算拉格朗日量，给出严格能量下界或 Farkas 不可行证书；$190$ 个非候选图共 $2786$ 个树节点全部排除。

4. **单遍定位、Krawczyk 收缩、Procrustes 刚性与精确重放（3.5 节与 4.1 节）。** 对唯一候选图做单遍定位分支定界，每个叶节点要么被排除，要么经正交 Procrustes 对齐落入刚体运动切片中半径 $R_{\max}=1/32$ 的 Frobenius 球。在临界盒内由 160-bit 区间 Krawczyk 算子证明驻点存在且在盒内唯一，并给出精确有理能量区间；再由 32 片 Taylor 积分 Hessian 与 Gershgorin 正性证明球内严格二次增长，从而推出全局极小元唯一（积分 Hessian 证书不推出球内逐点正定、梯度映射单射或驻点唯一）；四棵定位树共 $322$ 叶、$12$ 个定位叶、零开叶。重放脚本位于 `studies/morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py`（已随仓库分发），在 `python3.12 -B -S` 下运行并拦截 Clarabel 导入，仅用标准库精确有理与二进算术重放全部 $198$ 份 SHA-256 锁定证书，作者单次记录运行耗时 $443.15$ 秒、峰值内存 $150580$ KiB、完成 $8718016$ 次盒端点/角点审计。198 份证书本体已随 Zenodo 归档公开，解压后可按归档 `README.md` 端到端重放（见第四节命令）。

上述 190 个排除与 4 个定位在 Lean 内核中逐一实例化：其中 171 个排除沿归档的分支定界树进行（$N=4$：1 个；$N=5$：掩码 0、1、3；$N=6$：25 个；$N=7$：142 个），Lean 自行证明所用每一行的有效性并重算全部残差；其余 19 个（$N=5$：掩码 19、20、28；$N=6$：16 个）由不使用归档数据的直接不等式排除（见第四节）。

```mermaid
flowchart TD
    A["Lean 验证基 L2 = -1, L3 = -3 (2 节)"] --> B["N = 4 自包含重证 (Proposition 2)"]
    B --> C["Pillar 1-2: 160-bit 见证 + Tier-3 分离 r_min = 2237/2500 (3.1-3.2 节)"]
    C --> D["Pillar 3: Burnside 弱图普查 438 -> 194, 删除过滤 244 (3.3 节)"]
    D --> E["Pillar 4: 二维秩-2 谱 Gram SDP, 190 个非候选图, 2786 节点 (3.4 节)"]
    E --> F["Pillar 5: 单遍定位 + Krawczyk + 32 片 Hessian, 322 叶 0 开叶 (3.5 节)"]
    F --> I["Lean 4.36.0 内核: 190 个排除 + 4 个定位 + 存在性与装配, 584 模块 (4 节)"]
    I --> G["主结果: N = 4, 5, 6, 7 存在性与唯一性, 8 条顶层定理, 仅标准公理"]
    H["Pillar 6: 无求解器精确 Fraction 重放, 198 份证书, Zenodo 10.5281/zenodo.25580806 (4.1 节)"] -. "独立对照, 不在信任基内" .-> G
```

## 四、Lean 4 形式化与信任边界

**主定理已在 Lean 内核中无条件证明。** 在命名空间 `MorseAnd2DLJ` 中，对每个 $N\in\{4,5,6,7\}$，内核证明：

- `ljN_global_minimizer_exists`：存在无碰撞构型 $X$ 是 `ljEnergy 2 N` 的全局极小元，且 $E_N(X)\le U_N$；
- `ljN_global_minimizer_unique`：任意两个全局极小元满足 `congruent`（重排粒子编号后再作一次平面刚体运动即可重合）。

两条定理除陈述本身外不带任何假设，不含 `Bounds`、`Replay`、`hmin`、`hstat` 一类附加前提。8 条顶层定理用 `scripts/verify_axioms.sh --profile standard_only` 实测审计，均只依赖 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无 `native_decide`、无自定义公理，也无 IO 与外部进程；编译时启用 `autoImplicit = false` 与 `relaxedAutoImplicit = false`。对 $N=7$ 另有 `lj7_global_minimizer_shape`（任一全局极小元全等于中心正六边形 `Seven.reference`）、`lj7_hexagon_global_minimizer`、`lj7_hexagon_energy`（六边形能量为 $-149827467/11952857$）与 `lj7_energy_lower_bound`；归纳链所用下界为内核定理 `lj4_subcluster_lower`、`lj5_subcluster_lower` 与 `lj6_subcluster_lower`。

逐 $N$ 统计（论文表 5，数据取自 Lean 源码）：

| 项目 | $N=4$ | $N=5$ | $N=6$ | $N=7$ |
|---|---|---|---|---|
| `_exists` / `_unique` 所在模块 | `LJ4Complete` / 同 | `LJ5Complete.Attainment` / `LJ5Unique` | `LJ6Complete.Attainment` / `LJ6Complete` | `LJ7Complete.Attainment` / `LJ7Complete` |
| 弱图轨道类数 / 删除过滤后 | 2 / 2 | 8 / 7 | 54 / 42 | 374 / 143 |
| Lean 中证明的排除数 | 1 | 6 | 41 | 142 |
| 唯一候选弱图 | 边集 $\{(0,1)\}$ | 掩码 21 | 掩码 685 | 掩码 43868 |
| 刚体切片维数 $2N-3$ | 5 | 7 | 9 | 11（`Seven.slice_dimension`） |
| $E_N$ 下界 | $-5073420859/10^{9}$ | $-1435604751/(2\cdot10^{8})$ | $-187165487/(2\cdot10^{7})$ | $-149827467/11952857$（精确） |
| 见证上界 $U_N$ | $-101468417169/(2\cdot10^{10})$ | $-717802375449/10^{11}$ | $-935827434899/10^{11}$ | $-1253486651767/10^{11}$ |
| 闭包模块数 / 新增 | 27 / 27 | 84 / 57 | 213 / 129 | 584 / 371 |
| 闭包行数 / 新增 | 11,430 / 11,430 | 16,096 / 4,666 | 62,951 / 46,855 | 125,116 / 62,165 |

下界对一切无碰撞构型成立，上界针对 `ljN_global_minimizer_exists` 给出的极小元。模块与行数统计四个顶层模块 import 闭包内的 `Conjectures.MorseAnd2DLJ` 模块（不含 Mathlib；三个基础模块 `GeneralSoundnessKernel`、`GeneralRigidityUniqueness`、`LJ2DSeparationAndWitness` 计入 $N=4$）；切片维数仅对 $N=7$ 有 Lean 定理。候选掩码 1、21、685、43868 是整数位掩码（字典序第 $k$ 对对应第 $k$ 位，取 $S_N$ 轨道中最小者），对应弱边数为 1、3、6、9。分离与直径界：Lean 对 $N=4$ 在整个无碰撞子水平集上证明 $r_{\min}\ge2237/2500$、直径 $\le443/256$（`lj4_sublevel_bounds`）；对 $N=5,6,7$ 仅对全局极小元（`GlobalMinimizer`）证明 $r_{\min}\ge2237/2500$，直径界分别为 $589/256$、$1373/512$、$12/5$（`lj5_global_minimizer_bounds`、`lj6_global_minimizer_bounds`、`Seven.diameter_bound`）；论文 Lemma 5 对子水平集全部驻点的陈述（$N=7$ 直径 $1225/512$）由归档重放核验，不是 Lean 定理。

190 个非候选弱图全部在内核中排除。其中 171 个沿归档排除树进行，但不信任归档：每个此类模块（如 `Seven.Replay.exclude6576`）把树（以及所用的归档行权重）写成 Lean 字面量，在核内证明所用每一行在物理点处成立，再用 `decide`、`norm_num` 与 `linarith` 关闭每个叶节点；其余 19 个（$N=5$：掩码 19、20、28；$N=6$：16 个）由不使用归档数据的直接不等式排除；Lean 证明不读取归档文件。存在性由能量在紧致无碰撞区域上的连续性得到（$N=7$ 时坐标位于 $[-3,3]$、两两距离至少 $21/25$），论文 Proposition 6 因此由内核核验，抽象装配定理的 `hattains` 假设也随之消去。

**信任边界（论文第 4 节表 4）：** A 层是 Lean 4.36.0 内核证明，即主定理的信任基，信任 Lean 内核以及 Mathlib 中实数、矩阵与有限类型的定义。B 层是独立 Python 精确重放（`python3.12 -B -S`、`NoClarabel`、`fractions.Fraction` 与 160-bit 二进算术），主定理不使用它；它信任 CPython 解释器、标准库整数与有理算术以及重放与模型构造代码，Clarabel 仅离线提议对偶。C 层外部文献常数依赖为空，全部归纳下界都是从 $L_2=-1$、$L_3=-3$ 出发的 Lean 定理。表 2 中的 160-bit Krawczyk 宽度不是 Lean 定理，Lean 证明的是上表中较粗的有理区间；论文表 6 的行族有效性矩阵只针对 B 层归档，内核证明自行证明它用到的每一行。

**独立对照归档：** 198 份证书本体（194 个 `.json.gz` 与 4 个 `level.json`，共 40,919,079 B）已发布为 Zenodo 数据集 DOI [10.5281/zenodo.25580806](https://doi.org/10.5281/zenodo.25580806)，文件 `lj2d_certificates_v1.tar.gz`（215 个文件，40,963,937 B，SHA-256 `7cd5e61626ab40ca848be9c693b0005a4722b25c5e2f00c24ef79e19eb101839`）；对该归档的完整重放 198/198 匹配、0 失败。

**Morse 部分边界：** 同目录下的伴随 Morse 模块 `MorseSeparationAndTransition.lean` 不在四个顶层模块的 import 闭包内。本研究的 Lean 结论只涉及二维 $\mathrm{LJ}_4$–$\mathrm{LJ}_7$，不对三维 Morse 团簇作任何陈述；论文仅在展望中提到 Morse 团簇。

**形式化细节：** Mathlib 中 $0^{-1}=0$，若 `GlobalMinimizer` 对全部 $(\mathbb{R}^2)^N$ 量化，碰撞构型会得到虚假的两体能 $V(0)=0$；因此 `GlobalMinimizer`、`congruent_globalMinimizer` 与 8 条顶层定理都只在 `CollisionFree` 构型上量化，而抽象矩阵刚性、切片 Hessian 矫顽性以及对碰撞不敏感的两体能量预算引理（如 `lj2d_sublevel_star_budget_rmin`）无需该假设。

**复现命令（论文第 5 节，在仓库根目录执行）：**

```bash
lake build Conjectures.MorseAnd2DLJ.LJ4Complete \
  Conjectures.MorseAnd2DLJ.LJ5Unique \
  Conjectures.MorseAnd2DLJ.LJ6Complete \
  Conjectures.MorseAnd2DLJ.LJ7Complete
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ4Complete \
  MorseAnd2DLJ.lj4_global_minimizer_exists \
  MorseAnd2DLJ.lj4_global_minimizer_unique
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ5Complete.Attainment \
  MorseAnd2DLJ.lj5_global_minimizer_exists
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ5Unique \
  MorseAnd2DLJ.lj5_global_minimizer_unique
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ6Complete.Attainment \
  MorseAnd2DLJ.lj6_global_minimizer_exists
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ6Complete \
  MorseAnd2DLJ.lj6_global_minimizer_unique
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ7Complete.Attainment \
  MorseAnd2DLJ.lj7_global_minimizer_exists
bash scripts/verify_axioms.sh --profile standard_only \
  Conjectures.MorseAnd2DLJ.LJ7Complete \
  MorseAnd2DLJ.lj7_global_minimizer_unique
```

每条 `verify_axioms.sh` 命令指定定义所列声明的模块。`lake build Conjectures.MorseAnd2DLJ.Main` 不覆盖这些定理，因为 `Main` 只导入三个基础模块与 Morse 模块。

独立对照（仅需 Python 3.12，无第三方包与数值求解器；命令取自归档 `README.md`，另加 `-S` 以禁止导入第三方 `site-packages`）：

```bash
sha256sum lj2d_certificates_v1.tar.gz
tar -xzf lj2d_certificates_v1.tar.gz
cd lj2d_certificates_v1
sha256sum -c SHA256SUMS.txt
python3.12 -B -S -m Conjectures.MorseAnd2DLJ.m8_engine.lj2d.verify_lj2d_4_7 \
  --through 4 --workers 1
python3.12 -B -S -m Conjectures.MorseAnd2DLJ.m8_engine.lj2d.verify_lj2d_4_7 \
  --workers 4
```

第一条重放在 $N=4$ 后停止，用于快速检查；第二条以 4 个进程重放 $N=4$–$7$，记录运行耗时 $443.15$ 秒。

## 五、学术意义与快速导读路线

这项工作给出了二维未截断 Lennard–Jones 势在 $N=4,5,6,7$ 上由 Lean 内核完整核验的严格基态认证（原创优先权限于 $N=5,6,7$）：它补上了从三粒子等边三角形到七粒子魔数中心正六边形的有限团簇成核序列，并把二维谱 Gram 松弛的结构（无迹方向张量锥、秩-2 距离矩、平面高度方向投影）推进到具有实际竞争力的计算规模（$443.15$ 秒、峰值内存 $147.05$ MiB）。其中未启用平面距离投影的 $N=6$ 仅 $41$ 个非候选图就需要 $1841$ 个树节点，而 $N=7$ 借助平面距离投影把 $142$ 个非候选树压缩到 $770$ 个节点（全部 $N=4,5,6,7$ 合计 $190$ 个非候选图共 $2786$ 个树节点），说明维度专用几何约束在规模扩展中的关键作用。同一套 $(d,N)$ 一般化组件也构成把二维认证推进到 $N\ge8$ 以及研究三维变程 Morse 团簇结构相变的基础。

快速导读路线（页码对应 19 页版 `main.pdf`）：

| 内容 | 位置（19 页版） | 说明 |
|---|---|---|
| 摘要 | 摘要（p.1–2） | 纯 Lean 信任边界与主结果 |
| 验证范围框、引言与优先权声明 | 验证范围框与第 1 节（p.2–3） | $N=5,6,7$ 优先权边界与 $N=4$ 自包含说明 |
| 问题表述与主结果 | 第 2 节（p.3–6） | Theorem 1（p.3）、Proposition 2（p.5）；图 1 在 p.5，表 1 与表 2 在 p.6 |
| 160-bit 见证与 $E_7^*$ 推导 | 3.1 节（p.5–7） | Lemma 3（p.5）、Theorem 4（p.6）；轮图自同构包含、$C_{6v}$ 对称性、$E_7^*$ 精确有理式 |
| 证明架构图 | 图 2（p.7） | 归纳链、单层流水线、Lean 内核证明与独立归档对照 |
| Tier-3 驻点分离与有限直径 | 3.2 节（p.7–9） | Lemma 5（p.8）、Proposition 6（p.9）；短弱分支消除、轴向力恒等式、$r_{\min}$ 与 $D_N$（Lean 与归档量词对照见 §4） |
| Burnside 普查与顶点删除过滤 | 3.3 节（p.10） | Lemma 7（p.10）；$438\to194$、$190$ 个非候选图 |
| 二维秩-2 谱 Gram 松弛与精确对偶 | 3.4 节（p.10–11） | Lemma 8（p.10）；$K^{(2)}(W)$、二维距离矩、压缩谱割、44-bit 整数对偶 |
| 单遍定位、Krawczyk 与 Procrustes 刚性 | 3.5 节（p.11–12） | Lemma 9（p.12）；$322$ 叶、$12$ 定位、$0$ 开叶、$R_{\max}=1/32$；表 3（p.13） |
| Lean 陈述与三层信任边界 | 第 4 节（p.13–16） | 表 4（p.14）信任边界、表 5（p.15）逐 $N$ 纯 Lean 统计、`CollisionFree` 与形式化细节（p.15–16） |
| 独立 Python 重放与有限审计 | 4.1 节（p.13–16） | $198$ 份证书、$8718016$ 次端点/角点有限审计；表 6（p.16）行族有效性矩阵（仅针对归档） |
| 数据、代码与复现可用性 | 第 5 节（p.16–17） | Zenodo DOI、表 7（p.17）证书清单、Lean 编译与公理审计命令、归档重放命令 |
| 讨论与展望 | 第 6 节（p.17–18） | 成核路径、算法要点与 $N\ge8$ 展望 |
| AI 工具声明与参考文献 | p.18–19 | |

**关键文件：** 论文源文件 [`main.tex`](paper/main.tex) 与 [`main.pdf`](paper/main.pdf)；Lean 模块位于 [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/)；认证元数据为 [`studies/morse8-global-optimality/evidence/certificates/manifest.json`](../../studies/morse8-global-optimality/evidence/certificates/manifest.json) 与 [`studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json`](../../studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json)；证书本体见 Zenodo DOI [10.5281/zenodo.25580806](https://doi.org/10.5281/zenodo.25580806)。
