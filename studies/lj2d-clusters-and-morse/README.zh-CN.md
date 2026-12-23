# 二维未截断 Lennard–Jones 团簇（$N=5,6,7$）的严格全局最优性与唯一性：精确谱 Gram 松弛与 Lean 4 形式化

**一句话核心结论：** 对二维未截断 $(12,6)$ Lennard–Jones 势，$N=5,6,7$ 的全局极小构型在平面等距变换与粒子置换商 $\mathrm{E}(2)\times S_N$ 意义下存在且唯一；其中魔数团簇 $N=7$ 必为 $C_{6v}$ 对称的中心正六边形，其基态能量为精确有理数 $E_7^*=-149827467/11952857$，而 $N=5,6$ 的基态能量被 160-bit 精确有理 Krawczyk 区间分别锁定在宽度 $5.70\times10^{-24}$ 与 $3.65\times10^{-21}$ 之内。该结论的验证层级为 Lean 内核（抽象健全性与装配，且仅对论文表 5 所列行族有核内定理）+ 作者运行的外部精确有理重放（198 份证书，证书本体尚未公开分发）。

- **英文原题：** *Rigorous Global Optimality and Uniqueness of Two-Dimensional Untruncated Lennard–Jones Clusters for $N = 5, 6, 7$ via Exact Spectral Gram Relaxations*
- **论文 PDF：** [main.pdf](paper/main.pdf)（18 页；源文件 [main.tex](paper/main.tex)）
- **Lean 4 形式化目录：** [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/)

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
| Krawczyk 区间宽度 | $5.70\times10^{-24}$ | $3.65\times10^{-21}$ | $3.74\times10^{-20}$ |
| 精确基态能量 | 无单尺度有理形式 | 无单尺度有理形式 | $-149827467/11952857$ |
| 分离界 $r_{\min}$ / 直径 $D_N$ | $2237/2500$ / $589/256$ | $2237/2500$ / $1373/512$ | $2237/2500$ / $1225/512$ |

主定理（Theorem 1）断言：对每个 $N\in\{5,6,7\}$，$E_N$ 在无碰撞构型集 $\mathcal{C}_N$ 上达到全局极小，且极小构型 $X^{(N)*}$ 在 $\mathrm{E}(2)\times S_N$ 下唯一。对 $N=7$，中心粒子到六个外粒子的半径与能量为
$$R^*=\left(\frac{11952857}{12211776}\right)^{1/6}\approx0.9964346372553197,\qquad
E_7^*=-\frac{\left(12+\frac{6}{3^3}+\frac{3}{4^3}\right)^2}{12+\frac{6}{3^6}+\frac{3}{4^6}}=-\frac{149827467}{11952857}\approx-12.53486651768694.$$

**优先权与自包含范围：** 本文原创优先权严格限定在 $N=5,6,7$。二维四粒子问题 $\mathrm{LJ}_4$ 已由 Luo（arXiv:2611.16990）严格证明；本文仅从初等基 $L_2=-1$、$L_3=-3$（单位等边三角形，已在 Lean 4 中形式化）重新证明 $N=4$（区间宽度 $9.87\times10^{-26}$，$L_4=-5.073420859$），目的只是构造 $L_3\to L_4\to L_5\to L_6\to L_7$ 的自包含归纳下界链，使链条不依赖任何未经验证的外部文献常数。只有 $N=7$ 在认证报告中获得形式化的点群标签 `C6v`，$N=4,5,6$ 的 `point_group` 均为 `null`，表中 $C_s$ 仅描述数值参考构型的对称性。

## 三、证明主线

整个证明按 $N=4,5,6,7$ 归纳推进，每个层级由六个相互衔接的机制组成，可概括为四条主线：

1. **精确见证与对称性提升（3.1 节）。** 每个 $N$ 给出显式有理平面见证 $X^{(N)}$，在 160-bit 向外舍入二进区间算术中验证 $E_N(X^{(N)})<U_N$，从而把全局极小限制在非空有界子水平集 $\mathcal{S}_N$ 内。对 $N=7$，候选弱图的补图被组合验证为 6-轮图 $W_6$（$|\operatorname{Aut}(W_6)|=12$）；Krawczyk 盒的唯一不动点与全部 12 个轮图自同构下的区间包含推出 $C_{6v}$ 对称性，能量随之化为 $t=R^{-6}$ 的严格凸二次函数，最小值即 $E_7^*$。

2. **Tier-1 紧致存在性与 Tier-3 驻点分离（3.2 节）。** 存在性与驻点性首先由适用于全体子水平集 $\mathcal{S}_N$ 的纯能量 Tier-1 界与有限直径给出紧致性（不依赖驻点假设，避免循环论证），随后开集光滑性推出极小元满足驻点方程 $\nabla_{x_i}E_N=0$。在此基础上，因弱边阈值 $\tau=1/10$ 在势阱两侧各有一根、且 Tier-1 界略低于短分支根 $r_{\mathrm{short}}(1/10)\approx0.89477$，再对驻点应用 Tier-3 驻点分离：在最近粒子对连线上投影力平衡得精确轴向力恒等式，配合 1024 格两体场下界与归纳背景界 $L_{N-2}$，用区间分支定界一致证明 $r_{\min}=2237/2500=0.8948>r_{\mathrm{short}}(1/10)$，从而所有弱对必落入长程吸引尾 $r\ge r_{\mathrm{weak}}(1/10)\approx1.64043$。

3. **Burnside 弱图普查与二维秩-2 谱 Gram 松弛（3.3–3.4 节）。** 由 $v_{\mathrm{LJ}}\ge-1$ 得弱边数上界 $m_{\max}=1,3,6,9$，用整数位掩码枚举全部非同构弱图并以 Burnside 轨道-稳定子恒等式验证完备性，得 $438$ 个原始类；$k$-顶点删除过滤（$k\le3$）解析排除 $244$ 个，余下 $194$ 个中 $190$ 个非候选图需分支定界排除。二维专用松弛包含三个精确半正定锥：无迹方向张量 Gram $K^{(2)}(W)\succeq0$（公分母 $M_2=4$，三维为 $M_3=12$）、中心化 Gram 与 Shor 提升；以及二维秩-2 距离矩不等式（比三维对应式严格更紧）、三维压缩谱割、势能包络、维里耦合与平面距离投影。离线用 Clarabel 求数值对偶后，把每个对偶半正定块舍入为 44-bit 整数外积因子 $Z_{\mathrm{exact}}=2^{-88}\sum_\ell v_\ell v_\ell^\top$，再用精确 `Fraction` 计算拉格朗日量，给出严格能量下界或 Farkas 不可行证书；$190$ 个非候选图共 $2786$ 个树节点全部排除。

4. **单遍定位、Krawczyk 收缩、Procrustes 刚性与精确重放（3.5 节与 4.1 节）。** 对唯一候选图做单遍定位分支定界，每个叶节点要么被排除，要么经正交 Procrustes 对齐落入刚体运动切片中半径 $R_{\max}=1/32$ 的 Frobenius 球。球内由 160-bit 区间 Krawczyk 算子证明驻点存在唯一并给出精确有理能量区间，再由 32 片 Taylor 积分 Hessian 与 Gershgorin 正性证明严格二次增长；四棵定位树共 $322$ 叶、$12$ 个定位叶、零开叶。重放脚本位于 `studies/morse8-global-optimality/evidence/m8_engine/lj2d/verify_lj2d_4_7.py`（已随仓库分发），在 `python3 -B -S` 下运行并拦截 Clarabel 导入，仅用标准库精确有理与二进算术重放全部 $198$ 份 SHA-256 锁定证书，作者单次记录运行耗时 $443.15$ 秒、峰值内存 $150580$ KiB、完成 $8718016$ 次盒端点/角点审计；因 198 份证书本体尚未公开分发，无法从本 checkout 端到端执行上述重放。

```mermaid
flowchart TD
    A["Lean 验证基 L2 = -1, L3 = -3 (2 节)"] --> B["N = 4 自包含重证 (Proposition 2)"]
    B --> C["Pillar 1-2: 160-bit 见证 + Tier-3 分离 r_min = 2237/2500 (3.1-3.2 节)"]
    C --> D["Pillar 3: Burnside 弱图普查 438 -> 194, 删除过滤 244 (3.3 节)"]
    D --> E["Pillar 4: 二维秩-2 谱 Gram SDP, 190 个非候选图, 2786 节点 (3.4 节)"]
    E --> F["Pillar 5: 单遍定位 + Krawczyk + 32 片 Hessian, 322 叶 0 开叶 (3.5 节)"]
    F --> G["主结果: N = 5, 6, 7 全局最优与唯一性 (Theorem 1)"]
    H["Pillar 6: 无求解器精确 Fraction 重放, 198 份证书, 0 违例 (4.1 节)"] -. "独立复核" .-> G
    I["Lean 4.36.0 形式化: 83 条公开定理, 仅标准公理 (4 节)"] -. "框架与基础引理" .-> G
```

## 四、Lean 4 形式化与信任边界

形式化部分位于 `lean/Conjectures/MorseAnd2DLJ/`，包含三个二维相关模块：`GeneralSoundnessKernel.lean`（867 行，31 条公开定理，覆盖一般 $(d,N)$ 的 $K^{(d)}(W)\succeq0$、中心化 Gram、秩-$d$ 矩、Shor 提升、线性与半定对偶及 Farkas 可靠性、弱边与顶点删除界）、`GeneralRigidityUniqueness.lean`（1183 行，33 条公开定理，覆盖 Procrustes 对齐、Gram 到 Procrustes 位移、32 片 Taylor 积分矫顽性、Gershgorin 正定性、带 `CollisionFree` 限制的 `GlobalMinimizer`、`hexclude` 与抽象唯一性装配）以及 `LJ2DSeparationAndWitness.lean`（559 行，19 条公开定理，覆盖 Lennard–Jones 单调性、短弱分支消除、二维 $\mathrm{LJ}_3$ 的精确最优性与唯一性、$N=4$ 至 $8$ 的有理见证、星形预算 $r_{\min}$、轴向力、维里与四点引理）。三个模块均可独立编译（`exit=0`），并通过 `verify_axioms.sh` 审计：83 条二维相关公开定理（连同伴随 Morse 模块共 106 条）仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorry`、无 `native_decide`、无自定义公理，且编译时启用 `-DautoImplicit=false` 与 `-DrelaxedAutoImplicit=false`。

**信任边界必须明确：** 三个层次在论文第 4 节表 4 中逐项列出。A 层是上述 Lean 4.36.0 框架，它机械核验所有代数与几何基础引理以及抽象全局装配定理，但**不**在 Lean 内核中逐图实例化 $N=5,6,7$ 的证书；B 层是无求解器精确 Python 重放（`python3 -B -S`、`NoClarabel`、`fractions.Fraction` 与 160-bit 二进算术），它信任 CPython 解释器、标准库整数与有理算术以及重放与模型构造代码的正确性，Clarabel 仅离线用于提议对偶，处于可信计算基之外；C 层的外部文献常数依赖为空，全部归纳下界自包含地来自 Lean 验证的 $L_2=-1$、$L_3=-3$。

另有两处形式化细节值得注意。其一，Mathlib 中 $0^{-1}=0$，若 `GlobalMinimizer` 对全部 $(\mathbb{R}^2)^N$ 量化，碰撞构型会得到虚假的两体能 $V(0)=0$；因此配置层的全局极小、见证与唯一性装配定理，以及携带 `CollisionFree X` 假设的碰撞敏感能量与分离定理，均严格把量化限制在 `CollisionFree` 构型上，而抽象的矩阵刚性、切片 Hessian 矫顽性以及对碰撞不敏感的两体能量预算引理（如 `lj2d_sublevel_star_budget_rmin`）则无需该假设。其二，`GeneralRigidityUniqueness.lean` 证明的 `isOpen_collisionFree`、`congruent_collisionFree`、`congruent_globalMinimizer`、`global_minimizer_stationary` 以及两条抽象装配定理 `global_optimality_and_uniqueness_assembly` 与 `global_optimality_and_uniqueness_of_stationary_gluing` 都带有 `CollisionFree` 限制。

## 五、学术意义与快速导读路线

这项工作给出了二维未截断 Lennard–Jones 势在 $N=5,6,7$ 上完整、可复核的严格基态认证：它补上了从三粒子等边三角形到七粒子魔数中心正六边形的有限团簇成核序列，并把二维谱 Gram 松弛的结构（无迹方向张量锥、秩-2 距离矩、平面高度方向投影）推进到具有实际竞争力的计算规模（$443.15$ 秒、峰值内存 $147.05$ MiB）。其中未启用平面距离投影的 $N=6$ 仅 $41$ 个非候选图就需要 $1841$ 个树节点，而 $N=7$ 借助平面距离投影把 $142$ 个非候选树压缩到 $770$ 个节点（全部 $N=4,5,6,7$ 合计 $190$ 个非候选图共 $2786$ 个树节点），说明维度专用几何约束在规模扩展中的关键作用。同一套 $(d,N)$ 一般化组件也构成把二维认证推进到 $N\ge8$ 以及研究三维变程 Morse 团簇结构相变的直接基础。

快速导读路线（页码对应 18 页版 `main.pdf`）：

| 内容 | 位置（18 页版） | 说明 |
|---|---|---|
| 摘要、引言与严格优先权声明 | 摘要与第 1 节（p.1–3） | 研究背景、$N=5,6,7$ 优先权边界与 $N=4$ 自包含说明 |
| 问题表述与主结果 | 第 2 节（p.3–5） | Theorem 1、Proposition 2；图 1 在 p.5，表 1 与表 2 在 p.6 |
| 证明架构总览 | 第 3 节（p.5） | 图 2 归纳链与单层流水线（p.5） |
| 160-bit 见证与 $E_7^*$ 推导 | 3.1 节（p.5–7） | Lemma 3、Theorem 4（p.6）；轮图自同构包含、$C_{6v}$ 对称性、$E_7^*$ 精确有理式 |
| Tier-3 驻点分离与有限直径 | 3.2 节（p.7–9） | Lemma 5（p.7）、Proposition 6（p.9）；短弱分支消除、轴向力恒等式、$r_{\min}$ 与 $D_N$ |
| Burnside 普查与顶点删除过滤 | 3.3 节（p.9） | $438\to194$、$190$ 个非候选图 |
| 二维秩-2 谱 Gram 松弛与精确对偶 | 3.4 节（p.10–11） | $K^{(2)}(W)$、二维距离矩、压缩谱割、44-bit 整数对偶 |
| 单遍定位、Krawczyk 与 Procrustes 刚性 | 3.5 节（p.11–12） | $322$ 叶、$12$ 定位、$0$ 开叶、$R_{\max}=1/32$；表 3（p.12） |
| 无求解器精确重放与有限审计 | 4.1 节（p.13–14） | $198$ 份证书、$8718016$ 次端点/角点有限审计；表 5（p.18）行族有效性矩阵 |
| 形式化框架与三层信任边界 | 第 4 节（p.13–18） | 表 4（p.17）、Lean 模块、`CollisionFree` 细节 |
| 数据、代码与复现可用性 | 第 5 节（p.14） | 表 6（p.18）清单、重放脚本路径、Lean 编译与公理审计命令、待归档证书说明 |
| 讨论与展望 | 第 6 节（p.14–15） | 成核路径、算法要点与 $N\ge8$ 展望 |
| AI 工具声明与参考文献 | p.15–16 | AI 声明与参考文献位于 p.15–16；表 4–6 位于 p.17–18 |

**关键文件：** 论文源文件 [`main.tex`](paper/main.tex) 与 [`main.pdf`](paper/main.pdf)；Lean 模块位于 [`lean/Conjectures/MorseAnd2DLJ/`](../../lean/Conjectures/MorseAnd2DLJ/)；认证元数据为 [`studies/morse8-global-optimality/evidence/certificates/manifest.json`](../../studies/morse8-global-optimality/evidence/certificates/manifest.json) 与 [`studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json`](../../studies/morse8-global-optimality/evidence/certificates/master_lj2d_4_7_report.json)。
