# 二维未截断 Lennard–Jones (12,6) 势的完整变分理论：统一旗舰长文导读

**一句话核心结论：** 本文把同一研究项目的三篇预印本深度整合为一部 70 页统一专著，围绕同一个未截断二维 Lennard–Jones (12,6) 势
$v_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6}$、同一距离平方变量、同一对称群 $E(2)\times S_N$ 与同一最优三角晶格 $a^{*}A_2$，建立从有限团簇（$N=4,5,6,7$）的精确全局最优性与刚性唯一性，到有限三角晶格补丁的 $O(\sqrt{N})$ 表面能下界，再到自由密度体能量下界、严格周期全局唯一性与有限 $N$ 局部/Palm 结晶的完整纯 Lean~4 变分理论。

- 英文原题：*A Complete Variational Theory of the Two-Dimensional Untruncated Lennard–Jones $(12,6)$ Potential: Finite Clusters, $O(\sqrt{N})$ Surface Energy, and Exact Zero-Gap Crystallization in Pure Lean 4*
- 论文： [main.pdf](paper/main.pdf)（70 页；LaTeX 源：[main.tex](paper/main.tex)，参考文献：[refs.bib](paper/refs.bib)）
- 整合来源（原三篇预印本，快照保留在 git tag `v3.1-pre-consolidation-archive`）：
  - aiXiv:2612.09675（体能量零间隙结晶、有限 $N$ 局部/Palm 结晶与一维伴随定理）
  - aiXiv:2612.09684（有限三角晶格补丁的壳层分解 $O(\sqrt{N})$ 表面能下界）
  - aiXiv:2612.09707（二维团簇 $\mathrm{LJ}_4$–$\mathrm{LJ}_7$ 的全局最优性与唯一性）
- Lean 4 形式化目录：[`lean/FormalChemResearch/LJ2DCrystallization/`](../../lean/FormalChemResearch/LJ2DCrystallization/)（整包 760 模块 / 157,545 行 / 4,090 条定理与引理 / 59 条公理审计条目；`chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0`；共享底座 `FormalChemResearch.Common.Clusters`，9 模块 / 3,593 行 / 243 定理）
  - Part I：[`FiniteClusters/`](../../lean/FormalChemResearch/LJ2DCrystallization/FiniteClusters/)（617 模块 / 127,254 行）
  - Part II：[`SurfaceEnergy/`](../../lean/FormalChemResearch/LJ2DCrystallization/SurfaceEnergy/)（6 模块 / 745 行）
  - Part III：[`Crystallization/`](../../lean/FormalChemResearch/LJ2DCrystallization/Crystallization/)（132 模块 / 28,958 行）
- 独立精确有理数重放归档（仅作交叉核验，不是 Lean 前提）：Zenodo DOI [10.5281/zenodo.25580806](https://doi.org/10.5281/zenodo.25580806)

## 1. 统一记号与三层变分结构

本文在全文统一使用以下约定，避免三篇原稿之间记号冲突：

| 记号 | 统一含义 |
|---|---|
| 势能 | $v_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6}$，$v_{\mathrm{LJ}}(1)=-1$ |
| 距离平方变量 | $s=\lvert x-y\rvert^{2}$，$V(s)=s^{-6}-2s^{-3}$；Part III 使用尺度化坐标 $s=b|x|^{2}$（$b=\sqrt3/2$） |
| 总能量 | $E_{\mathrm{LJ}}(X)=\sum_{i<j}v_{\mathrm{LJ}}(\lvert x_i-x_j\rvert)$；固定 $N$ 下确界为 $E_{\mathrm{LJ}}^{*}(N)$（不再用 $E_N$） |
| 晶格与常数 | $A_2=\mathbb{Z}(1,0)\oplus\mathbb{Z}(\tfrac12,\tfrac{\sqrt3}{2})$，$q(m,n)=m^{2}+mn+n^{2}$，$Z_{A_2}(k)$，$a^{*}=(Z_{A_2}(12)/Z_{A_2}(6))^{1/6}$，$e_{\mathrm{tri}}=-Z_{A_2}(6)^{2}/(2Z_{A_2}(12))$ |
| 对称群 | $E(2)\times S_N$（平面欧氏等距与粒子置换） |

三层结构为：
- **Part I（有限团簇）**：固定 $N\in\{4,5,6,7\}$，在无晶格限制的碰撞自由平面构型上精确确定全局极小点，证明存在性与模 $E(2)\times S_N$ 的唯一性；
- **Part II（有限晶格补丁）**：固定最优晶格 $a^{*}A_2$ 上的有限子集 $T\subset\mathbb{Z}^{2}$，给出显式 $O(\sqrt{N})$ 表面能下界；
- **Part III（体相、周期与无穷晶格）**：在自由密度下对全部碰撞自由平面构型证明精确下界、热力学极限、无条件严格周期全局唯一性及有限 $N$ 局部/Palm 结晶。

## 2. 核心结论速览

| 部分 / 量或结论 | 精确值 / 内容 |
|---|---|
| 最优间距与体能量 | $a^{*}=(Z_{A_2}(12)/Z_{A_2}(6))^{1/6}=0.990193636287355\ldots$；$e_{\mathrm{tri}}=-Z_{A_2}(6)^{2}/(2Z_{A_2}(12))=-3.382123478611066\ldots$ |
| Part I：$\mathrm{LJ}_4$–$\mathrm{LJ}_7$ | 每个 $N\in\{4,5,6,7\}$ 存在全局极小点且模 $E(2)\times S_N$ 唯一；原创优先权仅限 $N=5,6,7$，$N=4$ 由 $L_2=-1,L_3=-3$ 重证（此前由 Luo 证明） |
| Part I：$\mathrm{LJ}_7$ 精确能量 | $C_{6v}$ 中心正六边形，$R^{*}=(11{,}952{,}857/12{,}211{,}776)^{1/6}$，$E_{\mathrm{LJ}}^{*}(7)=-149{,}827{,}467/11{,}952{,}857$ |
| Part I：$\mathrm{LJ}_5/\mathrm{LJ}_6$ 刚性包络 | $160$ 位 Krawczyk 区间宽度 $5.70\times10^{-24}$ / $3.65\times10^{-21}$；Lean 内证明更粗的有理数包络 $L_4,\ldots,L_7$ |
| Part II：全壳表面能下界 | $E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}\ge 3.9053398016173\sqrt{N}-0.52322$（$N\ge1$），$N=1$ 处误差 $3.68\times10^{-6}$ |
| Part II：纯根式与最近邻形式 | $3.834967554736\sqrt{N}$（$N\ge2$）；$3.451249\sqrt{N}-\tfrac12$ |
| Part III：自由密度下界与极限 | $E_{\mathrm{LJ}}(X)/N\ge e_{\mathrm{tri}}$；$\lim_{N\to\infty}E_{\mathrm{LJ}}^{*}(N)/N=e_{\mathrm{tri}}$ |
| Part III：周期全局唯一性 | 任意周期构型若每粒子能量为 $e_{\mathrm{tri}}$，必为 $a^{*}A_2$ 的欧氏等距像（无先验间距限制） |
| Part III：有限 $N$ 结晶 | 离壳有序对数 $O_{R_0,\delta}(N\eta_N)=o(N)$；$1-o(1)$ 粒子局部双射到旋转 $a^{*}A_2$；经验 Palm 泛函弱收敛 |
| 一维伴随定理 | $e_{\mathrm{tri}}^{(1)}=-\zeta(6)^{2}/\zeta(12)=-715/691$ |
| 验证规模 | 整包：760 模块 / 157,545 行 / 4,090 条定理与引理 / 59 条 `#print axioms` 审计条目（共享 `Common.Clusters` 9 模块 / 3,593 行 / 243 定理）；Part I：617 模块 / 127,254 行 / 2,197 条（导入闭包 605 模块 / 126,068 行 + 8 个共享 `Common.Clusters` 模块）；Part II：6 模块 / 745 行 / 49 条；Part III：132 模块 / 28,958 行 / 1,807 条 |
| 三维诊断 | $e_{\mathrm{HCP}}=-8.61107118$，$e_{\mathrm{FCC}}=-8.61020023$；有限基 `float64` 线性规划停在 $-9.13157219$，尚差 $0.52050$（数值诊断，非定理） |

## 3. Part I：有限团簇的全局最优性与刚性唯一性

Part I 研究固定 $N\in\{4,5,6,7\}$ 的碰撞自由平面构型 $\mathcal C_N$ 上的能量 $E_{\mathrm{LJ}}$，证明其全局极小点存在且模 $E(2)\times S_N$ 唯一。技术核心是六支柱架构：

1. **见证上界与规范弱图**：对每个 $N$ 给出显式有理数见证 $X^{(N)}$ 及 $E_{\mathrm{LJ}}(X^{(N)})<U_N$；在阈值 $-\tau=-1/10$ 下定义弱边并得到规范候选弱图，其边掩码为 $1,21,685,43{,}868$。
2. **平稳分离与有限直径**：经由轴向力恒等式与维里恒等式（Tier-3 平稳分离）证明任意平稳点满足 $r_{\min}\ge 2237/2500=0.8948>r_{\mathrm{short}}(1/10)$，并给出直径界 $D_4,D_5,D_6,D_7$。
3. **弱图普查与顶点删除过滤**：Burnside 轨道-稳定子枚举得到 $2,8,54,374$ 条弱图（共 438），$k$-顶点删除过滤（$k\le3$）后留下 194 条，其中 190 条非候选图。
4. **二维谱 Gram 半定松弛**：利用无迹方向张量 Gram 矩阵 $K^{(2)}(W)\succeq0$（分母 $M_2=4$）、中心化 Gram、Shor 提升、秩 2 距离矩不等式以及 $3\times N$ 压缩谱割，190 条非候选弱图全部被精确排除（2,786 个树节点）。
5. **候选定位、Krawczyk 收缩与刚性**：四个定位树共 322 叶、12 个定位、0 个未闭合叶；$160$ 位 Krawczyk 算子证明临界盒内平稳点唯一，32 切片 Taylor 积分 Procrustes Hessian 刚性球（$R_{\max}=1/32$）保证严格二次增长。
6. **Lean 内核与独立重放**：八个顶层定理 `MorseAnd2DLJ.ljN_global_minimizer_exists` / `_unique`（$N=4,5,6,7$）在 Lean 4.36.0 内核中无条件证明，仅依赖 `propext`、`Classical.choice`、`Quot.sound`，零 `sorry`、零 `native_decide`、不读取外部重放。198 个 SHA-256 锁定证书的独立精确有理数重放（$443.15$ s，198/198 匹配，0 失败）保存在 Zenodo DOI 10.5281/zenodo.25580806，作为 **可信基之外的交叉核验**，不是任何 Lean 定理的前提。

$\mathrm{LJ}_7$ 的精确闭式能量来自一参数 $C_{6v}$ 正则六边形族上的严格凸二次型：
$$
E_{\mathrm{LJ}}(R)=\Bigl(12+\frac{6}{3^{6}}+\frac{3}{4^{6}}\Bigr)R^{-12}-2\Bigl(12+\frac{6}{3^{3}}+\frac{3}{4^{3}}\Bigr)R^{-6},
$$
在 $t^{*}=R^{-6}=12{,}211{,}776/11{,}952{,}857$ 处取得唯一极小值，从而
$$
E_{\mathrm{LJ}}^{*}(7)=-\frac{149{,}827{,}467}{11{,}952{,}857}.
$$

## 4. Part II：有限三角晶格补丁的壳层分解 $O(\sqrt{N})$ 表面能下界

本部分只考虑固定最优晶格 $a^{*}A_2$ 的有限坐标补丁 $T\subset\mathbb{Z}^{2}$（$N=|T|$），核心结论为
$$
E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}\ \ge\ \frac{39053398016173}{10^{13}}\sqrt{N}-\frac{52322}{10^{5}}
=3.9053398016173\,\sqrt{N}-0.52322\quad(N\ge1),
$$
在 $N=1$ 处精确到 $3.68\times10^{-6}$。证明由四步组成：

- **精确格点恒等式**：定义分段键权重 $\operatorname{bond}(d)=0$（$d=0$）、$\operatorname{bond}(d)=-v_{\mathrm{LJ}}(\lvert\iota(d)\rvert)$（$d\neq0$）与割 $\operatorname{cut}(T)=\frac12\sum_{p\in T}\sum_{q\notin T}\operatorname{bond}(q-p)$，证明 $E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}=\operatorname{cut}(T)$。
- **离散等周不等式**：先用三个投影（$n_1,n_2,n_\Delta$）证明 $12|T|\le(n_1+n_2+n_\Delta)^{2}+3$，再用投影-出口引理得到 $2(n_1+n_2+n_\Delta)\le\operatorname{bnd}(T)$，从而得到 Harborth 边界不等式 $\operatorname{bnd}(T)^{2}\ge48|T|-12$ 并导出小 $N$ 最小值 $\operatorname{bnd}=6,10,12,18$（$N=1,2,3,7$）。
- **旋转坐标系三出口估计**：用三阶旋转 $\tau(m,n)=(-m-n,m)$ 构造方向一致的三出口和 $\Theta_d(T)$，证明与方向 $d$ 无关的常数界 $12|T|\le\Theta_d(T)^2+3$ 以及 $N\ge2$ 时的 $81|T|\le7\Theta_d(T)^2$。
- **全壳求和**：由绝对收敛的格点键级数得到 $\sum_d\Theta_d(T)\operatorname{bond}(d)=6\operatorname{cut}(T)$，结合 $\sum_{d\neq0}\operatorname{bond}(d)=-2e_{\mathrm{tri}}$ 与 $c\le\Theta_d(T)$ 得到 $-\frac{e_{\mathrm{tri}}}{3}c\le E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}$，取 $c=\sqrt{12N-3}$ 或 $\sqrt{81N/7}$ 并用有理数插值得到最终显式常数。

与最近邻常数 $3.451249$ 相比，改进因子恰为全格点键权重与最近邻键权重之比 $(-2e_{\mathrm{tri}})/(6|v_{\mathrm{LJ}}(a^{*})|)=1.13157\ldots$。上述表面能界不依赖 Part III 的结晶主定理与严格 Fourier 证书，但复用 Part III 的格点级数与常数引理（论文 Section 11）。此外，Proposition 4.8（`lj2d_proposition_s`）是唯一引入 Part III 严格证书的独立接口，把该证书的壳层等式（原空间节点等式、两种对偶环消失、Fourier 割恒等式）汇编起来，并蕴含离晶格体能量下界 $E_{\mathrm{LJ}}(X)\ge N e_{\mathrm{tri}}$。

**范围边界（重要）**：Theorems 4.1–4.7 仅对固定晶格 $a^{*}A_2$ 的有限子集成立；Proposition 4.8 是独立的精确壳层接口；机器可读的范围记录位于 `evidence/STAGE5_SURFACE_ENERGY_AUDIT_SUMMARY.json`，其中 `off_lattice` 为 `false`。该常数是无条件下界，不是尖锐 Wulff 表面张力（六角团簇标定值约 $4.47$，本下界约覆盖其 $87.4\%$）。

## 5. Part III：精确零间隙结晶与 $(2m,m)$ 族

Part III 在自由密度下对全部碰撞自由构型给出完整理论，核心对象是一个模 36 原子插值证书：

- **Laplace 分裂与变号权重**：把 $v_{\mathrm{LJ}}(\ell|x|)$ 写成高斯叠加，权重 $\tilde w(\alpha)=C_{\mathrm{pos}}\alpha^{5}-C_{\mathrm{neg}}\alpha^{2}$ 在 $\alpha_0=1.3331574\ldots$ 变号；在 $\alpha=1$ 处分裂为 $V_{\mathrm{long}}$ 与 $V_{\mathrm{short}}$，对偶轮廓为 $W_{\mathrm{short}}$。
- **模 36 插值问题**：取 $I=\{0,1,3,4,7,9,12,13,16,19,21,25,27,28,31\}$ 模 36 的 15 个容许留数，构造非负屏障 $\Pi(s)=\prod_{a\in I}(2\sin\frac{\pi}{36}(s-a))^{2}$；在全部容许壳层处做二阶 Hermite 匹配，使用统一阻尼 $H=27/50$（原子部分）与 $h=17/50$（屏障与尾部）。
- **有限原子系统与 Schur–Neumann 压缩**：把未知量分为 $21$ 维有限节点与 $\ell^{1}(\mathcal T;\mathbb{R}^{2})$ 尾部；用精确有理原点数据 $c_{1,0}=c_{2,0}=12471189/10^{6}$、$C_1=-C_2=-116604/10^{6}$，证明压缩因子 $\rho_+<14/10^{7}$、$\rho_-<4/10^{7}$ 与误差界 $a_{\mathrm{tail}}<38/10^{9}$、$\delta_{\mathrm{af}}<96/10^{6}$。
- **证书 (C1)–(C6)**：插值、结构、自对偶、原空间符号 $J_R>0$（模 36 容许壳层外）、对偶符号 $J_H\ge0$ 与原点斜率 $\widetilde J_H'\ge44$。
- **符号认证**：覆盖 $(0,0.04]$ 原点区、14 个半胞 $[0.04,14.5]$（1,122 个盒子，最小安全因子 1.658）以及无界尾部 $[14.5,23)$、$[23,\infty)$（因子化正弦屏障，安全因子 $\ge1.5927$、$\ge5.739$）。
- **精确零间隙**：一维 $L^{1}$ Poisson 求和加平衡恒等式给出 $\widehat f_{\mathrm{LJ}}(0)=0$ 与 $-\tfrac12 f_{\mathrm{LJ}}(0)=e_{\mathrm{tri}}$；Bochner 恒等式给出 $E_{\mathrm{LJ}}(X)/N\ge e_{\mathrm{tri}}$（Theorem 7.1），显式有限簇序列给出热力学极限（Theorem 7.2）。
- **严格周期全局唯一性**：零余量迫使所有差向量落在模 36 容许壳层上；结合局部能量引理、四点引理、等边刚性引理与真子集严格性，证明周期最优构型必为 $a^{*}A_2$ 的欧氏等距像（Theorem 7.3）。
- **有限 $N$ 局部/Palm 结晶**：离壳底引理给出有序离壳对数 $O_{R_0,\delta}(N\eta_N)=o(N)$；几何清洗与 Case A/B 二分（局部无三角形付 $O(1)$ 惩罚；有三角形则由紧性吸附到三角晶格并给出正空位罚）得到 $1-o(1)$ 粒子的局部双射与任意半径的 $\epsilon$-collar 匹配；Markov 分割完成局部结晶证明，并推出三角晶格 $O(2)$-不变柱观测量的经验 Palm 收敛以及经 $SO(2)$ 平均后的一般有界连续柱观测量收敛。各粒子方向 $Q_i$ 可以不同，因此允许宏观多晶粒与 $o(N)$ 缺陷（Remark 7.8）。
- **一维精确伴随定理**：$\widehat F_1(k)=k^{2}(1-k)^{3}Q_8(k)$ 在 $[0,1]$ 上为正有理多项式的 Bernstein 展开，原空间松弛精确分解为 $\sin^{2}(\pi x)\,\mathrm{gapFactor}((2\pi x)^{-1})$，给出 $e_{\mathrm{tri}}^{(1)}=-715/691$（Theorem 7.9）。
- **$(2m,m)$ 族**：$m=6$ 由上述无穷尾证书完全证明；$m\in\{4,5,7,8,10\}$ 仅给出 40 位有效数字、239 个采样点的有限块观测（Remark 7.10），不声称下界。

## 6. 统一验证、信任边界与复现

- **单一纯 Lean 4.36.0 包 `FormalChemResearch.LJ2DCrystallization` 中的三层定理集**（Part II 复用 Part III 的级数与常数引理，论文 Section 11；整包 760 模块、157,545 行、4,090 条定理与引理、`Audit.lean` 中 59 条 `#print axioms` 条目；共享底座 `FormalChemResearch.Common.Clusters` 9 模块 / 3,593 行 / 243 定理由本项研究与 LJ8、Morse8 共用）：
  1. Part III：`FormalChemResearch.LJ2DCrystallization.Crystallization`，132 个模块，28,958 行，1,807 条定理与引理；仅依赖 `propext`、`Classical.choice`、`Quot.sound`，零 `ofReduceBool`、零 `sorry`。
  2. Part II：`FormalChemResearch.LJ2DCrystallization.SurfaceEnergy`，6 个模块，745 行，49 条定理，13 个公开定义与缩写；`Audit.lean` 含 5 条 Part II 主定理审计条目；改写前审计（40/40 隔离重建、声明逐字核对、独立跨模型盲审 0 阻断发现）记录于 `evidence/STAGE5_SURFACE_ENERGY_AUDIT_SUMMARY.json`。
  3. Part I：`FormalChemResearch.LJ2DCrystallization.FiniteClusters`，617 个模块，127,254 行（四个顶层模块的导入闭包为 605 模块 / 126,068 行 + 8 个共享 `Common.Clusters` 模块 / 2,843 行）；八个顶层定理无条件、零 `sorry`、零 `native_decide`，无外部重放。
- **可信计算基之外的外部交叉检查**：Part III 的两个零神谕区间验证器（55 位/186 比特 `mpmath` 与 200 比特整数二进制）；Part I 的 198 个证书精确有理数重放（Zenodo DOI 10.5281/zenodo.25580806）；Part II 的隔离重建、声明逐字核对与盲审。它们都不构成任何 Lean 定理的前提，论文 Section 11 对每项逐条说明。
- **范围边界**：有限 $N$ 局部/Palm 结论允许宏观多晶与 $o(N)$ 边界/晶界缺陷；不声称任意非周期无穷零温基态唯一性、单个有限 $N$ 基态全局无缺陷单晶刚性、离晶格 $O(\sqrt{N})$ 表面能、尖锐 Wulff 渐近、正温度相变或三维基态。三维 `float64` 两点 Fourier 规划仅作为数值诊断记录在 Remark 7.11。

**复现命令：**
```bash
# 整包构建与公理审计（chemlib@v0.29.0 + FormalChem@v0.6.3 + Lean 4.36.0）
lake build FormalChemResearch.LJ2DCrystallization.Main FormalChemResearch.LJ2DCrystallization.Audit
python3 -B scripts/verify.py lj2d-crystallization --in-tree-only

# Part I（详见论文 Section 3.3 与 README.md）
lake build FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ4Complete \
  FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ5Unique \
  FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ6Complete \
  FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ7Complete
```

## 7. 快速导读路线

页码对应重编译后的 70 页 `main.pdf`：

- **§1 Introduction and unified formulation（pp. 3–10）**：统一势能、距离平方变量、对称群与晶格记号；三层变分结构；主结果总表（Table 1，p. 5）；与 Colbrook (2026) 的逐定理差异（Table 3，p. 9）；局部 Delaunay 反例（Table 2，p. 8）；三维对比；高斯叠加失败。
- **Part I（pp. 10–25）**：§2 主定理（Theorem 2.1，$N=4,5,6,7$ 全局最优性与唯一性）、自包含归纳基（Proposition 2.2）、$\mathrm{LJ}_7$ 精确能量（Theorem 2.4）、平稳分离与有限直径、弱图普查、二维谱 Gram 松弛、Krawczyk 定位与刚性（Figure 2–3，pp. 12, 14）；Table 4–5（pp. 13）、Table 6（p. 20）。§3 验证架构：三层信任边界（Table 7，p. 21）、逐 $N$ 统计（Table 8，p. 22）、独立重放与行族有效矩阵（Table 9–10，pp. 23–24）、复现命令。
- **Part II（pp. 25–39）**：§4 精确格点恒等式与主定理（Theorem 4.1 全壳下界，Theorems 4.2–4.7，Proposition 4.8，范围边界）。§5 离散等周（Theorem 4.5、Theorem 4.6 的证明，Table 11，p. 31）与割分解（Theorems 5.8–5.10）。§6 旋转坐标系三出口界、全壳求和（Tables 12–13，p. 35）、精确壳层等式、形式化验证（Figure 4，p. 37；Table 14，p. 38）。
- **Part III（pp. 40–61）**：§7 Laplace 分裂与模 36 原子证书（主结果定理 7.1–7.5、7.7、7.9 与 Remarks 7.6、7.8、7.10–7.11；常数表 Table 15–16，pp. 46–47；半胞表 Table 17，p. 49；Figure 5–6，p. 51）。§8 严格周期全局唯一性与有限簇可达性（Table 18，p. 55；Figure 7，p. 56）。§9 有限 $N$ 离壳对控制、几何清洗、Markov 分割与经验 Palm 收敛。§10 一维精确定理与 $(2m,m)$ 族（Table 19，p. 62；Figure 8，p. 62）。
- **§11 Unified verification, trust boundary, and reproducibility（pp. 62–65）**：三层 Lean 开发清单（Table 20，p. 63）、外部区间交叉检查（Table 21，p. 64）、精确可信计算基边界、复现命令（p. 65）。
- **§12 Conclusion, open problems, and acknowledgements（pp. 66–67）**：结果总结、五个开放问题、AI 辅助方法说明。
- **Appendix A Auxiliary analytic lemmas（pp. 67–68）**：正弦因子对数凹性、商对数凹性、原点斜率转移与符号认证并集引理。
- **Appendix B Certified surface-energy constants and statement-to-declaration index（pp. 68–69）**：Part II 常数推导与 29 行 / 39 个声明名的陈述-声明对照表（Table 22，p. 69）；References（pp. 69–70）。

## 8. 文件索引

- 论文源：[`paper/main.tex`](paper/main.tex)，编译产物：[`paper/main.pdf`](paper/main.pdf)，参考文献：[`paper/refs.bib`](paper/refs.bib)，样式：[`paper/formalchem-paper.sty`](paper/formalchem-paper.sty)（与 `templates/formalchem-paper.sty` 逐字节一致）。
- 图件（统一编号 Figure 1–8）：[`paper/figures/`](paper/figures/) — `fig1_potential_and_patch.pdf`；TikZ 源 `fig2_clusters.tex`、`fig3_cluster_pipeline.tex`、`fig4_surface_architecture.tex`；`fig5`–`fig8` PDF/PNG。
- 证据与审计：[`evidence/`](evidence/)（保留原有内容）；Stage 5 审计汇总已复制为 [`evidence/STAGE5_SURFACE_ENERGY_AUDIT_SUMMARY.json`](evidence/STAGE5_SURFACE_ENERGY_AUDIT_SUMMARY.json)；Part III 审计脚本：[`evidence/scripts/verify_all.sh`](evidence/scripts/verify_all.sh)。
- 两篇原预印本对应目录（`lj2d-surface-energy`、`lj2d-clusters-and-morse`）作为存档保存在不可变标签 `v3.1-pre-consolidation-archive` 中，可用 `git checkout v3.1-pre-consolidation-archive -- studies/<slug>` 取回。
