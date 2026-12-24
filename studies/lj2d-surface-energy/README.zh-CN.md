# 未截断二维 Lennard–Jones (12,6) 势下有限三角晶格补丁的壳层分解 $O(\sqrt{N})$ 表面能下界

**英文原题**：*Shell-Resolved $O(\sqrt{N})$ Surface-Energy Lower Bounds for Finite Triangular-Lattice Patches of the Untruncated Two-Dimensional Lennard–Jones $(12,6)$ Potential*

**论文文件**：[main.pdf](paper/main.pdf)（v3，共 19 页；源文件 [main.tex](paper/main.tex)，参考文献 [refs.bib](paper/refs.bib)）

**形式化代码目录**：[`lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/`](../../lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/)

**一句话核心结论**：对任意有限集合 $T\subset a^{*}A_{2}$，记 $N=|T|$，在未截断二维 Lennard–Jones $(12,6)$ 势与最优晶格间距 $a^{*}$ 下，表面能超额满足
$$E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}\;\ge\;3.9053398016173\,\sqrt{N}-0.52322,$$
该下界在 $N=1$ 处与真值相差不超过 $3.68\times 10^{-6}$，且全部常数与证明均在 Lean 4.36.0 中机器验证。

## 1. 背景与问题难点

二维三角晶格记为 $A_{2}=\mathbb{Z}u_{1}+\mathbb{Z}u_{2}$，其中 $u_{1}=(1,0)$、$u_{2}=(\tfrac12,\tfrac{\sqrt3}{2})$，并记 $q(m,n)=m^{2}+mn+n^{2}$。未截断的 Lennard–Jones $(12,6)$ 势写作
$$V_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6},\qquad V_{\mathrm{LJ}}(1)=-1.$$
对有限构型 $X=\{x_{1},\dots,x_{N}\}\subset\mathbb{R}^{2}$，无序对能量为
$$E_{\mathrm{LJ}}(X)=\sum_{1\le i<j\le N}V_{\mathrm{LJ}}\bigl(|x_{i}-x_{j}|\bigr).$$
在缩放晶格 $aA_{2}$ 上，单粒子能量是 $t=a^{-6}$ 的二次函数，其唯一极小点为
$$a^{*}=\left(\frac{Z_{A_{2}}(12)}{Z_{A_{2}}(6)}\right)^{1/6}=0.9901936363\ldots,\qquad e_{\mathrm{tri}}=-\frac{Z_{A_{2}}(6)^{2}}{2Z_{A_{2}}(12)}=-3.382123478611066\ldots,$$
其中 $Z_{A_{2}}(k)=\sum_{u\in A_{2}\setminus\{0\}}\|u\|^{-k}$。

Blanc–Lewin（2015）和 Bétermin–Zhang（2015）的已发表文献仍将任意构型、自由密度下的二维 Lennard–Jones 体相结晶视为开放问题。[伴随稿](../lj2d-crystallization/)（aiXiv:2612.09675；[Zenodo](https://doi.org/10.5281/zenodo.25573633)）报告了关于热力学极限的结果，未经过同行评议，Lean 开发与本文同仓。本文的定理 1.1–1.7 不依赖该体相结论；$a^{*}$ 和 $e_{\mathrm{tri}}$ 直接由三角晶格的 Epstein 级数和尺度最小化给出。本文问的是固定晶格上 $N$ 点补丁的能量至少比 $N e_{\mathrm{tri}}$ 高多少。

这一问题的困难来自两点。第一，表面与体积的标度关系给出 $\sqrt{N}$ 的预期：二维补丁约有 $O(\sqrt{N})$ 个边界粒子，未饱和键导致的表面能应随 $\sqrt{N}$ 增长；但对短程势成立的标准离散等周与局部分解方法依赖硬核或有限作用半径。第二，$(12,6)$ 势既无硬核也无有限截断，且其 Laplace 密度的符号发生变化，因而不是完全单调势，短程方法无法直接定量迁移。长程尾部必须按位移逐层求和，而正是这一壳层求和改进了最终常数。

## 2. 核心结论速览

设 $T\subset\mathbb{Z}^{2}$ 为有限坐标补丁，$N=|T|$，$\partial_{d}T=\{p\in T:p+d\notin T\}$ 为沿位移 $d$ 离开补丁的格点数，最近邻方向集合为 $\mathsf{D}=\{(1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1)\}$，有向最近邻出口数记为 $b(T)=\sum_{d\in\mathsf{D}}\#\partial_{d}T$。论文证明的主要结论如下表。

| 估计形式 | 系数 $c_{1}$ | 常数项 $c_{0}$ | 适用范围 | 对应 Lean 声明 |
|---|---:|---:|---|---|
| 最近邻 | $3.451249$ | $\tfrac12$ | $N\ge 1$ | `nearest_surface_rational` |
| 全壳层纯平方根 | $3.834967554736$ | $0$ | $N\ge 2$ | `lj2d_exact_a2_patch_pure_sqrt_lower` |
| 全壳层线性加常数 | $3.9053398016173$ | $0.52322$ | $N\ge 1$ | `lj2d_exact_a2_patch_surface_energy_lower` |

三条下界均形如 $E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}\ge c_{1}\sqrt{N}-c_{0}$。其中主结论为定理 1.1：
$$E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}\;\ge\;\frac{39053398016173}{10^{13}}\sqrt{N}-\frac{52322}{10^{5}}.$$
在 $N=1$ 处，左端为 $-e_{\mathrm{tri}}=3.382123478611066\ldots$，右端为 $3.3821198016\ldots$，两者相差 $3.68\times 10^{-6}$。更精确的最近邻形式为
$$E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}\;\ge\;\tfrac12\bigl|V_{\mathrm{LJ}}(a^{*})\bigr|\bigl(4\sqrt3\,\sqrt{N}-1\bigr),\qquad 0.996289772\le \bigl|V_{\mathrm{LJ}}(a^{*})\bigr|\le 1.$$
此外，纯组合结论为离散三角晶格等周不等式 $b(T)^{2}\ge 48N-12$（定理 1.5），它在每个六边形团簇 $H_{k}$（$|H_{k}|=3k^{2}+3k+1$，$b(H_{k})=6(2k+1)$）上取等，并直接推出 $N=1,2,3,7$ 处的最小出口数 $b=6,10,12,18$。

这些有理常数的来源可以逐项核对：全壳层主常数由代数常数 $2e_{0}/\sqrt3=3.9053398016173049\ldots$ 向下取整得到 $c_{1}=39053398016173/10^{13}$，常数项 $c_{0}=0.52322$ 则是插值差 $c_{1}-e_{0}=0.5232163\ldots$ 的向上取整，两者都使不等式减弱而保持有效，在 $N=1$ 处留下 $3.6769938\ldots\times10^{-6}$ 的余量；纯平方根常数来自 $3e_{0}/\sqrt7=3.8349675547360979\ldots$，有理值向下取整后余量为 $9.8\times10^{-14}$；最近邻常数来自 $2\sqrt3\,|V_{\mathrm{LJ}}(a^{*})|$，其中核验证给出 $|V_{\mathrm{LJ}}(a^{*})|\ge0.996289772$ 与 $\sqrt3\ge1.7320508075$。体相常数本身由闭式 $Z_{A_{2}}(6)=6\zeta(3)L(3,\chi_{-3})$、$Z_{A_{2}}(12)=6\zeta(6)L(6,\chi_{-3})$ 核对。

需要明确区分的是：$3.9053$ 是无条件下界，并非尖锐的渐近 Wulff 表面张力。数值上六边形团簇的归一化超额随 $N$ 增大趋于约 $4.47$（由最后三行作 $1/k$ 与 $1/k^{2}$ Richardson 外推得到 $4.4694$），因此 $3.9053$ 约为该基准的 $87.4\%$；这仅作为数值观察记录，论文并未断言六边形团簇渐近最优。六边形的最近邻出口满足 $b(H_k)/\sqrt{|H_k|}\to4\sqrt3$，最近邻项渐近取紧；差距来自较长位移，例如 $d=2u_1$ 的实际三出口计数渐近为通用下界的两倍。

## 3. 证明主线

证明完全离散，由三个相互衔接的机制构成。

**（一）壳层分解与精确切分恒等式。** 记键权 $\mathrm{bond}(d)=-V_{\mathrm{LJ}}(\|\iota(d)\|)$，其中 $\iota(p)=a^{*}(m u_{1}+n u_{2})$。关键恒等式为
$$E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}=\mathrm{cut}(T),\qquad \mathrm{cut}(T)=\frac12\sum_{p\in T}\sum_{q\in\mathbb{Z}^{2}\setminus T}\mathrm{bond}(q-p),$$
以及按位移重排
$$\sum_{d\in\mathbb{Z}^{2}}\bigl(\#\partial_{d}T\bigr)\,\mathrm{bond}(d)=2\,\mathrm{cut}(T).$$
精确切分恒等式消去了 $N e_{\mathrm{tri}}$ 体相项；按位移重排后，只计从补丁内跨到补丁外的键。

**（二）等周边界下界与旋转标架。** 通过三个整数投影 $\pi_{1}(m,n)=m$、$\pi_{2}(m,n)=n$、$\Delta(m,n)=m+n$ 的链式界与优化，得到 $12|T|\le(a+b_{2}+c)^{2}+3$，再由投影与出口的单调选择引理得到 $2(a+b_{2}+c)\le b(T)$，合并即得 $b(T)^{2}\ge 48|T|-12$。这是 Harborth（1974）经典边数上界的三投影证法及 Lean 4 形式化：若 $E_{\mathrm{nn}}(T)$ 是内部无向最近邻边数，则 $b(T)=6N-2E_{\mathrm{nn}}(T)$，因此边界界等价于 $E_{\mathrm{nn}}(T)\le3N-\sqrt{12N-3}$。Heitmann–Radin（1980）的粘性圆盘基态定理用到该上界；$N=1,2,3,7$ 时的最小边界 $6,10,12,18$ 也直接由此推出，并由显式构型达到。为把投影估计用到任意位移 $d$，引入格点坐标中的 $120^{\circ}$ 旋转 $\tau(m,n)=(-m-n,m)$ 与三出口计数
$$\Theta_{d}(T)=\#\partial_{d}T+\#\partial_{\tau d}T+\#\partial_{\tau^{2}d}T,$$
并证明对每个 $d\ne 0$ 一致成立的
$$12|T|\le \Theta_{d}(T)^{2}+3,\qquad |T|\ge 2\ \text{时}\quad 81|T|\le 7\,\Theta_{d}(T)^{2}.$$
常数 $12$ 与 $d$ 无关，使同一估计可以对全部壳层求和。第二个不等式的常数 $81/7$ 由七点六边形 $H_1$ 取等（最近邻 $d$ 的 $\Theta_d=9$）；相邻两点的 $\Theta_d=5$，但 $162<175$。

**（三）长程尾和与有理包络。** 将 $\Theta_{d}(T)$ 对全部非零位移加权求和，得到三重和恒等式 $\sum_{d}\Theta_{d}(T)\,\mathrm{bond}(d)=6\,\mathrm{cut}(T)$。若 $c\le\Theta_{d}(T)$ 对所有 $d\ne0$ 成立，则
$$-\frac{e_{\mathrm{tri}}}{3}\,c\le E_{\mathrm{LJ}}(T)-N e_{\mathrm{tri}}.$$
取 $c=\sqrt{12N-3}$ 或 $c=\sqrt{81N/7}$，再用核验证的体相常数下界 $-e_{\mathrm{tri}}\ge e_{0}=3.382123478611066$ 与有理插值引理（命题 6.5）把 $e_{0}\sqrt{12N-3}/3$ 压到有理常数 $c_{1}\sqrt{N}-c_{0}$，即得主定理。壳层求和带来的增益来自边界权重的替换：最近邻权重为 $6|V_{\mathrm{LJ}}(a^{*})|=5.9777386\ldots$，全壳层权重为 $-2e_{\mathrm{tri}}=6.7642469\ldots$，两者之比 $1.1315728\ldots$ 恰是从 $3.4512$ 提升到 $3.9053$ 的因子。

```mermaid
flowchart TD
    A["输入：有限补丁 T ⊂ Z²，N = |T|"] --> B["精确切分恒等式 E_LJ(T) − N e_tri = cut(T)"]
    B --> C["按位移重排 Σ (#∂_d T) bond(d) = 2 cut(T)"]
    C --> D["离散等周不等式 b(T)² ≥ 48N − 12（三投影 + 链式界）"]
    D --> E["旋转标架三出口界：12|T| ≤ Θ_d² + 3，且 81|T| ≤ 7Θ_d²"]
    C --> E
    E --> F["三重和恒等式 Σ Θ_d(T) bond(d) = 6 cut(T)"]
    F --> G["全壳层下界：−(e_tri/3)·c ≤ E_LJ(T) − N e_tri"]
    G --> H["体相常数下界 e₀ 与有理插值（命题 6.5）"]
    H --> I["主结论：E_LJ(T) − N e_tri ≥ 3.9053398016173√N − 0.52322"]
```

## 4. Lean 4 形式化与信任边界

形式化在 Lean 4.36.0 内核中完成，编译选项包括 `-DwarningAsError=true`、`-DautoImplicit=false` 与 `-DrelaxedAutoImplicit=false`。六个模块为：

- `Isoperimetry.lean`：格点、二次型、链式界、三投影定理、出口、边界计数、投影—出口引理、等周不等式与小 $N$ 最小值；
- `RotatedProjections.lean`：三阶旋转、二次型不变性、方向自适应标架、三出口计数及其两个不等式；
- `LatticeCut.lean`：补丁映射、键权、键和、补丁能量、切分、精确切分恒等式、交叉数与最近邻切分下界；
- `SurfaceEnergy.lean`：三条表面能下界的精确形式与有理形式、$|V_{\mathrm{LJ}}(a^{*})|$ 的区间包络、三重和、全壳层下界及其两种显式形式、任意枚举形式；
- `ExactShells.lean`：原始节点、对偶节点与物理对偶节点陈述、格点特化、成对精确性、傅里叶格点切分恒等式；
- `Unconditional.lean`：组装命题 1.8（精确壳层结构）的单一声明；其存在性子句调用伴随开发中的 `FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate`，因此命题 1.8 携带该未审预印本开发的 off-lattice 体积断言 $E_{\mathrm{LJ}}(X)\ge N e_{\mathrm{tri}}$。

信任边界是结果的一部分，而非附加说明：

1. **仅限固定晶格子集（定理 1.1–1.7）。** 定理 1.1–1.7 只涉及固定晶格 $a^{*}A_{2}$ 的有限子集。可机读范围记录中对应字段为 `"off_lattice": false`；这些定理不对 $\mathbb{R}^{2}$ 中任意 $N$ 点构型作任何陈述，也不蕴含这类陈述。单独的命题 1.8 由伴随未审预印本开发中的 `FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate` 提供严格证书；严格证书本身即推出任意有限无碰撞构型的 off-lattice 体积不等式 $E_{\mathrm{LJ}}(X)\ge N e_{\mathrm{tri}}$（见论文 §7），命题 1.8 与定理 1.1–1.7 逻辑独立。
2. **不是 Wulff 常数。** 定理 1.1 是无条件下界，不是尖锐渐近表面张力，也未声称渐近最优。
3. **尺度固定。** 全文固定 $a=a^{*}$；尽管论证机制在壳层全吸引的尺度上具有有限的协变性，形式化只覆盖 $a^{*}$。
4. **公开问题。** 任意非晶格构型的 $O(\sqrt{N})$ 表面能下界；无缺陷有限 $N$ 单晶刚性；尖锐 Wulff 形状收敛与真实表面张力识别；三维对应问题（其体相常数亦未知）。

核审计方面：六个模块共有 43 条公开源定理与 6 条 `private` 定理（合计 49 条源定理），以及 12 个公开定义或缩写；环境审计覆盖 134 条声明，连同 29 个依赖模块共 5061 条声明，所用公理仅为 `propext`、`Classical.choice` 与 `Quot.sound`，不存在 `sorry`、额外公理或原生 oracle。六个模块均从干净目标文件目录独立重建，40/40 次重建成功；论文从这 6 个 Stage 5 模块引用的 56 条本地声明名逐字匹配源文件；新增引用的 `bochner_lj_lower_bound_rescaled` 与 `FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate` 位于伴随开发的 `lean/Conjectures/LJCrystallization/Lean/` 模块中；独立跨模型盲审结论为通过，P0 与 P1 问题均为 0。命题 1.8（精确壳层结构）记录严格证书在最优尺度上的四条子句：原始壳层等式、单位余体积坐标的对偶环消失（`dual_lattice`）、物理坐标的对偶环消失（`physical_dual_node`）与傅里叶切分恒等式（`spectral_cut`）；它在逻辑上独立于定理 1.1–1.7，不参与表面能下界的证明。严格证书的四条性质（非负可积 $\widehat f$、Fourier 反演、$f(\ell^{-1}x)\le V_{\mathrm{LJ}}(\|x\|)$、$-\tfrac12 f(0)=e_{\mathrm{tri}}$）一步即推出任意有限无碰撞构型满足 $E_{\mathrm{LJ}}(X)\ge N e_{\mathrm{tri}}$；因此命题 1.8 的存在性子句携带了伴随未审预印本开发 `FinalUnconditionalTheorem.lj2d_unconditional_strict_certificate` 的 off-lattice 体积断言。§1.4 的 S1 范围句仅针对定理 1.1–1.7。无条件求和直接使用由 Epstein 级数得到的 `bond_hasSum`、位移重排及旋转得到的 `triple_hasSum`，以及键权非负和统一三出口界，不需要严格 Fourier 证书。

## 5. 学术意义与快速导读路线

本文的意义在于：对未截断的 $(12,6)$ 势，在固定三角晶格上给出显式常数、可机器验证的 $O(\sqrt{N})$ 表面能下界，并把长程相互作用的贡献精确地归因于全壳层键权和与最近邻键权之比。新贡献是定理 1.1、1.2、1.7 与全壳层求和；定理 1.5、1.6 为经典 Harborth 上界及其推论提供三投影证法与形式化。论文同时明确划出了从晶格到非晶格、从无条件下界到尖锐 Wulff 极限之间的开放边界。

从方法上看，本文把短程势结晶理论中的离散等周机制与长程势所必需的壳层求和结合起来，并指出长程势的表面常数提升可以完全归因于边界出口所携带的键权：最近邻近似只计算一层键，而按位移重排后的全壳层权重自动包含所有更远壳层的贡献。这一分解也为后续改进提供了清晰入口：当前下界与六边形团簇数值基准之间的差距来自较长位移的实际出口数超过统一下界；若要进一步走向非晶格构型或尖锐 Wulff 极限，则还需要有限 $N$ 刚性、紧性或表面自由能泛函分析等额外工具，这些均在 §9 中逐项说明。

建议的阅读路线（页码为 v3 PDF 中的章节起始页）：

1. **§1 引言与主要结果（第 2 页；主要结果第 3 页）**：先读定理 1.1–1.7 与 §1.4 范围声明，把握主不等式、精确常数与适用边界。
2. **§2 设置与精确格点恒等式（第 6 页）**：熟悉键权、切分与三条恒等式（键和、补丁能量、精确切分恒等式）。
3. **§3 离散等周（第 7 页）**：三投影链式界、优化、投影—出口引理与六边形取等。
4. **§4 切分与位移分解（第 9 页）**：位移重排与最近邻下界（定理 1.3 的证明）。
5. **§5 旋转标架与三出口界（第 10 页）**：$120^{\circ}$ 旋转、方向自适应标架及两个三出口不等式。
6. **§6 全壳层求和（第 11 页）**：三重和、全壳层下界、体相常数下界、有理插值，以及定理 1.1 与 1.2 的证明。
7. **§7 最优尺度下的精确壳层（第 13 页）**：严格证书、原始等式、对偶环消失与傅里叶切分恒等式。
8. **§8 形式化验证（第 14 页）**：模块构成、公理审计、声明普查、独立重建与盲审。
9. **§9–§10 结果边界与结论（§9 始于第 16 页，§10 始于第 17 页）**：已确立内容、未解决问题及与体相理论的关系。
10. **附录 A（第 17 页起）与附录 B（第 18 页起）；参考文献第 18 页起**：有理常数的算术细节，以及定理到 Lean 声明的逐条索引表。

配套源码入口：论文源文件 [`studies/lj2d-surface-energy/paper/main.tex`](paper/main.tex)，Lean 模块位于 [`lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/`](../../lean/Conjectures/LJCrystallization/Stage5SurfaceEnergy/)，审计摘要位于 [`studies/lj2d-surface-energy/evidence/AUDIT_SUMMARY.json`](../../studies/lj2d-surface-energy/evidence/AUDIT_SUMMARY.json)，语句哈希核验脚本位于 [`scripts/check_statement_hashes.py`](../../scripts/check_statement_hashes.py)。
