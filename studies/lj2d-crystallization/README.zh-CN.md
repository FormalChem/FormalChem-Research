# 二维未截断 Lennard–Jones (12,6) 势的零间隙结晶定理：论文深度解读

**一句话核心结论：** 对于二维未截断 Lennard–Jones (12,6) 势，本文给出自由密度下每粒子体能量的精确下界与热力学极限，并证明无条件严格周期全局唯一性（无任何先验间距或距离假设）、无条件有限 $N$ 离壳有序对控制与局部/Palm 结晶，全部主要定理在纯 Lean 4.36.0 内核中端到端验证（33 个模块、1 488 个公开定理），无可信计算基外的数值神谕。

- 英文原题：*Exact Zero-Gap Crystallization for the Two-Dimensional Untruncated Lennard–Jones $(12,6)$ Potential: Periodic Global Uniqueness, Finite-$N$ Local Crystallization, and Zero-Oracle Pure Lean 4 Kernel Verification*
- 论文： [main.pdf](paper/main.pdf)（33 页；LaTeX 源：[main.tex](paper/main.tex)，参考文献：[refs.bib](paper/refs.bib)）
- Lean 4 形式化目录：[`lean/Conjectures/LJCrystallization/Lean/`](../../lean/Conjectures/LJCrystallization/Lean/)

## 1. 背景与长期存在的“高墙”

二维 Lennard–Jones 结晶问题研究的是：在平面中放置大量粒子、不预先固定密度，只允许粒子间按物理势
$$
V_{\mathrm{LJ}}(r)=r^{-12}-2r^{-6}\qquad(r>0)
$$
相互作用时，每粒子能量的热力学极限是多少，以及达到该极限的构型是什么。对三角晶格 $a^{*}A_2$（其中 $A_2=\{m(1,0)+n(\tfrac12,\tfrac{\sqrt3}{2})\}$），只需令 $a$ 为晶格间距即可得到每粒子能量 $e(a)=\tfrac12(Z_{A_2}(12)a^{-12}-2Z_{A_2}(6)a^{-6})$；对其作初等配方可以证明三角晶格在最优间距达到 $e_{\mathrm{tri}}=-Z_{A_2}(6)^2/(2Z_{A_2}(12))$。真正的困难不在于比较晶格，而在于证明**任意非晶格构型都不可能更好**，并进一步说明渐近最优的有限 $N$ 构型必须局部结晶。

一维情形早已由 Gardner–Radin 严格解决；二维与三维则长期停在两类方法之间。几何方法（Radin、Theil、Flatley–Theil 等）需要把平面三角剖分并对每个局部单元做能量比较，再补上压力项以消除体积约束；它对短程、深而窄的吸引势有效，但对标准未截断 $(12,6)$ 势失效——远距离的非最近邻尾项占内聚能约 $11.63\%$，平坦三角形会击败平衡等边三角形。另一类是 Fourier 线性规划方法：Cohn–Elkies、Cohn–Kumar 建立了用 Poisson 求和证明能量下界的框架；Cohn–Kumar–Miller–Radchenko–Viazovska 在 $E_8$ 与 Leech 格上构造了尖锐的“魔术函数”；OpenAI 在单位密度下对完全单调势证明了平面 $A_2$ 定理并给出 Lean 4 形式化。然而 $(12,6)$ 势的 Laplace 权重变号，完全单调性不成立：三角晶格在固定密度下同时最小化 $\sum r^{-12}$ 与 $\sum r^{-6}$，于是最大化吸引项 $-2\sum r^{-6}$，两个单调部分给出的不等式方向相反，不能直接叠加；加上问题取自由密度，没有密度约束把固定密度结果转成下界。这就是长期挡住二维 $(12,6)$ 问题的那道“高墙”。

## 2. 核心结论速览

本文对平面未截断 $(12,6)$ 势同时证明：精确体能量下界、热力学极限、无条件严格周期全局唯一性，以及沿任意渐近最优序列的有限 $N$ 局部与统计结晶。

| 量或结论 | 精确值 / 内容 |
|---|---|
| 三角晶格每粒子能量 | $e_{\mathrm{tri}}=-Z_{A_2}(6)^2/(2Z_{A_2}(12))=-3.382123478611066\ldots$ |
| 最优间距与密度 | $a^{*}=(Z_{A_2}(12)/Z_{A_2}(6))^{1/6}=0.990193636287355\ldots$；$\rho^{*}=1.1776848995095848\ldots$ |
| 一维伴随定理 | $e_{\mathrm{tri}}^{(1)}=-\zeta(6)^2/\zeta(12)=-715/691=-1.0347322720694645441\ldots$ |
| 周期全局唯一性 | 任意周期构型若每粒子能量为 $e_{\mathrm{tri}}$，必为 $a^{*}A_2$ 的欧氏等距像 |
| 有限 $N$ 结晶 | 离壳有序对数 $\#\mathcal B(X_N;R_0,\delta)=O_{R_0,\delta}(N\eta_N)=o(N)$；$1-o(1)$ 粒子的局部邻域严格双射到旋转三角晶格 |
| Lean 4 验证规模 | $33$ 个生产模块，$26\,728$ 行，$1\,488$ 个公开定理，$224$ 个公开数据定义，$10/10$ 精确签名检查 |
| 三维诊断 | $e_{\mathrm{HCP}}=-8.61107118$，$e_{\mathrm{FCC}}=-8.61020023$；有限基 `float64` 线性规划停在 $-9.13157219$，尚差 $0.52050$ |

两个最核心的公式是
$$
\frac{E_{\mathrm{LJ}}(X)}{N}\ge e_{\mathrm{tri}}
=-\frac{Z_{A_2}(6)^2}{2Z_{A_2}(12)},
$$
以及原子证书的精确零间隙恒等式
$$
\widehat f_{\mathrm{LJ}}(0)=0,\qquad -\tfrac12 f_{\mathrm{LJ}}(0)=e_{\mathrm{tri}}.
$$
它们表明下界不是逼近出来的数值，而是由显式函数恒等式精确锁定的。

### 2.1 与 Colbrook (2026) 的逐定理差异

独立的前置预印本 Colbrook（2026 年 10 月 31 日 Zenodo 预印本）已经得到平面 $(12,6)$ 自由密度有限下界与热力学极限，并在其曲率认证中使用了局部严格正性；本文对这些共同结果不主张原创性（核心插值骨架同样继承自 OpenAI 2026）。本文明确主张的原创贡献仅为以下三类：**无条件严格周期全局唯一性**（Theorem 1.4）、**无条件有限 $N$ 结构结晶**（离壳有序对计数 Theorem 1.5、局部严格双射 Theorem 1.6、经验 Palm 收敛 Theorem 1.8：对三角晶格 $O(2)$-不变有界连续柱观测量直接收敛，对一般有界连续柱观测量经 $SO(2)$ 平均后收敛），以及**零外部数值神谕的端到端纯 Lean 4.36.0 内核验证**（33 个模块、1 488 个公开定理，仅依赖 `propext`、`Classical.choice`、`Quot.sound`）。

| 结果或构件 | Colbrook (2026) | 本文 |
|---|---|---|
| 自由密度下界 $E_{\mathrm{LJ}}(X)/N\ge e_{\mathrm{tri}}$ | 已建立 | 已建立（Theorem 1.2） |
| 热力学极限 $\lim_{N\to\infty}E_{\mathrm{LJ}}^{*}(N)/N=e_{\mathrm{tri}}$ | 已建立 | 已建立（Theorem 1.3） |
| 模 36 原子插值骨架与原点标度恒等式 | 使用 | 使用，不主张原创 |
| 原空间松弛的局部严格正性 | 用于曲率认证 | 用于严格离壳正性 |
| 无先验距离/间距假设的周期全局唯一性 | 未声称 | 无条件成立（Theorem 1.4） |
| 有限 $N$ 离壳对控制与局部构型收敛 | 未声称 | 无条件成立（Theorem 1.5–1.6） |
| 经验 Palm 收敛（有界连续柱观测量：$O(2)$-不变直接收敛；一般情形经 $SO(2)$ 平均） | 未声称 | 无条件成立（Theorem 1.8） |
| 证明检查与可信计算基 | 外部区间算术程序 | 零神谕纯 Lean 4.36.0 内核（33 模块、1 488 定理） |

### 2.2 明确的范围边界

- 有限 $N$ 局部与 Palm 结晶结论（Theorem 1.6、1.8）允许宏观多晶粒与 $o(N)$ 边界/晶界缺陷，不声称单个有限 $N$ 基态是全局无缺陷单晶。
- 下列问题仍然开放，本文不予声称：任意非周期无穷零温基态的唯一性；有限 $N$ 基态的全局单晶刚性；尖锐表面能与 Wulff 渐近（独立伴随 Stage 5 论文给出固定三角晶格有限子集的表面能下界，离晶格构型与尖锐 Wulff 渐近仍开放）；正温度相变；以及三维情形。
- 一维定理（Theorem 1.10）是独立伴随结果；$(2m,m)$ 族（Theorem 1.11）仅 $m=6$ 有完整无穷尾证明，$m\in\{4,5,7,8,10\}$ 只是 40 位有效数字有限块观测。

## 3. 证明架构

### 3.1 Laplace 分裂与变号权重

把 $V_{\mathrm{LJ}}$ 写成指数函数的 Laplace 积分，其权重为
$\tilde w(\alpha)=C_{\mathrm{pos}}\alpha^5-C_{\mathrm{neg}}\alpha^2$，
在 $\alpha_0=1.3331574261\ldots$ 处变号。作者在 $\alpha=1$ 处把势分为长程的 $V_{\mathrm{long}}$（代数衰减）和短程的 $V_{\mathrm{short}}$（指数衰减），并利用二维径向 Fourier 变换把 $V_{\mathrm{long}}$ 的对偶轮廓写成 $W_{\mathrm{short}}$。由于权重变号，直接叠加单个高斯原子给出的单调 minorant 会在两侧都失去正性；本文改用**单一原子族、统一阻尼**的方案：有限原子部分用阻尼 $H=27/50$，势垒与尾部用阻尼 $h=17/50$，把原空间与对偶空间的符号问题同时压到同一个屏障函数
$\Pi(s)=\prod_{a\in I}(2\sin\tfrac{\pi}{36}(s-a))^2$ 上，其中 $I$ 是 $q(m,n)=m^2+mn+n^2$ 模 $36$ 的 $15$ 个容许留数。

### 3.2 魔术函数、对偶壳层与零间隙

插值节点取**全部模 $36$ 容许壳层**，而非只取平衡晶格实际占据的壳层；在每个壳层做二阶 Hermite 匹配。于是原空间松弛 $V_{\mathrm{short}}-F_1$ 与对偶空间松弛 $W_{\mathrm{short}}+F_2$ 各自在容许壳层处有二重零点，符号由屏障 $\Pi$ 与显式曲率包络决定。未知系数分成 $20$ 个有限节点自由度与 $\ell^1(\mathcal T;\mathbb R^2)$ 尾部自由度，耦合系统用 Schur–Neumann 压缩求解，压缩因子小于 $1.4\times10^{-6}$，有限数据全部是精确有理数。随后用一维 $L^1$ Poisson 求和与平衡恒等式证明 $\widehat f_{\mathrm{LJ}}(0)=0$ 与 $-\tfrac12 f_{\mathrm{LJ}}(0)=e_{\mathrm{tri}}$，Bochner 恒等式立刻给出普适下界 $E_{\mathrm{LJ}}(X)/N\ge e_{\mathrm{tri}}$。这里 $f_{\mathrm{LJ}}$ 就是二维版本的显式“魔术函数”，它对偶轮廓的壳层间距 $k_1=1/(b a^{*})=1.1661$ 比原晶格第一壳层 $a^{*}=0.9902$ 更远——对偶构型的这种“稀释”正是构造要克服的定量障碍。

### 3.3 从严格离壳余量到周期唯一性与有限 $N$ 结晶

证书的原空间松弛在模 $36$ 容许壳层之外严格为正（该容许壳层集合严格包含真实三角晶格壳层）。周期情形下，对任意周期构型取任意基底的有限盒子并让盒子增大，任意非零差向量在盒内出现次数线性增长；若该差向量落在非容许壳层上，每个粒子都会有正的 $O(1)$ 余量，与能量趋于 $e_{\mathrm{tri}}$ 矛盾。因此所有差向量都落在模 $36$ 容许壳层上。再结合局部能量引理（一个点若至多有三个最近邻则能量严格高于 $e_{\mathrm{tri}}$）、四点引理（四个单位邻点必产生单位等边三角形）、等边刚性引理与真子集严格性，便得到周期唯一性：周期最优构型必为 $a^{*}A_2$ 的欧氏等距像。

有限 $N$ 情形下，严格离壳余量在紧集上给出一致正下界，从而离壳有序对数目满足 $\#\mathcal B(X_N;R_0,\delta)=O_{R_0,\delta}(N\eta_N)=o(N)$。再用两阶段几何清洗、$\delta$ 无关的圆盘堆积、局部二分（无三角形则付 $O(1)$ 能量惩罚；有三角形则紧性“吸附”到三角晶格，缺一个格点则付正的空位罚），最后用固定事件的 Markov 分割证明 $1-o(1)$ 的粒子局部严格双射到旋转三角晶格，并得到经验 Palm 泛函的弱收敛。需要注意，各粒子允许有各自的方向 $Q_i$，因此该结论允许宏观多晶粒与 $o(N)$ 缺陷，并不声称单个有限 $N$ 基态是全局无缺陷单晶。

```mermaid
flowchart TD
    A["LJ(12,6) 势"] --> B["Laplace 积分权重 w(α)=C_pos α^5 - C_neg α^2（变号）"]
    B --> C["在 α=1 分裂为 V_long 与 V_short，取对偶轮廓 W_short"]
    C --> D["取模 36 容许壳层 I，二阶 Hermite 匹配"]
    D --> E["20 维有限节点 + ℓ¹ 尾部：Schur–Neumann 压缩"]
    E --> F["原子证书 (C1)–(C6)：原空间在模 36 容许壳层外 J_R>0，对偶空间 J_H≥0"]
    F --> G["L¹ Poisson 求和与平衡恒等式：f̂_LJ(0)=0，-½ f_LJ(0)=e_tri"]
    G --> H["Bochner 恒等式：E_LJ(X)/N ≥ e_tri"]
    F --> I["严格离壳余量 → 周期全局唯一性"]
    F --> J["离壳有序对计数 + 几何清洗 → 局部与 Palm 结晶"]
```

### 3.4 为什么这套证书能够“零间隙”

许多数值方法只能把下界做到离真值差一个正数间隙；一旦存在间隙，热力学极限究竟是否等于三角晶格能量就仍未确定。本文的关键在于把“接近”变成恒等式：一方面，有限块系数由精确有理数给定，尾部由压缩映射唯一确定；另一方面，原空间与对偶空间的符号由有限个一维区间证书和两个因子化正弦屏障共同覆盖，覆盖区间为 $(0,0.04]$、$14$ 个半胞 $[0.04,14.5]$ 以及无界尾部 $[14.5,23)$、$[23,\infty)$。最紧的安全因子是 $1.5927$（在 $[14.5,23)$ 上），最小半胞安全因子是 $1.658$（在 $[3.5,4]$ 上），原点斜率的核内下界为 $44$，均留有余量。于是最终得到的是严格离壳正性与精确等式，而不是依赖网格采样的数值逼近；这也解释了为什么二维结果能完全在 Lean 4 内核中检查，而不把浮点或外部数值程序放入可信计算基。

## 4. Lean 4 形式化与信任边界

全部主要二维定理（Thm 1.2–1.6、Palm 定理 Thm 1.8，以及一维 Thm 1.10 对应的 `LJ1DExactZeroGap`）都在纯粹 Lean 4.36.0 内核中验证（注：Thm 1.11 仅在 $m=6$ 时归结为 Thm 1.2，其 $m\in\{4,5,7,8,10\}$ 部分为未形式化的有限块数值观测），入口模块包括 `FinalUnconditionalTheorem.lean`、`FinalStage4CrystallizationTheorem.lean` 与 `LJ1DExactZeroGap.lean`。关键声明包括 `lj2d_unconditional_exact_crystallization`、`lj2d_unconditional_periodic_global_uniqueness`、`lj2d_unconditional_strict_certificate`、`lj2d_unconditional_pair_excess_concentration`、`lj2d_unconditional_local_crystallization_nonshell`、`lj2d_unconditional_local_crystallization_collar`、`lj2d_unconditional_palm_o2_invariant` 与 `lj2d_unconditional_palm_so2_averaged`。形式化包括 $160$ 位整数二进制区间引擎、Ewald 分裂、$21$ 维加 $\ell^1$ 尾部压缩、$L^1$ Poisson 求和、核内盒证书和因子化正弦屏障。全部 $1\,488$ 个公开定理只依赖 `propext`、`Classical.choice`、`Quot.sound` 三个标准公理；可信计算基中没有 Python 脚本、浮点例程或外部数值神谕。两个独立的 Python 区间验证器（$55$ 位 / $186$ 比特与 $200$ 比特整数二进制）严格位于可信计算基之外，只作为交叉检查。

边界同样明确：三维情形不在本文定理范围内，只是 `float64` 有限基诊断；$(2m,m)$ 族中只有 $m=6$ 有完整无穷尾证明，$m\in\{4,5,7,8,10\}$ 仅是 $40$ 位有效数字的有限块观测，不声称下界；早期 $47$ 项 Laguerre–Gaussian 基准只作数值参考；有限 $N$ 结论允许多晶粒与 $o(N)$ 缺陷，不声称全局单晶刚性，也不处理正温度相变。任意非周期无穷零温基态的唯一性、有限 $N$ 基态的全局单晶刚性、离晶格尖锐表面能与 Wulff 渐近（伴随 Stage 5 论文仅处理固定三角晶格有限子集的表面能下界）以及正温度情形均保持开放。

## 5. 意义与开放问题

这篇论文把二维未截断 Lennard–Jones 问题的自由密度体能量、周期唯一性与有限 $N$ 统计结晶统一到一个完全形式化的证明体系中，并把“数值上很接近”提升为“内核中精确为零间隙”。主要开放问题包括：三维 $(12,6)$ 势的基态是否为六角密堆积（有限基两点 Fourier 规划仍留下 $0.52050$ 的间隙）；有限 $N$ 精确基态是否具有全局单晶刚性与尖锐 $O(\sqrt N)$ Wulff 表面能渐近；正温度相图与非周期零余量平稳点过程；以及一般 $(p,q)$ 指数对与压缩固定密度最优性。

## 6. 快速导读路线

页码对应重编译后的 33 页 `main.pdf`：

- **§1 Introduction（pp. 2–8）**：问题定义、主定理（Thm 1.2–1.6、1.8、1.10，pp. 5–7；Remark 1.11 在 p. 8）、与 Colbrook 及既有工作的逐定理差异（讨论见 pp. 3–4，Table 1 在 p. 5）。
- **§2 Two mechanisms that fail（pp. 8–10）**：局部 Delaunay 方法的平坦三角形反例（Table 2，p. 9）、三维诊断、直接高斯叠加失败。
- **§3 The Laplace-split modulo-36 atomic certificate（pp. 10–18；Figure 1 在 p. 18，Figure 2 浮至 p. 19）**：§3.1 归一化、Laplace 分裂与对偶轮廓；§3.2 插值问题；§3.3 有限原子系统及其解；§3.4 压缩与原子证书（含 Theorem 3.7）；§3.5 $(0,\infty)$ 上的符号认证；§3.6 精确零间隙与普适下界证明。
- **§4 Unconditional strict periodic uniqueness and finite-cluster attainment（pp. 18–22）**：周期零余量、局部能量、刚性、严格性、有限簇可达性、能量景观表。
- **§5 Finite-$N$ statistical, local configuration, and empirical Palm crystallization（pp. 22–27）**：离壳底、几何清洗、Case A/B 二分、Markov 分割与 Palm 收敛。
- **§6 Exact closed-form crystallization in one dimension and the $(2m,m)$ family（pp. 27–28）**：一维精确零间隙定理与 $(2m,m)$ 族观测。
- **§7 Pure-kernel formal verification in Lean 4 and independent cross-checks（pp. 28–30）**：$33$ 个模块表（Table 8，p. 30），Lean 验证组件、外部区间交叉检查与可信计算基边界。
- **§8 Conclusion, open problems, and acknowledgements（pp. 30–32）**：结果总结、四个开放问题、AI 辅助方法说明。
- **Appendix A Auxiliary analytic lemmas（pp. 32–33）**：正弦因子对数凹性、原点斜率转移与符号认证并集引理。

关键文件：论文源 [`main.tex`](paper/main.tex)，构建产物 [`main.pdf`](paper/main.pdf)，四张图在 [`figures/`](paper/figures/)，核内验证模块在 [`lean/Conjectures/LJCrystallization/Lean/`](../../lean/Conjectures/LJCrystallization/Lean/)，审计脚本在 [`studies/lj2d-crystallization/evidence/scripts/verify_all.sh`](../../studies/lj2d-crystallization/evidence/scripts/verify_all.sh)。
