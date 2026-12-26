# 当「下界」失效：物理自旋 $q=2$ 下 Müller 泛函的条件性显式反例

**一句话核心结论**：考虑物理自旋 $q=2$、单核点电荷的连续谱氖（Neon）闭壳原子（$N=10$）。**假定**论文列出的 Region I–II $Z^0$ 阶 Sturmian 区间端点成立，则对一切整数 $Z\ge 933\,035\,176\,847$，Müller 泛函的能量严格高于真实基态能量，至少高出 $0.00648425391896808\ldots$ Hartree，即 Müller 下界猜想在物理自旋情形下不成立。这些端点来自未随仓分发的外部区间计算；18 步连续算子链的证明则在正文中完整给出。

**伴随结果**：修正 Hartree–Fock（CHF）泛函在连续谱中既非上界也非下界。对两电子单核 He 类原子（$N=2$，$M_{\mathrm{nuc}}=1$），幂泛函族的临界指数为 $\alpha_c=1/2$，且该阈值是尖锐的。这与 $N=10$ 时 $\alpha=1/2$（即 Müller 泛函）违反下界并不矛盾。

**Lean 4 层面**：主定理是从显式连续谱接口假设与有理端点假设出发、经内核核验的蕴含定理。非空性见证是退化模型，只说明接口没有逻辑矛盾，并非物理原子的构造（见论文第 7 节）。

**英文原题**：*A conditional single-nucleus counterexample to the Müller lower-bound conjecture at physical spin $q=2$, two-sided continuum failure of CHF, and the sharp He-like exponent $\alpha_c=1/2$*

**论文与代码**：
- 完整论文：[main.pdf](paper/main.pdf)（33 页，含全部定理、常数与信任边界说明）
- Lean 4 形式化目录：[`lean/FormalChemResearch/MullerQ2Atomic/`](../../lean/FormalChemResearch/MullerQ2Atomic/)
- **工具链与上游库：** Lean 4.36.0 · Mathlib v4.36.0 · `chemlib@v0.29.0` · `FormalChem@v0.6.3`

---

## 一、背景与「高墙」

约化密度矩阵泛函理论（RDMFT）试图用一体密度矩阵 $\gamma$ 代替多体波函数。Müller 于 1984 年提出的泛函

$$
E_{\mathrm M}[\gamma]=\operatorname{Tr}(h\gamma)+\tfrac12 D[\rho_\gamma]-\tfrac12 X\!\left(\gamma^{1/2}\right)
$$

以 $\gamma$ 的平方根作为「交换型」输入，用一个一体量吸收部分电子关联。由于在 $[0,1]$ 上 $\sqrt{n_i n_j}\ge n_i n_j$，它恰好在幂等（Slater 行列式）密度矩阵上回到 Hartree–Fock，而在分数占据时给出更低的能量。问题在于方向：Frank–Lieb–Seiringer–Siedentop（2007，第 V 节）依据数值证据提出、并对 $N>2$ 保持开放的猜想是

$$
E_{\mathrm M}(N,V)\le E_0(N,V)
$$

对任意外势 $V$ 中的 $N$ 费米子系统成立，即最小化 $E_{\mathrm M}$ 永远不会高估真实基态能量。若成立，RDMFT 便能提供一个经过认证的「从下方逼近」的变分下界。两电子情形由 Frank–Lieb–Seiringer–Siedentop（2007）确立；均匀电子气的高密度极限也给出有利于下界的系数比较。然而真正物理的情形——自旋 $q=2$、单个原子核（$M_{\mathrm{nuc}}=1$）、局域原子 Coulomb 势——一直是悬而未决的高墙。

与此同时，CHF 泛函通过额外项 $-\tfrac12 X\big(\gamma^{1/2}(1-\gamma)^{1/2}\big)$ 试图修补幂等极限，人们自然希望它继承变分序关系；但在 $q=2$ 时，它被证明在上下两个方向同时失败。对更一般的幂泛函 $E_{\mathrm P}[\gamma]=\operatorname{Tr}(h\gamma)+\tfrac12 D-\tfrac12 X(\gamma^\alpha)$，$\alpha=1/2$ 是否就是「安全」与「失效」之间的尖锐边界，也是本文回答的问题。

---

## 二、核心结论速览

| 结果 | 精确内容 | 常数或阈值 |
|---|---|---|
| 主定理：氖闭壳反例（条件于 Region I–II 外部区间端点） | $E_{\mathrm M}(10,Z)-E_0(10,Z)>0$ | 对一切整数 $Z\ge Z_0=933\,035\,176\,847$，差 $\ge 0.00648425391896808\ldots$ Ha |
| 氖的 $Z^0$ 阶间距 | $\ell_0-u_0$（$\ell_0$ 为 $E_{\mathrm M}$ 下界偏移，$u_0$ 为 $E_0$ 上界偏移） | $\ell_0=-15.893017416442783\ldots$，$u_0=-15.905985924280719\ldots$，间距 $\ge 0.01296850783793617$ Ha |
| 算子链常数 | 氖主定理的两侧包络 | $c_{\mathrm M}=6\,050\,000\,000$，$c_{\mathrm{exact}}=37\,002$，$Z_{\min}=10^6$ |
| CHF：双侧失效 | $\mathrm{H}_2^+$ 对 $R\ge19$ 有 $E_{\mathrm{CHF}}<E_0$；He 类原子则 $E_{\mathrm{CHF}}>E_0$ | $R=20$ 时差 $\ge\frac{131708237}{7884868320}=0.01670392\ldots$ Ha；He 类对 $Z\ge57\,397$ 差 $\ge\frac{392}{43046721}\approx9.106\times10^{-6}$ Ha |
| 幂泛函尖锐阈值（仅限两电子单核 He 类，$N=2$） | $\alpha_c=1/2$：任何 $\alpha\in(\tfrac12,1]$ 都在大 $Z$ 失效，$\alpha=\tfrac12$ 由 FLSS（2007）保证成立 | $Z_0(3/4)=298\,243$，$Z_0(2/3)=1\,561\,785\,796$，$Z_0(3/5)=48\,010\,279\,012\,118\,003$，$Z_0(1)=57\,397$ |

主定理的显式有理下界为

$$
E_{\mathrm M}(10,Z)-E_0(10,Z)\ge
\frac{16210634797420223845659242421051492128862955704803961}{2500000000000000000000000000000000000000000000000000000}
=0.0064842539\ldots\ \mathrm{Ha}.
$$

对幂泛函，定理给出统一形式

$$
E_{\mathrm P}(2,Z;\alpha)\ge E_{\mathrm{HF}}(2,Z)-C Z^{-p},\qquad
p=\frac{2\alpha-1}{1-\alpha},\quad
C=5(1-\alpha)(80\alpha)^{\alpha/(1-\alpha)}.
$$

直观上：$p>0$ 当且仅当 $\alpha>1/2$，且 $p$ 在 $\alpha\uparrow1$ 时发散；而在 $\alpha=1/2$ 处上述幂律退化，下界恰好由两电子原子的 FLSS 定理成立。因此对两电子单核 He 类原子（$N=2$），$1/2$ 不只是「方法的上限」，而是该泛函族真正的临界指数；这与 $N=10$ 时 $\alpha=1/2$ 违反下界并不矛盾。

---

## 三、证明的灵魂

### 1. 壳层多重度错位：通道数是 $K(2K-1)$，而 Müller 响应只有 $K$

考虑一个 $K$ 重简并的空间轨道壳层（自旋 $q=2$，共 $2K$ 个自旋轨道）。在单极近似下，闭壳二阶双激发（MP2 型）能量正比于壳内不同两电子通道数 $K(2K-1)$；而 Müller 泛函通过平方根展开得到的是每个轨道一个二次势阱，其最优响应只随 $K$ 线性增长。于是两者之差恰为

$$
\mathrm{M}^{\mathrm{mono,opt}}_K-\mathrm{mp2}^{\mathrm{mono}}_K
=\frac{K(K-1)F_0^2}{\Delta},
\qquad
\frac{\mathrm{mp2}^{\mathrm{mono}}_K}{\mathrm{M}^{\mathrm{mono,opt}}_K}=2K-1.
$$

这个恒等式解释了为什么氦（$K=1$）总安全：两类计数完全相等，领头差为零；而对氖的 $2p$ 壳（$K=3$）则出现 $2K-1=5$ 倍的通道缺口。可以把关联想成「人与人之间所有配对」：闭壳里有 $K(2K-1)$ 对需要照顾，而 Müller 泛函只给每个轨道配了一把「单人椅」，人一多，漏掉的配对就按 $K(K-1)$ 增长。需要强调，这一步只是诊断性解释；主定理的常数由独立的算子链与明确列出的外部区间端点给出，不依赖单极近似。

### 2. 零求积的 Sturmian 区间计算（外部数值输入）

$Z^0$ 阶间距 $\ell_0-u_0=0.01296850783793617\ldots$ Ha 是证明的心脏。它不用任何数值求积：作者采用 Sturmian 基，使 $1/r$、$r$、$r^2$ 的矩阵元成为指标的有理函数，因此 Galerkin 矩阵元全部精确有理；平方根则用整数平方根给出的有理区间夹逼。计算以 105 位十进制定向区间算术进行，并把角动量通道分为三段。需要说明：生成器 `sturmian.py` 与证书文件 `sturmian_o1_certified.json` 未随本仓分发，Region I–II 的端点在 Lean 中是字面有理数，在主定理中作为明确列出的条件性数值假设，本仓无法独立重算。

- 区域 I（$l=0,\dots,14$）：每通道在 16 维 Sturmian Galerkin 空间中求解。Galerkin 限制只给出 $\langle K_Q,L^{-1}K_Q\rangle$ 的下界，因此对带负号的 Müller 偏移量，必须再加上非 Galerkin 预解式后验残差项才成为严格下界（正文以引理形式给出该残差界及其证明）；例如 Ne 的 $l=0$ 通道残差平方被夹在 $[1.8109465\ldots,1.8109466\ldots]\times10^{-6}$。
- 区域 II（$l=15,\dots,100$）：86 个通道用精确有理 Hardy 和逐项夹逼。
- 区域 III（$l>100$）：用离心比较与精确矩界得到解析尾界
$$
R_{>100}\le\frac{10201}{224450000}=4.5448875028\ldots\times10^{-5}\ \mathrm{Ha},
$$
仅占未减半间距的 $0.35\%$。

同一外部计算还报告了一个代码一致性检查（不是主定理的输入）：把同一套机器用于氦（$K=1$），返回 $\ell_0^{\mathrm{He}}-u_0^{\mathrm{He}}=0$，误差不超过 $10^{-55}$ Ha；对氖报出 $+0.01297$ 的代码，对氦必须报出零，正好对应 Proposition 3.1 在 $K=1$ 处的消失。

### 3. 18 步连续算子链与阈值 $Z_0$

区间端点只处理 $Z^0$ 阶；真正的定理还需要把 $Z^{-1}$ 阶误差压住。正文第 4.3 节给出 18 步连续算子不等式：核心投影 $P$ 取五个轨道 $\{1s,2s,2p_x,2p_y,2p_z\}$，并以缺陷量 $\delta$ 局部化：

$$
QDQ\ge\tfrac{5}{72}Q,\quad D\ge\tfrac14 T-\tfrac78,\quad 2\delta\le t(1044\sqrt{\delta}+192\delta),
\quad \delta\le1100^2 t^2.
$$

随后通过 Ky Fan 谱阈值截断 $R=\mathbf 1_{(1/2,1]}(\gamma)$、交换单调性，以及虚、实两块的「平方完成」把不定项推到 $O(t^2)$；合并常数得

$$
c_{\mathrm M}=5000\cdot 1100^2=6\,050\,000\,000,\qquad c_{\mathrm{exact}}=37\,002,
$$

再由 $Z_0$ 处的最小整数条件得到 $Z_0=933\,035\,176\,847$。为什么阈值这么大？因为 $Z^0$ 效应只有 $0.013$ Ha，而 $Z^{-1}$ 误差系数是 $6.05\times10^9$；要让误差小于半个间距 $0.0064843$ Ha，$Z$ 必须达到 $10^{11}$ 量级。这是定位论证的常数造成的，并非物理效应本身。正文也坦诚说明，优化这一策略至多只能把阈值降到 $10^9$–$10^{10}$。

### 4. CHF 与幂泛函的两条独立构造

CHF 的向下失效用 $\mathrm{H}_2^+$ 的分数占据集合密度矩阵：两个自旋相反的 $1s_L,1s_R$ 各占 $1/2$，在二维子空间上 $\gamma=1/2$，从而 $\sqrt{\gamma(1-\gamma)}=\gamma$，修正项与交换项重合；试验能量是显式有理数，再配合 IMS 局域化给出的 $E_0$ 下界，得到全连续谱上的严格反例（$R\ge19$）。反方向则对 He 类原子用自然轨道舍入论证，得到 $Z\ge256$ 时 $E_{\mathrm{CHF}}=E_{\mathrm{HF}}$ 以及 $Z\ge57\,397$ 时 $E_{\mathrm{CHF}}-E_0\ge 392/43046721$。两者合起来说明 CHF 与 $E_0$ 在一般意义下不可比较。

幂泛函的证明与主链同构：先用 Ky Fan 舍入把任意候选拉回 $1s$ 行列式附近，对尾部缺陷 $\varepsilon$ 做 Young 优化，得到 $E_{\mathrm P}\ge E_{\mathrm{HF}}-C Z^{-p}$；再用两个行列式（$1s^2$ 与 $2p_z^2$）的变分上界给出 $E_0\le E_{\mathrm{HF}}-g$，其中 $d=112/6561$、$g=d^2/24=1568/129140163$。合并两类界即可解出表中的四个阈值。

```mermaid
flowchart TD
    A["Sturmian 区间端点 (外部计算, 105 位, 零求积, 未随仓分发)"] --> B["Z^0 阶偏移: ell_0 与 u_0"]
    C["18 步连续算子链 (核心投影, Ky Fan, 平方完成)"] --> D["c_M = 6,050,000,000; c_exact = 37,002"]
    B --> E["阈值引理: Z_0 = 933,035,176,847"]
    D --> E
    E --> F["主定理: E_M(10,Z) - E_0(10,Z) > 0"]
    G["H_2^+ 集合 1-RDM + IMS 下界"] --> H["CHF 向下失效 (R >= 19)"]
    I["He 类舍入论证 + 两行列式上界"] --> J["CHF 向上失效 (Z >= 57,397)"]
    K["Ky Fan 舍入 + Young 优化 + g = d^2/24"] --> L["He 类 N=2 幂泛函尖锐阈值 alpha_c = 1/2"]
    F --> M["信任边界: 连续算子链由正文证明, Z^0 端点为外部条件输入, 有限维不等式层经 Lean 内核核验"]
    H --> M
    J --> M
    L --> M
```

---

## 四、Lean 4 形式化与信任边界

论文对形式化的定位非常克制，明确指出**连续算子链证明在正文中完成，Lean 内核核验的是有限维不等式层与代数/阈值组装**：

- v4 根库 `lean/FormalChemResearch/MullerQ2Atomic/` 共 13 个模块（含 `Audit.lean`）、1,214 行、68 条定理声明；`Audit.lean` 对 66 条声明执行 `#print axioms`，全部仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`。模块分工：`Shell.lean`（6 条，机制恒等式与 Slater–Condon 表）、`Angular.lean`（2 条，角向尾和）、`Hydrogen.lean`（10 条，IMS 与 CHF 反例组装）、`Helium.lean`（10 条，舍入、相干参考与 He 类阈值）、`Young.lean`（4 条，Young 极小与常数）、`Thresholds.lean`（6 条，四个整数阈值）、`Endpoints.lean`（5 条，字面 Sturmian 端点与接口记录）、`Localization.lean`（4 条，缺陷、范数与预局域化）、`Reduction.lean`（8 条，18 步链装配与主反例）、`Main.lean`（3 条，主定理与有理间隙）、`Orbitals.lean`（8 条，自旋与变分接口）、`Witness.lean`（2 条，退化非空性见证）、`Audit.lean`（0 条，66 条公理审计）。
- 完整文本搜索无 `sorry`、`admit`、`axiom`、`native_decide` 等；`lake build FormalChemResearch.MullerQ2Atomic.Main FormalChemResearch.MullerQ2Atomic.Audit` 与 `python3 -B scripts/verify.py muller-q2-atomic --in-tree-only` 以退出码 0 审核全部 66 条审计声明。
- 连续 PDE/算子输入——平移 Hardy 不等式、Ky Fan 原理、Müller 凸性、自然轨道对 Coulomb 正性、球平均——以显式接口假设的形式出现，由正文的解析证明承载；Region I–II 的 $Z^0$ 数值端点来自未随仓分发的外部 105 位区间计算，在 Lean 中是字面有理数，作为显式条件性假设列出，本仓无法独立重算；FLSS 的 Proposition 12（$\alpha=1/2$ 端点）是外部 Tier C 文献输入，未在 Lean 中重证。
- 数值回放（277 个密度矩阵 × 79 条可数值检验的不等式，0 违例）被明确标为 Tier C 的合理性检查，**不是**连续谱证明。探索性有限基计算（1,182 个几何、250 次基组丰富，$N\le6$ 下未发现正间隙）被隔离为 Tier D，不参与任何定理的真值。

这种分层是本文最值得推广的写法之一：每一条结论都标明它依赖的层级，即 Lean 内核核验的蕴含、正文的解析证明，以及明确列出、未随仓分发的外部数值假设。

---

## 五、意义、局限与开放问题

1. **意义**：在所列 $Z^0$ 端点假设下，Müller 泛函在物理自旋 $q=2$、单核原子势中不再是从下方的变分界；任何基于它的 RDMFT 误差条都不能单侧给出。壳层多重度机制还给出清晰的判据：闭壳简并度 $K\ge2$ 才是危险来源，这解释了为何氦长期「幸免」，而氖失效；更重的闭壳原子尚未证明。
2. **阈值的诚实定位**：$Z_0\sim 10^{11}$ 是由刻意保守的定位常数与 $Z^{-1}$ 误差传播造成的证明产物，并不表示真实原子在如此大的 $Z$ 才失效。正文明确说明：$Z=300,1000,3000$ 的有限基诊断已见正间距且逐步增大，均低于条件性分离下界 $0.0129685$（端点假设下 $Z^0$ 系数的下界，不是已认证的渐近极限），这些有限 $Z$ 值也不在定理覆盖范围内。换言之，有限基诊断给出的是「趋势」与「机制的可见性」，而严格定理给出的是「符号的确定性」；两者在证据层级上被清楚分开，既不相互冒充，也不彼此否定。
3. **开放问题**：能否把阈值降到化学意义的 $Z\le100$？能否对任意闭壳层（$np,nd$ 等）给出同一机制下的认证？能否刻画「$E_{\mathrm M}$ 为下界当且仅当所有壳层多重度为一时」的充分必要条件？何种修正既恢复下界又保留 $K(2K-1)$ 通道计数？以及，能否在 Lean 中建立 Schrödinger 算子理论库，把连续接口也纳入形式化？

---

## 六、快速导读路线

- **第 1 节（Introduction）**：先读 1.4 节「Results」，用一页掌握三条主结论与全部关键常数；再看 1.3 节了解与 Yang（2026）预印本（三电子、有限多个单位电荷原子核）的区别。
- **第 2 节（Setting）**：留意 $d=112/6561$ 与 $F^0=59/243$ 这两个极易混淆的 Coulomb 积分；正文用 Remark 2.5 说明为何必须使用前者。
- **第 3 节（Mechanism）**：Proposition 3.1 的两式、比值 $2K-1$ 与 $K=1$ 消失是理解全篇的钥匙。
- **第 4 节（Main theorem）**：Theorem 4.1 看结论及其条件；4.2 节看四个 $Z^0$ 偏移量的二次型定义、分波约化、Region I–III 界引理、外部数值假设清单与 Table 1；4.3 节 18 步链每一步都给出完整证明与常数推导；4.4 节给出阈值引理与各常数紧松分析；4.5 节是形式化主定理陈述与非空性披露。
- **第 5 节（CHF）与第 6 节（Power）**：分别读 Theorem 5.1/5.3（及 Table 2 的 $\mathrm{H}_2^+$ 构造）与 Theorem 6.1、Table 3，再看第 6.2 节的分步证明。
- **第 7 节（Verification）**：Table 4、Table 5 与 Table 6 是验证与信任边界总览，务必读 7.6 节的三条边界说明。
- **第 8 节（Exploratory）**：只作为机制与阈值大小由来的说明；所有数字均为 Tier D。
- **第 9–10 节**：范围、开放问题、AI 使用披露与数据/代码可用性。
- **关键文件**：Lean 源码位于 [`lean/FormalChemResearch/MullerQ2Atomic/`](../../lean/FormalChemResearch/MullerQ2Atomic/)；仓库级校验可运行 `lake build FormalChemResearch.MullerQ2Atomic.Main FormalChemResearch.MullerQ2Atomic.Audit`、`python3 -B scripts/verify.py muller-q2-atomic --in-tree-only` 与 `python3 -B scripts/check_repo.py`。
