# 把铍的束缚电子数从 8 收紧到 6：$N$-一致常数屏蔽证明与 Lean 4 内核验证

**一句话结论：** 对任意 $N\ge 7$，铍核（$Z=4$）的 $N$ 电子库仑哈密顿量满足 $E(N,4)=E(N-1,4)$，且在阈值 $E(N-1,4)$ 及以下不存在非零 $L^2$ 本征函数，从而 $N_c(4)\le 6$；证明的核心是一条对所有 $N\ge7$ 同时成立的常数屏蔽估计，以及 $N=7$ 处恰好为 $+49/200\ \text{Ha}=+0.245\ \text{Ha}$ 的占据余量。

- **英文原题：** *An Improved Rigorous Ionization Bound for Beryllium ($N_c(4)\le 6$) via a Zero-Box Constant-Screen Proof and Machine-Checked Certificates in Lean 4*
- **论文 PDF：** [main.pdf](paper/main.pdf)（24 页；源文件 [main.tex](paper/main.tex)）
- **Lean 4 形式化目录：** [`lean/FormalChemResearch/BeIonization/`](../../lean/FormalChemResearch/BeIonization/)
- **工具链与上游库：** Lean 4.36.0 · Mathlib v4.36.0 · `chemlib@v0.29.0` · `FormalChem@v0.6.3`
- **证书数据：** [`studies/be-ionization/evidence/cert/`](../../studies/be-ionization/evidence/cert/)

## 一、背景：一道悬了四十年的“原子最多能带几个电子”

在非相对论、无穷重原子核、电子自旋 $\tfrac12$ 的库仑模型中，记 $H_{N,Z}$ 为 $N$ 个电子在电荷 $Z$ 的原子核场中的哈密顿量，$E(N,Z)=\inf\sigma(H_{N,Z})$，并定义最大束缚电子数

$$N_c(Z)=\sup\{N\ge 1:\ E(N,Z)<E(N-1,Z)\}.$$

由 Hunziker–van Winter–Zhislin（HVZ）定理，$\sigma_{\mathrm{ess}}(H_{N,Z})=[E(N-1,Z),\infty)$，因此 $E(N,Z)<E(N-1,Z)$ 恰好意味着第 $N$ 个电子真正被束缚在离散谱中。这个问题被称为“电离问题”：一个电荷为 $Z$ 的核最多能稳定束缚多少个电子？

1984 年 Lieb 用线性权重 $|x_i|$ 与三角不等式证明了 $N_c(Z)<2Z+1$，于是对铍 $Z=4$ 得到 $N_c(4)\le 8$。此后关于 $Z$ 的渐近界不断改进——Nam 的 $N_c(Z)<1.22Z+3Z^{1/3}$、Benguria–González-Brantes 对 $Z\ge 12$ 的玻色型界 $N<1.4811Z+3.1516Z^{1/3}$ 等——但这些界在 $Z=4$ 处要么比 Lieb 的 $2Z+1$ 更弱，要么不适用。另一方面，$N_c(1)=2$、$N_c(2)=2$、$N_c(3)=4$ 都已严格确定，唯独铍的 $N_c(4)$ 自 1984 年以来一直停留在“$\le 8$”。难点在于：$Z=4$ 是轻核，渐近方法失效；而传统的二次权重方法若要覆盖所有构型，往往需要相空间盒子树或有序半径矩，常数的精细匹配十分困难。

本文把 $N_c(4)$ 从 $\le 8$ 直接收紧到 $\le 6$，一次性排除了 $\mathrm{Be}^{3-}$、$\mathrm{Be}^{4-}$ 及所有更高价阴离子——而且是在最强意义下：不仅能量不降低，阈值处连 $L^2$ 束缚态或阈值态都不存在。

需要强调，$N_c(4)\le 6$ 本身只说明不存在严格低于阈值的第 7 个电子，而论文证明的是更强的“无阈值本征函数”结论：即使能量恰好等于 $E(N-1,4)$，也不存在 $L^2$ 本征函数。这一区别在阈值束缚问题中很关键，因为阈值处可能出现零能共振或临界态；把阈值态一并排除，才能说 $\mathrm{Be}^{3-}$ 及更高阴离子“完全不存在”。

## 二、核心结论速览

| 工作 | 对 $Z=4$ 的界 | 方法 |
|---|---|---|
| Lieb 1984 | $N_c(4)\le 8$ | 线性权重 $\lvert x_i\rvert$，三角不等式 |
| Nam 2012 | $N_c(4)\le 9$（弱于 Lieb） | 二次权重 $\lvert x_i\rvert^2$，Lieb–Thirring |
| Benguria–González-Brantes 2025 | 在 $Z=4$ 不适用（仅 $Z\ge12$，玻色型） | 库仑不确定性 |
| Shelley–Yang–Tartakovsky 2026 | 解决 $N_c(2)=2$、$N_c(3)=4$；未涉及 $Z=4$ | 权重 $r^2+2$、有序半径矩、盒子树 |
| **本文** | $\mathbf{N_c(4)\le 6}$ | 常数屏蔽 $g=4/7$、$\beta=1/2$、零盒子、零矩、四份 Riccati 证书 |

主定理（论文 Theorem 1.1）断言：对所有整数 $N\ge 7$，

$$E(N,4)=E(N-1,4),$$

且 $H_{N,4}$ 在能量 $\lambda\le E(N-1,4)$ 处没有非零 $L^2$ 本征函数；于是 $N_c(4)\le 6$，并进一步有平台关系 $E(N,4)=E(6,4)$（$N\ge 6$）。等价地说，$\mathrm{Be}^{3-}$、$\mathrm{Be}^{4-},\dots$ 既没有束缚态，也没有阈值态。

支撑主定理的是四个参数与一条占据余量公式：

$$\beta=\frac12,\quad g=\frac47,\quad U_0=-\frac{289}{20}=-14.45,\quad \tau_0=-\frac{102}{25},\quad \tau_1=-\frac{81}{100},\quad \tau_2=-\frac25,\quad \varepsilon=\frac{49}{200}.$$

在复合判据（Theorem 1.2 / Theorem 3.7）中，余量为

$$2\tau_0+2\tau_1+(N-4)\tau_2+Ng-\frac12 U_0
=-\frac{191}{200}+\frac{6}{35}N
\;\ge\;\frac{49}{200}\qquad(N\ge 7).$$

它在 $N=7$ 取等号，等于 $+49/200\ \text{Ha}=+0.245\ \text{Ha}$；斜率 $\tau_2+g=6/35>0$，因此 $N=7$ 是最紧的情形，之后余量随 $N$ 线性增长。

## 三、证明的灵魂：四个支柱与 $N$-一致常数屏蔽

可以把整个证明理解为：先用一个精确可算的“中性铍能量上界”确定阈值，再构造一个对所有 $N\ge7$ 通用的“常数排斥预算”$g$，最后用一维 Riccati 上解把径向负指数钉住，并用费米子的 Pauli/Ky Fan 计数把指标转化为占据下界。物理上，二次权重 $r^2+\tfrac12$ 像在远处加了一道柔性的“约束墙”，而常数屏蔽 $g$ 像给每个电子预留一份固定的排斥能预算；与早期的盒子树/有序半径矩方案相比，这里把几何覆盖换成了对单位正方形上二元多项式的精确证书。

1. **中性铍试探函数（第 4 节，Pillar P1）。** 取闭壳层单行列式 $1s^22s^2$，其中 $\phi_{1s}(r)=e^{-4r}$，$\phi_{2s}(r)=re^{-r}-\frac{1536}{625}e^{-4r}$；常数 $c=1536/625$ 使两个轨道在径向 $L^2$ 内积下正交。由 Rayleigh–Ritz 原理与精确 Slater–Condon 公式，得到有理上界
   $$E_{\text{trial}}(4,1)=-\frac{5340487529285657357740361}{369386059221814466028288}
   \approx -14.4577397981\ \text{Ha}<-\frac{289}{20}\ \text{Ha},$$
   与 $-289/20$ 的差约为 $0.00774\ \text{Ha}$，由此对所有 $N\ge5$ 给出 $U_0=-289/20$。

2. **$N$-一致常数屏蔽（第 5 节，Pillar P2）。** 把两体项化为 $v=4r_ir_j/(r_i+r_j)^2\in[0,1]$、$w=(1+\langle\hat x_i,\hat x_j\rangle)/2\in[0,1]$，构造显式三角多项式 $m(v,w)$，把两两不等式等价地写成二元多项式 $Q(v,w)\ge0$。$Q$ 由 11 个叶子的二元 Bernstein 证书在 $[0,1]^2$ 上验证（全部 Bernstein 系数非负）；再结合四个对角元为 $2r_i$ 的 Legendre–Laplace 半正定核，得到齐次下界 $\sum_{i<j}\frac{r_i^2+r_j^2}{d_{ij}}\ge\frac{791N-1427}{1000}R$，以及切线估计 $\sum_{i<j}1/d_{ij}\ge N^2(N-1)/(4R)$。AM–GM 给出对一切 $N\ge7$ 的常数屏蔽
   $$\sum_{1\le i<j\le N}\frac{r_i^2+r_j^2+\tfrac12}{d_{ij}}-4R\ge\frac{4N}{7}.$$
   其中 $\delta_N=(791N-5427)/1000$，$\delta_7=11/100>0$，而 $\delta_6=-681/1000<0$——这正是方法停在 $N=6$ 的算术原因。

3. **四份一维 Riccati 上解证书（第 6 节，Pillar P3）。** 在临界指数 $\tau=-3/8$ 以下取三个阈值 $\tau_0,\tau_1,\tau_2$，把约化径向多项式 $R_{\mathrm{seg}}$ 在每个结点区间上用深度 0 的 Bernstein 系数非负性检验；四份证书 `certS0`、`certS1`、`certS2`、`certP0` 共含 $29+73+55+3=160$ 个有理区间，分别钉住 $\operatorname{NegIndex}(q_{0,\tau_0})=0$、$\operatorname{NegIndex}(q_{0,\tau_1})\le1$、$\operatorname{NegIndex}(q_{0,\tau_2})\le2$ 和 $\operatorname{NegIndex}(q_{1,\tau_2})=0$，再由离心单调性推出所有 $\ell\ge1$ 的消失。Riccati 上解可以直观地看成预先给定一条“势垒曲线”，配方后保证径向算子负谱的维数受切口数限制。

4. **Pauli/Ky Fan 占据计数与复合移除（第 3 节）。** 加权恒等式在截断下给出 $M_{\beta,U}[u_R]$ 的极限上界；Liouville 代换 $\psi=\sqrt a\,\varphi$ 把一维径向指标与三维算子 $h_0$ 联系起来；Pauli 原理以 Ky Fan 迹界的形式把三个阈值转换为对所有费米子 $u$ 成立的
   $$\sum_{i=1}^N\langle u,(h_0+g)_iu\rangle\ge\bigl(2\tau_0+2\tau_1+(N-4)\tau_2+Ng\bigr)\|u\|^2.$$
   在占据模式 $(2,2,N-4)$ 下，前两个能级各被自旋双重占据两次，其余 $N-4$ 个电子每个至少贡献 $\tau_2+g$，正好拼出 Hypothesis (d) 的余量。

加权移除恒等式的直觉是：把物理库仑吸引 $-4/r_i$ 通过截断测试函数与分部积分“搬运”为线性权重 $-4r_i$，再用 $r^2+\tfrac12$ 的二次权重把剩余项化为可控的一体形式；Liouville 代换 $\psi=\sqrt a\,\varphi$ 则把带权形式精确化为普通一维 Schrödinger 形式，使径向负指数可以用一维 Riccati 上解逐段认证。整个过程只在截断误差上取 $R\to\infty$，从不把极限取进二次权重能量内部，这是论证合法性的技术关键。

```mermaid
flowchart TD
    A["中性铍 1s²2s² 试探函数 (第4节)"] --> D["Hypothesis (a): E(N−1,4) ≤ −289/20"]
    B["11叶 Bernstein 证书 + Legendre–Laplace 核 (第5节)"] --> E["Hypothesis (b): 常数屏蔽 g=4/7, N≥7"]
    C["四份 Riccati 证书, 160 个深度0区间 (第6节)"] --> F["Hypothesis (c): 径向负指数界"]
    D --> G["复合移除—占据判据 Theorem 3.7 (第3节)"]
    E --> G
    F --> G
    G --> H["Theorem 1.1: Nc(4) ≤ 6, E(N,4)=E(N−1,4), N≥7"]
    I["Lean 4 内核 + 五字段谱接口 (第8节)"] -. "有限维部件机器核验" .-> H
```

## 四、Lean 4 形式化与信任边界

v4 根库 `lean/FormalChemResearch/BeIonization/` 共 11 个模块（含 `Audit.lean`）、1,999 行、114 条定理声明（64 条公开、50 条私有），`Audit.lean` 对 39 条声明执行 `#print axioms`，全部仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`，且无 `sorry`/`admit`/`axiom`/`native_decide`。审计分布为：`Certificate/Bernstein` 6 条、`Model/Trial` 4 条、`Reduction/Screen` 4 条、`Reduction/Radial` 1 条、`Certificate/RiccatiData` 4 条、局部 Riccati 与连接引理 9 条（`Analysis/LocalRiccati`、`Analysis/Junction`）、`Main` 11 条。局部 Riccati 证明包括 `Analysis/LocalRiccati.lean` 的 6 条引理、`Analysis/Junction.lean` 的 3 条连接引理与 `Main.lean` 的 `riccati_segment`，均采用 `standard_only`。完整声明和审计命令见[英文导读](README.md#verify)及论文第 8、11 节。

在每个开段内，内核证明 $r>0$、$Q(r)\ne 0$、真实导数 `HasDerivAt` 和恒等式 $R_{\mathrm{seg}}=r a^2 Q^2(2W-y'-y^2)$，并由既有分段证书推出 $y'+y^2\le2W$。普通节点左右极限相等，最后一个节点与尾段 $\alpha/r$ 连续拼接。切口 $c$ 处 $Q(c)=0$，且 $y(r)-1/(r-c)$ 的左右极限均为零。

上述 39 条审计声明中，30 条不依赖谱接口；`Main` 中的 4 个无弱化主定理仍在原始显式假设 $M:\texttt{AtomicSpectralModel}$（五字段记录）下由内核验证：

- `BeIonization.be_nonbinding_ge_seven`：$\forall N\ge7,\ M.E\,N=M.E\,(N-1)\wedge\neg M.\texttt{HasEigenLeThreshold}\,N$；
- `BeIonization.be_nonbinding_seven` 与 `BeIonization.be_nonbinding_eight`：$N=7,8$ 的具体情形；
- `BeIonization.be_ionization_bound_le_six`：$M.E\,N<M.E\,(N-1)\Rightarrow N\le6$。

此外还提供 4 条 QHS 特化推论（不改动主定理）：`be_nonbinding_ge_seven_of_quantum`、`be_nonbinding_seven_of_quantum`、`be_nonbinding_eight_of_quantum`、`be_ionization_bound_le_six_of_quantum`，它们通过 `QuantumHamiltonianSpectralModel.toAtomicSpectralModel` 将同一组主结论特化到固定 Hilbert 空间 `QuantumHamiltonianSpectralModel H`；`Main.lean` 同时证明 `be_energy_plateau` 与 `occupation_margin`。

**连续 Coulomb 算符的信任边界：** 开发中没有声明任何 Lean `axiom`，但五条无限维泛函分析事实被装入记录 `AtomicSpectralModel` 作为显式假设，由主定理携带：

| 字段 | 数学内容 | 来源 |
|---|---|---|
| `hvz_mono` | $E(N,4)\le E(N-1,4)$，$N\ge2$ | HVZ 定理（Teschl 2009 Thm. 11.2；Nam 2012），已确立 |
| `rayleigh_ritz_1s2_2s2` | $E(4,4)\le\text{Slater–Condon 能量}(\alpha,\gamma)$ | 极小极大原理 + Slater–Condon 规则，已确立 |
| `quadratic_removal_constant_screen` | $\beta=1/2$、无矩、常数屏蔽；推出 $E(N)=E(N-1)$ 及阈值本征函数缺失 | **本文 Theorem 3.7 在正文完整证明**（Field 3） |
| `radial_index_mono_ell` | $\operatorname{NegIndex}(q_{\ell,\tau})\le\operatorname{NegIndex}(q_{1,\tau})$，$\ell\ge1$ | 二次型单调性/极小极大，已确立 |
| `riccati_supersolution` | $\texttt{RiccatiCertValid}\,c\Rightarrow\operatorname{NegIndex}\le\#\text{cuts}$ | Barta–Sturm 上解判据，正文 Lemma 6.1–6.2 完整证明；外部相关判据见 Shelley–Yang–Tartakovsky 2026 附录 D.2（Hexagon 2611.00325v1，内部标签在本仓不可核），文献已确立且本文正文证明 |

因此准确说法是：**有限维部件（Bernstein 判据、试探能量、11 叶证书、Legendre–Laplace 核、切线估计、常数屏蔽、四份 Riccati 证书及其检验器可靠性）是无条件内核定理；四个主定理是相对于显式五字段谱接口的内核定理；HVZ 定理、多体极小极大原理、无限维上解判据以及 Field 3/Field 5 的解析证明并未在 Lean 中形式化，其中 Field 3 就是正文 Theorem 3.7。** 这一边界在论文第 8 节、第 10 节和 `lean/FormalChemResearch/BeIonization/` 中均有明确定义，不把“相对接口验证”说成“从零假设证明谱理论”。

**接口可满足性未在 Lean 中建立：** 整个 Lean 开发没有 `Nonempty AtomicSpectralModel` 证明。平凡见证（如 $E\equiv0$、`HasEigenLeThreshold := fun _ => False`、`radialNegIndex := fun _ _ => 0`）被 Field 2 的全称量词 $\forall\alpha\,\gamma>0$ 阻塞——Lean 中只有单点界 `slater1s22s2Energy 4 1 ≤ -289/20`，不存在 `slater1s22s2Energy α γ` 的全局下界。因此四个主定理条件于模型存在，非空性未经机器核验（`Main.lean` 只用到 $(\alpha,\gamma)=(4,1)$ 一个实例）。此外，Field 3 写作 $4\le N$，但其屏蔽假设在 $N\le6$ 不可满足（正四面体通道系数 $3\sqrt6-8<0$），有效范围为 $N\ge7$；`RiccatiCertValid` 只断言段/尾多项式非负与结点结构，独立的局部定理从该证书推出上述代数恒等式、逐段上解不等式与连接性质；`Bernstein.boxes_sound` 与 `checkSubdivided_sound` 保留但未被任何下游声明使用。

另一个值得强调的验证细节是：Riccati 证书的初始数值来自双精度射击，但最终证书被转换成有限多个精确有理数，所有 Bernstein 系数与尾部 Taylor 系数都在有理/整数算术中判定；浮点轨迹即使有缺陷，也只能产生一个通不过精确检验的证书。因此证明链不依赖浮点近似，也不依赖随机种子。

## 五、$N=6$ 的结构性障碍与开放问题

论文没有声称 $N=6$ 或 $N=5$ 不束缚，也没有声称 $N_c(4)=6$；第 9 节只给出定量诊断。由于 $\delta_6=-681/1000<0$，常数屏蔽链条在 $N=6$ 失效。一个显式的四面体逃逸通道（两个电子靠近核、四个电子位于外接球半径 $\rho\to\infty$ 的正四面体顶点，且 $R=\sum_i r_i=4\rho+O(1)$）给出

$$\sum_{i<j}\frac{r_i^2+r_j^2}{d_{ij}}-4R=\Bigl(\frac{12}{\sqrt{8/3}}+8-16\Bigr)\rho+O(1)=(3\sqrt6-8)\rho+O(1),\qquad 3\sqrt6-8\approx-0.6515<0,$$

说明仅用两个有序半径矩无法控制该通道。引入第三矩后，三内三外的等半径三角形通道给出 $(2\sqrt3-3)R\approx+0.4641R>0$，渐近障碍在第三阶被移除；配合六阶 Hylleraas–Temple 下界 $E(2,4)>-6827897/500000=-13.655794\ \text{Ha}$（该界条件于自旋反对称第二本征值下界 $\lambda_2\ge-10\ \text{Ha}$，本文与仓库均未证明该假设）与分支 IMS 外隙（119 个外隙，代表值 $d_1=8.352187$、$d_2=1.742867$、$d_3=0.186944$ 或 $0.429562$），渐近正性可以恢复。但有限半径处仍有亏空：在所测试的径向屏蔽族（包括核心消失的 $C^{1,1}$ 权重）中，所有采样余量均为负，且若干候选有严格精确有理上界，例如 $-\frac{315141}{312500}=-1.0084512\ \text{Ha}$ 与 $-\frac{17977}{5000000}=-0.0035954$。因此 $N=6,5$ 仍是公开问题；若要推进到 $N_c(4)\le5$ 或 $N_c(4)=4$，需要真正的两体算符、空间局域化以及更精细的中性铍/少电子核心界。

从方法上看，本文的价值不只在把铍的界从 8 改进到 6，还在于给出了一套可复用的“零盒子、零矩、常数屏蔽 + 精确证书 + Lean 内核审计”的模板：它把原本需要相空间覆盖的几何估计替换为有限个有理多项式不等式，并把所有有限维验证压缩到可在普通机器上完整重放的规模。这为继续研究 $N=6,5$ 以及更重元素的电离问题提供了清晰的基线。

## 六、快速导读路线

| 内容 | 位置（24 页版） | 说明 |
|---|---|---|
| 摘要、历史与主定理 | 第 1 节（p.2–4） | Theorem 1.1（主定理）、Theorem 1.2（复合判据）与四支柱概览 |
| 单位约定与负谱指数 | 第 2 节（p.4–5） | Hartree/Rydberg/单位拉普拉斯归一化；$\mathbb{N}_\infty$ 值负指数 |
| 复合移除—占据判据 | 第 3 节（p.5–9） | 3.1 加权形式与一体分解；3.2 Part A 截断二次权重恒等式；3.3 Part B Liouville 代换与径向约化；3.4 Part C Pauli/Ky Fan 占据；3.5 判据的装配证明（Theorem 3.7） |
| 支柱 P1：中性铍试探函数 | 第 4 节（p.10） | $1s^22s^2$ 试探自旋量、精确 Slater–Condon 能量、$-289/20$ 上界 |
| 支柱 P2：$N\ge7$ 常数屏蔽 | 第 5 节（p.10–12） | 两体约化、11 叶 Bernstein 证书、Legendre–Laplace 核、切线估计、常数屏蔽定理 |
| 支柱 P3：四份 Riccati 证书 | 第 6 节（p.12–15） | 上解判据、多切口指数界、约化多项式、连接条件、尾项与四证书表 |
| 主定理装配与余量结构 | 第 7 节（p.15） | Theorem 1.1 的证明；$+49/200\ \text{Ha}$ 余量与斜率 $6/35$ |
| 形式验证、声明对应与信任边界 | 第 8 节（p.16–18；Table 3 p.16、Table 4 p.16、Table 5 p.17、架构图 Figure 2 p.18） | 11 模块表、4 个主定理与声明对应表（Table 4）、五字段谱接口与来源表（Table 5）、验证架构图（Figure 2）、公理审计与非空性披露 |
| $N=6$ 障碍与展望 | 第 9 节（p.19–20） | 四面体通道、第三矩、IMS 外隙、精确负见证、开放问题 |
| AI 辅助研究与验证披露 | 第 10 节（p.20–21） | 两阶段流程、验证链、人工责任与审计记录 |
| 复现命令 | 第 11 节（p.22） | 证书数据位置、Lean 构建、公理审计与重新编译 |
| 参考文献 | p.23–24 | |
| Bernstein 正性判据 | 附录 A（p.23） | 一维/二维 Bernstein 系数与判据 |

**关键文件：** 论文源文件 [`main.tex`](paper/main.tex) 与 [`main.pdf`](paper/main.pdf)；Lean 模块位于 [`lean/FormalChemResearch/BeIonization/`](../../lean/FormalChemResearch/BeIonization/)（`Certificate/Bernstein.lean`、`Model/Trial.lean`、`Reduction/Screen.lean`、`Reduction/Radial.lean`、`Analysis/LocalRiccati.lean`、`Analysis/Junction.lean`、`Model/Spectral.lean`、`Model/Moments.lean`、`Certificate/RiccatiData.lean`、`Main.lean`、`Audit.lean`）；精确证书数据为 [`studies/be-ionization/evidence/cert/riccati_certs.json`](../../studies/be-ionization/evidence/cert/riccati_certs.json) 与 [`studies/be-ionization/evidence/cert/homogeneous_leaves.json`](../../studies/be-ionization/evidence/cert/homogeneous_leaves.json)。
