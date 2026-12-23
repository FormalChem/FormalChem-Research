# 耦合簇双激发（CCD）截断簇的完全交分类：论文深度解读

> **一句话核心结论**：对耦合簇双激发（CCD）振幅方程二次截断所定义的仿射簇 $Z(d,v)$，在全部 $4 \le d \le v$ 上，约化零点集满足期望维数条件 $\operatorname{krullDim} Z(d,v)=N-M$（即本文的完全交谓词，不声称原二次式生成 vanishing ideal 或构成正则序列）当且仅当 $(d,v)$ 属于六个离散对 $\{(4,4),(4,5),(4,6),(4,7),(4,8),(5,5)\}$；临界情形 $Z(4,11)=Z(4,7)$ 被无条件证明维数为 $91=126-35$，其形式 Fulton–Segre delta 和为精确整数 $93\cdot 2^{35}-1=3\,195\,455\,668\,223$（Stage 10 内核认证幂级数算术与整数；与一般哈密顿量耦合簇根数 $\mathrm{CCdeg}$ 的相等是依赖图次数理论与 Sverrisdóttir 定理的经典识别，Stage 13 接口为显式假设）；此外给出四阶关联 CCSD 的精确分岔边界，并证明五电子情形 $Z(5,11)$ 可约、非等维且不存在正则有序性，从而给出该方法的边界。

- **英文原题**：*Complete Intersection Classification of the CCD Truncated Cluster Variety*
- **论文全文**：[main.pdf](paper/main.pdf)（20 页） · [main.tex](paper/main.tex) · [refs.bib](paper/refs.bib)
- **Lean 4 形式化目录**：[`lean/Conjectures/CoupledCluster/Stage10Closure/`](../../lean/Conjectures/CoupledCluster/Stage10Closure/)（33 个生产模块）

---

## 一、背景与问题难点

耦合簇（coupled-cluster, CC）理论将多电子波函数写成指数形式 $|\Psi\rangle = e^{T}|\Phi_0\rangle$，其中 $T = T_1 + T_2 + \cdots$ 为簇算符。截断到双激发（$T = T_2$）得到 CCD 模型；其振幅方程在零振幅参考点附近是一个二次多项式系统。仅保留二次部分并在代数闭域上研究，就得到本文的核心对象——**CCD 截断簇** $Z(d,v)$（Definition 1.1）：

$$X = \binom{[d]}{2} \times \binom{[v]}{2} \text{ 个双激发坐标， } N(d,v)=\binom{d}{2}\binom{v}{2}, \qquad M(d,v)=\binom{d}{4}\binom{v}{4}\text{ 个二次方程。}$$

$Z(d,v)$ 是这 $M$ 个反对称化二分和二次式 $Q_{H,V}$ 的公共零点集。在文献记法 $Z(n_e, n_o)$（$n_e$ 个电子、$n_o$ 个自旋轨道）中，有 $d=n_e$、$v=n_o-n_e$；故临界情形 $Z(4,11)=Z(4,7)$ 具有 $N=126$ 个变量、$M=35$ 个二次方程，而五电子边界 $Z(5,11)=Z(5,6)$ 具有 $N=150$、$M=75$。

核心几何问题是：约化零点集 $Z(d,v)$ 是否具有**期望维数** $N-M$？本文的完全交谓词即 Krull 维数等式 $\operatorname{krullDim} Z(d,v)=N-M$（等价于约化坐标环 $\mathbb C[x]/I(Z(d,v))$ 的维数），它不声称原 $M$ 个二次式生成 vanishing ideal $I(Z(d,v))$、不声称坐标环作为概形约化、也不声称二次式构成正则序列；若等式成立，形式 Fulton–Segre 类与 delta 和可封闭计算；若否，则出现**超余分量**，完全交 Segre 级数公式会高估。此前 Faulstich–Oster 开启了耦合簇截断的代数几何研究，Faulstich–Galgano–Neuhaus–Portakal（arXiv:2602.16580, 2026）在低电子数情形建立了 CCD 完全交结果，并催生了“四个电子对任意 $n_o$ 均为完全交”的猜想。

难点集中在三处：其一，$(4,7)$ 处有 126 个变量与 35 个二次式，直接分类三向量的轨道正规形极为繁琐，且现有轨道分类并不能直接给出 Krull 维数；其二，负方向不能只靠逐例验证，需要一个对全体 $(d,v)$ 成立的算术判据，并说明超余分量何时出现、如何影响形式 Segre 不变量；其三，五电子情形出现超余分量与不可约分解，单纯维数计数不再适用，必须给出显式有理点、Jacobian 与 Syzygy 证书并严格界定方法的失效边界。论文的核心策略是把几何问题分为“完全交判据、精确整数证书、诚实边界”三层：正方向通过局部坐标分裂与维数夹逼完成，负方向通过线性子空间下界完成，形式不变量则全部由内核对精确整数运算判定。

---

## 二、核心结论速览

| 结果 | 精确内容 | 论文位置 |
| :--- | :--- | :--- |
| 完全交分类 | $Z(d,v)$ 为完全交 $\iff (d,v)\in\{(4,4),(4,5),(4,6),(4,7),(4,8),(5,5)\}$（$4\le d\le v$） | Theorem 4.5 |
| 临界情形 $Z(4,11)$ | $\operatorname{krullDim}_{126}(Z(4,7))=91=126-35$，无条件成立 | Theorem 3.5 |
| 形式 Fulton–Segre delta 和 | $\Delta_{\mathrm{FS}}(Z(4,11))=\sum_{k=0}^{126}\Delta(\sigma_{35})(k)=93\cdot 2^{35}-1=3\,195\,455\,668\,223$ | Theorem 3.9, Remark 3.11 |
| 无分类支撑–秩三分 | 任意域上非零三向量 $\operatorname{supp}\in\{3,5,\ge 6\}$，无支撑 4；$\operatorname{rank}\psi_\omega\in\{6,10,\ge 12\}$；边距 $61<62$ | Theorem 5.3, 5.5 |
| 四阶 CCSD 分岔边界 | $\varphi(r)$ 严格凸，唯一临界点 $r^\ast$ 与 $\beta_0$ 无关；$\exists r\ge 0,\ \varphi(r)<0 \iff \beta_0<\beta_{\mathrm{crit}}$；四次判别式猜测被显式反例否定 | Theorem 7.2, 7.4, 7.7 |
| 五电子方法边界 | 任意特征零域上 $Z(5,11)$ 可约；在 $\mathbb{C}$ 上存在维数 $80$ 与维数 $79$ 两类分量（非等维）且无正则序列排序 | Theorem 8.1–8.3 |

**主公式 1（完全交判据与分类）**：

$$Z(d,v)\ \text{为完全交} \iff \operatorname{krullDim}_{N(d,v)}\bigl(Z(d,v)\bigr)=N(d,v)-M(d,v),$$

$$Z(d,v)\ \text{为完全交} \iff (d,v)\in\{(4,4),(4,5),(4,6),(4,7),(4,8),(5,5)\}\quad (4\le d\le v).$$

**主公式 2（临界 delta 和与四阶分岔阈值）**：

$$\Delta_{\mathrm{FS}}\bigl(Z(d,v)\bigr):=\sum_{k=0}^{N}\Delta(\sigma_M)(k)=(N-M+2)2^{M}-1,\qquad \Delta_{\mathrm{FS}}\bigl(Z(4,11)\bigr)=93\cdot 2^{35}-1,$$

$$\beta_{\mathrm{crit}}=r^\ast-\frac{M_2}{2}(r^\ast)^2-\frac{M_3}{6}(r^\ast)^3-\frac{M_4}{24}(r^\ast)^4,\qquad \psi'(r^\ast)=M_2 r^\ast+\frac{M_3}{2}(r^\ast)^2+\frac{M_4}{6}(r^\ast)^3=1.$$

在完全交情形下，形式 Fulton–Segre delta 和 $\Delta_{\mathrm{FS}}=(N-M+2)2^M-1$ 等于一般哈密顿量耦合簇根数 $\mathrm{CCdeg}$（截断图总次数 $\sum_i\delta_i$，即一般哈密顿量下截断振幅方程的复解总数）。需要与之区分的是最高 multidegree，即仿射切片次数 $\delta_m=2^{\min(m,M)}$：Remark 3.11 给出最小两个四电子完全交的对照：$Z(4,8)$ 处仿射切片次数为 $2$，而 $\mathrm{CCdeg}=\Delta_{\mathrm{FS}}=37\cdot 2-1=73$；$Z(4,9)$ 处仿射切片次数为 $32=2^5$，而 $\mathrm{CCdeg}=\Delta_{\mathrm{FS}}=57\cdot 2^5-1=1\,823$。

六个完全交对的维数与 delta 和见论文 Table 1：$Z(4,8)$ 的 $(N,M)=(36,1)$、$\dim=35$、$\Delta_{\mathrm{FS}}=73$；$Z(4,9)$ 的 $(60,5)$、$55$、$1\,823$；$Z(4,10)$ 的 $(90,15)$、$75$、$2\,523\,135$；$Z(4,11)$ 的 $(126,35)$、$91$、$3\,195\,455\,668\,223$；$Z(4,12)$ 的 $(168,70)$、$98$、$118\,059\,162\,071\,741\,130\,342\,399$；$Z(5,10)$ 的 $(100,25)$、$75$、$2\,583\,691\,263$。表中每一行都对应一条核验过的维数定理与一条精确整数等式。

---

## 三、证明主线：四个核心代数几何机制

1. **跨维锚定与投影界（§3.1–§3.3）**：不直接分类七维三向量，而是先无条件证明 $Z(4,12)$ 的维数为 $98$（Theorem 3.1，依赖 $70$ 维表示零锥的 $94$ 个轨道分类与 Chevalley 切片，并经 Lemma 3.2 的线性坐标等价迁移到 CCD 坐标）；随后添加第七个虚轨道指标，把 $168$ 个变量拆成 $126+42$，将 $70$ 个二次式拆成 $35+35$。避开新指标的 $35$ 个方程在连接点上恒消失（Lemma 3.3），其余 $35$ 个对新变量为仿射线性，其 $35\times 42$ 矩阵纤维维数**至少** $42-35=7$（Lean 只证此下界，不声称恰为 $7$ 维），于是 $\operatorname{krullDim}_{126}(Z(4,7))+7\le 98$（Theorem 3.4），上下界夹出 $91$（Theorem 3.5）。下界 $7$ 与维数缺口 $98-91=7$ 恰好相等，故夹逼无余量。
2. **洞星阻碍与精确算术判据（§4.2）**：对任意 $(d,v)$，支撑在“与某个固定洞指标相交的洞对”上的线性子空间维数为 $(d-1)\binom{v}{2}$ 且整个落入 $Z(d,v)$（Lemma 4.2）；将其与 $N-M$ 比较，等价化为乘积不等式 $d(d-3)(v-2)(v-3)>144$（Lemma 4.3），恰在六个完全交对及例外对 $(5,6)$ 之外成立，从而给出对所有 $(d,v)$ 的负方向排除（Theorem 4.4）。$(5,6)$ 由五电子可约性与 $\operatorname{krullDim}_{150}\ge 80$ 排除。
3. **无分类的支撑–秩三分与严格边距（§5）**：在任意域上，通过各向同性剪切把一般三向量约化，证明非零三向量的支撑维数只能是 $3,5,\ge 6$（不存在支撑 $4$），楔积映射 $\psi_\omega$ 的秩相应为 $6,10,\ge 12$（Theorem 5.3）；由此得到统一严格边距 $\beta(\operatorname{supp}\omega)+3(21-\operatorname{rank}\psi_\omega)\le 61<62$（Theorem 5.5），且不依赖零锥分类与特征零假设。
4. **形式 Segre 微积分、超余下降与五电子证书（§3.4, §6, §8）**：完全交情形的 delta 和由 Lemma 3.8 给出闭式：$\Delta(\sigma_r)(k)=2^{\min(k,r)}$ 且 $\sum_{k=0}^{m}\Delta(\sigma_r)(k)=(m-r+2)2^r-1$，其中 $\sigma_r$ 是 $\frac{2^r X^{r+1}}{(1+X)(1+2X)^r}$ 的系数序列。在超余玩具模型（Definition 6.1）中，带重数 $T$ 的超余分量使 delta 和相对完全交值恰下降 $(m-b+1)T$（Theorem 6.2），从而解释了为何完全交公式在五电子边界处会高估。五电子情形则通过 Syzygy 行列式与 Jacobian 行列式的显式有理点、模 $10007$ 的逆矩阵证书及 Rabinowitsch 型极小素理想，证明可约性（Theorem 8.1，核心恒等式为 $\operatorname{rank}\mathrm{Syz}+\operatorname{rank}J\le 75$）、维数 $80$ 与维数 $79$ 两类分量（Theorem 8.2）与完全交前提的失效（Theorem 8.3）。四阶 CCSD 分岔（§7）则完全由一维凸性与精确平方因式分解完成：定理 7.2 证明 $\varphi$ 严格凸且 $r^\ast$ 与 $\beta_0$ 无关，定理 7.4 给出线性于 $\beta_0$ 的精确阈值，定理 7.7 用一组四个显式有理参数 $(M_2,M_3,M_4,\beta_0)$ 构造出判别式为正但 $\varphi$ 仍取负值的反例。

需要强调，上述四条主线共享同一个形式化底座：所有二次式由组合枚举生成（`ccdQuad`、`quadFactors`、`quadSumOn`），双激发坐标的字典序编号 `excIndex` 被证明为与 $\mathrm{Fin}(N)$ 的等价，维数一律通过显式商环的 `ringKrullDim` 定义；因此每条几何结论都对应关于显式多项式的精确命题，而不是关于数值切线空间的近似。论文同时用两个最小完全交算例说明仿射切片次数与 $\mathrm{CCdeg}$ 的区别（完全交情形下 $\Delta_{\mathrm{FS}}=\mathrm{CCdeg}$），并以形式化证明确保没有任何一步依赖未声明的正则性假设或数值采样。

```mermaid
flowchart TD
    A["CCD 截断簇 Z(d,v)：N 个变量、M 个二次式（§1–2）"] --> B["Krull 下界 dim Z ≥ N−M（§1.1）"]
    B --> C["正方向：六个完全交对（§3–4.1）"]
    B --> D["负方向：洞星子空间维数 (d−1)binom(v,2)（Lemma 4.2）"]
    D --> E["精确判据 d(d−3)(v−2)(v−3) > 144（Lemma 4.3）"]
    E --> F["排除六对之外的所有 (d,v)，例外 (5,6) 用五电子定理（Theorem 4.4）"]
    C --> C1["锚点 Z(4,12) 维数 98：94 个零锥轨道（Theorem 3.1）"]
    C1 --> C2["线性迁移与投影界：dim Z(4,7)+7 ≤ 98（Lemma 3.2, Theorem 3.4）"]
    C2 --> C3["临界情形 dim Z(4,11) = 91 = 126−35（Theorem 3.5）"]
    C3 --> C4["形式 Fulton–Segre delta 和 93·2^35−1（Theorem 3.9）"]
    B --> G["独立路线：任意域支撑–秩三分（Theorem 5.3）"]
    G --> H["严格边距 61 < 62（Theorem 5.5）"]
    F --> I["完全交分类定理（Theorem 4.5）"]
    C3 --> I
    B --> J["五电子边界 Z(5,11)：可约、非等维 80/80/79、无正则序（Theorem 8.1–8.3）"]
```

---

## 四、Lean 4 形式化与信任边界

内核认证的代数结论（Krull 维数分类、形式 Segre 幂级数算术与精确整数）在 **Lean 4.36.0** 与 **Mathlib v4.36.0** 中通过内核检查；$\Delta_{\mathrm{FS}}=\mathrm{CCdeg}$ 的几何识别不是 Stage 10 的无条件内核定理，而是依赖图次数理论、Sverrisdóttir 定理及 `Stage13CCdegProof.lean` 中显式接口假设的经典结论。形式化位于 [`lean/Conjectures/CoupledCluster/Stage10Closure/`](../../lean/Conjectures/CoupledCluster/Stage10Closure/)，共 **33 个生产模块**：顶层 10 个模块（`CCDProjection.lean`、`CCGeneralClassificationComplete.lean`、`QuarticCCSDBifurcation.lean`、`SupportContraction.lean`、`TrivectorFrame.lean`、`TrivectorReduction.lean`、`WedgeCoordinates.lean`、`WedgeLowRank.lean`、`WedgeMinors.lean`、`Z411SupportClosure.lean`）与 `Prerequisites/` 下 23 个基础模块（覆盖 $Z(4,12)$ 零锥分类与 $E_7$ 约化、Krull 维数桥接、二次式计数、三向量正规形、五电子证书等）。总计 **620 条非私有定理声明**（含私有辅助引理共 1,438 条定理与引理声明）及 **400 个公开定义、结构与缩写**；无 `sorry`、无 `native_decide`，所有声明通过 `standard_only` 公理审计，仅依赖三条标准基础公理 `propext`、`Classical.choice`、`Quot.sound`。

内核检查的关键在于精确整数运算与显式证书：$93\cdot 2^{35}-1=3\,195\,455\,668\,223$ 由内核归约判定；秩下界由整数矩阵连同模素数（$\mathbb{Z}/10007$）右逆证书给出（`MinorCertificate`），而非作为公理断言；所有维数都落实到显式商环的 `ringKrullDim`。

**五电子方法边界与诚实边界**：Theorem 8.1–8.3 证明 $Z(5,11)$ 可约、非等维且不存在正则序列排序，但论文明确不计算超余修正后的 Segre 不变量、$\mathrm{CCdeg}(Z(5,11))$，也不计算全支撑高余秩层 $D^{\mathrm{full}}_{\ge 10}$ 的余维（Problem 1.2）；同时包含单激发（$T_1$）的全局 CCSD 截断簇（Problem 1.3）亦未解决。形式化结果并不把抽样当作维数证据；在期望维数完全交情形下，经典图次数识别给出 $\Delta_{\mathrm{FS}}=\mathrm{CCdeg}$（Stage 10 内核只证形式幂级数和与精确整数，Stage 13 的 `RegularityBridge`、`FultonBridge`、`CCGeometry.cc_eq_graph` 均为显式接口假设），而仿射切片次数 $\delta_m$ 不是 $\mathrm{CCdeg}$。此外，论文的两条临界证明路线互相独立：§3 的投影路线依赖 $Z(4,12)$ 处 94 个零锥轨道的分类，§5 的支撑分层路线只使用任意域上的线性代数，二者分别落实在 `CCDProjection.lean` 与 `Z411SupportClosure.lean` 中，模块依赖图使这种独立性可以直接检查。

---

## 五、学术意义与快速导读路线

本文把“四电子 CCD 完全交猜想”在全部 $(d,v)$ 上一次性判定，给出临界情形 $Z(4,11)$ 的无条件证明与精确 delta 和，并以独立于轨道分类的任意域三分定理提供交叉验证；五电子边界说明该框架在 $(5,6)$ 处根本失效，同时把四阶 CCSD 的根存在阈值化为对 $\beta_0$ 线性的显式闭式，否定了“判别式即阈值”的自然猜测。对于计算代数几何与量子化学的交叉研究，它提供了“分类—证书—信任边界”完整论证与核验范例：所有维数结论都落在显式商环的 Krull 维数上，所有整数常数与秩下界都由有限证书在内核中判定，所有未能覆盖的问题都以明确的开放问题形式列出。读者若只关注几何分类，可阅读 §1、§3、§4；若关注任意域方法，可阅读 §5；若关注 CCSD 分析或形式化审计，则可分别阅读 §7 与 §10。

| 阅读目标 | 论文对应章节 | 关键声明 / 模块 |
| :--- | :--- | :--- |
| 问题背景、主结果与开放问题 | §1（pp. 2–5，Table 1 在 p. 4，Problems 1.2–1.3 在 p. 5） | Definition 1.1；Problem 1.2, 1.3 |
| 组合指标、二次式与 Krull 维数定义 | §2（pp. 5–6） | Definition 2.1–2.2，Lemma 2.3，Remark 2.4 |
| 临界情形 $Z(4,11)$ 与 delta 和 | §3（pp. 6–9，Theorems 3.1, 3.4, 3.5, 3.9，Remark 3.11） | `CCZ412NullconeClassification.lean`, `CCDProjection.lean`, `CCGeneralClassificationComplete.lean` |
| 完全交分类与洞星排除 | §4（pp. 9–11，Theorems 4.1, 4.4, 4.5） | `CCGeneralCCDBreakdown.lean` |
| 任意域支撑–秩三分与严格边距 | §5（pp. 11–13，Theorems 5.3, 5.5） | `WedgeCoordinates.lean`–`Z411SupportClosure.lean` |
| 超余交集模型与严格下降 | §6（p. 13，Theorem 6.2） | `CCGlobalCIAndExcess.lean` |
| 四阶 CCSD 分岔边界与反例 | §7（pp. 13–15，Theorems 7.2, 7.4, 7.7） | `QuarticCCSDBifurcation.lean` |
| 五电子边界 $Z(5,11)$ | §8（pp. 15–16，Theorems 8.1–8.3） | `CCZ511NonEquidimAndPfaffian.lean`, `CCZ511SmoothAndToys.lean` |
| 讨论、形式化核验与模块索引 | §9–§10（pp. 16–18；图 2 p. 17，表 2 p. 18） | `Stage10Closure/` 全部 33 个模块 |
