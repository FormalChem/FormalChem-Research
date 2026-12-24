# 耦合簇双激发（CCD）截断簇的完全交分类：论文深度解读

> **一句话核心结论**：对耦合簇双激发（CCD）振幅方程二次截断所定义的仿射簇 $Z(d,v)$，在全部 $4 \le d \le v$ 上，约化零点集满足期望维数条件 $\operatorname{krullDim} Z(d,v)=N-M$（即本文的完全交谓词，不声称原二次式生成 vanishing ideal 或构成正则序列）当且仅当 $(d,v)$ 属于六个离散对 $\{(4,4),(4,5),(4,6),(4,7),(4,8),(5,5)\}$；临界情形 $Z(4,11)=Z(4,7)$ 被无条件证明维数为 $91=126-35$，其形式 Fulton–Segre 和为精确整数 $93\cdot 2^{35}-1=3\,195\,455\,668\,223$（作为 CC 度则是 FGN Conjecture 4.3 的预测）；本文还确定四次 CCSD 标量优函数条件的精确阈值，并证明 $Z(5,11)$ 可约、非等维且其二次式没有正则序列排序；`Stage13TruncationBridge.lean` 把真实截断映射接入 CC 度接口，在 $Z(2,4)$ 上全部前提均已证明，$Z(4,8)$ 的 73 解仍依赖 `FultonBridge` 以及解数与图度数的识别前提。

- **英文原题**：*Complete Intersection Classification of the CCD Truncated Cluster Variety: Kernel-Verified Geometry of $Z(d,v)$, the Critical Case $Z(4,11)$, and the Exact Threshold for the Quartic CCSD Majorant*
- **论文全文**：[main.pdf](paper/main.pdf)（23 页） · [main.tex](paper/main.tex) · [refs.bib](paper/refs.bib)
- **Lean 4 形式化目录**：[`lean/Conjectures/CoupledCluster/Stage10Closure/`](../../lean/Conjectures/CoupledCluster/Stage10Closure/)（33 个生产模块）· [`lean/Conjectures/CoupledCluster/Stage13TruncationBridge.lean`](../../lean/Conjectures/CoupledCluster/Stage13TruncationBridge.lean)（截断映射桥接，根模块）

---

## 一、背景与问题难点

耦合簇（coupled-cluster, CC）理论将多电子波函数写成指数形式 $|\Psi\rangle = e^{T}|\Phi_0\rangle$，其中 $T = T_1 + T_2 + \cdots$ 为簇算符。截断到双激发（$T = T_2$）得到 CCD 模型；其振幅方程在零振幅参考点附近是一个二次多项式系统。仅保留二次部分并在代数闭域上研究，就得到本文的核心对象——**CCD 截断簇** $Z(d,v)$（Definition 1.1）：

$$X = \binom{[d]}{2} \times \binom{[v]}{2} \text{ 个双激发坐标， } N(d,v)=\binom{d}{2}\binom{v}{2}, \qquad M(d,v)=\binom{d}{4}\binom{v}{4}\text{ 个二次方程。}$$

$Z(d,v)$ 是这 $M$ 个反对称化二分和二次式 $Q_{H,V}$ 的公共零点集。在文献记法 $Z(n_e, n_o)$（$n_e$ 个电子、$n_o$ 个自旋轨道）中，有 $d=n_e$、$v=n_o-n_e$；故临界情形 $Z(4,11)=Z(4,7)$ 具有 $N=126$ 个变量、$M=35$ 个二次方程，而五电子边界 $Z(5,11)=Z(5,6)$ 具有 $N=150$、$M=75$。

核心几何问题是：约化零点集 $Z(d,v)$ 是否具有**期望维数** $N-M$？本文的完全交谓词即 Krull 维数等式 $\operatorname{krullDim} Z(d,v)=N-M$（等价于约化坐标环 $\mathbb C[x]/I(Z(d,v))$ 的维数），它不声称原 $M$ 个二次式生成 vanishing ideal $I(Z(d,v))$、不声称坐标环作为概形约化、也不声称二次式构成正则序列。期望维数成立时可计算形式 Fulton–Segre 和；若维数超出期望，形式模型不能单独确定实际超额交的贡献。Faulstich–Galgano–Neuhaus–Portakal（FGN，arXiv:2602.16580）已在 Proposition 2.7 排除四电子 $n_o\ge13$，并在 Conjecture 2.8 断言四电子 CCD 的完全交条件恰在 $n_o\le12$ 成立。本文解决该猜想（并在 §4 明确仿射期望维数条件与猜想 2.8 的齐次完全交/无混性表述之等价），并将分类扩展到 $4\le d\le v$。

难点集中在三处：其一，$(4,7)$ 处有 126 个变量与 35 个二次式，直接分类三向量的轨道正规形极为繁琐，且现有轨道分类并不能直接给出 Krull 维数；其二，负方向不能只靠逐例验证，需要一个对全体 $(d,v)$ 成立的算术判据，并说明超余分量何时出现、如何影响形式 Segre 不变量；其三，五电子情形出现超余分量与不可约分解，单纯维数计数不再适用，必须给出显式有理点、Jacobian 与 Syzygy 证书并严格界定方法的失效边界。论文的核心策略是把几何问题分为“完全交判据、精确整数证书、诚实边界”三层：正方向通过局部坐标分裂与维数夹逼完成，负方向通过线性子空间下界完成，形式不变量则全部由内核对精确整数运算判定。

---

## 二、核心结论速览

| 结果 | 精确内容 | 论文位置 |
| :--- | :--- | :--- |
| 完全交分类 | $Z(d,v)$ 为完全交 $\iff (d,v)\in\{(4,4),(4,5),(4,6),(4,7),(4,8),(5,5)\}$（$4\le d\le v$） | Theorem 4.5 |
| 临界情形 $Z(4,11)$ | $\operatorname{krullDim}_{126}(Z(4,7))=91=126-35$，无条件成立 | Theorem 3.5 |
| 形式 Fulton–Segre 和 | $\Delta_{\mathrm{FS}}(Z(4,11))=\sum_{k=0}^{126}\Delta(\sigma_{35})(k)=93\cdot 2^{35}-1=3\,195\,455\,668\,223$ | Theorem 3.9, Remark 3.11 |
| 无分类支撑–秩三分 | 任意域上非零三向量 $\operatorname{supp}\in\{3,5,\ge 6\}$，无支撑 4；$\operatorname{rank}\psi_\omega\in\{6,10,\ge 12\}$；边距 $61<62$ | Theorem 5.3, 5.5 |
| 四次 CCSD 优函数阈值 | $\varphi(r)$ 严格凸，唯一临界点 $r^\ast$ 与 $\beta_0$ 无关；$\exists r\ge 0,\ \varphi(r)<0 \iff \beta_0<\beta_{\mathrm{crit}}$；非正值条件对应弱不等号 | Theorems 7.2, 7.4 |
| 五电子方法边界 | 任意特征零域上 $Z(5,11)$ 可约；在 $\mathbb{C}$ 上存在维数 $80$ 与维数 $79$ 两类分量（非等维）且无正则序列排序 | Theorem 8.1–8.3 |
| 截断映射与小体系桥接 | $\Psi(t)=e^{T_2(t)}\lvert 0\rangle=(1,t,Q(t))$；$Z(2,4)$ 在非空 Zariski 主开集上恰 2 解且等于 $\Delta_{\mathrm{FS}}$（无额外几何假设）；$Z(2,5)$、$Z(3,6)$ 在谱可分与参考可见下为 4、10 解；$Z(4,8)$ 正则性、射影饱和与闭包理想无条件成立，73 解仍依赖 `FultonBridge` 与解数–图度数识别 | Theorems 3.12–3.14, Remark 3.15 |

**主公式 1（完全交判据与分类）**：

$$Z(d,v)\ \text{为完全交} \iff \operatorname{krullDim}_{N(d,v)}\bigl(Z(d,v)\bigr)=N(d,v)-M(d,v),$$

$$Z(d,v)\ \text{为完全交} \iff (d,v)\in\{(4,4),(4,5),(4,6),(4,7),(4,8),(5,5)\}\quad (4\le d\le v).$$

**主公式 2（形式和与四次优函数阈值）**：

$$\Delta_{\mathrm{FS}}\bigl(Z(d,v)\bigr):=\sum_{k=0}^{N}\Delta(\sigma_M)(k)=(N-M+2)2^{M}-1,\qquad \Delta_{\mathrm{FS}}\bigl(Z(4,11)\bigr)=93\cdot 2^{35}-1,$$

$$\beta_{\mathrm{crit}}=r^\ast-\frac{M_2}{2}(r^\ast)^2-\frac{M_3}{6}(r^\ast)^3-\frac{M_4}{24}(r^\ast)^4,\qquad \psi'(r^\ast)=M_2 r^\ast+\frac{M_3}{2}(r^\ast)^2+\frac{M_4}{6}(r^\ast)^3=1.$$

对四电子情形，$\Delta_{\mathrm{FS}}=\mathrm{CCdeg}$ 是条件性识别（FGN Conjectures 4.2–4.3），不是本论文从期望维数直接推出的结论。FGN 给出了 $n_o\le10$ 的数值结果；$Z(4,11)$ 与 $Z(4,12)$ 的两项 CC 度仍是其 Conjecture 4.3 的预测。五电子行仅列形式和。截断图的最高 multidegree 只是单项，与图的多重度之和不同（Remark 3.11）。

六个完全交对的维数与 delta 和见论文 Table 1：$Z(4,8)$ 的 $(N,M)=(36,1)$、$\dim=35$、$\Delta_{\mathrm{FS}}=73$；$Z(4,9)$ 的 $(60,5)$、$55$、$1\,823$；$Z(4,10)$ 的 $(90,15)$、$75$、$2\,523\,135$；$Z(4,11)$ 的 $(126,35)$、$91$、$3\,195\,455\,668\,223$；$Z(4,12)$ 的 $(168,70)$、$98$、$118\,059\,162\,071\,741\,130\,342\,399$；$Z(5,10)$ 的 $(100,25)$、$75$、$2\,583\,691\,263$。表中每一行都对应一条核验过的维数定理与一条精确整数等式。

---

## 三、证明主线：四个核心代数几何机制

1. **跨维锚定与投影界（§3.1–§3.3）**：不直接分类七维三向量，而是先无条件证明 $Z(4,12)$ 的维数为 $98$（Theorem 3.1，依赖 $\Lambda^4\mathbb C^8$ 零锥的 $94$ 个轨道分类与 Chevalley 切片，并经 Lemma 3.2 的线性坐标等价迁移到 CCD 坐标）；随后添加第八个虚轨道指标，把 $168$ 个变量拆成 $126+42$，将 $70$ 个二次式拆成 $35+35$。避开新指标的 $35$ 个方程在连接点上恒消失（Lemma 3.3），其余 $35$ 个对新变量为仿射线性，其 $35\times 42$ 矩阵纤维维数**至少** $42-35=7$（Lean 只证此下界，不声称恰为 $7$ 维），于是 $\operatorname{krullDim}_{126}(Z(4,7))+7\le 98$（Theorem 3.4），上下界夹出 $91$（Theorem 3.5）。下界 $7$ 与维数缺口 $98-91=7$ 恰好相等，故夹逼无余量。
2. **洞星阻碍与精确算术判据（§4.2）**：对任意 $(d,v)$，支撑在“与某个固定洞指标相交的洞对”上的线性子空间维数为 $(d-1)\binom{v}{2}$ 且整个落入 $Z(d,v)$（Lemma 4.2）；将其与 $N-M$ 比较，等价化为乘积不等式 $d(d-3)(v-2)(v-3)>144$（Lemma 4.3），恰在六个完全交对及例外对 $(5,6)$ 之外成立，从而给出对所有 $(d,v)$ 的负方向排除（Theorem 4.4）。$(5,6)$ 由五电子可约性与 $\operatorname{krullDim}_{150}\ge 80$ 排除。
3. **无分类的支撑–秩三分与严格边距（§5）**：在任意域上，通过各向同性剪切把一般三向量约化，证明非零三向量的支撑维数只能是 $3,5,\ge 6$（不存在支撑 $4$），楔积映射 $\psi_\omega$ 的秩相应为 $6,10,\ge 12$（Theorem 5.3）；由此得到统一严格边距 $\beta(\operatorname{supp}\omega)+3(21-\operatorname{rank}\psi_\omega)\le 61<62$（Theorem 5.5），且不依赖零锥分类与特征零假设。本文未使用该不等式推导 CCD 零点集的维数。
4. **形式 Segre 微积分、超余下降与五电子证书（§3.4, §6, §8）**：完全交情形的 delta 和由 Lemma 3.8 给出闭式：$\Delta(\sigma_r)(k)=2^{\min(k,r)}$ 且 $\sum_{k=0}^{m}\Delta(\sigma_r)(k)=(m-r+2)2^r-1$，其中 $\sigma_r$ 是 $\frac{2^r X^{r+1}}{(1+X)(1+2X)^r}$ 的系数序列。在超余玩具模型（Definition 6.1）中，带重数 $T$ 的超余分量使 delta 和相对完全交值恰下降 $(m-b+1)T$（Theorem 6.2）；这是形式模型的结论，不比较真实五电子概形的度数。五电子情形则通过 Syzygy 行列式与 Jacobian 行列式的显式有理点、模 $10007$ 的逆矩阵证书及 Rabinowitsch 型极小素理想，证明可约性（Theorem 8.1，核心恒等式为 $\operatorname{rank}\mathrm{Syz}+\operatorname{rank}J\le 75$）、维数 $80$ 与维数 $79$ 两类分量（Theorem 8.2）与完全交前提的失效（Theorem 8.3）。§7 证明 $\varphi$ 的精确最小值为 $\beta_0-\beta_{\mathrm{crit}}$；Proposition 7.7 比较二次判别式检验与真实四次优函数条件的阈值，并给出精确有理数样例说明无约束四次判别式的符号不能替代半轴最小值检验。该结果不判定原始 CCSD 振幅方程是否有解。

需要强调，上述四条主线共享同一个形式化底座：所有二次式由组合枚举生成（`ccdQuad`、`quadFactors`、`quadSumOn`），双激发坐标的字典序编号 `excIndex` 被证明为与 $\mathrm{Fin}(N)$ 的等价，维数一律通过显式商环的 `ringKrullDim` 定义；因此每条几何结论都对应关于显式多项式的精确命题，而不是关于数值切线空间的近似。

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
    C3 --> C4["形式 Fulton–Segre 和 93·2^35−1（Theorem 3.9）"]
    G["独立结果：任意域支撑–秩三分（Theorem 5.3）"]
    G --> H["严格边距 61 < 62（Theorem 5.5）"]
    F --> I["完全交分类定理（Theorem 4.5）"]
    C3 --> I
    B --> J["五电子边界 Z(5,11)：可约、非等维 80/80/79、无正则序（Theorem 8.1–8.3）"]
```

---

## 四、Lean 4 形式化与信任边界

内核认证的代数结论（Krull 维数分类、形式 Segre 幂级数算术与精确整数）在 **Lean 4.36.0** 与 **Mathlib v4.36.0** 中通过内核检查；$\Delta_{\mathrm{FS}}=\mathrm{CCdeg}$ 是四电子 CC 度的条件性识别；`Stage13CCdegProof.lean` 的正则性、交数和 CC 度接口是显式假设。形式化位于 [`lean/Conjectures/CoupledCluster/Stage10Closure/`](../../lean/Conjectures/CoupledCluster/Stage10Closure/)，共 **33 个生产模块**：顶层 10 个模块（`CCDProjection.lean`、`CCGeneralClassificationComplete.lean`、`QuarticCCSDBifurcation.lean`、`SupportContraction.lean`、`TrivectorFrame.lean`、`TrivectorReduction.lean`、`WedgeCoordinates.lean`、`WedgeLowRank.lean`、`WedgeMinors.lean`、`Z411SupportClosure.lean`）与 `Prerequisites/` 下 23 个基础模块（覆盖 $Z(4,12)$ 零锥分类与 $E_7$ 约化、Krull 维数桥接、二次式计数、三向量正规形、五电子证书等）。总计 **620 条非私有定理声明**（含私有辅助引理共 1,438 条定理与引理声明）及 **400 个公开定义、结构与缩写**；无 `sorry`、无 `native_decide`，所有声明通过 `standard_only` 公理审计，仅依赖三条标准基础公理 `propext`、`Classical.choice`、`Quot.sound`。

**截断映射桥接（§3.5，`Stage13TruncationBridge.lean`）**：该根模块位于 `lean/Conjectures/CoupledCluster/`，已注册于 `lakefile.toml`，共 1,027 行、59 条公开定理与 29 个公开定义/缩写（合计 88 条公开声明，另有 11 条私有辅助定理）；88 条全部通过 `standard_only`，其中 87 条恰依赖 `[propext, Classical.choice, Quot.sound]`，索引 `onlyDouble` 不依赖任何公理。内容分四层：(1) 一般结论——秩 $\le4$ 激发空间上的截断映射等于指数（`psi_eq_exp`），坐标为 $(1,t,Q(t))$（`psi_coordinates`），其四激发分量的零点集即 $Z(d,v)$ 并直接接入分类（`psi_zero_locus`、`psi_classification`）；对正则序列族证明中心化序列正则、图理想射影饱和（`center_regular_of_family`、`saturated_of_family`），对任意族证明图理想的 $z_0$-饱和等于图锥消失理想（`graph_saturation_eq_vanishing`），并在补足 `FultonBridge` 与根数识别后给出解数等于 $\Delta_{\mathrm{FS}}$（`count_of_regular_family`）；(2) $Z(2,4)$——在非空 Zariski 主开集 `GenericBlock`（`blockOpen_ne_zero`、`genericBlock_iff`、`swap_generic`）上恰有 2 个互异解（`two_four_count`），完整实例化 `CCGeometry` 的四个字段（`twoFourGeometry`），无额外几何假设地证明解数等于 $\Delta_{\mathrm{FS}}=2$（`two_four_FS`）；(3) $Z(2,5)$ 与 $Z(3,6)$——在谱可分（特征多项式可分）与参考可见（`Visible`）条件下分别为 4 解与 10 解（`two_five_count`、`three_six_count`），三角见证矩阵 `triangularBlock` 同时满足两项前提（`triangular_visible`、`triangular_separable`、`small_counts`），故结论非空真；(4) $Z(4,8)$——无条件证明正则性（`four_eight_regular`）、射影饱和（`four_eight_saturated`）与闭包消失理想（`four_eight_closure`）。

**诚实边界**：`four_eight_count`（$Z(4,8)$ 的 73 解）显式以 `FultonBridge` 与解数–图度数识别为前提；四电子 $8\le n_o\le12$ 的一般 $\mathrm{CCdeg}=\Delta_{\mathrm{FS}}$ 仍逐个依赖 `CCGeometry`（FGN Conjecture 4.3）。全部前提均已证明的体系只有 $Z(2,4)$；本模块不是无条件的四电子根数定理。复核命令（已通过 `bash -n`）：

```bash
lake build Conjectures.CoupledCluster.Stage13TruncationBridge
# Stage13TruncationBridge 行数、公开定理、公开定义/缩写、私有声明（期望 1027、59、29、11）
F=lean/Conjectures/CoupledCluster/Stage13TruncationBridge.lean; \
wc -l < "$F"; \
grep -cE '^theorem ' "$F"; \
grep -cE '^(def|abbrev|structure|instance) ' "$F"; \
grep -cE '^private ' "$F"
```

内核检查的关键在于精确整数运算与显式证书：$93\cdot 2^{35}-1=3\,195\,455\,668\,223$ 由内核归约判定；秩下界由整数矩阵连同模素数（$\mathbb{Z}/10007$）右逆证书给出（`MinorCertificate`），而非作为公理断言；所有维数都落实到显式商环的 `ringKrullDim`。

**五电子方法边界与诚实边界**：Theorem 8.1–8.3 证明 $Z(5,11)$ 可约、非等维且不存在正则序列排序，但论文明确不计算超余修正后的 Segre 不变量、$\mathrm{CCdeg}(Z(5,11))$，也不计算全支撑高余秩层 $D^{\mathrm{full}}_{\ge 10}$ 的余维（Problem 1.2）；同时包含单激发（$T_1$）的全局 CCSD 截断簇（Problem 1.3）亦未解决。§3 的投影是本文临界维数证明；§5 独立给出任意域上的三向量支撑–秩三分及计数界。

---

## 五、学术意义与快速导读路线

本文解决 FGN 的四电子 CCD 完全交猜想，关键新步骤是证明 $Z(4,12)$ 的维数为 $98$，再用投影推出 $Z(4,11)$ 的维数为 $91$。任意域上的支撑–秩三分和四次优函数的标量阈值是独立结果。读者若只关注几何分类，可阅读 §1、§3、§4；若关注任意域方法，可阅读 §5；若关注真实截断映射与 CC 度接口可阅读 §3.5；若关注 CCSD 分析或形式化审计，则可分别阅读 §7 与 §10。

| 阅读目标 | 论文对应章节 | 关键声明 / 模块 |
| :--- | :--- | :--- |
| 问题背景、主结果与开放问题 | §1（pp. 2–5，Table 1 在 p. 4，Problems 1.2–1.3 在 p. 5） | Definition 1.1；Problem 1.2, 1.3 |
| 组合指标、二次式与 Krull 维数定义 | §2（p. 6） | Definition 2.1–2.2，Lemma 2.3，Remark 2.4 |
| 临界情形 $Z(4,11)$ 与 delta 和 | §3.1–§3.4（pp. 7–10，Theorems 3.1, 3.4, 3.5, 3.9，Remark 3.11） | `CCZ412NullconeClassification.lean`, `CCDProjection.lean`, `CCGeneralClassificationComplete.lean` |
| 截断映射与 CC 度接口桥接 | §3.5（pp. 10–11，Theorems 3.12–3.14，Remark 3.15） | `Stage13TruncationBridge.lean`, `Stage13CCdegProof.lean` |
| 完全交分类与洞星排除 | §4（pp. 12–14，Theorems 4.1, 4.4, 4.5） | `CCGeneralCCDBreakdown.lean` |
| 任意域支撑–秩三分与严格边距 | §5（pp. 14–15，Theorems 5.3, 5.5） | `WedgeCoordinates.lean`–`Z411SupportClosure.lean` |
| 超余交集模型与严格下降 | §6（p. 16，Theorem 6.2） | `CCGlobalCIAndExcess.lean` |
| 四次 CCSD 优函数阈值与判别式 | §7（pp. 16–18，Theorems 7.2, 7.4，Proposition 7.7） | `QuarticCCSDBifurcation.lean` |
| 五电子边界 $Z(5,11)$ | §8（pp. 18–19，Theorems 8.1–8.3） | `CCZ511NonEquidimAndPfaffian.lean`, `CCZ511SmoothAndToys.lean` |
| 讨论、形式化核验与模块索引 | §9–§10（pp. 19–22；图 2 p. 20，表 2 自 p. 21 起） | `Stage10Closure/` 全部 33 个模块与 `Stage13TruncationBridge.lean` |
