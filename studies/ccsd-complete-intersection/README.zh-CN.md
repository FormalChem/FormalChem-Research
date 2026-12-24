# CCSD 截断耦合簇代数簇的完全交分类：仿射零点集的核验证几何与五电子纤维矩阵的双整数秩证书

> **一句话核心结论**：在任意特征零的代数闭域上，对任意 $3 \le d \le v$，CCSD 截断耦合簇代数簇的仿射约化零点集 $Z_{\mathrm{CCSD}}(d,v)$ 满足期望余维完全交谓词 $\operatorname{krullDim} Z+\mathcal E=\mathcal V$（不声称原方程生成 vanishing ideal、处处局部完全交或排除非约化结构），当且仅当 $(d,v)\in\{(3,3),(3,4),(3,5),(4,4)\}$；四个正例由 $\mathrm{GL}(d)\times\mathrm{GL}(v)$ 单激发秩分层给出精确的层维数与核维数，其余情形由计数机制 $(\mathrm D)$ 或单激发关闭切片上的维数超额机制 $(\mathrm S)$ 排除；五电子纤维矩阵另有两枚 $60\times 60$ 整数秩证书（余秩 $4$ 与余秩 $6$）。全部内核锚定陈述在 Lean 4.36.0 中经内核验证，$(4,4)$ 的纤维维数、见证点光滑性与双分支分离亦已内核化；唯一未形式化的数值是 $(3,3)$ 外部报告的 $\mathrm{CCdeg}=55$。

- **英文原题**：*Complete Intersection Classification of the CCSD Truncated Cluster Variety: Kernel-Verified Geometry of the Affine Zero Locus of the Singles-and-Doubles Exponential, and Two Integral Fibre-Matrix Rank Certificates at Five Electrons*（FormalChem Collaboration, Preprint, 21 pp.）
- **论文正文**：[`main.pdf`](paper/main.pdf)（源码入口 [`main.tex`](paper/main.tex)，参考文献 [`refs.bib`](paper/refs.bib)）
- **Lean 4 形式化源码**：[`lean/Conjectures/CoupledCluster/Stage11CCSD/`](../../lean/Conjectures/CoupledCluster/Stage11CCSD/)

---

## 一、背景与问题难点

耦合簇理论把电子波函数写作 $|\Psi\rangle=e^{T}|\Phi_0\rangle$，其中 $T=T_1+T_2+\cdots$ 按激发阶数展开。截断到单激发与双激发（CCSD）后，相似变换哈密顿量投影到单、双激发行列式得到一个多项式方程组；在零振幅参考组态附近，该方程组的最低阶部分正是 $e^{T_1+T_2}$ 在各激发阶上的反对称齐次分量。保留这一部分并在特征零的代数闭域上考察，便得到刻画 CCSD 方程在参考行列式处奇异结构的仿射簇。

对 $d$ 个空穴与 $v$ 个虚自旋轨道，振幅坐标数为

$$
\mathcal{V}(d,v)\;=\;dv+\binom{d}{2}\binom{v}{2},
$$

分别对应单激发扇区 $T_1$ 与双激发扇区 $T_2$；方程数为

$$
\mathcal{E}(d,v)\;=\;\sum_{k=3}^{\min(d,v)}\binom{d}{k}\binom{v}{k}.
$$

代数几何问题是：这 $\mathcal{E}(d,v)$ 个方程是否按**期望维数** $\mathcal{V}(d,v)-\mathcal{E}(d,v)$ 相交，即 $Z_{\mathrm{CCSD}}(d,v)$ 是否为完全交。CCSD 与双激发截断 CCD 的本质差别在于单激发扇区的存在：

1. **加权齐次而非普通齐次**。取 $\mathrm{wt}(T_1)=1$、$\mathrm{wt}(T_2)=2$ 时方程是权为 $k$ 的加权齐次多项式（如 $c_2=S^2/2-D$ 同时含二次项与一次项），零点集是关于加权伸缩 $\lambda\cdot(S,D)=(\lambda S,\lambda^2D)$ 不变的加权锥，而不是普通锥，因此不能按通常方式过渡到射影簇，命题必须直接对仿射零点集陈述（第 2.1 节）。
2. **分母迫使特征为零**。指数递推除 $k+2$，分幂平方、中心坐标与纤维方程除 $2,3,4$，四次方程与二次标准形的比较产生因子 $6$；在特征 $p\le 3$ 下相应的标量消失，所得簇并非特征零对象的约化。
3. **两类失败机制的分离**。正例需要显式的轨道分层与纤维维数计算；反例则要证明期望维数被严格超过，且超额落在某个实际的不可约分支上。本文的完全交谓词是约化零点集上的期望维数等式 $\operatorname{krullDim} Z+\mathcal E=\mathcal V$，它不声称原方程生成 vanishing ideal、不声称处处局部完全交，也不排除原方程层面上的非约化结构；等式成立时约化零点集具有期望余维，其相交理论可以计算；反之若出现超额分支，期望维数的等号被破坏。

---

## 二、核心结论速览

主定理（第 3 节，定理 3.1，Lean 名称 `ccsd_complete_intersection_iff_in_four`）：设 $K$ 为特征零的代数闭域，$3\le d\le v$，则

$$
Z_{\mathrm{CCSD}}(d,v)\ \text{是完全交}
\iff (d,v)\in\{(3,3),(3,4),(3,5),(4,4)\}.
$$

等价的维数形式（定理 3.2）：$\operatorname{krullDim}(Z_{\mathrm{CCSD}}(d,v))=\mathcal{V}(d,v)-\mathcal{E}(d,v)$ 当且仅当 $(d,v)$ 属于上述四对；四对之外不仅总维数超额，而且已有某个极小素理想 $P$ 满足 $\mathcal{V}-\mathcal{E}<\operatorname{krullDim}(V(P))$（定理 3.3）。四个正例均等维；在 $(4,4)$ 处达到维数 $35$ 的两个秩层分别为单激发关闭的 CCD 簇与满秩层的闭包，两枚整数见证点处 Jacobian 秩均等于方程数 $17$，约化零点集在该处光滑且局部 Krull 维数为 $35$（定理 7.6）；两个互异的 $35$ 维极小素理想分别经过两见证点，且每个极小素理想都含于这两个层闭包之一（推论 7.5）。固定单激发振幅后的 doubles 纤维非空，Krull 维数等于 $\dim\ker\mathrm{ins}(S)-1$，按 $\operatorname{rank}S=0,\dots,4$ 依次为 $35,26,22,19,19$（定理 6.5）。

| $(d,v)$ | $\mathcal{V}$ | $\mathcal{E}$ | $\dim=\mathcal{V}-\mathcal{E}$ | 判定 | 机制或精确不变量 |
|---|---|---|---|---|---|
| $(3,3)$ | $18$ | $1$ | $17$ | 完全交 | 不可约三次超曲面；秩层维数 $9,13,16,17$；理想为素理想 |
| $(3,4)$ | $30$ | $4$ | $26$ | 完全交 | 关联簇；秩层维数 $18,21,24,26$ |
| $(3,5)$ | $45$ | $10$ | $35$ | 完全交 | 关联簇；秩层维数 $30,31,33,35$ |
| $(4,4)$ | $52$ | $17$ | $35$ | 完全交 | 二次纤维；秩层维数 $35,33,34,34,35$；核维数 $36,27,23,20,20$；Hessian 秩 $\ge 12$ |
| $(4,5)$ | $80$ | $45$ | $35$ | 非完全交 | 机制 $(\mathrm S)$，保证超额 $\ge 20$ |
| $(4,6)$ | $114$ | $95$ | $19$ | 非完全交 | 机制 $(\mathrm S)$，保证超额 $\ge 56$ |
| $(3,6)$–$(3,12)$ | — | — | — | 非完全交 | 机制 $(\mathrm S)$，保证超额 $2,14,32,57,90,132,184$ |
| $(4,7)$ | $154$ | $175$ | $-21$ | 排除 | 机制 $(\mathrm D)$，$\mathcal{E}>\mathcal{V}$ |
| $(5,5)$ | $125$ | $126$ | $-1$ | 排除 | 机制 $(\mathrm D)$，$\mathcal{E}>\mathcal{V}$（最小超定对，裕度恰为 $1$） |
| $(5,6)=Z(5,11)$ | $180$ | $281$ | $-101$ | 排除 | 机制 $(\mathrm D)$，$\mathcal{E}>\mathcal{V}$（五电子边界） |

正例的层维数由两条精确恒等式封闭给出（第 6 节）：当 $d=3$ 时，记 $r=\operatorname{rank}S$，

$$
\operatorname{rank}\mathrm{inc}(S)=\binom{v}{3}-\binom{v-r}{3},
\qquad
\operatorname{krullDim}\bigl(\mathrm{Stratum}_r(3,v)\bigr)=\beta_3(v,r)=rv+(3-r)r+3\binom{v}{2}-\binom{v}{3}+\binom{v-r}{3};
$$

当 $d=v=4$ 时，记 $y=S^2/6-D$、$a=S^2/2$，纤维方程（定理 6.3）为

$$
(S,D)\in Z_{\mathrm{CCSD}}(4,4)\iff y\in\ker\mathrm{ins}(S)\ \text{且}\ 9\langle y,y\rangle=2\langle a,a\rangle,
$$

由此 $\dim\ker\mathrm{ins}(S)=20+\delta(r)$，其中 $\delta(0)=16,\ \delta(1)=7,\ \delta(2)=3,\ \delta(r)=0\ (r\ge 3)$，且层维数 $\beta_4(r)=4r+(4-r)r+(19+\delta(r))$。五电子问题（第 9 节，定理 9.1、9.2）的纤维矩阵 $B(x)\in M_{60}(\mathbb Z)$ 在基轨迹 $Z_{410}$ 上有两个整数点：$X_0$ 含 $56\times 56$ 主子式恰为 $1$ 且 $\operatorname{rank}_{\mathbb Q}B(X_0)=56$（余秩 $4$）；$X_6$ 含 $54\times 54$ 主子式恰为 $1$ 且 $\operatorname{rank}_{\mathbb Q}B(X_6)=54$（余秩 $6$）。

---

## 三、证明主线：四个代数几何机制

```mermaid
flowchart TD
    A["CCSD 截断耦合簇代数簇 Z_CCSD(d,v)"] --> B["加权齐次结构 (wt T1=1, wt T2=2)"]
    A --> C["反例方向: 按 V-E 符号分流"]

    C --> D["机制 (D): E > V (如 (5,5): 126 > 125)"]
    C --> E["机制 (S): 单激发关闭切片 {S=0} 交 Z_CCSD = Z_CCD"]
    E --> F["组合不等式 dv < C(d,3)C(v,3) 与 C(d,3)C(v,3)+C(d,4)C(v,4) <= E"]
    F --> G["严格超额 >= C(d,3)C(v,3) - dv > 0 (推论 5.6)"]

    B --> H["正例方向: GL(d) x GL(v) 作用与秩分层 Stratum_r"]
    H --> I["d=3: 关联簇 ins(S)D=0, 精确纤维秩与层维数 beta_3"]
    H --> J["d=v=4: 二次纤维 9⟨y,y⟩ = 2⟨a,a⟩ 在 ker ins(S) 中, 层维数 beta_4"]
    I --> K["上界 + 原点 Krull 下界 => 完全交 (3,3),(3,4),(3,5),(4,4)"]
    J --> K
```

1. **加权齐次分层与 $d=3$ 的关联簇约化**（第 5.1、6.2 节）。单激发关闭切片 $\{S=0\}$ 上，$Z_{\mathrm{CCSD}}\cap\{S=0\}=Z_{\mathrm{CCD}}$ 恰由 $D\wedge D=0$ 切出（命题 5.1）。当 $d=3$ 时，$D\mapsto S^2/6-D$ 是多项式环的对合自同构，把三次方程化为双线性方程 $S\wedge D=0$，于是 $Z_{\mathrm{CCSD}}(3,v)$ 同构于关联簇 $\{(S,D):\mathrm{ins}(S)D=0\}$；插入映射秩（$\operatorname{rank}\mathrm{inc}(S)$）与核维数满足精确恒等式，层维数 $\beta_3(v,r)$ 由此封闭给出（定理 6.2）。

2. **$d=v=4$ 的二次纤维与 Hessian 秩**（第 6.3 节）。此时十六个三次方程等价于 $y\in\ker\mathrm{ins}(S)$，唯一的四次方程化为线性空间内的一条仿射二次方程 $9\langle y,y\rangle=2\langle a,a\rangle$。核上限制 Hessian 的秩至少为 $12$（特别地该限制二次型不恒为零），因此二次方程恒切掉恰好一维；三空穴湮灭子估计给出上界，显式整数纤维证书（规模 $36,27,23,20,20$）给出下界，两侧夹逼出精确核维数与 Hessian 秩下界 $12$（定理 6.4、6.6）；纤维非空性与纤维维数等式 $\operatorname{krullDim}(F_S)+1=\dim\ker\mathrm{ins}(S)$ 见定理 6.5。

3. **正例的双边维数夹逼**（第 7 节）。原点 Krull 下界 $\mathcal{V}\le\operatorname{krullDim}Z_{\mathrm{CCSD}}+\mathcal{E}$（定理 7.1）对一切 $(d,v)$ 成立；上界由形式化的一般点超越次数估计给出，按 $r=\operatorname{rank}S$ 分层取最大值。$(3,3)$ 的唯一定义方程不可约从而理想为素理想（定理 7.2）；$(3,4)$、$(3,5)$ 的纤维线性、估计精确（定理 7.3）；$(4,4)$ 因二次型恒切一维而最大值仍为 $35$（定理 7.4），两个顶层由光滑点见证（定理 7.6），所有极小素理想落在两层闭包之一并由 `cubicDet` 分离出两个互异 $35$ 维极小素理想；单激发关闭的 $Z_{\mathrm{CCD}}(4,4)$ 为 $36$ 维切片中的非退化二次锥故不可约，而全秩层闭包含有至少一个不在 $Z_{\mathrm{CCD}}(4,4)$ 中的不可约分支（推论 7.5），但不对全秩层闭包是否不可约或分支总数作断言（注 7.7）。

4. **反例的双机制穷尽**（第 5.1、8 节）。若 $\mathcal{E}>\mathcal{V}$，机制 $(\mathrm D)$ 由 $\operatorname{krullDim}\ge 0$ 一行排除；否则在单激发关闭切片上仅需 $dv+\binom{d}{4}\binom{v}{4}$ 个方程即可切出 $Z_{\mathrm{CCD}}$，配合组合引理 $\binom{d}{3}\binom{v}{3}+\binom{d}{4}\binom{v}{4}\le\mathcal{E}$ 与 $dv<\binom{d}{3}\binom{v}{3}$，得严格超额 $\ge\binom{d}{3}\binom{v}{3}-dv>0$（定理 5.3、引理 5.4–5.5、推论 5.6）。该下界仅证明期望维数被超过，不给出四对之外簇的精确维数或分支数（注 5.7、问题 11.1）。两个机制按 $\mathbb Z$ 上的组合不等式成立：计数机制 $(\mathrm D)$ 完全不依赖域的特征，超额机制 $(\mathrm S)$ 的算术部分也与域无关；但 singles-off 切片恒等式需要 $2$ 可逆（Lean 的 `ccsd_singles_off_eq_ccd` 带 `[CharZero K]` 且证明使用 $(2:K)\ne0$），分支存在还需代数闭性，因此完整负方向目前仍在 `[CharZero K]` 与 `[IsAlgClosed K]` 下陈述。推广到正特征 $p$ 时，应分别考察 $p=2$ 的切片退化以及其他小特征下的正例，而不是预设负方向已全部保留（问题 11.2）。

---

## 四、Lean 4 形式化与信任边界

形式化位于 `lean/Conjectures/CoupledCluster/Stage11CCSD/`，固定于 `leanprover/lean4:v4.36.0` 与 Mathlib v4.36.0（引用 Lean4、Mathlib2020），共 **43 个模块、5916 行、394 条非私有顶层声明**（含 11 条带 `@[simp]` 属性的定理；另有 57 条私有辅助声明）；第 10 节（表 2）给出模块布局，第 11.2 节（表 5）汇总四个正例的认证不变量，第 11.3 节（表 6）给出声明索引。内核验证清单如下：

- **公理审计**：无 `sorry`、无 `admit`、无自定义 `axiom`、无 `native_decide`；全部可判定步骤使用内核求值的 `decide +kernel` 或标准 `decide`（绝不使用编译期绕过内核的 `native_decide`）；`Audit.lean` 对覆盖各论证层的 36 条关键声明执行 `#print axioms`，全部报告为恰好 `[propext, Classical.choice, Quot.sound]`；`LocalGeometryBridge.lean` 的 24 条非私有声明经同一命令检查，也全部恰好报告这三条公理；不存在编译代码信任路径或外部实现。
- **声明的精确范围**：全部陈述针对约化仿射概形 $\operatorname{Spec}K[\mathrm{Var}]/I$（注 1.2），维数即仿射 Krull 维数；完全交谓词仅指 $\operatorname{krullDim}Z+\mathcal E=\mathcal V$，不声称原方程生成 vanishing ideal、处处局部完全交或无非约化分量；对象是加权齐次方程的仿射零点集，而非射影簇。
- **特征零假设**：所有维数论陈述携带 `[CharZero K]`，分类定理恰好收集 `[Field K]`、`[CharZero K]`、`[IsAlgClosed K]` 三条假设；分母 $2,3,4,6$ 的可逆性是正例与纤维方程的需要，反例中的计数 $(\mathrm D)$ 不依赖域，$(\mathrm S)$ 的 singles-off 切片恒等式需 $2$ 可逆、分支存在需代数闭性，完整负方向目前在 `[CharZero K]` 下陈述。少数不依赖该假设的声明在源码中标注 `omit [CharZero K]`（如 `ccsd_33_ideal`、`ccsd_excess_of_singles_off`）。
- **未断言的内容与外部数值**：四对之外不声称任何精确维数或分支数；除 $(3,3)$ 外不声称不可约性；Lean 开发不计算任何 CCSD 簇的耦合簇根数 $\mathrm{CCdeg}$ 或形式 Fulton–Segre delta 和（正文仅转述外置预解式对 $(3,3)$ 报告的 $\mathrm{CCdeg}=55$，未在 Lean 内核形式化）；不给出正则序列或 Gröbner 基陈述；不处理正特征；五电子情形仅止于余秩 $4,6$ 两枚证书（问题 9.3、11.1、11.2）。此前版本列为 paper-only 的三项 $(4,4)$ 推导现已由 `LocalGeometryBridge.lean` 内核验证：(i) 纤维非空（`ccsd_44_fibre_nonempty`）且 $\operatorname{krullDim}(F_S)+1=\dim\ker\mathrm{ins}(S)$（`ccsd_44_fibre_codimension`、`ccsd_44_fibre_dimension`），由于纤维非空，这里的 `krullDim` 不是空集约定下的退化值；(ii) 两枚见证点处 Jacobian 核维数 $52-17=35$（`ccsd_44_tangent_dim`）、`Algebra.IsSmoothAt`、相对维数 $35$ 的标准光滑邻域与局部 Krull 维数 $35$，原方程商环与约化坐标环各有一版（`ccsd_44_jacobian_criterion`、`ccsd_44_reduced_jacobian_criterion`、`ccsd_44_witness_geometry`），其中 `ccsd_44_local_dimension` 只用到完全交性质与全局维数 $35$，不依赖光滑性；(iii) 分支定位 `ccsd_44_component_location` 与经 `cubicDet` 分离的两个互异 $35$ 维极小素理想 `ccsd_44_two_components`。本模块只证明**至少**两个分支，不由其单独推出“恰好两个不可约分支”；`Stage12CCdeg/Irreducible.lean` 中同名声明 `ccsd_44_two_components` 是另一陈述，不属于 `Stage11CCSD`，本文不使用。第 10 节表中唯一剩余的外部值是 $(3,3)$ 的 $\mathrm{CCdeg}=55$，由外部预解式计算报告，未在 Lean 中形式化。
- **精确整数秩证书**：定理 9.1、9.2（`z511_rank_B_ge_56_witness`、`z511_corank6_rank_B_ge_54_witness`）在基轨迹 $Z_{410}$（由 15 条十八项乘积的分幂平方关系 $q_i$ 切出）上各给一个整数点，以结构化行列式为一证书（`MinorCertificate`）给下界，以显式整数零空间给上界，两侧相等且不含浮点或外部计算。声明名称带后缀 `ge` 是证明策略先得下界的痕迹，其陈述本身是精确秩等式，不含不等式。
- **算法与审计的可复现性**：表 1 的分类总表与小对表格中的数值均由 $\mathcal{V},\mathcal{E}$ 的闭式有限算术得到，分类所依赖的每个值同时在库内由内核 `decide` 核验（如 `card_var`、`card_eqIndex`、`ranks34`、`ranks35`、`ranks44`）；审计脚本还将论文引用的每个 Lean 名称与 43 个模块逐行比对，限定名按末段解析。复核命令（已通过 `bash -n`）：

```bash
lake build Conjectures.CoupledCluster.Stage11CCSD.Complete
# 模块数、行数、非私有/私有声明数与 LocalGeometryBridge 公开声明数（期望 43、5916、394、57、24）
D=lean/Conjectures/CoupledCluster/Stage11CCSD; \
ls "$D"/*.lean | wc -l; \
cat "$D"/*.lean | wc -l; \
cat "$D"/*.lean | grep -cE '^(@\[[^]]*\] )?(theorem|lemma|def|abbrev|instance|structure) '; \
cat "$D"/*.lean | grep -cE '^private (theorem|lemma|def|abbrev|instance|structure) '; \
grep -cE '^(theorem|lemma|def|abbrev|instance|structure) ' "$D"/LocalGeometryBridge.lean
```

---

## 五、学术意义与快速导读路线

该结果把 Faulstich–Oster（2024）与 Faulstich–Galgano–Neuhaus–Portakal（2026）开启的耦合簇代数簇代数几何研究推进到单激发与双激发完整模型：与伴随论文对 CCD 截断的六对完全交 $\{(4,4),(4,5),(4,6),(4,7),(4,8),(5,5)\}$ 相比，CCSD 的完全交窗口更小且起点更低（$(3,3)$ 起），两者互不包含；CCD 的关键情形 $(4,7)$ 在 CCSD 中因 $\mathcal{E}=175>\mathcal{V}=154$ 被计数直接排除；CCSD 的失败机制完全是初等的计数与切片超额，而不依赖三向量支持–秩三分法。方法上，加权的 $\mathrm{GL}(d)\times\mathrm{GL}(v)$ 秩分层与显式整数证书给出了一个可复用的“分层维数 + 双边夹逼”范式，对加权簇的完全交判定尤为直接。

| 阅读目标 | 推荐章节与页码（21 页 `main.pdf`） | 关键图表 / 对应 Lean 模块 |
|---|---|---|
| 15 分钟把握主定理与分类总表 | 摘要（p. 1）、第 3 节（pp. 5–6）：定理 3.1–3.4、表 1 | 表 1（p. 5）；`Classification.lean` |
| 理解加权齐次与特征零约定 | 第 2 节（pp. 4–5）：定义 2.1、定理 2.2 | `Equations.lean`、`Components.lean` |
| 精读反例的双机制与组合不等式 | 第 5 节（pp. 7–8）：命题 5.1、定理 5.3、引理 5.4–5.5、推论 5.6 | `Singles.lean`、`Negative.lean`、`Complete.lean` |
| 精读秩分层与 $d=3$、$(4,4)$ 的精确层维数 | 第 6 节（pp. 8–11）：定理 6.2–6.6 | `Strata.lean`、`StratumLower.lean`、`FibreRanks.lean`、`Quadric.lean`、`LocalGeometryBridge.lean` |
| 精读正例维数夹逼、双分支与光滑见证 | 第 7–8 节（pp. 11–13）：定理 7.1–7.4、推论 7.5、定理 7.6、注 7.7 | `SmallThree.lean`、`Cubic.lean`、`Smooth.lean`、`LocalGeometryBridge.lean` |
| 五电子 $60\times 60$ 纤维矩阵的两枚整数秩证书 | 第 9 节（pp. 14–15）：定理 9.1–9.2、问题 9.3（p. 15） | `Fiber.lean`、`Minor.lean`、`Z511X0.lean`、`Z511X6.lean` |
| 形式化审计、模块布局与开放问题 | 第 10–11 节（pp. 15–21）：表 2（p. 16）、表 3（p. 19）、表 4（pp. 17–18）、图 2（p. 20）、表 5（p. 19）、表 6（p. 21） | `Audit.lean`、`LocalGeometryBridge.lean` |
