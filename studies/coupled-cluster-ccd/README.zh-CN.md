# 截断耦合簇簇流形的完全交分类：CCD 与 CCSD 的统一核验证几何

> **一句话核心结论**：在统一的轨道/占据空间 $(d,n)$（$v=n-d$）与截断映射框架下，本文给出 CCD 与 CCSD 两类截断耦合簇仿射簇的完全交分类、秩障碍与精确整数证书。CCD 在全部 $4\le d\le v$ 上满足期望维数完全交条件 $\operatorname{krullDim} Z_{\mathrm{CCD}}(d,n)=N-M$ 当且仅当 $(d,n)\in\{(4,8),(4,9),(4,10),(4,11),(4,12),(5,10)\}$；临界情形 $Z_{\mathrm{CCD}}(4,11)$ 无条件满足维数 $91=126-35$，形式 Fulton–Segre 和为 $93\cdot 2^{35}-1=3\,195\,455\,668\,223$（作为 CC 度为 FGN Conjecture 4.3 的条件预测）；CCSD 在任意特征零代数闭域上、全部 $3\le d\le v$ 上满足期望余维完全交谓词 $\operatorname{krullDim} Z+\mathcal E=\mathcal V$ 当且仅当 $(d,n)\in\{(3,6),(3,7),(3,8),(4,8)\}$。所有核验证代数结论在 Lean 4.36.0 / Mathlib v4.36.0 中检查，仅依赖三条标准公理；条件性几何识别与外部数值均在正文显式标注。

- **英文原题**：*Complete Intersection Classification of Truncated Coupled-Cluster Varieties: A Unified Kernel-Verified Geometry of CCD and CCSD, Rank Obstructions, and Exact Certificates*
- **论文全文**：[`main.pdf`](paper/main.pdf)（48 页）· [`main.tex`](paper/main.tex) · [`references.bib`](paper/references.bib)
- **合并说明**：本文由两篇 FormalChem 预印本 **aiXiv:2612.09686（CCD）** 与 **aiXiv:2612.09687（CCSD）** 深度合并重写而成；合并前快照保存在标签 `v3.1-pre-consolidation-archive`。原 `studies/ccsd-complete-intersection/` 目录保留为只读源研究快照，本目录为权威版本。
- **Lean 4 形式化源码**：
  - CCD：[`lean/Conjectures/CoupledCluster/Stage10Closure/`](../../lean/Conjectures/CoupledCluster/Stage10Closure/)（33 个生产模块）· [`Stage13CCdegProof.lean`](../../lean/Conjectures/CoupledCluster/Stage13CCdegProof.lean) · [`Stage13TruncationBridge.lean`](../../lean/Conjectures/CoupledCluster/Stage13TruncationBridge.lean)
  - CCSD：[`lean/Conjectures/CoupledCluster/Stage11CCSD/`](../../lean/Conjectures/CoupledCluster/Stage11CCSD/)（43 个模块）

---

## 一、统一框架与问题难点

本文围绕耦合簇（coupled-cluster, CC）理论中两类截断构造展开：

- 取 $d$ 个占据（空穴）自旋轨道、$n$ 个总自旋轨道、$v=n-d$ 个虚自旋轨道，并固定参考分解 $V=K^d\oplus K^v$。
- 占据子空间构成 Grassmannian $\mathrm{Gr}(d,V)$，其 Plücker 嵌入为 $\iota(W)=[\Lambda^d W]$；在参考图卡上，$d$ 平面由 $d\times v$ 的单激发矩阵 $S$ 表示，其极大子式为 Plücker 坐标。CCSD 中的秩分层正是 Schubert 分层的交：秩 $r$ 层经行/列空间映到 $\mathrm{Gr}(r,d)\times\mathrm{Gr}(r,v)$，维数为 $r(d+v-r)=rv+(d-r)r$（Lemma 2.1）。
- 激发空间 $E_k=\Lambda^k K^d\otimes\Lambda^k K^v$，$\dim E_k=\binom{d}{k}\binom{v}{k}$。对截断阶 $\sigma\in\{2,1+2\}$，截断映射 $\Psi_\sigma$ 是 $e^{T_\sigma}$ 到保留激发阶的投影；$Z_\sigma(d,n)$ 为其阶数 $\ge3$ 分量的公共零点集。
  - **CCD（$\sigma=2$）**：$\Psi_2(D)=(1,D,Q_2(D))$，$Q_2=\pi_4 e^{T_2}|\Phi_0\rangle$ 为二次式；变量数 $N=\binom{d}{2}\binom{v}{2}$，方程数 $M=\binom{d}{4}\binom{v}{4}$。
  - **CCSD（$\sigma=1+2$）**：由 Koszul 乘积递推 $c_{k+2}=\frac{1}{k+2}[(S\wedge c_{k+1})-2(D\wedge c_k)]$，$c_2=S^2/2-D$，变量数 $\mathcal V=dv+\binom{d}{2}\binom{v}{2}$，方程数 $\mathcal E=\sum_{k=3}^{\min(d,v)}\binom{d}{k}\binom{v}{k}$。
- 加权齐次性：$\mathrm{wt}(S)=1,\ \mathrm{wt}(D)=2$。CCD 二次式为普通二次齐次，零点是普通锥；CCSD 方程 $c_k$ 为权 $k$ 的加权齐次，仅在加权伸缩 $\lambda\cdot(S,D)=(\lambda S,\lambda^2D)$ 下不变，因此必须在仿射零点集上陈述完全交谓词。第 2.3 节还给出普通/加权齐次化与图嵌入 $V_Q,V_{\{2\}},H,V_P$ 记号。
- 完全交谓词**仅指约化零点集的期望维数等式**：CCD 为 $\operatorname{krullDim}_N Z_{\mathrm{CCD}}=N-M$，CCSD 为 $\operatorname{krullDim} Z_{\mathrm{CCSD}}+\mathcal E=\mathcal V$；不声称原方程生成 vanishing ideal、构成正则序列、坐标环作为概形约化或处处局部完全交。

主要难点：
1. **CCD 临界情形 $Z_{\mathrm{CCD}}(4,11)$**：$126$ 个变量、$35$ 个二次式，直接分类七维三向量轨道正规形繁琐且不能直接给 Krull 维数；本文改为先证明锚点 $Z_{\mathrm{CCD}}(4,12)$（$168$ 变量、$70$ 二次式）维数为 $98$，再用投影下界推出 $91$。
2. **CCD 负方向**：需要覆盖全部 $(d,n)$（$v=n-d$）的算术判据；洞星子空间给精确乘积判据 $d(d-3)(v-2)(v-3)>144$，唯一例外 $(d,n)=(5,11)$（即 $(d,v)=(5,6)$）用显式有理点、Syzygy/Jacobian 证书与 Rabinowitsch 型极小素理想排除。
3. **CCD 与 FGN Conjecture 2.8 的关系**：FGN 区分朴素齐次图零点集 $V_Q$ 与图像闭包 $V_{\{2\}}$；本文不预设 $V_Q=V_{\{2\}}$，而是从 FGN 的余维条件 $\operatorname{codim}_H V_P=M$ 出发用 Krull 高度与 Cohen–Macaulay 论证推出 $V_Q=V_{\{2\}}$、高度 $M$ 与无混性，并明确区分仿射期望维数谓词与齐次余维条件；该等价论证是经典代数几何论证，不是单独的 Lean 声明。
4. **CCSD 的加权与非普通齐次结构**：分母 $2,3,4,6$ 迫使特征为零；正方向需要显式的 $\mathrm{GL}(d)\times\mathrm{GL}(v)$ 单激发秩分层与精确纤维维数；反方向由计数机制 (D)（$\mathcal E>\mathcal V$）与单激发关闭切片超额机制 (S)（$\{S=0\}\cap Z_{\mathrm{CCSD}}=Z_{\mathrm{CCD}}$）穷尽。
5. **五电子边界的双面性**：CCD 在 $(5,11)$ 是任意特征零域上可约、无正则排序的几何障碍，且在 $\mathbb C$ 上非等维（分量维数类型 $80$ 与 $79$）；CCSD 在 $(5,11)$ 已被计数 $\mathcal E=281>180=\mathcal V$ 排除，但同一个 $60\times60$ 纤维矩阵的余秩层仍值得记录两枚精确整数秩证书。

---

## 二、核心结论速览

| 部分 | 结果 | 精确内容 | 页码 |
| :--- | :--- | :--- | :--- |
| 统一框架 | 记号与谓词 | $(d,n)$ 轨道/占据空间、Grassmannian/Plücker、截断映射 $\Psi_\sigma$、加权齐次/齐次化、Krull 谓词与等维引理 | pp. 6–9 |
| Part I（CCD） | 临界情形 | $\operatorname{krullDim}_{126}Z_{\mathrm{CCD}}(4,11)=91=126-35$，无条件 | Theorem 3.9, p. 12 |
| Part I（CCD） | 形式 Fulton–Segre 和 | $\Delta_{\mathrm{FS}}(Z_{\mathrm{CCD}}(4,11))=93\cdot2^{35}-1=3\,195\,455\,668\,223$ | Theorem 3.13, p. 14 |
| Part I（CCD） | 完全交分类 | $\operatorname{krullDim}_N Z_{\mathrm{CCD}}=N-M\iff (d,n)\in\{(4,8),(4,9),(4,10),(4,11),(4,12),(5,10)\}$ | Theorem 3.24, p. 17 |
| Part I（CCD） | 无分类支撑–秩三分 | 任意域、$\dim V=7$：$\operatorname{supp}\in\{3,5,\ge6\}$，无支撑 $4$；$\operatorname{rank}\psi_\omega\in\{6,10,\ge12\}$；边距 $61<62$ | Theorems 3.28, 3.30, pp. 19–20 |
| Part I（CCD） | 五电子边界 | 任意特征零域上 $Z_{\mathrm{CCD}}(5,11)$ 可约；在 $\mathbb C$ 上分量维数类型 $80$ 与 $79$；无正则序列排序 | Theorems 3.35–3.37, pp. 21–22 |
| Part I（CCD） | 四次 CCSD 优函数阈值 | $\varphi$ 严格凸，唯一 $r^\ast$；$\exists r\ge0,\ \varphi(r)<0\iff\beta_0<\beta_{\mathrm{crit}}$；$\le0$ 对应弱不等号 | Theorems 3.40, 3.42, pp. 22–23 |
| Part II（CCSD） | 完全交分类 | 任意特征零代数闭域、$3\le d\le v$：$\operatorname{krullDim}Z+\mathcal E=\mathcal V\iff(d,n)\in\{(3,6),(3,7),(3,8),(4,8)\}$ | Theorem 4.5, p. 25 |
| Part II（CCSD） | 精确秩分层与纤维 | $d=3$：$\beta_3(v,r)$ 闭式，$(3,7):[18,21,24,26]$，$(3,8):[30,31,33,35]$，$(3,6):[9,13,16,17]$；$(4,8)$：核维数 $36,27,23,20,20$，Hessian 秩 $\ge12$，层维数 $35,33,34,34,35$，纤维维数 $35,26,22,19,19$ | Theorems 4.17, 4.19–4.21, pp. 29–31 |
| Part II（CCSD） | 局部几何与双分支 | 两枚 Jacobian 秩 $17$ 的光滑见证点，局部 Krull 维数 $35$；至少两个 $35$ 维极小素理想（不断言恰好两个） | Corollary 4.25, Theorem 4.26, pp. 32–33 |
| Part II（CCSD） | 五电子整数秩证书 | $B(X_0)$ 有 $56\times56$ 行列式为 $1$ 主子式且秩 $56$（余秩 $4$）；$B(X_6)$ 有 $54\times54$ 行列式为 $1$ 主子式且秩 $54$（余秩 $6$）；同一证书推广到任意特征零域 $K$ | Theorems 4.29–4.30, Prop. 4.31, pp. 34–35 |
| Part III | 统一对比 | 同一 $(d,n)$ 网格上 CCD 与 CCSD 的 $N,M,\dim,\mathcal V,\mathcal E,\dim$、完全交/非完全交状态与 Lean 声明锚点 | Tables 3–4, pp. 36–37 |

**CCD 主公式**：
$$Z_{\mathrm{CCD}}(d,n)\text{ 为期望维数完全交}\iff \operatorname{krullDim}_{N}(Z_{\mathrm{CCD}}(d,n))=N-M,$$
$$\Delta_{\mathrm{FS}}(Z_{\mathrm{CCD}}(d,n))=\sum_{k=0}^{N}\Delta(\sigma_M)(k)=(N-M+2)2^{M}-1.$$

**CCSD 主公式**：
$$Z_{\mathrm{CCSD}}(d,n)\text{ 为期望余维完全交}\iff \operatorname{krullDim}(Z_{\mathrm{CCSD}}(d,n))+\mathcal E=\mathcal V,$$
$$\operatorname{krullDim}(\operatorname{Stratum}_r(3,v))=\beta_3(v,r)=rv+(3-r)r+3\binom{v}{2}-\binom{v}{3}+\binom{v-r}{3},$$
$$\beta_4(r)=4r+(4-r)r+(19+\delta(r)),\quad \delta(0)=16,\ \delta(1)=7,\ \delta(2)=3,\ \delta(r)=0\ (r\ge3).$$

对四电子 CCD，$\Delta_{\mathrm{FS}}=\mathrm{CCdeg}$ 是条件性识别（FGN Conjectures 4.2–4.3）；FGN 给出 $n_o\le10$ 数值结果，$Z_{\mathrm{CCD}}(4,11)$ 与 $Z_{\mathrm{CCD}}(4,12)$ 的 CC 度仍是其 Conjecture 4.3 的预测。五电子 CCD 行仅为形式上和。CCSD 的四个完全交对只由维数认证，不计算任何 CCSD 簇的 $\mathrm{CCdeg}$。

---

## 三、证明主线

1. **CCD 临界情形：锚点 $Z_{\mathrm{CCD}}(4,12)$ 与投影**（§3.2, pp. 10–14）。先无条件证明 $Z_{\mathrm{CCD}}(4,12)$ 维数 $98$：用 $\Lambda^4\mathbb C^8$ 的 $94$ 个零锥轨道、$E_7$ 约化、Chevalley 切片与边界次式切线界得到 $\dim R_k\le 3k$ 与 $\dim\mathcal I\le83$；经 Lemma 3.6 线性迁移到 CCD 坐标。再加入第八个虚指标，把 $168$ 变量拆成 $126+42$、$70$ 二次式拆成 $35+35$；避开新指标的 $35$ 个方程在连接点消失（Lemma 3.7），其余 $35$ 个对新变量仿射线性，纤维维数至少 $42-35=7$，故 $\operatorname{krullDim}_{126}Z_{\mathrm{CCD}}(4,11)+7\le98$（Theorem 3.8）。上下界夹出 $91$（Theorem 3.9）；Lemma 3.12 给出 $\Delta(\sigma_r)(k)=2^{\min(k,r)}$ 与 $\sum_{k=0}^{m}\Delta(\sigma_r)(k)=(m-r+2)2^r-1$，得到形式 Fulton–Segre 和。
2. **CCD 完全交分类与洞星判据**（§3.4, pp. 15–18）。六个正例：$Z_{\mathrm{CCD}}(4,8),(4,9),(4,10),(5,10)$ 由权/初始单项式与分块秩界（Theorem 3.20），$Z_{\mathrm{CCD}}(4,11),(4,12)$ 由临界情形与锚点。负方向：固定一个洞指标、只保留含该洞的洞对，得到维数 $(d-1)\binom{v}{2}$ 的线性子空间（Lemma 3.21）；与 $N-M$ 比较化为精确乘积不等式 $d(d-3)(v-2)(v-3)>144$（Lemma 3.22），恰在六对与例外 $(d,n)=(5,11)$（即 $(d,v)=(5,6)$）之外成立；$(5,11)$ 由五电子定理排除。
3. **FGN Conjecture 2.8 的齐次完全交解读**（§3.4.3, pp. 18）。定义 $V_Q=V(Q_\alpha(x)-x_0y_\alpha)$、$H=\{x_0=0\}$、$V_P=V_Q\cap H$ 与图闭包 $V_{\{2\}}$。先得 $\dim V_P=\dim Z_{\mathrm{CCD}}+M-1$，故 $\operatorname{codim}_H V_P=N-\dim Z_{\mathrm{CCD}}$，从而 FGN 条件 $\operatorname{codim}_H V_P=M$ 与仿射等式 $\operatorname{krullDim}_N Z=N-M$ 等价。在此条件下，由 Krull 高度界知每个不可约分量维数 $\ge N$，不可能含于维数 $N-1$ 的 $V_P$；每个分量与图卡相交，图卡是 $\mathbb A^N$ 的闭子集且维数为 $N$，故分量等于 $V_{\{2\}}$，于是 $V_Q=V_{\{2\}}$ 且齐次理想高度 $M$、为完全交理想并无混。**这里没有预设 $V_Q=V_{\{2\}}$，也没有混淆两种完全交条件**；正文明确标注这是经典论证而非独立 Lean 声明。
4. **CCD 支撑–秩三分与超额模型**（§3.5–3.6, pp. 19–21）。任意域上通过各向同性剪切把三向量化到约化坐标，证明支撑维数只能 $3,5,\ge6$（无 $4$）、楔积映射秩 $6,10,\ge12$，边距 $\le61<62$；该结果独立于维数证明。形式超额模型给出 delta 和严格下降 $(m-b+1)T$，但不与真实五电子概形比较。
5. **CCD 五电子边界**（§3.7, pp. 21–22）。$Z_{\mathrm{CCD}}(5,11)$（即 $(d,n)=(5,11)$，$v=6$）有 $N=150,M=75$。利用 $5\times75$ Syzygy 矩阵与 $75\times150$ Jacobian 的秩不等式 $\operatorname{rank}\mathrm{Syz}+\operatorname{rank}J\le75$，结合显式有理点 $p_{\mathrm{full}},p_{H4}$ 证明在任意特征零域上可约；在 $\mathbb C$ 上，三个光滑见证点给出分量维数类型 $80$ 与 $79$；$p_{\mathrm{full}}$ 的 $5\times5$ Syzygy 主子式与 Rabinowitsch 型论证给出 $\operatorname{krullDim}_{150}\ge80>75$，从而无正则序列排序。
6. **CCSD 秩分层与正方向**（§4.5–4.6, pp. 28–33）。$\mathrm{GL}(d)\times\mathrm{GL}(v)$ 作用与对角正规形把 $Z_{\mathrm{CCSD}}$ 按 $r=\operatorname{rank}S$ 分层。$d=3$ 时经 $D\mapsto S^2/6-D$ 对合自同构化为关联簇 $\mathrm{ins}(S)D=0$，纤维维数精确；$(4,8)$ 时三次方程等价于 $y=S^2/6-D\in\ker\mathrm{ins}(S)$，四次方程化为一个仿射二次方程 $9\langle y,y\rangle=2\langle a,a\rangle$，限制 Hessian 秩一致 $\ge12$ 保证恰切掉一维；三空穴湮灭子给上界、显式整数纤维证书给下界，夹出核维数 $36,27,23,20,20$ 与纤维维数 $19+\delta(r)$。正方向用原点 Krull 下界（Lemma 2.5）与一般点超越次数上界（式 (4.11)）夹逼；$(3,6)$ 的唯一定义方程不可约且理想为素理想；$(3,7),(3,8)$ 纤维线性；$(4,8)$ 二次纤维切一维故上界仍 $35$。
7. **CCSD 反方向双机制**（§4.4, pp. 27–28）。机制 (D)：$\mathcal E>\mathcal V$ 由 $\operatorname{krullDim}\ge0$ 一行排除（如 $(5,10)$ 裕度恰 $1$，$(5,11)$ 即五电子边界）。机制 (S)：单激发关闭切片上只需 $dv+\binom{d}{4}\binom{v}{4}$ 个方程即可切出 $Z_{\mathrm{CCD}}$（Proposition 4.9），配合 $\binom{d}{3}\binom{v}{3}+\binom{d}{4}\binom{v}{4}\le\mathcal E$ 与 $dv<\binom{d}{3}\binom{v}{3}$，得严格超额 $\ge\binom{d}{3}\binom{v}{3}-dv>0$（Corollary 4.14）。两机制按 $\mathcal V-\mathcal E$ 符号穷尽。
8. **CCSD 五电子纤维矩阵与整数证书**（§4.7, pp. 33–35）。$B(x)\in M_{60}(\mathbb Z)$ 在基轨迹 $Z_{410}$ 上控制投影纤维维数；$X_0$ 有 $56\times56$ 行列式为 $1$ 主子式与 $4$ 维显式整数零空间，秩恰 $56$（余秩 $4$）；$X_6$ 有 $54\times54$ 行列式为 $1$ 主子式与 $6$ 维零空间，秩恰 $54$（余秩 $6$）。Proposition 4.31 指出：在任意特征零域 $K$ 上，行列式为 $1$ 的主子式仍非零、整数零空间的枢轴子矩阵仍为单位阵，故同一证书直接给出 $\operatorname{rank}_K B_K(X_0)=56$、$\operatorname{rank}_K B_K(X_6)=54$。这是本文相对两篇预印本唯一新增的陈述，且为上述整数证书的直接推论。

---

## 四、Lean 4 形式化与信任边界

### 4.1 CCD 开发（`Stage10Closure` 与 Stage 13 根模块）

- **位置与规模**：`lean/Conjectures/CoupledCluster/Stage10Closure/` 共 **33 个生产模块**：顶层 10 个（`CCDProjection.lean`、`CCGeneralClassificationComplete.lean`、`QuarticCCSDBifurcation.lean`、`SupportContraction.lean`、`TrivectorFrame.lean`、`TrivectorReduction.lean`、`WedgeCoordinates.lean`、`WedgeLowRank.lean`、`WedgeMinors.lean`、`Z411SupportClosure.lean`）与 `Prerequisites/` 下 23 个基础模块。源码统计 **622 条公开定理声明**（含私有辅助引理共 **1,443 条**定理与引理声明）及 **399 个公开定义、结构与缩写**（364 个定义、24 个缩写、11 个结构，含 26 个 `noncomputable` 声明；另有 2 个公开实例）。
- **接口与截断桥接**：根目录 `Stage13CCdegProof.lean`（514 行）定义 `RegularityBridge`、`FultonBridge`、`CCGeometry` 等接口；`Stage13TruncationBridge.lean`（1,027 行）含 **59 条公开定理、29 个公开定义/缩写（合计 88 条公开声明）与 11 条私有辅助定理**，88 条全部通过 `standard_only`（87 条恰依赖 `propext, Classical.choice, Quot.sound`，`onlyDouble` 不依赖公理）。它实现真实截断映射 $\Psi(t)=e^{T_2(t)}|0\rangle$（`psi_eq_exp`、`psi_coordinates`），接入分类（`psi_classification`），证明正则族饱和与计数（`saturated_of_family`、`graph_saturation_eq_vanishing`、`count_of_regular_family`）；在 $Z(2,4)$ 上所有 `CCGeometry` 字段均实例化且解数等于 $\Delta_{\mathrm{FS}}=2$（`twoFourGeometry`、`two_four_FS`）；$Z(2,5)$、$Z(3,6)$ 在谱可分与参考可见下分别为 $4$、$10$ 解（`small_counts`）；$Z(4,8)$ 正则性、射影饱和与闭包理想无条件成立（`four_eight_regular`、`four_eight_saturated`、`four_eight_closure`），但 $73$ 解 `four_eight_count` 仍显式假设 `FultonBridge` 与解数–图度数识别。
- **公理审计**：无 `sorry`、无 `native_decide`、无自定义公理；所有模块通过 `standard_only` 审计，仅依赖三条标准公理；精确整数运算使用内核归约 `decide`，秩下界由整数矩阵连同模 $10007$ 右逆证书（`MinorCertificate`）给出。

### 4.2 CCSD 开发（`Stage11CCSD`）

- **位置与规模**：`lean/Conjectures/CoupledCluster/Stage11CCSD/` 共 **43 个模块、5,916 行、394 条非私有顶层声明**（另有 57 条私有辅助声明）。`Audit.lean` 对覆盖各论证层的 36 条声明执行 `#print axioms`，全部恰为 `[propext, Classical.choice, Quot.sound]`；`LocalGeometryBridge.lean` 的 24 条非私有声明同样恰报告三条公理。
- **内核化内容**：分类定理与正反方向（`ccsd_complete_intersection_iff_in_four`、`ccsd_krullDim_iff_in_four`、`ccsd_strict_excess_outside_four`、`ccsd_not_ci_outside_four`）；精确层维数（`ccsd_34_strata`、`ccsd_35_strata`、`ccsd_44_strata`）；$(d,v)=(4,4)$ 即 $(d,n)=(4,8)$ 纤维（`ccsd_44_fibre_nonempty`、`ccsd_44_fibre_codimension`、`ccsd_44_fibre_dimension`）；两见证点 Jacobian 判据、光滑性与局部维数（`ccsd_44_witness_geometry`、`ccsd_44_jacobian_criterion`、`ccsd_44_reduced_jacobian_criterion`、`ccsd_44_local_dimension`）；极小素理想定位与两枚互异 $35$ 维极小素理想的分离（`ccsd_44_component_location`、`ccsd_44_two_components`、`cubicDet`）；五电子两枚整数秩证书（`z511_rank_B_ge_56_witness`、`z511_corank6_rank_B_ge_54_witness`）。

### 4.3 信任边界

- 内核检查的是 Krull 维数等式、形式 Fulton–Segre 幂级数算术、精确整数等式、显式整数矩阵证书与局部几何/极小素理想陈述；**不检查** $\Delta_{\mathrm{FS}}=\mathrm{CCdeg}$ 的几何识别（对四电子 CCD 为 FGN Conjectures 4.2–4.3 的条件性识别，依赖 `Stage13CCdegProof.lean` 的显式接口）、不检查 FGN Conjecture 2.8 的齐次图闭包等价（经典论证，非独立 Lean 声明）。
- 截断桥接**只在 $Z(2,4)$ 上全部前提均已证明**；$Z(2,5)$、$Z(3,6)$ 的计数带谱可分与参考可见假设；$Z(4,8)$ 的 $73$ 解仍条件于 `FultonBridge` 与根数识别。
- CCSD 的 $(4,8)$ 局部几何只证明**至少两个** $35$ 维极小素理想，不断言恰好两个或全秩层闭包不可约；`Stage12CCdeg/Irreducible.lean` 中同名声明 `ccsd_44_two_components` 是另一陈述，不属于 `Stage11CCSD`，本文不使用。
- 唯一外部数值是 $(3,6)$ 的 $\mathrm{CCdeg}=55$（外部预解式计算报告，未形式化）。Proposition 4.31 的特征零域推广是整数证书的直接推论，不是单独 Lean 声明。正特征未处理。

### 4.4 复核命令

CCD 开发：

```bash
lake build Conjectures.CoupledCluster.Stage10Closure.CCGeneralClassificationComplete
bash studies/coupled-cluster-ccd/evidence/scripts/verify_all.sh
lake build Conjectures.CoupledCluster.Stage13TruncationBridge
lake build Conjectures.CoupledCluster.Stage13CCdegProof
# Stage13TruncationBridge 行数、公开定理、公开定义/缩写、私有（期望 1027、59、29、11）
F=lean/Conjectures/CoupledCluster/Stage13TruncationBridge.lean; \
wc -l < "$F"; \
grep -cE '^theorem ' "$F"; \
grep -cE '^(def|abbrev|structure|instance) ' "$F"; \
grep -cE '^private ' "$F"
```

CCSD 开发：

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

论文编译（Tectonic；源码兼容 pdflatex）：

```bash
cd studies/coupled-cluster-ccd/paper
/home/hkq/.local/opt/tectonic/tectonic -X compile main.tex
```

---

## 五、快速导读路线（精确页码，共 48 页）

| 阅读目标 | 章节与页码 | 关键图表 / Lean 模块 |
| :--- | :--- | :--- |
| 摘要与总览 | 摘要 p. 1；§1 Introduction pp. 2–5（主结果 §1.2 p. 3、§1.3 p. 4、合并说明 §1.4 p. 4、开放问题 §1.6 p. 5） | `main.tex`；Problems 1.1–1.6 |
| 统一框架与记号 | §2 pp. 6–9（2.1 轨道/Plücker p. 6；2.2 截断映射 p. 7；2.3 加权齐次/齐次化 p. 7；2.4 谓词/Krull p. 8；2.5 组合指标 p. 9） | Lemma 2.1、Lemma 2.5、Lemma 2.6 |
| CCD 临界情形 $Z_{\mathrm{CCD}}(4,11)$ | §3.2 pp. 10–14（锚点 p. 10、投影界 p. 11、装配 p. 12、形式 Fulton–Segre p. 12） | Theorems 3.5, 3.8, 3.9, 3.13；`CCZ412NullconeClassification.lean`、`CCDProjection.lean`、`CCGeneralClassificationComplete.lean` |
| CCD 截断映射与 CC 度接口 | §3.3 pp. 14–15 | Theorems 3.16–3.18；`Stage13TruncationBridge.lean`、`Stage13CCdegProof.lean` |
| CCD 完全交分类与 FGN 2.8 | §3.4 pp. 15–18（六对 p. 15、排除 p. 17、FGN 2.8 p. 18） | Table 1 p. 17；Figure 1 p. 18；Theorems 3.20–3.24；`CCGeneralCCDBreakdown.lean` |
| CCD 支撑–秩三分与超额模型 | §3.5 pp. 19–20；§3.6 p. 20 | Theorems 3.28, 3.30；`WedgeCoordinates.lean`–`Z411SupportClosure.lean`；`CCZ511SmoothAndToys.lean` |
| CCD 五电子边界 | §3.7 pp. 21–22 | Theorems 3.35–3.37；`CCZ511NonEquidimAndPfaffian.lean`、`CCZ511SmoothAndToys.lean` |
| CCD 四次 CCSD 优函数阈值 | §3.8 pp. 22–23 | Theorems 3.40, 3.42, Prop. 3.45；`QuarticCCSDBifurcation.lean` |
| CCSD 定义与主结果 | §4.1–4.3 pp. 24–27（4.2 主结果 p. 25） | Table 2 p. 26；Figure 2 p. 26；Theorems 4.5–4.7；`Equations.lean`、`Classification.lean` |
| CCSD 反方向双机制 | §4.4 pp. 27–28 | Proposition 4.9；Theorem 4.11；Corollary 4.14；`Singles.lean`、`Negative.lean`、`Complete.lean` |
| CCSD 秩分层与 $(4,8)$ 纤维 | §4.5 pp. 28–31（$d=3$ p. 29；$d=v=4$ p. 30） | Theorems 4.17, 4.18–4.21；`Strata.lean`、`FibreRanks.lean`、`LocalGeometryBridge.lean` |
| CCSD 正方向、光滑见证与双分支 | §4.6 pp. 31–33（证明 p. 33） | Theorems 4.22–4.24, 4.26；Corollary 4.25；`Smooth.lean`、`LocalGeometryBridge.lean` |
| CCSD 五电子整数秩证书与推广 | §4.7 pp. 33–35 | Theorems 4.29–4.30；Prop. 4.31；Problem 4.32；`Fiber.lean`、`Minor.lean`、`Z511X0.lean`、`Z511X6.lean` |
| 统一对比表与声明锚点 | §5 pp. 35–38（5.1 对比 p. 35；5.2 声明锚点 p. 36） | Table 3 p. 36；Table 4 p. 37 |
| 形式化核验、模块索引与声明对照 | §6 pp. 38–46（CCD §6.1 pp. 38–41；CCSD §6.2 pp. 41–44；声明对照 pp. 44–46） | Figure 3 p. 39；Table 5 p. 40；Table 6 p. 42；Table 7 p. 43；Figure 4 p. 43；Table 8 p. 44；Table 9 p. 44；Table 10 p. 46 |
| 讨论与未声称事项 | §7 pp. 46–48 | 开放问题 §1.6 p. 5；Problem 4.32、Problems 1.1–1.6 |

---

## 六、图表与合并说明

- 合并后的 `paper/figures/` 含两篇原图：`fig1_ccd_classification_and_trichotomy.pdf`（CCD 分类景观与支撑–秩三分）与 `fig2_ccsd_classification_and_strata.pdf`（CCSD 分类图与精确层维数）。
- `paper/formalchem-paper.sty` 与 `templates/formalchem-paper.sty` 逐字节一致。
- `paper/references.bib` 为两篇原参考文献文件的去重合并（16 条条目；`CohenHelminck1988` 采用 Linear Algebra and its Applications 102 (1988) 53–77 版本）。
- `evidence/` 目录内容保持原样不动；CCSD 原研究目录 `studies/ccsd-complete-intersection/` 保留为只读快照；两篇合并前快照位于标签 `v3.1-pre-consolidation-archive`。
