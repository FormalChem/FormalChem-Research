# Mohar 中位数特征值猜想：完整证明、平均度反例与定量谱隙

> **一句话核心结论**：对任意整数 $d \ge 2$ 与任意最大度不超过 $d$ 的有限简单图 $G$，其上、下中位数特征值均满足 $|\lambda_h(G)|, |\lambda_\ell(G)| \le \sqrt{d-1}$；这完整解决了 Mohar（2015）猜想及 Acharya–Jiang–Zhang（2026）遗留的 64 个开放度数。同时，本文否定了平均度松弛猜想 6.4 的连通与不连通两种形式，证明了非射影平面度数下的定量谱隙，并对猜想 6.2 给出结构性上界与矩方法障碍。

- **英文原题**：*Resolution of Mohar's Median Eigenvalue Conjecture, Disproof of the Average-Degree Variant, and Quantitative Spectral Gaps*
- **论文全文**：[main.pdf](paper/main.pdf)（25 页） · [main.tex](paper/main.tex) · [references.bib](paper/references.bib)
- **Lean 4 形式化目录**：[`lean/FormalChemResearch/MoharMedians/`](../../lean/FormalChemResearch/MoharMedians/)（入口 [`Main.lean`](../../lean/FormalChemResearch/MoharMedians/Main.lean) 与 [`Audit.lean`](../../lean/FormalChemResearch/MoharMedians/Audit.lean)；`General/`、`Extensions/`、`D4/`，64 条原有导出声明与 45 条本地公开定理，共 109 条审计声明）

---

## 一、背景与问题难点

设 $G=(V,E)$ 为 $n$ 个顶点的有限简单图，邻接矩阵 $A_G$ 的特征值按非增次序排列为 $\lambda_1(G)\ge \cdots \ge \lambda_n(G)$。取 $h=\lfloor (n+1)/2\rfloor$、$\ell=\lceil (n+1)/2\rceil$，对应的 $\lambda_h(G)$ 与 $\lambda_\ell(G)$ 称为**上、下中位数特征值**。这一定义来自量子化学中的 **Hückel 分子轨道理论**：共轭烃的碳骨架可以建模为图，邻接矩阵特征值对应 $\pi$ 电子能级，而最高占据轨道（HOMO）与最低未占轨道（LUMO）之间的能隙——即 HOMO–LUMO 能隙——恰由位于谱中心的中位数特征值控制。因此，中位数特征值离零点的界直接关系到分子稳定性和反应活性；在谱图论中，它又与 Fiedler 特征值、二分图对称谱、正则图能量界等对象紧密相连。

Mohar（2015）证明了 $|\lambda_h(G)|,|\lambda_\ell(G)| \le \sqrt{d}$（$d\ge 3$），并猜想上界可以收紧到 $\sqrt{d-1}$；对二分图，Mohar 与 Tayfeh-Rezaie（2015）进一步刻画了唯一达到 $\sqrt{d-1}$ 的射影平面关联图。Acharya、Jiang 与 Zhang（2026）取得了主要进展：证明了 $d\ge 3$ 时的上半界 $\lambda_h(G)\le\sqrt{d-1}$，并在无三角形图、完全平方阈值 $d-1=k^2$ 及充分大的 $d\ge 75$ 证明了相应的下界。但仍有 $64$ 个度数 $d\in\{4,\dots,74\}\setminus\{5,10,17,26,37,50,65\}$ 有待解决，其中 $d=4$ 被单列为猜想 6.1；同时他们提出平均度松弛的猜想 6.4，以及关于最大度 $4$ 连通非二分图的猜想 6.2。

问题的难点集中在三点：其一是**下半界**——上界可以通过单个非负多项式矩不等式控制，而负半轴谱点无法由低阶矩直接隔离，必须结合特征多项式 $\chi_{A_G}(X)\in\mathbb{Z}[X]$ 的代数整数性与整系数多项式的 Sylvester 结式；其二是**有限残余度数**——当 $d$ 较小时多项式矩问题的对偶值不再自动为负，需要逐个构造精确有理证书，并避免依赖浮点运算或 `native_decide`；其三是**平均度松弛的边界结构**——平均度条件失去最大度截断后，不相交并和低度数顶点会破坏原有矩估计，必须分别处理反例构造与可证明的正向情形。

---

## 二、核心结论速览

### 1. 标准 GitHub LaTeX 主公式

**（1）Mohar 猜想对一切 $d\ge 2$ 无条件成立（Theorem 1.1，§1.1、§2）**：对任意整数 $d \ge 2$ 与任意最大度 $\Delta(G)\le d$ 的非空有限简单图 $G$，

$$-\sqrt{d-1} \le \lambda_\ell(G) \le \lambda_h(G) \le \sqrt{d-1}
\quad\Longleftrightarrow\quad
|\lambda_h(G)|,\ |\lambda_\ell(G)| \le \sqrt{d-1}.$$

证明对 $d \ge 3$ 分为四个支柱（§2.2–§2.4）：**Pillar A**（所有 $d \ge 3$ 的一般上界，§2.2）、**Pillar B**（$d \ge 40$ 的统一五区间解析下界，§2.3）、**Pillar C**（$d = k^2+1$ 的完全平方下界，§2.2）与 **Pillar D**（$3 \le d \le 39$ 中全部 32 个有限非平方度数的纯核反射证书，§2.4，其中奇数度结合 Lemma 2.1 的奇度楔形不等式）；外加 §2.2 独立的 $d=2$ 补证（结合 Pillar C 的 $k=1$ 与专门的四次多项式上界）。论文同时给出精确常数的定量谱隙：

$$\lambda_h(G) < \sqrt{6} - \frac{1}{47\,752\,317\,312}\quad (d=7\ \text{无条件}),\qquad
\mathrm{tr}(A_G^3)=0 \implies \lambda_\ell(G) > -\sqrt{6} + \frac{1}{47\,752\,317\,312}\quad (d=7),$$

$$\lambda_h(G) < \sqrt{10} - \frac{1}{4\,572\,158\,008\,704}\quad (d=11,\ \text{条件于不存在 10 阶射影平面}),\qquad
\mathrm{tr}(A_G^3)=0 \implies \lambda_\ell(G) > -\sqrt{10} + \frac{1}{4\,572\,158\,008\,704}\quad (d=11),$$

其中 $d=11$ 的结论以“不存在 $10$ 阶有限射影平面”为条件（对应 Lam–Thiel–Swiercz 的计算机排除结果）；$d=7$ 则由论文内自足形式化的 $6$ 阶 Bruck–Ryser 有理证明支撑，为无条件结论（Theorem 1.3(a)，§4.1–§4.2）。

**（2）第六矩加权 Laplacian 缺陷（Theorem 4.3，§4.3）**：令 $q=d-1$，$Q(x)=(x^2-q)^2(d^2-x^2)$。在无 $q$ 阶射影平面的前提下，对 $\Delta(G)\le d$ 有 $\mathbb{E}[Q(X)]\ge 1$，并且结合第四矩松弛得到低三角形密度下的负侧谱隙：$d=7$ 时若 $M_3(G)\le \frac{21}{4472}+\frac{37}{8944}\sqrt{6}\approx 0.014829$，则 $\lambda_\ell(G)>-\sqrt{6}+\frac{1}{214\,032}$；$d=11$ 时若 $M_3(G)\le \frac{55}{27417}+\frac{101}{54834}\sqrt{10}\approx 0.007831$，则 $\lambda_\ell(G)>-\sqrt{10}+\frac{5}{5\,917\,626}$，把基线 $P_d^2$ 谱隙提高了约五个数量级。

### 2. 主要结果与常数对比

| 问题 / 结论 | 关键刻画或常数 | 证明状态与验证层级 | 章节 |
| :--- | :--- | :--- | :---: |
| Mohar 猜想（所有 $d\ge 2$） | $|\lambda_h|,|\lambda_\ell|\le\sqrt{d-1}$；$d\ge 40$、$d=k^2+1$、$32$ 个非平方度、$d=2$ | Lean 4 无条件验证（Theorem 1.1） | §1.1, §2 |
| 猜想 6.4 不连通反例 | $G_0=\mathrm{Petersen}\sqcup(K_4\square K_4)$，$\bar d=63/13$，$\lambda_\ell=-2$，反例区间 $[63/13,5)$ | Lean 4 验证（Theorem 1.2(a)） | §3.1 |
| 猜想 6.4 连通反例 | $16$ 顶点、$39$ 边 $E_8$ 根图，$\bar d=39/8$，$\lambda_\ell=-2$，区间 $[39/8,5)$ | Lean 4 验证（Theorem 1.2(b)） | §3.1 |
| 猜想 6.4 正向情形 | $\min_i|\lambda_i|\le\sqrt{\max(2,\bar d)-1}$；对任意二分图及任意实数 $d\ge2$ 成立；整数 $d$ 且 $\alpha\ge n/2$ 时成立 | Lean 4 内核验证（Theorem 1.2(c–d)） | §3.2 |
| 猜想 6.4 障碍 | 排除外置单点枢纽和内置块枢纽两种简单星桥；$250$ 点四矩有理多重集 $\{10^{(1)},(9/5)^{(125)},(-235/124)^{(124)}\}$ | Lean 4 验证两类星桥排除与多重集（Theorem 1.2(e)） | §3.3 |
| 猜想 6.2（$\Delta\le4$ 连通非二分） | 围长 $\ge7$ 时 $\le5/4$；稀疏短圈与 $C_4$-free 三次线图时 $\le7/5$；$22$ 顶点围长 $5$ 障碍；$78$ 顶点围长 $6$ 的 $8$ 阶矩不可行（Lean 从原始邻接表验证 4-正则、连通、非二分、围长恰为 6、九个谱矩及其匹配测度与障碍） | Lean 4 验证主要上界与矩障碍；尚未完全解决 | §5, Theorem 1.4 |

---

## 三、证明主线：四个支柱与两类障碍

证明的核心是把三个层次的工具耦合起来：**谱矩不等式**（低阶矩）、**代数整数与结式积分性**（多项式对数证书）以及**有限度数的纯核反射计算**。下面四个思想贯穿全文：

1. **奇度邻域楔形不等式（Lemma 2.1，§2.1）**：对奇数 $d$，在第四矩恒等式 $\mathrm{tr}(A_G^4)=\sum_{v,w}(A_G^2)_{v,w}^2$ 中丢弃非邻域项，并把三角形计数 $\mathrm{tr}(A_G^3)$ 与 $4$-圈缺陷耦合，得到 $(4d-1)M_2-M_4+M_3\le 2d^2+d-1$。这把原本对 $d=7$（及 $d=3$）过于宽松的标准矩界收紧到足以排除负尾。
2. **多多项式 Sylvester 结式证书（Lemma 2.2，§2.1）**：对不可约首一整系数多项式 $P_i$，利用 $\sum_v\log|P_i(\lambda_v)|=\log|\mathrm{Res}(g,P_i)|+\sum_{r\ne i}m_r\log|\mathrm{Res}(P_r,P_i)|\ge0$，把特征值的代数整数性转化为符号化对数不等式；配合 Galois 轨道分组，可将负尾的排除归结为对偶期望 $E_{\mathrm{dual}}<0$。这既支撑 $d=k^2+1$ 的解析下界，也用于 32 个非平方度数的有限证书。
3. **统一五区间四次族（§2.3，Proposition 2.3–2.4）**：对 $d\ge40$ 令 $s=\sqrt{d-1}\ge s_0=156/25$，构造只含闭式有理函数的四次多项式 $q_s(z)=A+Bz+Kz^2-ez^3(4s+z)$ 与跳跃项，在 $[-d,d]$ 上分五个区间逐点验证 $\log|x^2-s^2|\le\varphi_s(x)$；再利用 $\chi_{A_G^2}(Y)$ 与 $Y-(d-1)$ 的结式积分性，证明对偶期望在 $s\ge156/25$ 上严格为负且单调递减。该证明把 AJZ 的阈值 $d\ge75$ 降到 $d\ge40$，一次消去 33 个有限度数。
4. **纯核反射检查器（§6.1）**：对 $3\le d\le39$ 中 32 个非平方度数（其中 $d=3,6,7,8,\dots$ 等 31 个进入统一反射检查器，另有 $d=4$ 独立模块），把 $\log$ 不等式、根隔离与不可约性验证全部化为整数运算，在 Lean 4 内核中以 `decide +kernel` 执行，不依赖 `native_decide`；共 89 个不可约多项式、1,919 个有理叶子区间。

```mermaid
flowchart TD
    A["Mohar 猜想与扩展谱问题（§1）"] --> B["谱矩框架（§2.1）"]
    B --> PA["所有 d ≥ 3 一般上界 (Pillar A, §2.2)"]
    B --> C["奇数 d 楔形不等式 (Lemma 2.1)"]
    B --> D["结式积分性证书 (Lemma 2.2)"]
    D --> E["统一五区间解析下界 d ≥ 40 (Pillar B, §2.3)"]
    D --> F["完全平方下界 d = k²+1 (Pillar C, §2.2)"]
    C --> G["有限非平方度数 d ≤ 39 反射证书 (Pillar D, §2.4)"]
    D --> G
    F --> H["d = 2 四次多项式补证 (§2.2)"]
    PA --> I["Theorem 1.1：所有 d ≥ 2 无条件成立"]
    E --> I
    G --> I
    H --> I
    A --> J["定量谱隙：Bruck-Ryser + P_d² 缺陷 (§4.1–§4.2) 与 Q(x) 第六矩缺陷 (§4.3)"]
    A --> K["平均度松弛猜想 6.4：反例 (§3.1) 与正向定理/障碍 (§3.2–§3.3)"]
    A --> L["猜想 6.2：围长/线图上界 (§5.1–§5.3)、22/78 顶点障碍与 n≤12 普查 (§5.4–§5.5)"]
```

---

## 四、Lean 4 形式化与信任边界

原生 v4 库位于 [`lean/FormalChemResearch/MoharMedians/`](../../lean/FormalChemResearch/MoharMedians/)，基于 **Lean 4.36.0**、**Mathlib v4.36.0**、**`chemlib@v0.29.0`** 与 **`FormalChem@v0.6.3`**，共 **76 个模块、17,521 行源码、683 条定理/引理声明**（根目录 4 模块 / 480 行；`D4/` 8 / 2,675；`Extensions/` 23 / 8,084；`General/` 41 / 6,282），直接消费上游 `Chemlib.Structure.AdjacencySpectrum.*`、`Chemlib.Foundations.CourantFischer.courant_fischer_min_max` 与 `FormalChem.Foundations.{WeylInequalities.weyl_upper, SylvesterInertia.inertia_congruence, AlgebraicConnectivity.laplacian_energy}`。`Audit.lean` 记录 **109 条审计公开声明**（64 条原有导出 + 45 条本地公开定理），全部仅使用标准三公理；构建与核验命令为 `lake build FormalChemResearch.MoharMedians.Main FormalChemResearch.MoharMedians.Audit` 与 `python3 -B scripts/verify.py mohar-median-eigenvalues --in-tree-only`。论文表 4–6 提供模块对应，[英文导读](README.md#local-theorem-audit)列出 45 条本地定理的完整源码链接。

- **新增证明**：Theorem 1.2(c–e) 覆盖最小绝对特征值、实数参数二分图、大独立集整数参数中位界、两种简单星桥与 250 元有理多重集；Theorems 1.3(b–c)、4.3 覆盖精确低三角形密度间隙、两套高密度对偶、加权 Laplacian 恒等式及两条缺陷下界。
- **两类证书不可混淆**：Lean 在 `HighTriangle7.lean` 检查 89 个对偶叶区间（左 48、右 41），在 `HighTriangle11.lean` 检查 43 个（左 18、右 25）；78／38 是历史证书的统计。四份端点测度及其凸组合满足完整 LP 约束池，覆盖 $[0.031,10.075]$ 与 $[0.016,15.725]$；另外两份内部测度仅按各自较小的原始约束池核验。
- **$d=11$ 的条件性**：Theorem 1.3(a–b) 的 $d=11$ 非射影平面谱隙显式假设 `¬ HasProjectivePlane 10`（Lam–Thiel–Swiercz）。$d=7$ 由内核中的 6 阶 Bruck–Ryser 定理支撑；高密度对偶不使用 10 阶不存在性。
- **高三角形对偶与中三角形 LP 障碍的 Lean 位置**：`FormalChemResearch.MoharMedians.mohar_d7_high_triangle_gap`（`lean/FormalChemResearch/MoharMedians/Extensions/HighTriangle7.lean`）、`FormalChemResearch.MoharMedians.mohar_d11_high_triangle_gap`（`Extensions/HighTriangle11.lean`）及健全性定理 `FormalChemResearch.MoharMedians.Reflective.high_sound`（`Extensions/HighTriangle.lean`）；基础池中三角形区间为 `FormalChemResearch.MoharMedians.Primal.mid_triangle_7`（`Extensions/Primal7.lean`）与 `FormalChemResearch.MoharMedians.Primal.mid_triangle_11`（`Extensions/Primal11.lean`），各自由 `lower7_feasible`／`upper7_feasible`（或 `lower11_feasible`／`upper11_feasible`）经 `feasible_interval`、`check_sound`（`Extensions/Primal.lean`）直接组合；`interior7_feasible`／`interior11_feasible` 是仅对较小原始池（`smallPool7`、`smallPool11`）核验的独立内部见证，并非 `mid_triangle_7/11` 的输入；完整增强池区间定理 `augmented_interval_7`、`augmented_interval_11` 另行证明于 `Extensions/BoundedPool7.lean`、`Extensions/BoundedPool11.lean`，依赖 `add_bounded`（`Extensions/PrimalPool.lean`）与 `bounded7_properties`／`bounded11_properties`（经 `bounded_sound`），与基础池陈述相区分。近边界谱质量百分比（$d=7$ 的 $0.6609\%$ 与 $d=11$ 的 $2.5214\%$）是同一对偶数据的精确有理推论，当前 checkout 中未单列为 Lean 声明。
- **AJZ 猜想 6.2 仍未完全解决**：围长、短圈、三次图线图和诱导子图条件下的上界不等于一般情形。Lean 在 `lean/FormalChemResearch/MoharMedians/Extensions/Quartic78.lean` 中定义 `FormalChemResearch.MoharMedians.Extensions.quartic78`，核验 4-正则（`quartic78_regular`）、顶点数 78（`quartic78_card`）、连通（`quartic78_connected`）、非二分（`quartic78_nonbipartite`）、围长恰为 6（`quartic78_girth`、`quartic78_six_cycle`）与九个谱矩（`quartic78_moments`）；矩匹配测度与无多项式优函数的声明为 `Extensions/Conjecture62Extensions.lean` 中的 `degreeEight_moment_matching_tail_obstruction`、`no_degreeEight_tail_majorant`，打包导出 `FormalChemResearch.MoharMedians.Extensions.quartic78_matching_measures` 在 `lean/FormalChemResearch/MoharMedians/LocalCertificates.lean`。该结论排除的是只用这些矩的低阶多项式证明，不是对猜想的反例。

---

## 五、学术意义与快速导读路线

这项工作在谱图论与代数图论之间搭建了可机器核验的桥梁：一方面，它用统一的解析框架解决了 Mohar 猜想在全部度数上的最后 $64$ 个开放情形，并给出非射影平面度数的显式定量谱隙；另一方面，它通过显式图构造与精确有理见证厘清了平均度松弛猜想 6.4 的失效范围——不连通反例从 $d=63/13$ 开始，连通反例从 $d=39/8$ 开始，而二分图、大独立数整数度数等正向情形仍成立。在方法层面，多多项式 Sylvester 结式证书与纯核反射检查器展示了一条将“代数整数性 $+$ 符号对数不等式”大规模形式化的工程路径，且不牺牲证书的可复核性。论文同时把每一条机器验证结论映射到具体模块、导出声明与代码行数，使读者可以独立复现从原始谱矩估计到 Lean 内核检查的完整证据链。

建议按以下顺序阅读（页码对应 25 页版 `main.pdf`）：

1. **Theorem 1.1–1.4**（§1.1 起于 p.2，§1.2 在 p.4）：先掌握四条主定理与精确常数，并对照 §1.2 的验证层级与开放边界。
2. **§2.1–§2.4**（p.5–10）：按“矩不等式与结式证书 → Pillar A/C 与 $d=2$ → Pillar B 五区间解析族 → Pillar D 有限度数反射证书”的顺序理解完整证明；Table 1 在 p.10。其中 $d=7$ 的奇度楔形不等式（§2.1）与 32 个有限非平方度数的纯核反射证书（§2.4）值得重点核对。
3. **§3.1–§3.3**（p.10–13）：检查两个反例图（$26$ 顶点 $G_0$ 与 $16$ 顶点 $E_8$ 根图 $G_{\mathrm{conn}}$，Table 2 在 p.11、Figure 1 在 p.11）、正向定理的 Schur 补证明以及 $250$ 点四矩障碍。
4. **§4.1–§4.4**（p.13–18）：先看 Theorem 4.1 的 $6$ 阶 Bruck–Ryser 有理证明，再看 $P_d^2$ 缺陷、$Q(x)$ 第六矩缺陷（Table 3 在 p.17）与高三角形/中三角形线性规划相变窗口。
5. **§5–§7**（p.18–25）：按围长、三次线图、诱导子图判据、8 阶矩不可行与 $n\le12$ 普查阅读猜想 6.2 的部分结果（p.18–20）；§6（p.20–23）核对 Figure 2（p.21）、Table 4（p.22）、Table 5（p.23）、Table 6（p.23）的 Lean 模块与声明对应；最后阅读 §7 的五个开放问题（p.24），参考文献在 pp.24–25。

关键文件：`main.tex` 为论文源文件，`main.pdf` 为编译结果，[`scripts/check_statement_hashes.py`](../../scripts/check_statement_hashes.py) 用于复核仓库声明哈希；Lean 4 代码位于 [`lean/FormalChemResearch/MoharMedians/`](../../lean/FormalChemResearch/MoharMedians/)，所有 Lean 证书与声明均可从该目录直接重放。
