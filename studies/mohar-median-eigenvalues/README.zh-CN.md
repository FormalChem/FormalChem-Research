# Mohar 中位数特征值猜想：完整证明、平均度反例与定量谱隙

> **一句话核心结论**：对任意整数 $d \ge 2$ 与任意最大度不超过 $d$ 的有限简单图 $G$，其上、下中位数特征值均满足 $|\lambda_h(G)|, |\lambda_\ell(G)| \le \sqrt{d-1}$；这完整解决了 Mohar（2015）猜想及 Acharya–Jiang–Zhang（2026）遗留的 64 个开放度数。同时，本文否定了平均度松弛猜想 6.4 的连通与不连通两种形式，证明了非射影平面度数下的定量谱隙，并对猜想 6.2 给出结构性上界与矩方法障碍。

- **英文原题**：*Resolution of Mohar's Median Eigenvalue Conjecture, Disproof of the Average-Degree Variant, and Quantitative Spectral Gaps*
- **论文全文**：[main.pdf](paper/main.pdf)（21 页） · [main.tex](paper/main.tex) · [references.bib](paper/references.bib)
- **Lean 4 形式化目录**：[`lean/Conjectures/Mohar/`](../../lean/Conjectures/Mohar/)（`General/`、`Extensions/`、`D4/`，共 64 条导出声明）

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
| Mohar 猜想（所有 $d\ge 2$） | $|\lambda_h|,|\lambda_\ell|\le\sqrt{d-1}$；$d\ge 40$、$d=k^2+1$、$32$ 个非平方度、$d=2$ | Lean 4 无条件验证（64 条声明中的 Theorem 1.1 部分） | §1.1, §2 |
| 猜想 6.4 不连通反例 | $G_0=\mathrm{Petersen}\sqcup(K_4\square K_4)$，$\bar d=63/13$，$\lambda_\ell=-2$，反例区间 $[63/13,5)$ | Lean 4 验证（Theorem 1.2(a)） | §3.1 |
| 猜想 6.4 连通反例 | $16$ 顶点、$39$ 边 $E_8$ 根图，$\bar d=39/8$，$\lambda_\ell=-2$，区间 $[39/8,5)$ | Lean 4 验证（Theorem 1.2(b)） | §3.1 |
| 猜想 6.4 正向情形 | $\min_i|\lambda_i|\le\sqrt{\max(2,\bar d)-1}$；对任意二分图及任意实数 $d\ge2$ 成立；整数 $d$ 且 $\alpha\ge n/2$ 时成立 | 解析证明 / 精确有理算术（Theorem 1.2(c–d)） | §3.2 |
| 猜想 6.4 障碍 | rank-$2$ 预解式排除简单星桥并；$250$ 点四矩有理多重集 $\{10^{(1)},(9/5)^{(125)},(-235/124)^{(124)}\}$ | 精确有理验证（Theorem 1.2(e)、Prop. 3.1、Remark 3.2） | §3.3 |
| 猜想 6.2（$\Delta\le4$ 连通非二分） | 围长 $\ge7$ 时 $\le5/4$；稀疏短圈与 $C_4$-free 三次线图时 $\le7/5$；$22$ 顶点围长 $5$ 障碍；$78$ 顶点围长 $6$ 的 $8$ 阶矩不可行（图的存在、围长和迹元组由外部计算提供；Lean 验证的是该存储元组上的矩匹配测度与多项式障碍） | Lean 4 验证主要上界与矩障碍；尚未完全解决 | §5, Theorem 1.4 |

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

论文的机器验证部分覆盖 **64 条导出声明**，按目录分为 `General/` 中的 7 条、`Extensions/` 中的 53 条与 `D4/` 中的 4 条独立导出；按命名空间分为 `MoharGeneral` 17 条（其中 `Extensions/NonProjectivePlaneGaps.lean` 导出其中的 10 条）、`MoharExtensions` 43 条与 `MoharD4` 4 条。所有声明在 Lean 4 `v4.36.0` 与 Mathlib `v4.36.0` 下检查，配置 `autoImplicit = false` 与 `relaxedAutoImplicit = false`，静态扫描不含 `sorry`、`sorryAx`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`csimp`，传递公理均限制在 $\{\mathrm{propext},\ \mathrm{Classical.choice},\ \mathrm{Quot.sound}\}$ 三条标准公理内。表 4（§6.2）逐模块列出了声明与行数：`MoharTheorem.lean`（含 45 个依赖，其中包含 `D4/` 6 个模块 2,599 行）共 8,807 行、`MoharAllD.lean` 155 行（以上合为 47 个唯一模块 8,965 行），外加 5 个 `Extensions/` 模块（`Conjecture64Disproof.lean` 208 行、`Conjecture64Connected.lean` 301 行、`Conjecture62Girth.lean` 676 行、`Conjecture62Extensions.lean` 1,032 行、`NonProjectivePlaneGaps.lean` 1,375 行，合计 3,594 行），总计 52 个唯一模块、12,559 行代码。

需要明确三条边界：

- **`d = 11` 的条件性**：Theorem 1.3(a) 关于 $d=11$ 的谱隙以“不存在 $10$ 阶有限射影平面”为条件；该不存在性本身尚未在论文中形式化，属于显式假设，而 $d=7$ 由论文内自足的形式化 $6$ 阶 Bruck–Ryser 定理（Theorem 4.1，§4.1）无条件支撑。
- **Acharya–Jiang–Zhang 猜想 6.2 并未完全解决**：Theorem 1.4 仅对围长 $\ge7$、满足短圈稀疏条件的无三角形图、满足 $\mathrm{tr}(A_H^4)\le\frac{63}{4}|V(H)|$ 的三次图线图、以及特定诱导子图/平衡划分条件给出 $\sqrt{2}$ 内或更紧的界（$5/4$、$7/5$）；$22$ 顶点图说明通用的 $\{K_1,K_2,P_3\}$ 多数障碍界在围长 $5$ 失效，$78$ 顶点图的 8 阶矩见证说明度数 $\le8$ 的矩主函数在围长 $6$ 不可能闭合（该 $78$ 顶点图的存在性、围长与迹元组由外部计算提供，Lean 验证的是该存储矩元组上的矩匹配测度与多项式障碍）。一般连通非二分四次图仍是开放问题（§7，问题 7.3）。
- **未形式化的解析与精确有理结果**：Theorem 1.2(c–e)、Theorem 1.3(b–c) 及 Theorem 4.3 由完整代数证明与精确 `Fraction` 有理证书验证，但未进入 Lean 4 内核；其中 `verify_analytic.py` 检查 $d\ge40$ 及 $999\,961$ 个整数度数 $d\in[40,10^6]$，`verify_general.py` 交叉复核 $[6,74]$ 的全部 $63/63$ 个非平方度数，高三角形对偶与中线 $M_3$ 线性规划障碍分别由 `non_pp_neg_triangle/verify.py`、`non_pp_rd/verify_bounds.py` 及 `certificates.jsonl` 给出。第 7 节的问题 7.5 明确列出将上述结果及 $10$ 阶射影平面不存在性完全形式化的目标。

---

## 五、学术意义与快速导读路线

这项工作在谱图论与代数图论之间搭建了可机器核验的桥梁：一方面，它用统一的解析框架解决了 Mohar 猜想在全部度数上的最后 $64$ 个开放情形，并给出非射影平面度数的显式定量谱隙；另一方面，它通过显式图构造与精确有理见证厘清了平均度松弛猜想 6.4 的失效范围——不连通反例从 $d=63/13$ 开始，连通反例从 $d=39/8$ 开始，而二分图、大独立数整数度数等正向情形仍成立。在方法层面，多多项式 Sylvester 结式证书与纯核反射检查器展示了一条将“代数整数性 $+$ 符号对数不等式”大规模形式化的工程路径，且不牺牲证书的可复核性。论文同时把每一条机器验证结论映射到具体模块、导出声明与代码行数，使读者可以独立复现从原始谱矩估计到 Lean 内核检查的完整证据链。

建议按以下顺序阅读（页码对应 21 页版 `main.pdf`）：

1. **Theorem 1.1–1.4**（§1.1，p.2–5）：先掌握四条主定理与精确常数，并对照 §1.2 的验证层级与开放边界。
2. **§2.1–§2.4**（p.5–9）：按“矩不等式与结式证书 → Pillar A/C 与 $d=2$ → Pillar B 五区间解析族 → Pillar D 有限度数反射证书”的顺序理解完整证明；Table 1 在 p.8。其中 $d=7$ 的奇度楔形不等式（§2.1）与 32 个有限非平方度数的纯核反射证书（§2.4）值得重点核对。
3. **§3.1–§3.3**（p.9–12）：检查两个反例图（$26$ 顶点 $G_0$ 与 $16$ 顶点 $E_8$ 根图 $G_{\mathrm{conn}}$，Table 2 在 p.9、Figure 1 在 p.10）、正向定理的 Schur 补证明以及 $250$ 点四矩障碍。
4. **§4.1–§4.4**（p.12–15）：先看 Theorem 4.1 的 $6$ 阶 Bruck–Ryser 有理证明，再看 $P_d^2$ 缺陷、$Q(x)$ 第六矩缺陷（Table 3 在 p.14）与高三角形/中三角形线性规划相变窗口。
5. **§5–§7**（p.15–21）：按围长、三次线图、诱导子图判据、8 阶矩不可行与 $n\le12$ 普查阅读猜想 6.2 的部分结果（p.15–17）；§6（p.17–20）核对 Figure 2（p.18）、Table 4（p.19）、Table 5（p.19）的 Lean 模块与声明对应；最后阅读 §7 的五个开放问题（p.20），参考文献在 p.20–21。

关键文件：`main.tex` 为论文源文件（21 页），`main.pdf` 为编译结果，[`scripts/check_statement_hashes.py`](../../scripts/check_statement_hashes.py) 用于复核仓库声明哈希；Lean 4 代码位于 [`lean/Conjectures/Mohar/`](../../lean/Conjectures/Mohar/)，解析与有理证书脚本位于论文所在的研究档案目录中。
