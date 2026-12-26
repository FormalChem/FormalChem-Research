# 任意维下端向反应网络的有界轨迹一致持久性：论文深度解读

> **一句话核心结论**：在任意维度 $d \ge 1$ 的有限**下端向（lower-endotactic）**实复合物反应网络中，只要一条正 Carathéodory 轨迹具有先验上界且可测时变速率落在正紧盒内，所有物种浓度便拥有一个对初值、可测速率历史与时间均**一致**的正下界（Theorem 1）；同时，一个显式 7 反应三维网络 $N_{3\mathrm{D}}$（Theorem 2 / Proposition 7）与一个二维全局无界反例 $N_{\mathrm{c}}$（Proposition 1）共同表明，先验上界假设在结构上不可移除。

- **英文原题**：*Uniform Persistence of Bounded Trajectories in Arbitrary-Dimension Lower-Endotactic Reaction Networks*
- **论文全文**：[main.pdf](paper/main.pdf)（20 页） · [main.tex](paper/main.tex) · [references.bib](paper/references.bib)
- **Lean 4 形式化目录**：[`lean/FormalChemResearch/LowerEndotacticPersistence/`](../../lean/FormalChemResearch/LowerEndotacticPersistence/)（21 个模块，2,245 行代码，108 条公开定理全部经公理审计，零 `sorry`；基于 `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `Lean 4.36.0` / Mathlib `v4.36.0` 原生构建，无第三方库依赖）

---

## 一、背景与“高墙”：从全局吸引子猜想到高维下端向网络

在化学反应网络理论（CRNT）中，一个核心定性问题是**持久性（persistence）**：从全正浓度出发的反应轨迹，是否会沿时间趋近边界，令某些物种在渐近意义下“灭绝”？对于有界正轨迹 $x\colon [0,\infty) \to \mathbb{R}_{>0}^d$，持久性等价于每个物种满足 $\liminf_{t\to\infty} x_i(t) > 0$；若存在一个不依赖于具体轨迹、初值乃至时变速率历史的统一门槛 $\varepsilon > 0$，使 $x_i(t) \ge \varepsilon$ 对一切 $t \ge 0$ 与一切物种 $i$ 成立，则称系统具有**一致持久性（uniform persistence）**。

历史上，确保持久性的经典条件往往过强——例如弱可逆性（weak reversibility）、复平衡（complex balance）或细致平衡（detailed balance），对应着著名的全局吸引子猜想（Global Attractor Conjecture, GAC）。为了抽取出阻止物种走向边界的最小几何结构，Craciun、Nazarov 与 Pantea（2013）提出了**端向（endotactic）**概念：沿测试方向 $r \in \mathbb{R}^d$ 观察所有 $r$-本质反应（$r \cdot \nu_e \ne 0$），若源复合物 $y_e$ 使内积 $r \cdot y_e$ 取到极小值，则其反应向量 $\nu_e$ 必须严格指向内部（$r \cdot \nu_e > 0$）。按测试方向范围的大小，反应网络形成严格递进的结构层级：

$$\text{弱可逆（weakly reversible）} \;\subsetneq\; \text{普通端向（ordinary endotactic）} \;\subsetneq\; \text{下端向（lower endotactic）}$$

- **普通端向**要求对**全部** $r \in \mathbb{R}^d$ 成立：非负方向控制极小源面（防止浓度趋零），含负分量的方向控制极大源面（防止浓度逃逸至无穷）。因此普通端向网络天然排除了爆破（blow-up），轨迹自动有界。
- **下端向**（Definition 5）仅要求对**非负方向** $r \in \mathbb{R}_{\ge 0}^d$ 成立。它只守住“下边界”，完全不约束“上边界”，因此允许系统出现无界增长甚至有限时间爆破。

正是这一“少了一半方向”的放宽，筑起了一道持续十余年的高墙。2012–2013 年间，Pantea 与 Craciun–Nazarov–Pantea 依靠平面相图与几何扫描，在化学计量空间维数不超过 2（$\dim S \le 2$）或双物种情形下证明了有界下端向轨迹的持久性；但在高维 $d \ge 3$ 中，几何扫描方法难以推广。近期关于弱可逆网络（OpenAI Result 149）与普通端向网络（Mislan、Craciun 等）的突破，本质上都依赖一种**双边仿射屏障（two-sided barrier）**：在 $[-1,1]^d$ 中构造带正负斜率的仿射证书，把归一化轨迹直接锁死在双边紧盒 $[h, h^{-1}]^d$ 内。然而，只要进入下端向网络，负斜率方向便失去任何结构约束，双边紧盒会因系统本身可能爆破而彻底失效。高维下端向持久性问题由此成为该谱系中最后一块悬而未决的拼图。

---

## 二、核心结论速览

本文在任意维 $d \ge 1$ 下同时回答了正面持久性与反面边界两方面的问题，并将结果推广至含负抑制阶的广义质量作用系统（Regime 2A）。

### 1. 两个最核心公式

**（1）任意维有界轨迹的一致持久性（Theorem 1，§3.1）**：设 $N$ 为任意有限下端向实复合物网络，$0 < k_{\min} \le k_{\max}$，$M > 0$，$0 < \delta_0 \le M$。则存在仅依赖于 $(N, k_{\min}, k_{\max}, M, \delta_0)$ 的常数 $\varepsilon > 0$，使得对任意取值于 $[k_{\min}, k_{\max}]$ 的可测速率历史 $\kappa$、任意满足 $\delta_0 \le x_{0,i} \le M$ 的初值以及满足先验上界 $x_i(t) \le M$ 的全局正 Carathéodory 解 $x(t)$，均有

$$\forall t \ge 0,\ \forall i \in \{1,\dots,d\}: \quad \bigl(\delta_0 \le x_i(0) \le M \ \wedge\ x_i(t) \le M\bigr) \;\Longrightarrow\; x_i(t) \ge \varepsilon > 0.$$

特别地，$\liminf_{t\to\infty} x_i(t) \ge \varepsilon$。当复合物为非负整数且速率恒定时，这直接解决了 Pantea（2012）与 Craciun–Nazarov–Pantea（2013）提出的高维下端向持久性问题（Corollary 1）。弱可逆网络都是下端向网络，复平衡质量作用系统的正轨迹有界，因此 Theorem 1 包含全局吸引子猜想的持久性一步，但不主张轨迹收敛。本文直接复用 `openai/math` Result 149 的单边仿射证书；与该结果的永久性定理不同，本文以先验上界为假设，证明一般下端向实复合物网络有界轨迹的持久性。

**（2）三维 7 反应有限时间爆破分离见证 $N_{3\mathrm{D}}$（Lemma 7、Lemma 8、Theorem 2、Proposition 7，§4）**：在物种 $(X,Y,Z)$ 上由循环催化（$e_1,e_2,e_3$）、二次降解（$e_4,e_5,e_6$）与三次自催化（$e_7: 3Z \to 4Z$）构成的经典质量作用网络，其向量场为

$$\dot{x} = z - x^2, \qquad \dot{y} = x - y^2, \qquad \dot{z} = y - 2z^2 + z^3.$$

该网络严格满足下端向性（Proposition 4），但既非普通端向（在 $r=(0,0,-1)$ 处 $e_7$ 给出负漂移）亦非弱可逆（零复合物 $(0,0,0)$ 出度为零，Proposition 5）。它在 $(1,1,1)$ 处拥有局部渐近稳定的正平衡点（特征多项式 $\lambda^3+5\lambda^2+8\lambda+3$，Proposition 6），吸引域内每条轨迹都持久，同一紧初值集上的轨迹共用一个正下界（Corollary 3）；但从正初值 $(1,1,4)$ 出发不存在任何全局正解（Theorem 2），最大解在 $T_{\max} \le \tfrac{1}{4}$ 内发生有限时间爆破 $z(t) \to +\infty$（Proposition 7）。

### 2. 结构类别与本文结论对比

| 网络类别 / 结果 | 测试方向 $r$ | 需弱可逆 | 自动排除爆破 | 可测时变速率 | 实指数复合物 | 形式化验证 |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| 弱可逆（OpenAI 2026） | 全部 $\mathbb{R}^d$ | 是 | 是 | 否 | 否 | 是 |
| 普通端向（Mislan / Craciun 2026） | 全部 $\mathbb{R}^d$ | 否 | 是 | 是 | 是 | 是 |
| 正横截（Feliu 2026） | 横截条件 | 否 | 不适用（与下端向互不包含） | 否 | 否 | 否 |
| 下端向，$\dim S \le 2$（Pantea 2012） | $\mathbb{R}_{\ge 0}^d$ | 否 | 否 | 否 | 否 | 否 |
| **下端向，任意 $d \ge 1$（本文 Theorem 1）** | $\mathbb{R}_{\ge 0}^d$ | **否** | **否（需上界 $M$）** | **是** | **是** | **是** |
| **Regime 2A 广义质量作用（本文 Theorem 3）** | 联结类内 $\mathbb{R}_{\ge 0}^d$ | **否** | **否（需上界 $M$）** | **是** | **是（含负抑制阶）** | **是** |

此外，二维 3 反应下端向网络 $N_{\mathrm{c}}$（$0 \to X,\; 0 \to Y,\; X+Y \to Y$，单位速率，Proposition 1）从 $(\tfrac{1}{2}, 2)$ 出发拥有全局正解 $y(t) = 2+t$ 与 $x(t) \to 0$。这排除了“只要解全局存在就无需上界”的侥幸心理，与 $N_{3\mathrm{D}}$ 的有限时间爆破共同刻画了先验上界条件的不可削弱性。

---

## 三、证明的灵魂：把“封闭盒子”改造成“单侧防撞墙”

如果把普通端向网络的双边屏障比作一个同时封住地板与天花板的**封闭盒子** $[h, h^{-1}]^d$，那么本文的核心洞察在于：在下端向网络中，天花板本来就可能被冲破（如 $N_{3\mathrm{D}}$），试图用反应结构去封天花板注定失败；正确做法是用先验上界 $M$ 预先把轨迹压在半高之下，只在地板附近修一道**单侧防撞墙** $[h, 1]^d$。整个证明由四个环环相扣的支点构成：

1. **$S = 2M$ 归一化与上界脱耦（§3.2，Lemma 2、Proposition 2）**：令 $u(t) = x(t)/(2M)$，将比例因子吸收进重标度速率盒 $[\ell, L]$。此时轨迹自动满足 $0 < u_i(t) \le \tfrac{1}{2} < 1$。这留出了整整 $\tfrac{1}{2}$ 的安全余量，使得轨迹永远无法触碰单边盒子的上表面 $u_i = 1$，从而彻底解除了对负斜率方向的需求。
2. **仅实例化在 $[0,1]^d$ 上的单边仿射证书（§3.3 & Appendix A，Proposition 3）**：从外部仅黑盒引用一个关键构件——将仿射逼近定理实例化在区间 $[a,b] = [0,1]$ 而非 $[-1,1]$。这带来一个决定性后果：有限族 $\Lambda$ 中每一个仿射分支 $r_\lambda \cdot u + c_\lambda(h)$ 的斜率均满足 $r_\lambda \in [0,1]^d \subset \mathbb{R}_{\ge 0}^d$（性质 (C1)），恰好全部落入下端向条件生效的锥内；且当分支 $\lambda$ 在 $u = h^p$ 处取到极小值（激活）时，对数坐标 $p$ 与斜率 $r_\lambda$ 逐分量贴近：$|p_i - r_{\lambda,i}| < \rho(r_\lambda)$（性质 (C2)）。
3. **单一严格见证与漂移预算（§2.2 & §3.4，Lemma 1(c)、Lemma 3、Lemma 4）**：对每个非负斜率 $r_\lambda$，只要存在反向漂移反应（$r_\lambda \cdot \nu_e < 0$），有限网络上的下端向性便保证存在**同一个**正向见证反应 $e^\ast$（$r_\lambda \cdot \nu_{e^\ast} > 0$），其源得分严格小于所有反向反应。借助符号余量 $\rho$ 与一致间隙 $H \in (0,1]$，当 $h^H \le C_{\min}$ 足够小时，单项式优势 $(h^p)^{y_e} \le h^H (h^p)^{y_{e^\ast}}$ 使得 $e^\ast$ 的向内通量独自足以支付全部反向通量，确保每个激活分支满足 $r_\lambda \cdot f_k(h^p) \ge 0$。
4. **Carathéodory 有限极小值单调性与首触矛盾（§3.5–3.6，Lemmas 5–6、式 (3.24)）**：由于速率仅 Lebesgue 可测，轨道 $u(t)$ 只是绝对连续函数。本文证明有限个绝对连续函数的下包络 $F(t) = \min_{\lambda\in\Lambda}(r_\lambda \cdot u(t) + c_\lambda(h))$ 仍绝对连续，且在几乎处处可微点上由 Fermat 极值条件满足 $F'(t) = r_{\lambda_0}\cdot f_{\kappa(t)}(u(t)) \ge 0$，故 $F$ 单调不减。初值在 $h^H < \delta \le u_i(0) \le \tfrac{1}{2}$ 下对应对数坐标 $p_i(0) < H$，迫使初始激活分支 $\lambda_0$ 必为零斜率（$r_{\lambda_0} = 0$，Lemma 6(i)），即 $F(u(0)) = c_{\lambda_0}(h)$。若轨迹在首次触底时刻 $\tau$ 碰到下表面 $u_{i^\ast}(\tau) = h$（即 $p_{i^\ast}(\tau) = 1$），单调性与下包络定义夹出 $F(u(\tau)) = c_{\lambda_0}(h)$，意味着零斜率分支 $\lambda_0$ 在边界依然激活——与 $\rho(0) \le \tfrac{1}{2}$ 所要求的 $|p_{i^\ast}(\tau) - 0| < \tfrac{1}{2}$ 矛盾（Lemma 6(ii)）。

```mermaid
flowchart TD
    A["先验有界轨迹 x(t) ≤ M 与可测速率盒 [k_min, k_max]"] --> B["归一化 u = x/(2M) ∈ (0, 1/2]^d 与重标度速率盒 [ℓ, L]（Lemma 2、Proposition 2）"]
    B --> C["实例化 [0,1]^d 单边仿射证书，所有斜率 r_λ ∈ [0,1]^d（Prop. 3）"]
    C --> D["符号余量 + 单项式优势 + 单一见证漂移预算：r_λ · f_k(h^p) ≥ 0（Lemma 1(c)、Lemma 3、Lemma 4）"]
    B --> E["初值对数坐标 0 < p_i(0) < H，初始激活分支斜率 r_{λ_0} = 0（Lemma 6(i)）"]
    D --> F["Carathéodory 下包络单调性：F(u(0)) ≤ F(u(τ))（Lemma 5, 式 (3.24)）"]
    E --> F
    F --> G["若首触下界 u_{i*}(τ) = h，零斜率分支仍在边界激活，与 |p_{i*}(τ)| = 1 ≥ ρ(0) 矛盾（Lemma 6(ii)）"]
    G --> H["结论：u_i(t) > h，即 x_i(t) ≥ ε = 2Mh（Theorem 1）"]
```

在第五节中，对于满足对角加平移律 $y_e^k = \alpha_{\ell(e)}(D \odot y_e^s) + c_{\ell(e)}$ 的 **Regime 2A 广义质量作用系统**（允许 $c_{\ell(e)}$ 含负分量从而引入抑制性负动力学阶），作者通过**纤维求和同构（fiber-summed isomorphism，Lemma 10）**把在映射 $\phi$ 下重合的不同反应（甚至跨联结类碰撞）无损合并为实复合物网络 $\hat{N}$，证明类内下端向性在映射下保持不变（Lemma 12），从而直接将 Theorem 1 迁移为 Theorem 3。

---

## 四、Lean 4 形式化与严格信任边界

> **构建与审计**：目标目录实测 21 个 `.lean` 模块、2,245 行，零 `sorry`。核心开发在 Lean 4.36.0 / Mathlib 4.36.0 中，基于 `chemlib@v0.29.0` + `FormalChem@v0.6.3` 原生构建，零警告、零错误。v4 已彻底移除第三方 `GAC.Persistence` 依赖：Result 149 的单边仿射证书在开发内原生构造（`Levels.lean`、`Certificate.lean`：`Affine.exists_family`、`Affine.chain`、`Affine.join`、`Affine.smallPower`），边界与漂移估计在 `Geometry.lean`、`Comparison.lean`、`Drift.lean` 中原生证明。四项分析补充证明分别位于 `Escape.lean`、`Stability.lean`、`Bounds.lean` 与 `Explosion.lean`（另有 `Attraction.lean`、`Continuation.lean` 覆盖局部稳定性、开吸引盆与最大解延拓）。

```bash
lake build FormalChemResearch.LowerEndotacticPersistence.Main FormalChemResearch.LowerEndotacticPersistence.Audit
python3 -B scripts/verify.py lower-endotactic-persistence --in-tree-only
```

`Main.lean` 导入完整持久性开发、示例（`Examples`、`Escape`、`Stability`、`Bounds`、`Explosion`）、Regime 2A 结果（`Regime`、`GMAS`）以及分析补充（`Attraction`、`Continuation`）。`Audit.lean` 对全部 108 条公开定理输出 `#print axioms`，全部严格落于标准三条公理 `{propext, Classical.choice, Quot.sound}`，源码目录中无 `private` 声明、无 `sorry`/`admit`/`native_decide`/自定义 `axiom`。

- 二维反例由 `escape2D_massAction`、`escape2D_isLowerEndotactic`（`Examples.lean`）与 `escape2D_global`（`Escape.lean`）形式化：$0<x(t)\le 1/2$、$x(t)\to0$、$y(t)=2+t\to\infty$。
- 三维稳定性由 `blowup3D_linearization`、`blowup3D_characteristic`、`blowup3D_hurwitz`（`Stability.lean`）形式化，结论止于线性化矩阵的精确特征多项式与全部复特征值实部严格为负；没有形式化非线性 Lyapunov 间接法的局部渐近稳定定理，也没有形式化吸引盆开放性。
- 统一紧盒界由 `blowup3D_lower_box`、`blowup3D_z_growth`、`blowup3D_upper_box`、`blowup3D_uniform_compact`（`Bounds.lean`）形式化：任意紧正初值集上的全局正解共用同一正紧盒。论文 Corollary 3 对紧初值集的论证用到轨迹进入正向不变邻域 $V$ 的内部。`Bounds.lean` 不使用吸引域或连续依赖性，而是对指定速率下的全局正解直接估计坐标上下界。
- 极大解存在与有限时爆破由 `blowup3D_exists_maximal`、`blowup3D_explosion`（`Explosion.lean`）形式化：$0<T\le1/4$ 且 $z(t)\to+\infty$（$t\uparrow T$），通过 Mathlib Picard–Lindelöf 局部存在唯一性及重叠区间拼接。论文 Lemma 8 的闭区间估计是严格的 $T<1/4$；取这些闭区间端点的上确界得到 Lean 陈述的非严格最大端点上界。

论文其余主定理、Regime 2A 结果及既有网络结构结论均按声明对应表说明；形式化结果只代表 Lean 内核检查过的精确声明，不自动推出论文中未形式化的更强结论。

---

## 五、意义、开放问题与快速导读路线

### 科学意义与四个开放问题（§6）

Theorem 1 精准划定了“有界性”与“持久性”之间的结构分界：在任意维度、任意实指数、可测时变速率框架下，只要排除逃逸至无穷，下端向性这一最弱几何方向条件就足以保证一致持久。文章在 §6 留下四个自然的后续问题：
1. **定量下界**：目前 $\varepsilon = 2Mh$ 由证书与漂移常数 $C_\lambda$ 构造性地给出，但如何导出对 $(N, k_{\min}, k_{\max}, M, \delta_0)$ 的显式锐界仍待探索；
2. **收敛速率**：在对抗性切换的可测速率下，即使对弱可逆网络，刻画逼近 $\omega$-极限集的速率亦十分微妙；
3. **广义质量作用的最大保持类**：超越 Regime 2A 的非对角动力学可诱发 Hopf 分岔与不稳定正平衡点，哪些更一般的坐标变换能保持下端向性尚未解决；
4. **上边界的结构刻画**：哪些严格弱于普通端向的下端向网络能够自动阻止上界逃逸，从而重新恢复无需先验上界的双边永久性（permanence）。

### 快速导读路线（对应重编译后的 `main.pdf` 与 Lean 模块）

| 阅读目标 | 论文对应章节与页码（[main.pdf](paper/main.pdf)） | 对应 Lean 4 模块 |
| :--- | :--- | :--- |
| 快速把握动机、文献定位与双边/单边几何对比 | §1（pp. 2–4，Table 1 在 p. 3、Figure 1 在 p. 4） | — |
| 形式定义、Carathéodory 解与下端向等价见证 | §2（pp. 4–6，Defs. 1–5、Lemma 1 等） | `Model.lean`, `Geometry.lean` |
| 主定理与单边屏障完整证明 | §3（pp. 6–11，Thm. 1、Prop. 3、Lemmas 2–6、Cors. 1–2） | `Levels.lean`, `Certificate.lean`, `Minimum.lean`, `Drift.lean`, `Comparison.lean`, `Integral.lean`, `Persistence.lean` |
| 二维全局逃逸反例 | §3（p. 6，Proposition 1） | `Escape.lean`（配合 `Examples.lean` 中的 `escape2D_*`） |
| 7 反应三维网络与结构结论 | §4（pp. 11–14，Table 2 在 p. 11、Fig. 2 在 p. 14、Lemma 7–8、Thm. 2、Props. 4–7、Cor. 3） | `Examples.lean`, `Bounds.lean`, `Explosion.lean` |
| 三维线性 Hurwitz 谱与特征多项式 | §4（p. 12，Proposition 6） | `Stability.lean` |
| 三维统一紧盒界 | §4（p. 13，Corollary 3） | `Bounds.lean` |
| 极大正解与有限时爆破 | §4（p. 13，Proposition 7） | `Explosion.lean` |
| 局部稳定性、开吸引盆与最大解延拓 | §4（p. 12，§4.2–4.3） | `Attraction.lean`, `Continuation.lean` |
| Regime 2A 广义质量作用与负抑制阶三维示例 | §5（pp. 14–15，Thm. 3、Cor. 4、Example 1） | `Regime.lean`, `GMAS.lean` |
| 机器核验架构与声明对应表 | Appendix B（pp. 17–19，表 3 在 p. 18；表 4 在 p. 19） | `Main.lean`, `Audit.lean` |
| 开放问题、AI 贡献披露、单边仿射证书构造梗概与参考文献 | §6–§7、Appendix A（pp. 16–17）；References（p. 20） | `Certificate.lean`, `Levels.lean` |
