# T5 Phase 6E 技术报告：$B$-特征基对角化、$n=1$ Araki–Lieb–Thirring 锚点、以及四条全局提升机制的判决

> 交付目录：`Conjectures/RefinedBMV/phase6e_homotopy/`
> 承接 Phase 6C（`REPORT_PHASE6C_QAS.md`，定理 C1 的无穷小谱归约与核心四元型 $\mathcal Q_m$）。
> 证据分级沿用 `REPORT_PHASE5.md` §1.2：**等级 A**（Lean 4 内核）/ **等级 B**（零求解器依赖的精确有理或 $\mathbb{Q}(i)$ 证书）/ **数值探索**。
> 全部数值断言由本目录脚本产出，可单命令复现（§5）。**零 GPU、零 Slurm、纯 CPU、≤4 worker。**

记号（与 `common6c.py` / PHASE6_DESIGN.md 完全一致）：$A\succeq0$，$B$ Hermitian，
$\operatorname{wordAvg}(n,m,A,B)=W_{n,m}=\binom{n+m-1}{m-1}^{-1}\sum_{|c|=n}\operatorname{Re}\operatorname{Tr}(BA^{c_1}B\cdots BA^{c_m})$，
$\Delta_{n,m}=W_{n,m}-\operatorname{Re}\operatorname{Tr}((A^{n/m}B)^m)$，$(E_{n,m}):\Delta_{n,m}\ge0$。连续（$\infty$）版 $\operatorname{wordAvg}_\infty(H,B)=\mathbb E_{s\sim\mathrm{Unif}(\Delta_{m-1})}\operatorname{Tr}(\prod_j e^{s_jH}B)=\frac{d^m}{dt^m}\big|_0\operatorname{Tr}e^{H+tB}$，barycenter $=\operatorname{Tr}((e^{H/m}B)^m)$，$\Delta_{\infty,m}=\operatorname{wordAvg}_\infty-\operatorname{Re}\,$barycenter，$(\mathcal C_m):\Delta_{\infty,m}\ge0$。

---

## §0 结论摘要（先给判断）

### 0.1 三条硬结论

| 编号 | 结论 | 性质 | 证据等级 |
| :--- | :--- | :--- | :--- |
| **C1** | **$\mathcal Q_m\ge0$ 被彻底证明（闭合 Phase 6C §4 项1）**。在 $B=U\Lambda U^*$ 的特征基下、置 $X=U^*DU$（Hermitian），对一切 $m\ge2$、一切 $d$：<br>$$\boxed{\mathcal Q_m(D,B)=\frac{m}{2}\sum_{k=1}^{m-1}\sum_{a,b=1}^{d}\lvert X_{ab}\rvert^2\,(\lambda_a^k-\lambda_b^k)(\lambda_a^{m-k}-\lambda_b^{m-k})}$$<br>**每一项逐点非负、零抵消**：偶 $m$ 对**任意实** $\lambda$（任意 Hermitian $B$，含不定），奇 $m\ge3$ 对 $\lambda\ge0$（PSD $B$）。常数 $\tfrac{m}{2}$ 精确。 | **新定理（已精确核验）** | **等级 B，可直接 Lean 化** |
| **C2** | **$n=1$ 锚点就是 Araki–Lieb–Thirring**。$\operatorname{wordAvg}(1,m,A,B)=\operatorname{Tr}(AB^m)$（精确）；$(E_{1,m})$ 对 PSD $B$ 即经典 ALT（$p=m$）；对**偶 $m$、任意不定 Hermitian $B$**，有三行证明：$\operatorname{Re}\operatorname{Tr}((A^{1/m}B)^m)=\sum\lvert\mu_i\rvert^m\overset{\text{Weyl}}{\le}\sum\sigma_i^m=\operatorname{Tr}((\lvert B\rvert A^{2/m}\lvert B\rvert)^{m/2})\overset{\text{ALT}}{\le}\operatorname{Tr}(AB^m)$。链路逐条数值核验。 | **定理（恒等式精确 + 链路核验）** | **等级 B，可 Lean 化** |
| **C3** | **四条「从 $\{n=1,\ \epsilon\to0\}$ 提升到 $\{$全 $n$，有限谱$\}$」的全局机制全部 FAIL**——本阶段未找到全局证明引擎，并给出每条的精确证伪见证：<br>① homotopy 单调（$\rho_m'(s)\ge0$、log-导数、离散 $n$-单调）**均假**；② Taylor 逐项正性因**奇次系数 $c_3,c_5$ 变号**而假；③ 特征值弱多数化/$\lambda_{\max}$ 提升在 **$n\ge2$ 即被 dps=60 反例推翻**；④ 奇异值 log-多数化大幅为负（$\sim-680$）。 | **证伪（高精度反例）** | **数值 + dps=60 复核点** |

### 0.2 一句话判断

Phase 6E 把 Phase 6C 遗留的唯一解析目标——「$\mathcal Q_m\ge0$ 的相邻对项」——**彻底闭合**：切到 $B$ 的特征基后，$\mathcal Q_m$ 是一个**逐项非负、零抵消**的四元型，相邻对与对角对不再需要分别处理，整体一次性证正。同时确认 $n=1$ 锚点**字面就是 ALT**，且偶 $m$ 不定 $B$ 版本有 Weyl 多数化 + ALT 的三行证明。**两条都可立即 Lean 化（等级 A 候选）。** 但任务书设想的四条全局提升路径**全部被证伪**：最尖锐的是「特征值弱多数化 / $\lambda_{\max}$」——它只在 $n=1$（ALT，恰紧）成立，$n\ge2$ 就出现 dps=60 确认的真实反例（谱比仅 $4.08$ 的良态见证即给 $-1.1\times10^{-5}$ 的 $\lambda_{\max}$ 违反）；「奇异值 log-多数化」被 Araki 反量级地否定。**结论：refined BMV 的全局引擎不在这四条里；真正硬的正向产物是 C1、C2 两条引理。**

---

## §1 定理 C1：$\mathcal Q_m\ge0$ 的 $B$-特征基证明（PROVEN，Lean-ready）

### 1.1 恒等式与推导

$\mathcal Q_m(D,B)=\sum_{i_1,\dots,i_m}\big(\sum_{r<s}(\delta_{i_r}-\delta_{i_s})^2\big)B_{i_1i_2}\cdots B_{i_mi_1}$，$D=\operatorname{diag}(\delta)$ 实对角，$B$ Hermitian。推导三步（全部精确，无求解器）：

1. **循环对称归约**。循环乘积 $\Pi=\prod_r B_{i_ri_{r+1}}$ 在指标循环移位下不变，故 $\sum_{\vec i}(\delta_{i_r}-\delta_{i_s})^2\Pi$ 只依赖线性间隔 $k=s-r$，记为 $T_k$；且 $T_k=T_{m-k}$。配对计数给出
   $$\mathcal Q_m=\sum_{k=1}^{m-1}(m-k)T_k=\tfrac{m}{2}\sum_{k=1}^{m-1}T_k .$$
2. **插入对角 $D$ 的迹形式**。$\sum_{\vec i}\delta_{i_1}^2\Pi=\operatorname{Tr}(D^2B^m)$，$\sum_{\vec i}\delta_{i_1}\delta_{i_{1+k}}\Pi=\operatorname{Tr}(DB^kDB^{m-k})$，故
   $$T_k=2\operatorname{Tr}(D^2B^m)-2\operatorname{Tr}(DB^kDB^{m-k}).$$
3. **$B$-特征基对角化**。$B=U\Lambda U^*$，$X:=U^*DU$（Hermitian），则 $\operatorname{Tr}(D^2B^m)=\operatorname{Tr}(X^2\Lambda^m)=\sum_{ab}|X_{ab}|^2\lambda_b^m$，$\operatorname{Tr}(DB^kDB^{m-k})=\operatorname{Tr}(X\Lambda^kX\Lambda^{m-k})=\sum_{ab}|X_{ab}|^2\lambda_a^{m-k}\lambda_b^k$。对称化并因式分解：
   $$T_k=\sum_{a,b}|X_{ab}|^2\big[\lambda_a^m+\lambda_b^m-\lambda_a^{m-k}\lambda_b^k-\lambda_a^k\lambda_b^{m-k}\big]=\sum_{a,b}|X_{ab}|^2(\lambda_a^k-\lambda_b^k)(\lambda_a^{m-k}-\lambda_b^{m-k}).$$

合起来即框式恒等式，常数 $\tfrac{m}{2}$ 精确。

### 1.2 逐点非负（零抵消）——核心新内容

对每个 $(a,b,k)$，项 $(\lambda_a^k-\lambda_b^k)(\lambda_a^{m-k}-\lambda_b^{m-k})\ge0$，理由只用**奇偶同号**：
- **偶 $m$**：$k$ 与 $m-k$ 同奇偶。都奇 $\Rightarrow$ 两因子均随 $\lambda$ 严格单调，同号于 $(\lambda_a-\lambda_b)$；都偶 $\Rightarrow$ 两因子均同号于 $(|\lambda_a|-|\lambda_b|)$。故**对任意实 $\lambda$**（任意不定 Hermitian $B$）逐点 $\ge0$。
- **奇 $m\ge3$**：$k,m-k$ 异奇偶，但 $\lambda\ge0$（PSD $B$）时 $t\mapsto t^j$ 在 $[0,\infty)$ 单调，两因子同号于 $(\lambda_a-\lambda_b)$，$\ge0$。奇 $m$ 若允许不定 $\lambda$ 则可为负（见证：$m=3,k=1,\lambda=(1,-3)$，项 $=-32$）。

于是 $\mathcal Q_m=\tfrac m2\sum_{k,a,b}(\ge0)\ge0$，**无任何抵消**。这比 Phase 6C §3.5 更强：6C 只逐点证出「对角对项」$\sum_{ik}(\delta_i-\delta_k)^2|(B^2)_{ik}|^2\ge0$，而「相邻对项」$\operatorname{Tr}(KB^{m-1})$ 符号未定；$B$-特征基把**整个** $\mathcal Q_m$ 一次签正，相邻/对角之分被消解。

### 1.3 核验（`probe1_qm_identity.py`，`out/probe1_qm_identity.json`）

| 项 | 方式 | 结果 |
| :-- | :-- | :-- |
| 组合式 $=$ 迹形式 $=$ 特征基式 | **精确 $\mathbb Q(i)$**（有理 Cayley 酉 $U$ 构造 $B=U\Lambda U^*$，$X=U^*DU$ 全有理），$m=2\ldots6$，$d=2,3,4$，各 3 组随机有理 $(D,B)$ | **全等（零容差）** |
| 同上，大 $m$ | 高精度浮点，$m=7,8$，$d=3$ | 相对误差 $2.6\times10^{-15}$、$8.9\times10^{-15}$ |
| 逐点项最小值（偶 $m$，任意实 $\lambda$，$241^2$ 网格） | $m=2,4,6,8$ | 均 $=0$（从不为负） |
| 逐点项最小值（奇 $m$，$\lambda\ge0$） | $m=3,5,7$ | 均 $=0$；不定 $\lambda$ 时 $-256,-10958,-427782$ |
| 全局 $\min \mathcal Q_m/\|D\|^2\|B\|_F^m$（Nelder–Mead 多起点） | $m=2\ldots6$，$d=3,4,5$，偶 $m$ Hermitian / 奇 $m$ PSD | 15 格全 $\ge0$（$10^{-22}\sim10^{-6}$，退化方向趋 0） |

### 1.4 可直接形式化的 Lean 4 命题

> **定理（$\mathcal Q_m\ge0$）**。设 $B\in M_d(\mathbb C)$ Hermitian，谱 $\lambda$，$D$ 实对角，$X=U^*DU$（$B=U\Lambda U^*$）。则 $\mathcal Q_m(D,B)=\tfrac m2\sum_{k=1}^{m-1}\sum_{a,b}|X_{ab}|^2(\lambda_a^k-\lambda_b^k)(\lambda_a^{m-k}-\lambda_b^{m-k})$，且在「偶 $m$ 任意 Hermitian $B$」或「奇 $m\ge3$、$B\succeq0$」下非负。
> **证明骨架**：恒等式 = §1.1 三步（迹的循环性 + $\Lambda$ 对角）；非负 = §1.2 奇偶同号引理（单变量 $\mathbb R$ 上 $t^k$ 的单调性）。两步都在 Mathlib 现有能力内（`Matrix.trace_mul_comm`、`Finset.sum_nonneg`、幂函数单调）。

**重要边界**：C1 证明的是 Phase 6C 定理 C1 中 $\Delta_{n,m}$ 的 $\epsilon^2$ 系数非负（无穷小谱方向），**不是** $(E_{n,m})$ 本身——有限谱与 $O(\epsilon^3)$ 控制项不在其内。但「若 $\mathcal Q_m<0$ 则 $(E_{n,m})$ 必假」的反向通道由此**永久关闭**：反例不可能来自无穷小谱方向。

---

## §2 定理 C2：$n=1$ 锚点 $=$ Araki–Lieb–Thirring（PROVEN，Lean-ready）

### 2.1 $\operatorname{wordAvg}(1,m,A,B)=\operatorname{Tr}(AB^m)$（精确）

$|c|=1$ 的 $m$ 个合成各恰一个 $c_r=1$，对应词 $B^{r}A B^{m-r}$，迹经循环性全等于 $\operatorname{Tr}(AB^m)$（实值）。$\binom{m}{m-1}=m$ 个相同项平均即 $\operatorname{Tr}(AB^m)$。`probe2_alt_n1.py` 以精确 $\mathbb Q(i)$ 对 $m=2\ldots6$、$d=3$ 核验：`W1_wordavg1_eq_TrABm_exact = True`。

### 2.2 $(E_{1,m})$ 就是 ALT

代入即 $(E_{1,m}):\operatorname{Re}\operatorname{Tr}((A^{1/m}B)^m)\le\operatorname{Tr}(AB^m)$。令 $X=A^{1/(2m)}\succeq0$，则 $\operatorname{Tr}((A^{1/m}B)^m)=\operatorname{Tr}((XBX)^m)$，经典 **Araki–Lieb–Thirring**（$P=B$ 或 $|B|$，$Q=X^2=A^{1/m}$，指数 $p=m$）给出 $\operatorname{Tr}((XBX)^m)\le\operatorname{Tr}(X^{2m}B^m)=\operatorname{Tr}(AB^m)$。对 **PSD $B$** 这是 1990 Araki 定理的直接特例。

### 2.3 偶 $m$、任意不定 Hermitian $B$ 的三行证明

目标：$\operatorname{Re}\operatorname{Tr}((A^{1/m}B)^m)\le\operatorname{Tr}(AB^m)$，$B$ 不定、$m$ 偶。链条（$X=A^{1/m}$，$\mu_i=$ 实特征值 of $XB$，$\sigma_i=$ 奇异值 of $XB$）：
$$\operatorname{Re}\operatorname{Tr}((XB)^m)=\sum_i\mu_i^m=\sum_i|\mu_i|^m\ \overset{(\mathrm L1)\,\text{Weyl}}{\le}\ \sum_i\sigma_i^m=\operatorname{Tr}((BX^2B)^{m/2})\ \overset{(\mathrm L2)}{=}\ \operatorname{Tr}((|B|X^2|B|)^{m/2})\ \overset{(\mathrm L3)\,\text{ALT}}{\le}\ \operatorname{Tr}(X^mB^m\!\cdot\!X^m)=\operatorname{Tr}(AB^m).$$
- $(\mathrm L1)$ $XB$ 相似于 $X^{1/2}BX^{1/2}$ 故特征值实；偶 $m$ 下 $\sum\mu_i^m=\sum|\mu_i|^m$；Weyl log-多数化 $|\mu|\prec_{\log}\sigma$ 给 $\sum|\mu_i|^m\le\sum\sigma_i^m$。
- $(\mathrm L2)$ $B=S|B|$（符号算子 $S^2=I$）$\Rightarrow\operatorname{Tr}((BX^2B)^{m/2})=\operatorname{Tr}((|B|X^2|B|)^{m/2})$。
- $(\mathrm L3)$ ALT（$p=m/2$）：$\operatorname{Tr}((|B|X^2|B|)^{m/2})\le\operatorname{Tr}((X^2)^{m/2}(B^2)^{m/2})=\operatorname{Tr}(AB^m)$（偶 $m$ 下 $(B^2)^{m/2}=B^m$）。

**任务书给出的字面链 $(\mathrm T1):|\operatorname{Tr}((XB)^m)|\le\operatorname{Tr}((X|B|)^m)$ 亦成立**（见 §2.4 核验）；它与上面的 Weyl 链是两条独立通路，均闭合偶 $m$ 不定 $B$ 情形。

### 2.4 核验（`out/probe2_alt_n1.json`）

| 链路 | 含义 | 400 组随机 $(A\succeq0,B\,\mathrm{Herm})$，$m\in\{2,4,6\}$ | 结论 |
| :-- | :-- | :-- | :-- |
| L1 | $\sum\sigma_i^m-\sum|\mu_i|^m\ge0$（Weyl） | $\min=+9.7\times10^{-3}$ | 成立 |
| L2 | $\operatorname{Tr}((BX^2B)^{m/2})=\operatorname{Tr}((|B|X^2|B|)^{m/2})$ | 最大相对误差 $1.2\times10^{-14}$ | 恒等 |
| L3 | ALT（$p=m/2$） | $\min\text{slack}=-3.2\times10^{-12}$（即 $\ge0$，等号可达） | 成立 |
| T1 | $\operatorname{Tr}((X|B|)^m)-|\operatorname{Tr}((XB)^m)|\ge0$ | $\min=-3.5\times10^{-11}$（$\ge0$），`T1_holds=True` | 成立 |

$(E_{1,m})$ 对抗性极小化（Nelder–Mead 15 起点，归一化缺陷）：$m=2\ldots6$、PSD 与偶 $m$ Hermitian、$d=3,4$ 共 16 格，$\min$ 缺陷 $\in[-4.6\times10^{-14},+1.4\times10^{-11}]$——全部为 $0^+$（ALT 恰紧），**无一负值**。

### 2.5 Lean 化状态

$\operatorname{wordAvg}(1,m)=\operatorname{Tr}(AB^m)$ 与「$(E_{1,m})\Leftrightarrow$ ALT」是纯代数 + 一次 ALT 调用。**前提**：Mathlib 目前**没有** Araki–Lieb–Thirring 与 Weyl 多数化的成品定理，需先行形式化 ALT（$\operatorname{Tr}((Q^{1/2}PQ^{1/2})^r)\le\operatorname{Tr}(P^rQ^r)$，$r\ge1$）或引用反对称张量幂证法。这是 C2 升级等级 A 的唯一前置依赖。

---

## §3 四条全局提升机制的判决（observation 3）

**判决总表**（PASS = 全局候选引擎；FAIL = 被证伪，附最尖锐见证）：

| 机制 | 具体命题 | 判决 | 最尖锐见证 |
| :-- | :-- | :-: | :-- |
| **M1a** | $\rho_m(s)=\operatorname{wordAvg}_\infty(sH,B)/\mathrm{bary}(sH,B)$ 对 $s>0$ 单调非减 | **FAIL** | N1（$d=5$）$m=4$ herm：$\rho$ 前向差 $-0.152$ |
| **M1b** | $f(s)=\Delta_{\infty,m}(sH,B)$（$\operatorname{Tr}H=0$）单调非减 / $\ge0$ | 不成引擎 | $m\le5$ 测试内成立但 $=(\mathcal C_m)$ 自身限制在射线上；$m=6$ 触分辨率下限 |
| **M1c** | $\frac{d}{ds}\log\operatorname{wordAvg}_\infty\ge\frac{d}{ds}\log\mathrm{bary}$ | **FAIL** | 随 M1a 同假（N1） |
| **M1d** | $n\mapsto\operatorname{wordAvg}(n,m)/\mathrm{target}(n,m)$ 对 $n$ 单调非减（归纳步） | **FAIL** | 良态随机谱即非单调，如 $m=3$：$r_1{=}1.566\to r_{12}{=}1.390$ |
| **M2** | $\Delta_{\infty,m}(sH,B)=\sum c_k s^k$ **逐项**正性（$c_{2k}\ge0$ 足以证） | **FAIL** | 偶次 $c_2,c_4,c_6\ge0$（$m=4$），但**奇次 $c_3,c_5$ 变号** |
| **M3** | $\lambda(\mathrm{Herm}\,W_{n,m})$ 弱多数化 $\lambda(\mathrm{Herm}\,T)$ / $\lambda_{\max}$（反对称张量提升） | **FAIL（$n\ge2$）** | dps=60 反例：$m4\,n3\,d4$（谱比 4.08）$\lambda_{\max}$ 差 $-1.14\times10^{-5}$ |
| **M4a** | 奇异值弱 log-多数化 $\sigma(T)\prec_{w\log}\sigma(W)$（Araki 乘性引擎） | **FAIL（大幅）** | 最尖锐 slack $\approx-683$（$m=4$） |
| **M4b** | $B$-特征基 pinching 升 $(E)$ | 平凡恒等 | $\operatorname{Tr}(AB^m)\equiv\operatorname{Tr}(P_B(A)B^m)$，不提供提升 |

**一句话**：没有全局引擎落在这四条里。最接近的是 M3（$n=1$ 恰紧，良态谱下也只差 $10^{-5}$），但它在 $n\ge2$ 被**高精度确证的真实反例**推翻；其余三条更早、更大幅地失败。

### 3.1 M1 — 谱缩放 homotopy 与离散 $n$-单调（`probe3_homotopy.py`）

连续 $\operatorname{wordAvg}_\infty$ 以 Cauchy 围道在浮点下算（$=\frac{d^m}{dt^m}|_0\operatorname{Tr}e^{sH+tB}$），与 mpmath 的 Opitz 除差实现交叉核验，**最大相对误差 $1.9\times10^{-12}$**。

- **M1a / M1c（FAIL）**：N1 见证 $H=\operatorname{diag}(-12,0,0,0,12)$ 上 $\rho_m(s)$ 明确非单调：$m=4$ herm 前向差 $-0.152$、$m=4$ psd $-3.5\times10^{-3}$、$m=6$ psd $-4.0\times10^{-3}$（远超 $10^{-12}$ 噪声）。log-导数不等式随之为假。**$\rho'(s)\ge0$ 引擎死亡。**（注：对**随机中等谱**的对抗搜索只把 $\rho$ 前向差压到 $-5.6\times10^{-11}\approx0$——对抗器没找到 N1 式的极端谱，故以结构化 N1 见证为准。）
- **M1b（不成引擎）**：$f(s)=\Delta_{\infty,m}(sH,B)$（traceless $H$）在 N1 与 $m\le5$ 近临界见证上单调且 $\ge0$（N1 的 $f_{\min}=+0.011\sim+0.037$）；$m=6$ 近临界出现 $-3.7\times10^{-7}$，处于围道法 $\rho_t^{-6}$ 放大后的噪声底，**不能读作反例**。但 $f'(s)\ge0$ 即 $(\mathcal C_m)$ 限制在射线 $\{sH\}$ 上——证它不比证 $(\mathcal C_m)$ 本身更容易，**不是可用的简化**。
- **M1d（FAIL，归纳步证伪）**：$r(n)=\operatorname{wordAvg}(n,m)/\mathrm{target}(n,m)$ 对 $n=1\ldots12$ 单调性 **28 格仅 6 格成立**。失败非仅由 $\mathrm{target}\to0$ 的病态引起——**良态 $O(1)$ 比值亦非单调**：$m=3$ 随机谱 $r_1=1.566,\dots,r_{12}=1.390$（前向差 $-0.24$）；$m=5$ 随机谱 $1.763\to1.562$（$-0.105$）。$r(n)\ge1$（即 $(E_{n,m})$）处处成立，但**比值在 $n$ 上既非单调、最小值也不可靠地落在 $n=1$**。故「ALT 做底 + 比值单调做归纳」这条看似最优美的引擎**不成立**。

### 3.2 M2 — 高阶 Taylor / $B$-特征基逐项正性（`probe4_taylor.py`）

恒有 $c_0=c_1=0$（两平均共享一阶 $t$-导数 $\operatorname{Tr}(HB^m)$，对任意 $H$）；$c_2\ge0$（$=\mathcal Q_m$ 的正倍数，§1 已证）。围道取系数与 mpmath `taylor` 交叉核验（$m=4$，$c_2..c_6$ 逐位一致，见证 $c=[0,0,0.963,0.128,0.0562,0.0076,0.0015]$）。

对抗性极小化（traceless $H$，归一化）：$m=4$ 的 $\min c_4=-5.5\times10^{-10}$、$\min c_6=-2.3\times10^{-9}$——均在 $m=4$ 围道精度（$\sim10^{-9}$）内等价于 $\ge0$；$m=6$ 的 $\min c_6=-1.5\times10^{-5}$ 处于 $m=6$ 噪声底，**不可判**。

**决定性障碍与 $m,d$ 无关**：奇次系数 $c_3,c_5$ 一般**非零**（见证 $c_3=0.128,c_5=0.0076$），而在 $H\mapsto-H$ 下 $\Delta_{\infty,m}(s(-H))=\Delta_{\infty,m}(-sH)$ 使奇次系数变号，故 $c_3$ 在 traceless $H$ 空间上**符号不定**。于是「每项 $c_ks^k\ge0$」不可能成立，逐项 Taylor 正性天然失败；把级数重新加回得到的正是 $(\mathcal C_m)$ 本身。**偶次系数一致非负（$c_2$ 已证、$c_4,c_6$ 数值支持）是真实的结构加强，但不足以给出逐项证明。**

### 3.3 M3 / M4 — 多数化 / $\lambda_{\max}$ / 反对称张量 / Araki 提升（`probe5_majorization.py`、`probe6_verify_major.py`）

设矩阵词平均 $W=\operatorname{wordavg\_matrix}(n,m,A,B)$，目标 $T=(A^{n/m}B)^m$。$(E_{n,m})$ 即 $\operatorname{Tr}\mathrm{Herm}(W)\ge\operatorname{Tr}\mathrm{Herm}(T)$（$k=d$ 部分和）。

- **M3（特征值弱多数化 / $\lambda_{\max}$，FAIL for $n\ge2$）**：对抗极小化「最尖锐前缀和 slack」$\min_k[\sum_{i\le k}\lambda_i^\downarrow(\mathrm{Herm}\,W)-\sum_{i\le k}\lambda_i^\downarrow(\mathrm{Herm}\,T)]$。$n=1$：slack $\approx-10^{-15}$（恰紧，成立，与 ALT 一致）。$n\ge2$：出现**真实负 slack**，且 **dps=60 mpmath 重算与浮点逐位吻合**（`probe6`）：

  | $m$ | $n$ | $d$ | 谱比 | float slack | mpmath(dps=60) slack |
  | --: | --: | --: | --: | --: | --: |
  | 4 | 2 | 3 | $106.7$ | $-1.93\times10^{-8}$ | $-1.93\times10^{-8}$ |
  | 4 | 3 | 3 | $105.9$ | $-9.42\times10^{-6}$ | $-9.42\times10^{-6}$ |
  | 4 | 3 | 4 | $\mathbf{4.08}$ | $-1.14\times10^{-5}$ | $-1.14\times10^{-5}$ |

  $\lambda_{\max}$ 版（$k=1$）同步为负、同精度确认。谱比仅 $4.08$ 的**良态**见证即给 $-1.14\times10^{-5}$，排除「病态条件数导致的浮点假象」。**结论：$\lambda(\mathrm{Herm}\,W)$ 不弱多数化 $\lambda(\mathrm{Herm}\,T)$（$n\ge2$），故 Ky Fan / 反对称张量幂 $\Lambda^k$ 的特征值提升路径被证伪；它只在 $n=1$（ALT）恰好成立。**
- **M4a（奇异值弱 log-多数化，FAIL 大幅）**：$\min_k[\sum_{i\le k}\log\sigma_i(W)-\log\sigma_i(T)]$ 的最尖锐值 $\approx-683$（$m=4$）、$\approx-34$（$m=3$），各 $n$ 皆然。Araki 赖以成立的**乘性（奇异值 log-多数化）引擎在此方向反量级地不成立**。
- **M4b（pinching，平凡）**：$B$-特征基上 $\operatorname{Tr}(AB^m)=\operatorname{Tr}(P_B(A)B^m)$ 是**恒等式**（$B^m$ 对角，只有 $A$ 的 $B$-对角进入；200 组测试 $\min/\max=\pm6\times10^{-12}$）。它不触及 $T=(A^{n/m}B)^m$（后者不只依赖 $A$ 的 $B$-对角），**不提供提升**。Lieb 凹性 / Epstein / Golden–Thompson 等更一般算子不等式未发现可直接闭合 $(E_{n,m})$ 的形式。

---

## §4 精确的下一步（按优先级）

1. **Lean 化 C1（$\mathcal Q_m\ge0$）**：恒等式（迹循环性 + $\Lambda$ 对角）+ 奇偶同号逐点非负引理。Mathlib 现有能力即可，**无外部依赖**，是本阶段唯一零前置、可立即升等级 A 的产物。建议先做 $m=4$，再推一般 $m$。
2. **Lean 化 C2（$n=1$）**：先形式化 Araki–Lieb–Thirring（$\operatorname{Tr}((Q^{1/2}PQ^{1/2})^r)\le\operatorname{Tr}(P^rQ^r)$，$r\ge1$）——这是**唯一前置依赖**，可经反对称张量幂 + log-多数化证；再把 $\operatorname{wordAvg}(1,m)=\operatorname{Tr}(AB^m)$ 与偶 $m$ 不定 $B$ 的 Weyl 链接上。
3. **放弃四条全局机制**（M1a/c、M1d、M2 逐项、M3/M4）：本阶段已证伪，不应再投入。特别是「ALT 做底 + 比值/多数化做归纳」这条最诱人的路——比值非单调、多数化 $n\ge2$ 即破。
4. **真正的开放缺口**：从已证的 $\{n=1$ ALT，无穷小谱 $\mathcal Q_m\ge0\}$ 到有限谱、全 $n$ 的 $(E_{n,m})$，仍缺一个**非逐项、非单调、非乘性多数化**的机制。候选新方向（本阶段未证伪、未验证）：(a) 以 ALT 为底的**非比值型**插值（如对 $A\mapsto A^p$ 的凹性 / Epstein 型，而非 $n$-离散归纳）；(b) 生成函数层面（6C A2/A3）把全 $n$ 一次处理的**算子值**（非特征值）不等式；(c) $\Delta_{\infty,m}$ 的**非线性**（非逐项）SOS / moment 证书。
5. **不要再试**：逐点于 $c$ 的核（6C N2.1）、$c$-凸性、$d$-无关 2 步 trace-SOS（6C §2.4）、本阶段的 M1a/c、M1d、M2 逐项、M3、M4a。

---

## §5 复现

```bash
cd Conjectures/RefinedBMV/phase6e_homotopy
PY=python3
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4

PYTHONDONTWRITEBYTECODE=1 $PY -B -u probe1_qm_identity.py     # C1: Q_m 恒等式 + 逐点非负（精确 Q(i)）
PYTHONDONTWRITEBYTECODE=1 $PY -B -u probe2_alt_n1.py          # C2: n=1 = ALT + Weyl 链核验
PYTHONDONTWRITEBYTECODE=1 $PY -B -u probe3_homotopy.py        # M1: homotopy / 离散 n-单调
PYTHONDONTWRITEBYTECODE=1 $PY -B -u probe4_taylor.py          # M2: Taylor 系数 c_k
PYTHONDONTWRITEBYTECODE=1 $PY -B -u probe5_majorization.py    # M3/M4: 多数化 / lambda_max / pinching
PYTHONDONTWRITEBYTECODE=1 $PY -B -u probe6_verify_major.py    # M3 n>=2 反例的 dps=60 复核
```

共享模块 `common6e.py`：精确 $\mathbb Q(i)$（`Q2`、`qmat_*`、有理 Cayley 酉 `rational_unitary`）、$\mathcal Q_m$ 三评估器（组合/迹形式/特征基）、离散 `wordavg_matrix`、连续 `wordavg_inf`（Opitz 除差，mpmath）。产物 JSON 全部落在 `out/`。

**产物清单**：`out/probe{1..6}_*.json`（数值结论）、`out/probe{2..6}_run.log`（运行日志）。

---

## §6 风险与限制（必须与结论同读）

1. **C1 是无穷小谱方向的二阶项非负，不是 $(E_{n,m})$**。它闭合了 6C 的「$\mathcal Q_m\ge0$ 是否成立」与「相邻对项符号」两个遗留问题，并永久关闭「反例来自无穷小谱」的通道；但有限谱 + $O(\epsilon^3)$ 仍开放。
2. **C2 的 Lean 化依赖 ALT**，Mathlib 暂无成品；在 ALT 进内核前，C2 只是「等级 B（恒等式精确 + 链路数值核验）」。L3 的 slack $-3.2\times10^{-12}$ 与 L1 的裕量 $9.7\times10^{-3}$ 都是浮点，ALT/Weyl 的硬性来自数学定理而非这些数值。
3. **M3/M4 的「FAIL」是硬的**（dps=60 反例，良态谱比 4.08），**M1a/c 的「FAIL」亦硬**（N1 结构见证，$-0.15\gg$ 噪声）；但 **M1b、M2 偶次系数、M4a 的「数值底」判断受围道精度限制**：$m=6$ 的 $\rho_t^{-6}$ 放大使分辨率约 $10^{-5}$，故 $m=6$ 的 $c_6=-1.5\times10^{-5}$、$f_{\min}=-3.7\times10^{-7}$ **不作为反例**，只记为「不可判」。M2 的决定性结论（奇次系数变号）是**代数的**（$H\mapsto-H$ 对称），不依赖围道精度。
4. **对抗优化是有界搜索**（Nelder–Mead 多起点），非全局证明。M3 的反例是**存在性**（找到即为真，已 dps=60 坐实）；M1/M2/M4 的「成立侧」（如偶次 $c_k\ge0$、$n=1$ 多数化恰紧）是**未找到反例**，强度弱于 M3 的证伪。
5. **矩阵词平均的对称化选择**：M3 用的是 $\mathrm{Herm}(W)$（Ky Fan 自然对象）。其他对称化或其他目标矩阵形式**可能**行为不同，本阶段未穷举；但 Ky Fan / $\Lambda^k$ 提升所需的正是 $\mathrm{Herm}$ 部特征值多数化，而它已被证伪。
6. **本阶段未改动** Phase 1–6C 的任何冻结文件；`common6e.py` 为自包含实现（不在运行时依赖其它 worktree）。

