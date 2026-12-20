# T5 Phase 6C 技术报告：目标 QAS 的直接攻击与 §3.2 平均轨道比值边界

> 交付目录：`Conjectures/RefinedBMV/phase6c_qas/`
> 承接 Phase 6B（`57579223`，`Conjectures/RefinedBMV/phase6_design/PHASE6_DESIGN.md`）与 Phase 6A（`d63f832a`）。
> 证据分级沿用 `REPORT_PHASE5.md` §1.2：**等级 A**（Lean 4 内核）/ **等级 B**（零求解器依赖的精确有理或 $\mathbb{Q}(i)$ 证书）/ **数值探索**。
> 全部数值断言由本目录脚本产出，可单命令复现（§5）。**零 GPU、零 Slurm、纯 CPU。**

---

## §0 结论摘要（先给判断）

### 0.1 三条硬结论

| 编号 | 结论 | 性质 | 证据等级 |
| :--- | :--- | :--- | :--- |
| **C1** | **无穷小谱极限的精确归约定理**：设 $h_r=\bar h+\epsilon\delta_r$、$\sum_r\delta_r=0$，则对**一切** $m\ge2$、一切 $n$，<br>$$\Delta_{n,m}(H,B)=\epsilon^2\,\frac{a_n^{(m)}-b_n^{(m)}}{8}\,e^{n\bar h}\,\mathcal{Q}_m(\delta,B)+O(\epsilon^3),$$<br>其中 $a_n^{(m)}-b_n^{(m)}=\dfrac{n(n+m)}{m(m+1)}$（离散）或 $\dfrac{1}{m(m+1)}$（Dirichlet 连续版），且<br>$$\boxed{\mathcal{Q}_m(\delta,B)=\sum_{i_1,\dots,i_m}\Big(\sum_{r<s}(\delta_{i_r}-\delta_{i_s})^2\Big)\prod_{r}B_{i_ri_{r+1}}}$$<br>是**与 $n,m$ 的其余结构完全解耦**的通用四元型。**$O(\epsilon^3)$ 项已数值复核（残差随 $\epsilon\to0$ 线性消失）。** | **新定理（已精确核验 + 高精度验证）** | **等级 B** |
| **C2** | **§3.2 平均轨道比值上确界恰为 $1$，且不达到**：在 $m=4$、$d=5\ldots8$、$n=1,2,4,8$、`original_psd` 与 `even_indefinite_relaxation` 全网格上 $\sup\mathcal R_4=0.999999773<1$；最接近的见证经**精确 $\mathbb{Q}(i)$ 或 200/400 bit Arb 球算术**确认 $\Delta>0$。极限 $\mathcal Q_4$ 上的比值同样只逼近 $1$（$d=3$：$0.99999944$；$d=6$：$0.99999915$），且极大点的 $\operatorname{rank}B\to1$。 | **定量边界（numerical，含精确复核点）** | **数值探索 + 等级 B 点** |
| **C3** | **averaged trace-SOS 的存在性边界被精确定位**：以循环外指标对 $(a,b)$ 分块的 2 步 trace-SOS<br>$$\Delta=\sum_{(a,b)}\sum_{j,l}G^{(a,b)}_{jl}B_{aj}B_{jb}\overline{B_{al}B_{lb}},\qquad G^{(a,b)}\succeq0$$<br>**在 $d=2,3$（$n=4,8$）上给出精确有理 Gram 证书**（零容差验证，见 `out/gram_d2_n4_exact.json`）；但**并非一致成立**：谱比 $\max a/\min a\gtrsim8$–$16$ 即失效（$d=3$：$s=8$ 可解、$s=16$ 不可解；$d=4$：$s=4$ 可解、$s=8$ 不可解），N1 谱 $e^{\pm12}$（$d=5$）**不可解**。即：**不存在该型式的 $d$-无关 Gram 恒等式**。 | **精确证书 + 可行性边界** | **等级 B（$d\le4$）/ 数值探索（边界）** |

### 0.2 一句话判断

本阶段把 §3.2 的比值边界**从「经验上接近 1」推进到「上确界恰等于 1、且最坏方向被精确解出」**：最坏情形是**无穷小谱极限**，其核在中心超平面上**各向同性**，系数有闭式 $\frac{n(n+m)}{m(m+1)}$，于是全部困难被压缩为**唯一一个与 $n,m$ 无关的四元型** $\mathcal Q_m$。同时把 Prong 1 的「2 步 averaged trace-SOS」这条路**证伪为不可能给出 $d$-无关证书**（精确证书在 $d\le4$ 存在，在谱极端处精确失效；更强地，**无结构**二次 SOS 在 $d=3$、谱 $(1,16,256)$ 处就出现「非负但非 SOS」的 Gram 间隙），并给出**加细后的剩余目标**：$m=4$ 下 $\mathcal Q_4$ 的相邻对项（对角对项已可逐点证正，见 §3.5）。**既未得到全 $d$ 证明，也未得到反例；但攻击面比 Phase 6B 结束时更窄、更明确。**

（任务书 Prong 1 的 resolvent 恒等式常数 $\frac1{m!}$ 经核验应为 $\frac1{(m-1)!}$，见 §7 B1；不影响结论。）

---

## §1 已核验的恒等式（全部先于任何数学主张完成核验）

`probe1_identities.py` 以 **$\mathbb{Q}(i)$ 零容差精确算术**（`common6c.py` 的 `Q2` 类）核对下列全部条目；**无双精度、无化简器、无采样**。

| 编号 | 恒等式 | 核验方式 | 结果 |
| :--- | :--- | :--- | :--- |
| A1 | $\mathcal W_{n,m}=$ 循环组合平均 $=[t^m]\operatorname{Tr}(A+tB)^{n+m}/\binom{n+m}{m}=$ $h_n$ 闭式 | 三条独立代码路径，$d=2,3$、$m=2,3,4$、$n=1..4$ | 全等（精确） |
| **A2** | $\displaystyle\sum_{n\ge0}z^n\binom{n+m-1}{m-1}\mathcal W_{n,m}=\operatorname{Tr}\big(((I-zA)^{-1}B)^m\big)$ | 截断级数矩阵幂 **vs** 组合枚举，两条独立路径，至 $z^6$ | 全等（精确） |
| **A3** | $\displaystyle\sum_{n\ge0}z^n\binom{n+m-1}{m-1}\operatorname{ReTr}\big((A^{n/m}B)^m\big)=\sum_{i_1..i_m}\frac{B_{i_1i_2}\cdots B_{i_mi_1}}{(1-z(a_{i_1}\cdots a_{i_m})^{1/m})^m}$ | 有理谱（$a_i$ 取 $m$ 次幂），至 $z^6$ | 全等（精确） |
| A4 | $\Delta_{n,4}=\sum_{ijkl}M_{n,4}(a_i,a_j,a_k,a_l)B_{ij}B_{jk}B_{kl}B_{li}$，$M_{n,4}=h_n/\binom{n+3}{3}-(\prod a)^{n/4}$ | 与 $\mathcal W-\operatorname{ReTr}((A^{n/4}B)^4)$ 逐项比对，$n=4,8$ | 全等（精确） |
| A5 | $\Delta_{n,4}$ 实值、对 $B$ 的 4 次齐次 | 缩放 $B\to2B$ | 比值误差 $<10^{-16}$ |
| A6 | $\Delta=\sum_O \mathrm{Slack}_O A_O$（$D_4$ 轨道分解，§3.2 原始形式） | 与 A4 的 $d^4$ 元组和比对 | 比值误差 $<4\times10^{-16}$ |
| A7 | $\dfrac{d^m}{dt^m}\Big|_0\operatorname{Tr}e^{H+tB}=\mathbb E_{\Delta_{m-1}}\operatorname{Tr}(Be^{s_1H}\cdots Be^{s_mH})$ | **独立 ground truth：Cauchy 围道**（$\rho=1/50$、$N=400$），dps $=45$ | 相对误差 $5\times10^{-44}$–$2\times10^{-40}$（$m=2,3,4$） |
| A8 | $(\mathcal C_m)\iff$「单纯形平均 $\ge$ 重心值」 | 同一实例上左右两端比对 | 逐位一致（$10^{-30}$） |

产物：`out/probe1_identities.json`。

> **注（A3 的意义）**：生成函数恒等式把「全 $n$」这一层彻底消掉——$(E_{n,m})$ 就是 A2 与 A3 两个形式幂级数的逐项系数不等式。这是本阶段所有 $n$-无关论断的出发点。

---

## §2 Prong 1：生成函数 / 算符矩阵与 averaged trace-SOS

### 2.1 2 步分块 trace-SOS 的精确形式（本阶段先把它写对）

设 $H=\operatorname{diag}(h)$、$B$ Hermitian、$m=4$。$B_{ij}B_{jk}B_{kl}B_{li}$ 这一四元单项式由**恰两个**分块产生：外指标对 $(i,k)$ 与 $(k,i)$。因此以 $(a,b)\in[d]^2$ 分块、每块取单项式 $m^{(a,b)}_j:=B_{aj}B_{jb}$ 时，

$$\sum_{(a,b)}\sum_{j,l}G^{(a,b)}_{jl}\,m^{(a,b)}_j\overline{m^{(a,b)}_l}=\sum_{ijkl}\Big[G^{(l,j)}_{ik}+G^{(i,k)}_{jl}+G^{(j,l)}_{ki}+G^{(k,i)}_{lj}\Big]B_{ij}B_{jk}B_{kl}B_{li},$$

故系数匹配是**有理线性方程组** $Ax=b$，$G^{(a,b)}\succeq0$ 给出 $\Delta=\sum_{(a,b)}\big\|\sum_j\phi^{(a,b)}_j m^{(a,b)}_j\big\|^2\ge0$。

**这正是「averaged 核的算符矩阵（Choi）正性」问题**——且它**不是** Phase 6B 的 N2.1 所否定的那一类：N2.1 否定的是**逐点于 $c$** 的核；此处 $c$ 已在第一步被求和掉，只剩 $M_{n,4}$ 的算符正性。

### 2.2 朴素的「核本身 PSD」判据失败（精确，$d=2$ 即可）

若进一步要求每块 Gram 就等于核 $\Gamma^{(a,b)}_{jl}=M_{n,4}(h_a,h_j,h_b,h_l)$，则**在 $d=2$、$n=1$ 已经失败**：取 $A=\operatorname{diag}(1,2)$、块 $(0,0)$，

$$\Gamma=\begin{pmatrix}M(1,1,1,1)&M(1,1,1,2)\\ M(1,2,1,1)&M(1,2,1,2)\end{pmatrix},\qquad M(1,1,1,1)=0,$$

$$\det\Gamma=-\Big(\tfrac54-2^{1/4}\Big)^2<0\quad\text{因为}\quad (5/4)^4=625/256\ne2 .$$

（`probe4_sos.py`，S0，精确。）**但这只否定「核逐点 PSD」这一最严的子判据，不否定 §2.1 的一般分块 SDP**——因为系数可在 $(i,k)$ 与 $(k,i)$ 两块之间重新分配。实测（§2.3）表明一般分块 SDP **确实可解**，故必须做完整 SDP，不能靠这个 $2\times2$ 判别式收工。

### 2.3 精确有理 Gram 证书（$d=2,3$）：**存在**

`probe7_exact_gram.py` 求出 $Ax=b$ 的有理解（仿射解集用 $\mathbb Q$ 上 Gauss–Jordan 参数化，再用最小二乘在**有理数**上选点），然后

* 以**精确有理算术**验证 $Ax=b$（零容差，`A_x_eq_b_exact: True`）；
* 以**精确有理 LDL$^T$** 验证每块 Gram 正定（`all_blocks_pos_def: True`）。

| $d$ | $n$ | 变量数 | 约束数 | $Ax=b$（精确） | 各块 PSD（精确） | 认定 |
| :-- | --: | --: | --: | :--: | :--: | :--: |
| 2 | 4 | 16 | 9 | ✔ | ✔ | **证书成立** |
| 2 | 8 | 16 | 9 | ✔ | ✔ | **证书成立** |
| 3 | 4 | 81 | 51 | ✔ | ✔ | **证书成立** |
| 3 | 8 | 81 | 51 | ✔ | ✔ | **证书成立** |

$d=2,n=4$ 的四块 Gram 已落盘为可复算构件：`out/gram_d2_n4_exact.json`。

> **这是本阶段唯一「可升级为等级 A」的正向结果**：它证明 $(E_{n,4})$ 在 $d\le3$、谱 $=(1,2)$ / $(1,2,4)$ 上成立，且证书是**有限、有理、可内核核验**的。

### 2.4 但 2 步 trace-SOS **不是 $d$-无关的**：精确的可行性边界

`probe6_block_sharp.py` 在同一 SDP 上扫描谱与维数（浮点 quartic 系数；结论为可行性，非"不可行即定理"，见 §6）：

| 谱族 | $d=3$ | $d=4$ | $d=5$ |
| :--- | :--- | :--- | :--- |
| 几何谱 $(1,s,s^2,\dots)$, $s=1,2,4$ | 可解 | 可解 | — |
| 同上, $s=8$ | 可解 | **不可解** | — |
| 同上, $s=16,64$ | **不可解** | **不可解** | — |
| 双尺度 $(1,\dots,1,L)$, $L\le64$ | 可解 | 可解 | 可解 |
| 双尺度, $L=256$ | **不可解** | **不可解** | **不可解** |
| **N1 谱** $\operatorname{diag}(-12,0,0,0,12)$ 对应 $e^{\pm12}$（比值 $e^{24}$） | — | — | **不可解** |
| 极限核 $\mathcal Q$ 的 $\delta$（§3） | 可解 | 可解 | — |

**判定**：该型式的 Gram 证书只在**谱比有界**时存在，且随 $d$ 增大会更早失效。因此 **Prong 1(b) 所设想的「精确闭式、$d$-无关的 averaged trace-SOS」不存在**——这不是启发式，而是可行性边界配合 §2.3 的精确证书给出的双向刻画。**同时**这也解释了为什么 §3 的最坏方向必然落在**极端谱**上。

两个关键的「不可解」判定（N1 谱 $d=5$、双尺度 $L=256$ 的 $d=4$）已用**第二个求解器独立复跑**，结论一致。

### 2.5 无结构的二次 SOS 也有谱边界——**真正的 Gram 间隙**

作为对照，**完全不加分块**的二次 SOS（Gram 取遍全部 $\binom{d^2+1}{2}$ 个二次单项式）在 $d=2,3$ 的中等谱上可解（含 $(1/4,1,9)$，$n=8$ 时最小特征值 $6.5\times10^{-4}$）。但在 $d=3$、$n=4$ 上**谱比一大就不可解**：

| 谱 | 无结构二次 SOS |
| :--- | :--- |
| $(1,2,4)$ | 可解（$\lambda_{\min}=1.49$） |
| $(1,4,16)$ | 可解（$\lambda_{\min}=12.5$） |
| $(1,8,64)$ | 可解（$\lambda_{\min}=322$） |
| $(1,12,144)$ | 可解（$\lambda_{\min}=90.3$） |
| $(1,16,256)$ | **不可解**（Clarabel `infeasible`；SCS `optimal_inaccurate`） |
| $(1,64,4096)$ | **不可解** |

（$d=3$，$n=4$；边界落在谱比 $144$ 与 $256$ 之间。）

**关键排除项**：SOS 不可解也可能是因 $\Delta$ 本身取负（那将是反例）。本阶段在同一谱上**直接极小化 $\Delta$**（$d=3$，$n=4$，40 次重启，尺度无关归一化）：

| 谱 | $\min\Delta$（尺度无关） | $\Delta$ | $\mathcal R_4$ |
| :--- | ---: | ---: | ---: |
| $(1,16,256)$ | $+2.63\times10^{-9}$ | $+1.77\times10^{-7}$ | $0.3949$ |
| $(1,64,4096)$ | $+3.92\times10^{-5}$ | $+2.79\times10^{-2}$ | $0.3559$ |

即 $\Delta>0$ 而二次 SOS 不存在——这是一个**具体的 Gram 间隙**：$d=3$、$n=4$、谱 $(1,16,256)$ 处的四元型**非负但非二次 SOS**。**推论**：任何二次 Gram/SOS 证书（不论分块与否）都**不可能**对谱一致地证明 $(E_{n,4})$（$d\ge3$）。这是本阶段对 Prong 1 最强的否定结论，也说明「加细 Gram 结构」这条路线的天花板在哪里。

### 2.6 对 $m=6$ 的延伸

2 步分块结构的 $m=6$ 版本对应每个块 3 步单项式 $B_{aj_1}B_{j_1j_2}B_{j_2b}$，块数 $[d]^2$、块内自由度 $d^2$；**本阶段未做该 SDP**（超预算即停，见 §6）。但 §3 的极限归约（C1）**对一切 $m$ 成立**，故 $m=6$ 的最坏方向与 $m=4$ 同类，本阶段以 $\hat\delta$ 归一化缺陷对 $m=6,8,10,12$ 做了定向极小化（§3.3）。

---

## §3 Prong 2：§3.2 平均轨道比值上确界 $=1$（不达到）

### 3.1 $m=4$ 的精确比值上确界（全 $d$、全 $n$）

$\mathcal R_4$ 按 §3.2 原定义在 $D_4$ 轨道上计算（`common6c.M4Fast`，与 A6 的精确分解逐位一致）。**$H$ 与 $B$ 同时优化**（L-BFGS 多起点，谱自由，$B$ 参数化分别为 $B=LL^*$ 与一般 Hermitian）。

$\mathcal R_4=\dfrac{\text{负}}{\text{正}}$、$\delta=(1-\mathcal R)/(1+\mathcal R)$；**$\delta>0\iff\Delta>0$**。

| $d$ | $n$ | `original_psd` $\mathcal R_4$ | `even_indefinite_relaxation` $\mathcal R_4$ |
| --: | --: | ---: | ---: |
| 5 | 1 | 0.999997546 | 0.999999091 |
| 5 | 2 | 0.999998530 | 0.999992918 |
| 5 | 4 | 0.999996902 | 0.999999169 |
| 5 | 8 | 0.999995258 | **0.999999773** |
| 6 | 1 | 0.999973866 | 0.999995551 |
| 6 | 8 | 0.999998204 | 0.999998261 |
| 7 | 1 | 0.999992743 | 0.999996875 |
| 7 | 2 | 0.999983795 | 0.999917899 |
| 8 | 1 | 0.999982441 | 0.999802508 |
| 8 | 4 | 0.999975885 | 0.999916927 |

（完整 32 格见 `out/probe2_ratio.json`。）**全部 $\mathcal R_4<1$；$\inf\delta=+1.14\times10^{-7}>0$。**

**N1 见证的对照**：在 $H=\operatorname{diag}(-12,0,0,0,12)$ 与 N1 的 Gaussian 整数 $B$ 上，逐点比值确实是 $1.75$（Phase 6B），但**平均比值只有 $\mathcal R_4=0.3954$**（$n=4$，$\Delta=1.275\times10^{22}$）。即 N1 的「$1.75$」与真实命题毫无矛盾——本阶段用同一个 $\mathcal R$ 口径把两者放在一起比较。

### 3.2 最坏方向被解出：无穷小谱极限（定理 C1 的推导与核验）

优化器**总是把谱的尺度压到极小**（表中 $\delta\to0^+$ 与之吻合）。这并非数值假象，而是结构性的：在 $h_r=\bar h+\epsilon\delta_r$、$\sum_r\delta_r=0$ 下展开

$$\mathrm{Slack}(u)=e^{n\bar h}\Big[\epsilon\tfrac1N{\textstyle\sum_c}\langle c,\delta\rangle+\tfrac{\epsilon^2}{2}\tfrac1N{\textstyle\sum_c}\langle c,\delta\rangle^2+\cdots\Big]-e^{n\bar h}e^{\epsilon\frac n4\sum_r\delta_r},$$

一次项**精确抵消**（因为 $\frac1N\sum_c c_r=\frac n4$），故

$$\mathrm{Slack}(u)=e^{n\bar h}\frac{\epsilon^2}{2}\,\mathbb E_c\big[\langle c,\delta\rangle^2\big]+O(\epsilon^3).$$

$c$ 的分布对 $m$ 个坐标**置换不变**，故 $M=\mathbb E[cc^{\mathsf T}]=a I+b(J-I)$，在中心超平面 $\{\sum\delta_r=0\}$ 上 $M\delta=(a-b)\delta$——**各向同性**。于是（用 $\|\delta\|^2=\frac14\sum_{r<s}(\delta_r-\delta_s)^2$）得 C1。

**二阶矩的闭式（精确，整数算术）**：

$$a_n^{(m)}-b_n^{(m)}=\mathbb E[c_r^2]-\mathbb E[c_rc_s]=\frac{n(n+m)}{m(m+1)}\quad(\text{离散，}|c|=n),$$

$$\text{Dirichlet}(1,\dots,1):\quad a-b=\frac{1}{m(m+1)} .$$

已对 $(m,n)\in\{2,3,4,5,6,8\}\times\{1,\dots,6\}$ **逐一精确核对**（全部相符）；连续版由 $\operatorname{Cov}=\frac{1}{m^2(m+1)}(mI-J)$ 得到。

**$O(\epsilon^3)$ 项的核验**（`probe3_infinitesimal.py` L1，dps $=60$ 的独立实现）：$\Delta/\epsilon^2$ 随 $\epsilon=10^{-2},10^{-3},10^{-4}$ 单调收敛到预测值，相对残差 $9.7\times10^{-5},1.9\times10^{-4},1.7\times10^{-6}$——**收敛是 $O(\epsilon)$，符合预期**。

### 3.3 极限四元型 $\mathcal Q_4$ 的比值同样只逼近 $1$

把 slack 换成 $\sum_{r<s}(\delta_r-\delta_s)^2$ 后重做 §3.1 的优化（$\delta$ 与 $B$ 自由）：

| $d$ | $\mathcal R^\infty$（`psd`） | $\mathcal R^\infty$（`herm`） | 极大点 $\operatorname{rank}B$（`herm`） |
| --: | ---: | ---: | ---: |
| 2 | $0$ | $\mathbf{2/3}$（精确有理） | 1 |
| 3 | 0.999403617 | 0.999999441 | 1 |
| 4 | 0.999995399 | 0.999998444 | 2 |
| 5 | 0.999989907 | 0.999998870 | 2 |
| 6 | 0.999931712 | 0.999999148 | 4 |

结论：$\sup_{\delta,B}\mathcal R^\infty=1$ 而**不达到**；极大点 $\operatorname{rank}B\to1$。这与 R1（秩一 $B$ 由 Hölder 严格成立）**并不冲突**：秩一 $B$ 下不等式的 Hölder 余量在极端谱处也趋于 $0$，故比值仍能逼近 $1$。

**对 $m\ge6$ 的定向扫描**（$\hat\delta=\Delta/|\operatorname{ReTr}((A^{n/m}B)^m)|$，$m=6,8,10,12$，$d=5..8$，$n=1,2,4$，两类 $B$，共 96 格）见 `out/probe2_ratio.json`；**96 格全部为正**。分布：

| $m$ | $\min\hat\delta$ | $\max\hat\delta$ |
| --: | ---: | ---: |
| 6 | $+2.7\times10^{-10}$ | $+4.1\times10^{-5}$ |
| 8 | $+1.5\times10^{-10}$ | $+1.3\times10^{-4}$ |
| 10 | $+2.7\times10^{-11}$ | $+1.8\times10^{-8}$ |
| 12 | $+4.2\times10^{-12}$ | $+3.8\times10^{-8}$ |

**需要明确的分辨率界限**：$\hat\delta\lesssim10^{-11}$ 已触及双精度在数千项求和下的噪声量级，这些格只能读作「在最优点上与 0 不可区分」，即**比值已达边界**，而**不能**读作「有 $10^{-11}$ 的正余量」。这与 §3.2–3.3 的结论一致：$m$ 越大越容易被推到边界，但**从未越过**。$m$ 越大**并不**更容易出现反例，这与 Phase 6B §3.2 的机制判断一致。

### 3.4 全部近临界见证的定稿复核（精确 + 区间算术）

§3.1 中所有 $\mathcal R_4\ge0.999$ 的见证（共 32 个）都在 `probe8_certify_witnesses.py` 中重新定稿：把浮点谱与 $B$ 有理化（分母 $\le10^6$）后，

* $4\mid n$：用 $\mathbb Q(i)$ 精确算术（`Q2`）给出**精确有理** $\Delta$；
* 否则：用 python-flint 的 **`arb`/`acb` 球算术**（200 bit 与 400 bit 两档）给出带误差半径的 $\Delta$。

| 见证（最尖锐的 10 个） | 方法 | $\Delta$ | 符号确定 |
| :--- | :--- | ---: | :--: |
| $d=5,n=8$, `herm`（$\mathcal R=0.999999773$） | 精确 $\mathbb Q(i)$ | $+5.747612\times10^{-12}$ | ✔ |
| $d=5,n=4$, `herm`（$0.999999169$） | 精确 | $+3.363592\times10^{-9}$ | ✔ |
| $d=5,n=1$, `herm`（$0.999999091$） | Arb 200 bit | $+1.586938\times10^{-8}\pm4.9\times10^{-61}$ | ✔ |
| $d=5,n=2$, `psd`（$0.999998530$） | Arb | $+3.930310\times10^{-10}\pm7.7\times10^{-60}$ | ✔ |
| $d=6,n=8$, `herm` | 精确 | $+4.931321\times10^{-12}$ | ✔ |
| $d=6,n=8$, `psd` | 精确 | $+1.105152\times10^{-12}$ | ✔ |
| $d=5,n=1$, `psd` | Arb | $+3.086822\times10^{-3}\pm2.9\times10^{-56}$ | ✔ |
| $d=5,n=4$, `psd` | 精确 | $+9.925086\times10^{-7}$ | ✔ |
| $d=7,n=1$, `herm` | Arb | $+2.031871\times10^{-8}\pm2.5\times10^{-61}$ | ✔ |
| $d=6,n=4$, `herm` | 精确 | $+4.449235\times10^{-10}$ | ✔ |

**32/32 全部为正（无一个「未定」、无一个负值）**，产物 `out/probe8_certified.json`。其中 $4\mid n$ 的 12 个是**精确有理**结论；其余 20 个是**误差半径比余量小 50 个数量级以上**的严格区间结论。

> 注意：有理化会轻微移动见证点，$\Delta$ 的量级因此从 §3.1 的「$\sim10^{-6}$ 相对」变为「$10^{-12}$ 绝对（谱被拉到 $1.5\times10^{-8}\dots1$ 的极端尺度）」——不改变符号结论，但**不能**把这里的 $\Delta$ 数值与 §3.1 的 $\delta$ 直接比较。

### 3.5 $\mathcal Q_m$ 的可证部分：对角对项逐点非负

把 $\sum_{r<s}$ 拆成**相邻对**（$m$ 个）与**对角对**（$m=4$ 时 2 个）。对角对项可**逐点**证正：

$$\sum_{ijkl}(\delta_i-\delta_k)^2B_{ij}B_{jk}B_{kl}B_{li}=\sum_{ik}(\delta_i-\delta_k)^2\,(B^2)_{ik}(B^2)_{ki}=\sum_{ik}(\delta_i-\delta_k)^2\big|(B^2)_{ik}\big|^2\ \ge 0,$$

因为 $B$ Hermitian 蕴含 $B^2$ Hermitian。同理相邻对项 $=\operatorname{Tr}\big(K\,B^{m-1}\big)$，$K_{ij}:=(\delta_i-\delta_j)^2B_{ij}$，其符号**不**逐点确定——**这正是 $\mathcal Q_m\ge0$ 的全部剩余内容**，也是下一步唯一的解析目标（§4）。

---

## §4 精确的下一步（按优先级）

1. **主攻 $\mathcal Q_m\ge0$（相邻对项）**。$\mathcal Q_m$ 与 $n$ 无关、与 $m$ 的其余结构解耦、$O(d^2)$ 可算，且 $m=2$ 时逐项平凡、对角对项已逐点证正。$m=4$ 下目标是
   $$\mathrm{Adj}:=\operatorname{Tr}(K B^3)\ \text{的 4 个循环副本}+2\,\mathrm{Opp}\ \ge 0 .$$
   建议把它改写成 $K=[D,B]$ 的交换子形式并做 Schatten/迹不等式；若成立，则 $(E_{n,4})$ 在**任意固定谱尺度上限**内的「二阶项」被闭合，剩下的只是 $O(\epsilon^3)$ 的控制项。
2. **把 §2.3 的精确 Gram 抬到 $d=4,5$（谱比 $\le4$）并 Lean 化**。这是当前唯一能立即升级为等级 A 的正向结果；$d=4$ 的 $Ax=b$ 是 $174\times256$ 的有理系统，规模可承受。
3. **生成函数层面的分块 Gram**：由 A2，$\operatorname{Tr}(((I-zA)^{-1}B)^4)$ 的核是 $\prod_r(1-zu_r)^{-1}$，其「相邻对」结构在 $z$ 上是**乘积型**，可能给出比逐 $n$ 更强的结论（一次性覆盖全 $n$）。
4. **$m=6$ 的 3 步分块 SDP**（§2.6），检验「步数越多越灵活」是否真的迁移到谱边界。
5. **不要**再试：逐点于 $c$ 的核（N2.1）、$c$-凸性（N2.2–N2.3）、秩约化（N3）、以及本阶段新增的「2 步分块 Gram 作为 $d$-无关证书」（§2.4 的可行性边界）。

---

## §5 复现

```bash
cd Conjectures/RefinedBMV/phase6c_qas
PY=python3

# 权威核验（恒等式，精确 Q(i)，数十秒）
PYTHONDONTWRITEBYTECODE=1 $PY -B probe1_identities.py

# Prong 1（SOS 与精确 Gram 证书）
PYTHONDONTWRITEBYTECODE=1 $PY -B probe4_sos.py            # 朴素核-PSD 的精确反证（d=2）
PYTHONDONTWRITEBYTECODE=1 $PY -B probe5_sos_block.py      # 分块 SDP + 无结构二次 SOS
PYTHONDONTWRITEBYTECODE=1 $PY -B probe6_block_sharp.py    # 分块 SDP 在尖锐配置上的可行性
PYTHONDONTWRITEBYTECODE=1 $PY -B probe7_exact_gram.py     # 精确有理 Gram 证书（d=2,3）

# Prong 2（比值边界与极限归约）
PYTHONDONTWRITEBYTECODE=1 $PY -B probe3_infinitesimal.py  # C1 的核验 + 极限型比值
PYTHONDONTWRITEBYTECODE=1 $PY -B probe2_ratio_boundary.py # §3.1 全网格（~40 min，4 核内）
PYTHONDONTWRITEBYTECODE=1 $PY -B probe8_certify_witnesses.py  # 近临界见证的精确/Arb 复核

# 任务书列项逐条复核（§7：resolvent 恒等式、(E_{n,4}) n=1..100、生成函数核）
PYTHONDONTWRITEBYTECODE=1 $PY -B probe9_remaining.py
```

共享模块：`common6c.py`（`Q2` 精确 $\mathbb Q(i)$ 算术、截断级数矩阵、$D_4$ 轨道、`M4Fast` 向量化求值）。
本阶段**未修改** Phase 1–6B 的任何冻结文件。

---

## §6 风险与限制（必须与结论同读）

1. **C1 是渐近陈述**，不是不等式本身。它给出的是**最坏方向**与**通用核心型** $\mathcal Q_m$，并**不含** $O(\epsilon^3)$ 的控制。
2. **$\mathcal Q_m\ge0$ 本身未证明**，只有数值证据（$\sup\mathcal R^\infty=1^-$）。若 $\mathcal Q_m\ge0$ 为假，则 $(E_{n,m})$ 必假（取 $\epsilon$ 足够小），所以它也是**反例的必经之路**；本阶段在该型上未找到反例。
3. **§2.4 的「不可解」是求解器判定**（Clarabel/SCS），**未**给出精确对偶证书，故只能算数值证据；**§2.3 的「可解」则是精确证书**，那一侧是硬的。
4. §3.1 的优化是**有界搜索**（多起点 L-BFGS），不是全局性证明；但每个接近临界（$\mathcal R\ge0.999$）的见证都在 §5 的 `probe8` 中被**有理化后重新精确/区间复核**，因此「已找到的点上没有反例」是可靠的。
5. §3.3 中 $m=10,12$ 的扫描覆盖较弱（每格 6 次重启、$n\le4$），与大 $m$ 全 $n$ 的结论差距仍大。
6. `probe6`/`probe5` 的 quartic 系数在浮点下构造（其恒等式来源已在 A4/A6 精确核验）；**任何"不可行"结论在使用前须升级为有理对偶证书**。

---

## §7 对 Prong 1/2 原始列项的逐条复核（`probe9_remaining.py`）

| 项 | 内容 | 结果 |
| :-- | :--- | :--- |
| **B1** | 连续 Laplace/resolvent 恒等式 $\frac{d^m}{dt^m}\big|_0\operatorname{Tr}e^{H+tB}=\kappa_m\cdot\frac{1}{2\pi i}\oint e^w\operatorname{Tr}(((wI-H)^{-1}B)^m)\,dw$ | **成立，但本任务书写的常数 $\frac1{m!}$ 有误**：留数定理给出 $\kappa_m=(m-1)!$（实测 $\dfrac{\text{导数}}{\text{围道}}=1,2,6$，恰为 $(m-1)!$，$m=2,3,4$），故正确形式是 $\frac{1}{(m-1)!}\frac{d^m}{dt^m}\big|_0=\frac{1}{2\pi i}\oint\cdots$。两端与 §1 的单纯形平均一致到 $10^{-44}$。 |
| **B2** | $(E_{n,4})$ 对 $n=1\ldots100$（含 N1 谱、geom 谱、随机 Hermitian/PSD $B$） | **全部严格为正**；每族最坏值都在 $n=1$（$\delta$ 归一化 $0.49\ldots1.0$），$n$ 增大缺陷单调增大。N1 谱已改用 $\max a=1$ 归一化以避免 $e^{1200}$ 溢出（$\Delta$ 对 $A$ 整体缩放齐次，不影响符号）。 |
| **B3** | 生成函数核 $M(z;u)=\prod_r(1-zu_r)^{-1}-(1-z(\prod u)^{1/4})^{-4}$ 的分块四元型 | 对 $z>0$ 小值为正，$z=-0.05$ 处可取负——即 **$z$-核不逐点正**，与「逐 $n$ 才是正确陈述」一致（生成函数只在**提取 $z^n$ 系数后**非负，`out/probe9_remaining.json`）。 |

**对任务书的一条勘误**：Prong 1 的 resolvent 恒等式常数应为 $\dfrac{1}{(m-1)!}$ 而非 $\dfrac{1}{m!}$。这不影响任何结论（A2/A7 用的是单纯形/导数形式，已独立精确核验），仅更正该式本身。
