# M1 全密度认证：`verify_m1_mellin.cpp` → `mellin_majorant_lift` 的逐项桥接，与对角 Dirac 接触项的严格推导

本文回答 R2 审查提出的两个问题：

- **P1-2（第一部分）**：`m1_cert_10938/verify_m1_mellin.cpp` 中逐区间验证的标量不等式，与
  `lean/PerdewSunSchurPSD/M1AllDensityMaster.lean` 里 `mellin_majorant_lift`（第 262 行）所要求的归约假设，
  是否**逐项一致**——包括每一个 $2$、$t^2$、$t^3$、$t^6$、$4\pi$ 与符号。
- **P2-3（第二部分）**：常数 Fourier 特征 `1` 产生的对角 Dirac 接触项为什么恰为 $c_0=\sum_r v_{r,0}^2$，
  以及它在任意密度下的严格截断—取极限证明，和最终二次型不等式的符号。

文中所有公式均可在下列文件内按行核对（路径相对于 `attempts/Conjectures/W4_PerdewSunNewTools/`）：

| 侧 | 文件 | 角色 |
|---|---|---|
| C++ | `m1_cert_10938/verify_m1_mellin.cpp` | 外向舍入区间验证器，判定归约不等式 |
| Python | `m1_cert_10938/certify_m1_mellin.py` | 精确有理复算、$c_0$ 与目标泛函、驱动 C++ |
| Python | `m1_cert_10938/build_cert_10938.py` | 证书参数化（`design`、归一化、LP 与 $h$ 修补） |
| JSON | `m1_cert_10938/m1_mellin_certificate.json` | $p,y$, knots/$h$, 7 个 block、56 个 Gram 因子、$\alpha$、$c_0$ |
| Lean | `lean/PerdewSunSchurPSD/M1AllDensityMaster.lean` | 主定理、`mellin_majorant_lift`、Gaussian 族的正性 |
| Lean | `lean/PerdewSunSchurPSD/SchurPSDDuality.lean` | `FiniteRankRDM`、交换能量、Schur–PSD 对偶 |

结论先行：

1. 桥接恒等式是
   $$\boxed{\;u\,A(t,u)+B(t,u)=t\,u\,F_{\mathrm{off}}(1,t,u)\;}$$
   即 $F_{\mathrm{off}}(1,t,u)=A(t,u)/t+B(t,u)/(t u)$。以它代入后，C++ 第 248 行返回的量与 Lean 归约假设
   （第 267–269 行）**恰好**相差一个乘以 $u$ 的等价变形，没有任何遗漏因子。
2. 接触项 $c_0=\sum_{b,r} v_{b,r,0}^2$ 是 Gram 的第 $(0,0)$ 元，`design` 中显式置零，因而在 $u>0$ 的归约不等式里不可见，
   只能作为正交方向上的正支付 $c_0\int\rho^{4/3}$ 单独记账；第 2.1–2.2 节通过统一 Fourier 振幅、光滑紧支态上的单侧下截断 $a_\delta=\max(\rho^{1/3},\delta)$ 与动量高斯阻尼（先结合已认证 2D 不等式再令 $\delta\to0^+$），以及 $L^2\cap L^{8/3}$ 逼近加三维 Hardy–Littlewood–Sobolev 连续性，在不依赖 $\rho\in L^2$ 的条件下将最终目标不等式 $-E_x[\gamma]\le C\int\rho^{4/3}$ 严格延拓至任意满足 $\int\rho^{4/3}<\infty$ 的有限秩态。
3. Lean 已机器验证的是：$F$ 抽象的提升定理（只需对称性与一次齐次性）＋ Gaussian 族（$\|k\|$ 权重扇区）的正性；
   证书中 $m\le 2$ 的 Hermite–Laguerre 扇区、Yukawa 族、以及 $\alpha_{\text{total}}=\alpha+c_0$ 的记账步骤
   由 C++／Python 承担，尚未逐条进内核。第 1.8、2.5 节把这一边界写清楚。

---

# 第一部分　C++ ↔ Lean 的精确逐项桥接

## 1.1 记号与两侧对象

### Lean 侧

- `Space := EuclideanSpace ℝ (Fin 3)`，`PairSpace := Space × Space`（`SchurPSDDuality.lean:11`，以及同文件 `abbrev PairSpace`）。
- 1-RDM：`structure FiniteRankRDM (N : ℕ)`，含占据数 `occ : Fin N → ℝ`（`0 ≤ occ i ≤ 1`）、
  轨道 `φ : Fin N → Space → ℂ`、可积重叠 `overlap_integrable`、正交归一 `orthonormal`（`SchurPSDDuality.lean:13-19`）。
- `gamma γ x y = ∑ i, occ i • φ i x * conj (φ i y)`；`density γ x = ∑ i, occ i * ‖φ i x‖^2`；
  `exchangeHole γ x y = ‖gamma γ x y‖^2`（`SchurPSDDuality.lean:36-38`）。
- 对角恒等式 `gamma_diag : gamma γ x x = density γ x`（`SchurPSDDuality.lean:40-41`）——第二部分的核心工具。
- `exchangeHole_le_density_mul : exchangeHole γ x y ≤ density γ x * density γ y`（`SchurPSDDuality.lean:56`）。
- `coulombHalf x y = 1/(2*‖x-y‖)`（`:144`）；`exchangeMagnitude γ = ∫x∫y coulombHalf * exchangeHole`（`:146-147`）。
- 频率支集：`mellinVariance p q a b = (((a*p)⁻¹)^2 + ((b*q)⁻¹)^2)⁻¹`（`M1AllDensityMaster.lean:13-14`）；
  `gaussMellinKernel p q a b r = (a*b)⁻¹^2 * (2*v/(p*q))^(5/2) * (1 - v*r^2/3) * exp(-v*r^2/2)`，$v=$`mellinVariance`（`:17-21`）；
  `gaussFeature p a k = (a⁻¹^2 / p^(5/2)) * ‖k‖ * exp(-((a*p)⁻¹)^2/2 * ‖k‖^2)`（`:137-140`）；
  `gaussFourierMass = 3 * π^(3/2)/2`（`:142`）。
- 特征—核基本恒等式（Fourier 侧定义，已被内核证明）
  $$\int_{\mathbb R^3} g_{p,a}(k)\,g_{q,b}(k)\,\cos\langle w,k\rangle\,dk
    = \texttt{gaussFourierMass}\cdot\texttt{gaussMellinKernel}(p,q,a,b,\|w\|),$$
  见 `gaussMellinKernel_fourier`（`:170-197`），其中第二矩用的是 `gaussian_second_cos_integral`（`:95`）。
- 一般 Gram 因子：`mellinAmplitude p c a k = ∑ i, c i * gaussFeature (p i) a k`（`:199-201`）、
  `mellinRowKernel`（`:203-204`）、`gaussMellinGram p C a b r = ∑ l, mellinRowKernel p (C l) a b r`（`:206-208`）。
  两个结构性质：**对称性** `gaussMellinGram_symm`（`:218-225`）与**一次齐次性**
  `gaussMellinGram_scale : gaussMellinGram p C (s*a) (s*b) (r/s) = s * gaussMellinGram p C a b r`（`:210-216`）。
- 提升定理 `mellin_majorant_lift`（`:261-291`），其结论为 (1.3) 式。
- 局部尺度 `densityScale γ x = density γ x ^ (1/3)`（`:293-295`，即 $a(x)=\rho(x)^{1/3}$）。

### C++ 侧

输入协议见 `verify_m1_mellin.cpp:131-156`：先读 $(n_p,n_y,n_k,n_b)$、$\alpha$（`:134`，有理数），
再读宽度 $p_i>0$、Yukawa 衰减率 $a_j>0$、分段线性剖面的节点 `kn` 与值 `hv`（要求 `hv ≥ 0`、`hv.back()=0`、
`kn.front()=0`，`:139-140`），最后读 $n_b$ 个 block：`kind ∈ {E,Y}`、`mode ∈ {base,cos,gau}`、参数、
秩与秩个系数行；每行按外积累加进 `b.M`（`:148-153`），即
$$M^{b}=\sum_{r=1}^{\text{rank}_b} v_r v_r^{\top}\ \succeq 0 .$$
当前 JSON 的 7 个 block 与因子数（`RESULT.txt:24` 的 `56 blocks 7`）：
`E base`(19)、`E cos1.0`(6)、`E cos2.0`(5)、`E cos3.5`(7)、`E cos6.0`(8)、`E gau0.3`(9)、`Y base`(2)。

调制因子 `mod_at`（`:172-176`）：
$$\Phi_b(\log t)=\begin{cases}1,&\texttt{base}\\ e^{-\beta(\log t)^2},&\texttt{gau}\\ \cos(\omega\log t),&\texttt{cos}\end{cases}$$
其自变量 `logt` 在 `:185` 由 $t$ 的区间包络取对数得到。

## 1.2 尺度字典

对 $x\neq y$ 记
$$s(x):=a(x)=\rho(x)^{1/3},\qquad a:=\max\{s(x),s(y)\},\qquad b:=\min\{s(x),s(y)\},\qquad t:=\frac{b}{a}\in(0,1],$$
$$r:=\|x-y\|,\qquad u:=a\,r\ \ (=\text{较大的局部尺度}\times\text{距离}).$$
Lean 结论（`mellin_majorant_lift`，`:285-290`）在 $a\ge b>0,\ r>0$ 下是
$$a^3b^3\max\Big(0,\ \tfrac{1}{2r}+F(a,b,r)-\tfrac{\alpha}{2}(a+b)\Big)\ \le\ \tfrac12\big(a^7g(ar)+b^7g(br)\big).\tag{1.1}$$
用 `hscale`（一次齐次性，取 $s=a$）把 $F(a,b,r)=a\,F(1,t,u)$、$a^3b^3=t^3a^6$，两边除以 $a^7$：
$$t^3\max\Big(0,\ \tfrac{1}{2u}+F(1,t,u)-\tfrac{\alpha}{2}(1+t)\Big)\ \le\ \tfrac12\big(g(u)+t^7g(tu)\big).\tag{1.2}$$
而 Lean 的**归约假设** `hred`（`:267-269`）恰是
$$2t^3\Big(\tfrac{1}{2u}+F(1,t,u)-\tfrac{\alpha}{2}(1+t)\Big)\ \le\ g(u)+t^7g(tu)\qquad(\forall t\in(0,1],\ \forall u>0),\tag{1.3}$$
故 (1.2) 就是 (1.3) 除以 2（$t^3>0$）。**这一步只需 $F$ 的对称性与一次齐次性，与 $F$ 的具体解析形式无关**——
这正是 `mellin_majorant_lift` 的全部结构假设（`:263-266` 的三个参数 `hsym`、`hscale`、`hg`）。

C++ 侧的 $A,B$ 是在**归约坐标** $(t,u)$ 上直接构造的（`Radial` 的构造函数 `:184-228` 只接收 $t$；
`eval` 只接收 $u$），因此「$F$ 的一次齐次延拓」在这里是**定义性**的：
$$F(a,b,r):=a\,F_{\mathrm{red}}\big(b/a,\ a r\big),\qquad F_{\mathrm{red}}(t,u):=\tfrac{1}{t u}\big(uA(t,u)+B(t,u)\big).\tag{1.4}$$
于是 `hsym`（取 min/max）与 `hscale`（齐次性为恒等式）自动成立，证书只需验证 (1.3)。这一点的意义是：
**证书的全部数学内容都压在 (1.3) 上**，而 (1.3) 由 C++ 的区间覆盖（1.7 节）独立判定。

## 1.3 桥接恒等式与因子清单

### 1.3.1 求值式

`Radial::eval`（`:229-249`）返回
$$V(t,u):=t^2\Big[t\big(1-\alpha(1+t)u\big)+2\big(uA(t,u)+B(t,u)\big)\Big],\tag{1.5}$$
其中（`:230-247`）
$$A(t,u)=\sum_{\text{Gaussian 项}} P(u^2)\,e^{-\text{rate}\cdot u^2},\qquad
  B(t,u)=\sum_{j} yc_j(t)\,e^{-y_j(t)\,u}+\sum_{\text{near}} c\,u\,e^{-\text{rate}\cdot u}\varphi(\delta u),$$
$$\varphi(z)=\int_0^1 e^{-zv}\,dv=\frac{1-e^{-z}}{z}\quad(\texttt{:241-243}\ \text{小 }z\text{ 用级数},\ \texttt{:244-245}\ \text{一般情形}).$$

### 1.3.2 恒等式

**(1.3) 乘以 $u$：** 逐项
$$\underbrace{2t^3\cdot\frac{1}{2u}\cdot u}_{=\,t^3}
 +\underbrace{2t^3u\,F(1,t,u)}_{=\,2t^2(uA+B)\ \text{由 (1.4)}}
 -\underbrace{\frac{\alpha}{2}(1+t)\cdot 2t^3u}_{=\,\alpha t^3u(1+t)}
 \ \le\ \underbrace{u\,g(u)}_{=h(u)}+\underbrace{u\,t^7 g(tu)}_{=t^6 h(tu)},$$
即
$$t^3+2t^2\big(uA+B\big)-\alpha t^3(1+t)u\ \le\ h(u)+t^6h(tu).\tag{1.6}$$
把 (1.5) 展开：$V=t^3+2t^2(uA+B)-\alpha t^3u(1+t)$，与 (1.6) 左端**逐项相同**。C++ 的验收判据（`:423`）
$$\texttt{bound}=\big(\text{Chebyshev 上包络}\big)\ \le\ \texttt{hmin}(u)+t^6\,\texttt{hmin}(t\cdot u)\tag{1.7}$$
与节点处的反例检测（`:470`）
$$\texttt{lower}=\big(\text{节点值下包络}\big)-\texttt{hmax}(u)-t^6\,\texttt{hmax}(t u)\ \le 0\tag{1.8}$$
合起来正是 (1.6) 在 $(t,u)$ 网格上的严格判定。**桥接恒等式的唯一内容**就是
$$uA+B=t\,u\,F_{\mathrm{off}}(1,t,u)\iff F_{\mathrm{off}}=\frac{A}{t}+\frac{B}{t u}.$$

### 1.3.3 因子清单（可逐行核对）

| 因子 | Lean 侧出处 | C++ 侧出处 | 一致方式 |
|---|---|---|---|
| $t^3$（含常数 $1$） | `:268` 的 $2t^3\cdot\frac{1}{2u}$ | `:248` 的 `t*(1-...)`，外层 `t2` | $2t^3/(2u)\cdot u=t^3$ |
| $\alpha$ 的 $(1+t)u$ | `:268` 的 $-\frac{\alpha}{2}(1+t)$ | `:248` 的 `-alpha*(1+t)*u` | $\frac{\alpha}{2}(1+t)\cdot 2t^3u=\alpha t^3u(1+t)$ |
| $2$ | `:268` 的前因子 $2$ | `:248` 的 `2*(u*A+B)` | 同一个 $2$，由 $2t^3uF=2t^2(uA+B)$ 搬运 |
| $t^2$ | — | `:248` 外层 `t2` | 纯记账：$2ut^3=t^2\cdot 2ut$ |
| $t^6$ | `:268` 的 $t^7g(tu)$ | `:423`、`:470` 的 `power(T,6)` | $t^7g(tu)\cdot u=t^6h(tu)$，$g=h/u$ |
| $t^7$ | `:268` 的 $\theta^7$ | （不出现） | 除以 $u$ 前后两个写法 |
| $g=h/u$ | `hred` 的 $g$；结论里以 $u^2g$ 出现（`:749-750`） | `hmin`=$h$ 的下界（`:163-168`） | $4\pi\!\int u^2g=4\pi\!\int u\,h$（见 1.6） |
| $4\pi$ | `:749-750` 的 `4*Real.pi * ∫ u in Ioi 0, u^2*g u` | `certify_m1_mellin.py:223-224` | 只在最终常数出现（1.6） |
| 符号 | LHS 有 `max 0`，故只可能 $\ge 0$ | `hmin` 在 $:167$ 被 `max(0,·)` 截断；判据为「上包络 $\le$ $h$」 | 同向；`hv ≥ 0` 由 `certify:202` 强制 |
| $u=0$ | `hred` 要求 $u>0$ | 面板下界从 $0$ 起（`:517` `for(double a=0;...`） | C++ 更强（多覆盖 $u=0$），无碍 |

补充两条符号事实，避免误读：

- (1.6) 中的 $h$ 是**分段线性剖面**（`kn`/`hv`，`:157-162` 的 `hpoint`），支撑 $[0,96]$ 且在 $96$ 处归零
  （`RESULT.txt:6` 的 `compact_h_support = [0,96]`）；$g=h/u$ 因此在 $u\to0^+$ 时按 $h(0)/u$ 发散，
  与 $\frac{1}{2u}$ 的库仑项同阶，这正是 (1.3) 在小 $u$ 可解的唯一原因。
- `hmin` 返回 $h$ 的**下**界（`:163-168`），`hmax`（`:463-469`，lambda `hmax`）返回**上**界。验收用下界、
  反例检测用上界，方向正确：只有「$V\le h$ 的上界意义」被接受。

## 1.4 $A$ 部分：Hermite–Gaussian（Delta-Hermite）扇区

### 1.4.1 C++ 中的闭式

`L`（`:169-170`）是 $n!\,L_n^{1/2}(z)$ 的精确升幂系数：
$$0!L_0^{1/2}(z)=1,\quad 1!L_1^{1/2}(z)=\tfrac{3}{2}-z,\quad 2!L_2^{1/2}(z)=\tfrac{15}{4}-5z+z^2=3.75-5z+z^2,$$
$$3!L_3^{1/2}(z)=\tfrac{105}{8}-\tfrac{105}{4}z+\tfrac{21}{2}z^2-z^3,\quad 4!L_4^{1/2}(z)=\tfrac{945}{16}-\tfrac{315}{2}z+\tfrac{189}{2}z^2-18z^3+z^4,$$
即 `L[k][l]` $=$ $k!\,L_k^{1/2}(z)$ 中 $z^l$ 的系数（与 `verify_m1_mellin.cpp:170` 逐项一致）。

**接触–Hermite 交叉项（行 $0$ 与特征 $1+3i+k$，$i\in\{0,\dots,n-1\}$，$k=0,1,2$）**：`:193-199`
$$c_l=\sum_{k=l}^{2}L[k][l]\,E^{(t)}_{0,\,1+3i+k},\qquad
  c_l\leftarrow c_l\cdot\Big(\frac{p_i}{\pi}\Big)^{3/2},$$
其中 `E[1+i*3+k]` 即对称矩阵 $E^{(t)}$ 第 $0$ 行元素 $E^{(t)}_{0,\,1+3i+k}$（常数接触特征 `0` 与宽度 $p_i$、阶 $k$ 的 Hermite 特征之交叉系数）。代码产出两股：
$$\texttt{g.push\_back}\{p_i,\ c,\ 2\}\quad\text{与}\quad\texttt{g.push\_back}\{p_i t^2,\ t^3 c,\ 2\},$$
即
$$A^{\mathrm{cross}}_i(t,u)=\Big(\frac{p_i}{\pi}\Big)^{3/2}\Big[e^{-p_iu^2}\sum_{m\le2}E^{(t)}_{0,\,1+3i+m}\,m!L_m^{1/2}(p_iu^2)
 +t^3e^{-p_it^2u^2}\sum_{m\le2}E^{(t)}_{0,\,1+3i+m}\,m!L_m^{1/2}(p_it^2u^2)\Big].\tag{1.9}$$
在 $a(x)=1,a(y)=t$ 约定下，未缩放项对应 $(1+3i+m,0)$、带 $t^3$ 项对应 $(0,1+3i+m)$（两对称交叉项的三维逆 Fourier 变换，见 §2.1）；$t^3$ 来自 $\xi=|k|/t$ 换元所带出的 Jacobian 因子，除以 $t$ 后与 `gaussMellinKernel_scale` 的一次齐次性相容。

**Hermite–Hermite 成对块（全体 $i,j\in\{0,\dots,n-1\}$，含 $i=j$）**：`:200-208`
$$s_{ij}=\frac{p_i\,(p_jt^2)}{p_i+p_jt^2},\quad a_w=\frac{p_jt^2}{p_i+p_jt^2},\quad b_w=\frac{p_i}{p_i+p_jt^2},$$
$$v_{d}=\sum_{\substack{0\le k,l\le2\\ k+l=d}}E^{(t)}_{(1+3i+k),(1+3j+l)}\,a_w^{k}b_w^{l},
\quad \text{poly}_l=\sum_{d=l}^{4}v_d L[d][l],\quad \text{pref}=\Big(\frac{s_{ij}}{\pi}\Big)^{3/2},$$
$$A^{\mathrm{pair}}_{ij}(t,u)=\text{pref}\cdot e^{-s_{ij}u^2}\sum_{l\le4}\text{poly}_l\,(s_{ij}u^2)^{l}.\tag{1.10}$$
$s_{ij}$ 是**并联（并行）方差**，$\deg\le4$；该循环跑遍**全部** $(i,j)\in\{0,\dots,n-1\}^2$（包括 $i=j$），系数上的 $a_w^k b_w^l=(s_{ij}/p_i)^{k}(s_{ij}/(p_jt^2))^{l}$ 正是两个（同宽度或不同宽度）Hermite 特征乘积的逆 Fourier 变换所要求的标度。

### 1.4.2 与 Lean 闭式的关系

Lean 的单个特征对（`gaussMellinKernel_slice`，`:23-28`，令 $a=1,b=t$）是
$$\texttt{gaussMellinKernel}(p,q,1,t,u)=\frac{1}{t^{2}}\Big(\frac{2v}{pq}\Big)^{5/2}\Big(1-\frac{v u^2}{3}\Big)e^{-vu^2/2},
\qquad v=\big(p^{-2}+(tq)^{-2}\big)^{-1},$$
而在 $a=b=1,p=q$ 的对角 $v=p^2/2$，于是
$$\texttt{gaussMellinKernel}(p,p,1,1,u)=\Big(1-\frac{p^2u^2}{6}\Big)e^{-p^2u^2/4}.$$
把它在 $\{0!L_0^{1/2}(z)=1,\ 1!L_1^{1/2}(z)=1.5-z,\ 2!L_2^{1/2}(z)=3.75-5z+z^2\}$（$z=vu^2$）基下展开，$1-z/3$ 只用 $m\le1$：
$1-z/3=\tfrac12+\tfrac13(1.5-z)$。因此 **Lean 的 Gaussian 族在每对 $(p,q)$ 上是 Hermite 阶 $\le1$ 的组合**
（对应 $\|k\|$ 权重的单个特征），而 (1.9)–(1.10) 的证书在 $m\le2$、$\deg\le4$ 的扇区活动。

这一差异**不影响桥接**，但必须在范围声明中写明（1.8 节）：`mellin_majorant_lift` 与
`m1_all_density_master_bound_of_integrable` 把 $F$ 当作抽象函数，只消费 `hsym`、`hscale` 与 (1.3)；
$F$ 落在更大扇区时定理照样适用，代价是**正性**（`hF`）需要另证。Lean 目前只对 $\|k\|$ 扇区给出正性
（`gaussMellin_gram_psd_of_integrable`，`:453-465`），证书的 $m=2$ 扇区由 `design` 的 Hermite–Laguerre
构造在有限振幅下直接支撑，其正性由 `certify_m1_mellin.py:128-189` 的 3D 正则化 Schur Gram 云检查
（14 点、seed 10938、$D=32$、Gershgorin $\lambda_{\min}\ge 1007>0$）**数值**确认，不是内核证明。

## 1.5 $B$ 部分：Yukawa 扇区

### 1.5.1 半对数（Lorentzian）特征的 Fourier 对

三维中
$$\frac{1}{(2\pi)^3}\int_{\mathbb R^3}\frac{a^2}{a^2+|k|^2}e^{ik\cdot w}dk=\frac{a^2e^{-a\|w\|}}{4\pi\|w\|},$$
故两个 Lorentzian 之积的部分分式给出**精确**闭式
$$\frac{1}{(2\pi)^3}\int_{\mathbb R^3}\frac{a^2}{a^2+|k|^2}\frac{b^2}{b^2+|k|^2}e^{ik\cdot w}dk
 =\frac{a^2b^2}{4\pi(a+b)}\cdot\frac{e^{-a\|w\|}-e^{-b\|w\|}}{(b-a)\|w\|}.$$
乘以证书约定的一个 $u$ 因子（`build_cert_10938.py` 的 `design` 对 $Y$ 扇区带显式 `u`，见 `design` 中
`k[1+i,1+j]` 的 `u*v`）后，与 C++ 的系数结构逐一对应：

**接触–Yukawa 交叉项（行 $0$ 与特征 $1+i$）**：`:213-215`
$$\texttt{yc}_i\mathrel{+}=Y^{(t)}_{0,\,1+i}\,\frac{a_i^2}{4\pi},\qquad \texttt{yc}_{m+i}\mathrel{+}=Y^{(t)}_{0,\,1+i}\,\frac{a_i^2}{4\pi}\,t^2
\ \Longrightarrow\ B^{\mathrm{cross}}_i(t,u)=Y^{(t)}_{0,\,1+i}\,\frac{a_i^2}{4\pi}\Big(e^{-a_iu}+t^2e^{-a_itu}\Big).\tag{1.11}$$
其中 `Y[1+i]` 即矩阵第 $0$ 行元素 $Y^{(t)}_{0,\,1+i}$（常数接触特征 `0` 与 Lorentzian 特征 `1+i` 的交叉系数；因对称矩阵下 $(0,1+i)$ 与 $(1+i,0)$ 两项相等，总交叉核贡献在除以 $tu$ 后恰为 $Y^{(t)}_{0,\,1+i}\frac{a_i^2}{4\pi}\big(\frac{e^{-a_iu}}{tu}+\frac{te^{-a_itu}}{u}\big)$，与 §2.1 统一 Fourier 振幅完全吻合）。它在 $u\to0^+$ 处有限：
$B^{\mathrm{cross}}_i(t,0)=Y^{(t)}_{0,\,1+i}\frac{a_i^2}{4\pi}(1+t^2)$——这就是「$B$ 部分在 $u=0$ 有限」的来源。

**Yukawa–Yukawa 成对块（全体 $i,j\in\{0,\dots,m-1\}$，含 $i=j$）**：`:216-226`
$$w_{ij}=\frac{Y^{(t)}_{(1+i),(1+j)}\,a_i^2\,(a_jt)^2}{4\pi(a_i+a_jt)},\qquad
  \texttt{yc}_i\mathrel{+}=\frac{w_{ij}}{a_jt-a_i},\qquad \texttt{yc}_{m+j}\mathrel{-}=\frac{w_{ij}}{a_jt-a_i},$$
于是
$$\sum_j \texttt{yc}_j e^{-y_ju}\supset\frac{w_{ij}}{\Delta_{ij}}\Big(e^{-a_iu}-e^{-a_jtu}\Big)
 =Y^{(t)}_{(1+i),(1+j)}\,\frac{a_i^2(a_jt)^2}{4\pi(a_i+a_jt)}\cdot\frac{e^{-a_iu}-e^{-a_jtu}}{a_jt-a_i},\quad \Delta_{ij}=a_jt-a_i,$$
与上面的部分分式闭式**逐项相同**（$a=a_i,\ b=a_jt$）。

**近简并**（$|\Delta_{ij}|\le10^{-4}a_i$，`:219-225`）：改用稳定形式
$$\frac{w}{\Delta}\big(e^{-a_iu}-e^{-bu}\big)=w\,u\,e^{-\min(a,b)u}\varphi(|\Delta|u),\qquad \varphi(z)=\frac{1-e^{-z}}{z},$$
`near` 里存 `{low, gap, w}`，在 `:237-246` 按 `x.c*u*decay(x.rate*u)*phi` 求值。$\varphi$ 在 `:239-243`
用 $\varphi(z)=\sum_{j\ge0}(-z)^j/(j+1)!$ 的交替级数（到 8 阶，误差 $\le 2^{-62}$）计算，避免相消。
这是 $u\to0$ 与 $\Delta\to0$ 双重极限下的唯一稳定写法，也是 $B$ 在紧靠 $u=0$ 处仍可被严格包围的理由。

### 1.5.2 为什么 $B$ 必须存在

(1.4) 给出 $F_{\mathrm{off}}\supset B/(tu)$，而 $B(0)\neq0$，所以
$$F_{\mathrm{off}}(1,t,u)\sim\frac{B(0)}{t\,u}\quad(u\to0^+):$$
$F_{\mathrm{off}}$ 与库仑项 $\frac{1}{2u}$ **同阶发散**。这正是 (1.3) 在小 $u$ 可以成立的机制：两边都是 $1/u$ 阶，
系数比较给出 $t^3\cdot\frac1u$ 与 $2t^3uF\sim 2t^2B(0)$ 的平衡，由 $h(0)$ 与 $g(u)=h(0)/u$ 承担。
因此 Yukawa block 不是可选装饰，而是归约不等式在小 $u$ 端的必要条件。

### 1.5.3 大 $u$ 端的符号检查

`negative_direct_tail`（`:296-319`）认证的**并非**整个 Yukawa 块 $B(t,u)$ 为负（事实上由于成对项贡献，
$B(1,64)>0$），而是**未缩放的直接接触交叉项之和**——即
$$\sum_{b:\,\text{kind}=Y}\Phi_b(\log t)\sum_{i=0}^{m-1}M^{(b)}_{0,\,1+i}\frac{a_i^2}{4\pi}e^{-a_i u}
 +u\sum_{b:\,\text{kind}=E}\Phi_b(\log t)\sum_{i=0}^{n-1}\Big(\frac{p_i}{\pi}\Big)^{3/2}e^{-p_i u^2}\sum_{k=0}^{2}M^{(b)}_{0,\,1+3i+k}\,k!L_k^{1/2}(p_i u^2)$$
（代码对非基块用 $|\Phi_b(\log t)|\le 1$ 取绝对值放缩、基块 $\Phi_b\equiv 1$ 保留符号，并按 `L[k][l]` 即 $k!L_k^{1/2}$ 系数计入）在一切 $t>0$ 与 $u\ge U=64$（`:295`）上除以 $e^{-a_{\min}u}$ 一致严格为负：
$$\text{direct Delta tail}(t,u)\cdot e^{a_{\min}u}\ \le\ -1.6588709078181192\times 10^{-5}\ <\ 0\qquad(t>0,\ u\ge 64),$$
见 `RESULT.txt:27`；这保证了在大 $u$ 尾部检查 `tail_slab`（`:325-358`）中可直接丢弃非正的未缩放直接接触交叉项，只保留剩余项的上包络 `den`。
`tail_slab`（`:325-358`）同时判定小 $t$、大 $u$ 区域：判据
$$\frac{1}{\texttt{cutoff}}+2\,\texttt{den}-\alpha(1+a)\ \le\ 0\tag{1.12}$$
是 (1.3)/(1.6) 除以 $t^3 u$ 后在 $t\in[a,b]$、$u\ge\texttt{cutoff}$ 上**左端 $\le 0$** 的充分条件（其中 `den` 是丢弃非正未缩放接触交叉项后剩余 $F_{\mathrm{off}}(1,t,u)$ 项的上包络）；由于 $h\ge 0$ 处处成立（即使在 $u\in[64,96)$ 上 $h(u)>0$ 或小 $t$ 时 $h(tu)>0$，右端 $\frac{h(u)}{u}+t^4\frac{h(tu)}{u}$ 仍恒 $\ge 0$），左端 $\le 0$ 立即蕴含 (1.3)/(1.6) 严格成立。

## 1.6 Mellin 调制 $\Phi_m(\log t)$ 与目标泛函

三个调制族（`mod_at`，`:172-176`；`build_cert_10938.py:78-82` 的 `modulation`）：
$$1,\qquad \cos(\omega\log t)\ (\omega\in\{1,2,3.5,6\}),\qquad e^{-\beta(\log t)^2}\ (\beta=0.3).$$
三条必须核对的解析事实：

1. **只依赖比值。** $\log t=\log b-\log a$，因此 $\Phi(\log t)$ 在延拓 (1.4) 下自动满足 `hscale`
   （$s$ 同时进入 $a,b$，比值不变）。这不是额外假设，而是 `mellin_majorant_lift` 只要求一次齐次性的原因之一。
2. **在 $t=1$ 处为 $1$。** $\Phi_m(0)=1$，所以 $t=1$ 时所有调制重合，`Φ` 不改变重合处的核值。
3. **Bochner 正定。** 三者分别是 $\delta_0$、$\tfrac12(\delta_\omega+\delta_{-\omega})$、$\mathcal N(0,2\beta)$ 的
   特征函数（`certify_m1_mellin.py:212-216` 的注释给出同一判定），故 $K(a,b)=\Phi_m(\log a-\log b)$
   在 $(\log a)$ 变量上是正定核，$\big[\Phi_m(\log a_i-\log a_j)\big]_{ij}\succeq0$。

对 $(t,u)$ 的**归约不等式**（1.3）而言，调制只是把 $F$ 的分块 Gram 乘以 $\Phi_m(\log t)$；C++ 在
`:189-191` 对每个 block 先取 `phi=mod_at(...)` 再加权进 $Q$，与 (1.3) 中 $F(1,t,u)$ 的定义一致。
对**全局**正性，见第二部分 2.6。

**目标泛函。** Lean 的常数是（`:749-750`）
$$C_{\mathrm{Lean}}=\alpha+4\pi\int_{(0,\infty)}u^2g(u)\,du,$$
代入 $g=h/u$ 得 $4\pi\int u\,h(u)\,du$。Python 用梯形/辛普森精确有理上下界计算该积分
（`certify_m1_mellin.py:223` 的 `integral=sum((b-a)*(x*(2a+b)+y0*(a+2b))/6 ...)`，即每个节点的三次精确积分），
再
$$C=\alpha+c_0+4\pi\int_0^{96}u\,h(u)\,du\quad(\texttt{certify\_m1\_mellin.py:224}).\tag{1.13}$$
$4\pi$ 的来源是球面积分 `radial_integral_three`（`SchurPSDDuality.lean:268-273`）：
$\int_{\mathbb R^3}f(\|z\|)dz=4\pi\int_0^\infty r^2f(r)dr$。$c_0$ 是第二部分的对象。

当前证书数值（`RESULT.txt:22-23`）：
$$\alpha=\frac{800731234781}{1099511627776}=0.7282608156,\quad
c_0=\frac{55027688524945330569319}{151115727451828646838272}=0.3641426968,$$
$$4\pi\int u\,h\,du\approx1.3373\times10^{-3},\qquad C_{\text{ceiling}}=1.093740834191,\qquad F_x\le1.175400949663.$$

## 1.7 C++ 判定的严格性结构（为什么 (1.3) 被覆盖）

1. **区间算术的 IEEE 保证**：`rounding()`（`:66-73`）把舍入设为 `FE_UPWARD`，并实测 `addsd` 的上/下舍入；
   `mul/add/divu/sqrtr` 全是内联汇编（`:28-31`），杜绝编译器重排；编译命令固定
   `-frounding-math -fno-fast-math -ffp-contract=off`（`RESULT.txt:41`）。
2. **$\pi$ 的双侧包围**：`const PI(0x1.921fb54442d18p+1, 0x1.921fb54442d19p+1)`（`:74`），
   并由 `certify_m1_mellin.py:219-222` 用 Machin 公式 $16\arctan\tfrac15-4\arctan\tfrac1{239}$ 的 22 项
   交错级数独立复算，两侧都夹住。
3. **$(0,1]\times[0,\infty)$ 的覆盖**：$\theta$ 按几何倍数切 103 个 slab（`:516`），
   $u$ 先按 `r0`（`:511`）切 80 个径向面板，再在 $u\ge U$ 处以逐层倍增的 `tail` 直到 `tail_slab` 通过（`:531-533`）；
   每个面板用 Chebyshev–Lobatto 度 16 张量插值，插值余项 $4M(\text{width}/4r_0)^{17}$ 与
   $136M(\text{width}/4r_u)^{17}$（`:449`）被加进包围后再判号（`:422-433`）。
4. **小 $t$**：$t\le t_0=1.1641532182693482\times10^{-10}$ 由 `tail_slab(0,t0,U)`（`:509`）与大 $u$ 尾部一起处理；
   $t_0$ 由 `envelope(t0).constant+linear*U <= hmin([0,U])` 的循环（`:505-508`）自动确定，
   见 `RESULT.txt:28` 的 `small theta in (0,1.1641532182693482e-10]`。
5. **包络的解析界**：`envelope`（`:267-294`）对完整的 $V(t,u)=t^3+2t^2(uA+B)-\alpha t^3(1+t)u$（已包含外层 $t^3$、$2t^2$ 与 $-\alpha t^3(1+t)u$ 项，返回 `{H3+6*H2*B, H3*alpha*(1+H)+6*H2*A}`）给出 `constant + linear*|u|` 型的复域上界，
   其中 $\cos(\omega\log z)\le e^{\omega\pi/6}$、$e^{-\beta\log^2z}\le e^{\beta(\pi/6)^2}$（`:270-272`），
   多项式用 `poly_bound`（`:256-260`）的 $x^je^{-x/2}\le j^j$。
6. **验收输出**：`PASS covering (0,1] x [0,infinity)`（`RESULT.txt:29`），
   `evaluated panels 4961 / accepted panels 4823 / polynomial boxes visited 192235 / accepted leaves 79138`。

以上全部是**判据的严格性**，不涉及数学解释；数学解释就是第 1.2–1.6 节。

## 1.8 Lean 侧物理定理的适用范围（必须写明）

1. **对象**：`FiniteRankRDM N`（任意有限 $N$；占据数 $\le1$，正交归一的轨道，可积重叠）。
   $a(x)=\rho(x)^{1/3}$ 由 `densityScale` 给出，需要 `density_integrable`（`SchurPSDDuality.lean:257`），
   对有限秩自动成立。
2. **实值主定理** `m1_all_density_master_bound_of_integrable`（`:736-752`）与
   `m1_gaussian_mellin_all_density_bound_of_integrable`（`:753-771`）的假设是：
   `hsym`、`hscale`、`hρ : Integrable (ρ^(4/3))`、核的可积性 `hK`、核正性 `hF : 0 ≤ ∬F|γ|²`、
   `hg : 0 ≤ g`、`hgint : IntegrableOn (u^2 g) (Ioi 0)`、以及归约假设 `hred`。
   结论 $X(\gamma)\le\big(\alpha+4\pi\int u^2g\big)\int\rho^{4/3}$。
3. **无额外假设的 `ENNReal` 版**：`m1_all_density_master_bound_ennreal`（`:996-1014`）与
   `m1_gaussian_mellin_all_density_bound_ennreal`（`:1017-1029`）证明
   `extendedExchangeMagnitude γ ≤ ofReal C * extendedDensityMoment γ`，其中
   `extended_exchange_bound`（`:971-995`）分两类：$\int\rho^{4/3}<\infty$ 时回到实值定理；
   $=\infty$ 时右端为 $\top$，不等式平凡。这是**二分类**论证，不是谱截断。
4. **对角被剔除。** `mellin_exchange_estimate`（`:619-735`）内部的 `hne : ∀ᵐ z, z.1 ≠ z.2`
   （`:672-675`，用 `volume.ae_ne`）使 $r=\|x-y\|>0$ 几乎处处成立，因此 `hred` 只被用在 $u>0$。
   这一点决定了**接触项必须单独处理**（第二部分），也解释了为什么 C++ 的 `design` 把 Gram 的 $(0,0)$ 元
   置零（`build_cert_10938.py` 的 `design`：`e=np.zeros((d,d,n))`，只填 $(0,j)$ 交错项与 $(i,j)$、$i,j\ge1$ 的块）。
5. **未进内核的部分（边界声明）：**
   - 证书 $A$ 部分的 $m=2$ 扇区与 $B$ 部分（Yukawa）不在 `gaussMellinGram` 族内，其 `hF` 目前由
     `certify_m1_mellin.py:128-189` 的 3D 正则化 Schur Gram 云检查数值支撑，**不是**内核定理；
   - 归约不等式 (1.3) 由 C++ 区间验证器判定，**不是** Lean 的内核证明；
   - Lean 中的具体实例目前是 `M1AllDensityCertified.lean` 的旧证书（宽度 $\{3,7,13\}$、秩 2 Gram、
     `m1_certified_reduced` 在第 3027-3028 行），给出 $C\le1.188$；
   - 对**一般有限迹 1-RDM**（无限秩、迹有限）的谱截断＋Fatou 通道属于标准论证，但当前开发中**没有**
     对应的内核引理；`FiniteRankRDM N` 只覆盖有限秩。

---

# 第二部分　统一 Fourier 振幅、对角 Dirac 接触项 $c_0=\sum v_{b,r,0}^2$ 与任意密度严格延拓

## 2.1 统一 Fourier 振幅：同时导出接触项与非对角核 $F_{\mathrm{off}}$

在三维动量空间 $\mathbb{R}^3$（测度 $\frac{dk}{(2\pi)^3}$）中，对每个块 $b\in\{1,\dots,7\}$（对应 `kind` $\in\{E,Y\}$ 与 Bochner 调制测度 $\mu_b\ge 0$，满足 $\Phi_b(s)=\int_{\mathbb{R}} e^{i\omega s}\,d\mu_b(\omega)$）及每个因子 $r\in\{1,\dots,\mathrm{rank}_b\}$，在任意正尺度场 $a(x)>0$ 与调制频率 $\omega\in\mathbb{R}$ 下定义**统一带相位与局部伸缩的振幅**：
$$\mathcal{A}_{b,r,\omega}(x,k):=\frac{e^{-ik\cdot x+i\omega\log a(x)}}{a(x)}\left(v_{b,r,0}+\sum_{j\ge 1}v_{b,r,j}\,\psi^{(b)}_j\!\left(\frac{|k|}{a(x)}\right)\right),\tag{2.1}$$
其中径向特征为：
- **`E` 块**（$j=(i,m)$，$m\in\{0,1,2\}$）：$\psi^{(E)}_{i,m}(\xi):=\Big(\frac{\xi^2}{4p_i}\Big)^m e^{-\xi^2/(4p_i)}$；
- **`Y` 块**（$j=i$）：$\psi^{(Y)}_i(\xi):=\dfrac{a_i^2}{a_i^2+\xi^2}$。

形式上对 $(b,r,\omega,k)$ 求模方配对：
$$F(x,y):=\sum_{b,r}\int_{\mathbb{R}} d\mu_b(\omega)\int_{\mathbb{R}^3}\frac{dk}{(2\pi)^3}\,\overline{\mathcal{A}_{b,r,\omega}(x,k)}\,\mathcal{A}_{b,r,\omega}(y,k).$$
展开 (2.1) 中的括号乘积即**同时**给出对角接触项与全部非对角核（按 $M^{(b)}=\sum_r v_{b,r}v_{b,r}^\top$ 合并）：
1. **$(0,0)$ 接触项**：对每个 $(b,r)$，利用 $\Phi_b(\log(a(x)/a(y)))\big|_{x=y}=\Phi_b(0)=1$ 与 $\int_{\mathbb{R}^3}\frac{dk}{(2\pi)^3}e^{ik\cdot(x-y)}=\delta(x-y)$，得
   $$F_{\mathrm{contact}}(x,y)=\left(\sum_{b,r}v_{b,r,0}^2\right)\frac{\delta(x-y)}{a(x)a(y)}=c_0\,a(x)^{-2}\delta(x-y),\qquad c_0:=\sum_{b,r}v_{b,r,0}^2.\tag{2.2}$$
2. **$(0,j)$ 与 $(j,0)$ 交叉项**：以 `E` 块为例（$a(x)=1, a(y)=t, |x-y|=u$），
   $$\frac{1}{t}\int_{\mathbb{R}^3}\frac{dk}{(2\pi)^3}e^{ik\cdot w}\Big[\psi^{(E)}_{i,m}(|k|)+\psi^{(E)}_{i,m}(|k|/t)\Big]
     =\frac{1}{t}\Big(\frac{p_i}{\pi}\Big)^{3/2}\Big[e^{-p_i u^2}m!L_m^{1/2}(p_iu^2)+t^3 e^{-p_i t^2 u^2}m!L_m^{1/2}(p_it^2u^2)\Big],$$
   乘以 $\Phi_b(\log t)$ 与 $M^{(b)}_{0,\,1+3i+m}$ 即逐项还原 (1.9) 的 $A^{\mathrm{cross}}/t$；同理 `Y` 块交叉项逐项还原 (1.11) 的 $B^{\mathrm{cross}}/(tu)$。
3. **$(i,j)$ 成对块（$i,j\ge 1$）**：乘积 $\psi^{(b)}_i(|k|)\psi^{(b)}_j(|k|/t)$ 的逆 Fourier 变换（乘 $t^{-1}\Phi_b(\log t)M^{(b)}_{ij}$）逐项还原 (1.10) 的 $A^{\mathrm{pair}}/t$ 与 §1.5.1 的 $B^{\mathrm{pair}}/(tu)$。

因此，$F = c_0\,a^{-2}\delta + F_{\mathrm{off}}$ 中 $c_0$ 与 $F_{\mathrm{off}}$ 来自同一个完全平方振幅 (2.1)，且在 $u>0$ 的归约不等式 (1.3)/(1.6) 中仅出现 $F_{\mathrm{off}}$，接触项 $c_0$ 必须在最终常数 $C=\alpha+c_0+4\pi\int_0^{96}uh\,du$ 中支付。

## 2.2 无奇异态漏洞的两阶段严格证明

注意存在合法的秩一奇异态（例如 $\rho(x)=(4\pi|x|^2)^{-1}\mathbf{1}_{0<|x|<1}$，其 $\int\rho=1$、$\int\rho^{4/3}<\infty$，但 $\int\rho^2=\infty$）：若对 $a=\rho^{1/3}$ 做上截断 $a_n\le n$，则 $\int a_n^{-2}\rho^2\ge n^{-2}\int\rho^2=\infty$，无法直接对一般奇异态在截断层面取极限。为彻底绕开该问题，分两阶段严格证明最终目标不等式
$$\frac{1}{2}\iint_{\mathbb{R}^3\times\mathbb{R}^3}\frac{|\gamma(x,y)|^2}{|x-y|}\,dx\,dy\;\le\;C\int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx,\qquad C=\alpha+c_0+4\pi\int_0^{96}u\,h(u)\,du.\tag{2.3}$$

### 阶段 A：光滑紧支有限秩态（$\phi_p\in C_c^\infty(\mathbb{R}^3)$）

设 $\gamma=\sum_{p=1}^N\lambda_p|\phi_p\rangle\langle\phi_p|$（$0\le\lambda_p\le 1$，$\phi_p\in C_c^\infty(\mathbb{R}^3)$ 正交归一），记紧支集 $K:=\bigcup_{p=1}^N\operatorname{supp}(\phi_p)$（故 $|K|<\infty$，$\rho\in C_c^\infty(\mathbb{R}^3)\subset L^1\cap L^\infty$，且 $\gamma(x,y)=0$ 于 $(K\times K)^c$）。

1. **仅做下截断（不做上截断）**：对任意 $\delta>0$，定义连续正尺度场
   $$a_\delta(x):=\max\big(\rho(x)^{1/3},\,\delta\big).$$
   在紧支集 $K$ 上处处有 $\delta\le a_\delta(x)\le\max(\|\rho\|_\infty^{1/3},\delta)<\infty$，且 $a_\delta(x)\ge\rho(x)^{1/3}$ 处处成立，从而 $\rho(x)\le a_\delta(x)^3$ 且 $|\gamma(x,y)|^2\le\rho(x)\rho(y)\le a_\delta(x)^3a_\delta(y)^3$。

2. **动量空间正高斯阻尼 $e^{-\varepsilon|k|^2}$ 与 Schur 乘积正性**：对任意 $\varepsilon>0$，在统一振幅 (2.1) 的动量积分中直接乘入逐点正因子 $e^{-\varepsilon|k|^2}$：
   $$Q_{\varepsilon,\delta}:=\sum_{b,r}\int_{\mathbb{R}} d\mu_b(\omega)\int_{\mathbb{R}^3}\frac{dk}{(2\pi)^3}\,e^{-\varepsilon|k|^2}\sum_{p,q=1}^N\lambda_p\lambda_q\left|\int_{K}\mathcal{A}^{(\delta)}_{b,r,\omega}(x,k)\,\phi_p(x)\overline{\phi_q(x)}\,dx\right|^2\ \ge\ 0,\tag{2.4}$$
   其中 $\mathcal{A}^{(\delta)}_{b,r,\omega}$ 为将 (2.1) 中 $a(x)$ 替换为 $a_\delta(x)$ 所得振幅。因 $\phi_p\in C_c^\infty$、$a_\delta^{-1}\le\delta^{-1}$、$|\psi^{(b)}_j|\le C_j$ 且 $e^{-\varepsilon|k|^2}\in L^1(\mathbb{R}^3)$，Fubini/Tonelli 定理**无条件适用**（不要求特征紧支，也无需任何 $\|\hat\eta_\varepsilon\|_2$ Cauchy 断言），展开模方即得
   $$Q_{\varepsilon,\delta}=\iint_{K\times K} F_{\varepsilon,\delta}(x,y)\,|\gamma(x,y)|^2\,dx\,dy\ \ge\ 0.$$

3. **令 $\varepsilon\to 0^+$（固定 $\gamma\in C_c^\infty$ 与 $\delta>0$）**：
   - *接触块 $(0,0)$*：$\int_{\mathbb{R}^3}\frac{dk}{(2\pi)^3}e^{-\varepsilon|k|^2}e^{ik\cdot(x-y)}=G_\varepsilon(x-y):=(4\pi\varepsilon)^{-3/2}e^{-|x-y|^2/(4\varepsilon)}\ge 0$ 是精确的 $L^1$ 逼近恒等式（$\int G_\varepsilon=1$）。令
     $$\Psi_{b,\delta}(x,y):=a_\delta(x)^{-1}a_\delta(y)^{-1}\Phi_b\!\big(\log(a_\delta(x)/a_\delta(y))\big)\,|\gamma(x,y)|^2,$$
     它于 $K\times K$ 上连续且紧支。由 $L^1$ 逼近恒等式及 $\Phi_b(0)=1$、`gamma_diag`（$|\gamma(x,x)|^2=\rho(x)^2$），
     $$\lim_{\varepsilon\to 0^+}\sum_{b,r}v_{b,r,0}^2\iint_{K\times K}G_\varepsilon(x-y)\,\Psi_{b,\delta}(x,y)\,dx\,dy
       =c_0\int_{K}a_\delta(x)^{-2}\rho(x)^2\,dx.$$
   - *交叉块 $(0,j)$ 与成对块 $(i,j)$*：由于乘以 $e^{-\varepsilon|k|^2}$ 对应空间核与 $G_\varepsilon$ 的卷积，而每个未阻尼空间核要么为 $C^\infty$ 有界（Hermite–Gaussian），要么在 $K\times K$ 上被 $C_\delta/|x-y|\in L^1_{\mathrm{loc}}(\mathbb{R}^3)$ 支配（Yukawa），再由 $\Psi_{b,\delta}\in C_c(K\times K)$ 的有界紧支性及 Young 卷积不等式/控制收敛定理，得
     $$\lim_{\varepsilon\to 0^+}\iint_{K\times K}F_{\mathrm{off},\varepsilon,\delta}(x,y)\,|\gamma(x,y)|^2\,dx\,dy
       =\iint_{K\times K}F_{\mathrm{off},\delta}(x,y)\,|\gamma(x,y)|^2\,dx\,dy.$$
   汇总即证：对固定光滑紧支 $\gamma$ 与任意 $\delta>0$，
   $$c_0\int_{K}a_\delta(x)^{-2}\rho(x)^2\,dx+\iint_{K\times K}F_{\mathrm{off},\delta}(x,y)\,|\gamma(x,y)|^2\,dx\,dy\ \ge\ 0.\tag{2.5}$$

4. **先结合已认证 2D 不等式，再令 $\delta\to 0^+$（消去 $F_{\mathrm{off}}$）**：
   因 C++ 验证的归约不等式 (1.3)/(1.6) 对**任意正尺度** $a,b>0$ 成立，将其代入 $a_\delta(x),a_\delta(y)>0$，并利用 $K\times K$ 上 $|\gamma(x,y)|^2\le a_\delta(x)^3a_\delta(y)^3$、$\int_K|\gamma(x,y)|^2\,dy\le\rho(x)$ 与 (2.5)，得
   $$\begin{aligned}
   \frac{1}{2}\iint_{K\times K}\frac{|\gamma(x,y)|^2}{|x-y|}\,dx\,dy
   &\le \alpha\int_{K}\rho(x)\,a_\delta(x)\,dx + c_0\int_{K}a_\delta(x)^{-2}\rho(x)^2\,dx \\
   &\quad +\frac{1}{2}\iint_{K\times K}\Big(a_\delta(x)^7 g\big(a_\delta(x)|x-y|\big)+a_\delta(y)^7 g\big(a_\delta(y)|x-y|\big)\Big)\,dx\,dy.
   \end{aligned}$$
   对末项将内层积分从 $K$ 放宽至 $\mathbb{R}^3$（因 $g\ge 0$）并作变量替换 $z=a_\delta(x)(y-x)$，恰得 $\big(4\pi\int_0^{96}u\,h(u)\,du\big)\int_K a_\delta(x)^4\,dx$。因此对一切 $\delta>0$，
   $$-E_x[\gamma]\ \le\ \alpha\int_K \rho(x)a_\delta(x)\,dx + c_0\int_K a_\delta(x)^{-2}\rho(x)^2\,dx + \left(4\pi\int_0^{96}u\,h(u)\,du\right)\int_K a_\delta(x)^4\,dx.\tag{2.6}$$
   此时 (2.6) 已**完全不含 $F_{\mathrm{off}}$**。在紧集 $K$（$|K|<\infty$）上，当 $\delta\to 0^+$ 时：
   - $0\le\rho a_\delta\le\rho(\rho^{1/3}+1)\in L^1(K)$，逐点趋于 $\rho^{4/3}$；
   - 由 $a_\delta\ge\rho^{1/3}$，处处有 $0\le a_\delta^{-2}\rho^2\le\rho^{4/3}\in L^1(K)$，在 $\{\rho>0\}$ 上逐点趋于 $\rho^{4/3}$、在 $\{\rho=0\}$ 上恒为 $0$；
   - $0\le a_\delta^4=\max(\rho^{4/3},\delta^4)\le\rho^{4/3}+1\in L^1(K)$，逐点趋于 $\rho^{4/3}$。
   对三项分别应用**控制收敛定理**令 $\delta\to 0^+$，即对一切 $C_c^\infty$ 有限秩 1-RDM 严格证得 (2.3)。

### 阶段 B：延拓至任意满足 $\int\rho^{4/3}<\infty$ 的有限秩态（含奇异态）

设 $\gamma=\sum_{p=1}^N\lambda_p|\phi_p\rangle\langle\phi_p|$ 为任意满足 $0\le\lambda_p\le 1$、$\phi_p$ 在 $L^2(\mathbb{R}^3)$ 正交归一且 $\int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx<\infty$ 的有限秩 1-RDM（例如 $\rho(x)=(4\pi|x|^2)^{-1}\mathbf{1}_{0<|x|<1}$）。

1. 删去 $\lambda_p=0$ 的空轨道（不改变 $\gamma$ 与 $\rho$）。对每个余下的 $\lambda_p>0$，由 $\lambda_p|\phi_p|^2\le\rho\in L^1\cap L^{4/3}$ 立得 $\phi_p\in L^2(\mathbb{R}^3)\cap L^{8/3}(\mathbb{R}^3)$。
2. 由 $C_c^\infty(\mathbb{R}^3)$ 在 $L^2(\mathbb{R}^3)\cap L^{8/3}(\mathbb{R}^3)$ 中的稠密性，取 $\tilde\phi_{p,k}\in C_c^\infty(\mathbb{R}^3)$ 满足 $\|\tilde\phi_{p,k}-\phi_p\|_{L^2\cap L^{8/3}}\to 0$。因其 Gram 矩阵 $G^{(k)}_{pq}=\langle\tilde\phi_{p,k},\tilde\phi_{q,k}\rangle_{L^2}\to I$，对充分大的 $k$ 施以 $(G^{(k)})^{-1/2}$（或 Gram–Schmidt）即得**正交归一**的 $\phi_{p,k}\in C_c^\infty(\mathbb{R}^3)$，仍满足 $\phi_{p,k}\to\phi_p$ 于 $L^2(\mathbb{R}^3)\cap L^{8/3}(\mathbb{R}^3)$。
3. 令 $\gamma_k:=\sum_p\lambda_p|\phi_{p,k}\rangle\langle\phi_{p,k}|$。由阶段 A，对每个充分大的 $k$ 成立 $-E_x[\gamma_k]\le C\int\rho_k^{4/3}\,dx$。
4. 因 $\phi_{p,k}\to\phi_p$ 于 $L^2\cap L^{8/3}$：
   - 密度满足 $\rho_k\to\rho$ 于 $L^1\cap L^{4/3}$，故 $\int\rho_k^{4/3}\,dx\to\int\rho^{4/3}\,dx$；
   - 由 $L^p$ 插值（$2<\frac{12}{5}<\frac{8}{3}$），$\phi_{p,k}\to\phi_p$ 于 $L^{12/5}(\mathbb{R}^3)$，从而由 Hölder 不等式得 $f_{pq,k}:=\phi_{p,k}\overline{\phi_{q,k}}\to f_{pq}:=\phi_p\overline{\phi_q}$ 于 $L^{6/5}(\mathbb{R}^3)$；
   - 由三维 **Hardy–Littlewood–Sobolev 不等式**（指数 $p=q=6/5$，满足 $\frac{1}{6/5}+\frac{1}{6/5}+\frac{1}{3}=2$），库仑双线性型 $D(u,v)=\frac{1}{2}\iint\frac{u(x)\overline{v(y)}}{|x-y|}\,dx\,dy$ 在 $L^{6/5}(\mathbb{R}^3)\times L^{6/5}(\mathbb{R}^3)$ 上连续。
   于是
   $$-E_x[\gamma_k]=\sum_{p,q}\lambda_p\lambda_q D(f_{pq,k},f_{pq,k})\longrightarrow \sum_{p,q}\lambda_p\lambda_q D(f_{pq},f_{pq})=-E_x[\gamma],$$
   从而令 $k\to\infty$ 即得 (2.3) 对**一切**满足 $\int\rho^{4/3}<\infty$ 的有限秩 1-RDM 严格成立（完全不依赖 $\rho\in L^2$）。若 $\int\rho^{4/3}=\infty$，广义不等式右端为 $+\infty$ 而平凡成立；对无限秩有限迹 1-RDM，由谱截断 $\gamma_M=\sum_{p=1}^M\lambda_p|\phi_p\rangle\langle\phi_p|$（$\rho_M\uparrow\rho$）与 Fatou 引理亦可延拓（属未进 Lean 内核的标准分析外延）。

其中证书精确接触代价为
$$c_0:=\sum_{b,r} v_{b,r,0}^2=\frac{55027688524945330569319}{151115727451828646838272}\approx0.3641426968$$
（`m1_mellin_certificate.json` 的 `c0` 字段；由 `certify_m1_mellin.py:217-218` 从 56 个因子的第 0 分量平方求和并精确核验）。

## 2.3 与 Lean 记号的对齐

- `gamma_diag`（`SchurPSDDuality.lean:40-41`）给出等式 $|\gamma(x,x)|^2=\rho(x)^2$；阶段 A 第 3 步中 $G_\varepsilon$ 辨认的是核在 $x=y$ 处的分布作用。
- `exchangeHole_nonneg`（`:48`）与 `exchangeHole_le_density_mul`（`:56`）在阶段 A 第 4 步中给出 $|\gamma(x,y)|^2\le\rho(x)\rho(y)\le a_\delta(x)^3a_\delta(y)^3$。
- `Integrable ρ^{4/3}` 对应主定理中的 `hρ`，而阶段 B 的 $L^2\cap L^{8/3}$ 逼近与 HLS 连续性将阶段 A 无缝延拓至一切 `FiniteRankRDM`（包括 $\rho\notin L^2$ 的奇异态）。需注意 `SchurPSDDuality.lean:14` 的 `FiniteRankRDM` 仅假设每对乘积 $\overline{\phi_i}\phi_j$ 可积，未单独假设单个 $\phi_i$ 可测（例如将全体轨道同乘一个公共不可测符号 $\pm 1$ 仍满足 Lean 字段）。为此可显式构造严格可测（`AEStronglyMeasurable`）的轨道代表：因每个 $|\phi_j|^2=\overline{\phi_j}\phi_j$ 与 $\overline{\phi_j}\phi_i$ 均可积（故 Lebesgue 可测），按首个满足 $|\phi_j(x)|^2>0$ 的下标 $j$ 作可测分划 $E_j:=\{x:|\phi_j(x)|^2>0\}\setminus\bigcup_{l<j}\{x:|\phi_l(x)|^2>0\}$，在 $E_j$ 上令 $\widetilde{\phi}_i(x):=\overline{\phi_j(x)}\phi_i(x)/\sqrt{|\phi_j(x)|^2}$（在 $\bigcap_l\{|\phi_l|^2=0\}$ 上取 $0$）；则每个 $\widetilde{\phi}_i$ 严格可测，且在全空间逐点保持全部重叠 $\overline{\widetilde{\phi}_i(x)}\widetilde{\phi}_k(x)=\overline{\phi_i(x)}\phi_k(x)$、正交归一性、密度 $\rho$ 与 $|\gamma(x,y)|^2$，从而阶段 B 对 Lean 中的一切 `FiniteRankRDM` 无缝适用。

## 2.4 $u\to0$ 的双重身份（避免混淆）

证书里有两类「接触」，必须分清：

| 对象 | 位置 | 在归约不等式 (1.6) 中 | 在常数中 |
|---|---|---|---|
| $\psi_0\times\psi_j$ 交叉项（$j\ge1$） | `design` 的第 0 行；C++ `:213-215`（$Y$ 交叉项）、`:193-199`（$E$ 交叉项） | 固定 $t>0$ 时，仅 Yukawa 交叉项以 $B^{\mathrm{cross}}(t,0)/(tu)$ 具 $1/u$ 奇性并与 $\frac{1}{2u}$ 同阶；Hermite 交叉项 $A^{\mathrm{cross}}(t,u)/t$ 在 $u=0$ 有界（在 $V(t,u)$ 中乘以 $u$ 后于 $u=0$ 趋零） | 无 |
| $\psi_0\times\psi_0$（$F$ 的 $(0,0)$ 元） | `design` 中显式置 $0$ | **不出现**（$u>0$） | $c_0=\sum_{b,r}v_{b,r,0}^2$，加在 $\alpha$ 上 |

因此 $c_0$ 不是「$u=0$ 处的核值」，而是被排除在 $u>0$ 之外的对角 $\delta$ 部分的**代价**。这也解释了为什么 `build_cert_10938.py` 的 `design` 里 `e[0,0]=k[0,0]=0`：若把 $(0,0)$ 元放进归约不等式，它就退化为 $u=0$ 处的 $\delta$，无法用 $h$ 的有界值支配。

## 2.5 记账：$\alpha_{\text{total}}=\alpha+c_0$ 与内核边界

因 (2.5) 显式带有对角接触代价 $c_0\int_K a_\delta^{-2}\rho^2$，它并不直接代入要求纯非对角核积分非负的 `schur_psd_exchange_dual`（`SchurPSDDuality.lean:169-213`），而是按 §2.2 阶段 A 第 4 步（式 (2.6)）与已认证的 2D 归约不等式直接配对，再依次取 $\delta\to 0^+$ 与阶段 B（$k\to\infty$），得到 $C=\alpha+c_0+4\pi\int_0^{96}uh\,du$（式 (1.13)）。这一把 $c_0$ 单独计入常数的接触项步骤、$m=2$ Hermite–Laguerre 扇区、Yukawa 扇区及阶段 B 的 HLS 延拓目前以本文解析证明与 C++/Python 证书承担，尚未全部形式化入 Lean 内核；纯 Lean 内核已端到端验证的是 `M1AllDensityCertified.lean` 的无接触项旧证书（$C\le 1.188$）。

## 2.6 Bochner 调制保持正性

设每个调制块 $b$ 对应的调制函数 $\Phi_b(s)=\int_{\mathbb{R}}e^{i\omega s}\,d\mu_b(\omega)$（$\mu_b\ge 0$ 为 $\delta_0$、$\frac{1}{2}(\delta_\omega+\delta_{-\omega})$ 或 $\mathcal{N}(0,2\beta)$）。在 (2.4) 中，调制因子 $\Phi_b(\log(a_\delta(x)/a_\delta(y)))$ 已直接以特征相位 $e^{i\omega\log a_\delta(x)}e^{-i\omega\log a_\delta(y)}$ 对正测度 $d\mu_b(\omega)$ 积分进入完全平方内部，因此无需额外矩阵 Schur 积假设即直接保证 $Q_{\varepsilon,\delta}\ge 0$（对有限点云同样等价于 Bochner 核 $[K_b(a_i,a_j)]\succeq 0$ 与空间核的 Schur 乘积正性）。

---

## 附：本文用到的文件位置索引

- C++ 判据：`m1_cert_10938/verify_m1_mellin.cpp:248`（求值式）、`:423`（上包络验收）、`:463-476`（节点反例检测）、
  `:296-319`（`negative_direct_tail` 未缩放直接接触交叉项大 $u$ 符号）、`:325-358`（小 $t$/大 $u$ 尾部）、`:66-95`（舍入与 $\pi$、$\exp$）、`:131-156`（输入）。
- 目标泛函与 $c_0$：`m1_cert_10938/certify_m1_mellin.py:217`（$c_0$）、`:218`（校验）、`:219-222`（Machin $\pi$）、
  `:223-224`（$4\pi\int uh$ 与 $C$）、`:212-216`（Bochner 注释）。
- 证书参数化：`m1_cert_10938/build_cert_10938.py` 的 `design`（Hermite–Laguerre 与 Yukawa 核、$(0,0)$ 置零）、
  `modulation`（三族 $\Phi_m$）、`repair`（残差 (1.6) 与 $C$ 的数值复算）。
- Lean：`M1AllDensityMaster.lean:262`（`mellin_majorant_lift`）、`:267-269`（`hred`）、`:210-225`（`hscale`/`hsym`）、
  `:453-465`（`hF` 的 Gaussian 正性）、`:619-735`（`mellin_exchange_estimate`，含 `hne`）、`:736-771`（两个主定理）、
  `:963-1034`（`ENNReal` 版）；`SchurPSDDuality.lean:13-19`（`FiniteRankRDM`）、`:40-41`（`gamma_diag`）、
  `:56`（`exchangeHole_le_density_mul`）、`:144-147`（库仑与交换能量）、`:169-213`（对偶）、`:227-256`（Schur–PSD 正性）、
  `:257`（`density_integrable`）、`:268-273`（$4\pi$）、`:351`（`exchangeHole_integrable`）。
- 旧证书实例：`M1AllDensityCertified.lean:610-660`（$\alpha$、宽度 $\{3,7,13\}$、Gram）、`:3027-3028`（`m1_certified_reduced`）、
  `:3074-3130`（$C\le1.188$ 的实值与 `ENNReal` 版）。
