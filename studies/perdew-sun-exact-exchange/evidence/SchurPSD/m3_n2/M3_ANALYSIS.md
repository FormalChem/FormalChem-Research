# M3（非球单自旋秩二 Perdew–Sun 交换界）最终分析报告

本报告面向任意非球、单自旋、秩二 Perdew–Sun 态的精确交换紧界问题，记录当前已严格成立的结论、完整证明链、特例结果，以及尚未打通的路线与其障碍。所有数值由精确公式或可独立复算的表达式给出，核验记录见文末附录。

## 1. 结论与边界

- **普适上界（本方法当前最好结果）**：对任意非球单自旋秩二态，
  $$\frac{-E_x}{\int\rho^{4/3}}\ \le\ \frac{2163}{2000}\,C_1\ \approx\ 1.1808002864,\qquad F_x\le\frac{2163}{2000}\,C_1/C_{\mathrm{Dirac}}\approx1.2689603740,$$
  其中 $C_1=1.0918171858$ 为 $N=1$ Lane–Emden（$n=3$）单轨道锐常数，$C_{\mathrm{Dirac}}=\tfrac34(6/\pi)^{1/3}\approx0.9305257363$，$F_x=C/C_{\mathrm{Dirac}}$ 为对应上界增强因子。此普适常数来自显式有限步证明；本报告未确定该上界是否最优。
- **取得锐常数的情形**：**分离态定理**。密度分裂为两块、各带质量 1、块内直径 $d_1,d_2>0$、块间距 $g\ge 2/(1/d_1+1/d_2)$ 时，秩二最优交换由不交轨道实现，上界 $=D(\rho_1,\rho_1)+D(\rho_2,\rho_2)\le C_1\,I$；在上述间距假设下，两平移 Lane–Emden 为可构造的等号见证。这是本任务唯一取得锐常数并给出极值态的情形。
- **单密度特例上界**：对单个 Aubin–Talenti（共形）泡密度，经 $S^3$ 球极投影的 Birman–Schwinger 保盒谱得 $-E_x/I\le\lambda_0[\tfrac15+\tfrac25(a^2+b^2)]<C_1$（第 7 节精确式，数值约 $1.0736940159$）。这是该密度的一个低于 $C_1$ 的上界，本报告未确定该密度的真实最优值。
- **尚未证明**：非球秩二锐界等于 $C_1$（普适最优性）、普适常数小于 $1.092437$、Lean 实现。本证明仅为可形式化（formalization-ready）。
- **方法主线**：普适 $\tfrac{2163}{2000}C_1$ 的证明用 $c=\operatorname{tr}(AB)$ 的 $2/3$ 次幂 $L$ 界，并用同一 Bloch 场在所有局域球上的二阶矩给出正的 Fefferman 跨球下界，取代早期基于单球 $k(s/d)$ 的下界。证明中的精确算术步骤只依赖 $\pi>3.14159$ 与一组精确有理不等式；Fubini、HLS 有界性、FdL 球表示与 Bloch 参数化等泛函分析前提仍然必需（见第 14 节）。

## 2. 记号与归一化

- 库仑能 $D(f,g)=\tfrac12\iint \dfrac{f(x)g(y)}{|x-y|}\,dx\,dy$，$I=\int\rho^{4/3}\,dx$，$X=-E_x\ge0$，$q=4/3$。
- Fourier 归一：$\hat f(k)=\int e^{-ik\cdot x}f(x)\,dx$ 时 $D(f)=\dfrac{1}{4\pi^2}\int\dfrac{|\hat f(k)|^2}{|k|^2}\,dk$。令 $u=(-\Delta)^{-1}f$ 则 $D=2\pi\int|\nabla u|^2$，令 $V=4\pi u$ 则 $D=\dfrac{1}{8\pi}\int|\nabla V|^2$。
- 秩二态总质量 $\int\rho=2$。概率测度 $\mu=\rho\,dx/2$，$\nu=\rho^{q}\,dx/I$。
- **适用域**：轨道 $\Phi=(\varphi_1,\varphi_2)$ 取 Lebesgue 可测、正交归一的复 $L^2$ 轨道，密度 $\rho=|\varphi_1|^2+|\varphi_2|^2\in L^1\cap L^{4/3}$ 的有限情形（$\int\rho=2$、$I<\infty$）。在零密度集 $\{\rho=0\}$ 上 $u=\Phi/\sqrt\rho$ 无定义，可任取单位 spinor 或 Bloch 方向，不影响下文各积分（该集按 $\rho\,dx$、$\rho^{4/3}\,dx$ 测度为零）。

## 3. 精确恒等式：$\mathbb{C}P^{N-1}$ 与秩二 Bloch

记 $\rho_i=|\varphi_i|^2$、$w=\varphi_1\overline{\varphi_2}$，由 $\gamma(x,y)=\sum_i\varphi_i(x)\overline{\varphi_i(y)}$、$X=\tfrac12\iint|\gamma(x,y)|^2/|x-y|$ 展开 $|\gamma|^2$ 的对角与交叉项得
$$X=D(\rho_1)+D(\rho_2)+2D(\operatorname{Re}w)+2D(\operatorname{Im}w),$$
交叉来自 $2\operatorname{Re}[w(x)\overline{w(y)}]=2[\operatorname{Re}w(x)\operatorname{Re}w(y)+\operatorname{Im}w(x)\operatorname{Im}w(y)]$。等价地取 $u=\Phi/\sqrt\rho$、$p=uu^\*$，则 $\int\rho\,p=\mathrm{Id}$，$\operatorname{tr}(p(x)p(y))=|\langle u(x),u(y)\rangle|^2$，于是
$$X=D(\rho)-\tfrac14\iint\frac{\rho(x)\rho(y)\,\lVert p(x)-p(y)\rVert^2}{|x-y|}=\frac1N D(\rho)+\sum_a D(\rho q_a),$$
$q_a$ 取在 Hermitian traceless 实 Hilbert–Schmidt 正交基上，$\sum_a q_a^2=1-\tfrac1N$，$\int\rho q_a=0$。秩二 Pauli–Bloch 参数化 $n$ 给
$$X=\tfrac12\bigl(D(\rho)+S\bigr),\qquad S=\sum_{j}D(\rho n_j),\quad |n|=1,\ \int\rho n=0,\qquad 0\le S\le D(\rho).$$
反向轨道式 $u=\bigl(\sqrt{(1+n_3)/2},\,(n_1+in_2)/\sqrt{2(1+n_3)}\bigr)$（南极 $u=(0,1)$）定相位。由 $0\le S\le D(\rho)$ 得 $\tfrac12 D(\rho)\le X\le D(\rho)$。

## 4. 向量重排引理（有限维、任意维 $d$）

对实零均值 $f$，$D(f)+2D(f_+,f_-)=D(f_+)+D(f_-)\le C_1\bigl(\int|f|/2\bigr)^{2/3}\int|f|^{4/3}$。向量版对有限维值 $F$（设 $\int F=0$、$|F|\in L^1\cap L^{4/3}$；$F\equiv0$ 时两边皆零，平凡成立）与球方向 $e\in S^{d-1}$ 做 Haar 平均，Hölder$(3,3/2)$ 与 Jensen 给
$$\sum_j D(F_j)\le C_1\Bigl(\int|F|/2\Bigr)^{2/3}\int|F|^{4/3}.$$
具体取 $\mu=|F|/\!\int|F|$、$\nu=|F|^{4/3}/\!\int|F|^{4/3}$，$m(e)=\mathbb{E}_\mu|e\cdot F/|F||$、$b(e)=\mathbb{E}_\nu|e\cdot F/|F||^{4/3}$，有 $\int m^2\le1/d$、$\int b^{3/2}\le1/d$、$\int D(e\cdot F)=\tfrac1d\sum_j D(F_j)$。

应用于 $w=\varphi_1\overline{\varphi_2}$、$t=\int|w|$：
$$X\le C_1(I_1+I_2)+2C_1\,(t/2)^{2/3}\!\int|w|^{4/3}-\Delta_{\mathrm{diag}},\quad \Delta_{\mathrm{diag}}=C_1(I_1+I_2)-D(\rho_1)-D(\rho_2)\ge0.$$
这是显式盈余判据，不能仅凭 $t$ 小套粗界。反例：取 $|n_\perp|=t$ 常量、$n_1$ 与 $n_3$ 符号独立均衡，改善项约 $\tfrac12 t^2$，而 $\delta(t)\sim t^2/3$，固定轴估计仍超界，须配纯几何诊断（第 5 节 $\tau$ 大支）。

## 5. 普适上界 $C\le\tfrac{2163}{2000}C_1$ 的完整证明

本节取 $C=C_1$。第 4 节向量重排引理在 $F=\rho n$ 代入（$|F|=\rho$，故 $\mu=\rho\,dx/2$、$\nu=\rho^{4/3}dx/I$），给 $m(e)=\mathbb{E}_\mu|e\cdot n|$、$b(e)=\mathbb{E}_\nu|e\cdot n|^{4/3}$。记 $A=\mathbb{E}_\mu[nn^\top]$、$B=\mathbb{E}_\nu[nn^\top]$（均 $3\times3$ PSD、迹 1），$c=\operatorname{tr}(AB)$，$\tau=\lambda_{\max}(A)$，$d=D(\rho)/(CI)$，$s=S/(CI)$，$x=(d+s)/2=X/(CI)$，$x_0=\tfrac{2163}{2000}$，$e_\ast=x_0-1=\tfrac{163}{2000}$，$c_0=\tfrac{1201}{2000}$。目标：对一切态 $x\le x_0$。

**核心角函数。** 对 $e\in S^2$ Haar、单位向量 $n,v$，由二维各向同性 Gauss 表示得 $3\,\mathbb{E}_e|e\cdot n|\,|e\cdot v|=k(n\cdot v)$，$k(z)=\tfrac2\pi(\sqrt{1-z^2}+z\arcsin z)$。$k$ 偶、$k(0)=2/\pi$、$k(1)=1$，作为 $z$ 与 $z^2$ 的函数均凸（$\arcsin z/z$ 递增），故 $k(z)\le \tfrac2\pi+(1-\tfrac2\pi)z^2$ 与 $k(z)\ge(2+z^2+z^4/12)/\pi$。

**改进的 $L$ 界。** 对固定单位 $v$，用 $\mathbb{E}_e(e\cdot v)^2=1/3$ 与 Hölder，
$$3\,\mathbb{E}_e m(e)^{2/3}|e\cdot v|^{4/3}=3\,\mathbb{E}_e (m|e\cdot v|)^{2/3}(|e\cdot v|^2)^{1/3}\le\bigl(3\mathbb{E}_e m|e\cdot v|\bigr)^{2/3}=\bigl(\mathbb{E}_\mu k(n\cdot v)\bigr)^{2/3}.$$
对 $\nu$ 再用 Jensen（$2/3$ 次幂凹）与同一 chord 界，
$$L:=3\,\mathbb{E}_e m^{2/3}b\le\bigl(\mathbb{E}_\nu\mathbb{E}_\mu k(n\cdot v)\bigr)^{2/3}\le\Bigl[\tfrac2\pi+\bigl(1-\tfrac2\pi\bigr)c\Bigr]^{2/3},\qquad c=\operatorname{tr}(AB).$$
此 $2/3$ 次幂界强于旧 $\operatorname{tr}(A^2)$ 的 $1/3$ 次幂界。可用的上界侧为 $2L$，其中 $L\le b_0^{2/3}$ 的 $2/3$ 次幂不可省。

**$c$ 的上界。** 沿 $A$ 顶轴 $e$，令 $r=|n-e(e\cdot n)|$（横向长度，$|n|=1$ 时 $r^2=1-(e\cdot n)^2$）、$y=\mathbb{E}_\nu r^2$。沿该轴把每点 spinor 按标量 Lane–Emden 分裂，两质量 $a,b=(1\pm\sqrt{1-r^2})/2=(1\pm|e\cdot n|)/2$，亏量
$$\delta(r)=1-a^q-b^q=1-2^{-1/3}H(v),\qquad v=\sqrt{1-r^2}=|e\cdot n|,\quad H(v)=\tfrac12\bigl((1+v)^q+(1-v)^q\bigr).$$
此处 $a^q+b^q=2^{-q}\cdot2H(v)=2^{-1/3}H(v)$（$q=4/3$）。$H''(v)=\tfrac29\bigl((1+v)^{-2/3}+(1-v)^{-2/3}\bigr)>0$，且在 $[0,1)$ 递增（$H'''(v)=\tfrac4{27}\bigl((1-v)^{-5/3}-(1+v)^{-5/3}\bigr)\ge0$）。由 $H(0)=1$、$H'(0)=0$ 的 Taylor 积分式 $(H(v)-1)/v^2=\int_0^1(1-\xi)H''(\xi v)\,d\xi$ 随 $v$ 递增，故在 $[0,1]$ 上 $(H(v)-1)/v^2\le H(1)-1=2^{1/3}-1$，即 $H(v)\le1+(2^{1/3}-1)v^2$。代入得 $\delta(r)=1-2^{-1/3}H(v)\ge1-2^{-1/3}-2^{-1/3}(2^{1/3}-1)v^2=\kappa(1-v^2)=\kappa r^2$，$\kappa=1-2^{-1/3}$。归一上界（A2 沿顶轴代入）给
$$x\le1+\mathbb{E}_\nu\bigl[\tfrac12 t^{2/3}r^{4/3}-\delta(r)\bigr],\qquad t=\mathbb{E}_\mu r\le\sqrt{1-\tau}\ (\text{因 }\mathbb{E}_\mu r^2=1-\tau,\ \text{Jensen}).$$
再用 $\delta(r)\ge\kappa r^2$、$\mathbb{E}_\nu r^{4/3}\le y^{2/3}$（Jensen）与 $t^{2/3}\le(1-\tau)^{1/3}$ 得 $x\le1+\tfrac12(1-\tau)^{1/3}y^{2/3}-\kappa y$。断言：若 $x>x_0$ 则 $c\le c_0$。当 $\tau\le\tfrac12$ 时 $c\le\tau\le\tfrac12<c_0$。否则 $u=2\tau-1>0$，$B$ 顶轴投影为 $1-y$，故 $c\le\tau(1-y)+(1-\tau)y=\tfrac12+u(\tfrac12-y)$。反设 $c>c_0$，则 $y<1-c_0=\tfrac{799}{2000}$ 且 $u>(c_0-\tfrac12)/(\tfrac12-y)$，于是
$$\frac{(1-u)y^2}{16}\le\frac{(1-c_0-y)y^2}{16(\tfrac12-y)}\le(e_\ast+k_0 y)^3,\qquad k_0=\tfrac{20629}{100000}<\kappa\ (\text{因 }2(1-k_0)^3>1),$$
第一处不等式在 $y=0$ 取等（两边皆零），但 $x>x_0$ 蕴含 $y>0$，故不影响；最后一步即四次式 $P(y)=16(e_\ast+k_0 y)^3(\tfrac12-y)-(1-c_0-y)y^2\ge0$（下 Bernstein 证书）。另一方面 $x>x_0$ 把 $x\le1+\tfrac12(1-\tau)^{1/3}y^{2/3}-\kappa y$（$1-\tau=(1-u)/2$）立方后给 $(e_\ast+k_0 y)^3\le(e_\ast+\kappa y)^3<(1-u)y^2/16$，与上链矛盾，故 $c\le c_0$。

**正的 Fefferman 跨球下界。** 对任一局域球 $B$，记 $M=\int_B\rho$，$\mathbb{E}_B$ 用权 $\rho/M$，$m=\mathbb{E}_B n$，$A_B=\mathbb{E}_B nn^\top$，$w(e)=\mathbb{E}_B|e\cdot n|$。$w$ 在常量上的投影为 $\tfrac12$，在无迹二次型 $e^\top He$ 上的投影为 $\tfrac{15}{16}e^\top(A_B-\tfrac13\mathrm{Id})e$。两者由球面矩 $\mathbb{E}_e|e\cdot v|e^\top He=\tfrac18 v^\top Hv$ 与 $\mathbb{E}_e(e^\top Ke)(e^\top He)=\tfrac{2}{15}\operatorname{tr}(KH)$（$H,K$ 无迹）正交，故
$$3\,\mathbb{E}_e w(e)^2\ge\tfrac34+\tfrac{45}{128}\bigl\lVert A_B-\tfrac13\mathrm{Id}\bigr\rVert_{\mathrm{HS}}^2,\qquad \bigl\lVert A_B-\tfrac13\mathrm{Id}\bigr\rVert^2\ge\tfrac32(|m|^2-\tfrac13)_+^2$$
（后者由 $A_B\ge mm^\top$、$\operatorname{tr}A_B=1$）。乘正 FdL 权 $M^2$、对 $(r,z)$ 积分并 Jensen（$S/D(\rho)$ 恰是该权下 $|m|^2$ 的平均）得
$$3\,\mathbb{E}_e D(\rho\,|e\cdot n|)\ge D(\rho)\Bigl[\tfrac34+\tfrac{135}{256}\bigl(S/D(\rho)-\tfrac13\bigr)_+^2\Bigr].$$
与保负交叉平均合并。以 $f_e=\rho\,e\cdot n$ 记方向投影密度，$M=0$ 的空球对各 $(r,z)$ 以权 $M^2=0$ 贡献为零，符号保留的上界侧为
$$3\,\mathbb{E}_e D(|f_e|)+S\le 2C_1 I\,L,\qquad f_e=\rho\,e\cdot n.$$
除以 $C_1 I=CI$，并对第一项代入上式 FdL 下界 $3\mathbb{E}_e D(|f_e|)\ge D(\rho)[\tfrac34+\tfrac{135}{256}(s/d-\tfrac13)_+^2]$，得 $s+d\bigl[\tfrac34+\tfrac{135}{256}(s/d-\tfrac13)_+^2\bigr]\le 2L$。左边固定 $R=s+d$ 时随 $s$ 增，固定 $s$ 时随 $d$ 增（导数 $\ge\tfrac34-\tfrac89\cdot\tfrac{135}{256}>0$）。

**收口。** 反设 $x>x_0$。Haar 轨道平均：对随机轴 $e$ 令 $a=\rho(1+e\cdot n)/2$、$b=\rho(1-e\cdot n)/2$（$a+b=\rho$，$a-b=f_e=\rho\,e\cdot n$，各质量 $\int a=\int b=1$，因 $\int\rho\,n=0$），恒有 $X=D(a)+D(b)+\tfrac12[S-D(f_e)]$（两边均 $=\tfrac12(D(\rho)+S)$，用 $D(a)+D(b)=\tfrac12(D(\rho)+D(f_e))$）。标量 Lane–Emden 给 $D(a)+D(b)\le C_1\!\int(a^{4/3}+b^{4/3})$，方向平均 $\mathbb{E}_e\!\int(a^{4/3}+b^{4/3})=\tfrac67 I$（因 $a^{4/3}+b^{4/3}=\rho^{4/3}(1-\delta)$、$e\cdot n\sim\mathrm{Uniform}[-1,1]$ 使 $\mathbb{E}_e\,\delta(\sqrt{1-(e\cdot n)^2})=\tfrac17$）、$\mathbb{E}_e D(f_e)=\tfrac13 S$，故 $X\le\tfrac67 CI+\tfrac13 S$，即 $s\ge3(x-\tfrac67)$。由单调性先固定 $R$ 把 $s$ 降到 $s_0=\tfrac{9423}{14000}$（可行因 $d\ge s\ge s_0$），再固定 $s_0$ 把 $R$ 降到 $2x_0$，到达 $d_0=\tfrac{20859}{14000}$。令
$$a_0=\tfrac12\Bigl(s_0+d_0\bigl[\tfrac34+\tfrac{135}{256}(s_0/d_0-\tfrac13)^2\bigr]\Bigr),\qquad b_0=c_0+\frac{2(1-c_0)}{314159/100000},$$
由 $c\le c_0$ 得 $2L\le 2b_0^{2/3}$，而左边 $\ge 2a_0$。精确有理 $a_0^3-b_0^2\approx0.00013251902939>0$，即 $a_0^3>b_0^2$，与 $2a_0\le2L\le2b_0^{2/3}$ 矛盾。整条收口只需 $\pi>3.14159$，不需 $k$ 的四阶下界或 $\pi$ 上界。$\square$

**Bernstein 正性证书（Lean 友好）。** 将 $P=\sum_{i=0}^4 p_iy^i$ 在子区间 $[a,b]$ 作 $y=a+(b-a)t$，幂系数 $r_j=\sum_{i\ge j}p_i\binom{i}{j}a^{i-j}(b-a)^j$，Bernstein 系数 $b_i=\sum_{j=0}^i r_j\binom{i}{j}/\binom{4}{j}$。分 $[0,\tfrac{13}{50}]$、$[\tfrac{13}{50},\tfrac{27}{100}]$、$[\tfrac{27}{100},\tfrac{799}{2000}]$，三组系数全部为正，最小系数（精确分数）依次
$$\tfrac{4501564654541199}{97656250000000000000},\quad \tfrac{136029393502886511}{3125000000000000000000},\quad \tfrac{394863994926939001}{6250000000000000000000},$$
约 $4.610\times10^{-5}$、$4.353\times10^{-5}$、$6.318\times10^{-5}$，均超 $4\times10^{-5}$，故 $P\ge0$ 于 $[0,\tfrac{799}{2000}]$。

## 6. 分离态锐界定理与对偶侧

**Schur PSD 结构。** 记交换核 $P(x,y)=|\gamma(x,y)|^2$（$\gamma$ 为秩二密度矩阵；此 $P$ 与第 10 节投影算子 $\Pi$ 记号不同）。令 $\mu'=\rho\,dx$（总量 2），$p=P/(\rho\rho)$ 实对称、$0\le p\le1$、$\int p(x,y)\,d\mu'=1$ 且 PSD。$q=2p-1$ 亦 PSD 且居中（常量是 $p$ 的本征值 1，垂直空间上 $q=2p$）。有限分区取条件均值得向量 Gram $\lVert n_i\rVert\le1$，维数可高于 3。用 martingale/DDC 逼近交换能（$\rho\rho/|x-y|$ 可积）。精确秩二原问题等价于 rank $\le3$ 且球值点态饱和。对无对角的 a.e. 核须用每点向量范数条件表述，避免借 Lebesgue 对角值约束。

**连续对偶充分条件。** 若存在 $\eta\ge0$、PSD 的 $F$（与 $p$ 的配对非负，$L^2(\mu')$ Hilbert–Schmidt 时由 trace PSD 得），使 $K+F\le\tfrac12(\lambda(x)+\lambda(y))+\eta$（$K=1/(2|x-y|)$），则 $X\le\int\lambda\,d\mu'+\iint\eta\,d\mu'd\mu'$。由 $q=2p-1$ PSD，对偶还可从 $\alpha+\iint[K+F-\overline\lambda]_+/I$ 扣掉 $\tfrac12\iint F/I$（均以 $\rho\,dx$ 加权）。目前尚无压到全密度 $C_1 I$ 的证书 $F$，这是普适常数停在 $\tfrac{2163}{2000}C_1$ 的对偶侧原因。

**分离态定理。** 设 $\rho$ 支在 $E_1,E_2$，各质量 1、直径 $d_1,d_2>0$、距离 $g\ge 2/(1/d_1+1/d_2)$。令 $p_0$ 为分块投影。对任意对称 $0\le p\le1$、行质量 $\le1$，块内 $(1-p)$ 每侧总缺失不小于总跨块 $m$，核下界 $1/d_i$、跨块上界 $1/g$ 给
$$X(p_0)-X(p)\ge\tfrac{m}{2}\bigl(\tfrac1{d_1}+\tfrac1{d_2}-\tfrac2g\bigr)\ge0.$$
故 $p_0$（不交轨道实现）最优，$X(p_0)=D(\rho_1)+D(\rho_2)\le C_1 I$。在上述间距假设下，两平移 Lane–Emden 为可构造的等号见证。可经 $U(2)$ 令轨道互斥的这类态亦满足该锐常数上界 $C_1 I$；但只有当每个非零轨道密度各自饱和其标量 Lane–Emden 界时才取等——任意不交轨道一般并不取等。

**单固定 Gram 项不能在分离极限饱和。** 正的非中心化局域尺度 Fourier–Gauss 谱幅 $\psi(u)=u^m e^{-cu^2}$ 在分离 Lane–Emden 的 $p_0$ 上不归零：每团 $\langle F,\mathbf{1}\otimes\mathbf{1}\rangle=\int\bigl|\int\rho\,a^{-1}\psi(|k|/a)e^{ikx}dx\bigr|^2dk>0$（相对团中心选小非零 $k$ 使 $\cos>0$，振幅处处正）。用 $q$ 的改良项 $\tfrac12\langle F,q_0\rangle>0$，对等形平移团两个 Fourier 特征相差 $e^{ik\cdot\text{shift}}$，差不能在近零 $k$ 几乎处处消失。故分离极限的原界无法靠单个固定非零 Gram 项达到 $C_1$。

**双刺猬跨团交叉消失。** 常圆周方向双刺猬，跨团 $\sum_j D(\rho_1 n_j,\rho_2 n_j)=0$：外偶极势 $V_j\propto(y-c)_j/|y-c|^3$ 按球面一次调和在另一径向团中只取 $\partial_j V_j(c')$，求和即散度为零。实测双刺猬真交换随距离 $L/R=2.4,4,8,32$ 为 $0.7372,0.7069,0.6841,0.6671$，趋于两独立刺猬之和，远低于 $C_1$。

## 7. Aubin–Talenti 密度特例与 $S^3$ 谱

$S^3$ 共形坐标 $\Omega=2/(1+|x|^2)=1+t$，$d\omega=\Omega^3 dx$，弦长 $=\sqrt{\Omega(x)\Omega(y)}\,|x-y|$，$\rho=\pi^{-2}\Omega^3$。经 $h\mapsto\Omega^{-3/2}h$，$B$ 成球面卷积。谱可自足推出：令 $t=X\cdot Y$、$G=(2-2t)^{-1/2}$，对轴向函数 $\Delta_{S^3}G=(1-t^2)G''-3tG'=\tfrac34 G$，奇点通量 $4\pi$ 故 $(-\Delta+\tfrac34)G=4\pi\delta_Y$，球谐本征值 $\ell(\ell+2)$ 给
$$\lambda_\ell\propto\frac{1}{\ell(\ell+2)+\tfrac34}=\frac{1}{(\ell+\tfrac12)(\ell+\tfrac32)},\qquad \frac{\lambda_\ell}{\lambda_0}=\frac{3}{(2\ell+1)(2\ell+3)},\quad \lambda_0=\frac{8}{3\pi^{1/3}}.$$
约束向量变为 $\Omega^{-1/2}$，不能把压缩谱直接设为 $\lambda_1$。保留 Bloch 盒约束：$D(\rho)/I$ 的常量投影系数 $a^2=(\mathbb{E}\sqrt\Omega)^2$，$a=32\sqrt2/(15\pi)$。$S/I$ 的常量投影系数 $\le b^2$，$b=\mathbb{E}|\sqrt\Omega-1|=(56-32\sqrt2)/(15\pi)$（因 $\int n\,d\omega=0$、$|n|=1$）。余谱 $\le\lambda_0/5$，得
$$X/I\le\lambda_0\bigl[\tfrac15+\tfrac25(a^2+b^2)\bigr]<C_1\qquad(\text{数值约 }1.0736940159).$$
一般密度球面 $B$ 仍有非恒权，此结论不能外推到任意密度。独立标量下界 $C_1\ge\sqrt{32/27}\approx1.0886621$ 来自另一密度（普通 Gauss 标量试探 $\sigma=\pi^{-3/2}e^{-r^2}$）的全局标量试探，仅用于给 $C_1$ 的全局下界，不是 Aubin–Talenti 泡的试探值。

## 8. Birman–Schwinger 谱路线、Ky Fan 松弛与其固有间隙

**通用 $B_\rho$ 谱不等式。** 核 $B_\rho(x,y)=\tfrac12\rho^{1/3}(x)\rho^{1/3}(y)/|x-y|=2\pi\rho^{1/3}(-\Delta)^{-1}\rho^{1/3}$（权为 $\rho^{1/3}$）由 HLS 有界、正半定，对 $\rho^{1/3}\in L^3$ 用有界紧支逼近证紧（逼近算子本身 Hilbert–Schmidt，按算子范数收敛于 $B_\rho$）。令 $h_j=\rho^{2/3}n_j$，由 $\sum_j\lVert h_j\rVert_{L^2}^2=I$ 与 $\langle h_j,\rho^{1/3}\rangle=0$ 得**通用谱不等式**
$$X\le\frac{D(\rho)}{2}+\frac{I}{2}\,\nu_{\perp,\rho^{1/3}}(B_\rho),\qquad \nu_{\perp,\rho^{1/3}}(B_\rho)=\max_{\lVert h\rVert_2=1,\ h\perp\rho^{1/3}}\langle h,B_\rho h\rangle.$$
不假设 $\rho^{1/3}\in L^2$ 时，把 Rayleigh 上确界限制在可积零均值子空间 $\{\int|\rho^{1/3}h|<\infty,\ \int\rho^{1/3}h=0\}$；若权不在 $L^2$ 使该约束子空间稠密，可加修正项而不改 $L^2$ 极限，Rayleigh 上确界退化为 $\lVert B_\rho\rVert$。

**谱超界反例。** 球状质量-1 Lane–Emden $\sigma$，$h_0=\sigma^{2/3}$ 的 Rayleigh $=C_1$，但 $B_\sigma h_0\ne C_1 h_0$：Euler–Lagrange $V_\sigma=\tfrac43 C_1\sigma^{1/3}+\lambda$（在 $\sigma>0$），若为本征则 $V_\sigma=2C_1\sigma^{1/3}$，与 $\sigma$ 非常数矛盾。故 $\lambda_{\max}>C_1$，实测单团径向 $\nu_0(B_\rho)\approx1.12794978$。两平移 $\sigma$ 取反对称试探向量，谱远离时 $\liminf\ge(C_1+\lambda_{\max})/2>C_1$。每团取自身刺猬 $n=(x-\text{心})/|x-\text{心}|$，同时使原 A2 任意 $SO(3)$ 轴给 $C_1(6+3\cdot2^{-2/3})/7>C_1$（实测恒 $1.23061547$）。故裸谱与原 A2 的 min 或凸组合都无法证明全局，相同密度换成分离轨道又达等号。精确 box 须写成 centered Gram $n$ 上界，逐分量 $|h_j|\le\rho^{2/3}$ 单独不足。实测双刺猬裸谱下方试探值 $1.0975,1.1025,1.1062,1.1090$（$L/R=2.4,4,8,32$）始终超 $C_1$，保盒后 Aubin–Talenti 由裸谱 $1.19488308$ 降到 $1.0736940159$。

**Ky Fan 松弛（固定秩仍有间隙）。** 换用 $\sqrt\rho$ 权算子 $K_\rho$（核 $K_\rho(x,y)=\sqrt{\rho(x)}\sqrt{\rho(y)}/(2|x-y|)$，与 $B_\rho$ 的 $\rho^{1/3}$ 权不同；$\rho\in L^1\cap L^{4/3}\cap L^{3/2}$ 时 $\sqrt\rho\in L^3$，$K_\rho$ 由 HLS 有界、正半定、紧），可得一条对任意 $\rho$ 严格成立、但固定秩仍留间隙的谱上界。

**秩二交换的 Gram–迹表示。** 取单位 $u=\Phi/\sqrt\rho\in\mathbb C^2$、逐点投影 $p_x=u(x)u(x)^\*$，则 $|\gamma(x,y)|^2=\rho(x)\rho(y)\operatorname{tr}(p_xp_y)$，$X=\tfrac12\iint\rho(x)\rho(y)\operatorname{tr}(p_xp_y)/|x-y|$。定义 $W:\ \mathrm{HS}(\mathbb C^{2\times2})\to L^2(dx)$，$(WM)(x)=\sqrt{\rho(x)}\,\langle u(x),M\,u(x)\rangle=\sqrt{\rho(x)}\operatorname{tr}(Mp_x)$。取 HS 正交 Hermitian 基 $\{E_a\}_{a=1}^4$（Pauli 三矩阵与单位阵各除 $\sqrt2$），$\operatorname{tr}(p_xp_y)=\sum_a\operatorname{tr}(E_ap_x)\operatorname{tr}(E_ap_y)$，故
$$X=\sum_a\langle WE_a,\,K_\rho\,WE_a\rangle=\operatorname{tr}(K_\rho\,Q),\qquad Q=WW^\*.$$

**$W$ 为压缩，$Q$ 的迹与界。** 对任意复矩阵 $M$，普通 Cauchy–Schwarz 给 $|\langle u,Mu\rangle|^2\le\lVert u\rVert^2\lVert Mu\rVert^2=\lVert Mu\rVert^2$，故
$$\langle M,W^\*WM\rangle=\int\rho\,|\operatorname{tr}(Mp_x)|^2\,dx\le\int\rho\,\lVert Mu\rVert^2\,dx=\operatorname{tr}\!\Big(M\Big(\int\rho\,uu^\*\Big)M^\*\Big)=\operatorname{tr}(MM^\*)=\langle M,M\rangle,$$
用 $\int\rho\,uu^\*=\mathrm{Id}$。于是 $W^\*W\le\mathrm{Id}$、$\lVert W\rVert\le1$，$Q=WW^\*$ 满足 $0\le Q\le\mathrm{Id}$。按该 Hermitian 正交基求和 $\operatorname{tr}Q=\sum_a\lVert WE_a\rVert^2=\int\rho\sum_a\operatorname{tr}(E_ap_x)^2\,dx=\int\rho\,\operatorname{tr}(p_x^2)\,dx=\int\rho=2$。

**Ky Fan 定理。** 在约束 $0\le Q\le\mathrm{Id}$、$\operatorname{tr}Q=2$ 下，$\operatorname{tr}(K_\rho Q)$ 的极大为 $K_\rho$ 最大两个本征值之和（Ky Fan 最大原理），故
$$X\le\lambda_1(K_\rho)+\lambda_2(K_\rho).$$
这是对任意 $\rho$ 严格成立的秩二谱上界；代价是 $Q$ 本来的 $\le4$ 维 Gram 结构被松弛成任意 $0\le Q\le\mathrm{Id}$，故秩虽固定仍留间隙。

**间隙的实证。** 单个单位质量 Lane–Emden $\sigma$：试探 $\sqrt\sigma$ 的 Rayleigh 商 $\langle\sqrt\sigma,K_\sigma\sqrt\sigma\rangle/\lVert\sqrt\sigma\rVert^2=D(\sigma)=:D_\sigma$，但 $\sqrt\sigma$ 非本征（Euler–Lagrange 势 $V_\sigma=\tfrac43 C_1\sigma^{1/3}+\lambda$ 非常数），故 $\lambda_1(K_\sigma)>D_\sigma$。两远离平移的 $\sigma$，顶两谱近似解耦，和 $\to2\lambda_1(K_\sigma)>2D_\sigma=C_1 I$（总密度积分 $I=2\!\int\sigma^{4/3}$，故 $2D_\sigma=C_1 I$），即此 Ky Fan 松弛连在分离锐界情形也超过锐界 $C_1 I$。`analyze_n2.py`（440 点径向，最新运行正常完成）算出归一化上界 $(\lambda_1+\lambda_2)/I$：均匀球 $0.97225961$、质量 2 Lane–Emden $1.12912287$、质量 2 Gaussian $1.11262216$、Aubin–Talenti $1.16559741$（均 $>$ 对应真交换，后三者更超 $C_1$）。

**只用本征值丢失逐点长度。** 把谱计数按 CLR 标准对应估计（Frank, J. Spectral Theory, Eq.(1.1)，<https://ems.press/journals/jst/articles/12465>）：对上文 $\rho^{1/3}$ 权的 $B_\rho=2\pi\rho^{1/3}(-\Delta)^{-1}\rho^{1/3}$（而非 $\sqrt\rho$ 权的 $K_\rho$），$N(\lambda;B_\rho)\le L_{0,3}\,(2\pi/\lambda)^{3/2}\!\int\rho$，只约束谱的分布而不含逐点 $\operatorname{tr}(p_xp_y)\le1$ 约束。故 Ky Fan 上界感知不到“同点 spinor 模长为 1”，上面的超界反例在该松弛下恒存在；锐界须回到第 5 节的逐点 Bloch 结构。

## 9. 固定密度 Bloch 不可约化为二值（刺猬与平衡 Ising）

此结果补足 Phase 0 只比 $\operatorname{sgn}z$ 的空缺。均匀单位球 $\rho_0=3/(2\pi)$：压缩 $B$ 顶本征值 $\lambda_1=(2/\pi)\rho_0^{2/3}$，本征空间为 $\ell=1$ 径向首模乘 $e\cdot\hat x$。压缩余谱 $\le\tfrac23\lambda_1$：$\ell=1$ 边界 $j_1'(k)k+2j_1(k)=k j_0(k)$ 取 $k=\pi,2\pi$，$\ell\ge2$ 点态正径向核 $\le\tfrac35$ 倍 $\ell=1$ 核，$\ell=0$ 零质量外势为零、Neumann 首根 $\tan k=k\in(4,3\pi/2)$ 故 $\le\tfrac{\pi^2}{16}\lambda_1<\tfrac23\lambda_1$。任意平衡二值 $u$ 归一化投影顶范数平方 $\le3/4$（球面 $\mathbb{E}|e\cdot\hat x|=1/2$、$\mathbb{E}(e\cdot\hat x)^2=1/3$，径向 Cauchy）。于是二值 $S/I\le\tfrac{11}{12}\lambda_1$，刺猬 $=\tfrac{\pi^2}{10}\lambda_1$。加 $D(\rho)/I=4\pi\rho_0^{2/3}/5=1.5353266$ 后
$$\text{平衡二值上界}=0.9459104244<\text{刺猬}=0.9595791463<\text{任意 Bloch 谱界}\ \tfrac12(D(\rho)/I+\lambda_1)=0.9621147.$$
故固定均匀球内所有平衡二值皆更差，不能普遍把固定密度 Bloch 优化约化为二值。

## 10. FdL 逐球松弛的跨球不相容

**FdL 球表示。** 由 Fefferman–de la Llave，$\dfrac1{|x-y|}=\dfrac1\pi\int_0^\infty\dfrac{dr}{r^5}\,V(r,\ell)$，$\ell=|x-y|$，$V$ 为两半径 $r$、距离 $\ell$ 的球交叠体积：$\ell\le2r$ 时 $V=\tfrac{4\pi}3r^3-\pi\ell r^2+\tfrac\pi{12}\ell^3$，$\ell>2r$ 时 $V=0$。自足验证：从 $\ell/2$ 积至 $\infty$，$\int_{\ell/2}^\infty V/r^5\,dr=\tfrac{8\pi}{3\ell}-\tfrac{2\pi}\ell+\tfrac\pi{3\ell}=\tfrac\pi\ell$。于是秩二交换有球表示
$$X=\frac1{2\pi}\int_0^\infty\frac{dr}{r^5}\int dz\,\operatorname{tr}(A_{r,z}^2),\qquad A_{r,z}=\Pi\,\mathbf 1_{B(z,r)}\,\Pi,$$
$A$ 是压缩（限制到秩二轨道空间，本征值 $\in[0,1]$、迹 $M=\int_B\rho$，$\Pi$ 为到轨道空间的投影，与第 6 节核 $P=|\gamma|^2$ 记号不同）。按 Pauli 分解 $A=\tfrac12\bigl(M\,\mathrm{Id}+(\int_B\rho\,n)\cdot\boldsymbol\sigma\bigr)$，得 $\operatorname{tr}(A^2)=\tfrac12\bigl(M^2+|\int_B\rho\,n|^2\bigr)$——即主证明第 5 节所用的“分球单极矩 $M=\int_B\rho$ 与矢量矩 $\int_B\rho\,n$”关系。

**逐球松弛的超界。** 单球最优 $\operatorname{tr}(A^2)$ 的凸包络 $\Phi(M)=M^2\,(M\le1)$ 或 $1+(M-1)^2$（由上述交叠核积分直接推导）。两不交质量-1 Lane–Emden 轨道，某些球同时截取两团 $a,b\in(0,1)$，$\Phi-\operatorname{tr}(A^2)=2ab$ 或 $2(1-a)(1-b)$，严格正且由本节此构造直接给出（不依赖第 5 节）。故逐球松弛超锐界，其修复才须联合跨球信息（第 5 节正 Fefferman 下界）。实测分离轨道 FdL 的 $\Phi$ 超 $C_1$ 正增量随 $L/R=2.4,4,8,32$ 为 $0.00387,0.00085,0.00011,0.0000017$（浮点诊断），即便远分离也不归零。

## 11. 有限格 circulant 精确闭合

这是 cell-constant kernel search 的有限 restriction，不是原连续全局上界。六个单位半径球正六边形（边 $2.05R$）各质量 $1/3$：真秩二圆周 Bloch $n_i\approx0.67755706$，标量 $0.69559324$，Schur $=0.67755706$（Schur 与真值重合、优于标量）。不规则四球均 $0.79237364$，六球均 $0.67584966$。正六边形可做 circulant 闭合：$q=2p-1$，$q_\ell=\sum_{j=1}^3 a_j\cos(j\pi\ell/3)$，$a_j\ge0$、$\sum a\le1$。径向离球 Newton 给 $K_\ell=1/(2d_\ell)$，Coulomb 得分 $\kappa_1=K_0+K_1-K_2-K_3$、$\kappa_2=K_0-K_1-K_2+K_3$、$\kappa_3=K_0-2K_1+2K_2-K_3$，因 $\kappa_1>\max(\kappa_2,\kappa_3,0)$ 故 $a_1=1$，标量最佳在 $p_0=p_1=1,p_2=p_3=0$。此例中 PSD 有实质贡献。

## 12. 内点变分方程

充分平滑且约束正则（$n$ 非共线时切变分约束上满）下，驻点 $\rho>0$ 满足 $\tfrac12(V_\rho+n\cdot V_f)=\tfrac{4C}{3}\rho^{1/3}+\alpha+\beta\cdot n$ 且 $(\tfrac12 V_f-\beta)\parallel n$，$V_g=|\cdot|^{-1}*g$。这是条件方程，不能假设极值存在，也不能由此推出一般对称性，仅用于局部诊断。

**仿射非球对照（严格）。** 若初态的 $|\gamma(x,y)|^2$ 在同步旋转下不变，取 $T\in SL(3,\mathbb R)$ 把轨道拉回为椭球态 $\varphi_i\circ T^{-1}$。$I$ 不变（$\det T=1$），按 $x-y$ 方向均匀分布得 $X_T=X\,\mathbb{E}_{\omega\in S^2}|T\omega|^{-1}$。由单位球逆像体积 $\mathbb{E}_\omega|T\omega|^{-3}=|\det T|^{-1}=1$ 与 Jensen（$t\mapsto t^{1/3}$ 凹）得 $\mathbb{E}_\omega|T\omega|^{-1}\le(\mathbb{E}_\omega|T\omega|^{-3})^{1/3}=1$，故 $X_T\le X$，$T$ 非正交时严格。例 $T=\operatorname{diag}(a,a,a^{-2})$：$a=0.65,0.8,1,1.25,1.5$ 实测 $X/I=0.82896687,0.92189903,0.95957915,0.92343223,0.85062997$（$a=1$ 即均匀球刺猬）。此结果限于原核同步旋转不变的仿射族，不能推一般重排。

## 13. 实测汇总（analyze_n2.py）

命令 `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B Conjectures/PerdewSunFx/SchurPSD/m3_n2/analyze_n2.py`（由本工作树根目录运行），耗时约 5–11 s，输出 $F_x=1.2689603740$。两个单位 Lane–Emden 自身 $D/I=1.09182757$（真值 $C_1$，约 $10^{-5}$ quadrature 偏差），单团径向顶谱 $B\approx1.12794978$。440 点径向：

| 密度 | 真交换 $-E_x/I$ | 谱 / 指定轴 A2 上界 | 保盒 / 修正上界 |
|---|---:|---:|---:|
| 均匀球（刺猬） | $0.95958159$ | $0.96211723$ | — |
| 单 Lane–Emden（质量 2） | $1.04987559$ | $1.05916393$ | — |
| Gaussian | $1.05331436$ | $1.06092007$ | — |
| Aubin–Talenti | $1.02418851$ | $1.19488308$（裸压缩谱） | $1.0736940159$（保盒） |
| 氢 $1s+2s$ | $1.06143528$ | $1.13317827$（轴 A2），$1.12204245$（谱） | $1.11432896$（保留对角亏量） |

Tool E1 尺度协变算子对偶（144 点）原目标 / 扣常数方向后：LE 分离极限 $1.17118498$ / $1.13879675$，单 LE2 $1.16484862$ / $1.14375332$，均匀球2 $1.08089924$ / $1.05511399$，Gaussian2 $1.15669808$ / $1.13620685$。所有真交换值均低于 $C_1$，各类解析上界在重叠/多尺度态上仍超 $C_1$（氢 $1s+2s$ 轴 A2 达 $1.1332$），这是普适证明停在 $\tfrac{2163}{2000}C_1$ 的数值体现。

## 14. 形式化就绪声明与依赖

第 5 节主定理与第 6–7 节特例为可形式化（formalization-ready）。其有限精确算术核已在本机 Lean 4.34.1 用 `lean --stdin` 独立通过（无持久 Lean 文件）：一次检查 $\pi$ 下界与 18 条精确算术目标（15 个 Bernstein 系数、$k_0$ 立方界、$\tfrac{135}{256}$ 系数、$a_0^3>b_0^2$），输出 `Lean 4.34.1 accepted the π bound and 18 exact arithmetic goals.`；另一次以三段 Bernstein 恒等式配 `ring`/`positivity` 证得整个四次式 $P(y)\ge0$ 于 $[0,\tfrac{799}{2000}]$（并通过严格下界 $P(y)\ge\tfrac{4}{100000}$），输出 `Lean 4.34.1 proved the quartic nonnegative throughout [0, 799/2000].`。整个交换定理的分析/算子部分尚未在 Lean 中实现或编译。所依赖的外部事实：

- 一般可测输入下的 Fubini 与 HLS 有界性。
- Pauli / $SU(2)$ Bloch 参数化与 $S^2$ 积分（$k(z)$ 的 Gauss 表示、第 5 节球面二阶矩 $\tfrac18 v^\top Hv$ 与 $\tfrac{2}{15}\operatorname{tr}(KH)$）。
- 分块证书的条件均值 / martingale 逼近。
- 一组有限的精确有理证据：$c\le\tfrac{1201}{2000}$ 的四次 $P(y)$ 在三子区间的 Bernstein 正性、cube 收口 $a_0^3>b_0^2$、$L\le b_0^{2/3}$ 的 $2/3$ 次幂、$k_0<\kappa$、以及收口左边 $s+d[\tfrac34+\tfrac{135}{256}(s/d-\tfrac13)_+^2]$ 的单调性（固定和 $R=s+d$ 随 $s$ 增、固定 $s$ 随 $d$ 增，导数 $\ge\tfrac34-\tfrac89\cdot\tfrac{135}{256}>0$）。新主线不再依赖旧单球 $k(s/d)$ 的单调性 $k-zk'\ge0$ 与 $1-k+(1+z)k'\ge0$（仅 $k$ 的二次夹逼 $k(z)\le\tfrac2\pi+(1-\tfrac2\pi)z^2$ 仍用于 $L$ 界）。唯一的超越常数输入是 $\pi>3.14159$，Mathlib `Real.pi_gt_d6` 给 $3.141592<\pi$ 即足用（<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Real/Pi/Bounds.html>）。
- $S^3$ 特例额外用球谐本征值 $\ell(\ell+2)$ 与 $\lambda_\ell/\lambda_0=3/((2\ell+1)(2\ell+3))$（第 7 节已自足推出）。

不作以下声称：普适最优性、普适常数小于 $1.092437$、Lean 已编译、已穷尽近作。

## 15. 待办队列与局限

1. 对偶侧缺口：第 6 节连续对偶充分条件尚无压到全密度 $C_1 I$ 的证书 $F$，这是把 $\tfrac{2163}{2000}C_1$ 推向 $C_1$ 的关键缺口。
2. 逐球 / 裸谱不可单独成界：FdL $\Phi$ 与 Birman–Schwinger 裸谱在分离态不归零、在重叠态超界，须联合第 5 节跨球信息或保盒约束。
3. $B$ 谱界仅宜小 $N$：Weyl 律使 $\tfrac1N\sum_{k<N}\nu_k$ 随 $N$ 增长，该路线专供 $N=2$。
4. cube 收口裕量约 $1.3\times10^{-4}$，继续压向 $C_1$ 须换更强工具（保负交叉或算子锥对偶证书），而非调参。

## 16. 文献定位（原文可核）

- Ye Li（2026），*Improvement on the Lieb–Oxford bound*，Phys. Rev. A **114**, 062811（2026-12-10），DOI `10.1103/mqsm-pwgn`（Crossref 元数据已核定卷期页与日期）。首手交换专用包报全秩交换界 $\le1.2097$（五通道有理证书条目 $1.209609507$），文档称原全域复验约 56 CPU·10.5 h，本任务未重跑其全域复验。代码：<https://github.com/pkupkupku123/improvement-lieb-oxford-bound/tree/main/exchange_only>。以 Li $1.2097$ 作近作全秩基线。
- Lewin–Lieb–Seiringer，arXiv:2203.12473，Theorem 4 / Eq.(30) 明载严格 $1.2490$（摘要 $1.25$ 为取整），Eq.(13) Lane–Emden：<https://arxiv.org/pdf/2203.12473>。作历史基线。
- Pálsson（2026-12-08），arXiv:2612.12980，p.5 末段引用 Li 给全秩交换约 $1.21$，其自身 Theorems 1–2 为一般 LO 约 $1.4508$：<https://arxiv.org/pdf/2612.12980>。
- Crisostomo 等，arXiv:2207.05794，§4 Eq.(40) 后把两个空间轨道（两自旋重复、四总电子）列为开放的首个非平凡情形。把当前同自旋秩二 $\gamma$ 复制到两自旋时交换比按 $2^{-1/3}$ 缩放：<https://arxiv.org/pdf/2207.05794>。
- Perdew–Sun，Eqs.(18)–(19) 双电子不极化即每通道秩 1，本任务为同自旋秩 2：<https://arxiv.org/pdf/2206.09974>。
- Lieb–Oxford（1981），§3 的一般二粒子约 $1.234$ 下界、Appendix A 的 Lane–Emden：<https://doi.org/10.1002/qua.560190306>。自足算例：单粒子半径 $r$ 在 $[a,1]$ 均匀、方向均匀，另一点取半径 $1+a-r$、反向，$\rho=1/(2\pi(1-a)r^2)$，$P=1/(1+a)$，$D=4(1-a+a\ln a)/(1-a)^2$，$I=12\pi(1-a^{1/3})/(2\pi(1-a))^{4/3}$，$a=1/8$ 给 $(D-P)/I\approx1.19661$，足证一般两体 LO 不能推出本目标。
- Rosenzweig，arXiv:2608.17155 为一般对称 coupling / 间接能量固定粒子数，不能当作此交换锐界：<https://arxiv.org/pdf/2608.17155>。
- Fefferman–de la Llave：<https://ems.press/journals/rmi/articles/10738>。HLS：<https://annals.math.princeton.edu/1983/119-2/p05>。
- 以上为定位，非穷尽近作。

## 附录：独立核验记录

本报告作者在共享工作树外以临时脚本独立复算（numpy 2.2.6），未向目标目录外落盘：

- 基准常数 $C_{\mathrm{Dirac}}\approx0.9305257363$、$F_1\approx1.1733336792$、$\tfrac{2163}{2000}C_1\approx1.1808002864$、$F_x\approx1.2689603740$。
- $k(z)$ Gauss 表示 $3\mathbb{E}_e|e\cdot n||e\cdot v|=k(n\cdot v)$ 蒙特卡洛吻合，$k(0)=2/\pi$、$k(1)=1$，两条二次夹逼与单调性 $k-zk'\ge0$、$1-k+(1+z)k'\ge0$ 成立。
- 改进 $L$ 界的 $3\mathbb{E}_e|e\cdot v|^2=1$ 确认。球面二阶矩 $\mathbb{E}_e|e\cdot v|e^\top He=\tfrac18 v^\top Hv$、$\mathbb{E}_e(e^\top Ke)(e^\top He)=\tfrac{2}{15}\operatorname{tr}(KH)$ 确认。
- $c\le c_0$ 的四次 $P(y)$ 在 $[0,\tfrac{799}{2000}]$ 最小值约 $4.5\times10^{-5}>0$，三子区间 Bernstein 最小系数 $4.610\times10^{-5}$、$4.353\times10^{-5}$、$6.318\times10^{-5}$ 全正且超 $4\times10^{-5}$。$k_0=\tfrac{20629}{100000}<\kappa$（$2(1-k_0)^3\approx1.0000358>1$），$\delta(r)\ge\kappa r^2$ 成立。
- cube 收口 $s_0=\tfrac{9423}{14000}$、$d_0=\tfrac{20859}{14000}$、$R_0=2x_0=2.163$、$s_0=3(x_0-\tfrac67)$，精确有理 $a_0^3-b_0^2\approx0.00013251902939>0$，用 $\pi>3.14159$。
- $S^3$：$\lambda_0=8/(3\pi^{1/3})\approx1.8207575$、$a^2\approx0.9222479$、$b^2\approx0.0519929$、$X/I\le1.0736940159<C_1$，自足推导给 $\lambda_\ell/\lambda_0=3/((2\ell+1)(2\ell+3))$。单固定普通 Gauss 标量试探 $\sqrt{32/27}\approx1.0886621$。
- 均匀球刺猬 $0.9595791463>$ 平衡二值 $0.9459104244$，任意 Bloch 谱界 $0.9621147$。LO 自足算例 $a=1/8\Rightarrow1.19661$。
- 第 8 节 Ky Fan 上界 $\lambda_1(K_\rho)+\lambda_2(K_\rho)$（440 点径向）：均匀球 $0.97225961$、质量 2 Lane–Emden $1.12912287$、质量 2 Gaussian $1.11262216$、Aubin–Talenti $1.16559741$，均 $>$ 对应真交换。
- 第 12 节体积不变仿射像 $T=\operatorname{diag}(a,a,a^{-2})$：$a=0.65,0.8,1,1.25,1.5\Rightarrow X/I=0.82896687,0.92189903,0.95957915,0.92343223,0.85062997$，均 $\le a=1$ 的 $0.95957915$，符合 $X_T\le X$。
- 本机 Lean 4.34.1（`lean --stdin`，无持久文件）：一次输出 `Lean 4.34.1 accepted the π bound and 18 exact arithmetic goals.`；另一次输出 `Lean 4.34.1 proved the quartic nonnegative throughout [0, 799/2000].`（含严格下界 $P(y)\ge\tfrac4{100000}$）。交换定理分析/算子部分未实现或编译。
- `analyze_n2.py` 最新运行正常完成，耗时 5.547 s。
