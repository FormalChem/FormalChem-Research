# arXiv:2608.27081v2 · Conjecture 3.1 核对记录

| 项 | 核对结果 |
| --- | --- |
| 题名 | Sequential and distributive dual futile cycle: Hopf bifurcation can occur under parameter-rich kinetics but cannot occur under mass action kinetics |
| 作者 | Nicola Vassena |
| 首次提交 | v1，2026-08-27 13:07:36 UTC |
| 本次核对 | v2，2026-09-14 09:28:16 UTC，PDF 28 页 |
| PDF 首页日期 | arXiv 侧标为 2026-09-14。标题下方的日期为 2026-09-15，对应 TeX 中的动态日期命令 `\today`。 |
| 摘要 | 论文用 Routh–Hurwitz 条件和多项式正性证书证明质量作用系统在正稳态排除 Hopf 分岔，并给出参数丰富动力学可以出现 Hopf 的例子。TeX 摘要记录了 AI 对正性证书的贡献。摘要全文见 TeX 第 103–105 行及 PDF 第 1 页。arXiv 摘要页的模型称呼和对模型实例的措辞与 TeX 略有差异。 |

[arXiv 版本记录](https://arxiv.org/abs/2608.27081v2) · [PDF](https://arxiv.org/pdf/2608.27081v2) · [TeX 下载](https://arxiv.org/e-print/2608.27081v2)

以下保留猜想的原始 LaTeX。数学式沿用论文记号，部分公式改用 Markdown 数学排版。相关正文和证明用页码及 TeX 行号定位，便于直接核查原文。

## 猜想原文与量词

PDF 第 8 页、§3、TeX 第 451–453 行的原始 LaTeX 如下。

~~~latex
\begin{conjecture}\label{conjecture}
    Assume $\operatorname{sign}\det G_\mathrm{red}>0$, then $G_\mathrm{red}$ is Hurwitz-stable.
\end{conjecture}
~~~

量词由 §1、§3 和 Lemma 4.3 给定。令

$$
\mathbf p=(a,b_4,b_{10},c,e_1,e_4,f_7,f_{10},u_2,u_3,v_5,v_6,x_8,x_9,y_{11},y_{12})\in\mathbb R_{>0}^{16},
\qquad
\mathcal C_6^+=\{\mathbf p\in\mathbb R_{>0}^{16}\mid \mathfrak c_6(\mathbf p)>0\}.
$$

16 个符号独立取严格正实数。猜想断言 $\mathcal C_6^+$ 上每个 $G_{\mathrm{red}}(\mathbf p)$ 的全部特征值满足 $\operatorname{Re}\lambda<0$。这里 $G_{\mathrm{red}}$ 为 $6\times6$ 矩阵，$\mathfrak c_6=\det G_{\mathrm{red}}$。

## 网络与 Jacobian

§1，PDF 第 2–3 页，TeX 第 110–212 行。物种顺序为 $(A,B,C,E,F,U,V,X,Y)$。$A,B,C$ 为不同磷酸化状态的底物，$E,F$ 为酶，$U,V,X,Y$ 为中间体。质量作用中每个箭头 $j$ 对应独立的 $\kappa_j\in\mathbb R_{>0}$。反应编号见式 (1.1)。

| $j$ | 反应 | 质量作用速率 $r_j$ |
| --- | --- | --- |
| 1 | $A+E\to U$ | $\kappa_1[A][E]$ |
| 2 | $U\to A+E$ | $\kappa_2[U]$ |
| 3 | $U\to B+E$ | $\kappa_3[U]$ |
| 4 | $B+E\to V$ | $\kappa_4[B][E]$ |
| 5 | $V\to B+E$ | $\kappa_5[V]$ |
| 6 | $V\to C+E$ | $\kappa_6[V]$ |
| 7 | $C+F\to X$ | $\kappa_7[C][F]$ |
| 8 | $X\to C+F$ | $\kappa_8[X]$ |
| 9 | $X\to B+F$ | $\kappa_9[X]$ |
| 10 | $B+F\to Y$ | $\kappa_{10}[B][F]$ |
| 11 | $Y\to B+F$ | $\kappa_{11}[Y]$ |
| 12 | $Y\to A+F$ | $\kappa_{12}[Y]$ |

记 $r_{jm}=\partial r_j/\partial[m]$。一般单调动力学下，每个反应速率依赖其反应物浓度，在正正交域上相应偏导严格为正。TeX 第 171–196、786–805 行给出以下对应。

| 符号 | 偏导 | 质量作用表达式 |
| --- | --- | --- |
| $a$ | $r_{1A}$ | $\kappa_1[E]$ |
| $b_4$ | $r_{4B}$ | $\kappa_4[E]$ |
| $b_{10}$ | $r_{10B}$ | $\kappa_{10}[F]$ |
| $c$ | $r_{7C}$ | $\kappa_7[F]$ |
| $e_1$ | $r_{1E}$ | $\kappa_1[A]$ |
| $e_4$ | $r_{4E}$ | $\kappa_4[B]$ |
| $f_7$ | $r_{7F}$ | $\kappa_7[C]$ |
| $f_{10}$ | $r_{10F}$ | $\kappa_{10}[B]$ |
| $u_2$ | $r_{2U}$ | $\kappa_2$ |
| $u_3$ | $r_{3U}$ | $\kappa_3$ |
| $v_5$ | $r_{5V}$ | $\kappa_5$ |
| $v_6$ | $r_{6V}$ | $\kappa_6$ |
| $x_8$ | $r_{8X}$ | $\kappa_8$ |
| $x_9$ | $r_{9X}$ | $\kappa_9$ |
| $y_{11}$ | $r_{11Y}$ | $\kappa_{11}$ |
| $y_{12}$ | $r_{12Y}$ | $\kappa_{12}$ |

全 Jacobian（TeX 第 158–169 行）的行列均按 $(A,B,C,E,F,U,V,X,Y)$ 排序。

$$
G=\begin{pmatrix}
-a & 0 & 0 & -e_1 & 0 & u_2 & 0 & 0 & y_{12}\\
0 & -b_4-b_{10} & 0 & -e_4 & -f_{10} & u_3 & v_5 & x_9 & y_{11}\\
0 & 0 & -c & 0 & -f_7 & 0 & v_6 & x_8 & 0\\
-a & -b_4 & 0 & -e_1-e_4 & 0 & u_2+u_3 & v_5+v_6 & 0 & 0\\
0 & -b_{10} & -c & 0 & -f_7-f_{10} & 0 & 0 & x_8+x_9 & y_{11}+y_{12}\\
a & 0 & 0 & e_1 & 0 & -u_2-u_3 & 0 & 0 & 0\\
0 & b_4 & 0 & e_4 & 0 & 0 & -v_5-v_6 & 0 & 0\\
0 & 0 & c & 0 & f_7 & 0 & 0 & -x_8-x_9 & 0\\
0 & b_{10} & 0 & 0 & f_{10} & 0 & 0 & 0 & -y_{11}-y_{12}
\end{pmatrix}.
$$

§2，PDF 第 4–7 页，TeX 第 234–410 行。三个守恒量为

$$
\mathcal W_1=[E]+[U]+[V],\qquad
\mathcal W_2=[F]+[X]+[Y],\qquad
\mathcal W_3=[A]+[B]+[C]+[U]+[V]+[X]+[Y],\qquad
\mathcal W_1,\mathcal W_2,\mathcal W_3>0.
$$

在给定的正化学计量相容类上，消去 $E,F,B$ 并取 $[Q_1]=[A]+[U]$、$[Q_2]=[C]+[X]$。约化矩阵的行列均按 $(Q_1,Q_2,U,V,Y,X)$ 排序（TeX 第 309–317 行）。

$$
G_{\mathrm{red}}=
 \begin{pmatrix}
 0 & 0 & -u_3 & 0 & y_{12} & 0\\
 0 & 0 & 0 & v_6 & 0 &-x_9\\
 a & 0 & -a-e_1-u_2-u_3 & -e_1 & 0 & 0\\
 -b_4 & -b_4 & -e_4 & -b_4-e_4-v_5-v_6 & -b_4 & 0\\
 -b_{10} & -b_{10} & 0 & -b_{10} & -b_{10}-f_{10}-y_{11}-y_{12} & -f_{10}\\
 0 & c & 0 & 0& -f_7 & -c-f_7-x_8-x_9
 \end{pmatrix}.
$$

按 $2+4$ 分块有 $G_{\mathrm{red}}=\begin{pmatrix}0_2&R\\L&-N\end{pmatrix}$，$N$ 为严格行对角占优的三对角矩阵，且 $\det(\lambda I_9-G)=\lambda^3g_{\mathrm{red}}(\lambda)$。令

$$
D=\operatorname{diag}\!\left(\frac{e_4}{e_1},1,\frac{b_4}{b_{10}},
\frac{b_4f_{10}}{b_{10}f_7}\right),\qquad
\lambda^2\det(D)g_{\mathrm{red}}(\lambda)=\det(\lambda^2 D+\lambda DN-DLR).
$$

这是 §2 的二次特征值问题，$D$ 和 $DN$ 对称正定。网络结构对称性 $\sigma$ 交换 $(A,C),(E,F),(U,X),(V,Y)$，固定 $B$，对应交换反应对 $(1,7),(2,8),(3,9),(4,10),(5,11),(6,12)$。

## 系数与 Routh–Hurwitz 条件

§4，PDF 第 8–12 页，TeX 第 464–712 行。式 (4.1) 及各阶系数的等价主子式公式为

$$
g_{\mathrm{red}}(\lambda)=\det(\lambda I_6-G_{\mathrm{red}})
=\sum_{i=0}^6\mathfrak c_i\lambda^{6-i},\qquad
\mathfrak c_0=1,\qquad
\mathfrak c_i=(-1)^i\!\!\sum_{\substack{I\subseteq\{1,\dots,6\}\\|I|=i}}
\det(G_{\mathrm{red}}[I,I])\quad (1\le i\le6).
$$

各 $\mathfrak c_i$ 是 $\mathbf p$ 的 $i$ 次齐次多重线性多项式。$\mathfrak c_1,\ldots,\mathfrak c_4$ 的展开系数均为正。写 $\mathfrak c_i=P_i-N_i$（$i=5,6$），其中 $P_i=\mathfrak c_i+N_i$。式 (4.3) 给出所有负单项式的绝对值之和。

$$
\begin{aligned}
N_5&=v_6y_{12}(b_4cf_{10}+ab_{10}e_4),\\
N_6&=v_6y_{12}\big((a+e_1+u_2+u_3)b_4cf_{10}
 +(c+f_7+x_8+x_9)ab_{10}e_4+ace_4f_{10}\big).
\end{aligned}
$$

式 (4.4) 用 Hurwitz 矩阵的前导主子式给出各行列式（TeX 第 490–521 行）。

$$
\mathcal H_6=
\begin{pmatrix}
\mathfrak c_1&\mathfrak c_3&\mathfrak c_5&0&0&0\\
\mathfrak c_0&\mathfrak c_2&\mathfrak c_4&\mathfrak c_6&0&0\\
0&\mathfrak c_1&\mathfrak c_3&\mathfrak c_5&0&0\\
0&\mathfrak c_0&\mathfrak c_2&\mathfrak c_4&\mathfrak c_6&0\\
0&0&\mathfrak c_1&\mathfrak c_3&\mathfrak c_5&0\\
0&0&\mathfrak c_0&\mathfrak c_2&\mathfrak c_4&\mathfrak c_6
\end{pmatrix},\qquad
\Delta_i=\det(\mathcal H_6[1{:}i,1{:}i]).
$$

$$
\begin{aligned}
\Delta_1&=\mathfrak c_1,\\
\Delta_2&=\mathfrak c_1\mathfrak c_2-\mathfrak c_0\mathfrak c_3,\\
\Delta_3&=\mathfrak c_3\Delta_2-\mathfrak c_1^2\mathfrak c_4+\mathfrak c_0\mathfrak c_1\mathfrak c_5,\\
\Delta_4&=\mathfrak c_4(\Delta_3-\mathfrak c_0\mathfrak c_1\mathfrak c_5)
-\mathfrak c_5(\mathfrak c_2\Delta_2-2\mathfrak c_0\mathfrak c_1\mathfrak c_4)
-\mathfrak c_0^2\mathfrak c_5^2+\mathfrak c_1\mathfrak c_6\Delta_2,\\
\Delta_5&=\mathfrak c_5\Delta_4-\mathfrak c_6B_1^+,\qquad
B_1^+=\mathfrak c_3\Delta_3-\mathfrak c_1\mathfrak c_5\Delta_2+\mathfrak c_1^3\mathfrak c_6,\\
\Delta_6&=\mathfrak c_6\Delta_5.
\end{aligned}
$$

严格 Hurwitz 稳定等价于 $\Delta_1,\ldots,\Delta_6>0$。存在非零纯虚特征值蕴含 $\Delta_5=0$。Proposition 4.1（式 (4.5)）给出

$$
\Delta_2\Delta_5
=(\mathfrak c_5\Delta_2-\mathfrak c_1^2\mathfrak c_6)\Delta_4-\mathfrak c_6\Delta_3^2.
$$

## 质量作用正稳态的 14 个自由变量

§§5.1–5.2，PDF 第 13–16 页，TeX 第 751–1092 行。Proposition 5.1 给出 $\mathbf p>0$ 可由某个质量作用系统的正稳态实现的充要条件。Remark 5.2 指出，排除 Hopf 只需其必要性。

$$
\frac{u_3}{u_2+u_3}\frac{b_4}{b_{10}}
=\frac{y_{12}}{y_{11}+y_{12}}\frac{e_4}{e_1}
\tag{MA1}
$$

$$
\frac{v_6}{v_5+v_6}\frac{b_4}{b_{10}}
=\frac{x_9}{x_8+x_9}\frac{f_7}{f_{10}}.
\tag{MA2}
$$

令 $\delta_1=e_4/e_1$、$\delta_3=b_4/b_{10}$、$\delta_4=b_4 f_{10}/(b_{10} f_7)$。式 (5.7) 给出自由坐标 $\boldsymbol\mu=(\xi_1,\xi_2,\eta_1,\eta_2,\delta_3,\alpha,\gamma,\epsilon,\tau_1,\tau_2,\theta_1,\theta_2,e_4,b_4)\in\mathbb R_{>0}^{14}$。各坐标及两个从属量为

$$
\begin{aligned}
\xi_1&=u_3/u_2,& \xi_2&=y_{12}/y_{11},&
\eta_1&=x_9/x_8,& \eta_2&=v_6/v_5,\\
\alpha&=\delta_1a,&\gamma&=\delta_4c,&
\epsilon&=\delta_3f_{10},\\
\tau_1&=\delta_1(u_2+u_3),&\tau_2&=\delta_3(y_{11}+y_{12}),&
\theta_1&=v_5+v_6,&\theta_2&=\delta_4(x_8+x_9),\\
\delta_1&=\delta_3\frac{\xi_1(1+\xi_2)}{\xi_2(1+\xi_1)},&
\delta_4&=\frac{\eta_1(1+\eta_2)}{\eta_2(1+\eta_1)}.
\end{aligned}
$$

逆映射保持 $e_4,b_4$，其余分量为

$$
\begin{aligned}
a&=\alpha/\delta_1,&e_1&=e_4/\delta_1,&b_{10}&=b_4/\delta_3,&f_{10}&=\epsilon/\delta_3,\\
c&=\gamma/\delta_4,&f_7&=\epsilon/\delta_4,&u_2&=\tau_1/[\delta_1(1+\xi_1)],&u_3&=\xi_1u_2,\\
y_{11}&=\tau_2/[\delta_3(1+\xi_2)],&y_{12}&=\xi_2 y_{11},&
v_5&=\theta_1/(1+\eta_2),&v_6&=\eta_2v_5,\\
x_8&=\theta_2/[\delta_4(1+\eta_1)],&x_9&=\eta_1 x_8.
\end{aligned}
$$

这是质量作用正稳态 Jacobian 空间的全局解析双射。论文 §5.2 采用比值参数化。

## 已证结果和未决条件

| PDF 页与 TeX 行 | 结论 |
| --- | --- |
| 第 7–8 页，418–456 行，§3 | 一般动力学例子取 $b_{10}=0.01$、$e_4=40000$，其余参数除 $v_6$ 外均为 1。$\mathfrak c_6=(6080453-2079547v_6)/50$，零点约为 $2.92$。在 $v_6\in(5,40000)$ 存在非零纯虚谱，此区间 $\mathfrak c_6<0$。例子用全局 Hopf 理论给出参数丰富动力学的周期解存在性，局部分岔的非退化性及超临界或亚临界类型未定。 |
| 第 10–11 页，589–645 行，Proposition 4.2 | 独立正参数上，$N_6P_5-N_5P_6>0$、$\mathfrak c_0,\ldots,\mathfrak c_4>0$、$\Delta_1,\Delta_2,\Delta_3>0$。$\mathfrak c_6>0$ 蕴含 $\mathfrak c_5>0$。$\Delta_4>0$ 蕴含 $B_1^+>0$，并且下式的 $B_2^+>0$。 |
| 第 11–12 页，652–669 行，Lemma 4.3 | $\mathcal C_6^+$ 道路连通。证明用 $\mathfrak c_6$ 关于 $v_6$ 仿射，且令 $v_6=0$ 后所有负项消失。该边界值用于构造路径，路径本身保持严格正参数。 |
| 第 12 页，673–712 行，Lemma 4.4、Corollary 4.5 | $\mathfrak c_6>0$、$\Delta_4>0$、$\mathcal T\ge0$ 蕴含 $\Delta_5>0$。若 $\mathcal T\ge0$ 在整个 $\mathcal C_6^+$ 成立，则道路连通性和式 (4.5) 可推出猜想。论文未证明这个全域条件。在 $\mathcal C_6^+$，Routh–Hurwitz 判据尚需一般性论证 $\Delta_4,\Delta_5>0$，此时 $\Delta_6>0$ 随之成立。 |
| 第 16–19 页，1094–1347 行，Lemma 5.3、Proposition 5.4、Remark 5.5 | 在质量作用坐标中，$\widetilde{\mathcal T}^*=\delta_3^{12}\xi_1^5\eta_1^5(1+\xi_2)^9(1+\eta_2)^9\widetilde{\mathcal T}$ 是多项式。精确代数证书证明 $\widetilde{\mathcal T}^*>0$，因此 $\mathcal T>0$。Remark 5.5 说明归一化 $\delta_2=1$ 导致对称证书的两个乘因子形式不同。 |
| 第 19–21 页，1352–1430 行，Proposition 5.6、Lemma 5.7、Theorem 5.8 | 在 MA1、MA2 下，$\Delta_4>0$。若存在非零纯虚特征值，则 $\mathfrak c_6>0$，因为令 $\Omega=\omega^2>0$ 可得 $0=\Delta_3\Delta_4\Omega-\mathfrak c_6\Delta_3^2$。Lemma 4.4 随后给出 $\Delta_5>0$，与非零纯虚谱矛盾。由此排除质量作用系统正稳态的 Hopf 分岔。 |

$$
\begin{aligned}
B_2^+&=P_5\big(\mathfrak c_2\Delta_2-2\mathfrak c_0\mathfrak c_1\mathfrak c_4
+\mathfrak c_0^2(P_5+\mathfrak c_5)\big)-\mathfrak c_1P_6(\mathfrak c_1\mathfrak c_2-2\mathfrak c_0\mathfrak c_3),\\
\mathcal T&=P_5\Delta_4-P_6B_1^+-N_5B_2^+,\\
P_6\Delta_5&=(N_6P_5-N_5P_6)\Delta_4+\mathfrak c_6(P_5\Delta_4-P_6B_1^+).
\end{aligned}
$$

在质量作用正稳态子域，合并 Proposition 4.2、Proposition 5.4、Proposition 5.6 与 Lemma 4.4，可推得 $\mathfrak c_6>0$ 时 $\Delta_1,\ldots,\Delta_6>0$，故 $G_{\mathrm{red}}$ Hurwitz 稳定。

第 23–24 页 §7（TeX 第 1532–1556 行）记录了将一般动力学例子改为质量作用例子的尝试、初次排除质量作用 Hopf 的尝试，以及从 $\mathfrak c_6>0$ 出发尝试证明 Conjecture 3.1 的过程。第 24 页提到早期证书使用 Bernstein 多项式和四个参数区间，论文采用 §5.2 的全局比值坐标。跨第 24–25 页的 §8（TeX 第 1559–1579 行）再次确认猜想仍开放，并指出特征多项式的全部系数为正仍不足以排除 Hopf。作者把实际用于代数验证的 MATLAB 文件放在 [随文代码仓](https://github.com/nvassena/dualfutile_hopfnohopf)，入口见 §6、TeX 第 1434–1530 行。

同目录 [Python 模块](vassena_model.py) 可计算 $G$、$G_{\mathrm{red}}$、$\mathfrak c_0,\ldots,\mathfrak c_6$、$\mathcal H_6$、$\Delta_1,\ldots,\Delta_6$ 和 $\mathcal T$，并实现式 (5.7) 的逆映射。这里的点值计算与论文的全域正性证书有不同的验证范围。
