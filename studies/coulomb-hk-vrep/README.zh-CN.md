# 三维库仑系统的定量 Hohenberg–Kohn 反演：响应本质谱与纯态 $v$-可表示性理论

> 一句话结论：把单体外势到相互作用基态密度的映射提升到保留两个空间导数的 Sobolev 密度空间后，三维库仑系统（及其 Kohn–Sham 正则化）的线性化响应呈现“乘法算子 $2\rho$ 加紧扰动”的结构；据此既可得到带尖锐常数的局部与全空间定量 Hohenberg–Kohn 稳定性，也能在环面与开空间上给出全部 $(N,q,\lambda)$ 情形的纯态/集合 $v$-可表示性分类。

**英文原题：** Quantitative Hohenberg–Kohn inversion for three-dimensional Coulomb systems: an essential-spectrum theory of pure-state $v$-representability
**论文：** [main.pdf](paper/main.pdf)（59 页）
**对应 Lean 目录：** [`lean/FormalChemResearch/CoulombHKVRep/`](../../lean/FormalChemResearch/CoulombHKVRep/)（Lean 4.36.0 · Mathlib v4.36.0 · `chemlib@v0.29.0` · `FormalChem@v0.6.3`）

## 一、问题背景与“墙”

Hohenberg–Kohn 定理断言基态密度唯一决定外势，但其原始含义只是“单射”，并不保证由密度反演势函数是稳定的。Levy–Lieb 的凸分析与受约束搜索给出了变分框架，而 Englisch–Englisch、Chayes–Chayes–Ruskai、Lammert 与 Garrigue 等人的工作表明：在通常的 $L^1\cap L^3$ 或 Lieb 密度集合中，反演可以病态到不连续，纯态 $v$-可表示性也会因基态简并和密度零点而失效。长期以来有两道障碍：第一，线性化响应在开空间 $\mathbb R^3$ 中缺少密度下界，未加权算子不再有正下界，容易把“紧性估计”误当成“稳定性”；第二，环面上的局部分析难以升级为全局结论，因为缺少统一的外势先验界，也缺少对简并基态中纯态与系综差异的精确代数刻画。本文正是针对这两道障碍，建立一套以响应本质谱为中心的定量反演理论。

## 二、核心结果概览

在环面 $\mathbb T^3$ 上，以 $A_{v_0}^\lambda=(-\tfrac12\Delta)(-\chi_{v_0}^\lambda)$ 表示动能标度后的线性化响应。对任意简单且严格正的基态，有
$$A_{v_0}^\lambda = M_{2\rho_{v_0}} + K_{v_0}^\lambda, \qquad K_{v_0}^\lambda \text{ 紧}, \qquad \sigma_{\mathrm{ess}}(S_{v_0}^\lambda) = \bigl[2\min_{\mathbb T^3}\rho_{v_0},\,2\max_{\mathbb T^3}\rho_{v_0}\bigr].$$
结合 Garrigue 的强唯一延拓（UCP）排除零模和 Fredholm 指标 $0$，局部逆映射成为实解析双 Lipschitz 微分同胚，并给出尖锐局部常数；同时 $v_{\mathrm{xc}}[\rho]$ 在相互作用的非简并基态与非相互作用 Kohn–Sham 基态重合处实解析。全局上，对 $p\in(2,3)$、所有 $N\ge1$、$q\in\{1,2\}$、$\lambda\ge0$（含奇异库仑作用 $w=G_{\mathbb T^3}$ 及 $L^3$ 下有界作用），通过调和映射 Bochner–Hardy 估计（$\lambda=0$）与带对数热截断的纤维算子平方恒等式（$\lambda\ge0$）得到统一先验界；于是热力学 Gibbs 映射 $D_\beta:L^p_0(\mathbb T^3)\to\mathcal W_+$ 是全局实解析微分同胚，$\beta\to\infty$ 时 $v_\beta\to v_*$ 且 $\mathcal V_{\mathrm{ens}}^+(\lambda)=\mathcal W_+$ 对一切 $(N,q,\lambda)$ 成立。零温简并情形则由精确的秩判别刻画：在孤立自旋多重态 $\mathcal L_S\otimes V_S$ 中，单位纯态的实对称空间密度矩阵满足 $\operatorname{rank}C_\Psi\le 2(2S+1)$；当空间维数 $d>r:=2(2S+1)$ 且无迹空间压缩 $S_\lambda$ 满射时，各向同性密度到纯态密度集合的 Frobenius 距离恰为 $\sqrt{(d-r)/(rd)}$，从而在环面上给出非空的 $W^{2,p}$ 开集严格只能由系综表示。六重简并壳层（定理 8C）与六腔（六势阱）Schur 补壳层构造（引理 8D.A），以及六位点八面体扩展 Hubbard 模型的二阶分裂 $\frac{(U-V_2)^2}{54t}$ 把这些抽象条件落实到具体体系。由此对环面分类：$\lambda=0$ 时 $q=1$（$N\ge3$）与 $q=2$ 奇数 $N\ge3$ 存在严格系综开集，而 $q=2$ 偶数 $N\ge2$ 可经相干配对行列式纯化；对每个 $\lambda>0$，所有 $q=1$、$q=2$ 奇数 $N$ 以及 $q=2$ 偶数 $N\ge4$ 均有严格系综开集（表现为相互作用对 Slater–Condon 纯化的破坏）。

在开空间 $\mathbb R^3$ 上，$\inf\rho=0$ 破坏了未加权响应的下有界性；改用 Bakry–Émery 加权 Dirichlet 型 $\mathcal E_{\rho_0}$ 后，加权响应恢复为 $\mathcal S_{v_0}^{\lambda,\rho_0}=2I+\mathcal K$、$\sigma_{\mathrm{ess}}=\{2\}$、$\lambda_{\min}>0$。论文无条件证明加权 Poincaré 间隙 (H1)；构造反射对称四电子闭壳节点面反例，说明 (H2) 以指数速度失败；用可闭 Friedrichs 下型与 $H^{-1}$ 切片在没有 (H2) 时仍得 $\inf\sigma_{\mathrm{ess}}\ge2$；并在 Kohn–Sham 单行列式分子、相互作用双电子自旋单态以及大 $Z/\lambda$ 球对称 $N\ge3$ 原子中核验 (H3)（一般 $N\ge3$ 情形归结为尾部指数条件 $\alpha_{\mathrm{low}}<\min(\tfrac32\alpha_1,2\alpha_2)$）。绕开 (H2)、(H3) 与 $\alpha_{\mathrm{low}}$，论文仍证明全空间定量稳定性，包括 $X_{12}$ 商 Hilbert 范数的双 Lipschitz 界、固定简单基态下 $X_\Psi\xrightarrow{\sim}X_\Psi^*$ 的线性响应同构，以及参考加权 $H^{-1}$ 界
$$\left\|\omega\left(w-\int_{\mathbb R^3} a w\right)\right\|_{H^{-1}(\mathbb R^3)} \le C_2\sqrt{M_1 D_{\mathrm{HK}}(v_1,v_2)},\qquad D_{\mathrm{HK}}(v_1,v_2)=-\int_{\mathbb R^3}(v_1-v_2)(\rho_1-\rho_2)\,dx.$$
对 $w(x)=|x|^{-1}$ 的物理库仑情形，定理 9A–9C 用 Zhislin 罚项 $W_{\alpha,\eta}=-\eta(1+|x|^2)^{-\alpha/2}$（$\alpha\in(0,1)$）保证精确质量与严格束缚，用分布型系综 Levy–Perdew–Sahni 不等式得到慢尾与负曲率障碍，并构造 $3N$ 维 sub-quadratic Carleman 指标 $b_p=\frac{8p-12}{7p-12}\in[\tfrac43,2)$（任意固定 Gaussian 密度在一切 $v\in L^p+L^\infty$、$2<p\le3$ 下均被排除），从而给出全部 $(N,q,\lambda)$ 的纯态/系综束缚态分类与 $C_c^\infty(\mathbb R^3)$ 见证，严格 Levy–Lieb 间隙为 $F_{\mathrm{pure}}(\rho_0)-F_{\mathrm{ens}}(\rho_0)\ge\frac{g\delta_0^2}{4N^2}$。最后的无条件部分给出奇异库仑势的幂律次水平集估计 $\le C_{\mathrm{Carl}}\varepsilon^{\alpha_*}$、任意 $N$ 的单位球指数下界与球壳下界、$N=1$ 与闭壳自旋单态 $N=2$ 的全局非 Moreau–Yosida 双射与 Coulomb 尾部走廊，以及任意 Zhislin 束缚多中心背景上的区域极限刻画；$N=1$ 在单位球上的 Dirichlet-to-Neumann 阈值满足 $-\frac12<\inf\sigma(H_{\mathrm{ext}}^D)\le-\frac{177}{992}<-\frac18$，并排除整个正分支上的氢原子 $2s$ 态。

| 场景 | 核心结论 | 精确常数 / 判据 | 对应定理 |
|---|---|---|---|
| 环面局部与紧层 | 紧扰动分解、实解析双 Lipschitz 逆与紧层全局反演 | $A=M_{2\rho}+K$，$\sigma_{\mathrm{ess}}=[2\min\rho,2\max\rho]$ | 定理 1–3 |
| 环面全局 | Gibbs 映射全局微分同胚、系综满射 | $\mathcal V_{\mathrm{ens}}^+(\lambda)=\mathcal W_+$，$\operatorname{rank}C_\Psi\le2(2S+1)$，距离 $\sqrt{(d-r)/(rd)}$ | 定理 8A–8D、引理 8D.A–8D.B |
| 开空间加权 | 加权谱塌缩到 $\{2\}$ | $\mathcal S=2I+\mathcal K$；条件 $\alpha_{\mathrm{low}}<\min(\frac32\alpha_1,2\alpha_2)$ | 定理 4A–4F、5A–5D |
| 开空间全空间稳定 | 无需 (H2)/(H3)/$\alpha_{\mathrm{low}}$ 的定量界 | $X_{12}$、$X_\Psi$ 与 $\omega$-加权 $H^{-1}$ 界 (4E.2)–(4E.4) | 定理 4E |
| 开空间全局 | 障碍、Carleman 排除与纯态/系综分类 | $b_p=\frac{8p-12}{7p-12}$；间隙 $\frac{g\delta_0^2}{4N^2}$ | 定理 6A–6D、9A–9C |
| 无条件与非 Moreau–Yosida | 次水平集、单位球/球壳下界、区域 DtN | $-\frac{177}{992}<-\frac18$；$\frac{31}{320}$ 纤维余量 | 定理 10A–11B、推论 10A |


## 三、证明架构：四个关键想法

1. **把响应写成“局部质量乘子 + 紧扰动”。** 线性化密度算子经动能缩放后是 $M_{2\rho}$ 加上由动能、交换与关联产生的紧算子。直觉是：一阶势扰动对密度的局部作用由 $2\rho$ 主导，长程关联只造成紧修正；Weyl 本质谱定理于是直接读出 $[2\min\rho,2\max\rho]$。UCP 再把核限制为常数，Fredholm 指标 $0$ 把“单射”升级为“同构”，得到尖锐局部常数的解析逆。
2. **全局化靠先验界与热截断，而不是靠逐点反演。** 环面上对 $\lambda=0$ 使用球面调和映射的 Bochner–Hardy 估计；对 $\lambda\ge0$ 使用条件态纤维算子的平方恒等式，并以 $\log\beta$ 热截断处理紧性。它们把 $\|v\|_{L^p_0}$ 与平均 $H^2$ 范数控制在 $\|\rho\|_{W^{2,p}}$ 与 $(\min\rho)^{-1}$ 之下，于是局部微分同胚提升为全局的 $D_\beta$ 微分同胚；令 $\beta\to\infty$ 即得零温系综表示。
3. **纯态与系综的差别是简并子空间上的有限维秩问题。** 在孤立多重态 $\mathcal L_S\otimes V_S$ 中，纯态密度的实对称空间压缩满足 $\operatorname{rank}C_\Psi\le2(2S+1)$，反之秩不超过该界的正定矩阵都可由纯态实现；超过该界时各向同性矩阵到纯态集合有正距离。无迹压缩 $S_\lambda$ 的满射性使这一有限维图像在解析框架内稳定，从而由横截 Jacobian、六重简并壳层与六腔 Schur 补壳层给出严格系综开集。
4. **开空间要靠加权型、尾部控制与次水平集估计补回失去的密度下界。** $\inf\rho=0$ 使未加权算子的本质谱触及 $0$，加权 Dirichlet 型把谱隙重新钉在 $2$；但节点面令 (H2) 指数失败，因此必须用 Friedrichs 下型与 $H^{-1}$ 切片绕开 (H2)。对全局 $v$-可表示性，Zhislin 罚项阻止质量逃逸，LPS 分布不等式与 $3N$ 维 Carleman 估计控制尾部与零点，Almgren 单调性、余面积–Remez 打包与极坐标 Carleman 进一步给出次水平集和边界区域的无条件结论。

直觉上，整篇证明像一条从“线性化谱”到“非线性全局分类”的链：先在局部把响应算子的本质谱钉住，再用先验界把局部逆拼接成全局映射，最后用有限维秩与尾部障碍把纯态/系综的分界精确化。

```mermaid
flowchart TD
    A["Hohenberg–Kohn 反演：密度 ρ ↦ 势 v"] --> B["线性化响应 A_{v_0} = (-1/2 Δ)(-χ_{v_0})"]
    B --> C["紧扰动分解 A_{v_0} = M_{2ρ} + K"]
    C --> D["Weyl 定理：σ_ess = [2 min ρ, 2 max ρ]"]
    D --> E["UCP 排除零模 + Fredholm 指标 0"]
    E --> F["局部解析双 Lipschitz 逆"]
    A --> G["全局化难题"]
    G --> H["环面 T³：Bochner–Hardy / 纤维平方恒等式"]
    H --> I["Gibbs 映射 D_β 全局微分同胚；V_ens = W_+"]
    I --> J["纯态判据 rank C_Ψ ≤ 2(2S+1)；六重/六腔壳层实现"]
    G --> K["开空间 R³：inf ρ = 0 导致失稳"]
    K --> L["Bakry–Émery 加权型：2I + K，σ_ess = {2}"]
    L --> M["(H1) 无条件；(H2) 节点面反例；(H3) 条件核验"]
    M --> N["无条件全空间稳定界与开空间 v-可表示性分类"]
```

## 四、Lean 4 形式化与信任边界

v4 根库 [`lean/FormalChemResearch/CoulombHKVRep/`](../../lean/FormalChemResearch/CoulombHKVRep/) 含 17 个模块（`Model/{FiniteHK,Gauge,ContinuumScaling}.lean`、`Certificate/{PShell,Star}.lean`、`Reduction/Response.lean`、`Analysis/{Fredholm,Bregman,SpectralBand,GlobalOpen,Interacting,PureEnsemble,OpenSpace,Carleman,OpenVRep}.lean`、`Main.lean`、`Audit.lean`），共 4,928 行、239 条定理与引理声明（含 46 条 `private` 辅助声明，其中 193 条公开）；`Audit.lean` 对 233 条声明执行 `#print axioms`，其中 6 条不依赖任何公理、227 条仅依赖标准公理（命题外延、选择公理与商公理），不含编译求值或 `unsafe` 代码。使用 Lean 4.36.0 编译，上游为 Mathlib v4.36.0、`chemlib@v0.29.0` 与 `FormalChem@v0.6.3`。第 13 节的 Lean 审计表逐条给出各模块定理名与论文出处。内核验证的内容包括：抽象 Banach/Hilbert 空间 Fredholm 可逆、Weyl 序列、Peetre 下界、Bregman 恒等式、Carleman 优化与近端估计、Sobolev/Agmon/Bochner–Hardy 指数与吸收余量、有限复数/有理数/矩阵谱证书（七模星模型 $2/125$ 与 $2/5$、$A_{\mathrm{oct}}$、$L_{K_6}$、秩约束 Frobenius 距离 $\sqrt{(d-r)/(rd)}$ 及其取值 $1/6,1/20,1/12$、$(U-V_2)^2/(54t)$、纯 Hubbard 值 $-47/864$ 与 $-31/864$、纤维余量 $31/320$），以及用于 DtN 阈值的精确瑕积分（$496/81,37/54,-16/9$ 与 $-\frac{177}{992}<-\frac18$）。

论文第 13 节对信任边界给出明确限制：上述 17 个模块不直接证明连续 PDE 部分，包括自伴性与紧预解、混合范数 Sobolev 嵌入、响应余项的紧性、椭圆正则提升、加权 $H^{-1}$ 界的连续版本、Brown 桥 Feynman–Kac 正性与 Gibbs 微分同胚、六壳层/$K_6$/八面体连续极限、Slater–Condon 规则、热核平移紧性、临界 $p=3/2$ 的 HVZ 夹逼、分布型 LPS 过渡、$3N$ 维 Carleman 与 Froese–Herbst 估计、有限势垒的预解收敛、多体切除 Rellich 恒等式、Morrey–Nirenberg 归纳、极坐标 Carleman 分部积分、Riesz 簇收敛、外区域 Poisson 正则性以及多体唯一延拓原理；这些只在论文中解析证明，并作为抽象 Lean 引擎的假设输入。论文第 13 节把相应连续 PDE 输入列为未形式化（仅正文解析证明），而更高层定理（如 4E(2)–(3)、4F、8C–8D、9A–11B）仍属于后续形式化路线，不能把现有 233 条审计声明误读为对整篇论文的完全机器证明。

## 五、意义、开放问题与快速阅读指南

这套理论的直接意义在于把密度泛函理论中长期分开的三个问题统一在一个算子结构下：第一，定量稳定性（响应本质谱与尖锐 Lipschitz 常数）来自 $M_{2\rho}+K$ 的谱理论，而不依赖变分二阶可微性；第二，全局 $v$-可表示性被分解为热力学先验界与有限维简并代数，给出了环面与开空间上完整的纯态/系综分类；第三，无条件结果把此前需要 (H2)、(H3) 或尾部假设的稳定性结论，与奇异库仑势的次水平集、DtN 边界刻画和 Coulomb 尾部走廊结合起来。需要保留的边界是：结论主要在严格正 Sobolev 锥 $\mathcal W_+$（或加权指数走廊、区域子集）上成立，并未覆盖仅满足 $\sqrt\rho\in H^1$ 的一般 Lieb 集合 $\mathcal I_N$ 中的密度零点与临界 $p=3/2$ 情形；对一般非球对称的 $N\ge3$ 相互作用库仑体系，(H3) 的无条件核验仍有限制（尽管定理 4E 的全空间稳定性不依赖它）；外势正则部分仅为 Lipschitz（$v_{\mathrm{reg}}\in W^{1,\infty}$）的情形目前只在第 11 节定理 10A 后的注记中处理；形式化层面则有上述连续 PDE 与高阶层定理的缺口。

快速阅读可按以下路线：第 1–2 节给出反演问题、函数空间与多体哈密顿量；第 3–6 节（引理 1.1–1.3、定理 1–3）建立环面局部分析与紧扰动分解；第 7 节（定理 4A–4F、5A–5D）集中处理开空间 $\mathbb R^3$ 的加权谱、(H1)–(H3)、(H2) 反例与全空间定量界；第 8 节（定理 6A–6D）证明 Bregman–Carleman–Moreau–Yosida 的全局估计；第 9 节（定理 7A–7C、8A–8D 与引理 8D.A–8D.B）给出环面全局 $v$-可表示性与纯态/系综分类；第 10 节（定理 9A–9C）给开空间全局分类与 Levy–Lieb 间隙；第 11 节（定理 10A–10B、推论 10A、定理 11A–11B）收束无条件次水平集、单位球/球壳下界、非 Moreau–Yosida 走廊、区域 DtN 与边界刻画；第 12 节给出全部数值验证图与表；第 13 节列出 Lean 模块与信任边界。关键文件包括 [`main.tex`](paper/main.tex)、[`main.pdf`](paper/main.pdf)、`figures/fig1`–`fig9`，以及 Lean 目录 `lean/FormalChemResearch/CoulombHKVRep/` 中的 17 个模块（入口 `Main.lean`，审计 `Audit.lean`）；推导文档位于 `studies/coulomb-hk-vrep/evidence/docs/DERIVATION.md` 与 `studies/coulomb-hk-vrep/evidence/docs/FORMALCHEM_PDE_HANDOFF_SPEC.md`，数值脚本和日志位于 `studies/coulomb-hk-vrep/evidence/scripts/` 与 `studies/coulomb-hk-vrep/evidence/logs/`。
