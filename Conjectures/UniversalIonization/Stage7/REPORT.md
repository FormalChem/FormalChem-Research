# 轻原子电离阈值形式化项目总报告（含精确值 $N_c(2)=2$、$N_c(3)=4$，显式电荷表 $1\le Z\le118$ 与无条件渐近中性 $N_c(Z)\le Z+180Z^{8/9}$）

- **工作目录**：`Conjectures/UniversalIonization/Stage7/`
- **工具链与审计基准**：Lean `4.34.1` + Mathlib `d13f23b7`（`-DwarningAsError=true`，零 `sorry` / `admit` / `axiom` / `native_decide` / `ofReduceBool`；全部新增 `Unconditional/` 模块独立源码扫描零 `unsafe` / `opaque` / `partial`）。经 [audit_all_w4.py](scripts/audit_all_w4.py) 按全环境 `collectAxioms` 扫描全部 **485** 个编译主模块并记录于 [audit_w4_full.log](audit_w4_full.log)：`sources=488`（总计 **224,574** 行源码）、`main_oleans=485/485`（**223,601** 行，另含 3 个独立遗留 `Li5Fast` 原型文件不参与主构建）、`forbidden_tokens=0`、`source_skews=0`、`local_edges=860`、`dep_skews=0`、`nonstandard=0`；全部 **42,637** 条声明（唯一 **42,593**）与 **7,620** 条公开定理（唯一 **7,576**）的传递公理足迹 $\subseteq [\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}]$。对覆盖全部 8 条轨道的 **52 个主定理**以 `scripts/verify_axioms.sh` 核验 `thmInfo`、定义模块与 `#print axioms`。该 52 项集合包含全部**新增无条件物理主定理**（$N_c(2)=2$、$N_c(3)=4$、$N_c(Z)\le Z+180Z^{8/9}$、$s=4.45$ 四通道与均匀球 Virial、$1\le Z\le118$ 显式表、B–Ne、$O(Z^{7/3})$ 稳定性等），同时为完整性与回归追踪保留 **7** 条早期条件定理：`HPSAtomInputS445` 类型接口 1 条（`fermion_ionization_s445_Z1_of_beta3D`）、`HeliumSharpSpectralModel` 路线 1 条（`helium_exact_Nc_eq_two`）、`HeliumSpectralModel` 1 条（`he_ionization_bound_le_three`）、`AtomicSpectralModelZ` 2 条（`fluorine_exterior_lower`、`fluorine_ionization_bound_le_12`）、`LithiumSpectralModel` 2 条（`lithium_ionization_bound_le_four_pure_kernel` 与显式带 `hTree` 的 `lithium_ionization_bound_le_four_of_tree_check`）；该集合**不含** `explicit_sublinear_log_bound`/`explicit_sublinear_power_bound`、`HPSAtomInputS4`/`HPSAtomInputS43` 伴生界、`lithium_nonbinding_five_of_tree_check` 与通用有限表定理 `real_ionization_bound_finite_table`。**所有新增无条件主定理均不使用任何外部谱、筛选或树接口**；并由 `audit_all_w4.py` 编译 **36 条显式 `example` 类型断言**对指定主定理提供逐字签名锁定（另有 5 条显式 `#check` 打印壁垒与非幂次约化声明类型）。**全库 485 个编译主模块的所有活跃证明路径零外部检查器依赖**（仅原样保留的两条遗留条件定理 `lithium_nonbinding_five_of_tree_check` 与 `lithium_ionization_bound_le_four_of_tree_check` 仍显式保留参数 `hTree`，且不被任何主定理引用）。
- **论文与图表交付物**：[main.tex](paper/main.tex)、[references.bib](paper/references.bib)、[main.pdf](paper/main.pdf)（**72 页，793,601 字节**；Tectonic 编译：LaTeX 错误 $0$、Overfull `\hbox` $0$、Overfull `\vbox` $0$、LaTeX 警告 $0$、宏包警告 $0$、未定义引用与文献 $0$、`??` $0$；日志另有 190 条由长等宽 Lean 标识符换行产生的 `Underfull \hbox` 排版提示（仅排版松紧提示，非错误））以及经 [generate_figures.py](scripts/generate_figures.py) 重新生成的全部 **7** 幅矢量插图（`paper/figures/`，每幅同时输出 `.pdf` 与 300 DPI `.png`）。

---

## 1. 核心成果总览

### 1.1 真实三维连续多体库仑算子上的纯内核无条件结果（`RealHamiltonian` 136 模块 + `Unconditional` 247 个无条件实算子模块 = 383 模块）

全部定理直接陈述在连续三维、自旋 $\tfrac12$、反对称多体库仑算子 `RealHamiltonian.H Z N`（Hartree 单位，底态能量 `E Z N`）上，零抽象谱接口、零外部检查器。基础层对**每个整数 $Z\ge1$** 成立：自伴性 `H_selfAdjoint`、HVZ 单调性 `real_hvz_mono`、严格束缚基态可达 `strict_binding_ground_state`、Lieb 界 $N\ge2Z+1$（含无阈值本征态）`real_lieb_bound`、氢原子精确能 $E(Z,1)=-Z^2/2$ `real_hydrogenic_energy_eq`，以及 $O(Z^{7/3})$ 稳定性与基态动能界

$$-\frac{11449}{10000}Z^2\bigl(\min(N,2Z)\bigr)^{1/3}\ \le\ E(Z,N),\qquad T=-E(Z,N)\ \le\ \frac{11449}{10000}Z^2\bigl(\min(N,2Z)\bigr)^{1/3}$$

（`real_atomic_stability_Z73`、`real_ground_kinetic_Z73`）。该证明用到的基值 $E(Z,0)=0$ 是定义性事实，不另有具名定理：直接由 `energy Z 0 = 0` 与 `spectralEnergy_eq_energy` 得到。

### 1.2 两个精确值在核内无条件证毕

| 结论 | Lean 主定理 | 关键机制 | 精确余量 |
|---|---|---|---|
| $N_c(2)=2$ | `real_he_exact_Nc_eq_two` | 激发谱底 $\mu=-35/16$ + 空间隙 $\ge 5/7$ + 三体连续强制性 | 隙 $\frac57\ \mathrm{Ha}$（与底 $-35/16\ \mathrm{Ha}$ 同为 Hartree 量纲）、$N=4$ 的 Hartree 余量 $1/50$；余量中乘梯度平方范数的 $43/5000$ 为无量纲系数 |
| $N_c(3)=4$ | `real_li_exact_Nc_eq_four` | $55$ 项 Hylleraas Temple 下界 + 纯 STO 阴离子上界 | $\frac{19}{12500}\ \mathrm{Ha}=1.520\ \mathrm{mHa}$ |

- **氦**：`real_he_excited_lower` 给出中性氦在归一化基态正交补上的下界 $-\frac{35}{16}$（三个氢壳层投影，维数 $1,8,18$，标量 Schur 松弛量 $1/225$，壳层底 $-35/16$ 与 $-17/8$ 为精确有理数 `shell_floors_exact`）；`real_he_spatial_gap` 给出 $\mathrm{HeSpatial.Gap}\,\phi\,(-\frac{35}{16}-E(2,2))$ 且 $-\frac{35}{16}-E(2,2)-\frac57\ge\frac{13567497754837}{7\times10^{15}}$，同时覆盖单态与三重态核心片。在连续无逆算子证明中，定量三体强制性由 `real_he3_scalar_coercivity`（`RealHe7Coercivity.lean:11–15`）给出：对每个反对称有序自旋分量 `alt ψ`，经扇区界 $b_2\le\frac{19}{200}\lVert\eta\rVert^2$、$\theta=2/3<48/67$、$\delta_\theta\ge\frac{7161428250691}{10^{15}}>\frac1{200}$、通道代价 $D=\mathrm{diag}(d,d,10/9)$、精确反射 $J=I-2vv^{*}$ 与标量插值恒等式 $\int_0^\infty d^2/(s^2+d^2)\,\mathrm{d}s=\pi d/2$，存在分解 $\psi=\mathrm{addUp}\,u\,f+\eta$（其中 `addUp` 为核心底态 $u$ 与价层 $f$ 的反对称化构造，$\eta$ 为残余）满足

$$q_2[\psi]\ \ge\ \frac{43}{5000}\lVert\nabla f\rVert^2+\frac{7161428250691}{10^{15}}\lVert v_3\eta\rVert^2 ,$$

其中乘梯度平方范数的 $43/5000$ 是无量纲系数，乘 $\lVert v_3\eta\rVert^2$ 的 $\frac{7161428250691}{10^{15}}$ 在本文 Hartree 约定下是 Hartree 量纲的能量系数。随后 `he3_component`（`RealHe7Strict.lean:9`）对每个 `alt` 分量推出 $q_2[\psi]\ge0$ 且 $q_2[\psi]\le0\Rightarrow v_3\psi=0$，再由 `real_he3_strict_form`（`RealHe7Strict.lean:22–35`）对全部 $8$ 个有序自旋分量求和，对每个非零完整三电子态 $F\in\mathrm{fermionGraph}\,3$ 证出严格正性 $E(2,2)\lVert F\rVert^2<\mathrm{formEnergy}\,2\,F$（从而导出 $N=3$ 排除 `real_he3_not_hasEigenLeThreshold`）。最后 `real_he_ionization_bound_le_two`（`RealHe7Bound.lean:7–12`）将 $N=3$ 排除与 $N\ge4$ 上界 `real_he_ionization_bound_le_three` 装配为对所有 $N\ge3$ 成立的 $E(2,N)=E(2,N-1)\wedge\neg\mathrm{HasEigenLeThreshold}\ 2\ N$。上一阶段的条件假设 `HeliumSharpSpectralModel` 已不再被任何新增无条件物理主定理使用；52 项审计集合仍保留该路线的条件定理 `helium_exact_Nc_eq_two` 仅作回归追踪，它不是本论文的主定理。
- **锂**：`real_li_three_lower` 给出 $E(3,3)\ge-\frac{14991}{2000}=-7.4955\ \mathrm{Ha}$；与纯 STO 对乘积上界 $E(3,4)\le-\frac{374851}{50000}=-7.49702\ \mathrm{Ha}$（`real_li_anion_upper`）相减得严格不等式，余量为精确有理数 $\frac{19}{12500}$。下界证明仅用裸氢本征隙 $-\frac{45}{8}$，包含：三指数 $(5/2,6,20)$ 的 $55$ 项 $\mathrm{Li}^{+}$ Hylleraas 试探（方差 $\le1.16654\times10^{-5}\ \mathrm{Ha}^2$；算术层为纯 `Init` 的 `Li7.trial_arithmetic`、`Li7.radial_inertia`、`Li7.nonradial_positive` 零公理 `decide +kernel` 检查，而 `Li7.trial_variance`、`trial_temple` 与三处包络定理是携带标准三公理的 Mathlib 定理。文中 $3.90\ \mathrm{s}$、$2.05\ \mathrm{s}$、$0.93\ \mathrm{s}$ 与 `RssAnon` $370/126/69\ \mathrm{MiB}$ 是 `probes/stage7_li3_lower_probe/compress_summary.json` 对 `Trial.lean`/`Radial.lean`/`Nonradial.lean` 三个独立检查文件的探针实测，不是最终 `RealLi7*` 库模块的编译时间）；修正的鞍点恒等式 $\mathrm{IsLeast}(\mu\mapsto\mu^2/2+2\mu a)(-2a^2)$ 支撑的 $152$ 节点三对角径向块 + $112$ 系数秩一交换 + $54$ 节点非径向块的零公理惯性证书；以及逐单元、逐交换项、逐网格余项的精确有理区间包络。

### 1.3 轻原子严格界总表（$Z=1,\dots,10$）

| $Z$ | 元素 | 经典 / 此前最佳 | 本轮结论（三维、核内） | 状态 |
|---|---|---|---|---|
| 1 | H | $2$ / $2$ | $N_c(1)\le2$（Lieb，$Z=1$） | 上界；$N_c(1)=2$ 保留为经典结果 Hill 1977 |
| 2 | He | $4$ / $2$ | $N_c(2)=2$ | **精确，无条件** |
| 3 | Li | $6$ / $4$ | $N_c(3)=4$ | **精确，无条件** |
| 4 | Be | $8$ / $6$ | $N_c(4)\le6$ | 早前零盒形式化（本库外） |
| 5 | B | $10$ / $10$ | $N_c(5)\le8$ | 无条件 |
| 6 | C | $12$ / $12$ | $N_c(6)\le9$ | 无条件 |
| 7 | N | $14$ / $13$ | $N_c(7)\le10$ | 无条件 |
| 8 | O | $15$ / $14$ | $N_c(8)\le11$ | 无条件 |
| 9 | F | $17$ / $16$ | $N_c(9)\le12$ | 无条件（另有 Sturm 形式下界 $-\frac{111239}{1400}\ \mathrm{Ha}$） |
| 10 | Ne | $18$ / $17$ | $N_c(10)\le14$ | 无条件 |

每一行的无条件结论均同时给出 $E(Z,N)=E(Z,N-1)$ 与 $\neg\mathrm{HasEigenLeThreshold}\ Z\ N$；无条件的第二周期界由 `real_boron_ionization_bound_le_8` 至 `real_neon_ionization_bound_le_14` 陈述。

### 1.4 对所有整数 $Z\ge1$ 成立的界

| 界 | 状态 | Lean 声明 |
|---|---|---|
| $N_c(Z)<\frac{200000}{189667}Z+\frac{6285333}{1000000}Z^{1/3}\approx1.054480\,Z+6.285333\,Z^{1/3}$ | 无条件 | `real_fermion_ionization_s445_v2` |
| $N_c(Z)<\frac{200000}{189667}Z+\frac{1084899}{200000}Z^{1/3}\approx1.054480\,Z+5.424495\,Z^{1/3}$ | 无条件（均匀球 Virial） | `real_fermion_ionization_s445_virial` |
| $N_c(Z)\le\mathrm{excluded}\ \mathrm{true}\ Z-1$（均匀球表；通用定理形式为 `excluded useBall Z`），逐电荷，$1\le Z\le118$；含 $N_c(73)\le97$、$N_c(118)\le148$ | 无条件（显式表） | `real_ionization_bound_finite_table`、`real_ionization_bound_Z73_le_97`、`real_ionization_bound_Z118_le_148` |
| $N_c(Z)\le Z+180\,Z^{8/9}$ | 无条件（渐近中性） | `real_asymptotic_neutrality_sublinear` |
| $N_c(Z)\le Z+33512\,Z^{6/7}(3+\log Z)^{3/7}$、$Z+87512\,Z^{19/21}$ | 条件（`MultiscaleScreeningInput`） | `explicit_sublinear_log_bound`、`explicit_sublinear_power_bound` |

- **四面体证书升级**：$\beta_{3\mathrm D}(89/20)\ge\frac{189667}{200000}=0.948335$，由 $147$ 项阻尼余弦字典（$155$ 波、$930$ 旋转）在 $2{,}487$ 个单元、$385{,}485$ 次精确有理转移上验证；算术层为纯 `Init`（`RealHPS7WaveCore`，未约分整数分数），字典为纯 `Init` 表（`RealHPS7WaveData`），网格检查拆分为 $24$ 个平衡分片（`RealHPS7WaveShard00`–`RealHPS7WaveShard23`），Mathlib 侧由 `RealHPS7WaveSound` 装配为 `FourChannel` 单元可靠性谓词。分片模块仅依赖 $[\texttt{propext}]$。
- **显式电荷表**：纯 `Init` 模块 `RealHPS7FiniteWitness` 以 $236$ 条精确有理见证（每电荷两条）重放两张**互不相同**的 118 行表，核内 `decide +kernel` 分别以 `allCharges false pairRows` 与 `allCharges true ballRows` 验证：配对切线表 `excluded false Z`（pair-tangent，系数 $6067139/1000000$）给出 $73\mapsto99$、$118\mapsto151$，即 $N_c(73)\le98$、$N_c(118)\le150$；均匀球/Virial 表 `excluded true Z`（系数 $1084899/200000$）给出 $73\mapsto98$、$118\mapsto149$，即 $N_c(73)\le97$、$N_c(118)\le148$。通用定理 `real_ionization_bound_finite_table (useBall : Bool) (Z N : ℕ)`（`RealHPS7FiniteMain.lean:137–152`）把 `useBall` 作为显式布尔参数，`false` 与 `true` 分别选用配对切线表与均匀球表。三者互不相同：全 $Z$ 标定界的 $Z^{1/3}$ 系数为 $6285333/1000000$（`HPS7Witness.fixed`，属 `real_fermion_ionization_s445_v2`），配对切线表为 $6067139/1000000$，均匀球表为 $1084899/200000$；只有两个具体实例 `real_ionization_bound_Z73_le_97`（`Z=73`）与 `real_ionization_bound_Z118_le_148`（`Z=118`）传入 `useBall := true`，即采用更紧的均匀球表，其余用法一律由调用方自行指定该参数。
- **渐近中性**：对每个 $Z\ge1$、每个 $N>Z+180Z^{8/9}$，核内证毕 $E(Z,N)=E(Z,N-1)\wedge\neg\mathrm{HasEigenLeThreshold}\ Z\ N$。证明不使用 Thomas–Fermi 理论、Lieb–Thirring 不等式与 Lieb–Oxford 不等式：$Z\le180^{9}\approx1.98\times10^{20}$ 直接由 Lieb 界关闭；$Z$ 更大时经极小元归约、有限自旋标架与凹占据取整、$O(3)$ Haar 平均、Gauss 库仑正性 $e^{-s|x-y|^2}=(\frac{4s}{\pi})^{3/2}\int e^{-2s|x-z|^2}e^{-2s|y-z|^2}\mathrm{d}z$、球面涂抹（$d=Z^{-5/6}/4$，$K=8Z^{11/6}$）、分层堆积势差、Lipschitz 检验函数的库仑对偶（`coulomb_dual`←`dual_smooth`←`coulomb_cauchy`，经高斯特征表示与判别式论证，磨光去光滑；单独的 $\int_0^\infty\lVert P_t\mu\rVert_2^2\mathrm{d}t=D(\mu)/(4\pi)$ 为 `heat_energy`，不是该对偶估计的推导路径）、有界外部检验函数（电荷亏损不等式 $N-Z\le m(5u)-Z+1+2q(u)+\frac{6Nd}{u}+14\sqrt{uK}+\sqrt{7N/u}$）、近区余弦截断（贡献 $174Z^{8/9}\le180Z^{8/9}$）与远区二进递推（$2\cdot58+63+1=180$，末项零松弛）完成。
- **幂权重壁垒与零损失非幂次约化**：$\sup_{s\ge1}\beta_s^{3\mathrm D}\le\frac{9513}{10000}=0.9513$（`variational_ceiling_sharp`），即 $1/\beta\ge\frac{10000}{9513}=1.0511931\ldots$；对每个 $s\ge1$ 与每个满足 $0<c\le g(r)\le C<\infty$ 的可测 $g$，有 $\beta[r^{s-1}g]\le\beta_s^{3\mathrm D}\le\frac{9513}{10000}$（`nonPowerWeight_reduction`、`nonPowerWeight_le_certified_ceiling`），损失为零。因而四面体记录 $\frac{200000}{189667}\approx1.054480$ 距该壁垒仅 $\approx0.003287$。

---

## 2. Lean 4.34.1 形式化全量盘点

按完整 Lean 名称去重实测（源数据见 [audit_w4_full.log](audit_w4_full.log)）：

| 轨道 | 模块 | 声明（累计 / 唯一） | 公开定理（累计 / 唯一） | 内容 |
|---|---:|---|---|---|
| RealHamiltonian | 136 | 2,899 / 2,882 | 1,586 / 1,569 | 连续三维 $H_{N,Z}$：Lieb、氢原子、氦束缚 |
| Unconditional | 248 | 31,493 / 31,478 | 4,979 / 4,964 | 精确 $N_c(2)=2$、$N_c(3)=4$；全 $Z$ 四面体与渐近中性；B–Ne |
| Universal | 35 | 1,728 / 1,728 | 253 / 253 | 三/四通道 SOS（$s=4,4.3,4.45$）、均匀壁垒 |
| LithiumDianion | 27 | 714 / 710 | 143 / 139 | 遗留 $N_c(3)\le4$：$P_2$ Gram、Barta、Riccati、遗留树 |
| HeliumDianion | 17 | 3,675 / 3,675 | 250 / 250 | 遗留 $N_c(2)\le3$：筛选、角树、Riccati |
| SecondPeriod | 12 | 1,526 / 1,526 | 219 / 219 | 遗留 $N_c(5..10)$：Slater–Condon、纯内核 F $N=13$ |
| HeliumSharp | 6 | 335 / 335 | 102 / 102 | 条件谱接口（主定理已不依赖） |
| Obstructions | 4 | 267 / 267 | 88 / 88 | $r^p$ 内外核、非幂次约化、$\mathrm{Be}^{2-}$ |
| **全库唯一** | **485** | **42,637 / 42,593** | **7,620 / 7,576** | 另有 3 个遗留原型文件 |

`Unconditional/` 目录下共 248 个模块，其中 247 个为无条件实算子模块；差额的 1 个是留在该目录内的遗留条件三电子桥 `RealHe3WeightedBridge.lean`（主定理不经过它）。

本轮新增 **156** 个 Lean 模块、**33,741** 行源码，全部无条件落在 `RealHamiltonian.H Z N` 上，分属四个部分：

1. **四面体与有限电荷（`RealHPS7*`，35 模块，6,668 行，5 个主定理）**：分片证书、校准（`real_fermion_ionization_s445_v2`、`real_ionization_s445_nonbinding_v2`）、均匀球 Virial（`real_fermion_ionization_s445_virial`）与显式表（`real_ionization_bound_Z73_le_97`、`real_ionization_bound_Z118_le_148`，以及全表 `real_ionization_bound_finite_table`）。
2. **氦（`RealHe7*`，63 模块，9,421 行，4 个主定理）**：按实际传递导入图统计，其中 20 个模块（4,036 行）与锂共用（`RealLi7Squares` 额外导入 `RealHe7RemoveCross`，故共用模块数由设计的 19 个增至 20 个），氦独有 43 个模块（5,385 行）。主定理为 `real_he_excited_lower`、`real_he_spatial_gap`、`real_he_ionization_bound_le_two`、`real_he_exact_Nc_eq_two`。
3. **锂（`RealLi7*`，在共用骨干之上新增 29 模块，11,112 行，2 个主定理）**：`real_li_three_lower` 与 `real_li_exact_Nc_eq_four`。
4. **渐近中性（`RealSublinear*`，29 模块，6,540 行，1 个主定理）**：`real_asymptotic_neutrality_sublinear`。

资源与纪律：每个解析模块 $\le950$ 行；每个纯 `Init` 分片 `RssAnon` 设计预算 $<2.0\ \mathrm{GiB}$；`-DwarningAsError=true` 下零警告；零 `sorry` / `admit` / `axiom` / `native_decide` / `ofReduceBool`；声明级零 `unsafe` / `opaque` / `partial`。

---

## 3. 诚实边界：核内定理、条件接口与非 Lean 证书计算

本节严格区分三类结果，三者不互相替代。

### 3.1 核内无条件（可直接引用）

第 1、2 节所列全部主定理，以及第 2 节列出的 383 个实算子模块所承载的分析步骤（包括基态伸缩 Virial、正则化实幂乘子删除与二进倍增截断、平移球四面体涂抹、三维氢壳层 Pauli 填充、三次切线二阶矩、强 $H^1$ 磨光、一阶与二阶统计 IMS 外部局域化、实 $\ell$ 分段线性筛选 Riccati–Sturm 负指标桥、$5!=120$ 有序扇区 Barta 纤维积分、纯 `Init` STO 对乘积与 Kronecker 证书、裸分离子形式域 Temple、$22$ 项 Hylleraas 弱像、`dslope` 径向配方、Chandrasekhar 与 Slater–Condon 赋值、中性氦壳层投影激发谱分离子、三体标量插值强制性、近/远区筛选二分与热核对偶、氟 $N=13$ 外部形式界）。

### 3.2 仍为条件接口（核内、但未在 `H Z N` 上实例化）

只剩一族：`MultiscaleScreeningInput`（显式多尺度筛选常数 $6480,27,\ldots$ 及其优化），连同保留备查的兼容接口 `HPSAtomInputS4`、`HPSAtomInputS43`、`LithiumSpectralModel`、`HeliumSpectralModel`、`LiGe6Model`、`AtomicSpectralModelZ`、`HeliumSharpSpectralModel`、`NeutralCoreEstimates`。**当前没有任何新增无条件物理主定理引用它们**。报告开头（工具链与审计基准）与第 5.1 节所述的 **52 个受审主定理**包含全部新增无条件物理主定理，并为回归追踪保留 7 条早期条件定理（`HPSAtomInputS445` 1 条、`HeliumSharpSpectralModel` 1 条、`HeliumSpectralModel` 1 条、`AtomicSpectralModelZ` 2 条、`LithiumSpectralModel` 2 条，其中仅 `lithium_ionization_bound_le_four_of_tree_check` 显式带 `hTree`）；论文正文与图表中的每一个无条件结论都不经过这些接口；`RealHe3WeightedBridge.lean` 仍记录三体加权删除条件接口，但 `real_he_exact_Nc_eq_two` 不经过该模块。任何 `nonempty_witness` 只证明接口逻辑相容，不构成物理实例化。

### 3.3 非 Lean 证书计算（不计为核内定理，不作任何定理的前提）

两项结果以精确有理算术在 Lean 之外完成（其中非幂次径向权重探针包含三层证据：固定上界 $\frac{9513}{10000}$、$z=\frac{5613}{6250}$ 处的精确有理卷积证书经临时 Lean 内核重放 `ExactConvolution.verified`（$19.9\ \mathrm{s}$、$565.4\ \mathrm{MiB}$ `RssAnon`、`[propext]`），$97$ 条物理壳层包络经独立临时 Lean 校验 `PhysicalRows.massAndUpper` 与 `polarNonnegative`（$283.0\ \mathrm{s}$、约 $9.08\ \mathrm{GiB}$ `RssAnon`），而细化值 $\frac{951292397}{10^{9}}$ 与原始探针中九条检验壳层上的有限 Gram（半正定 + Bernstein）下界检查为纯 Python 精确有理计算，探针记录标为 `Lean not_run`；$\mathrm{Be}^{2-}$ 探针仅完成 Python 精确有理/区间重放，未执行 Lean 编译或内核核验），在论文中各有一个独立小节（第 6 节 §6.5「A certified computation: the universal non-power radial-weight ceiling」与第 5 节 §5.4「A certified computation: the $\mathrm{Be}^{2-}$ frontier」）并在引用处显式声明其非 Lean 属性；下表为这两项计算的独立汇总，与正文数字逐项一致。

| 计算 | 数据源 | 结论 | 状态 |
|---|---|---|---|
| 非幂次径向权重离散壳层上限 | `probes/stage7_universal_probe/` | 离散壳层包络 $\kappa_f\le\frac{9513}{10000}$（分母权重 $h(r)=f(r)/r$；细化 $\frac{951292397}{10^{9}}$，斜率 $\ge1.0512015\ldots$，须附加 $\kappa_f>0$；未形式化连续转移） | 精确有理算术，非 Lean |
| $\mathrm{Be}^{2-}$（$Z=4,N=6$）前沿 | `probes/stage7_be2m_probe/` | $-\frac{219}{2000}\le E(4,6)-E(4,5)\le0$；内部扇区 $k=4,5,6$ 为负 | `NO-GO`，否定性记录，非 Lean |

1. **非幂次径向权重离散壳层上限（`probes/stage7_universal_probe/`）**：$f$ 为删除权重，对应连续商以分母权重 $h(r)=f(r)/r$（`betaRadialWeight` 的入参，即 $\beta[\cdot;s]$ 的第一个自变量）写作 $\beta[h;s]$，二者不混用；允许类为 $r>0$ 上 $f\ge0$ 且某 $r_0>0$ 处 $f(r_0)>0$，因检验剖面支撑于有限个球面之并，不需要全局可测性。上界来自 $97$ 条物理壳层行的显式上包络（$27$ 径向、$70$ 极角），再经 $95$ 个系数的正有理卷积合成，仅对离散壳层卷积与有限壳层包络给出 $\kappa_f\le\frac{9513}{10000}$（细化值 $\frac{951292397}{10^{9}}$，在 $\kappa_f>0$ 下对应倒数 $\ge1.0512015\ldots$），不宣称已从 $\beta[h;s]$ 形式化连续壳层到离散采样的无损转移；细化卷积正有理下界为 $\frac{4205293}{10^{23}}$（实际最小值约 $4.205293027\times10^{-17}$，松弛比约 $5.4\times10^{3}$），该细化运行与原始探针中九条检验壳层（半径 $(201/200)^{20i}$，$0\le i\le8$）上的有限 Gram（半正定 + Bernstein）检查均为纯 Python 精确有理计算，探针记录标为 `Lean not_run`；有限 Gram 检查只对这九个壳层给出**下界**，既不参与壳层上包络也不参与卷积。另有两个离散部分完成了独立临时 Lean 校验：固定上界 $\frac{9513}{10000}$ 在 $z=\frac{5613}{6250}$ 处的精确有理卷积证书 `ExactConvolution.verified`（正有理下界 $\frac{5655297423}{25\times10^{21}}$，实际最小值约 $2.262118969\times10^{-13}$，运行 $19.9\ \mathrm{s}$、`RssAnon` $565.4\ \mathrm{MiB}$、`[propext]`）以及 $97$ 条物理壳层包络 `PhysicalRows.massAndUpper` / `polarNonnegative`（$283.0\ \mathrm{s}$、约 $9.08\ \mathrm{GiB}$ `RssAnon`）；二者均不覆盖细化值 $\frac{951292397}{10^{9}}$ 或原始探针有限 Gram 检查。倒数形式另需严格正性 $\kappa_f>0$：取删除权重 $f$ 仅支撑在半径 $1$ 这一个半径上（故 $h(L)=f(L)/L=0$），并在两个球面上各取**均匀球面概率测度**：半径 $1$ 的球面带质量 $\epsilon>0$，半径 $L>1$ 的球面带其余质量 $1-\epsilon$，所得商为 $\epsilon+(1-\epsilon)/L$。在这一充分条件下，两球面的角向均匀分布使 $1/|x-y|$ 在半径 $1$ 球面内的角平均恰为 $1$、跨越两球面恰为 $1/L$，故商恰等于 $\epsilon+(1-\epsilon)/L$；若内球面改用 $1+\cos\theta$ 之类非均匀角向密度，内球面自作用能从 $1$ 升到 $1+1/9$，商变为 $\frac{10}{9}\epsilon+(1-\epsilon)/L$。因此半径 $1$ 的支撑条件与两球面上的均匀球面概率测度合起来构成得到该精确式的充分条件；若去掉支撑条件且不限制远端衰减，例如取 $f(r)=r$ 并在两球面上取 $\epsilon=1/L$，远端球面自带自作用行 $(1-\epsilon)^2f(L)/L=(1-\epsilon)^2$，商趋于 $1$ 而非 $0$（而衰减足够快的正权重如 $f(r)=1/r$ 仍可使 $h(L)=L^{-2}>0$ 且在 $\epsilon=1/L$ 下商趋于 $0$）。在所述支撑条件下，固定 $\epsilon>0$ 时商随 $L\to\infty$ 趋于 $\epsilon$ 而非零；只有两个参数同时变动才趋于零，例如取 $\epsilon=1/L$ 得 $\epsilon+(1-\epsilon)/L=1/L+(1-1/L)/L\to0$（等价于先令 $L\to\infty$、再令 $\epsilon\to0^{+}$）。而 Lean 实算术的 $0^{-1}=0$ 会使倒数不等式直接为假；正文只使用 $\kappa_f$ 的直接上界，另一条路是 `ENNReal` 倒置。该证书证明的只是离散命题（离散壳层卷积与有限壳层包络的严格有理余量），连续壳层剖面到该离散采样的转移以及相应连续否证既未在 Lean 中形式化，也未以有理计算核证。结构上：截断权重 $(r-R)_+^{s}$ 取到商的下确界 $1/2$；大 $s$ 时 $\kappa_s\le\frac12+(\frac34+o(1))\frac{\log(s-1)}{s-1}$，与 $\beta_s^{3\mathrm D}\le\frac{9513}{10000}$ 不冲突（幂权重仅为允许类的一参数子族）。结论的意义在于方法层面：离散壳层测试同样无法突破 $1.0512$ 附近的壁垒，提示要达到斜率一必须放弃径向权重机制，这正是第 1.4 节筛选论证所做的事。
2. **$\mathrm{Be}^{2-}$（$Z=4,N=6$）前沿探路（`probes/stage7_be2m_probe/`，结论 `NO-GO`，`Nc4_le_5_proved = false`）**：全空间亏损由 $0.130\ \mathrm{Ha}$ 收窄至 $0.1095\ \mathrm{Ha}$，即 $-\frac{219}{2000}\le E(4,6)-E(4,5)\le0$；中性铍（四电子体系，故试探给出的是 $E(4,4)$）纯 STO-CI 上界经 HVZ 单调性 $E(4,5)\le E(4,4)$ 得 $E(4,5)\le E(4,4)\le-14.660218\ \mathrm{Ha}$（$7s5p4d$ 基，阈值 $-146602184555779/10^{13}=-14.6602184555779$）；$\mathrm{Be}^{2+}$（两电子，即 $E(4,2)$）的 $161$ 项单电子核心 Temple 下界 $E(4,2)\ge-13.655594\ \mathrm{Ha}$（精确有理值 $-13.655593165798923\ldots$，六位小数下取整）。完整 IMS 扇区余量（相对 $E(4,5)$，单位 Hartree）：$k=0:+14.471957$、$k=1:+6.510328$、$k=2:+0.890794$、$k=3:+0.008234$、$k=4:-0.053227$、$k=5:-0.028605$、$k=6:-0.117203$；有序外部间隙全为正：$r_{(1)}>\frac45$（$+5.942972$）、$r_{(2)}>\frac32$（$+1.410088$）、$r_{(3)}>5$（$+0.096419$，克服裸四面体逃逸值 $3\sqrt6-8\approx-0.651531$）。据此，阻塞集中在有限内部扇区 $k=4,5,6$，外部区域再精细也无法关闭 $N_c(4)\le5$。进一步，直接缩放锂五半径证书的筛选 Riccati 势并作用于六电子内部时，存在正测度构型的分离证书上界为 $-1.210574742$，即该迁移路径的确定反例。该项记录为否定性结果，不是排除定理。

其余独立诊断性探路（$s\in\{4.55,4.60,4.65\}$ 高指数四面体字典、$2$-RDM DQG 半正定核与连续转移、筛选基 Bazley–Fox 与 $3s{+}2p$ Sturm 上限、霓 $N=14$ 与硼 $N=8$ 的全阶对偶阻塞、多尺度斜率一交叉点核算）同样只记录于论文，不进入任何 Lean 定理前提。

---

## 4. 本轮交付与核验追踪

| 交付物 | 内容 | 核验 |
|---|---|---|
| [paper/main.tex](paper/main.tex) | 抽象、引言、主结果两表、氦与锂的精确值两节、全 $Z$ 与渐近中性、两项非 Lean 证书计算专节、形式化总览、结论 | LaTeX 错误 $0$、未定义引用与文献 $0$、`??` $0$、Overfull `\hbox` $0$、Overfull `\vbox` $0$、LaTeX 警告 $0$、宏包警告 $0$ |
| [paper/main.pdf](paper/main.pdf) | Tectonic 编译（`tectonic -X compile main.tex --keep-logs`，退出码 $0$），含 7 幅插图 | **72 页**，793,601 字节，Letter 版式 |
| [scripts/generate_figures.py](scripts/generate_figures.py) | 7 幅图：斜率景观、轻原子记录、氦双阴离子证书、$\mathrm{Be}^{2-}$ 阻塞图谱、锂双阴离子 $P_2$ 证书、显式电荷表与精确值总表、库总览 | 动态数据在运行时读取：`probes/` 的 JSON 证书曲线、`lean/` 源文件（含 `RealHPS7FiniteWitness.lean` 的 236 行见证表、`RealHPS7Calibrated.lean`/`RealHPS7VirialUniform.lean` 的四通道记录）与 `audit_w4_full.log` 的轨道计数；文献基线（Lieb 1984、Nam 2012、早期 $s=2$ 余弦-SOS、Fefferman–Seco–SSS）与少量审计模块的汇总常数（如锂 $N=4$ 精确余量 $19/12500=0.00152\ \mathrm{Ha}$）为脚本内固定常数并在定义处注明。`python3 -B scripts/generate_figures.py` 退出码 $0$，输出 14 个文件（7 组 `.pdf` + `.png`） |
| `paper/figures/*` | 7 组 `.pdf` + `.png`（`fig1_universal_slope_landscape`、`fig2_light_atoms_records`、`fig3_helium_dianion_certificate`、`fig4_be2m_obstruction_feshbach`、`fig5_lithium_dianion_p2_certificate`、`fig6_finite_z_and_scorecard`、`fig7_library_overview`） | 均由上述脚本生成，无文本重叠 |
| [REPORT.md](REPORT.md) | 本报告 | 隐私路径检查见下 |

前序论文评审遗留的 3 项意见已全部处理：

1. 原第 1351–1352 行附近关于两条路线除试探能量外不共享任何数值常数的说法过宽，现改为：极化率估计与排除路线共享试探能量，并在 `real_he_excited_lower` 入核后同时共享激发谱底 $-\frac{35}{16}$ 与隙 $\frac57$；两者不共享的只有三体阶段的强制性常数 $1/200$。
2. 原第 184–187 行附近关于 Nam (2022) 如何得到 $5/7$ 的机制性推测已删除，改为只记录指数与出处（"Nam's survey 记录了更小的已发表指数 $5/7$"）。
3. 原第 1920–1921 行附近的 $P_1$ 失败陈述已明确限定为"我们所实现的 $P_1$ Gram 松弛、在 $N=5$、$\mathbb{R}^3$ 的五电子构型上、由数值搜索驱动到最坏情形"，并明确声明不构成"任何仅用 $P_1$ 的方法都必然失败"的定理；同时在该处说明 $N_c(2)=2$ 与 $N_c(3)=4$ 已无条件解决，而 $\mathrm{Be}^{2-}$ 前沿仍为否定性记录。

---

## 5. 信任边界与未解决的开放问题

### 5.1 三层信任边界（活跃证明路径零外部检查器依赖）

1. **无条件实算子层**：`RealHamiltonian` 的 136 个模块加 `Unconditional` 的 247 个无条件实算子模块（该目录共 248 个，差额为遗留条件桥 `RealHe3WeightedBridge.lean`），共 383 个模块，直接基于 `RealHamiltonian/Core/`（改编自 Apache-2.0 `openai/math`，提交 `231fff3d`），在 `RealHamiltonian.H Z N` 上证明第 1 节全部结论。
2. **纯内核证书与约化核心**：使全库达到 485 个编译主模块、42,593 条唯一声明、7,576 条唯一公开定理、52 个审计主定理、36 条签名断言；公理足迹 $\subseteq[\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}]$，零非标准公理。包含 32 分片 16,088 叶锂 $N=5$ 几何树、1536 位纯 `Init` $\mathrm{Li}^{-}$ STO 对乘积证书、995 步四面体网格、24 分片 147 项四面体证书、236 条见证的显式电荷表、均匀壁垒与零损失非幂次约化、三维 $r^p$ 内外核阻塞。
3. **论文分析层**：承载唯一仍未实例化的条件接口 `MultiscaleScreeningInput`，以及全部独立诊断性探路与两项非 Lean 证书计算（它们不进入任何 Lean 定理前提）。

### 5.2 明确剩余开放缺口

1. **一般 $Z$ 的双阴离子猜想 $N_c(Z)\le Z+1$**：本轮只给出无条件 $N_c(Z)\le Z+180Z^{8/9}$；常数 $180$ 未优化（末项零松弛，任何改进须来自中间有理取整）。条件界 $Z+33512Z^{6/7}(3+\log Z)^{3/7}$ 与 $Z+87512Z^{19/21}$ 仍依赖 `MultiscaleScreeningInput` 的 Thomas–Fermi 相干态估计。
2. **$\mathrm{Be}^{2-}$ 与 $N_c(4)\le5$**：见第 3.3 节第 2 项。关闭该步需要相关核心方差关于半径的一致上界，或相关投影子的连续非对角耦合始终落在正互补隙内；直接迁移锂五半径 Riccati 势已被确定反例排除。
3. **极值测度与剩余 $\approx0.003287$ 斜率差**：无条件下界 $\beta_{4.45}^{3\mathrm D}\ge0.948335$ 与上界壁垒 $0.9513$ 把幂权重斜率限制在 $[10000/9513,\,200000/189667]\subset(1.051193,1.054481)$。高指数字典（$s\in\{4.55,4.60,4.65\}$，$142$–$151$ 项）单调退化到 $0.94573/0.94438/0.94299$，并有精确对极点 $(u,t)=(0,-1)$ 的负残差见证。极值测度仍未确定，本文猜测为双壳对极构型。
4. **无界或比值无下界的非幂次权重，以及核内严格 $H^-$ 束缚**：$g(r)=1/(1+r)$ 一类比值不被上下夹住的正径向权重仍未覆盖；$\mathrm{H}^{-}$ 的严格束缚（从而把 $N_c(1)=2$ 也变为核内定理）与 Coulomb 分子侧（`ZCM2026`）的显式常数仍开放。论文中 $N_c(1)\le2$ 只作为 Lieb 界在 $Z=1$ 的实例，$N_c(1)=2$ 明确引自经典结果 Hill 1977。

---

## 6. 核验输出汇总

以下均为本轮实测结果，未作估算。

| 检查项 | 命令 | 结果 |
|---|---|---|
| 插图生成 | `PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/generate_figures.py` | 退出码 $0$；`paper/figures/` 下 7 组共 14 个文件 |
| 论文编译 | `tectonic -X compile main.tex --keep-logs` | 退出码 $0$；`main.pdf` 72 页 / 793,601 字节 |
| LaTeX 错误 | `grep -c -E "^! " main.log` | $0$ |
| Overfull `\hbox` | `grep -c "Overfull \\hbox" main.log` | $0$ |
| Overfull `\vbox` | `grep -c "Overfull \\vbox" main.log` | $0$ |
| LaTeX / 宏包警告 | `grep -c "LaTeX Warning"`、`grep -c "Package .*Warning"` | $0$ / $0$ |
| 未定义引用与文献 | `grep -c -i undefined main.log`；`pdftotext main.pdf - | grep -c '??'` | $0$；$0$ |
| `Underfull` 提示 | `grep -c "Underfull" main.log` | 190（仅排版松紧提示，非错误） |
| 隐私路径 | `grep -c -E '/(home\|mnt\|Users)/'`，作用于 `paper/main.tex`、`REPORT.md`、`scripts/generate_figures.py`，并对 `pdftotext paper/main.pdf -` 全文复检 | $0$ / $0$ / $0$ / $0$ |
| 标签一致性 | 程序化比对 `\label` 与 `\ref`/`\eqref` | 108 个标签（108 个唯一）、75 个被引标签、187 处引用命令（103 处 `\ref` + 84 处 `\eqref`）、0 缺失、0 重复 |

**前序论文评审遗留的 3 项意见**：均已在 `paper/main.tex` 中处理完毕，处理位置与改法见第 4 节；三条修改均为措辞与适用范围的收紧，不涉及任何结论或数值的变更。
