# 中文摘要导读：从宏观极化曲线无参排伪电催化机理

**论文标题**：Parameter-Free Falsification of Electrocatalytic Mechanisms from Macroscopic Polarization Curves: A Machine-Checked Curvature, Inversion, and Order–Transfer-Coefficient Theory

**署名**：FormalChem Collaboration（项目发起与学术监督：Keqin Hu (Oasis Era)，hkq@lvzhou.tech）

- **论文正文**：[`main.pdf`](paper/main.pdf)（28 页，A4；源码 [`main.tex`](paper/main.tex)、参考文献 [`references.bib`](paper/references.bib)）
- **Lean 4 形式化源码**：[`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/)（9 模块，6,657 行；564 环境常量是历史七模块审计值，当前源码统计 **310 条**声明：232 条 `theorem`/`lemma`［226 `theorem` + 6 `lemma`］、74 个 `def`、3 个 `structure`、1 个 `abbrev`，`NONSTANDARD=0`）
- **开源诊断工具**：[`studies/mechanism-falsification/tools/mechanism_falsify/`](tools/mechanism_falsify/)（9 文件，4,728 行；命令行入口 `PYTHONPATH=studies/mechanism-falsification/tools python3 -B -m mechanism_falsify.falsify`）
- **公开归档**：早期七模块基线已合入 [`github.com/FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research) 的 `main`（合入提交 `cf85a86c`，Lean 基线 `f735187d`）；新增 `FrumkinEnvelope.lean`、C3 桥接 `CTMCTreeBridge.lean`（`e76747b7`）及更新后的 `Statement.lean` 位于当前仓库树；验证套件运行于合入前的工具提交 `fd882184`，并无冲突并入 `dac0e55d`。

---

## 1. 核心结论速览

实验电催化常依据单一 Tafel 斜率（经典 120、60、40、30 mV dec$^{-1}$）或单一表观反应级数指认机理，这种推断在结构上不可辨识：不同决速步、覆盖度区间、侧向相互作用、传质与并行路径可给出相同局部斜率。本文建立不依赖拟合参数、也不假设决速步的排伪框架，基于宏观极化曲线的三个不变量：

1. **Tafel 曲率符号** $M=\max_E \mathrm{d}\alpha_{\rm app}/\mathrm{d}E$（定理 A）：任意理想可逆单循环（任意步数与化学计量），耦合任意一阶多物种 Nernst 边界层与串联电阻 $R_u\ge0$，均满足 $\mathrm{d}^2\ln j/\mathrm{d}\eta^2\le0$；观测到正曲率即排伪整个机理族，而 $R_u$ 的影响是单侧保守的（正曲率仍为有效证据，负曲率不能排除被掩盖的正曲率）。
2. **吸引 Frumkin 相互作用的精确阈值与反演下界**（定理 B）：排斥相互作用（$g\ge0$）在准平衡单循环模型中保持负曲率；吸引相互作用（$g=-\Gamma<0$）在准平衡模型当且仅当 $\Gamma>1/\max(\gamma,1-\gamma)\in[1,2]$ 时产生正曲率，两步全动力学模型阈值则为 $\Gamma>1/\max(\gamma_1,\gamma_2)$，并在 $\alpha_1=\alpha_2$ 处退化；峰值曲率可反演为精确包络 $\Gamma_{\min}(m)$ 与闭式三次下界 $\Gamma_{\mathrm{lo}}(m)=4(1-y_*)$。
3. **反应级数–传递系数锥**（定理 C）：对所有电化学步单循环，无决速步不等式 $r_-\alpha_{\rm app}\le p_k\le r_+\alpha_{\rm app}$ 成立；并给出并行路径曲率逃逸、选择性斜率盒界，以及任意线性动力学网络的生成树响应盒界、射线方差恒等式与 Popoviciu 上界，并桥接至全 $N$ 主导族极限。

**叙事定位（紧边界排伪筛选 / 排除法压缩机理空间）**：上述物理前提（理想单循环、产物活度缓冲、非负表观反应级数、无吸引 Frumkin、全电化学步）不是随意堆砌的窄限制，而是数学上紧的排伪家族边界——每拿掉一条都有真实物理反例（吸引 Frumkin 打破 A3、并行双路径打破 A3、零电子化学步打破 C1 锥、反应物中毒导致负反应级数）。真实电催化体系往往偏离理想单循环，因此观测到正曲率或锥外偏移可零参数一票否决整类常规解释，将机理搜索空间压缩到少数可检验的突破通道。排伪逻辑是**单向的**：负曲率不能证实理想单循环；正曲率排伪“理想单循环 + 一阶传质 + 排斥 Frumkin”，但本身不能区分吸引 Frumkin、并行双路径与表面重构。因此定理 B 的反演下界 $\Gamma_{\mathrm{lo}}(m)$ 是**条件性下界**：若仍试图用单循环准平衡 Frumkin 模型解释该正曲率，所需吸引耦合强度至少为 $\Gamma_{\mathrm{lo}}(m)$；若反演值逼近或超过稳定分支上限 $4$，则连稳定单值 Frumkin 单循环亦被排除。

### 形式化颗粒度与信任边界

- **定理 A**：`unicyclic_logFlux_jointlyConcave` 从定义无条件证毕 $\nabla^2 G\preceq0$。光滑耦合边界层定理 `unicyclic_coupled_curvature_nonpos_of_smooth` 与 `unicyclic_coupled_curvature_identity_of_smooth` 已彻底消去显式 `hF2` 与 `hb_nonneg`：仅需 $\texttt{ContDiffAt}\ \mathbb{R}\ 2\ j\ \eta$ 与局部耦合等式 $\forall^{\mathrm f} t\in\mathcal N(\eta)$，链式展开与该非负偏导由 Lean 内部证明（`hasDerivAt_deriv_logFluxKernel_boundary`、`partialSigma_logFluxKernel_nonneg`）。产物边界层堆积方面，抽象带符号边界层定理 `product_accumulation_curvature_nonpos`（`logBoundarySigned` / `boundarySlopeSigned` / `coupled_curvature_identity_signed`）在纯反应物（$\varepsilon_k=-1,\ b_k\ge0$）与纯产物（$\varepsilon_k=+1,\ b_k\le0$）分离下证明 $b_kv_k\le0$ 且 $b_kv_k(1-v_k)\le0$，对数曲率恒非正。该定理目前位于抽象 `LogFluxKernel` 层并保留显式 `hF2`（具体 `ReactantCycleParams` 仅含非负反应物化学计量，自动有 $b_k\ge0$，故非平凡 $b_k<0$ 产物实例化需要超出该结构的产物抑制核）；纯 CPU 数值验真在 10,956 组纯反应物/产物分离参数（4,602 组有限差分 + 6,354 组解析公式）中找到零正曲率反例，而允许同一物种同时具正负化学计量的混合情形存在正曲率反例，表明符号分离条件紧致。
- **定理 B**：准平衡 Frumkin 模型（B1、B2、B3）在 Lean 中端到端调用 `chemlib` 的 `frumkinTheta`/`frumkinResponse` 并对实函数求 `deriv` 证明（限定稳定单值分支 $-4<g$ 即 $\Gamma<4$，不含相变滞回）；两步不可逆全动力学模型（`TwoStepFrumkinParams`）现已对真实隐函数稳态分支端到端形式化：`twoStepTheta`、`twoStepRate1_eq_twoStepRate2`、`hasDerivAt_twoStepTheta`、`hasDerivAt_log_twoStepFlux`、`deriv2_log_twoStepFlux_eq_twoStepCurvature`、`frumkin_twostep_threshold_iff_deriv`、`frumkin_twostep_no_positive_curvature_of_eq_deriv` 通过隐函数 `deriv` 把 $\ln j(\eta)$ 的真实二阶导直接接到阈值与 $\alpha_1=\alpha_2$ 退化结论。
- **定理 C2**：选择性盒界已推广到任意非负步电子数 $n_i\ge0$（覆盖纯化学步 $n_i=0$ 与多电子步 $n_i\ge2$）：`alphaApp_envelope_general`、`selectivity_slope_box_bound_general`、`selectivity_slope_box_bound_general_unit`；在 $n_i=1$ 且 $0\le\alpha_{\min}\le\alpha_{\max}\le1$ 下精确恢复原 `selectivity_slope_box_bound` 的上下界。
- **数学层与统计层分层**：Lean 4.36 内核认证的是无噪声确定性极化曲线上的精确微分不等式；面向噪声实验数据的局部三次回归、数据驱动带宽选择与同时 sup-$t$ 95% 置信带属于 Python 统计诊断层，非 Lean 形式化证明对象。

---

**B3 精确包络反演**已在 Lean 4.36.0 中形式化：`Conjectures.MechanismFalsification.FrumkinCurvature.frumkinMmax_existsUnique` 证明对每个 $m>0$，存在唯一 $\Gamma\in(1,4)$ 满足 $M_{\max}(\Gamma)=m$；左端点值 $M_{\max}(1)=0$ 与左极限 $\lim_{\Gamma\uparrow4}M_{\max}(\Gamma)=+\infty$ 也已证明。

## 2. 编译核验结果

在 `paper/` 目录使用 `tectonic --keep-logs main.tex` 编译，最终日志逐项核对：

- **0 Error**
- **0 Undefined references/citations**
- **0 hyperref PDF string warning**（`Token not allowed in a PDF string` 为 0；标题中的 $\alpha$ 已用 `\texorpdfstring` 处理）
- **0 Overfull `\hbox` > 5pt**（无溢出）
- **0 Float too large**
- 仅保留若干 Underfull `\hbox` 排版提示（不影响版面与内容）
- `pdfinfo main.pdf`：**Pages 27**，Page size 595.28 × 841.89 pts (A4)

---

## 3. Lean 4.36 形式化对照与计数摘要

**代码位置与版本**：[`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/)（在七模块基线 `cf85a86c` / `f735187d` 上于当前仓库树补齐 `FrumkinEnvelope.lean`、`CTMCTreeBridge.lean` 与更新后的 `Statement.lean`）；`lean-toolchain` 为 `leanprover/lean4:v4.36.0`；依赖 `chemlib v0.20.0`（只读导入）。

**源码声明计数（按 `theorem`/`lemma`/`def`/`structure`/`abbrev` 关键字实数）**：

| 文件 | 行数 | theorem | lemma | def | structure | abbrev |
|---|---:|---:|---:|---:|---:|---:|
| `Defs.lean` | 173 | 5 | 0 | 19 | 1 | 1 |
| `Transport.lean` | 2,933 | 69 | 0 | 10 | 0 | 0 |
| `FrumkinCurvature.lean` | 1,235 | 48 | 0 | 15 | 1 | 0 |
| `ReactantOrders.lean` | 842 | 38 | 0 | 16 | 1 | 0 |
| `Selectivity.lean` | 448 | 19 | 0 | 1 | 0 | 0 |
| `TreeResponse.lean` | 530 | 20 | 3 | 6 | 0 | 0 |
| `FrumkinEnvelope.lean` | 145 | 7 | 3 | 2 | 0 | 0 |
| `CTMCTreeBridge.lean` | 256 | 18 | 0 | 5 | 0 | 0 |
| `Statement.lean` | 95 | 2 | 0 | 0 | 0 | 0 |
| **合计** | **6,657** | **226** | **6** | **74** | **3** | **1** |

- 源码关键字声明合计 **310** 条（226 条 `theorem`、6 条 `lemma`、74 个 `def`、3 个 `structure`、1 个 `abbrev`）。
- Lean 精化环境常量数实测 **（历史七模块审计值）564 个**（含结构投影、构造器与方程引理，并非源码关键字计数）。
- 公理审计：**`NONSTANDARD=0`**；仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`；**0 `sorry`、0 `native_decide`、0 自定义公理**。

**核心定理对照（论文结果 → Lean 声明 → 文件:行号）**：

| 结果 | Lean 声明 | 文件:行号 |
|---|---|---|
| A1 KL 曲率恒等式 | `apparentAlpha_kl_curvature` | `Transport.lean:34` |
| A1 KL 曲率非正 | `kl_curvature_nonpos` | `Transport.lean:90` |
| A2 常数反应级数传质 | `const_order_transport_curvature_nonpos` | `Transport.lean:269` |
| A3 联合凹性 | `unicyclic_logFlux_jointlyConcave` | `Transport.lean:668` |
| A3 耦合曲率恒等式 | `coupled_curvature_identity` | `Transport.lean:2006` |
| A3 耦合曲率非正 | `coupled_curvature_nonpos` | `Transport.lean:2077` |
| A3 单循环实例 | `unicyclic_coupled_curvature_nonpos` | `Transport.lean:2117` |
| A3 无 `hF2` 光滑耦合 | `unicyclic_coupled_curvature_nonpos_of_smooth` / `unicyclic_coupled_curvature_identity_of_smooth` | `Transport.lean:2285` / `:2347` |
| A3 链式展开内部证明 | `hasDerivAt_deriv_logFluxKernel_boundary` / `partialSigma_logFluxKernel_nonneg` | `Transport.lean:1981` / `:1084` |
| 产物堆积带符号边界层 | `product_accumulation_curvature_nonpos`（`logBoundarySigned` / `boundarySlopeSigned` / `coupled_curvature_identity_signed`） | `Transport.lean:2705`（`:2449` / `:2454` / `:2565`） |
| 欧姆降曲率恒等式 | `ohmic_curvature_identity` | `Transport.lean:2757` |
| 欧姆降非正曲率 | `ohmic_curvature_nonpos` | `Transport.lean:2878` |
| 欧姆降单侧保守性 | `ohmic_positive_curvature_implies_kinetic_positive` | `Transport.lean:2904` |
| B1 排斥 Frumkin 负曲率 | `frumkin_repulsive_curvature_neg` | `FrumkinCurvature.lean:160` |
| B1 表观传递系数曲率 | `apparentAlpha_frumkinEC_curvature_neg` | `FrumkinCurvature.lean:183` |
| B2 正曲率充要符号 | `frumkin_curvature_positive_iff` | `FrumkinCurvature.lean:193` |
| B2 QE 精确阈值 | `frumkin_qe_threshold_iff`（别名 `frumkin_threshold_iff`） | `FrumkinCurvature.lean:281` / `:342` |
| B2′ 两步全动力学阈值 | `frumkin_twostep_threshold_iff` | `FrumkinCurvature.lean:485` |
| B2′ $\alpha_1=\alpha_2$ 退化 | `frumkin_twostep_no_positive_curvature_of_eq` | `FrumkinCurvature.lean:550` |
| B2′ 稳态分支 | `twoStepTheta` / `twoStepRate1_eq_twoStepRate2` | `FrumkinCurvature.lean:577` / `:593` |
| B2′ 隐函数 `deriv` | `hasDerivAt_twoStepTheta` / `hasDerivAt_log_twoStepFlux` | `FrumkinCurvature.lean:670` / `:723` |
| B2′ 真实二阶导恒等式 | `deriv2_log_twoStepFlux_eq_twoStepCurvature` | `FrumkinCurvature.lean:856` |
| B2′ 端到端阈值（`deriv`） | `frumkin_twostep_threshold_iff_deriv` | `FrumkinCurvature.lean:879` |
| B2′ 端到端退化（`deriv`） | `frumkin_twostep_no_positive_curvature_of_eq_deriv` | `FrumkinCurvature.lean:959` |
| B3 曲率上界 | `frumkin_curvature_upper_bound` | `FrumkinCurvature.lean:1099` |
| B3 三次下界不等式 | `frumkin_interaction_lower_bound_of_curvature` | `FrumkinCurvature.lean:1178` |
| B3 峰值反演下界 | `frumkin_gamma_lower_bound_of_peak` | `FrumkinCurvature.lean:1209` |
| B3 三次下界单调性 | `frumkinGammaLo_strictMono` | `FrumkinCurvature.lean:1037` |
| C1 表观传递系数 Gibbs 式 | `unicyclic_apparentAlpha_gibbs` | `ReactantOrders.lean:543` |
| C1 反应级数 Gibbs 式 | `unicyclic_reactionOrder_gibbs` | `ReactantOrders.lean:560` |
| C1 反应级数–$\alpha$ 锥 | `unicyclic_order_alpha_coupling` | `ReactantOrders.lean:746` |
| C1 精确恒等式 | `unicyclic_order_alpha_eq_of_const_ratio` | `ReactantOrders.lean:800` |
| C2 选择性斜率恒等式 | `selectivity_slope_eq` | `Selectivity.lean:64` |
| C2 单位电子数包络 | `alphaApp_envelope_unit_n` | `Selectivity.lean:80` |
| C2 一般 $n_i\ge0$ 包络 | `alphaApp_envelope_general` | `Selectivity.lean:209` |
| C2 选择性斜率盒界（单位电子） | `selectivity_slope_box_bound` | `Selectivity.lean:228` |
| C2 一般 $n_i\ge0$ 盒界 | `selectivity_slope_box_bound_general` | `Selectivity.lean:275` |
| C2 一般盒界的 $n_i=1$ 退化 | `selectivity_slope_box_bound_general_unit` | `Selectivity.lean:332` |
| C2 并行曲率方差界 | `parallel_curvature_le_variance_term` | `Selectivity.lean:393` |
| C2 并行路径突破曲率禁区 | `parallel_paths_escape_unicyclic_nogo` | `Selectivity.lean:433` |
| C3 树族响应盒界 | `F_vec_mem_tree_box` | `TreeResponse.lean:195` |
| C3 中心化 logResponse 盒界 | `logResponse_mem_box` | `TreeResponse.lean:232` |
| C3 射线方差恒等式 | `F_vec_ray_hasDerivAt_var` / `F_vec_ray_deriv_eq_variance` | `TreeResponse.lean:315` / `:387` |
| C3 Popoviciu 上界 | `treeVariance_le_popoviciu` / `F_vec_ray_deriv_le_popoviciu` | `TreeResponse.lean:480` / `:503` |
| C3 主导族极限桥接 | `dominant_family_limit_bridge` | `TreeResponse.lean:519` |
| C3 行/列生成元约定 | `isStationary_iff_column` | `CTMCTreeBridge.lean:40` |
| C3 唯一平稳分布（Markov 链树定理） | `markovChainTree` | `CTMCTreeBridge.lean:48` |
| C3 实际中心化对数响应（`HasDerivAt`） | `stationary_response` / `differentiable_stationary_response` | `CTMCTreeBridge.lean:71` / `:94` |
| C3 未中心化射线分数 | `rayScore_hasDerivAt` / `rayScore_bounds` / `rayScore_dominant_limit` | `CTMCTreeBridge.lean:209` / `:224` / `:241` |
| C3 实验排伪 | `c3_excludes_response` | `Statement.lean:83` |
| 复用全 $N$ SI-1 定理 | `AllNSI1.all_N_si1` | `lean/Conjectures/FancherHorowitz/FixedWDAndSI1/AllNSI1.lean:67` |

**C3 口径说明**：`CTMCTreeBridge.lean` 从实际有限态 CTMC 生成元出发（行/列平稳约定等价），由 Markov 链树定理得到唯一归一化平稳分布，并对在控制点邻域内保持平稳的概率曲线证明中心化对数响应的 `HasDerivAt` 导数落在 `responseBox` 内。`rayScore` 在取对数前乘以模型树和 $\sum_k Z_k$，即未中心化分数；其单调性与 Popoviciu 导数界只针对该分数，不等同于中心化的 $\mathrm{d}\ln p_r/\mathrm{d}t$。可直接用于实验排伪的 `c3_excludes_response`（`Statement.lean:83`）使用中心化的 `responseBox`：若测得斜率落在给定图、平稳分布、边敏感度与根所对应的盒外，则不存在满足这些数据的局部平稳有限态 CTMC 能同时给出该平稳分布与斜率。被测体系是否满足线性网络前提，仍需在证明之外另行论证。

复核命令（审计须传入声明的实际定义模块，两条命令分别报告 `19/19` 与 `1/1`）：

```bash
lake build Conjectures.MechanismFalsification.Statement
./scripts/verify_axioms.sh --profile standard_only Conjectures.MechanismFalsification.CTMCTreeBridge \
  columnGenerator columnGenerator_sum columnGenerator_offDiag IsStationary isStationary_iff_column \
  markovChainTree responseBox stationary_response differentiable_stationary_response ray_response \
  singleEdge_response singleEdge_source_antitone barrierDirection barrier_response rayScore \
  rayScore_eq_F_vec rayScore_hasDerivAt rayScore_bounds rayScore_dominant_limit
./scripts/verify_axioms.sh --profile standard_only Conjectures.MechanismFalsification.Statement \
  Conjectures.MechanismFalsification.CTMCTreeBridge.c3_excludes_response
```

---

## 4. 数值验证与文献示范摘要（均直接读取持久化结果）

- **工具**：[`studies/mechanism-falsification/tools/mechanism_falsify/`](tools/mechanism_falsify/) 共 9 文件、4,728 行；CLI `--help`/`--version` 退出码 0，缺失输入退出码 2。
- **Frumkin 反演高精度核对**：精确包络最大绝对误差 `4.01e-11`，三次下界最大绝对误差 `5.00e-11`；$\Gamma_{\min}(m)$ 严格递增；三次下界恒 $\le$ 精确包络（最小余量 `0.2744882982`）；9 组高精度表已收入正文 Table 2。
- **合成 6 场景 CLI 判定**：场景 1、2、6（无噪声）A3/B1/attractive 均 `consistent`；场景 3 为 A3/B1 `falsified`、attractive `requires_interaction_at_least`（$\Gamma_{\mathrm{pt}}=2.690$，$\Gamma_{\mathrm{lo}}=2.550\le2.8$）；场景 4 为 A3/B1 `falsified`；场景 5 为 C1 `falsified`（最大上界违例 `0.770`，120 个违例格点）；场景 5 显式声明零电子步变体返回 C1 `unknown`（前提 `violated`）。
- **Monte Carlo**：场景 1–5 各 30 次（1%/2%/3% 噪声，$B=200$）假阳性 A3/B1 均为 0，场景 3/4/5 召回率均为 1.0；场景 6（2% 噪声、200 次持久化校准）A3=4.0%（8/200，95% Wilson CI [2.04%, 7.69%]）、B1=4.0%（8/200，同 CI）、C1=4.5%（9/200，[2.39%, 8.33%]）、任一家族=7.0%（14/200，[4.22%, 11.41%]）；有限 120 点样本与数据驱动带宽下的渐近校准边界说明已写入正文。
- **3 例文献特征值示范**（`literature_feature_demo`，`raw_curve_digitized=false`，不编造离散点或置信区间）：
  - OER（IrO$_2$/NiFe-LDH）：Tafel 斜率 $\sim30$–$60\to\sim120$ mV/dec，对应 $\alpha(30)=1.972$、$\alpha(60)=0.986$、$\alpha(120)=0.493$，为负曲率，与 A3/B1 一致，不构成排伪；
  - HER 经典 120/40/30 mV/dec：$\alpha=0.493/1.479/1.972$，属不同机理特征值而非单条连续曲线；Volmer 的 C1 锥示范 $p\in[0.493,1.0]$，Heyrovsky/Tafel 因 $\alpha>1$ 超出 C1 前提检查范围返回 `unknown`；
  - CO$_2$RR Cu 流体力学改变 Tafel 斜率：与 A1/A2 传质负曲率项一致，并给出 M7 提醒；未数字化 SI，定量判定为 `not_run`/`unknown`。

---

## 5. 章节与图表页码导读（28 页 `main.pdf`）

| 内容 | 页码 |
|---|---|
| 摘要 / 引言 / 模型、记号与定理清单 | p. 1 / p. 3 / p. 6 |
| 定理 A（曲率 No-Go）/ 定理 B（Frumkin 阈值与反演） | p. 7 / p. 10 |
| 表 1（反演高精度核对）/ 图 1（PDF；`fig2_frumkin_inversion_curve.pdf`） | p. 12 / p. 13 |
| 定理 C（反应级数–$\alpha$ 锥与线性网络）/ 开源诊断与验证 | p. 13 / p. 16 |
| 图 2（PDF；`fig1_tafel_curvature_falsification.pdf`）/ 图 3（PDF；`fig3_order_alpha_cone.pdf`） | p. 18 / p. 20 |
| 信任边界 / 讨论与结论 / 形式化验证与声明对照（表 7–9） | p. 20 / p. 22 / p. 22（表 7–9 为 p. 23、27、28） |

## 6. 三张矢量图

- **图 1** `fig2_frumkin_inversion_curve.pdf`（PDF p. 13）：精确 QE 包络 $\Gamma_{\min}(m)$、闭式三次下界 $\Gamma_{\mathrm{lo}}(m)$、9 个高精度参考点及场景 3 的点估计/保守下界。
- **图 2** `fig1_tafel_curvature_falsification.pdf`（PDF p. 18）：合成地标曲线四列（理想三循环+传质+$R_u$、排斥 Frumkin $g=+2.5$、吸引 Frumkin $g=-2.8$、并行双路径），上排 $\log_{10}j$ 与拟合，下排 $\mathrm{d}\alpha_{\mathrm{app}}/\mathrm{d}E$ 与同时 sup-$t$ 95% 置信带；标注 $M_{\mathrm{low}}$ 与 $\Gamma_{\mathrm{lo}}$。
- **图 3** `fig3_order_alpha_cone.pdf`（PDF p. 20）：无 RDS 反应级数–$\alpha$ 锥相图（C1 联动不等式），含单步参考线、场景 5 轨迹与 95% 置信界、最大违例 `+0.770`。

---

## 7. 归档状态与复现说明

- Lean 4.36 形式化（[`lean/Conjectures/MechanismFalsification/`](../../lean/Conjectures/MechanismFalsification/)，9 模块、6,657 行、310 条源码声明；564 环境常量为历史七模块审计值，`NONSTANDARD=0`）与诊断工具（[`studies/mechanism-falsification/tools/mechanism_falsify/`](tools/mechanism_falsify/)，9 文件、4,728 行）位于公开仓库 [`github.com/FormalChem/FormalChem-Research`](https://github.com/FormalChem/FormalChem-Research)（早期七模块基线于 `cf85a86c` / `f735187d` 合入，新增 `FrumkinEnvelope.lean` 与 `CTMCTreeBridge.lean` 位于当前仓库树；验证套件运行于合入前的工具提交 `fd882184` 并并入 `dac0e55d`）。
- 持久化验证产物位于项目证据目录 `pract2_runs/exp_validation/` 与 `pract2_runs/`（非仓库内路径，正文已按相对目录列明）；从仓库检出复现时，诊断脚本将输出写入用户指定的 `<outdir>`；`lake build Conjectures.MechanismFalsification.Statement` 可复核形式化声明。
- 本次同步未重新运行 `lake build`；公理审计在与本仓库源码一致的已构建产物上运行 `scripts/verify_axioms.sh`（`CTMCTreeBridge` 19/19、`Statement` 1/1），未占用 GPU。
