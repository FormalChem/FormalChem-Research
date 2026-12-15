# RefinedBMV Phase 4A 工程设计计划

- 阶段：4A
- 基线 commit：`885d3a45287c65c1bf67f0f855e7e987937c9c02`
- 工具链：Lean 4.34.1（观测记录见 [lean_version.log](lean_version.log)）
- 构建队列：仓库级脚本 [scripts/build_queue.sh](../../../../scripts/build_queue.sh)
- 数据来源：本文全部数值取自 [PLAN_4A.json](PLAN_4A.json) 与 [certificate_tight_strips.json](certificate_tight_strips.json)。标「实测」者为本目录下 Lean 4.34.1 的直接测量；标「外推」者为在明示假设下由样本换算得到，两者不混用。

## 1. 范围

证书侧的定量结论已由精确整数与有理数算术给出（[certificate_tight_strips.json](certificate_tight_strips.json)，`all_n_proved: true`），覆盖全 $n$ 情形；对应的 Lean 全局定理状态为 `not_run`。4A 的工作是把证书中的每一类定量义务转写为 Lean 4.34.1 下可检查的证明，并在既定内存与时间预算内完成度量。

边界：

1. 不改变证书参数 $N_0=22$、$A=20$、$B=4$、$K_0=392$、$L_0=53$，不改变有限 box 集合与截断判据；参数或 box 集合的变更须另出一份证书。
2. §4 的外推与阶段模型只覆盖 box 乘法、单一前缀收缩与所列算术阶段，不含 strip 全量生成、语义桥接、数据导入与轴向重放。setup 与语义桥接不计入算术外推（`setup_and_semantic_bridge_excluded_from_arithmetic_projections: true`）。
3. 本阶段不声称已达「1 小时内、6 GiB 内完成全量运行」：该状态在 [PLAN_4A.json](PLAN_4A.json) 中记为 `not_established`。

## 2. 已确定的证书数据

### 2.1 参数与计数

| 量 | 值 |
| --- | --- |
| 主变量阶 $N_0$ | 22 |
| 移位参数 $A$、$B$ | 20、4 |
| 保留截断 $K_0$、$L_0$ | 392、53 |
| $\varepsilon$ 定义域 | $[0,\,1/22]$ |
| box 对数 | 10818 |
| box 指标最大值 | $(279,\ 132)$ |
| 负单项式数 | 75439 |
| $\beta$ strip 行数 | 374 |
| $q$ strip 行数 | 48 |
| 耦合 strip 行数（tight） | $\beta$ 214，$q$ 48 |
| 矩形最大 charge | 79212318780192360246665450300 / 79228162514264337593543950336 |

矩形最大 charge 为分子与分母两个十进制整数，逐位给出且未作舍入；其精确比值为 $79212318780192360246665450300 / 79228162514264337593543950336 \approx 0.999800024$，即严格小于 $1$。

### 2.2 有限 box 的阶阶梯

| 次数 | 精度（bit） | 通过点数 |
| --- | --- | --- |
| 16 | 96 | 10130 |
| 20 | 128 | 391 |
| 24 | 128 | 163 |
| 32 | 192 | 123 |
| 48 | 256 | 11 |
| 合计 | — | 10818 |

阶梯通过点数之和 10818 与 `box_pairs` 一致，说明五档次数已覆盖整个有限 box；`remaining_finite_degrees` 为空。

### 2.3 strip 与低阶区域

- 在保留截断处，$16$ 次、$96$ bit 即通过的 strip 行：$\beta$ 106 行、$q$ 18 行；其余行需要更高次数或更高精度（tight 口径下耦合行总数 $\beta$ 214、$q$ 48）。
- 低阶恒等式：box 36 条、$\beta$ 轴向 18 条、$q$ 轴向 5 条。
- 较宽 strip 的对照证书为 [certificate_exact.json](certificate_exact.json)，其 box 对数为 13234；tight 证书为 10818。

### 2.4 截断搜索的地位

截断搜索见 [cutoff_scan_a20_wide.json](cutoff_scan_a20_wide.json)：判据为在精确固定赋值矩形下、保持有限 box 不变，最小化 $K_0+L_0$；搜索保持了 box 集合（`box_set_kept: true`）。该 $K_0$、$L_0$ 在全部移位与 anchor 赋值上的全局最优性未建立（`not_established`）。更高移位的探测记录在 [probe22.json](probe22.json)，更低整数移位的障碍记录在 [strip_leaders_exact.json](strip_leaders_exact.json)。

### 2.5 Python 侧样本（未展开包络）

| 文件 | 次数 | 精度（bit） | 通过 | 未定 |
| --- | --- | --- | --- | --- |
| [dyadic_sample_enclosure_d32.json](dyadic_sample_enclosure_d32.json) | 32 | 128 | 689 | 10 |
| [dyadic_sample_enclosure_d36.json](dyadic_sample_enclosure_d36.json) | 36 | 96 | 699 | 0 |
| [dyadic_sample_enclosure_d36_merged.json](dyadic_sample_enclosure_d36_merged.json) | 36 | 96 | 699 | 0 |
| [dyadic_sample_enclosure_d40.json](dyadic_sample_enclosure_d40.json) | 40 | 96 | 699 | 0 |
| [dyadic_sample_enclosure_d40_p160.json](dyadic_sample_enclosure_d40_p160.json) | 40 | 160 | 699 | 0 |

这五份样本属于 Python 侧的未展开包络检验，不是 Lean 测量；$32$ 次、$128$ bit 一档有 10 个点未定。$36$ 次、$96$ bit 的合并因子样本 `dyadic_sample_enclosure_d36_merged.json` 是该次数的主包络样本（`degree36_primary_enclosure_sample`）。

## 3. Lean 实测结果

全部为本目录下 Lean 4.34.1 的实测值，逐模块证据见 `.olean_bench/*.log`。RSS 为峰值常驻内存，单位 KiB。

| 测量项 | 规模 | 结果 | wall (s) | typecheck (s) | 峰值 RSS (KiB) |
| --- | --- | --- | --- | --- | --- |
| 稀疏因子恒等式整数检验 | 23/23 | pass | 504.73 | 307.672 | 4893072 |
| $q$ chart $r=0$ 整数检验 | 4/4 | pass | 68.62 | 46.0 | 5241656 |
| 符号位注入性引理（`PackedSound`） | 1 | pass | 3.63 | 0.174 | 1577636 |
| 代表性 kernel 公理审计（`AuditMicrobenches`） | 1 | pass | 6.71 | — | 2050832 |
| F1 dyadic 分阶段 | 7/7 | pass | 223.78 | 183.28 | 4591756 |
| F3 dyadic 分阶段 | 7/7 | pass | 208.28 | 177.0 | 5630148 |
| F1/F3 dyadic 夹具展开 | 9/9 | pass | 42.54 | 0.295 | 1599944 |
| F2 $\beta$ 符号乘积 | 7/7 | pass | 174.56 | 140.749 | 3179848 |
| F2 合并 $\beta$ 符号乘积 | 4/4 | pass | 31.06 | 18.0 | 2050296 |
| F2 $q$ 符号乘积 | 5/7 | partial | 109.06 | 84.481 | 2487568 |
| F2 合并 $q$ 符号乘积 | 4/4 | pass | 105.66 | 93.26 | 2826848 |
| F2 符号夹具展开 | 26/26 | pass | 203.19 | 1.001 | 1615688 |
| F2 $q$ 求值（`F2BoxPart0/1`） | 2/2 | pass | 84.54 | 75.2 | 4414056 |
| F2 $q$ 夹具（`F2BoxData`） | 1 | pass | 84.73 | 0.415 | 2019544 |
| F2 高阶低 $q$ 求值 | 3/3 | pass | 11.01 | 3.06 | 1650868 |
| F1 合并因子 dyadic | 1 | pass | 14.22 | 11.7 | 3348532 |
| F3 合并因子 dyadic | 1 | pass | 19.15 | 16.1 | 4751512 |
| F1 合并因子 $36$ 次 | 1 | pass | 18.48 | 16.6 | 3827284 |
| 合并因子夹具展开 | 2/2 | pass | 6.32 | 0.011 | 1582380 |
| 耦合 $\beta$ strip 打包 charge | 1 | pass | 6.53 | 0.465 | 1654408 |
| 耦合 $q$ strip 打包 charge | 1 | pass | 24.63 | 2.8 | 1871220 |

由实测直接读出的几点：

1. 分阶段路线中最重的单模块为 `DyadicStagezzaRows`（126.14 s，RSS 4.379 GiB）与 `DyadicStagezzaHybrid`（64.82 s，RSS 5.3693 GiB）。
2. 夹具展开的 wall 时间远大于 typecheck 时间（如 42.54 s 对 0.295 s），开销在数据导入与解析，不在内核检查。
3. F2 $q$ 求值两个分片合计 84.54 s，而其数据导入 `F2BoxData` 单独为 84.73 s，同一量级；按分片复制求值逻辑时导入成本不可忽略。
4. 符号乘积内部，$\beta$ 一侧由 `BetaFactoredzzaCheck`（55.2 s）与 `BetaFactoredpositiveCheck`（78.95 s）占主体；未合并的 $q$ 符号乘积由 `GapFactoredpositiveCheck`（79.55 s）占主体，其余通过模块均在 13 s 以内。
5. 合并因子后，$\beta$ 符号乘积从 174.56 s 降至 31.06 s。$q$ 符号一侧的 109.06 s 是未合并路线中通过部分模块的累计耗时（5/7，另有 1 个中断、1 个未跑），不能与合并 $q$ 的 4/4 全组 105.66 s 按时长直接比较；合并路线的取舍按 §5.4 第 4 条在两条路径间比较后再定，此处只记录度量。

### 3.1 失败与中断

| 测量项 | 状态 | wall (s) | typecheck (s) | 峰值 RSS (KiB) | exit |
| --- | --- | --- | --- | --- | --- |
| F3 精确未分阶段（`BoxHybrid`） | memory_limit | 27.8 | 24.4 | 5634224 (5.3732 GiB) | 1 |
| F3 dyadic 未分阶段（`DyadicBoxHybrid`） | memory_limit | 37.18 | 31.6 | 5854096 (5.5829 GiB) | 1 |
| F3 合并因子 $36$ 次（`MergedD36BoxHybrid`） | memory_limit | 18.89 | 14.6 | 6034540 (5.755 GiB) | 1 |
| $q$ 符号乘积 `GapFactoredppCheck` | interrupted | 35.17 | — | 2390640 (2.2799 GiB) | — |
| $\beta$ 共享轴字面矩 `SharedAxisPart0` | interrupted | 173.2 | — | 5633320 (5.3724 GiB) | 143 |
| $q$ 共享轴字面矩 `SharedGapPart0` | interrupted | 48.52 | — | 7345856 (7.0056 GiB) | 143 |

未分阶段的 F3 路线在 $16$ 次样本上即被判为 memory_limit；分阶段后可在 5630148 KiB（5.3693 GiB）以内通过 7/7。$q$ 共享轴样本的峰值 7.0056 GiB 已接近 8 GiB 合并上限。

### 3.2 测量口径

RSS 与时间均取自样本切片，不能直接当作全量 box 的规模：

| 样本 | 行/列范围 | 点数 | 次数 | 位宽 |
| --- | --- | --- | --- | --- |
| dyadic box 样本 | $K\in[18,27]$，$L\le 80$ | 699 | 16 | 输入 96 bit，radix 800 |
| 合并因子 dyadic 样本 | $K\in[18,27]$，$L\le 80$ | 699 | 16 | 输入 96 bit，radix 504 |
| 合并因子 $36$ 次样本 | $K\in[18,27]$，$L\le 58$ | 504 | 36 | 输入 96 bit，radix 464 |
| 精确 box 样本 | $K\in[18,27]$，$L\le 80$ | 706 | 16 | radix 1976 |
| 耦合 strip 样本 | $\beta\in[18,27]$，$q\in[5,14]$ | 每行 47 个 Bernstein 控制 | 32 | 输入 32 阶、192 bit jet；轴向比向上舍入至 96 bit；控制与轴向比由 Python 预计算 |
| F2 高阶低 $q$ 样本 | $K\in[275,279]$，$L\le 5$ | 5 | 16 | radix 1768 |
| $\beta$ 符号样本 | $K$ 前缀 $[0,27]$，目标行 $[18,27]$ | — | 16 | radix 744 |
| $q$ 符号样本 | $L$ 前缀 $[0,14]$，目标列 $[5,14]$ | — | 16 | radix 312 |
| 合并 $\beta$ 符号样本 | $K$ 前缀 $[0,27]$，目标行 $[18,27]$ | — | 16 | radix 432 |
| 合并 $q$ 符号样本 | $L$ 前缀 $[0,14]$，目标列 $[5,14]$ | — | 16 | radix 200 |

数值恒等式样本：scale 5184，稀疏项 149732，$q$ chart 项 146747，内层 radix 为 $15,11,19,10,17$，符号 radix 44 bit，外层轴为负 $\beta$ 率分子与负 $q$ 率分子，$q$ chart 的 $r\neq 0$ 部分保持不变。benchmark 移位：主样本 $(21,4)$，F2 高阶样本 $(20,4)$。

## 4. 条件外推

以下全部为同速率外推：以样本实测 wall 时间按规模线性换算到全量，**不是**实测。换算只涉及 box 乘法或单一前缀收缩，不含 strip 全量生成、语义桥接与轴向重放。

| 外推项 | 样本规模 | 全量规模 | 外推 wall (s) | 口径 |
| --- | --- | --- | --- | --- |
| F1 box | 699 点 | 10818 点 | 3463.31 | 未合并因子，点计数 |
| F2 box | 699 点 | 10818 点 | 1308.37 | 点计数 |
| F3 box | 699 点 | 10818 点 | 3223.42 | 点计数 |
| F1 合并因子 box | 699 点 | 10818 点 | 220.07 | 三因子合并，点计数 |
| F3 合并因子 box | 699 点 | 10818 点 | 296.37 | 三因子合并，点计数 |
| F1 合并因子 box | 工作量 32886 | 3241082 | 1401.45 | 行卷积，计入 $\beta$ 前缀与自适应 $q$ 窗口 |
| F1 合并因子 $36$ 次 | 工作量 23954 | 3241082 | 2500.43 | 行卷积，次数 36 |
| F2 box | 810 个稠密列槽 | 13916 | 1452.42 | 按稠密列计 |
| F2 $\beta$ strip 乘积 | 10 行 | 374 行 | 6528.54 | 单 strip 全量，按行 |
| F2 合并 $\beta$ 符号前缀 | 前缀 28 | 392 | 434.84 | 按前缀长度线性 |
| F2 合并 $q$ 符号前缀 | 前缀 15 | 53 | 373.33 | 按前缀长度线性 |

行卷积口径以 $\sum_k (k+1)\cdot(\text{后缀最大所需 } q \text{ 列数})$ 为工作量定义，是唯一计入 $\beta$ 前缀的 box 侧估计：

- F1 合并因子在 $16$ 次下的行卷积外推为 1401.45 s（约 23.4 min），在 $36$ 次下为 2500.43 s（约 41.7 min）。二者构成 F1 box 乘法的串行区间约 23.4–41.7 min。
- 该区间不含 strip 全量生成与语义桥接义务。F2 $\beta$ strip 按行的全量外推为 6528.54 s（约 1.8 h）；合并符号前缀口径为 434.84 s 与 373.33 s。两者口径不同（单 strip 全量逐行，对符号前缀长度线性），不可直接相减取差，strip 侧预算按哪一路线计量须在 §5.4 第 4 条的比较完成后确定。

二工作进程的阶段模型（`two_worker_measured_stage_model`）同样只是模型，不是实测：

| 量 | 值 |
| --- | --- |
| 两进程 wall 估计（$16$ 次） | 1974.8 s（约 32.9 min） |
| 两进程 wall 估计（$36$ 次） | 3073.78 s（约 51.2 min） |
| 源恒等式串行部分 | 573.35 s |
| strip 算术在第二工作进程上 | 1170.62 s |

该模型给出 32.9–51.2 min，仅覆盖所列算术阶段。其假设为：恒等式先于两条算术流完成；box 与 strips 在合并实测内存内并发；线性打包成本可外推至高阶；物理因子初始化、完整轴比重放、最终定理组装与冷导入均不在模型之内。完整 Lean 证明的实际 wall time 未验证（`full_lean_wall_time_verified: false`）。

外推假设与限制（照录，未放宽）：

1. 点计数估计忽略更长的 $\beta$ 前缀。
2. 行卷积估计计入 $\beta$ 前缀与自适应 $q$ 窗口，但假定单位打包整数成本不变。
3. 更高次数、精度重试、语义证明、数据导入与轴向/tail 重放都需要单独标定。
4. 「1 小时、6 GiB 全量运行」的状态为 `not_established`。

## 5. 生产计划

### 5.1 源恒等式

1. 用 `gapL_add` 与实指数加法恒等式规范化四个冻结的实源因子。
2. 逐符号 $(m,r)$ 切片验证打包因子乘积；用支撑与 radix 界证明反扁平化保持单项式加法。
3. 在精确 $\ell_1$ 进位界下应用符号位注入性引理，并对 $r=0$ 的 chart 单独作替换 $(\varepsilon L_q+V)^d$。
4. 把重建的稀疏系数表与 chart 系数表接到实求值上，并在 $392$ 与 $53$ 处验证均匀矩形 charge。

### 5.2 已观测的语义接口

现有 Lean 侧接口与对应义务（`observed_semantic_interfaces`）：

| 接口 | 文件 | 义务 |
| --- | --- | --- |
| 级数 | [FactoredSeriesSound.lean](../lean_alln_interior_core/FactoredSeriesSound.lean) | `jetCauchy_product`、`jet_pos_of_rounded_controls`、`partition_coverage` |
| tail | [BivariateTailSound.lean](../lean_alln_interior_core/BivariateTailSound.lean) | `axis_comparison_tail`、`rectangle_tail`、`beta_strip_tail`、`q_strip_tail` |
| 组装 | [AllNCubicMasterGlue.lean](../lean_alln_interior_core/AllNCubicMasterGlue.lean) | 接口 `InteriorTaylorCertificate 22 20 4`，最终定理 `all_n_of_taylor_certificate 22 20 4` |

中间次数的前提由 `omega` 从 $22\le n$ 与 $n<22$ 消去。

### 5.3 算术路线选择

F1 加每分支三个合并因子在可比的 699 点切片上 wall 时间与 RSS 均最低，作为主路线。F3 保留用于批量规模实验，F2 的分组 $q$ 求值作为第二选择。

### 5.4 box 与 strips 的实施顺序

1. 在各 claim 之间复用输入因子与符号投影级数。
2. 把 $q$ 平坦的 $U_b$ 因子合并为 $G=Z_4 U_b$ 与 $H=U_a U_b$；正分支为 $G^2 H$，两侧因此各含三个输入 dyadic 因子。
3. 耦合 Bernstein strip charge 以符号打包比较验证；每条不同的解析轴向比单独验证。
4. $q$ 方向用分组 Taylor 求值与 $\beta$ 符号级数；高阶实现先比较直接因子乘积与共享稀疏 $\beta$ 轴收缩两条路径再定。$q$ strip 交换轴向，$q$ chart 只在 $\beta$ strip 一侧使用。
5. $\varepsilon$ 系数取精确或 dyadic 形式，按符号位分片并作有界中间截断；解析舍入与 tail 误差由非负 majorant 保留并认证。
6. 分支精度剖面用分组证明重放；在全量构建前先检查高阶角落与 $48$ 次下的 kernel。
7. 收拢低阶消失区，并用整 Taylor 展开加上矩形、strip 与有限 box 的并集完成覆盖。
8. 把 $n\ge 22$ 的 `trace_comparisons_of_uniform_interior` 与已冻结的全 $d$ 有限结论合并。

### 5.5 执行配置

| 项 | 配置 |
| --- | --- |
| 工作进程一 | `worker_one` |
| 工作进程二 | `worker_two` |
| 共享构建队列并发作业 | 1 |
| 每进程 Lean 线程 | 1 |
| 合并内存上限 | 8 GiB |
| 单模块峰值目标 | 6 GiB |

并行仅限已实测、且 RSS 上限之和落在 8 GiB 共享预算内的模块同时运行；重的恒等式分片与 jet 分片单独运行。

数值重放按 [PLAN_4A.json](PLAN_4A.json) 的 `parallel_numeric_replay` 执行：因子平面只物化一次；每个乘积阶段共享已验证输入，把互不相交的输出 $\beta$ 行带分给两个工作进程；对一个输出行带只认证所需的 $q$ 前缀包络。

### 5.6 依赖分层

| 层 | `worker_one` | `worker_two` |
| --- | --- | --- |
| 独立基础 | `Phase4ASourceFactors`、`Phase4APackedSeries` | `Phase4ATaylorSound`、`Phase4ATailBounds` |
| 逐切片源恒等式与通用包络 | `Phase4ASparseR0/R2/R4/R6/R8` | `Phase4ASparseR1/R3/R5/R7/R9` |
| 独立证书分片 | 工作进程一的 box 分片、`Phase4AUniformBetaRows` | 工作进程二的 box 分片、`Phase4AQChart`、`Phase4AUniformQColumns`、`Phase4AUniformRectangle` |
| 组装 | `Phase4ACoverage`、`InteriorTaylorCertificate 22 20 4`、`all_n_of_taylor_certificate 22 20 4` | kernel 公理审计与最终实测资源审计 |

### 5.7 分片

- box 分片共 66 个，点数合计 10818，两个工作进程各 33 个：$16$ 次 55 个（96 bit）、$20$ 次 6 个（128 bit）、$24$ 次 3 个（128 bit）、$32$ 次 1 个（192 bit）、$48$ 次 1 个（256 bit）。$48$ 次分片仅含第 18 行、11 点。
- $\beta$ strip 按阶分 38 片：$[18,27],[28,37],\dots,[378,387],[388,391]$，合计 374 行。
- $q$ strip 按阶分 5 片：$[5,14],[15,24],[25,34],[35,44],[45,52]$，合计 48 行。

## 6. 复现

| 目的 | 命令 |
| --- | --- |
| 精确 Python 证书 | `bash reproduce_python.sh` |
| 稀疏恒等式 | `bash reproduce_lean.sh identity` |
| 推荐算术路线 | `bash reproduce_lean.sh merged` |
| 完整变体算术 | `bash reproduce_lean.sh series` |
| 推荐 strip 算术 | `bash reproduce_lean.sh strips` |

脚本见 [reproduce_python.sh](reproduce_python.sh)、[reproduce_lean.sh](reproduce_lean.sh)；Lean 侧经共享构建队列串行执行，与 §5.5 的并发与内存配置一致。

## 7. 作废证据

[dyadic_sample_enclosure.log](dyadic_sample_enclosure.log) 的早期间接界遗漏了各因子的整数缩放分母，其符号计数不得引用。$32$ 次样本中 10 个未定点见 [dyadic_sample_enclosure_d32.json](dyadic_sample_enclosure_d32.json) 的 `inconclusive` 字段，不构成反例。

## 8. 开放义务

以下条目在 [PLAN_4A.json](PLAN_4A.json) 中的状态均未被本计划改动，列此以免与已完成测量混淆：

| 义务 | 状态 |
| --- | --- |
| 证书对应的 Lean 全局定理 | `not_run` |
| $K_0$、$L_0$ 在所有移位与 anchor 赋值上的全局最优性 | `not_established` |
| F1 精确未分阶段（`BoxPackedRows`） | `not_run` |
| F1 dyadic 未分阶段（`DyadicBoxRows`） | `not_run` |
| F2 $q$ 符号乘积（5/7 通过，`GapFactoredppCheck` 中断，`GapFactorednegativeCheck` 未跑） | `partial` |
| $\beta$ 共享轴字面矩（`SharedAxisPart0` 中断，`SharedAxisPart1` 未跑） | `interrupted` / `not_run` |
| $q$ 共享轴字面矩（`SharedGapPart0` 中断，`SharedGapPart1` 未跑） | `interrupted` / `not_run` |
| 高阶与高 $q$ 联合 tile | `not_run` |
| 全 box 符号与 strip tail 的 kernel 证明 | `not_run` |
| 1 小时、6 GiB 全量运行 | `not_established` |
| 更高次数、精度重试、语义证明、数据导入、轴向与 tail 重放的时间预算 | 未标定 |
