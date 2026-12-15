# 精细 Bessis–Moussa–Villani 下界：Phase 4A 全 $n$ 全维三次主定理的机检证明

## 0. 范围、增量界定与证据分级

本报告记录 Phase 4A 的成果：在 Lean 4.34.1 下给出**无条件**的全 $n \ge 1$、全维三次精化 BMV 主定理

$$\forall\, n \ge 1,\quad \forall\, d \in \mathbb{N},\quad (E_{n,3}) \wedge (L_{n,3}) \wedge (L_{3,n}),$$

零 `sorry`、零 `native_decide`，公理闭包限于 Lean 标准三公理。

**增量界定。** 本报告全部内容构建在提交 `885d3a45287c65c1bf67f0f855e7e987937c9c02`（Phase 3）之上，为纯增量交付。判据不是整体 `git diff --stat` 为空（新提交本就会新增文件），而是相对 `885d3a45` 不存在对既有跟踪文件的任何修改、删除与重命名：

```bash
git diff --no-renames --diff-filter=MDCR 885d3a45..HEAD --stat
```

该命令输出为空，即 `Papers/` 及 Phase 1–3 目录 `lean/`、`lean_alln/`、`lean_alln_finite/` 零改动。新增内容全部为此前未跟踪的目录与文件：本阶段的 `phase4a_design/`、`lean_alln_interior_core/`、`lean_alln_sparse/`、`lean_alln_box/`、`lean_alln_master/` 五个目录，以及同一分支提交内并行推进的一般阶前沿 `general_m_frontier/` 与 `general_m_frontier_r2/` 至 `general_m_frontier_r7/` 七个目录和 `REPORT_GENERAL_M.md`（第 4 节索引）。`lean/`、`lean_alln/`、`lean_alln_finite/` 三个 Phase 1–3 目录只被读取与引用，未被写入。

前序数学表述与三层证明边界见 [REPORT.md](REPORT.md) 第 0–3 节；Phase 2 的全维结果见 [REPORT_PHASE2.md](REPORT_PHASE2.md)；Phase 3 的零中心分支、$1 \le n \le 21$ 有限前沿与等级 B 全 $n$ 证书见 [REPORT_PHASE3.md](REPORT_PHASE3.md)。本报告只叙述增量，衔接处引用而不复述。设计蓝图为 [phase4a_design/PLAN_4A.md](phase4a_design/PLAN_4A.md)（数据源为同目录 `PLAN_4A.json`）。

**证据分级。** 沿用前序报告的两级口径，本阶段两种等级都有，且全部机器验证结论均为 A 级：

- **等级 A：Lean 4.34.1 机器验证。** 给出模块路径、定理名、精确类型签名、`#print axioms` 传递闭包与编译/审计资源实测。
- **等级 B：精确整数或有理数 Python 证书。** 证书侧的定量数据（`certificate_tight_strips.json`，`all_n_proved: true`）在 Phase 3 中已是 B 级；Phase 4A 的工作正是把这些定量义务逐项转写为 A 级证明。等级 B 的数据在本报告中只作为参数来源出现，不计入任何 Lean 定理计数。

独立重放确认四份核心目标文件 SHA-256 逐字匹配，且相对 `885d3a45` 的既有跟踪文件零修改、零删除、零重命名（判据同第 0 节，`--diff-filter=MDCR` 为空）。库内最新一次 `--audit` 重放记录于 `lean_alln_master/verification.log:111–158`：`AllNCubicMasterSpec` 构建 664.47 s、峰值 5,853,652 KiB，`verify_axioms.sh` 775.28 s、进程树峰值 6,177,680 KiB，日志末尾 `PASS: 6 declaration(s)`；重放前后的 `.olean` 摘要不变，`AllNCubicMaster.olean` 仍为 `5b8fbb8e…d7dd17`，`AllNCubicMasterSpec.olean` 为 `41cf0f89…e3cfc`。六项声明的公理闭包严格限于 `[propext, Classical.choice, Quot.sound]`；全量 14,536 个 box `.lean` 与 2 个 master `.lean` 的禁用构造扫描零命中（box 中 2 处 `partial` 为 `BoxRowLiteral.lean:7` / `BoxFlatRowLiteral.lean:6` 的 `private partial def` 文法宏辅助函数，不参与证明项），并用独立 Python 复算验证 `|phase4aBoxPairs| = 10,818` 且越界成员为 0。冻结语句模块 `AllNCubicMasterSpec.lean` 由实现方编写，终审方已在隔离环境对照 `Foundation.lean` 原始定义复核类型等价。

**本阶段不声称的事项。** 截断参数 $K_0 = 392$、$L_0 = 53$ 在全部移位与 anchor 赋值上的**全局最优性未建立**（`PLAN_4A.json` 记为 `not_established`）；本阶段不声称「1 小时内、6 GiB 内完成全量运行」这一状态（同为 `not_established`）；不改变任何证书参数、有限 box 集合或截断判据。

---

## 1. 旗舰成果：全 $n \ge 1$ 全维三次精化 BMV 无条件定理

### 1.1 六项经公理审计的定理

以下六项声明全部定义于模块 `lean_alln_master/AllNCubicMaster.lean`（命名空间 `RefinedBMV.AllNCubic`），由 `lean_alln_master/verify.sh` 调用 `./scripts/verify_axioms.sh` 逐项核验存在性、模块来源、精确签名与公理闭包，日志末尾记录 `PASS: 6 declaration(s)`。签名照录源码：

```lean
theorem phase4a_lcut_eq : phase4aLcut = phase4aBoxLcut
theorem phase4a_kcut_eq : phase4aKcut = phase4aBoxKcut

theorem refinedBMV_all_n_cubic_unconditional :
    ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ),
      ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n

theorem conjectureE_all_n_allDim_cubic (n d : ℕ) (hn : 1 ≤ n) : ConjectureE d n 3
theorem conjectureL_all_n_allDim_cubic (n d : ℕ) (hn : 1 ≤ n) : ConjectureL d n 3
theorem conjectureL_all_m_allDim_cubic (m d : ℕ) (hm : 1 ≤ m) : ConjectureL d 3 m
```

后三项是主定理的三个分量：$(E_{n,3})$、$(L_{n,3})$ 与对换后的 $(L_{3,n})$。三项均不含除 `1 ≤ n`（或 `1 ≤ m`）之外的任何假设，$d$ 为任意自然数，即任意维数。

主定理的证明体只有一行，把义务全部交给证书：

```lean
theorem refinedBMV_all_n_cubic_unconditional :
    ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ),
      ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n :=
  all_n_of_taylor_certificate 22 20 4 (by decide) (fun n h1 h2 => by omega) phase4aCertificate
```

### 1.2 与 `Foundation.lean` 的定义链条

定理陈述中的 `ConjectureE`、`ConjectureL` 是 Phase 1 冻结的定义，本阶段未改写：

- [lean/Foundation.lean:33](lean/Foundation.lean#L33)：`ConjectureE (d n m : ℕ) : Prop` 定义为对一切 $d \times d$ 复矩阵 $A \succeq 0$、$B \succeq 0$，有 $\operatorname{Re}\operatorname{Tr}\big((A^{n/m}B)^m\big) \le \operatorname{Re}\operatorname{Tr}$ 的词平均 `wordAvg n m A B`。
- [lean/ArakiLiebThirring.lean:14](lean/ArakiLiebThirring.lean#L14)：`ConjectureL (d n m : ℕ) : Prop` 定义为对一切 Hermitian $\alpha, \beta$，有 $\operatorname{Re}\operatorname{Tr} e^{n\alpha + m\beta} \le \operatorname{Re}\operatorname{Tr}$ 的词平均 `wordAvg n m (exp α) (exp β)`。

由此 $(L_{3,n})$ 正是 `ConjectureL d 3 n`。全维情形下它确实由对称性引理换取，[lean/ExtremeWalk.lean:614](lean/ExtremeWalk.lean#L614) 给出：

```lean
theorem conjectureL_allDim_3_n_of_rect_nonneg (n : ℕ) (hn : 1 ≤ n) (h : RectNonneg n) (d : ℕ) :
    ConjectureL d 3 n := conjectureL_symm (conjectureL_allDim_m3_of_rect_nonneg n hn h d)
```

即 `ConjectureL d 3 n` 取自 `conjectureL_symm` 作用于 `conjectureL_allDim_m3_of_rect_nonneg`。这一换取成立的依据是：后者对任意 Hermitian $\alpha, \beta$ 一致成立，其陈述只通过线性组合 $n\alpha + 3\beta$ 与 `wordAvg` 的运行次序区分两个自变量；`conjectureL_symm`（[lean/ArakiLiebThirring.lean:20](lean/ArakiLiebThirring.lean#L20)）的证明就是 `rw [add_comm, wordAvg_symm]` 后对调两个 Hermitian 假设，故 $(n,3)$ 的结论与 $(3,n)$ 的结论互为直接推论。

本阶段主定理三元组的第三分量 `conjectureL_all_m_allDim_cubic` 与另外两个分量走的是同一条换位路线，并不存在一条绕过对称步骤的独立来源。按 $n$ 分开看：$n \le 21$ 的有限前沿在 [lean_alln_finite/AllNCubicFiniteFrontier.lean:42](lean_alln_finite/AllNCubicFiniteFrontier.lean#L42) 取 `ConjectureL d 3 n`，$n \ge 22$ 的一致内部边界在 [lean_alln/AllNCubicBoundary.lean:42](lean_alln/AllNCubicBoundary.lean#L42) 取同一结论，两处都调用 [lean/ExtremeWalk.lean:614](lean/ExtremeWalk.lean#L614) 的 `conjectureL_allDim_3_n_of_rect_nonneg`；该定理的实现（[lean/ExtremeWalk.lean:615](lean/ExtremeWalk.lean#L615)）正是把 `conjectureL_symm` 作用于 `conjectureL_allDim_m3_of_rect_nonneg`。因此 $(L_{3,n})$ 在两个 $n$ 分支上都由同一条对称性换取得到。

**证明链的四段。** 从证书到上述定义共四步，每步都是已有定理，本阶段只补最后一步的实例化：

1. `phase4aCertificate : InteriorTaylorCertificate 22 20 4`（`AllNCubicMaster.lean`）把全部定量义务打包为一个结构：物理归一化 `scale`、级数表示 `represents`、低阶消失 `vanish`、矩形 `rectangle`、$\beta$ 条带 `betaStrip`、$q$ 条带 `qStrip` 与有限 box `box` 七类字段。
2. `interior_of_certificate`（[lean_alln_interior_core/AllNCubicMasterGlue.lean:34](lean_alln_interior_core/AllNCubicMasterGlue.lean#L34)）用 `partition_coverage` 把六类区域合并为对全部 Taylor 指标的系数非负性，再由 `entire_nonneg` 得到 `0 ≤ uniformInteriorSquare e he.1 β q`。
3. `trace_comparisons_of_uniform_interior`（[lean_alln/AllNCubicBoundary.lean:35](lean_alln/AllNCubicBoundary.lean#L35)）把内部正方形的非负性与零中心分支 `mixedDerivNonpos_zeroCenter_all_n` 合成 `mixedDeriv_of_branches`，经 `rect_nonneg_of_deriv_nonpos` 得到三条迹不等式，落回 `ConjectureE` / `ConjectureL`。
4. `all_n_of_taylor_certificate`（[lean_alln_interior_core/AllNCubicMasterGlue.lean:43](lean_alln_interior_core/AllNCubicMasterGlue.lean#L43)）按 $n$ 分三段：$n \le 21$ 交给 Phase 3 已机检的有限前沿（`AllNCubicFinite.conjectureE_allDim_m3_le_21` 等三项，[lean_alln_finite/AllNCubicFiniteFrontier.lean:70](lean_alln_finite/AllNCubicFiniteFrontier.lean#L70)）；$22 \le n < N$ 交给调用方提供的中间分支（本实例中该区间为空，前提由 `omega` 从 $22 \le n$ 与 $n < 22$ 消去）；$n \ge N$ 由内部证书与 $\varepsilon = 1/n \in (0, 1/N]$ 处理。

第 3 步中的 $\varepsilon$ 区间端点由 `omega` 与 `inv_anti₀` 从 $n \ge 22$ 直接给出，`inv_pos` 给出正性。证书端的定义域按 [lean_alln_interior_core/FactoredSeriesSound.lean:8](lean_alln_interior_core/FactoredSeriesSound.lean#L8) 的定义

```lean
abbrev InRange (N : ℕ) (e : ℝ) := 0 < e ∧ e ≤ 1/(N:ℝ)
```

是半开区间 $0 < \varepsilon \le 1/22$，而不是闭区间 $[0, 1/22]$：下端严格正来自 $\varepsilon = 1/n$ 与 $n \ge 1$，上端 $\varepsilon \le 1/22$ 与整数指标 $n \ge 22$ 等价。因此 $n = 22$ 本身（$\varepsilon = 1/22$）包含在内，$n = 21$ 不包含；两段覆盖在 $n = 21$ 与 $n = 22$ 之间既无重叠义务也无空隙。

### 1.3 四层模块全景

| 层 | 目录 | 规模 | 经审计导出 | 实测（wall / 峰值 RSS） | 公理集 | 复核 |
| :--- | :--- | :--- | :---: | :--- | :--- | :--- |
| 语义核心 | [lean_alln_interior_core/](lean_alln_interior_core/) | 4 个模块 | 43 | 构建合计 512.06 s；审计合计 636.85 s；进程树峰值 5,494,648 KiB（5.240 GiB） | 三公理 | `acceptable` |
| 稀疏恒等式、消失、矩形与条带 | [lean_alln_sparse/](lean_alln_sparse/) | 6,298 个 `.lean` 文件 | 7 | 顶层 `Phase4ASparse` 318.30 s；整目录累计 34,410 s；进程树峰值 6,168,100 KiB（5.88 GiB） | 三公理 | `acceptable` |
| 合并因子有限 box | [lean_alln_box/](lean_alln_box/) | 14,481 个根 `.lean` 文件，传递闭包 14,102 个模块 | 3 | 构建 517.30 s；审计 561.39 s；顶层构建/审计进程树峰值 5,083,916 / 5,444,492 KiB；并行批次最高通过峰值 7,361,628 KiB（7.02 GiB） | `{propext, Quot.sound}`、`{propext}`、三公理 | `acceptable` |
| 主定理组装 | [lean_alln_master/](lean_alln_master/) | 2 个 `.lean` 文件（1 个定义 + 6 个定理） | 6 | 构建 695.71 s（峰值 6,266,132 KiB）；spec 构建 664.47 s（峰值 5,853,652 KiB）；审计 775.28 s（进程树峰值 6,177,680 KiB） | 三公理及子集 | `acceptable` |

四层的分工是严格的单向依赖：`interior_core` 提供结构与语义引理，`sparse` 与 `box` 各自认证不相交的系数区域并共用同一份截断表定义，`master` 只做实例化、桥接与组装。任何一层的失败都不会被其他层的通过掩盖，因为 `master` 的 `box` 字段必须消费 `box` 层的 `phase4a_box_nonneg`，而该字段的边界形状又由桥接定理对齐到 `sparse` 层的 `phase4aLcut` / `phase4aKcut`（见 2.4 节）。

---

## 2. 关键架构突破

### 2.1 阈值由 $N_0 = 36$ 压低至 $N_0 = 22$

Phase 3 的第 4.1 节把升级为 A 级的唯一缺口定位为「$c > 0$、$n \ge 36$ 的内部证书」，并给出该缺口的实测代价：盒式符号检查 16,272 个位置、$\beta$ 条带 462 行、$q$ 条带 110 行、矩形 75,439 个负单项式；按逐位置重放 $(18,13)$ 的 92 模块收缩（类型检查 94.93 s）外推，仅收缩一项即需约 429 串行小时。同期证书侧的统一阈值是 `uniform_N0 = 36`（$\varepsilon \le 1/36$），这意味着 $1 \le n \le 35$ 的每个整数都还需要一份有序次数证书，其外推为 73.0 至 137.9 分钟（两种幂律校准），且不含带边界工作。

Phase 4A 的取舍是把统一阈值降到 $N_0 = 22$。三项后果合起来使剩余有限次数归零：

1. **覆盖下界与已机检前沿首尾相接。** 证书定义域为 $0 < \varepsilon \le 1/22$（`InRange 22 ε`，半开区间，见 1.2 节），即 $n \ge 22$；$1 \le n \le 21$ 由 Phase 3 的 `lean_alln_finite` 前沿无条件覆盖。两者在 $n = 21/22$ 处既无重叠义务，也无空隙，中间分支前提退化为空集。
2. **有限次数清单为空。** 证书 `certificate_tight_strips.json` 的 `remaining_finite_degrees` 为空，box 阶阶梯五档的通过点数之和 10,130 + 391 + 163 + 123 + 11 = 10,818 与 `box_pairs` 完全一致，说明五档次数已覆盖整个有限 box，不存在需要再次数证书的残留位置。
3. **逐位置重放被单一证书取代。** 429 串行小时的估计来自「对每个位置重放一次完整收缩」的朴素策略。4A 改为固定 $(N_0, A, B) = (22, 20, 4)$ 的单一 Taylor 证书，逐位置的收缩被盒点、条带与矩形三类打包义务替代（2.2、2.3 节），每项义务在 Lean 中是一次 `decide + kernel` 的整数比较，而不是一次符号重放。

参数不再变动的后果也应照实说明：阈值降低并非免费，$N_0$ 越小则 $\varepsilon$ 区间越宽，矩形的充电比与条带的截断需求都会上升，因此 $N_0 = 22$ 是与 $K_0 = 392$、$L_0 = 53$、$A = 20$、$B = 4$ 一起被同一份证书固定下来的。

### 2.2 耦合 Bernstein 条带紧化：盒点由 13,654 降至 10,818

Phase 4A 设计早期的证书（`certificate22_baseline.log`，矩形起点 $(480, 115)$）给出的有限 box 为 13,654 个点；较宽的对照证书 `certificate_exact.json` 为 13,234 个点。紧化后的 `certificate_tight_strips.json` 把 box 降到 **10,818** 个点，矩形起点降到 $(392, 53)$，box 指标最大值 $(279, 132)$。紧化的杠杆是把 $\beta$ 与 $q$ 两条条带**耦合**起来选截断：条带不再是两条独立的阶梯函数，而是在保持 box 集合不变的前提下联合收紧（`cutoff_search/box_set_kept: true`），耦合后 $\beta$ 条带 214 行、$q$ 条带 48 行（未耦合口径下 $\beta$ 374 行、$q$ 48 行）。在保留截断处，degree 16 / 96 bit 即通过的条带行为 $\beta$ 106 行、$q$ 18 行，其余行需要更高次数或更高精度。

紧化的代价是矩形判据的充电比逼近 1：

$$\frac{79212318780192360246665450300}{79228162514264337593543950336} \approx 0.999800024 < 1 .$$

该比值逐位给出、未作舍入，仍严格小于 $1$，故矩形判据在 $\varepsilon \in (0, 1/22]$ 的全部取值上一致成立，而非逐点验证。这同时说明 $K_0 = 392$、$L_0 = 53$ 已接近该证明策略的边界，不再有相当于 Phase 3 宽矩形下约 $21\%$ 的余量；这也是本阶段不宣称截断参数全局最优的原因：余量已被用尽，而用尽余量与「已证最优」是两件事。

box 阶阶梯的分布同时说明了为什么不能只靠提高次数解决问题：

| 次数 | 精度（bit） | 通过点数 |
| :---: | :---: | ---: |
| 16 | 96 | 10,130 |
| 20 | 128 | 391 |
| 24 | 128 | 163 |
| 32 | 192 | 123 |
| 48 | 256 | 11 |
| 合计 | — | 10,818 |

93.7% 的点在 16 次、96 bit 下即可判定，只需 11 个高阶角点需要 48 次、256 bit。box 层的分片因此按次数而非按行数划分，两个工作进程各 33 片（$16$ 次 55 片、$20$ 次 6 片、$24$ 次 3 片、$32$ 次 1 片、$48$ 次 1 片，$48$ 次那一片只含第 18 行、11 点）。

### 2.3 合并 $q$ 无关因子的 F1 打包与按 $\beta$ 行反射

正分支的因子分解把 $q$ 平坦的两个因子并入：

$$G = Z_4 U_b,\qquad H = U_a U_b,\qquad \text{正分支} = G^2 H .$$

合并后每条分支只含三个输入 dyadic 因子，而不再是四个。实测收益集中在符号乘积一侧：$\beta$ 符号乘积由 174.56 s 降至 31.06 s（合并前主体为 `BetaFactoredzzaCheck` 55.2 s 与 `BetaFactoredpositiveCheck` 78.95 s；合并后主体为 `MergedBetaFactoredpositiveCheck` 15.81 s），峰值 RSS 由 3,179,848 KiB 降至 2,050,296 KiB。$q$ 侧未合并路线的 109.06 s 是 5/7 通过模块的累计（另有 1 个中断、1 个未跑），合并路线 4/4 全组为 105.66 s，两者口径不同，不能按时长相减，本报告只并列记录。

**分阶段算术是内存约束下的必要条件，而非优化。** 未分阶段的 F3 路线在 16 次样本上即被判为 `memory_limit`（5,632,656 KiB，5.3732 GiB）；分阶段后同一算术在 7/7 通过，峰值 5,630,148 KiB（5.3693 GiB）。合并因子的 36 次未分阶段同样被判 `memory_limit`（6,034,540 KiB，5.755 GiB），而 F1 合并因子 36 次分阶段后 18.48 s 通过、峰值 3,827,284 KiB。逐模块的常驻内存由 `limit_rss.py` 采样进程树控制，cgroup 侧设 `MemoryMax` 并统一带 `MemorySwapMax=0`。四层的限额并非同一组常数，按各目录 `verify.sh` 的实测配置记录如下：

| 目录 | `MemoryMax` | 进程树 RSS 采样上限 |
| :--- | :--- | :--- |
| `lean_alln_interior_core/` | 3,850M | 5,850 MiB |
| `lean_alln_sparse/` | 常规模块 4,350M；特殊批次 5,100M；大导入单模块至多 4,000M；审计至多 3,650M（独立运行 `check.sh` 时默认 3,750M） | 常规 5,950 MiB；大导入 6,200 MiB；审计 5,900 MiB |
| `lean_alln_box/` | 默认 4,650M；大导入 3,400M；并行批次 3,000 / 3,350 / 4,100 / 5,350M | 单模块构建 6,080 MiB；并行批次 7,200 MiB；审计进程树 6,528 MiB（Lean 6,080 MiB） |
| `lean_alln_master/` | 构建与 spec 均为 5,350M；审计 5,000M | 7,200 MiB |

差异来自导入形态而非证明规模：`sparse` 与 `box` 的单模块在导入本地对象时，cgroup 需要为映射页与内核数据同时留出空间，故 `box` 的并行批次把采样上限抬到 7,200 MiB，而 `master` 只有两个模块，固定 7,200 MiB 即可。

**页回收。** box 目录的 14,102 个闭包模块使导入成为主导成本：构建 wall 517.30 s 中，用户态仅 14.58 s、内核态 108.80 s，typecheck 段为 299 ms 量级，其余是读取 `.olean`。构建前后对本地对象与导入缓存执行 `POSIX_FADV_DONTNEED`，使每个 scope 只回收自己的映射页，从而在共享只读导入缓存的前提下把每个构建的常驻内存压在 8 GiB 内。

**实测口径的限定。** 全部通过批次中进程树采样峰值最高处记录于 `lean_alln_box/verification.log:514285`：批次 `040-04-zz-shared-41To108-z-proof` 的通过峰值 `7,361,628 KiB`（7.02 GiB），对应的并行采样上限为 7,200 MiB（7,372,800 KiB），仍低于 8 GiB 单构建限。作为对照，`master` 的构建与审计峰值为 6,266,132 KiB / 6,177,680 KiB，`box` 顶层 `Phase4ABox` 的构建与审计峰值为 5,083,916 KiB / 5,444,492 KiB。可见全局最高值来自并行批次而非顶层目标，不能把 6,266,132 KiB 当作 box 各批次的上界，也不能认为四层共用同一采样上限。收尾阶段三个 scope 并发的采样峰值为 14,439,360 KiB，该数是多进程并发口径，不是单构建口径，本报告不把它与「单构建 < 8 GiB」相提并论。构建队列的并发作业数、每进程 Lean 线程数与 lake 预算在本阶段全部为 1，因此上述 wall 时间是可复现的串行值，而不是多核加速值。

### 2.4 四层分离与截断表的外延相等桥接

四层分离之所以成立，是因为截断表 `lcut`、`kcut` 在 `sparse` 与 `box` 两层各有一份定义：`sparse` 层的 `phase4aLcut` / `phase4aKcut`（[lean_alln_sparse/Phase4ACutoffs.lean](lean_alln_sparse/Phase4ACutoffs.lean)）用于陈述条带义务，`box` 层的 `phase4aBoxLcut` / `phase4aBoxKcut`（[lean_alln_box/Phase4ABox.lean](lean_alln_box/Phase4ABox.lean)）用于陈述 box 成员关系。若两张表不一致，`master` 的 `box` 字段就会在一个比 `box` 层已证形状更大的区域上被要求成立——这正是此前无法直接合并的原因。

桥接由两条定理完成，均为 `decide + kernel` 的有限表比较再接 `funext`：

```lean
theorem phase4a_lcut_eq : phase4aLcut = phase4aBoxLcut   -- 374 个条目，K ∈ [18, 391]
theorem phase4a_kcut_eq : phase4aKcut = phase4aBoxKcut   --  48 个条目，L ∈ [5, 52]
```

两表在 $K < 18$ 与 $L < 5$ 时均取 $0$；在表范围之外两表均经 `Array.getD 0` 退化为 $0$。因此 `funext` 后的分支证明只需处理表内区间与其余全零两个情形，第二分支以 `rfl` 收尾。叠加上 `box` 层的

```lean
theorem phase4a_box_membership (k l : ℕ) :
    (k,l) ∈ phase4aBoxPairs ↔ finiteBox 18 5 31 392 53 phase4aBoxLcut phase4aBoxKcut k l
```

后，有限 box 的**枚举**与有限 box 的**判据**成为同一个集合：左侧是 Python 生成的 10,818 对点的显式列表，右侧是证明中使用的阶梯判据。`phase4a_box_pair_count` 断言该列表长度恰为 10,818，`boxCutoffBounds` 私有引理给出 `lcut k ≤ 133`、`kcut l ≤ 392` 这两个界，使成员关系在判据方向上有界，避免 `getD 0` 在越界处把点误纳入。

`master` 的 `box` 字段随后只需一次 `rw [phase4a_lcut_eq, phase4a_kcut_eq]`，就把 `box` 层证明的坐标换成 `sparse` 层的坐标，再调用 `phase4a_box_nonneg`。

---

## 3. 公理审计与复现

### 3.1 公理闭包

`./scripts/verify_axioms.sh` 对每项导出声明执行定理存在性、模块来源与精确类型签名核验，再以 `#print axioms` 计算传递闭包。全部经审计声明的原始公理集合只出现三个标准公理，无 `sorryAx`、无 `Lean.ofReduceBool`、无 `Lean.trustCompiler`：

| 目录 | 审计声明数 | 公理集合 |
| :--- | ---: | :--- |
| `lean_alln_interior_core/` | 43 | 全部 `[propext, Classical.choice, Quot.sound]` |
| `lean_alln_sparse/` | 7 | 全部 `[propext, Classical.choice, Quot.sound]` |
| `lean_alln_box/` | 3 | `phase4a_box_membership` 为 `[propext, Quot.sound]`；`phase4a_box_pair_count` 为 `[propext]`；`phase4a_box_nonneg` 为 `[propext, Classical.choice, Quot.sound]` |
| `lean_alln_master/` | 6 | 见下表 |

`lean_alln_master/` 的逐项结果（日志第 101–106 行）：

| 声明 | 公理集合 |
| :--- | :--- |
| `phase4a_lcut_eq` | `[propext, Quot.sound]` |
| `phase4a_kcut_eq` | `[propext, Quot.sound]` |
| `refinedBMV_all_n_cubic_unconditional` | `[propext, Classical.choice, Quot.sound]` |
| `conjectureE_all_n_allDim_cubic` | `[propext, Classical.choice, Quot.sound]` |
| `conjectureL_all_n_allDim_cubic` | `[propext, Classical.choice, Quot.sound]` |
| `conjectureL_all_m_allDim_cubic` | `[propext, Classical.choice, Quot.sound]` |

`phase4aCertificate` 是 `noncomputable def` 而非定理，故 `verify_axioms.sh` 不接收它。`AllNCubicMasterSpec.lean` 用一段 `run_cmd` 单独核验：它有定义来源、来源模块确为 `AllNCubicMaster`，且其 `collectAxioms` 闭包严格为三公理，日志记录 `phase4aCertificate: definition/origin/type checks passed` 与 `depends on axioms: [propext, Classical.choice, Quot.sound]`。首次 spec 检查（日志第 59–63 行）因 `example : InteriorTaylorCertificate 22 20 4` 依赖非计算定义而报 `dependsOnNoncomputable`，退出码 1；把该段置于 `noncomputable section` 后重跑，641.56 s 内退出码 0。这一失败记录保留在日志中，未被删除。

`AllNCubicMasterSpec.lean` 同时显式重述六项声明的完整类型（`MasterSpec.lcut / kcut / cubic / cubicE / cubicL / cubicLSwap`），并以 `--statement-module` 传给审计脚本；因此签名漂移会被判定为不匹配，而不是被定理名匹配掩盖。

### 3.2 禁用符号

四个目录的 `verify.sh` 在构建前统一调用 [lean_alln_master/verify_source.sh](lean_alln_master/verify_source.sh) 中的 `scan_lean_sources`，对下列构造做全库递归扫描（以 `-g '!.olean_*'` 排除构建缓存）：

```
sorry|admit|axiom|native_decide|partial|unsafe|opaque|implemented_by|extern|ofReduceBool|ofReduceNat|debug\.skipKernelTC
```

扫描优先以 `rg --no-config --hidden --no-ignore -g '*.lean' -g '!.olean_*' -w` 执行（无 `rg` 时自动回退至同正则的纯 `python3 -B` 扫描），`rg_exit=1`（无任何匹配）不视为失败；命中集合与保留清单逐行比对（含文件相对路径与行号），不一致即 `exit 1`。四个目录的日志均记录 `forbidden symbols outside allowlist: 0`：

| 目录 | 扫描 `.lean` 文件数 | 保留清单外匹配 |
| :--- | ---: | ---: |
| `lean_alln_interior_core/` | 4 | 0 |
| `lean_alln_sparse/` | 6,298 | 0 |
| `lean_alln_box/` | 14,481 | 0 |
| `lean_alln_master/` | 2 | 0 |

`lean_alln_box/` 的递归计数为 14,536 个 `.lean` 文件，其中 55 个位于构建目录 `.olean_box/`（build cache 与诊断程序）。`-g '!.olean_*'` 按其名字把 `.olean_box/` 整个排除，因此参与扫描的是 14,481 个活跃源码文件（即日志中的 `root_lean = 14,481`），表中记录的是后者。

保留清单只含 2 处元层 `private partial def` 说明符，按文件、行号与完整行内容白名单化，均不参与证明项：

- `lean_alln_box/BoxRowLiteral.lean:7–8`：`private partial def literalBlocks (bits : Nat) (xs : Array (Nat × Int)) (lo hi : Nat) : Nat × Expr`，把整数字面量分块写入项演算，返回块起点与对应的 `Expr`；
- `lean_alln_box/BoxFlatRowLiteral.lean:6`：`private partial def assemble (bits : Nat) (entries : Array (Nat × Int)) (lo hi : Nat) : Nat × Int`，按分块边界把系数拼装成整数 `Nat × Int`。

`assemble` 返回整数对，`literalBlocks` 返回整数对与项演算表达式 `Nat × Expr`；两者都不是 `Prop`，由 `Id.run` 的递归展开求值，因此既不引入公理，也不产生内核未检查的证明项。比对口径需要说明清楚：`scan_lean_sources` 只比较 `rg` 命中的行（文件相对路径、行号与整行文本），把命中集合与保留清单逐字符比对，不一致即 `exit 1`。因此修改上述两个匹配行本身（签名、返回类型或参数名）会立即失败，其他位置新增任何命中同样会失败；反过来，函数体中不含关键字的行不在比对范围内，这类改动不会被 allowlist 检出，只能由 `#print axioms` 审计与 `.olean` 新鲜度检查兜底。白名单的例外范围也被严格限定在 `lean_alln_box` 目录，其余三个目录的 `expected` 为空。

四个证明目录之外另有 2 处同类辅助函数，位于设计探针 [phase4a_design/PackedLiteral.lean:15](phase4a_design/PackedLiteral.lean#L15)（`private partial def packedValue`）与同文件 `:24`（`private partial def literalTree`）。该文件只用于生成测试夹具，不在四个证明目录的扫描范围内，也不被任何证明模块导入。

### 3.3 核心文件摘要

SHA-256 取自各目录 `verification.log` 的实测记录，并在成稿前以 `sha256sum` 对当前工作区文件逐个复核，表中 13 项全部一致：

| 文件 | SHA-256 |
| :--- | :--- |
| `lean_alln_master/AllNCubicMaster.lean` | `a68c0d99824afc8d306d3294669b6b5e95de8dad5689727402a51f45445a7f6e` |
| `lean_alln_master/AllNCubicMasterSpec.lean` | `1e2bc627534273ab05affee479ffbe5f12e78fffbfcac722c5941474001f5d37` |
| `lean_alln_master/verify.sh` | `d2b76ede9fcb1f9fa6ccd1939b359977921512fa08fbfe43b69455801549df60` |
| `lean_alln_master/verify_source.sh` | `8252db3ab1bdf5919bf7d23533fe57150e461ff3fdac82565ccdf1f1c4330895` |
| `lean_alln_master/generate_all.sh` | `c4f894a1f0cccf97345d382c9aba2f14c076a2d5027ab0041e55988f974ad034` |
| `lean_alln_master/generate_all.py` | `2a8ba3054ddbe80cc0b2930b8fc74399e2447a68f71e129bcfb716561f1d0049` |
| `lean_alln_sparse/Phase4ASparse.lean` | `6fffe6d05398368b57ba95b7bd3bf224f70c566bc943c7ab2c5fc40f24224f30` |
| `lean_alln_sparse/Phase4ACutoffs.lean` | `4fbe48a92a8952d498cc56786da049ce8f7a34059d274a113c8cbbd9818a8824` |
| `lean_alln_box/Phase4ABox.lean` | `54149e6f429c2eceb8a102c858fd167b64a1a5243a52c8ec0cca21fe80027247` |
| `lean_alln_interior_core/AllNCubicMasterGlue.lean` | `cf8bd342c27d5e60e8a176bf218d2fd981d61b59fb67cb8744397a76f3761094` |
| `lean_alln_interior_core/BivariateExpPoly.lean` | `9df190b0f47eadf9201ac688ffdebc01089264e95f21984881d11e6a058f76b2` |
| `lean_alln_interior_core/BivariateTailSound.lean` | `65ac49e1a3c6bedcce7180ffa4e9943454d876b394fa3bbf4178eef909f6637b` |
| `lean_alln_interior_core/FactoredSeriesSound.lean` | `cf7933b62247f4c03f99523b2df004d3025d1d7618aef69d2b1cca43a4a5b1cb` |

`lean_alln_master/verify.sh` 在审计阶段自报三份源文件（两个 `.lean` 与自身脚本）的摘要，`verification.log:113–115` 记录值与上表一致；`verify_source.sh`、`generate_all.sh`、`generate_all.py` 不在该自报范围内，由上表所列的 `sha256sum` 复核给出。

`lean_alln_master/` 的 `.olean` 摘要另记录于日志：`AllNCubicMaster.olean` 为 `5b8fbb8e7456add4b9fb01f14390d62be64fb9674846659413f4361a9d57dd17`，`AllNCubicMasterSpec.olean` 为 `41cf0f89c177524a6ec2bada4f5c103adc75e15515f4f7f07e7f7f766e3e5cfc`。

### 3.4 复现

`FormalChem`（Lean 4.36.0，`python-flint==0.9.0`）

```bash
python3 -B Conjectures/RefinedBMV/verify.py alln
```

原仓库（Lean 4.34.1）

以下命令均在仓库根目录执行，`scripts/build_queue.sh` 负责串行排队，并发作业数与 Lean 线程数均为 1。0 步只在新检出（未生成闭包分片的副本）上需要执行；已构建的工作区可跳过。

**执行前的前置构建。** 下列驱动脚本只编译各层自己的 `.lean` 源码，其导入全部解析到已有构建产物，因此需要先具备三件前提：

1. Mathlib 已构建：`.lake/packages/mathlib/.lake/build/lib/lean/Mathlib` 下存在对应的 `.olean`。
2. Phase 1–3 的 `.olean` 层已就位：`lean/.olean_ew`、`lean_alln/.olean_alln`、`lean_alln_finite/.olean_finite`，以及本阶段的 `lean_alln_interior_core/.olean_icore` 与 `lean_alln_sparse/.olean_sparse`。`lean_alln_box/verify.sh` 的 `LEAN_PATH` 按 `box → icore → finite → alln → ew` 挂载，`lean_alln_master/verify.sh` 在此基础上再加 `sparse`。
3. box 的导入缓存 `lean_alln_box/.olean_box/import-cache/Mathlib`。它由 `lean_alln_box/verify.sh` 在首次直接调用时从 `.lake/packages/mathlib` 同步生成（只取 `.olean*` 与 `.ir*`，完成后写入 `ready` 标记），并在构建沙箱内以只读方式覆盖 Mathlib 路径，无需手工准备。

```bash
# 0. 从干净检出确定性生成全部 sparse（6,083）与 box（13,946）闭包分片源码
#    依赖 Python >= 3.10 与 python-flint==0.9.0（缺失时脚本安装至临时目录）
bash Conjectures/RefinedBMV/lean_alln_master/generate_all.sh

# 语义核心：构建 4 个模块并审计 43 项导出
bash Conjectures/RefinedBMV/lean_alln_interior_core/verify.sh

# 稀疏恒等式、消失、矩形与条带：构建并审计 7 项导出
bash Conjectures/RefinedBMV/lean_alln_sparse/verify.sh

# 有限 box：限定在 Phase4ABox 的导入闭包（14,102 个模块）内构建缺失或过期的分片，
#            再审计该模块的 3 项导出
bash Conjectures/RefinedBMV/lean_alln_box/verify.sh --large-imports --resume Phase4ABox
bash Conjectures/RefinedBMV/lean_alln_box/verify.sh --large-imports --audit Phase4ABox

# 主定理：先构建，再审计 6 项声明与证书定义
bash Conjectures/RefinedBMV/lean_alln_master/verify.sh --build
bash Conjectures/RefinedBMV/lean_alln_master/verify.sh --audit
```

**0 步的确定性生成。** `generate_all.sh` 调用 `generate_all.py`：把 `lean_alln_sparse/`、`lean_alln_box/`、`phase4a_design/` 与两张前序证书目录的生成脚本复制到临时目录，按固定种子并发运行 `regenerate.py`、`make_leading_eighteen.py`、`regenerate_products.py`，再沿 `import` 边求出 `Phase4ASparse` 与 `Phase4ABox` 的本地闭包，只对闭包内缺失的源文件以硬链接发布（已存在且内容不同的文件直接报错而不覆盖）。`PHASE4A_GENERATE_JOBS` 控制并发生成进程数，默认 4。

该步骤在 `git archive` 导出的干净副本上以 `PHASE4A_GENERATE_JOBS=28` 实测：耗时 1,273.52 s，进程树峰值 2,157,816 KiB，复现 `lean_alln_sparse` 全部 6,215 个闭包文件与 `lean_alln_box` 全部 14,102 个闭包文件。逐文件比对结果为 0 个缺失、0 个字节或 SHA-256 差异；闭包总数 20,317 = 284 个基础源文件 + 4 个新纳入跟踪的手写文件（清单见 `lean_alln_master/handwritten_closure_files.txt`）+ 20,029 个确定性生成分片（sparse 6,083 + box 13,946）。

**box 闭包状态说明。** box 目录的最终汇总记录：`root_lean = 14,481`，`Phase4ABox_local_closure_including_root = 14,102`，闭包内 `missing_or_stale_in_closure = 0`，即传递闭包的 14,102 个模块全部有与当前源码对应的有效 `.olean`，`Phase4ABox.olean` 为 92,056 字节。闭包之外另有 122 个根目录 `.lean` 文件没有当前 `.olean`（`missing = 122`、`stale = 10`、`unmatched_olean = 56`）。这些文件是 box 侧多轮参数校准的遗留模块，不被 `Phase4ABox` 的导入闭包引用，也不参与主定理的任何一步：`master` 的 `box` 字段只消费 `phase4a_box_nonneg`，其依赖链完全落在已验证闭包内。汇总同时记录按计划的 156 个步骤中已通过 121 步、失败 0、待跑 35 步（`not_run = 044(24) 046(8) 047(1) 048(1) 049(1)`），这些待跑步骤对应的是更宽的对照证书与更早的校准变体，不是主定理的依赖项。

`lean_alln_master/verify.sh` 在构建阶段先比对 `.olean` 是否比源码新，若过期则拒绝审计；审计阶段以 `--statement-module AllNCubicMasterSpec` 引入签名对照，并对六项声明逐一执行 `#print axioms`。

---

## 4. 同步推进的一般阶 $m \ge 4$ 前沿（索引）

Phase 4A 关闭的是通用报表中 $m = 3$ 一行的最后一个缺口。与之并行推进的一般阶工作见 [REPORT_GENERAL_M.md](REPORT_GENERAL_M.md)（当前 652 行），本报告只作索引，不重复其证明细节。该报表的结论按证据等级分为三类：Lean 机检（仅引前序阶段结果）、解析证明加精确整数或有理算术证书、数值搜索；其中前两类可视为结论，第三类只用于寻找反例与校准。

| 方向 | 结论 | 证据等级 | 审计 |
| :--- | :--- | :---: | :--- |
| $m=4$，$d=3$ | 全 $n \ge 1$ 与 $n = \infty$ 的零缺口证明，任意复 Hermitian $B$（定理 1） | B：精确整数证书 | 第五轮，已审计 |
| $m=4$，任意 $d$ | $1 \le n \le 16$，任意 Hermitian $B$；含 $(E_{2,4})$ | B：精确整数证书 | 第六轮，已审计 |
| 全部 $m \ge 3$ | 维数无关局部定理：$\operatorname{diam}(n\log A) \le 2r_0(m)$，全部 $n$ 与 $n=\infty$（定理 2） | B：解析证明与符号核验 | 第三轮，已审计 |
| $m=5$，$d=3$ | 受限 $B$ 族的全 $n$ 族；$B \succeq 0$ 的 $n = 1,\dots,5$ | B | 第六轮，已审计 |
| $m=6$ | 多项式半路径锥（分母 $S^j$，$j \le 3$）的精确不可行性，分离泛函 $-5\,551\,938$ | B：精确证书 | 第七轮，已审计 |
| $m=6$ | 谱受限族：$A$ 至多两个互异特征值、三谱 $1/16 \le \frac{b-a}{c-a} \le 15/16$、3/4/5 层有限谱邻域 | B | 第七轮，已审计 |
| 障碍 | 原始对核对每个 $n \ge 1$ 失败；连续半路径核负特征值个数无界；$m=5$ 牛顿主元在 $n=6,7$ 取负；词级与二块 pinching 反例（$m=4,5,6,8$） | B | 各轮 |

**两档证据等级的区别必须在引用时保留。** 上表除局部定理（解析证明）外，主体证据是精确整数或有理算术证书：全部算术在整数或有理数域完成、残差为零，但尚未在 Lean 内核中重放，证书内 `lean_4_34_1` 字段为 `not_run`。本报告第 1 节的六项定理则处于等级 A：它们经 `#print axioms` 审计，公理闭包只有三公理。两者不可互相替代——A 级说明链路已被内核接受，B 级说明算术无残差而转写尚未完成。

**已机器验证的四次结果与上表的关系。** $n \in \{4, 8, 11, 12, 16\}$ 的四次结论是等级 A，出自 [lean/Main.lean](lean/Main.lean) 与 [lean/AllDimQuartic.lean](lean/AllDimQuartic.lean)，见 [REPORT_PHASE2.md](REPORT_PHASE2.md)；它们与本阶段的三次主定理是同一 Lean 项目下两条互不依赖的结论，本阶段未修改这两个文件。上表 $m=4$、任意 $d$、$1 \le n \le 16$ 一行是**另一条**路线，其证据是等级 B，覆盖范围比 Lean 已证的五点更宽，两者不构成同一结论的两种证据。

**与第 1 节的接口。** 一般阶报表第 1.1 节把 $m=3$ 一行标注为「Lean 覆盖 $1 \le n \le 21$ 与 $3 \mid n \le 42$，全 $n$ 的 Lean 主定理进行中」。本报告第 1 节的六项定理即该行的收尾：$1 \le n \le 21$ 的旧覆盖被包含，$3 \mid n \le 42$ 的次要覆盖不再需要，$m=3$ 在 Lean 侧对全部 $n \ge 1$ 与全部 $d$ 无条件成立。该报表自身的 $m \ge 4$ 结论不因本阶段而变化，其 Lean 字段仍为 `not_run`。

---

## 5. 保留的限定

1. **$K_0$、$L_0$ 的全局最优性未建立。** 截断搜索以「固定矩形赋值、保持 box 集合不变、最小化 $K_0 + L_0$」为判据，其解在全部移位与 anchor 赋值上的最优性为 `not_established`。第 2.2 节给出的 0.9998 充电比说明该参数组合接近判据边界，但这不构成最优性证明。
2. **「1 小时、6 GiB 全量运行」状态为 `not_established`。** 本报告给出的是逐模块实测（构建 512–806 s、进程树峰值 5.19–7.02 GiB），不是从零重建整个闭包的端到端时间；最高值 7,361,628 KiB 出现在 `box` 并行批次，已超过 6 GiB。
3. 冻结语句模块 `AllNCubicMasterSpec.lean` 由实现方而非独立第三方编写（终审方已在 `/tmp` 隔离环境对照 `Foundation.lean` 原始定义核验类型等价，未发现语义偏移）。
4. **等级 B 证书仍未机制化。** 一般阶 $m \ge 4$ 的新结论与四次、五次的谱受限结论均以精确算术证书支承，Lean 字段为 `not_run`。
5. **未声明的推广。** 本阶段只处理 $m = 3$、$B \succeq 0$ 的三次情形（对换后得到 $B$ 与 $A$ 位置互换的 $(L_{3,n})$）。不涉及 $m \ge 4$ 的任意维数、任意 $n$，也不涉及任意谱的 $(E_{5,5})$。
