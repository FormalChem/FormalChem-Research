# 精细 Bessis–Moussa–Villani 下界：Phase 3 增量化报告

## 0. 范围与证据分级

本报告记录 Phase 3 阶段的成果，全部内容为在提交 `abab9fc`（Phase 2：30 项任意维 Lean 4.34.1 主定理，`AllDimCubic` 与 `AllDimQuartic`，以及 $(E_{5,5})$ 对偶与四谱诊断）之上的**纯增量交付**。`abab9fc` 已纳入版本库的全部文件在本阶段未被修改：`git diff abab9fc --stat` 输出为空，工作区中已跟踪文件无任何改动，本阶段新增内容全部落在未跟踪的新目录内（`all_n_cubic*`、`lean_alln/`、`lean_alln_finite/`、`assault_e55_4spec_corner/` 等）。`REPORT.md`、`REPORT_PHASE2.md`、`lean/` 下的 Phase 1/2 模块与 `scripts/` 均保持原状。

Phase 1 的数学表述、记号约定与三层证明边界（Hägele `arXiv:2611.00129v1`、外部仓库 `the-omega-institute/trureturing@59f5f1f5`、本次工作）已在 [REPORT.md](REPORT.md) 第 0–3 节给出；Phase 2 的全维结果与 $(E_{5,5})$ 结构诊断在 [REPORT_PHASE2.md](REPORT_PHASE2.md) 中给出。本报告不重复这两部分，仅在衔接处引用。

本阶段的全部结论严格分为两类，后文始终按此分级叙述：

- **证据等级 A：Lean 4.34.1 机器验证。** 零 `sorry`、零 `native_decide`，经 `#print axioms` 传递闭包核验，公理集严格为 Lean 标准三公理 `[propext, Classical.choice, Quot.sound]`（个别仅含算术内容的声明闭包为 `[propext]` 的子集）。每项结论给出精确模块路径、定理名、类型签名与审计日志。
- **证据等级 B：精确整数/有理 Python 证书。** 全部算术在整数或有理数域上精确完成，残差为零；但**尚未在 Lean 内核中重放**，其证书文件内 `lean_4_34_1` 字段记录为 `not_run`。等级 B 的结论不计入任何 Lean 定理计数。

增量由三部分构成：

1. **解析桥接层**（[lean/ExtremeWalk.lean](lean/ExtremeWalk.lean)）：11 项任意维 Lean 定理，把极值核判据 `UpperPSD`、矩形非负判据 `RectNonneg` 与混合导数判据 `MixedDerivNonpos` 连接到全维迹不等式，并给出 $m=3$ 情形下的完整蕴含链与上核的边界渐近。
2. **全维三次的解析与边界证书形式化**（[lean_alln/](lean_alln/)）：495 个模块、758 项经审计声明，包含 $n \ge 1$ 无条件成立的零中心（$c=0$）定理、在 $0 < \varepsilon \le 1/36$ 上严格成立的连续边界证书，以及"给定内部证书即得三条迹不等式"的条件性归约定理。
3. **有限次数的完整归约**（[lean_alln_finite/](lean_alln_finite/)）：40 个模块、121 项经审计声明，以 `decide + kernel` 的精确整数算术对每个次数给出完整的 `MixedDerivNonpos`，从而无条件得到任意维 $(E_{n,3})$、$(L_{n,3})$、$(L_{3,n})$，覆盖 $1 \le n \le 21$ 的每个整数与 $n \le 42$ 的每个 $3$ 的倍数；以及两份精确证书：全 $n$、全维 $m=3$ 的零间隙证明，与连续四谱三角形 $1024/1024$ 的 $(E_{5,5})$ 证明。

---

## 1. 成果概览

### 1.1 三项增量的规模

| 目录 | 证据等级 | 审计口径 | 覆盖范围 |
| :--- | :---: | :--- | :--- |
| [lean/ExtremeWalk.lean](lean/ExtremeWalk.lean) | A | 11 项声明，`PASS: 11` | 任意维；$m=3$ 的判据蕴含链 |
| [lean_alln/](lean_alln/) | A | 495 个模块，758 项声明，`missing_objects=0`、`missing_audits=0` | $n \ge 1$ 的零中心分支无条件；内部分支条件性归约 |
| [lean_alln_finite/](lean_alln_finite/) | A | 40 个模块，121 项声明（含 43 项旗舰定理） | $1 \le n \le 21$ 与 $n \in \{24,27,30,33,36,39,42\}$ |
| [all_n_cubic_complete/](all_n_cubic_complete/) | B | 独立复核 3 分 55 秒，exit 0 | 全 $n \ge 1$、全维（三重迹） |
| [assault_e55_4spec/](assault_e55_4spec/) + [assault_e55_4spec_corner/](assault_e55_4spec_corner/) | B | 全三角形重跑，残差 0 | 连续四谱 $(E_{5,5})$ 与 $d=4$ 的 $(E_{5,5})/(L_{5,5})$ |

三项 Lean 增量互不重复：`ExtremeWalk` 提供判据之间的逻辑连接，`lean_alln` 处理全 $n$ 的解析与边界，`lean_alln_finite` 对有限次数给出可判定的整数证书。二者合并后的可证范围见 2.4 节。

### 1.2 相对 Phase 2 的数学推进

- Phase 2 第 3.1 节记录的剩余最小未证参数 $n=14$ 已经闭合：`conjectureE_allDim_14_3`、`conjectureL_allDim_14_3`、`conjectureL_allDim_3_14` 均为零 `sorry` 定理。$n \in \{16,17,19,20,21\}$ 同时闭合。
- 全维 $m=3$ 的 Lean 已证参数集合由 Phase 2 的 $\{3,\dots,10\}\cup\{11,12,13,15,18\}$ 扩展为
  $$\{1,2,\dots,21\} \cup \{24,27,30,33,36,39,42\},$$
  即在 $1 \le n \le 42$ 内，所有不超过 $21$ 的整数与所有 $3$ 的倍数均已被机器验证。
- 零中心面 $c=0$ 上的混合导数非正性对**每一个** $n \ge 1$ 无条件成立（`mixedDerivNonpos_zeroCenter_all_n`），其连续边界证书在 $0 < \varepsilon \le 1/36$（即 $n \ge 36$）上严格为正且包含端点。
- $(E_{5,5})$ 的连续四谱三角形由 Phase 2 的 $169/256$ 推进到 $1024/1024$，且四谱结论对 $d=4$ 的复 PSD 情形同时给出 $(E_{5,5})$ 与 $(L_{5,5})$（证据等级 B）。

---

## 2. Lean 4.34.1 机器验证

### 2.0 认证口径

三个 Lean 目录遵循同一套核验流程，审计原文见各目录的 `verification.log`：

1. **零 `sorry`**：源码与编译输出中均无 `sorry`、`sorryAx`。
2. **不使用 `native_decide`**：不存在 `Lean.ofReduceBool` 或 `Lean.trustCompiler` 依赖。有限次数的整数检查以 `decide + kernel` 完成，即在归纳构造的整数多项式上由内核归约，而非编译期求值。
3. **公理闭包**：由 `./scripts/verify_axioms.sh` 对每项导出声明执行定理存在性、模块来源、精确类型签名与 `#print axioms` 传递闭包核验。
4. **独立复核**：由非作者独立只读审查。Phase 3 三套新增 Lean 模块的复核状态在 2.1–2.3 节逐项记录，均已达到 `acceptable`。

编译统一在 `leanprover/lean4:v4.34.1` 下、以 `LEAN_PATH` 隔离的独立 `.olean` 目录、经 `./scripts/build_queue.sh` 串行队列完成。构建的环境上限为 6 个逻辑 CPU 与 8 GiB 常驻内存，见第 5 节。

### 2.1 解析桥接层（`lean/ExtremeWalk.lean`，11 项）

`ExtremeWalk.lean` 把 Phase 2 第 3.3 节中以 Python 精确算术逐度验证的 `UpperPSD` 路线整理为一条 Lean 可用的蕴含链。11 项声明及其在 `#check` 下的类型如下（原文摘自 [ExtremeWalk-verification.log](lean/ExtremeWalk-verification.log)）：

| 序号 | 定理名（`RefinedBMV.*`） | 类型签名要点 |
| :---: | :--- | :--- |
| 1 | `extremeWalk_cyclic_eq` | 三项 `lowerKernel + upperKernel` 沿循环求和等于 `deltaKernel n 3 ![a i, a j, a k]` |
| 2 | `lowerKernel_sum_nonneg` | $B \succeq 0$ 时 $\sum_{i,j,k} \operatorname{Re}(B_{ij}B_{jk}B_{ki})\,\text{lowerKernel} \ge 0$ |
| 3 | `conjectureE_allDim_m3_of_upperPSD` | `UpperPSD n → ConjectureE d n 3` |
| 4 | `rect_nonneg_of_deriv_nonpos` | `MixedDerivNonpos n → RectNonneg n` |
| 5 | `upperF_tendsto_atTop` | 固定 $0 \le c < s$ 时 $t \mapsto \text{upperF } n\, c\, s\, t \to 0$ $(t \to \infty)$ |
| 6 | `upperF_tendsto_left` | 固定 $0 \le c < t$ 时 $s \mapsto \text{upperF } n\, c\, s\, t \to 0$ $(s \downarrow c)$ |
| 7 | `upperPSD_of_rect_nonneg` | `RectNonneg n → UpperPSD n` |
| 8 | `conjectureE_allDim_m3_of_rect_nonneg` | `RectNonneg n → ConjectureE d n 3` |
| 9 | `conjectureL_allDim_m3_of_rect_nonneg` | `RectNonneg n → ConjectureL d n 3` |
| 10 | `conjectureL_allDim_3_n_of_rect_nonneg` | `RectNonneg n → ConjectureL d 3 n` |
| 11 | `conjectureE_allDim_m3_of_mixedDeriv_nonpos` | `MixedDerivNonpos n → ConjectureE d n 3` |

第 1、2 项给出极值核分解的代数基础：循环等式把三点核精确拆为下核与上核之和，下核在 $B \succeq 0$ 下非负，故 $m=3$ 的迹不等式等价于上核非负。第 5、6 项确定上核在变量趋于区域端点时的极限为零，是第 7 项把矩形区域非负性 `RectNonneg` 提升为上核非负性 `UpperPSD` 的解析前提；第 4 项则把混合导数条件降为矩形差分非负。第 3、7、8–11 项构成判据之间的全部蕴含：$\text{MixedDerivNonpos} \Rightarrow \text{RectNonneg} \Rightarrow \text{UpperPSD} \Rightarrow (E_{n,3})$，并在最后一环同时给出两条 $L$ 型推论。链中每个箭头都是任意维 $d$ 的全称量化，不含对 $d$ 的限制。

编译与审计实测：

| 阶段 | Wall Time | RSS | 结果 |
| :--- | :---: | :---: | :--- |
| `Foundation.lean` | 23 s | — | exit 0 |
| `ArakiLiebThirring.lean` | 15 s | — | exit 0 |
| `ExtremeWalk.lean` | 76 s | — | exit 0，2 条 linter 警告 |
| `verify_axioms.sh`（11 项） | 11 s | — | `PASS: 11 declaration(s)` |

两条警告均为风格提示而非正确性问题：`ExtremeWalk.lean:116:8` 的 `simp` 参数 `walk` 未被使用，`ExtremeWalk.lean:151:51` 的变量 `hn` 未被显式引用。11 项声明的公理闭包逐项打印为 `[propext, Classical.choice, Quot.sound]`。

**复核状态**：独立只读审查，裁决 `acceptable`。

### 2.2 全 $n$ 解析与边界证书（`lean_alln/`，495 模块 / 758 项）

该目录把 `all_n_cubic*` 中以精确整数算术得到的解析证书逐项形式化。审计首行为

```
modules=495 explicit_theorems=758 missing_objects=0 missing_audits=0
```

即 495 个模块中的 758 项显式定理全部存在、全部完成公理审计，无遗漏对象、无遗漏审计。模块按作用可分为四组（下举代表）：解析骨架（`AllNCubicCore`、`AllNCubicMoments`、`MomentDominance`、`RoundedBernstein`、`OrderedGapBridge`）、零中心归约（`ZeroCenterReduction`、`BoundaryGap`、`BoundaryFiniteChecks`、`BoundaryUniformForm`）、内部图表（`InteriorCalculus`、`ExponentialPolynomial`、`InteriorGeometry`、`InteriorForm`、`InteriorProfile`）、边界前缀（`BoundaryTerms`、`BoundaryRateTable`、`BoundaryRates`、`BoundaryPrefix*`、`BoundaryRow*`、`BoundaryTail*`、`BoundaryUniformCertificate`）。其中 400 行前缀由自动生成的逐行检查模块覆盖（`BoundaryPrefix*` 与 `BoundaryRow*`），与之对应的 Python 侧记录为 `prefix_orders = 400`。

四项关键定理的精确签名（原文摘自 [verification.log](lean_alln/verification.log) 的类型检查段）：

```lean
theorem mixedDerivNonpos_zeroCenter_all_n (n : ℕ) (hn : 1 ≤ n) :
    ∃ D : ℝ → ℝ → ℝ, ∀ s t : ℝ, 0 < s → s < t →
      HasDerivAt (fun u => upperF n 0 u t) (D s t) s ∧
      ∃ v : ℝ, HasDerivAt (D s) v t ∧ v ≤ 0

theorem uniformBoundarySquare_pos {ε w : ℝ} (hε : 0 < ε) (hN : ε ≤ 1/36) (hw : 0 < w) :
    0 < uniformBoundarySquare ε hε w

theorem mixedDerivNonpos_of_uniform_squares (n : ℕ) (hn : 1 ≤ n)
    (boundary : ∀ w, 0 < w → 0 ≤ uniformBoundarySquare (n:ℝ)⁻¹ _ w)
    (interior : ∀ β q, 0 < β → 0 < q → 0 ≤ uniformInteriorSquare (n:ℝ)⁻¹ _ β q) :
    MixedDerivNonpos n

theorem trace_comparisons_of_uniform_interior (n d : ℕ) (hn : 1 ≤ n)
    (cert : ∀ β q, 0 < β → 0 < q → 0 ≤ uniformInteriorSquare (n:ℝ)⁻¹ _ β q) :
    ConjectureE d n 3 ∧ ConjectureL d n 3 ∧ ConjectureL d 3 n
```

三点必须明确区分：

1. **无条件部分**。`mixedDerivNonpos_zeroCenter_all_n` 对一切 $n \ge 1$ 无条件成立：在零中心面 $c = 0$ 上，冻结上核关于 $s$ 与 $t$ 的二阶混合导数在任意 $0 < s < t$ 处非正。其证明按 $n \le 35$ 与 $n \ge 36$ 分支：前者调用 `boundary_gap_checks` 的逐次数精确证书，后者调用 `zero_center_of_uniform_square` 与 `uniform_boundary_of_prefix`。
2. **连续边界证书**。`uniformBoundarySquare_pos` 在**整个**连续区间 $0 < \varepsilon \le 1/36$ 上严格成立，**包含端点** $\varepsilon = 1/36$。由于 $\varepsilon = 1/n$，该定理覆盖所有 $n \ge 36$，且端点对应 $n = 36$ 本身；这与 Python 侧 `uniform_N0 = 36` 的阈值完全一致。
3. **条件性归约**。`trace_comparisons_of_uniform_interior` 把内部（$c > 0$）分支的证书 `cert` 作为**假设**，在此假设下给出三条迹不等式。目录中不存在"对一切 $n$ 无条件给出迹不等式"的定理。内部分支 `uniformInteriorSquare ≥ 0` 的逐项机器核验尚未完成，这正是第 4 节列出的首要剩余义务。

内部图表的几何前提已在 Lean 中无条件建立，包括内部曲率分子的严格正性 `interiorZ_pos`、有序变量下的 `orderedZ_pos`、以及图表的对数凸性过渡（`boundary_of_log_convex`、`interior_of_log_deriv`）。由 `interiorZ_pos` 与 `interior_curvature_of_square` 可知，内部命题的剩余内容精确地只是 `uniformInteriorSquare ≥ 0` 这一平方比较的符号核验，而非任何解析恒等式的再证明。

编译与审计实测：

| 模块 | Wall Time | 单进程 RSS | 结果 |
| :--- | :---: | :---: | :--- |
| `AllNCubicCore.lean` | 45.21 s | 6 964 712 KiB（6.64 GiB） | exit 0 |
| `AllNCubicAnalytic.lean` | 6.09 s | 6 804 804 KiB（6.49 GiB） | exit 0 |
| `AllNCubicBoundary.lean` | 6.27 s | 6 848 384 KiB（6.53 GiB） | exit 0 |
| 全部 495 模块 + 758 项审计 | — | — | `missing_objects=0`、`missing_audits=0` |

四项关键声明的公理闭包均为 `[propext, Classical.choice, Quot.sound]`；审计日志对 `AllNCubicBoundary` 记录 `PASS: 4 declaration(s)`。

**复核状态**：独立只读审查，裁决 `acceptable`。

### 2.3 有限次数完整归约（`lean_alln_finite/`，40 模块 / 121 项）

该目录走另一条独立路线：不做全 $n$ 的统一估计，而是对每个固定次数 $n$ 构造精确整数证书，由内核直接判定。其核心是把 `MixedDerivNonpos` 归约为两条对角恒等式与两组系数符号检查（[FiniteReduction.lean](lean_alln_finite/FiniteReduction.lean)）：

```lean
theorem mixed_of_checks (n : ℕ) (hn : 1 ≤ n) (hf : factorCheck n = true)
    (hc : (square n).checkSign = true) : MixedDerivNonpos n
```

证明结构为：`factorCheck` 拆为两条 `checkZero`，分别给出左右切片的对角恒等式 $(T-X)^2$ 分解；`gap_physical` 与 `gap_gaps` 把间隙因子化为 $((X_2-X_0)(X_2-X_1))$ 与 $X_2(X_1+X_2)$；`reducedP_factor` 给出 $P$ 的三次因子分解；最后 `mixedDeriv_of_ordered_gap` 要求两组间隙系数非负（`z` 本身，以及平方比较 $z^2 q_0^3 - p_0^2$），两者分别由 `factorCheck` 的第二个合取项与 `square n` 的 `checkSign` 提供，并由 `check_sign_sound` 转交内核判定。所有判定均以 `decide + kernel` 完成。

旗舰定理与覆盖范围：

| 定理名（`RefinedBMV.AllNCubicFinite.*`） | 陈述 |
| :--- | :--- |
| `conjectureE_allDim_m3_le_21` | `1 ≤ n → n ≤ 21 → ConjectureE d n 3` |
| `conjectureL_allDim_m3_le_21` | `1 ≤ n → n ≤ 21 → ConjectureL d n 3` |
| `conjectureL_allDim_3_n_le_21` | `1 ≤ n → n ≤ 21 → ConjectureL d 3 n` |
| `conjectureE_allDim_14_3`、`conjectureE_allDim_16_3`、…（$n \in \{14,16,17,19,20,21,24,27,30,33,36,39,42\}$，每次数一项，共 13 项） | `ConjectureE d n 3`，无额外假设 |
| `conjectureL_allDim_14_3`、…（同上 13 项） | `ConjectureL d n 3` |
| `conjectureL_allDim_3_14`、…（同上 13 项） | `ConjectureL d 3 n` |
| `conjectures_allDim_of_three_dvd_le_42` | `1 ≤ n → n ≤ 42 → 3 ∣ n → E ∧ L ∧ L'`（统一包装，内部按 $k = n/3$ 分七支） |

即：$1 \le n \le 21$ 的每个整数、以及 $n \le 42$ 的每个 $3$ 的倍数，都无条件给出三条任意维迹不等式。$n=14$ 这一 Phase 2 遗留的最小缺口由此闭合；$19$、$20$ 使用带区间的 `square_sign_of_bands`（`FiniteBand19High`、`FiniteBand20High`），把平方多项式的符号检查压缩到上下两条带。

审计与计数：

- 40 个模块、121 项声明，`PASS` 计数逐项累加为 121，无遗漏（`121/121`）。按模块统计：43 项为旗舰定理（`AllNCubicFiniteFrontier.lean` 的全部公开定理），58 项来自 28 个次数模块（$n = 19$ 与 $n = 20$ 因带区间检查各含 3 项，其余 26 个次数各含 `factors_n` / `square_n` 两项），2 项来自带状模块（`FiniteBand19High`、`FiniteBand20High`），18 项来自算术与归约基础设施（分布为 `FormSound` 7、`EulerForms` 4、`FiniteReduction` 3、`PackedGapSound` 2、`KernelForms` 1、`BandedSound` 1；`FiniteArithmetic`、`FiniteChecks`、`BandedArithmetic` 只提供定义与私有引理，不计入）。
- 逐声明的公理闭包：次数模块的算术声明为 `[propext]`；旗舰定理为 `[propext, Classical.choice, Quot.sound]`。例如 `conjectureE_allDim_m3_le_21` 与 `conjectures_allDim_of_three_dvd_le_42` 的审计行分别为 `axioms=[propext, Classical.choice, Quot.sound]`。
- `AllNCubicFiniteFrontier.lean` 编译 wall 21.44 s，RSS 6 792 272 KiB（6.48 GiB）；逐次数审计 wall 在 2.85–6 s 之间。

**源码与隔离核查**（[verification.log](lean_alln_finite/verification.log) 末段原文）：

```
forbidden Lean source tokens: 0
git diff abab9fc49b7ed96184c1231f16d7e4e6824c70cf: empty (exit 0)
lean_alln/ including .olean_alln/: no file newer than task-start marker
```

即本目录的构建未改动 `abab9fc` 的已跟踪文件，也未写入 `lean_alln/`。

**明确的未覆盖项**。以下尝试被记录并**不计入** 121 项：

- 次数 $14$ 与 $19$ 的首次构建因内核数元上界失败（`LEAN_NAT_MAX_SIZE`，退出码 1），$20$ 的首次构建在 117.51 秒后被信号 9 终止（内存）；三者随后以 `LEAN_NAT_MAX_SIZE=1073741824` 与分阶段 RSS 上限重跑通过（$14$：14.27 秒 / 1.72 GiB，$19$：21.18 秒 / 2.26 GiB）；
- 可选次数 $45$、$48$ 在 60 秒预算与 5 650 MiB 常驻上限下未完成：$45$ 两次以 `exit=124`（超时）结束，一次在 RSS 5 794 680 KiB（5.53 GiB）处被终止（`exit=-9`）；$48$ 两次均 `exit=124`。二者均未取得证书，故不在已证之列。

**复核状态**：独立只读审查，裁决 `acceptable`（独立复核 40 个 `.lean` 模块零禁用词，逐行核验 `BandedSound`、`PackedGapSound`、`FormSound`、`FiniteReduction`、`EulerForms`，并经 `./scripts/build_queue.sh` 独立复跑 `verify_axioms.sh` 确认 8 项代表性旗舰定理——含分带路径 $n=19,20$ 与最高次数 $n=42$——仅依赖 `[propext, Classical.choice, Quot.sound]`）。

### 2.4 Lean 侧覆盖的完整刻画

把三个目录合并，Lean 4.34.1 中已无条件成立的全维 $m=3$ 结论为：

$$\text{对每个 } n \in \{1,\dots,21\} \cup \{24,27,30,33,36,39,42\},\quad (E_{n,3}),\ (L_{n,3}),\ (L_{3,n}) \text{ 对一切 } d \ge 1 \text{ 成立}.$$

边界分支（$c=0$）对**每个** $n \ge 1$ 无条件成立；内部分支（$c > 0$）在 Lean 中仅对上述有限集合成立。因此在 Lean 中，内部分支仍缺

$$n \in \{22,23,25,26,28,29,31,32,34,35,37,38,40,41\} \quad \text{以及} \quad n \ge 43.$$

这一缺口正是第 3.1 节等级 B 证书与第 4 节工程路线所要填补的对象：Python 侧已对全 $n$ 给出内部证书（$n \ge 36$ 由统一 Taylor 证书、$1 \le n \le 35$ 由有序间隙证书），但其在 Lean 内核中的重放尚未开始。

---

## 3. 精确整数/有理证书（Lean 内核重放未完成）

本节全部结论为证据等级 B：算术在精确整数或有理数域完成、残差为零，但证书文件自报 `lean_4_34_1.status = "not_run"`。第 2 节的定理计数不包含本节任何结果。

### 3.1 全 $n$、全维 $m=3$ 的零间隙证明

**目标**：对一切 $n \ge 1$ 证明 `MixedDerivNonpos n`（等价于上核 `upperF n c s t` 关于 $s,t$ 的混合导数非正），从而经第 2.1 节的蕴含链得到任意维 $(E_{n,3})$、$(L_{n,3})$、$(L_{3,n})$。

**为什么原始的逐系数判据会失效。** 在间隙变量 (root gap variables) 下，把平方比较写成 $Z^2 Q_0^3 - P_0^2$ 并要求其全部系数非负，是一条 $1 \le n \le 128$ 都成立的判据。它在 $n = 129$ 首次失效：在零中心面 $C = 0$、$S = 1$、$T = 1+v$ 上，$v^{47}$ 的系数为

$$-605320102142899035664750230923605769540225033704149142595460854979198361036180874876141797161160133610,$$

且对一切充分大的 $n$ 均出现负系数（[proof_blueprint.json](all_n_cubic/proof_blueprint.json) 的 `coefficientwise_certificate_obstruction`）。该现象不是算术误差，而是结构性的：零中心极限平方证书在复平面上存在一对非实共轭零点，其中一个落在以

$$z_0 = 8.3381023369158 + 0.6862021048316\,i$$

为心、半径 $10^{-8}$ 的圆盘内（[analysis_report.json](all_n_cubic_v2/analysis_report.json) 的 `boundary_nonreal_zero`）。该结论以严格的收缩映射给出：对 $H(z) = e^{-13z/3}C_0(z)$ 在圆盘上以 $|H''| < 3.2\times 10^{8}$、$|\operatorname{Re} H'(z_0)| > 8\times 10^{4}$ 控制 Newton 型映射 $T(z) = z - H(z)/H'(z_0)$，证明其为圆盘到自身的压缩，故存在零点；实系数给出共轭零点。极限证书在正实轴之外有零点，意味着任何"全系数非负"的判据在足够大的 $n$ 上必然失效，必须改变证书的加权方式。

**解决方式：指数重加权与单一全局二元 Taylor 证书。** 以 $C(\varepsilon,\beta,q)$ 记 $\varepsilon = 1/n$ 下的平方比较多项式，乘以权因子

$$e^{21\beta + 4q}$$

后，负项被正项的整体指数增长率支配，从而可以在一个与 $n$ 无关的矩形区域上一次性给出符号结论。证书参数固定为 $\beta$ 方向平移 $21$、$q$ 方向平移 $4$（`taylor_shift = [21, 4]`）。具体覆盖（[all_n_result.json](all_n_cubic_complete/all_n_result.json) 的 `interior` 段）：

| 组成 | 规模 | 精确判据 |
| :--- | :--- | :--- |
| 矩形区域 | $K \ge 480$、$L \ge 115$ | 75 439 个负单项式，11 个锚点；最大充电比 $\dfrac{62398752656679806523404563401}{79228162514264337593543950336} \approx 0.787583 < 0.788$ |
| $\beta$ 条带 | 462 行，固定阶 $18 \le \cdot \le 479$ | 244 条幂界 + 218 条 Bernstein 界；最大充电上限 $0.999982$ |
| $q$ 条带 | 110 行，固定阶 $5 \le \cdot \le 114$ | 30 条幂界 + 3 条 Bernstein + 77 条耦合 Bernstein；最大充电上限 $0.999959$ |
| 盒式符号检查 | 16 272 个位置，最大指标 $(306, 155)$ | 5 605 条幂检查 + 10 667 条 Bernstein 检查；0 重试；严格正见证 $(18, 13)$ |
| 消失恒等式 | $\beta$ 阶 $< 18$、$q$ 阶 $< 5$，另加 36 组总阶配对 | 124 546 个有限速率项 |

两点结构性说明。其一，矩形判据是"充电"型：每个负单项式的充电量被分配给正单项式中指数基最大的那一个，最大充电比 $0.787583$ 给出约 $21\%$ 的余量，故该判据对 $\varepsilon \in [0, 1/36]$ 的**全部**取值一致成立，而非逐点验证。其二，盒式检查中最大指标的 $(306,155)$ 远超起始点 $(480,115)$ 所对应的阶，而严格正见证落在低阶 $(18,13)$，说明该判据在低阶不是靠高次截断的渐近余量，而是有正裕度。

**有限次数与零中心。** 内部证书对 $1 \le n \le 35$ 逐一构造：每个次数给出 $Z$、$Q_0$、$P_0$ 及 $Z^2Q_0^3 - P_0^2$ 的整数多项式，四个多项式的负系数个数均为零。以 $n = 35$ 为例，$Z$ 的次数为 $105$（5 671 个正系数）、$Q_0$ 的次数为 $206$（21 528 个）、$P_0$ 的次数为 $414$（86 320 个），根代换次数为 $3$，齐次次数为 $105$。零中心面另有一组独立证书：$1 \le n \le 35$ 共 35 份，阶数 $18$ 以下为恒等消失，$18$–$399$ 为 290 条精确幂多项式检查与 92 条 Bernstein 检查，$400$ 阶以上以解析尾项估计控制，尾项充电上限为 $0.959377$。

**独立复核实测**（[verify_all_n.log](all_n_cubic_complete/verify_all_n.log)）：

```
PASS: zero-center all n, ordered interior 1 through 35 and uniform positive-center Taylor certificate for n >= 36
Elapsed (wall clock) time (h:mm:ss or m:ss): 3:54.54
Maximum resident set size (kbytes): 1033840
Exit status: 0
```

即 3 分 54.54 秒、峰值 1 033 840 KiB（0.99 GiB）、4 个 worker、CPU 利用率 337%、退出码 0；`all_n_result.json` 顶层记录 `all_n_proved: true`、`uniform_N0: 36`。

**审计裁定（独立只读）**：全部代数恒等式、192 位保守舍入 jet 界、Bernstein 控制、耦合积分尾项与零间隙 $(K,L)$ 覆盖均经独立复核。两项问题：

1. **$c > 0$、$n \ge 36$ 的内部证书尚未在 Lean 中形式化。** 该义务的状态在本阶段未改变，仍为 `not_run`；对应的 Lean 侧条件性归约定理为 `trace_comparisons_of_uniform_interior`。
2. **$n \ge 36$ 的 Python 脚本未显式检查 $Z > 0$ 与 $Q > 0$。** 该缺口现已由 Lean 侧无条件补齐：`orderedZ_pos` 与 `interiorZ_pos` 在 $n \ge 1$ 下给出 $Z$ 的严格正性；$Q = A B$ 是两个对角核值 $D(c,c,t)$、$D(s,s,t)$ 之积，其正性由 `kernel_diagonal_pos` 在 $0 \le c < t$ 下给出。因此该项在 Phase 3 范围内已经解决，但需注意：解决方式是 Lean 定理，而非 Python 脚本的修改。

其余必须保留的限定：Python 侧 `lean_4_34_1.status = "not_run"`；`uniform_N0 = 36` 是证书阈值而非数学假设；`all_n_proved = true` 仅指等级 B 的 Python 证明链完整，不表示 Lean 中已有对应定理。

### 3.2 连续四谱 $(E_{5,5})$ 与 $d=4$ 的 $1024/1024$

**对象。** 把五环核按中间谱坐标作分段有理 Bernstein 展开后，四谱（$A$ 有四个互异特征值）的 $(E_{5,5})$ 等价于在归一化三角形 $\{(t_1,t_2) : 0 \le t_1 \le t_2 \le 1\}$ 上给出分段精确有理 $LDL^\top$ 证书。Phase 2 已认证 $169/256 \approx 66.02\%$；本轮先推进到 $1023/1024$，再补齐最后的 $1/1024$ 角点。结果记录在 [verification_summary.json](assault_e55_4spec/verification_summary.json) 与 [corner_summary.json](assault_e55_4spec_corner/corner_summary.json)。

**主体部分（$1023/1024$）。** 新增面积 $347/1024$，累计认证 $1023/1024$（欧氏面积 $1023/2048$），单元格 141 个（新增 92、继承 49），$LDL^\top$ 块 16 120 个，正主元 318 311 个，零主元 0，系数等式 6 000 640 条，精确残差 `0`。未覆盖者恰为一个单元格：路径 $[0,0,0,0,0]$ 的角点三角形 $\{(0,0),(0,1/32),(1/32,1/32)\}$，归一化面积 $1/1024$。

**角点部分（最后的 $1/1024$）。** 该单元的困难在于三重退化：$t_1 = 0$、$t_1 = t_2$ 与 $t_2 = 1/32$ 同时成立，径向与角向的自由度在原点处耦合。处理方式是对 $(u, R)$ 作多项式爆破，并以径向代换

$$\rho = \frac{R}{1-R}$$

把径向紧化到单位区间（证书生成时以 `compact_radial` 清去 $(1+r)^5$ 分母，等价地完成该代换）。角向按三段区间 $[0, 1/2]$、$[1/4, 3/4]$、$[3/4, 1]$ 分割，段间重叠保证覆盖连续。三段合计 48 个 $LDL^\top$ 块、3 200 个正主元、0 个零主元、110 592 条系数等式，残差 `0`；三段之外无未覆盖的角向区间（`uncovered_corner_angular_intervals: []`）。

**总量。**

| 指标 | 主体 | 角点 | 合计 |
| :--- | ---: | ---: | ---: |
| 单元格 | 141 | 3 | 144 |
| $LDL^\top$ 块 | 16 120 | 48 | 16 168 |
| 正主元 | 318 311 | 3 200 | 321 511 |
| 零主元 | 0 | 0 | 0 |
| 系数等式 | 6 000 640 | 110 592 | 6 111 232 |
| 精确残差 | `0` | `0` | `0` |

覆盖按平移次数分解为 `{"2": "1", "3": "1", "4": "1", "5": "1"}`，即次数 2–5 的平移系数在三角形全域均已认证；全局平移证书中，次数 2 由 2 个正秩一项给出，次数 4 由 1 个 $LDL^\top$ 块、4 个正主元构成，并显式消去 1 个精确零方向。`full_normalized_triangle_verified: true`、`coverage_in_1024_units: "1024/1024"`、`normalized_area_fraction: "1"`。

**端点与直接迹核验。** 除分段证书外，另对 24 组参数作直接迹计算：$y \in \{0, 10^{-4}, 10^{-8}, 1/32\}$、$u \in \{0, 1/2, 1\}$、两组矩阵，逐点比较核值与证书给出的有理多项式取值，精确残差全部为 `0`（`{"stage": "direct_trace", "exact_cases": 24, "exact_residual": "0"}`）。

**审计裁定（独立只读）**：`sound`。审计在无缓存条件下整场重跑，逐项复现上述全部数值；另以 60 组随机复 PSD Gaussian 参数作独立算术核验，0 处不一致。Lean 机制化为 `not_run`，与本报告的证据分级一致。

**必须保留的限定**：`full_normalized_triangle_verified: true` 的含义是四谱归一化三角形在**平移系数 2–5 的分块下**已全部认证，且证书自报的 `certified_degrees` 对每个覆盖单元均在 $\{2,3,4,5\}$ 内；它不构成"任意谱 $(E_{5,5})$"的结论。任意谱情形仍缺少五谱及以上的一般性证书，Phase 2 第 4.4 节的低秩对偶不可行证书与 $k \ge 3$ 联合模型的未决状态在本阶段未被改变。

---

## 4. 剩余边界与下一阶段工程路线

### 4.1 Lean 中 $c > 0$、$n \ge 36$ 内部证书的机制化

这是第 3.1 节两项问题中仍未解决的一项，也是把等级 B 的全 $n$ 证明升级为等级 A 的唯一缺口。规模与实测代价已在 [BENCHMARK_PLAN.md](lean_alln/BENCHMARK_PLAN.md) 中逐项测量。

**规模。** 盒式符号检查共 16 272 个位置，$\beta$ 条带 462 行、$q$ 条带 110 行、矩形 75 439 个负单项式（11 个锚点）。按当前的逐单元策略，投影的模块数为：有序次数 119 个（1–35 度）、盒式 163 批（每批至多 100 个共享 $\beta$ 阶的位置）、$\beta$ 条带 47 个（每 10 行一个）、$q$ 条带 11 个、矩形 35 个（实测值）。

**已测代价。** $(18,13)$ 的完整收缩计算共 92 个模块，类型检查合计 94.93 秒；若对 16 272 个位置逐一重放该计算，仅收缩一项即需约 429 串行小时。其余阶段的实测（类型检查 / 总 wall / 峰值 RSS）为：100 个盒式位置的符号检查 $7.89 \,/\, 15.10$ 秒 $/\, 898.9$ MiB；10 行 $\beta$ 条带 $6.50 \,/\, 39.78$ 秒 $/\, 845.2$ MiB；矩形 35 条命令 $45.07 \,/\, 408.21$ 秒 $/\, 925.9$ MiB；2 739 个轴比较 43 条命令 $53.96 \,/\, 100.55$ 秒 $/\, 811.3$ MiB；$(18,13)$ 126 条命令 $137.29 \,/\, 403.54$ 秒 $/\, 854.0$ MiB。有序次数方面，$n = 14$（根次 $m = 42$）的类型检查 14.30 秒、总 wall 17.57 秒、峰值 2 520.4 MiB；以两点外推 $T(m) = T(42)(m/42)^p$，全部 35 个次数的合计估计为 73.0 分钟（校准 $p = 4.50$，取 $m = 24, 42$）或 137.9 分钟（校准 $p = 5.33$，取 $m = 30, 42$）。两个估计均不含带边界工作，也不预测峰值内存。

**优化机会（按收益排序）。**

1. **共享 $\beta$ 行的收缩复用。** 同一批次内 $\beta$ 阶相同，$\beta$ 轴 jet 只需认证一次；把该打包行与共享稀疏系数表相乘一次（含两项误差界）后，对批内所有 $q$ 列复用输出。若复用成立，429 串行小时的估计将被批次结构取代；建议先在一个完整批次上实测该共享收缩，再据此外推剩余时间，而不是据单点成本线性放大。
2. **因子化的幂级数行。** 带状实现下把因子系数存为内间隙上的单变量打包行，对每个输出带计算全部贡献的因子行卷积。带宽决定输出对象大小，需对 $m = 42$ 的实测打包输出（325 行/单元）作内存标定；按此口径，$n = 35$（$m = 105$）为 15 个单元、每单元至多 58 行，$n = 32$ 为 11 个单元、69 行，$n = 29$ 为 9 个单元、83 行。
3. **代数恒等式的独立重放。** 稀疏表对 `uniformInteriorSquare` 的表示、包络系数到 `rounded_jet_pos` 的连接、以及盒式/双条带/矩形/低阶区域到"每个 Taylor 指标"的合并，是三项彼此独立的证明义务；其中前两项与解析骨架无关，可先行完成，使剩余工作退化为纯符号核验。

**时间敏感性。** 上述估计的输入上限为 6 个逻辑 CPU 与 8 GiB 常驻内存；较大的有序次数应单独调度，直至其带状工作集被实测。所有并行运行需把导入库计入每个 worker 的常驻内存配额。

### 4.2 四谱 $(E_{5,5})$ 的可选机制化

四谱证书已在等级 B 上推进到 $1024/1024$，其机制化的对象是 16 168 个 $LDL^\top$ 块与 6 111 232 条系数等式。与 4.1 节相比，这条路线没有解析尾项，只有有限的有理恒等式，因而更适合直接以 `decide + kernel` 的打包整数算术重放；代价是数据体量大（证书压缩后约 815 KB 的角点文件与约 20 MB 的主体证书）。本阶段未启动该工作，`lean_verification` 保持 `not_run`。

### 4.3 其他未决项

- **有限次数的可选扩展。** $n = 45$、$48$ 已有 Python 精确有序证书（`assault_cubic/ordered_degree_extension.json`），但 Lean 侧在 60 秒预算与 5 650 MiB 上限下未完成。若需纳入，需放宽单模块时间预算或改用带状拆分，并重新测量 RSS。
- **Lean 内部分支的稀疏缺口。** 第 2.4 节列出的 14 个整数与 $n \ge 43$ 仍需逐一处理；在 4.1 节的统一证书完成之前，这些次数只能沿用逐次数路线。
- **任意谱 $(E_{5,5})$。** 四谱结论不覆盖五谱及以上；Phase 2 记录的低秩排除与 $k \ge 3$ 未决状态未变。

---

## 5. 不可变性与资源合规

### 5.1 不可变性

- `abab9fc` 的已跟踪文件未改动：`git diff abab9fc --stat` 输出为空；工作区已跟踪文件改动数为 0，`git status` 中仅有未跟踪的新目录与新增数据文件。
- `REPORT.md`、`REPORT_PHASE2.md`、`lean/` 下的 Phase 1/2 模块（`Foundation.lean`、`ArakiLiebThirring.lean`、`AllDimCubic.lean`、`AllDimQuartic.lean`、`E55ThreeSpectrum.lean`、`Main.lean` 等）与 `scripts/` 的构建脚本在本阶段均未被写入。
- `lean_alln_finite/verification.log` 的隔离核查同时记录：`forbidden Lean source tokens: 0`；该目录的构建未向 `lean_alln/` 写入任何文件（`no file newer than task-start marker`）。

### 5.2 主机资源

- 全部构建在 6 个逻辑 CPU、8 GiB 上限的约束下经 `build_queue.sh` 排队执行；无 GPU、无 Slurm 作业、无系统级配置改动。
- **一次超限记录**：`lean_alln` 早期的一次边界展开尝试（`BoundaryExpansion-rss-stop.log`）在 50.61 秒、RSS 9 881 968 KiB（9.42 GiB）时被主动终止（exit 130），超过 8 GiB 上限。该模块随后被拆分为逐行前缀模块（`BoundaryRow*`、`BoundaryPrefix*`）与尾项引理，最终构建通过。
- **最终构建的峰值**：`lean_alln` 中退出码为 0 的单进程最大 RSS 为 7 498 680 KiB（7.15 GiB）；`lean_alln_finite` 中单进程最大为 7 099 288 KiB（6.77 GiB），其进程树采样峰值为 7 903 732 KiB（7.54 GiB）。三组数值均低于 8 GiB 上限。
- 精确证书运行：全 $n$ 复核峰值 1 033 840 KiB（0.99 GiB）、4 个 worker；四谱重跑以 `taskset -c 20-21`、`OMP_NUM_THREADS=1`、2 个 worker、独立虚拟环境执行，记录于 [verify_full_4spec.log](assault_e55_4spec_corner/verify_full_4spec.log) 首行。基准计划的输入生成使用 python-flint 0.9.0。
- 所有 Python 运行均以 `-B` 或 `PYTHONDONTWRITEBYTECODE=1` 执行，未在工作区生成字节码。

---

## 6. 文件索引与复现

| 用途 | 路径 |
| :--- | :--- |
| 解析桥接层源码 / 验证日志 | [lean/ExtremeWalk.lean](lean/ExtremeWalk.lean) / [ExtremeWalk-verification.log](lean/ExtremeWalk-verification.log) |
| 全 $n$ 解析模块 | [lean_alln/AllNCubicCore.lean](lean_alln/AllNCubicCore.lean)、[AllNCubicMoments.lean](lean_alln/AllNCubicMoments.lean)、[MomentDominance.lean](lean_alln/MomentDominance.lean)、[RoundedBernstein.lean](lean_alln/RoundedBernstein.lean)、[OrderedGapBridge.lean](lean_alln/OrderedGapBridge.lean) |
| 全 $n$ 零中心分支 | [lean_alln/ZeroCenterReduction.lean](lean_alln/ZeroCenterReduction.lean)、[BoundaryGap.lean](lean_alln/BoundaryGap.lean)、[BoundaryUniformForm.lean](lean_alln/BoundaryUniformForm.lean)、[BoundaryUniformCertificate.lean](lean_alln/BoundaryUniformCertificate.lean)、[BoundaryPrefixSound.lean](lean_alln/BoundaryPrefixSound.lean) |
| 全 $n$ 内部图表 | [lean_alln/InteriorProfile.lean](lean_alln/InteriorProfile.lean)、[InteriorForm.lean](lean_alln/InteriorForm.lean)、[InteriorGeometry.lean](lean_alln/InteriorGeometry.lean)、[InteriorCalculus.lean](lean_alln/InteriorCalculus.lean)、[ExponentialPolynomial.lean](lean_alln/ExponentialPolynomial.lean) |
| 全 $n$ 顶层定理 | [lean_alln/AllNCubicAnalytic.lean](lean_alln/AllNCubicAnalytic.lean) / [AllNCubicBoundary.lean](lean_alln/AllNCubicBoundary.lean) |
| 全 $n$ 审计日志 / 基准计划 | [lean_alln/verification.log](lean_alln/verification.log) / [lean_alln/BENCHMARK_PLAN.md](lean_alln/BENCHMARK_PLAN.md) |
| 有限次数归约与旗舰定理 | [lean_alln_finite/FiniteReduction.lean](lean_alln_finite/FiniteReduction.lean)、[AllNCubicFiniteFrontier.lean](lean_alln_finite/AllNCubicFiniteFrontier.lean)、[BandedSound.lean](lean_alln_finite/BandedSound.lean)、[PackedGapSound.lean](lean_alln_finite/PackedGapSound.lean) |
| 有限次数审计日志 | [lean_alln_finite/verification.log](lean_alln_finite/verification.log) |
| 全 $n$ 证书与复核 | [all_n_cubic_complete/all_n_result.json](all_n_cubic_complete/all_n_result.json)、[verify_all_n.log](all_n_cubic_complete/verify_all_n.log)、[verify_all_n.py](all_n_cubic_complete/verify_all_n.py)、[taylor_certificate.py](all_n_cubic_complete/taylor_certificate.py) |
| 全 $n$ 的分析基础 | [all_n_cubic/proof_blueprint.json](all_n_cubic/proof_blueprint.json)、[all_n_cubic_v2/analysis_report.json](all_n_cubic_v2/analysis_report.json)、[all_n_cubic_v3/result_v3.json](all_n_cubic_v3/result_v3.json) |
| 四谱主体证书 | [assault_e55_4spec/verification_summary.json](assault_e55_4spec/verification_summary.json)、[verify.py](assault_e55_4spec/verify.py) |
| 四谱角点证书 | [assault_e55_4spec_corner/corner_summary.json](assault_e55_4spec_corner/corner_summary.json)、[verify_full_4spec.py](assault_e55_4spec_corner/verify_full_4spec.py)、[verify_full_4spec.log](assault_e55_4spec_corner/verify_full_4spec.log) |

复现条件（`verify.sh` 由脚本自身路径定位仓库根，可在仓库内任意目录调用）：

**Python 精确证书脚本前置条件（非标准库/非全量打包）：**

> - `all_n_cubic_complete/verify_all_n.py` 需要外部依赖 `python-flint`（标准库之外；已预装 `python-flint` 时可在 `Conjectures/RefinedBMV/all_n_cubic_complete/` 目录运行 `python3 -B verify_all_n.py --workers 4`）。
> - `assault_e55_4spec_corner/verify_full_4spec.py` 依赖原始工作区中的辅助模块（`grid_margin`）及大型原始证书包（`corner_certificates.jsonl.gz`、`certificates.jsonl.gz`），这些未随本归档打包，因此仅保留脚本源码与汇总日志 `corner_summary.json` / `verify_full_4spec.log` 作为历史复现记录，不能在干净归档中直接执行。

**历史原始工作区复现条件（需原始工程的串行构建脚手架 `scripts/build_queue.sh`、`scripts/verify_axioms.sh`，未随本归档携带）：**

> 该脚手架不在本归档中；缺失时下列脚本会给出明确诊断并以退出码 2 结束，而非报“文件不存在”。
> Lean 源码与全部证明逐字保留。独立子项目（`lean*`、`*_design`）不在根 `lakefile.toml` 构建范围内，详见仓库根 `README.md` 的“Repository layout and build scope”。

```
# Lean：全 n 解析与边界（含 758 项公理审计，自动生成 400 行前缀）
bash Conjectures/RefinedBMV/lean_alln/verify.sh

# Lean：有限次数 121 项（构建 + 审计）
bash Conjectures/RefinedBMV/lean_alln_finite/build.sh
bash Conjectures/RefinedBMV/lean_alln_finite/verify.sh

# Lean：解析桥接层 11 项——原命令为：
#   scripts/verify_axioms.sh ExtremeWalk <定理全名列表，见 2.1 节表格>
# （占位符需替换为实际定理全名；该脚本未随本归档携带）
```

`ExtremeWalk` 的完整调用行、`lean_alln` 的 `LEAN_PATH` 与内存参数、`lean_alln_finite` 的单模块 RSS 上限，分别见三份验证日志首部与 [build.sh](lean_alln_finite/build.sh)、[verify.sh](lean_alln_finite/verify.sh)。
