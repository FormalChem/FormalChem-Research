# 精细 Bessis–Moussa–Villani 猜想：Phase 5 形式化主定理、一般阶精确证书与开放边界报告

## 1. 执行摘要与核心突破总览

### 1.1 范围界定与冻结基线

本报告系统记录精细 Bessis–Moussa–Villani（Refined BMV）猜想项目 Phase 5 的全部数学与形式化成果。Phase 5 构建在 Phase 1–4C 冻结基线 `5fca0b3c86f963cc73006640c847b28dcec09696` 之上，全部新增成果严格隔离于三个独立目录，未对冻结基线文件（含 `Papers/`、`lean-toolchain`、`lakefile.toml`、`lake-manifest.json`、`Conjectures/RefinedBMV/lean/Foundation.lean`、`Conjectures/RefinedBMV/lean/ArakiLiebThirring.lean` 及 Phase 1–4C 既有源码、证书与报告）作任何修改、删除或重命名：

- **靶标 5B-1（`Conjectures/RefinedBMV/lean_phase5_r3/`）**：全阶 $m \ge 3$ 维数无关局部精化 BMV 定理的 Lean 4.34.1 机器形式化证明（同时承载 Phase 5 共享底座与连续极限模块）。
- **靶标 5B-2（`Conjectures/RefinedBMV/lean_phase5_r5/`）**：三维（$d = 3$）全 $n \ge 1$ 及连续极限 $n = \infty$ 四次精化 BMV 定理的 Lean 4.34.1 机器形式化证明（零副本复用了 `lean_phase5_r3/` 的共享模块）。
- **轨道 5A（`Conjectures/RefinedBMV/phase5_general_m/`）**：一般阶 $m \ge 4$ 的纯 Python 标准库零求解器依赖精确有理算术证书体系、连续四次精确分裂与倒数核结构障碍分析，以及五次左角点复矩阵定向反例监测。

本报告沿用前序报告（`Conjectures/RefinedBMV/REPORT_PHASE4A.md` 与 `Conjectures/RefinedBMV/REPORT_GENERAL_M.md`）的标准记号。对有限维复矩阵 $A \succeq 0$ 与 Hermitian 矩阵 $B$（奇数阶 $m$ 要求 $B \succeq 0$），归一化词迹平均记为
$$\mathcal{W}_{n,m}(A, B) := \binom{n+m}{m}^{-1} \operatorname{Re}\operatorname{Tr}\big([t^m](A + tB)^{n+m}\big) = \frac{1}{\binom{n+m-1}{m-1}} \sum_{\substack{c_1 + \cdots + c_m = n \\ c_j \ge 0}} \operatorname{Re}\operatorname{Tr}\big(B A^{c_1} B A^{c_2} \cdots B A^{c_m}\big).$$
三族目标不等式为：
1. **有限阶词强不等式 $(E_{n,m})$**：$\operatorname{Re}\operatorname{Tr}\big((A^{n/m}B)^m\big) \le \mathcal{W}_{n,m}(A,B)$（$n, m \ge 1$），对应缺陷 $D_{n,m}(A,B) := \mathcal{W}_{n,m}(A,B) - \operatorname{Re}\operatorname{Tr}\big((A^{n/m}B)^m\big)$；
2. **指数下界不等式 $(L_{n,m})$**：对任意 Hermitian $\alpha, \beta$，$\operatorname{Re}\operatorname{Tr}\big(e^{n\alpha + m\beta}\big) \le \mathcal{W}_{n,m}(e^\alpha, e^\beta)$；
3. **连续极限不等式 $(\mathcal{C}_m)$**（对应 $A = e^{H/n}$ 并令 $n \to \infty$）：对 Hermitian $H$ 与容许 $B$，
   $$\operatorname{Re}\operatorname{Tr}\big((e^{H/m}B)^m\big) \le \left.\frac{d^m}{dt^m}\right|_{t=0} \operatorname{Re}\operatorname{Tr}\big(e^{H + tB}\big),$$
   对应连续缺陷 $D^{\mathrm{cont}}_m(H,B) := \left.\frac{d^m}{dt^m}\right|_{t=0}\operatorname{Re}\operatorname{Tr}(e^{H+tB}) - \operatorname{Re}\operatorname{Tr}\big((e^{H/m}B)^m\big)$。

### 1.2 三层证据分级口径

本报告严格区分三层证据等级，严禁将等级 B 或数值探索结论提升为等级 A：

| 证据等级 | 准入标准 | Phase 5 归属范围 |
| :--- | :--- | :--- |
| **等级 A（Lean 4.34.1 内核形式化证明）** | 经 Lean 4.34.1 编译器与 `./scripts/verify_axioms.sh --statement-module` 逐项核验定理存在性、模块来源、精确类型签名（内核 `isDefEq`）与公理闭包；公理严格限于标准三公理 `[propext, Classical.choice, Quot.sound]` 或其子集；禁用构造全量扫描零命中。 | 靶标 5B-1（`lean_phase5_r3/`）与靶标 5B-2（`lean_phase5_r5/`）。 |
| **等级 B（零求解器依赖精确有理算术证书）** | 由纯 Python 标准库（`fractions`、`math`、`json`）独立重放，严禁导入任何数值优化或 SDP 求解器；证书与清单经严格无浮点、无重复键解析；所有 $LDL^\top$ 主元在 $\mathbb{Q}$ 上严格为正，全部变换矩阵行满秩，多项式与标号词恒等式残差在 $\mathbb{Q}$ 上精确等于 `0`；或严格代数/级数精确推导。Lean 形式化状态明确标注为 `not_run`。 | 轨道 5A（`phase5_general_m/`）的 29 份精确有理证书、连续四次四节点精确分裂恒等式、两项精确倒数核结构障碍。 |
| **数值探索与定向反例监测（Numerical）** | 双精度特征值扫描、多起点非凸优化及对候选点的精确有理复算；用于探索几何结构与压力测试反例，**绝不构成对不等式成立的证明**。 | 轨道 5A 的 32 组连续 Schur 乘子特征值扫描，以及 $(E_{7,5}),(E_{8,5})$ 左角点 $\rho \in [0,1/16]$ 复 $B$ 定向反例搜索（692 次精确有理复算全正，0 反例）。 |

### 1.3 Phase 4 基线与 Phase 5 增量边界总览

下表对比 Phase 4 冻结基线与 Phase 5 新增边界，明确标注每项成果的证据等级与复核状态：

| 数学方向 | Phase 4 冻结基线状态 | Phase 5 新增突破与边界 | Phase 5 证据等级 | 独立复核裁决 |
| :--- | :--- | :--- | :---: | :--- |
| **全阶 $m \ge 3$ 维数无关局部定理** | 等级 B（第三轮解析证明与 Python/SymPy 核验，`lean: not_run`） | **升级至等级 A**：全维、全阶 $m \ge 3$、全 $n \ge 1$ 及 $n = \infty$ 局部定量下界、$(E_{n,m})$、$(L_{n,m})$、$(\mathcal{C}_m)$、非对易严格正性与零半径恒等式全部机检证明（29 模块，18 导出声明三公理通过） | **等级 A** | `acceptable` |
| **$d = 3$ 全 $n$ 与连续极限四次定理** | 等级 B（第五轮精确整数证书与 C++/GMP 验证器，`lean: not_run`） | **升级至等级 A**：$d = 3$ 全 $n \ge 1$ 任意半正定 $A$（含奇异 $A$）与任意复 Hermitian $B$ 四次主定理、$(E_{n,4})$、$(L_{n,4})$、$(L_{4,m})$ 及连续极限 $(\mathcal{C}_4)$ 全部机检证明（1,451 模块，1,389 列 `directCheck`，6 条旗舰定理） | **等级 A** | `acceptable` |
| **全维任意 Hermitian $B$ 四次 $(E_{n,4})$** | 等级 A：$n \in \{4,8,11,12,16\}$；等级 B：$1 \le n \le 16$ | **扩展至 $1 \le n \le 36$**：固化 $n = 17 \dots 32$ 并新扩展 $n = 33 \dots 36$（20 份证书、4,320 正主元、86,560 目标单项式、0 残差）；同步推得全维 $(E_{4,n})$（$4 \le n \le 36$）与任意 Hermitian 指数 $(L_{n,4})$（$1 \le n \le 36$）及 $(L_{4,n})$（$4 \le n \le 36$） | **等级 B** | `acceptable` |
| **三谱 $(E_{6,6})$（任意重数、任意 Hermitian $B$）** | 等级 B：仅覆盖中带 $\rho \in [1/16, 15/16]$ | **覆满全区间 $\rho \in [0, 1]$**：补齐左右双尾（L/R 两份证书、120 Gram 块、1,792 正主元、43,740 次词求值、0 残差） | **等级 B** | `acceptable`（同上） |
| **三谱 $(E_{6,5})$（任意重数、$B \succeq 0$）** | 未闭合（仅有限谱盒或 $d=3$ 受限族） | **覆满全区间 $\rho \in [0, 1]$**：左侧引入 Pólya 乘子 $(s^2+t)$ 在 $j=2\dots 8$ 闭合 $[0,1/2]$，右侧闭合 $[1/2,1]$（72 Gram 块、1,059 正主元、18,225 次词求值、0 残差） | **等级 B** | `acceptable`（同上） |
| **三谱 $(E_{7,5})$ 与 $(E_{8,5})$（任意重数、$B \succeq 0$）** | 未覆盖一般三谱区间 | **部分推进（`closed: false`）**：严格区分单项移位覆盖（左角点 $[0,1/16]$ 仅 $k\in\{2,3\}$ 具独立 $W_k\ge 0$ 证书并覆满 $[0,1]$；右侧 $k=4$ 覆盖 $[1/16,1]$，$n=7$ 的 $k\in\{5,6,7\}$ 与 $n=8$ 的 $k=5$ 覆盖 $[1/8,1]$，$n=8$ 的 $k\in\{6,7,8\}$ 覆盖 $[1/4,1]$）与多移位 Pólya 乘子组合覆盖（左角点 $n=7,8$ 各 8 条组合记录，不构成独立 $W_k\ge 0$，详见第 4.3 节） | **等级 B（部分）** | `acceptable`（同上） |
| **固定多谱网格与连续四次结构障碍** | 第七轮 $S^j$（$j \le 3$）半路径锥障碍 | 17 组固定三/四/五谱网格精确证书（2,415 正主元、76,766 次词求值）；8 组 $\mathbb{Q}(e^{\mathbb{Q}})$ 精确分裂验证；两项精确倒数核障碍（$\sinh(d)/d$ 的 $\lambda_{\min} < -2/3$，六次对顶点核 $\lambda_{\min} = -1/72$） | **等级 B** | `acceptable`（同上） |
| **连续 Schur 乘子扫描与左角点复 $B$ 监测** | 既有数值搜索无反例 | 32 组 Kosaki/Laplace 正定性与双曲倒数核负性扫描；$(7,5),(8,5)$ 左角点 47,988 次双精度评估、676 个互异浮点负点 + 16 个最低端点共 **692 次精确有理复算全部严格为正（0 反例）** | **数值探索** | `acceptable`（同上，独立重放字节一致） |

---

## 2. 靶标 5B-1：全阶 $m \ge 3$ 维数无关局部精化 BMV 定理（等级 A）

靶标 5B-1 位于 `Conjectures/RefinedBMV/lean_phase5_r3/`，将此前仅停留在等级 B 解析证明的全阶 $m \ge 3$ 维数无关局部精化 BMV 定理完整形式化为 Lean 4.34.1 内核定理，并构建了 Phase 5 窄导入共享底座。

### 2.1 数学定义与精确 Lean 陈述

在 `Conjectures/RefinedBMV/lean_phase5_r3/Interfaces.lean` 中，设矩阵阶数 $d \in \mathbb{N}$，`Mat d := Matrix (Fin d) (Fin d) ℂ`，定义以下核心对象：

1. **维数无关收敛半径**：对整数 $m \ge 3$，
   $$r_0(m) = \texttt{radius } m := \frac{1}{559\,872 \cdot 4^{m-2} \cdot m^2 (m^2 - 1)}.$$
2. **矩阵 $B$ 的容许类**：`shape m B := B.IsHermitian ∧ (Even m ∨ B.PosSemidef)`，即偶数阶允许任意复 Hermitian 矩阵 $B$，奇数阶要求 $B \succeq 0$。
3. **谱中心化与局部窗口**：`centered m H K c r` 表示 $K = K^*$、$\|K\|_{\mathrm{op}} \le 1$、$0 \le r \le r_0(m)$ 且 $H = c I + r K$；`window m H := ∃ K c r, centered m H K c r`。模块 `Spectral.lean` 中的 `spectral_window` 定理证明了：对任意 Hermitian 矩阵 $H$ 与 $r > 0$，谱直径条件 $\operatorname{diam}(\operatorname{spec}_{\mathbb{R}}(H)) \le 2r$ 严格等价于存在 Hermitian $K$（$\|K\|_{\mathrm{op}} \le 1$）与 $c \in \mathbb{R}$ 满足 $H = cI + rK$。
4. **对易子能量泛函**（落实设计审查中的运算符优先级修正，指数 $m-2$ 绑定于整个 $\max$）：在 $B$ 的特征基中记特征值为 $b_i$、变换后矩阵为 $X = U^* K U$，
   $$E_m(K, B) = \texttt{energy } m\; K\; B\; h := \sum_{i,j} \|X_{ij}\|^2 (b_j - b_i)^2 \big(\max(|b_i|, |b_j|)\big)^{m-2}.$$
   模块 `Energy.lean` 中的 `energy_zero` 证明了 $E_m(K, B) = 0 \iff [K, B] = 0$。

主模块 `Conjectures/RefinedBMV/lean_phase5_r3/Phase5R3Master.lean` 导出以下 9 条核心定理（均置于 `RefinedBMV.Phase5R3` 命名空间，与 `Conjectures/RefinedBMV/lean_phase5_r3/Phase5R3Spec.lean` 中的显式陈述逐字内核定义等价）：

```lean
theorem localBound_all_m (d n m : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) : LocalBound d n m
-- 即对一切 A ≻ 0、容许 B、中心化 n·log(A) = cI + rK（0 ≤ r ≤ radius m）：
-- Real.exp c * r^2 * energy m K B h.1 / (8 * m * (m + 1)) ≤ defect n m A B

theorem localE_all_m (d n m : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) : LocalE d n m
-- 即对一切 A ≻ 0、B ⪰ 0 且 n·log(A) 落在 window m 内，(E_{n,m}) 成立

theorem localL_all_m (d n m : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) : LocalL d n m
-- 即对一切 Hermitian α, β 且 n·α 落在 window m 内，(L_{n,m}) 成立

theorem localC_all_m (d m : ℕ) (hm : 3 ≤ m) : LocalC d m
-- 即对一切 Hermitian H、容许 B、中心化 H = cI + rK（0 ≤ r ≤ radius m）：
-- Real.exp c * r^2 * energy m K B h.1 / (8 * m * (m + 1)) ≤ continuousDefect m H B

theorem target_r3_all_m :
    ∀ d m : ℕ, 3 ≤ m → LocalC d m ∧
      ∀ n : ℕ, 1 ≤ n → LocalBound d n m ∧ LocalE d n m ∧ LocalL d n m

theorem strict_finite {d n m : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (A B : Mat d) (hA : A.PosDef) (hB : shape m B)
    (hw : window m ((n : ℝ) • CFC.log A)) (hne : ¬ Commute ((n : ℝ) • CFC.log A) B) :
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re < (RefinedBMV.wordAvg n m A B).re

theorem strict_continuum {d m : ℕ} (hm : 3 ≤ m)
    (H B : Mat d) (hH : H.IsHermitian) (hB : shape m B)
    (hw : window m H) (hne : ¬ Commute H B) : 0 < continuousDefect m H B

theorem trace_derivative {d : ℕ} (m : ℕ) (H B : Mat d) :
    iteratedDeriv m (fun t : ℝ => (exp (H + (t : ℂ) • B)).trace.re) 0 =
      ∑' k, (RefinedBMV.wordAvg k m H B).re / k.factorial

theorem zero_radius {d n m : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (c : ℝ) (B : Mat d) :
    defect n m (exp ((n : ℝ)⁻¹ • c • (1 : Mat d))) B = 0 ∧
      continuousDefect m (c • (1 : Mat d)) B = 0
```

上述定理对任意维数 $d \in \mathbb{N}$、任意阶数 $m \ge 3$、任意正整数 $n \ge 1$ 及连续极限 $n = \infty$ 均一致成立，且对 $B$ 的谱与条件数不加任何限制。

### 2.2 窄导入 `SpecDefeq` 前置核验与证明架构

由于冻结的 `Conjectures/RefinedBMV/lean/Foundation.lean` 使用了全量 `import Mathlib`，若所有新模块直接导入 `Foundation`，单次构建常驻内存将超过 6.5 GiB。为此，靶标 5B-1 建立了以下三层架构：

1. **窄导入同源镜像与纯 `rfl` 内核绑定**：`FrozenMirror.lean`（95 行）仅以精准的 `Mathlib.*` 子模块逐字复述 9 项冻结核心定义（`wordProd`、`wordSum`、`wordAvg`、`ConjectureE`、`compositions`、`kappaKernel`、`deltaKernel`、`pathWeight`、`ConjectureL`）。前置核验模块 `Conjectures/RefinedBMV/lean_phase5_r3/SpecDefeq.lean`（47 行）同时导入冻结的 `Foundation`、`ArakiLiebThirring` 与 `FrozenMirror`，对全部 9 项常量逐一以纯 `rfl` 证明其与冻结定义内核定义相等（无 `simp`、无重写、无传输）。因此所有内部证明模块均可在约 3.3 GiB 内存下编译，而顶层 `Phase5R3Master` 自动直接落回原始 `RefinedBMV.wordAvg`、`RefinedBMV.ConjectureE` 与 `RefinedBMV.ConjectureL`。
2. **29 个模块的层次化证明链**（共 3,496 行）：
   - **基础与连续极限层**：`FrozenMirror`、`SpecDefeq`、`Interfaces`、`Energy`、`Spectral`、`Quadratic`、`CompositionMoments`、`CompositionTrace`、`CompositionVariance`、`WordSeries`、`TraceSeries`、`BinomialShift`、`ContinuumBase`、`ContinuumLimit`。其中 `ContinuumLimit.lean` 建立有限阶词平均与指数迹 $m$ 阶导数之间的极限关系，同时被靶标 5B-2 零副本直接复用。
   - **二阶主项层**：`QuadraticTrace`、`GapMoments`、`GapTrace`、`GapQuadratic`。将中心化缺陷按 $r$ 的幂级数展开，证明 0 阶与 1 阶矩差为零，2 阶系数严格不小于 $\frac{1}{4m(m+1)} E_m(K, B)$（有限阶另乘因子 $1 + m/n > 1$），核心标量下界由 `Quadratic.Dm_lower` 给出：$(a-b)^2 \max(|a|,|b|)^{m-2} \le 2 D_m(a,b)$。
   - **高阶余项与二进壳估计层**：`WordSwaps`、`HilbertSchmidt`、`FirstExit`、`DyadicShells`、`ShellStep`、`MarkedTrace`、`WordBound`、`TailBound`。把每对含 $k$ 个 $K$ 与 $m$ 个 $B$ 的词迹之差分解为相邻交换与反转产生的双标记对易子迹，按 $|B|$ 的谱投影二进分壳，沿锚点双向首次离开路径将两个计费块落入 Hilbert–Schmidt 范数、其余块落入算子范数，导出与维数 $d$ 无关的界 $L_m k^7 E_m(K, B)$；在 $0 \le r \le r_0(m) \le 1/4$ 时由 $\sum_{k \ge 3} k^7 r^{k-2}/k! \le 729 r$ 收敛求和，扣除余项后保留一半二阶正下界。
   - **组装与导出层**：`LocalTheorem`、`Phase5R3Master`、`Phase5R3Spec`。`localL_all_m` 通过调用冻结模块中的 Araki–Lieb–Thirring 定理 `RefinedBMV.trace_exp_add_le_trace_pow` 从 `localE_all_m` 推出。

### 2.3 公理审计、资源实测与独立冷编译复现

`Conjectures/RefinedBMV/lean_phase5_r3/verify.sh` 的正式验证记录于 `Conjectures/RefinedBMV/lean_phase5_r3/verification.log`（第 224–450 行）：

- **禁用构造扫描**：全目录 29 个 `.lean` 文件命中数为 `0`（`forbidden symbols outside allowlist: 0`）。
- **构建与内存实测**：内部 25 个窄导入模块（`Interfaces` 至 `LocalTheorem`）单进程常驻内存位于 **`1.73–3.27 GiB`**（精确范围 `1,815,996–3,424,960 KiB`，进程树采样峰值 `3,435,136 KiB ≈ 3.28 GiB`），合并墙钟 `309 s`；含全量冻结导入的桥接模块 `SpecDefeq`（`6.54 GiB`）、`Phase5R3Master`（`6.56 GiB`）与 `Phase5R3Spec`（`6.56 GiB`，进程树峰值 `6,890,284 KiB ≈ 6.57 GiB`）均严格低于 `7.0 GiB`。
- **公理闭包审计**：`audit_imports.py` 调用 `./scripts/verify_axioms.sh --statement-module Phase5R3Spec` 对 6 个模块共 **18 项导出声明**逐一核验（`Phase5R3Master` 9 项、`Interfaces` 1 项、`Energy` 2 项、`Spectral` 2 项、`Quadratic` 1 项、`CompositionMoments` 3 项），全部 `theorem/origin/type checks passed`，依赖公理严格为 `[propext, Classical.choice, Quot.sound]`，审计进程树峰值 `5,893,304 KiB ≈ 5.62 GiB`。
- **产物体积**：`.olean_r3` 共 29 个对象文件，总计 `12,951,400` 字节（**`12.35 MiB`**），远低于 `80 MiB` 预算上限。
- **独立复核**：在 `/tmp` 隔离环境下对全部 29/29 模块完成从零冷编译（耗时 `433 s`，峰值 RSS `6.88 GiB`），复核 18/18 导出声明严格三公理通过，裁决为 `acceptable`。

---

## 3. 靶标 5B-2：$d = 3$ 全 $n \ge 1$ 与连续极限 $n = \infty$ 四次精化 BMV 定理（等级 A）

靶标 5B-2 位于 `Conjectures/RefinedBMV/lean_phase5_r5/`，将此前第五轮的 $d = 3$ 四次零间隙等级 B 证书彻底形式化为 Lean 4.34.1 内核定理，且无条件覆盖所有正整数 $n \ge 1$、连续极限 $n = \infty$、任意半正定矩阵 $A$（包含奇异矩阵）以及任意复 Hermitian 矩阵 $B$。

### 3.1 六条旗舰定理的精确陈述

主模块 `Conjectures/RefinedBMV/lean_phase5_r5/Phase5R5Master.lean` 导出以下 6 条旗舰定理（均置于 `RefinedBMV.Phase5R5` 命名空间，与 `Conjectures/RefinedBMV/lean_phase5_r5/Phase5R5Spec.lean` 逐项匹配）：

```lean
theorem quartic_d3_all_n_hermitian :
    ∀ (n : ℕ), 1 ≤ n → ∀ (A B : Mat 3), A.PosSemidef → B.IsHermitian →
      (((A ^ ((n : ℝ) / 4) * B) ^ 4).trace).re ≤ (RefinedBMV.wordAvg n 4 A B).re

theorem conjectureE_d3_all_n_quartic :
    ∀ (n : ℕ), 1 ≤ n → RefinedBMV.ConjectureE 3 n 4

theorem conjectureL_d3_all_n_quartic :
    ∀ (n : ℕ), 1 ≤ n → RefinedBMV.ConjectureL 3 n 4

theorem conjectureL_d3_all_m_quartic :
    ∀ (m : ℕ), 1 ≤ m → RefinedBMV.ConjectureL 3 4 m

theorem quartic_d3_continuum_hermitian :
    ∀ (H B : Mat 3), H.IsHermitian → B.IsHermitian → 0 ≤ continuousDefect 4 H B

theorem target_r5_d3_quartic :
    (∀ H B : Mat 3, H.IsHermitian → B.IsHermitian → 0 ≤ continuousDefect 4 H B) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∀ A B : Mat 3, A.PosSemidef → B.IsHermitian →
        (((A ^ ((n : ℝ) / 4) * B) ^ 4).trace).re ≤ (RefinedBMV.wordAvg n 4 A B).re) ∧
      RefinedBMV.ConjectureE 3 n 4 ∧ RefinedBMV.ConjectureL 3 n 4
```

值得强调的是，与许多仅对半正定 $B$ 成立的结果不同，`quartic_d3_all_n_hermitian` 与 `quartic_d3_continuum_hermitian` 对**任意复 Hermitian $B$** 成立；`conjectureE_d3_all_n_quartic`、`conjectureL_d3_all_n_quartic` 及由 `RefinedBMV.conjectureL_symm` 导出的对称项 `conjectureL_d3_all_m_quartic` 直接衔接 Phase 1 冻结定义。

### 3.2 从奇异闭包到连续极限的完整推导链

靶标 5B-2 在架构上直接复用 `lean_phase5_r3/` 中的共享底座与连续极限模块（零文件复制），构造了六段严格的机检证明链：

1. **三元五次加边行列式归约（`Walk.lean`、`WalkBridge.lean`、`Schur.lean`、`Border.lean`、`BorderSymmetry.lean`）**：在 $A$ 的特征基中将 81 条四步闭路的实迹缺陷配成关于对角元 $z_i = B_{ii}$ 与相位实部 $\tau = \operatorname{Re}(B_{01}B_{12}B_{20})$ 的二次型。利用 `BinaryEdge.binary_edge_posDef`（对互异正谱与非零非对角元证明 $3 \times 3$ 边矩阵 `edgeM` 严格正定，核心常数主元由 `BinaryData.lean` 与 `BinaryEdgeStrict.lean` 机检验证：`w1_constant_term_pos : 276480 > 0`、`det_constant_term_pos : 42807066624000 > 0`），经 Schur 补归约为关于边模平方的三元五次齐次多项式 `borderPoly` 非负。
2. **对称扇区与三组紧供体 AM–GM 比较（`Donors.lean`、`Boundary.lean`、`StrictAlgebra.lean`）**：`BorderSymmetry.lean` 经坐标置换将任意互异正谱化归为严格升序谱 $0 < a_0 < a_1 < a_2$；12 个含零指数单项式由 `Boundary.lean` 直接证非负，其余 6 个内部单项式通过 3 个直接正项 $(3,1,1),(2,2,1),(2,1,2)$ 与 6 个加权供体组合（$113 + \tfrac{1}{8}\cdot 212$、$113 + 1\cdot 014$、$122 + 1\cdot 212$、$122 + \tfrac{3}{2}\cdot 032$、$131 + \tfrac{2}{3}\cdot 221$、$131 + 6\cdot 041$，记为 `NineRows`）在非负象限上一次性覆盖，其中 $(1,3,1)$ 的配权满足 $rs = 4ac = 4$ 严格取等。
3. **无低阶缺口的统一仿射 $M = n - 1$ 展开与 Kronecker 源恒等式（`Homogeneous.lean`、`Poles.lean`、`MixedPoles.lean`、`IdentityKernel.lean`、`Kronecker.lean`、`SignedWord.lean`、`SignedProof.lean`、`SourceVerified.lean`）**：相比第五轮等级 B 证书需逐一枚举 568 个低阶固定行（$1 \le n \le 64$），Phase 5 形式化采用以 $M = n - 1 \ge 0$ 为参数的**无序仿射 Newton 湮灭**方案，彻底消除了全部 568 个低阶分支，使 9 行仿射源对一切 $n \ge 1$ 统一成立。`SourceVerified.source_identity` 通过有符号 Kronecker 打包求值核验了全部 9 份静态数据源 `AffineRow*.lean` 与解析留数多项式的精确恒等。
4. **二维仿射 Newton 扫描与 1,389 列完备覆盖（`WordKernel.lean`、`AffinePoly.lean`、`SweepCorrectness.lean`、`RadixSoundness.lean`、`NewtonChain.lean`、`DirectProof.lean`、`DirectReplay.lean`、`ColumnCover.lean`、`CertifiedRows.lean`）**：通过 `DirectReplay.direct_sound` 与 `CertifiedRows.certified_rows`，将 9 行仿射数据的全部 1,389 列混合 Newton 主元多项式在 Lean 内核中逐列 `decide +kernel` 认证为全非负整数系数，结合 `NewtonChain.lean` 反向积分导出 $s, t \ge 0$ 上指数多项式一致非负。
5. **从严格内部到任意半正定 $A$ 的奇异闭包（`QuarticTheorem.lean`、`SingularClosure.lean`）**：`QuarticTheorem.hermitian_of_paths` 先对正定 $A \succ 0$ 由酉对角化与路径展开建立缺陷非负；`SingularClosure.quartic_continuous` 调用 Mathlib 连续泛函演算的 `CFC.continuousOn_nnrpow` 证明 $A \mapsto D_{n,4}(A,B)$ 在半正定锥 $\{A \mid 0 \le A\}$ 上连续；`SingularClosure.singular_closure` 沿正定逼近路径 $A + tI$（$t \to 0^+$）将结论严格闭合至含零特征值与重复特征值的全部 $A \succeq 0$。
6. **从全 $n \ge 1$ 有限阶到连续极限 $(\mathcal{C}_4)$（`SingularClosure.continuum_of_finite`）**：直接复用 `lean_phase5_r3/ContinuumLimit.lean` 的极限引理 `defect_limit`，对任意 Hermitian $H, B$ 取 $A_n = e^{H/n} \succ 0$，由 $D_{n,4}(e^{H/n}, B) \ge 0$ 令 $n \to \infty$ 一步推出 `quartic_d3_continuum_hermitian`。

### 3.3 纯 GMP `Nat` 内核提速 >462 倍实测与根因复盘

在靶标 5B-2 推进初期，最重单列 `AffineCheck122_3_2_032_220`（行 `122_3_2_032` 第 220 列）在原型实现下运行至 `5,107.87 s`（记录于未纳入 Git 版本库的本地过程原型计时日志 `lean_phase5_r5/logs/Heavy_122_3_2_032_l220.log`，被信号 15 终止，`exit=143`）仍未能完成内核归约。经算法与内核表示重构后，该列的正式构建实测降至 **`11.04 s`**、峰值 RSS **`1,691,484 KiB`（`1.61 GiB`）**（记录于 `lean_phase5_r5/verification.log`），在独立复核冷编译重放中实测为 **`17.55 s` / `1.62 GiB`**，相对原型实现获得 **$> 462\times$** 的端到端内核提速。

**关于 Lean 4.34.1 内核提速根因的诚实勘正**：前期诊断曾推测性能瓶颈主要源于内核中 `Nat.land` 与位移操作未走原生归约；但在独立代码审查与内核核验中确认，**Lean 4.34.1 内核本身已经支持 `Nat.land` 与位移的原生归约**。上述超过 462 倍的实质性提速并非来自绕开位运算本身，而是来源于 `WordKernel.lean` 中的四项结构性重构（同时正式源码中也已彻底清除了位运算操作）：

1. **有符号值拆分（`Word` 的 `pos` / `neg` 双非负通道）**：以无符号大整数对 `(pos, neg)` 替代带符号整数加减，避免内核反复构造与规约 `Int` 构造子；
2. **分治除法与取模（`laneCheck` 二分递归切分）**：按 $2^k$ 车道树形二分拆解大整数，将线性逐车道剥离降为对数深度分治 `Nat.div` / `Nat.mod`，充分触发 GMP 大整数乘除加速；
3. **十六进制分块字面量解析器（`digits` 宏）**：在阐述期（elaboration）每 15 个十六进制字符折叠一次，仅向内核提交单个 `mkRawNatLit` 原始自然数字面量，避免巨型算术表达式树进入内核；
4. **直接列投影（`directWords` / `directCheck`）**：跳过完整前缀表格展开，直接由源条带 `Strip` 按前缀乘子投影计算目标列，大幅削减冗余前缀扫描。

### 3.4 1,451 模块规模、1,389 列覆盖核验与公理审计

`Conjectures/RefinedBMV/lean_phase5_r5/` 全部顶层正式 `.lean` 文件共计 **1,451 个**（源码总计 `58,167,014` 字节），结构分解精确如下：

- **66 个手写核心与桥接模块**：涵盖代数归约、奇异闭包、内核算术正确性、Kronecker 恒等式、传输证明及顶层组装；
- **1,385 个确定性生成模块**（由 `generate_r5.py` 生成，独立复核实测 `107.14 s` 逐字节完全复现）：含 `BinaryData.lean`（1）、`Border.lean`（1）、9 份 `AffineRow*.lean`、9 份 `AffineCertified*.lean`、6 份 `Rebase*.lean` 以及 **1,359 个 `AffineCheck*.lean` 列核验文件**。

> **模块数设计预算演进说明**：`phase5_design/PHASE5_DESIGN.md` 中的原 76 个核心模块设计预算（R3 17 模块 + R5 59 模块）在实现阶段已演进为当前 **R3 + R5 合并共 1,480 个形式化 Lean 模块**（其中 R3 为 **29 个模块**，R5 单独采用 **1,451 个按列切分（per-column）Lean 模块架构**：66 个手写核心与桥接模块 + 1,385 个生成模块），以支持按列高效并发编译与受控单核内存；同时，实测 `.olean` 联合体积预算（R3 + R5 合并 `106.18 MB ≤ 159.37 MB`）与单进程峰值 RSS 上限（`6.90 GiB ≤ 7.5 GiB`）均严格满足。

9 个仿射行在 `AffineCheck*.lean` 中承载的全部 `directCheck` 列核验定理分布如下（除行 `311` 按每文件 2 列打包外，其余 8 行均为每文件 1 列）：

| 仿射行标签 | $x$ 轴节点数 | $y$ 轴列数（`directCheck` 定理数） | `AffineCheck` 文件数 | 对应认证汇总模块 |
| :--- | ---: | ---: | ---: | :--- |
| `311` | 133 | 61 | 31 | `AffineCertified311` |
| `221` | 161 | 113 | 113 | `AffineCertified221` |
| `212` | 113 | 113 | 113 | `AffineCertified212` |
| `113_1_8_212` | 127 | 159 | 159 | `AffineCertified113_1_8_212` |
| `113_1_014` | 66 | 187 | 187 | `AffineCertified113_1_014` |
| `122_1_212` | 165 | 189 | 189 | `AffineCertified122_1_212` |
| `122_3_2_032` | 139 | 221 | 221 | `AffineCertified122_3_2_032` |
| `131_2_3_221` | 189 | 159 | 159 | `AffineCertified131_2_3_221` |
| `131_6_041` | 161 | 187 | 187 | `AffineCertified131_6_041` |
| **合计** | — | **1,389** | **1,359** | **9 个汇总模块 → `CertifiedRows`** |

正式终验日志 `Conjectures/RefinedBMV/lean_phase5_r5/verification.log` 记录了完整的构建、公理审计与体积核验指标：

- **禁用构造扫描**：全目录 1,451 个 `.lean` 文件命中数为 `0`（`forbidden symbols outside allowlist: 0`）。
- **构建与峰值内存**：队列中 1,448 个前置模块累计单核耗时 `32,129.39 s`（约 8.92 核时，多槽并行可大幅缩短墙钟），内部模块峰值 RSS 为 `5,781,032 KiB ≈ 5.51 GiB`（位于 `AffineCheck131_2_3_221_106`）；收尾阶段 `--finalize` 重建 `CertifiedRows`（`6.48 s`、`3.58 GiB`）、`Phase5R5Master`（`12.87 s`、`6.90 GiB`）与 `Phase5R5Spec`（`12.07 s`、`6.90 GiB`），全流程进程树采样峰值 `7,232,792 KiB ≈ 6.90 GiB`（严格低于 `7.5 GiB` 及 `8.0 GiB` 上限）。
- **公理闭包审计**：`verify.sh --finalize` 通过 `./scripts/verify_axioms.sh --statement-module Phase5R5Spec` 逐项审计 9 个模块共 **33 项导出声明**——`Phase5R5Master`（6 项旗舰定理）、`SourceVerified`（1）、`CertifiedRows`（1）、`BinaryEdge`（1）、`DirectReplay`（1）、`RadixSoundness`（10）、`BinaryEdgeStrict`（6）、`AffinePoly`（5）、`SweepCorrectness`（2）——全部通过定理存在性、模块来源与类型签名核验，公理闭包严格限于 `[propext, Classical.choice, Quot.sound]` 或其子集（其中 `RadixSoundness` 6 项仅用 `[propext]`，`SweepCorrectness.sweep_sound` 仅用 `[propext, Quot.sound]`）。
- **产物体积**：`.olean_r5` 共 1,451 个对象文件，`object_bytes = 93,151,352`（`88.84 MiB`），目录总计 `total_bytes = 93,233,272`（**`88.91 MiB`**）；与 `lean_phase5_r3/.olean_r3` 合并总计 `106,184,672` 字节（**`101.27 MiB` / `106.18 MB`**），大幅低于 `159.37 MB` 的设计预算及 `200 MB` 硬上限。
- **独立复核**：完成只读独立复核，裁决为 `acceptable`：独立重放 `generate_r5.py` 在 `107.14 s` 内逐字节复现全部 1,385 个生成模块；在隔离环境冷编译 24/24 个核心与代表性叶子模块（耗时 `224.47 s`，峰值 RSS `6.90 GiB ≤ 7.5 GiB`）；并在独立冷编译得到的 `Phase5R5Master.olean` 与 `Phase5R5Spec.olean` 上重新执行公理审计，复核了 **31/31 项核心声明子集**（6 项旗舰定理 + 25 项核心健全性引理），与上述 `lean_phase5_r5/verification.log` 的完整 9 组 **33/33 项导出声明**（6 项旗舰定理 + 其余 8 个模块共 27 项健全性引理）口径一致，全部严格三公理通过。

---

## 4. 轨道 5A：一般阶 $m \ge 4$ 精确有理证书、连续极限障碍与定向反例监测

轨道 5A 交付目录为 `Conjectures/RefinedBMV/phase5_general_m/`，汇总于 `FINDINGS_PHASE5_GENERAL_M.json` 与 `verification.log`。其独立主验证器 `verify_phase5_general_m.py` 仅使用纯 Python 标准库即可完整重放全部 **29 份精确有理证书**（可选调用 `python-flint` 加速精确有理秩计算，独立复核已用纯标准库 `/usr/bin/python3 -B` 全量验证），严禁导入任何求解器，并在解析阶段通过严格钩子拒绝任何 JSON 浮点字面量、`NaN`/`Infinity` 与重复键。此外，汇总生成脚本 `solvers/make_findings.py` 对 `corner_watch_results.json` 中记录的全部 **692 次角点监测精确求值**执行实时纯标准库 `GaussianRational` 无舍入重算（直接由 `(x1, x2, L_entries)` 重算并核验严格为正、符号、位数与精确分数串，耗时约 `84–94 s`）；历史构造脚本（`quartic_push.py`、`quartic_push_reduced.py`、`quintic_left_corner.py` 与 `extract_probe_certs.py`）统一通过 `solvers/probe_stack.py`（分别支持 `--solver-dir` 与 `--probe-dir` 参数）解析可选的设计前数值搜索栈，因设计前本地探索目录（`probes_5a/`、`probes_5c_counterexample/`）不纳入 Git 版本库，干净检出环境下可保持零 `ModuleNotFoundError`（缺失可选栈时仅输出单条提示退出，且证书重放完全不依赖该栈）。

**全部 29 份证书精确有理重放总计**（证据等级：**等级 B**，`lean: not_run`）：
- **严格正有理 $LDL^\top$ 主元总数**：**13,452**（四次全维 4,320 + 三谱 $(E_{6,6})$ 1,792 + 三谱 $(E_{6,5})$ 1,059 + 三谱 $(E_{7,5})$ 1,841 + 三谱 $(E_{8,5})$ 2,025 + 固定多谱网格 2,415）；
- **精确恒等式检验总数**：**290,901**（四次目标单项式 86,560 + 三谱 $(E_{6,6})$ 词求值 43,740 + 三谱 $(E_{6,5})$ 词求值 18,225 + 三谱 $(E_{7,5})$ 词求值 31,590 + 三谱 $(E_{8,5})$ 词求值 34,020 + 固定多谱网格词求值 76,766）；
- **非零多项式或词求值残差**：**0**（`RESULT: PASS`）。

### 4.1 全维任意 Hermitian $B$ 四次 $(E_{n,4})$ 推进至 $n \le 36$（等级 B）

轨道 5A 将全维任意复 Hermitian $B$ 四次不等式 $(E_{n,4})$ 的精确覆盖范围由 Phase 4 基线的 $1 \le n \le 16$ 翻倍并推进至 **$1 \le n \le 36$**：完整固化并重放 $n = 17 \dots 32$（16 份证书、3,016 正主元、54,072 目标单项式），并新构造与认证了 $n = 33, 34, 35, 36$ 四阶前沿证书（4 份证书、1,304 正主元、32,488 目标单项式）。20 份新增证书累计 **4,320 个正主元**（其中基变换行满秩之和 `4,280` + 根式桥主元之和 `40`）、**86,560 个目标单项式**、**0 个非零残差**。

数学机制上，每份证书在原始谱变量 $a = (x^4, y^4, z^4, w^4)$ 上对端点对 $(x^4, z^4)$ 构造经主导锚点几何级数约化后的行满秩 Gram 块（奇数 $n$ 为 3 块、无分母 `total = 0`；偶数 $n$ 为 9 块、带固定端点可分 Laplace 分母 $\mathrm{den}(a) = (x^4+y^4+z^4+w^4)/4$，`total = 1`），叠加四次根变量上的显式根式桥平方和（$n \equiv 0 \pmod 4$ 为 0 块，$n \equiv 2 \pmod 4$ 为 2 块，奇数 $n$ 为 3 块），先在严格正谱 $A \succ 0$ 上认证，再由连续性延拓至全体半正定 $A \succeq 0$。

**新增 $n = 17 \dots 36$ 逐阶精确证书明细**：

| $n$ | 分类 | Gram 块数 | 根式桥块数 | 变换行满秩合计 | 严格正主元数 | 目标单项式数 | 清分母标志 `total` | 残差项数 |
| --: | :--- | --: | --: | --: | --: | --: | --: | --: |
| 17 | 固化复现 | 3 | 3 | 52 | 55 | 1,141 | 0 | 0 |
| 18 | 固化复现 | 9 | 2 | 147 | 149 | 1,331 | 1 | 0 |
| 19 | 固化复现 | 3 | 3 | 68 | 71 | 1,541 | 0 | 0 |
| 20 | 固化复现 | 9 | 0 | 187 | 187 | 1,771 | 1 | 0 |
| 21 | 固化复现 | 3 | 3 | 75 | 78 | 2,025 | 0 | 0 |
| 22 | 固化复现 | 9 | 2 | 207 | 209 | 2,301 | 1 | 0 |
| 23 | 固化复现 | 3 | 3 | 94 | 97 | 2,601 | 0 | 0 |
| 24 | 固化复现 | 9 | 0 | 254 | 254 | 2,925 | 1 | 0 |
| 25 | 固化复现 | 3 | 3 | 102 | 105 | 3,277 | 0 | 0 |
| 26 | 固化复现 | 9 | 2 | 277 | 279 | 3,655 | 1 | 0 |
| 27 | 固化复现 | 3 | 3 | 124 | 127 | 4,061 | 0 | 0 |
| 28 | 固化复现 | 9 | 0 | 331 | 331 | 4,495 | 1 | 0 |
| 29 | 固化复现 | 3 | 3 | 133 | 136 | 4,961 | 0 | 0 |
| 30 | 固化复现 | 9 | 2 | 357 | 359 | 5,457 | 1 | 0 |
| 31 | 固化复现 | 3 | 3 | 158 | 161 | 5,985 | 0 | 0 |
| 32 | 固化复现 | 9 | 0 | 418 | 418 | 6,545 | 1 | 0 |
| **33** | **Phase 5 新增前沿** | 3 | 3 | 168 | 171 | 7,141 | 0 | 0 |
| **34** | **Phase 5 新增前沿** | 9 | 2 | 447 | 449 | 7,771 | 1 | 0 |
| **35** | **Phase 5 新增前沿** | 3 | 3 | 196 | 199 | 8,437 | 0 | 0 |
| **36** | **Phase 5 新增前沿** | 9 | 0 | 485 | 485 | 9,139 | 1 | 0 |
| **合计（17..36）** | — | — | **40** | **4,280** | **4,320** | **86,560** | — | **0** |

**直接推论（等级 B）**：
- 合并 Phase 4C 的 $1 \le n \le 16$，全维任意 Hermitian $B$ 的 $(E_{n,4})$ 在 $1 \le n \le 36$ 全成立；
- 对任意半正定 $A, B \succeq 0$ 与 $4 \le n \le 36$，由 Araki–Lieb–Thirring（ALT）不等式与词平均对称性推出全维 **$(E_{4,n})$**（$n = 1, 2, 3$ 沿用前序阶段结果）；
- 对任意 Hermitian 指数矩阵 $\alpha, \beta$（无需半正定假设），全维 **$(L_{n,4})$**（$1 \le n \le 36$）与 **$(L_{4,n})$**（$4 \le n \le 36$；低阶 $n = 1, 2, 3$ 沿用前序阶段结果）成立（两族推论均受已认证四次阶数上界 $n \le 36$ 约束）。

### 4.2 全区间三谱 $(E_{6,6})$ 与 $(E_{6,5})$ 闭合证书（等级 B）

设半正定矩阵 $A$ 至多有三个互异特征值 $a < b < c$（重数任意，退化情形由连续性或二元谱定理涵盖），令平移量 $s = a / (c - a) \ge 0$ 与谱位置比 $\rho = (b - a)/(c - a) \in [0, 1]$。通过左右对称标号与有理参数化 $t = w^2 / (L(1+w^2))$（$L = 2$ 时 $w \in \mathbb{R}$ 覆满半区间 $[0, 1/2)$，端点由连续性衔接），轨道 5A 彻底闭合了两项全区间三谱定理：

1. **三谱 $(E_{6,6})$（任意重数、任意复 Hermitian $B$、全区间 $\rho \in [0, 1]$）**：
   - 文件 `certs/three_level_e66/L.json` 与 `R.json` 各覆盖 $[0, 1/2]$ 与 $[1/2, 1]$，均在无 Pólya 乘子（$b = 0, \lambda = 0$）下覆满全部非平凡移位 $k \in \{2, 3, 4, 5, 6\}$；
   - 共 10 条移位记录、120 个 Gram 块（L 侧 60 块 854 正主元、R 侧 60 块 938 正主元，合计 **1,792 正主元**）、**43,740 次精确有理标号词求值**（每侧 21,870 次，含插值集外校验节点），残差严格为 `0`。此前第七轮仅覆盖中带 $[1/16, 15/16]$，本次完整闭合了左右双尾。
2. **三谱 $(E_{6,5})$（任意重数、$B \succeq 0$、全区间 $\rho \in [0, 1]$）**：
   - 经中间比较项与 ALT 指数 $5/1$ 桥接后，右半区间 `certs/three_level_e65/R.json` 在 $b = 0, \lambda = 0$ 下直接覆盖 $k \in \{2, 3, 4, 5, 6\}$（5 条记录、30 个 Gram 块、441 正主元、7,290 次词求值）；
   - 左半区间 `certs/three_level_e65/L.json` 引入严格正的 Pólya 乘子 $(s^2 + t)$（$b = 1, \lambda = 1$），通过单一公共乘子族覆盖全部顶部移位 $j \in \{2, 3, 4, 5, 6, 7, 8\}$（7 条记录、42 个 Gram 块、618 正主元、10,935 次词求值），严格认证整个移位和在 $[0, 1/2]$ 上非负；
   - 两侧合计 12 条记录、72 个 Gram 块、**1,059 正主元**、**18,225 次标号词求值**，残差严格为 `0`。

### 4.3 五次三谱 $(E_{7,5})$、$(E_{8,5})$ 进展、严格分组口径与剩余开放移位（等级 B 部分）

轨道 5A 对高阶三谱五次 $(E_{7,5})$ 与 $(E_{8,5})$（任意重数、$B \succeq 0$）给出了严格的右区间覆盖与左角点 $[0, 1/16]$ 部分精确证书，同时严格区分了单块乘子组合与完整移位和闭合条件：

- **右区间完整覆盖**：`certs/extensions/e65_n7_R.json`（6 条记录、36 Gram 块、601 正主元、9,477 次词求值）对移位 $k \in \{2, 3, 4\}$ 覆盖 $[1/16, 1]$、对 $k \in \{5, 6, 7\}$ 覆盖 $[1/8, 1]$（公共右区间 $\rho \in [1/8, 1]$）；`certs/extensions/e65_n8_R.json`（7 条记录、42 Gram 块、785 正主元、11,907 次词求值）对 $k \in \{2, 3, 4\}$ 覆盖 $[1/16, 1]$、对 $k = 5$ 覆盖 $[1/8, 1]$、对 $k \in \{6, 7, 8\}$ 覆盖 $[1/4, 1]$（公共右区间 $\rho \in [1/4, 1]$）。
- **左角点 $\rho \in [0, 1/16]$ 的严格双层覆盖口径**：`certs/extensions/e65_left_corner_n7.json` 与 `e65_left_corner_n8.json` 各含 16 条精确记录（各 96 个 Gram 块、1,240 正主元、22,113 次词求值，0 残差），严格按完整乘子键 $(n, b, \lambda, j)$ 分组，并在验证器 `verify_phase5_general_m.py`、`verification.log` 与 `FINDINGS_PHASE5_GENERAL_M.json` 中强制拆分为互不混并的两张覆盖表：
  1. **单项移位覆盖（`single_shift_coverage` / `EXTENSION_SINGLE_SHIFT_COVERAGE`）**：仅当规范展开为单项 `[k, 0, 1]` 时，该记录才认证独立不等式 $W_k \ge 0$。在左角点 $[0, 1/16]$ 上，**仅 $k \in \{2, 3\}$ 具有独立单项移位证书 $W_k \ge 0$**；对一切 $k \ge 4$，左角点 $[0, 1/16]$ 均无独立 $W_k \ge 0$ 证书，且与右侧区间之间还存在中段空隙 $(1/16, 1/8)$（对应 $n = 7, k \in \{5, 6, 7\}$ 及 $n = 8, k = 5$）与 $(1/16, 1/4)$（对应 $n = 8, k \in \{6, 7, 8\}$）。合并左角点与右区间后，单项移位覆盖与开放区间精确为：
     - **$(E_{7,5})$**：$k \in \{2, 3\}$ 覆满 $[0, 1]$；$k = 4$ 仅覆盖 $[1/16, 1]$（左角点 $[0, 1/16]$ 无独立证书，与右区间并集外开放 $[0, 1/16)$）；$k \in \{5, 6, 7\}$ 仅覆盖 $[1/8, 1]$（左角点 $[0, 1/16]$ 与中段空隙 $(1/16, 1/8)$ 均开放，合并开放 $[0, 1/8)$）。
     - **$(E_{8,5})$**：$k \in \{2, 3\}$ 覆满 $[0, 1]$；$k = 4$ 仅覆盖 $[1/16, 1]$（左角点 $[0, 1/16]$ 无独立证书，并集外开放 $[0, 1/16)$）；$k = 5$ 仅覆盖 $[1/8, 1]$（左角点 $[0, 1/16]$ 与中段空隙 $(1/16, 1/8)$ 均开放，合并开放 $[0, 1/8)$）；$k \in \{6, 7, 8\}$ 仅覆盖 $[1/4, 1]$（左角点 $[0, 1/16]$ 与中段空隙 $(1/16, 1/4)$ 均开放，合并开放 $[0, 1/4)$）。
  2. **单一乘子族 Pólya 乘子组合覆盖（`multiplier_combination_coverage` / `EXTENSION_MULTIPLIER_COMBINATION_COVERAGE`）**：左角点上其余多移位记录（$n = 7$ 共 8 条、$n = 8$ 共 8 条）认证的是乘以正因子 $(s^2 + \lambda t)^b$（$b > 0$）后的多移位 Pólya 组合在 $[0, 1/16]$ 上非负——例如 $n = 7$ 的 $W_4 + t W_2 \ge 0$、$W_4 + 2t W_2 \ge 0$、$W_5 + 2t W_3 \ge 0$、$W_4 + 4t W_2 \ge 0$、$W_7 + 2t W_5 + t^2 W_3 \ge 0$、$4W_6+4tW_4 \ge 0$（$j=8$），以及 $n = 8$ 的 $W_4 + t W_2 \ge 0$、$W_5 + t W_3 \ge 0$、$W_6 + t W_4 \ge 0$、$W_4 + 2t W_2 \ge 0$、$W_6 + 2t W_4 \ge 0$、$W_4 + 4t W_2 \ge 0$、$W_6 + 4t W_4 + 4t^2 W_2 \ge 0$。**该层不声称任何单个移位 $W_k \ge 0$ 独立成立**；其开放集合不同于上述单项移位层的区间空隙，而是按每个固定乘子族 $(b, \lambda)$ 相对于完整需求集合 $j = 2 \dots n + 2b$ 所记录的 `open_shifts`（仅当同一 $(b, \lambda)$ 族覆满全部顶部移位 $j = 2 \dots n + 2b$ 时，才构成完整半区间的移位和证明）。

目前 $(E_{7,5})$ 与 $(E_{8,5})$ 均明确保持**未闭合（`closed: false`）**状态（而 $(E_{6,6})$ 与 $(E_{6,5})$ 在 $[0, 1]$ 上保持完全闭合 `closed: true`）。下表严格分列两者的单项移位覆盖、左角点多移位乘子组合记录数，以及四组测试 Pólya 乘子族 $(b, \lambda) \in \{(1,1), (1,2), (2,1), (2,2)\}$ 在 $[0, 1/16]$ 上已认证与仍开放的顶部移位 $j$：

| 目标 | 单项移位覆盖（独立 $W_k \ge 0$）与开放区间 | 左角点多移位乘子组合覆盖（$[0, 1/16]$，非独立 $W_k \ge 0$） | 乘子族 $(b,\lambda)$ | 需求范围 $j$ | 已认证移位 $j$ | 仍开放移位 $j$ |
| :--- | :--- | :--- | :---: | :---: | :--- | :--- |
| **$(E_{7,5})$**<br>(`closed: false`) | $k \in \{2,3\}$：覆满 $[0,1]$；<br>$k = 4$：仅证 $[1/16,1]$（**开放 $[0, 1/16)$**）；<br>$k \in \{5,6,7\}$：仅证 $[1/8,1]$（**开放 $[0, 1/8)$**） | 共 **8 条**多移位组合记录：<br>$(1,1,j=4)$：$W_4+tW_2$；<br>$(1,2,j=4,5)$：$W_4+2tW_2,\; W_5+2tW_3$；<br>$(2,1,j=4,5,7)$：$W_4+2tW_2,\; W_5+2tW_3,\; W_7+2tW_5+t^2W_3$；<br>$(2,2,j=4,8)$：$W_4+4tW_2,\; 4W_6+4tW_4$ | $(1,1)$ | $2 \dots 9$ | $2,3,4$ | $5,6,7,8,9$ |
| | | | $(1,2)$ | $2 \dots 9$ | $2,3,4,5$ | $6,7,8,9$ |
| | | | $(2,1)$ | $2 \dots 11$ | $2,3,4,5,7$ | $6,8,9,10,11$ |
| | | | $(2,2)$ | $2 \dots 11$ | $2,3,4,8$ | $5,6,7,9,10,11$ |
| **$(E_{8,5})$**<br>(`closed: false`) | $k \in \{2,3\}$：覆满 $[0,1]$；<br>$k = 4$：仅证 $[1/16,1]$（**开放 $[0, 1/16)$**）；<br>$k = 5$：仅证 $[1/8,1]$（**开放 $[0, 1/8)$**）；<br>$k \in \{6,7,8\}$：仅证 $[1/4,1]$（**开放 $[0, 1/4)$**） | 共 **8 条**多移位组合记录：<br>$(1,1,j=4,5,6)$：$W_4+tW_2,\; W_5+tW_3,\; W_6+tW_4$；<br>$(1,2,j=4,6)$：$W_4+2tW_2,\; W_6+2tW_4$；<br>$(2,1,j=4)$：$W_4+2tW_2$；<br>$(2,2,j=4,6)$：$W_4+4tW_2,\; W_6+4tW_4+4t^2W_2$ | $(1,1)$ | $2 \dots 10$ | $2,3,4,5,6$ | $7,8,9,10$ |
| | | | $(1,2)$ | $2 \dots 10$ | $2,3,4,6$ | $5,7,8,9,10$ |
| | | | $(2,1)$ | $2 \dots 12$ | $2,3,4$ | $5,6,7,8,9,10,11,12$ |
| | | | $(2,2)$ | $2 \dots 12$ | $2,3,4,6$ | $5,7,8,9,10,11,12$ |

### 4.4 17 组固定多谱网格精确证书（等级 B）

文件 `certs/extensions/fixed_grids.json` 归档并独立重放了 **17 组固定多谱网格**的精确有理 Gram 证书（合计 **2,415 正主元**、**76,766 次标号词求值**，残差严格为 `0`），按类型分为三组：
- **9 组无权 $(E_{6,6})$ 网格**（任意重数、任意 Hermitian $B$）：5 组三谱网格 $(0,1,32)$、$(0,1,128)$、$(0,31,32)$、$(0,127,128)$、$(0,1023,1024)$（各 51 正主元、729 词）；2 组四谱网格 $(1,2,9,43)$、$(0,1,8,17)$（各 156 正主元、4,096 词）；2 组五谱网格 $(1,2,4,8,16)$、$(0,1,2,7,13)$（各 370 正主元、15,625 词）；
- **4 组五谱 $(E_{5,5})$ 网格**（任意重数、$B \succeq 0$）：$(0,1,3,11,19)$、$(1,2,4,8,16)$、$(0,1,2,3,100)$、$(2,3,7,15,31)$（各 120 正主元、3,125 词）；
- **4 组缩放 Laplace Schur 核 $(E_{6,6})$ 网格**（`scaled_schur: true`）：$(0,1,32)$、$(0,31,32)$、$(1,2,9,43)$、$(1,2,4,8,16)$（正主元分别为 51、51、156、370）。

### 4.5 $\mathbb{Q}(e^{\mathbb{Q}})$ 精确分裂、倒数核结构障碍（等级 B）与 Schur 乘子扫描（数值）

文件 `Conjectures/RefinedBMV/phase5_general_m/solvers/continuum_c4_results.json` 记录了轨道 5A 对一般维数连续四次极限 $(\mathcal{C}_4)$ 的精确代数分析与数值扫描结果：

1. **对顶点双曲分裂恒等式的精确验证（等级 B）**：对 Hermite–Genocchi 四节点单纯形积分的对顶点分裂恒等式
   $$6[h_0,h_1,h_2,h_3]\exp = 6\int_0^1 s(1-s)\,e^{\frac{s}{2}(h_0+h_2)+\frac{1-s}{2}(h_1+h_3)}\frac{\sinh\!\big(\frac{s}{2}(h_0-h_2)\big)}{\frac{s}{2}(h_0-h_2)}\frac{\sinh\!\big(\frac{1-s}{2}(h_1-h_3)\big)}{\frac{1-s}{2}(h_1-h_3)}\,ds,$$
   在 8 组互异有理节点（$(0,1,2,3)$、$(0,1,3,7)$、$(0,2,5,11)$、$(0,3,4,10)$、$(1,2,8,13)$、$(0,5,6,17)$、$(2,3,7,12)$、$(0,1,9,20)$）上，利用互异有理指数函数 $\{e^q : q \in \mathbb{Q}\}$ 在 $\mathbb{Q}$ 上的线性无关性，直接对左右两端的精确有理系数逐指数比对，8/8 组系数残差严格为 `0`。
2. **两项精确倒数核结构障碍（等级 B，NO-GO）**：
   - **双曲倒数核 $\sinh(d)/d$ 不定号**：作为无穷可分正定 Kosaki 核 $d/\sinh(d)$ 的倒数，函数 $\sinh(d)/d$ 在任意两点距为 $2$ 的节点上生成 $2 \times 2$ 主子阵 $\begin{pmatrix} 1 & \sinh(2)/2 \\ \sinh(2)/2 & 1 \end{pmatrix}$。由级数截断 $\sinh 2 = \sum_{k \ge 0} \frac{2^{2k+1}}{(2k+1)!} > 2 + \frac{4}{3} = \frac{10}{3}$ 得 $\frac{\sinh 2}{2} > \frac{5}{3}$，故其最小特征值满足精确解析上界
     $$\lambda_{\min} = 1 - \frac{\sinh 2}{2} < 1 - \frac{5}{3} = -\frac{2}{3} \qquad (\text{精确值约 } -0.8134302\dots).$$
     这严格排除了将 $\sinh(c\Delta)/(c\Delta)$ 直接用作非负 Schur 乘子的路线。
   - **六次对顶点倒数核不定号**：对清分母多项式 $(x_0+x_3)(x_1+x_4)(x_2+x_5)$ 对应的倒数核 $K(p,q) = \frac{1}{(p_1+q_2)(p_2+q_1)}$，在两条路径 $p = (1,2)$ 与 $q = (2,1)$ 上生成精确有理矩阵 $\begin{pmatrix} 1/9 & 1/8 \\ 1/8 & 1/9 \end{pmatrix}$，其精确最小特征值为 **$\lambda_{\min} = -1/72 < 0$**，永久排除了该分母家族作为普适半正定 Schur 乘子的可行性。
3. **Schur 乘子特征值扫描（数值探索）**：在 32 组网格（节点数 $k \in \{5, 6, 8, 12\}$、谱跨度 $\in \{4, 16, 256, 65536\}$、$c \in \{0.5, 1.0\}$）上，Kosaki 核 $d/\sinh(d)$ 与缩放 Laplace 核在 32/32 组上均保持最小特征值严格为正（Kosaki 最小至 $1.15 \times 10^{-24}$，Laplace 最小至 $5.73 \times 10^{-18}$），而双曲倒数核 $\sinh(c\Delta)/(c\Delta)$ 在 32/32 组上均为负（范围由 $-0.122$ 剧烈恶化至 $-6.43 \times 10^{108}$）。

### 4.6 五次左角点复 $B$ 定向反例监测（数值探索 + 精确有理复算）

针对尚未闭合的 $(E_{7,5})$ 与 $(E_{8,5})$ 左角点 $\rho \in [0, 1/16]$，文件 `Conjectures/RefinedBMV/phase5_general_m/counterexample_watch/corner_watch.py`（结果记于同目录 `corner_watch_results.json`）开展了面向任意复半正定 $B = L L^\dagger$（下三角复矩阵 $L$ 含 9 个实自由度）的定向反例监测：

- **严格保域参数化（区分浮点评估与精确复算两层计数）**：直接参数化 $\rho \in [0, 1/16)$ 并通过 $x_2^5 = x_1^5 + \rho(1 - x_1^5)$ 重构中间特征值；若浮点舍入导致重算比值超出 $1/16$，则自动向内回拉直至严格满足 $\rho \le 1/16$。全部 **`47,988` 次浮点数值评估**（$n=7$ 为 `26,052` 次，$n=8$ 为 `21,936` 次）中 `float_rho_above_upper = 0`；全部 **`692` 次精确有理复算**（`676` 个互异浮点负点 + `16` 个独立复核的最低终点，其中 $n=7$ 为 `176` 次、$n=8$ 为 `516` 次）中 `exact_corner_violations = 0`。
- **完整 11 维元组去重与无舍入精确 $\mathbb{Q}(i)$ 复算**：所有双精度优化过程中遇到的浮点负值，均按完整确定 $(A, B)$ 的 11 维二进制浮点参数元组 $(x_1, x_2, L_{11}, \operatorname{Re} L_{21}, \operatorname{Im} L_{21}, L_{22}, \operatorname{Re} L_{31}, \operatorname{Im} L_{31}, \operatorname{Re} L_{32}, \operatorname{Im} L_{32}, L_{33})$ 去重（与 `corner_watch.py` 中 `exact_L` 的 9 元数组 `L_entries` 严格一致，三个实对角元 $L_{11}, L_{22}, L_{33}$ 对应索引 **`0, 3, 8`**），在不舍入任何一位的前提下在精确高斯有理数 $\mathbb{Q}(i)$ 上计算完整缺陷；同时独立于去重流程，对每组 8 个最低终点（共 16 个终点）逐一执行精确有理复算。汇总脚本 `solvers/make_findings.py` 在生成 `FINDINGS_PHASE5_GENERAL_M.json` 时亦以纯标准库 `GaussianRational` 直接由 `(x1, x2, L_entries)` 实时重算全部 692 个点（耗时约 `84–94 s`），独立验证每点精确缺陷严格为正。

| 目标 | 起点数 | 双精度评估次数 | 原始浮点负值 | 互异浮点负点 | 最低终点独立复算（与负点重叠数） | 精确有理复算总数 | 精确严格为正数 | 认证反例数 |
| :--- | --: | --: | --: | --: | --: | --: | --: | --: |
| $(E_{7,5})$，$\rho \in [0, 1/16]$ | 40 | 26,052 | 191 | 168 | 8（3 个重叠） | 176 | **176** | **0** |
| $(E_{8,5})$，$\rho \in [0, 1/16]$ | 40 | 21,936 | 532 | 508 | 8（5 个重叠） | 516 | **516** | **0** |
| **合计** | **80** | **47,988** | **723** | **676** | **16（8 个重叠）** | **692** | **692** | **0** |

全部浮点负值（最小仅 $-1.11 \times 10^{-16}$ 与 $-5.55 \times 10^{-17}$）经精确 $\mathbb{Q}(i)$ 求值后均证实为双精度舍入误差造成的伪负值，真实精确缺陷全部严格大于零，认证反例数为 `0`。

---

## 5. 独立复核、完整性校验与复现指令

### 5.1 独立复核记录汇总


| 审查对象 | 独立复现与核心核验实测 |
| :--- | :--- |
| **Phase 5 技术设计方案**<br>`phase5_design/PHASE5_DESIGN.md` | 落实全部设计修正，含 `energy` 优先级修正与六次对顶点倒数核 NO-GO 归档 |
| **靶标 5B-1（R3 局部定理）**<br>`lean_phase5_r3/` | 在 `/tmp` 独立冷编译全部 29/29 模块（`433 s`，峰值 RSS `6.88 GiB`）；18/18 导出声明严格三公理 PASS；`.olean_r3` `12.35 MiB` |
| **靶标 5B-2（R5 $d=3$ 四次）**<br>`lean_phase5_r5/` | `generate_r5.py` `107.14 s` 逐字节复现全部 1,385 个生成模块（共 1,451 模块、1,389 列 `directCheck`、66 手写模块）；24/24 核心与代表性叶子模块冷编译 `224.47 s`（峰值 RSS `6.90 GiB ≤ 7.5 GiB`）；最重列 `Heavy_122_3_2_032` col 220 冷编译 `17.55 s / 1.62 GiB`（正式构建 `11.04 s / 1.61 GiB`，较未入库本地原型计时日志 `>5,107.87 s` 提速 `>462×`）；在独立冷编译 `Phase5R5Master/Spec.olean` 上复审 **31/31** 核心声明子集（6 项旗舰定理 + 25 项核心健全性引理），与 `verification.log` 完整 9 组 **33/33** 导出声明（6 项旗舰定理 + 27 项健全性引理）口径衔接，全部严格三公理 PASS；`.olean_r5` `88.91 MiB`（对象 `88.84 MiB`），R3+R5 合并 `101.27 MiB`（`106.18 MB ≤ 159.37 MB`） |
| **轨道 5A（一般阶精确证书）**<br>`phase5_general_m/` | 纯标准库 `/usr/bin/python3 -B` 独立重放验证器耗时 `1,122 s`，与 `verification.log` 0 字节差异；独立重跑 `corner_watch.py` 耗时 `112.28 s` 逐字节一致（692 次精确校验全正）；经干净检出加固与 `solvers/probe_stack.py` 引入后，当前 `SHA256SUMS.json` 索引 **85/85** 个文件（0 失配），`FINDINGS_PHASE5_GENERAL_M.json` 嵌套 `sha256` 索引 **84** 个文件，目录内 **74/74** 个 JSON 文件（含 `SHA256SUMS.json` 自身、索引内 73 个）严格 JSON 校验通过；`solvers/make_findings.py` 实时纯标准库重算全部 692 次角点求值；个人路径扫描 0 命中 |

> **关于历史过程审查记录与 `FINDINGS_PHASE5_GENERAL_M.json` 冻结字段的说明**：上表汇总的各阶段独立复核往来日志与本地原型计时日志均属未纳入 Git 版本库的外部过程记录，本报告的全部数学陈述均可直接由已提交仓库文件与验证器独立复现。此外，为保持 `SHA256SUMS.json`（85/85 文件摘要，含 `FINDINGS_PHASE5_GENERAL_M.json` 内嵌套 84 项摘要）的自洽性与只读核验语义，`FINDINGS_PHASE5_GENERAL_M.json` 及其同目录摘要 JSON 保留了生成时写入的 `external_audit: "not_run"` 与 `lean: "not_run"`，外部复核均在其生成后于只读模式下完成，不再回写原 JSON。

### 5.2 核心交付物 SHA-256 摘要

以下 19 项 SHA-256 摘要中，Git 版本库文件对应 FormalChem 源码，未入库的本地构建产物对应 `lean-dev-workspace@9cd0d8b2`（Lean 4.34.1）。

| 仓库相对路径 | 归属状态 | SHA-256 |
| :--- | :--- | :--- |
| `Conjectures/RefinedBMV/phase5_design/PHASE5_DESIGN.md` | Git 版本库文件 | `748d54a2a0912c6ae3d386288d4eefe90a99955ee36cce1bbc767890b1efe438` |
| `Conjectures/RefinedBMV/phase5_design/literature_survey.md` | Git 版本库文件 | `eaab183af6ca4b83d2f2006c2bb52227971e36566cf1e3ff5397a5629eb98c82` |
| `Conjectures/RefinedBMV/lean_phase5_r3/SpecDefeq.lean` | Git 版本库文件 | `2fb810fe7c91da0512746908994a14a8436834291a934f18acc9fce2061a5855` |
| `Conjectures/RefinedBMV/lean_phase5_r3/Phase5R3Master.lean` | Git 版本库文件 | `5b412cb3d741ac271787b224a1575101cb23ad0227d1da0245ac767a35cacfb0` |
| `Conjectures/RefinedBMV/lean_phase5_r3/Phase5R3Spec.lean` | Git 版本库文件 | `4dafa77ce07743f99c1d0efdd9fff5bb44674e84bea8e89489a5ee112b4953d9` |
| `Conjectures/RefinedBMV/lean_phase5_r3/verify.sh` | Git 版本库文件 | `731013a20eb582a5059040809a88ed6c86925fc752de761abd3b350f5ad2c3f2` |
| `Conjectures/RefinedBMV/lean_phase5_r3/.olean_r3/Phase5R3Master.olean` | 本地构建产物（不入 Git 版本库） | `ad377c22b52384759c92a1cf52b9378c79f6d41e30f78f0d588386dfefb7fef7` |
| `Conjectures/RefinedBMV/lean_phase5_r5/Phase5R5Master.lean` | Git 版本库文件 | `1e8b27374ff573a8369ca9c398b9d59c6f5b0884bbf532b3fba70dd138deed9c` |
| `Conjectures/RefinedBMV/lean_phase5_r5/Phase5R5Spec.lean` | Git 版本库文件 | `29ad30ba7f24c2359d0f45cbbd7e6d033a234f1e35e975ce8e72f5ff1034d0f2` |
| `Conjectures/RefinedBMV/lean_phase5_r5/generate_r5.py` | Git 版本库文件 | `6a1548186c8e2977173843d59c87b32f243bc2891b099ed42b2ba43dd9c7705e` |
| `Conjectures/RefinedBMV/lean_phase5_r5/verify.sh` | Git 版本库文件（含 Phase 5B 空 `logs/` `--finalize` 兼容分支；`verification.log:1465` 记初次构建历史摘要 `99ab5f8c...`，`.lean`/`.olean` 零改动） | `2a929900959038d26a004713be9faf2f882089c4a59ce10176f8893789e4e9e8` |
| `Conjectures/RefinedBMV/lean_phase5_r5/.olean_r5/Phase5R5Master.olean` | 本地构建产物（不入 Git 版本库） | `ba402920d3999f380cd62c15e524ded801dbcc724274e17a3f5d4c221197a1c5` |
| `Conjectures/RefinedBMV/lean_phase5_r5/.olean_r5/Phase5R5Spec.olean` | 本地构建产物（不入 Git 版本库） | `62a21ef25ffd8d5da6df0426bd3633ec9e1588edd4af31838e79fa29ea224ea0` |
| `Conjectures/RefinedBMV/phase5_general_m/verify_phase5_general_m.py` | Git 版本库文件 | `ce13571d0a2fb886b56385bb42725d37156db68a41d698d1c3a861aefbf3b557` |
| `Conjectures/RefinedBMV/phase5_general_m/FINDINGS_PHASE5_GENERAL_M.json` | Git 版本库文件 | `ea23bf90367409f22703a38d90b2f0e9aa5b3b0cf689ea7db5843d04644c316b` |
| `Conjectures/RefinedBMV/phase5_general_m/verification.log` | Git 版本库文件 | `4db8c42dd5066f98ed7580cc20b29102d677ebb0e00c5bd3b05c2c4ff1bc7fde` |
| `Conjectures/RefinedBMV/phase5_general_m/SHA256SUMS.json` | Git 版本库文件 | `48ec95984706405c6218c73172aa7dbfd1140d78fdf91ae9f0f69091f4b317a9` |
| `Conjectures/RefinedBMV/phase5_general_m/solvers/make_findings.py` | Git 版本库文件 | `fda6ad4d95d3d79e9fe46ea14b5765a84e953aab1aa39e902c21d9a0d952c103` |
| `Conjectures/RefinedBMV/phase5_general_m/solvers/probe_stack.py` | Git 版本库文件 | `42edc510eaebaf88f50308f43d1f0912e63a89e7935a154d58c734d705e9725f` |

### 5.3 单命令复现指南

以下命令均在仓库根目录执行（前提：Mathlib 已就位。Python 依赖按角色严格分层：权威证书重放验证器 `phase5_general_m/verify_phase5_general_m.py` 与摘要构建器 `phase5_general_m/solvers/make_findings.py` 均可仅用 Python 标准库运行。验证器自动加载可选的 `flint`，加速精确秩与行列式计算。`PYTHONNOUSERSITE=1` 禁用用户级 site-packages，`-S` 同时跳过系统级 site-packages。其他可选脚本的依赖如下——重新生成靶标 5B-2 的 1,385 个 `.lean` 源文件运行 `lean_phase5_r5/generate_r5.py` 需 `python-flint`，可选探索脚本 `phase5_general_m/counterexample_watch/corner_watch.py` 需 `numpy`/`scipy`，`phase5_general_m/solvers/continuum_c4_split.py` 需 `mpmath`）：

```bash
# 1. 靶标 5B-1（R3 全阶局部定理）：从零编译全部 29 个模块并审计 18 项声明
python3 -B Conjectures/RefinedBMV/verify.py r3

# 2. 靶标 5B-2（R5 d=3 全 n 与连续极限四次定理）：
# 2a. 80 个核心模块与 3 个代表性分片
python3 -B Conjectures/RefinedBMV/verify.py r5-sample
# 2b. 全部 1,451 个模块与 1,389 列 directCheck
python3 -B Conjectures/RefinedBMV/verify.py r5
# 2c. 可选：重新生成 1,385 个确定性 R5 源文件（依赖 python-flint）
PYTHONDONTWRITEBYTECODE=1 python3 -B Conjectures/RefinedBMV/lean_phase5_r5/generate_r5.py

# 3. 轨道 5A（一般阶精确有理证书）：纯 Python 标准库零求解器依赖全量重放（~18.7 min）
env -u PYTHONPATH PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1 /usr/bin/python3 -B -S \
  Conjectures/RefinedBMV/phase5_general_m/verify_phase5_general_m.py

# 4. 轨道 5A 可选定向反例监测（依赖 numpy/scipy；复 B 左角点 692 次精确有理复算，~112 s）
env -u PYTHONPATH PYTHONDONTWRITEBYTECODE=1 python3 -B \
  Conjectures/RefinedBMV/phase5_general_m/counterexample_watch/corner_watch.py

# 5. 轨道 5A 摘要与校验和重建（100% 纯 Python 标准库；实时重算全部 692 次角点求值，~84–94 s）
env -u PYTHONPATH PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 -B \
  Conjectures/RefinedBMV/phase5_general_m/solvers/make_findings.py

# 6. 原仓库基线不可变性核验（仅在原仓库执行）
git diff --no-renames --diff-filter=MDCR 5fca0b3c86f963cc73006640c847b28dcec09696..HEAD --stat
```

> **干净检出可移植性与命令行安全说明**：轨道 5A 的历史数值构造脚本（`quartic_push.py`、`quartic_push_reduced.py`、`quintic_left_corner.py`、`extract_probe_certs.py`）通过 `solvers/probe_stack.py`（支持 `--solver-dir` 与 `--probe-dir`）解析可选的设计前搜索栈；当干净检出中不含未入库的 `probes_5a/` 或 `probes_5c_counterexample/` 目录时，这些脚本均不触发 `ModuleNotFoundError`，而权威证书重放与摘要重建均 100% 仅依赖 Python 标准库。此外，`phase5_general_m/` 目录下全部 **11 个 Python 脚本**均支持安全的 `--help` 参数（零磁盘写入）；其中证书采纳脚本 `solvers/adopt_new_certs.py` 与 `solvers/adopt_left_corner.py` 默认仅作只读报告、不写入任何文件，须显式传入 `--apply` 才会执行写入。

---

## 6. 开放边界与后续研究方向

尽管 Phase 5 将两项重要的全 $n$ 无穷族结论（全阶局部定理与 $d = 3$ 全 $n$/连续四次定理）提升至 Lean 4.34.1 等级 A，并在等级 B 将全维四次推进至 $n \le 36$、完整闭合三谱 $(E_{6,6})$ 与 $(E_{6,5})$，精细 BMV 猜想在一般维数与高阶处仍有清晰的数学开放边界：

1. **全维四次 $n \ge 37$ 与 $d \ge 4$ 连续极限 $(\mathcal{C}_4)$**：
   - 当前全维任意 Hermitian $B$ 四次 $(E_{n,4})$ 的等级 B 精确证书止步于 $n = 36$，主要受限于单项式基规模随 $n$ 近似多项式增长；对 $d \ge 4$ 的一致全 $n$ 四次与连续极限 $(\mathcal{C}_4)$ 尚未解决。
   - 轨道 5A 已精确证明双曲倒数核 $\sinh(d)/d$ 不定号（$\lambda_{\min} < -2/3$），排除了将其直接作为非负 Schur 乘子的路径；同时数值扫描显示 Kosaki 核 $d/\sinh(d)$ 与缩放 Laplace 核在 32/32 组网格上保持正定。后续建议围绕“以无穷可分正定 Kosaki / Cauchy–Stieltjes 核为分母的对顶点端点 Gram 锥”寻找与节点数无关的解析闭式分解，或将 $n \le 36$ 证书中主导锚点约化基的递推规律抽象为跨 $n$ 的参数化模板。
2. **三谱五次 $(E_{7,5})$、$(E_{8,5})$ 剩余开放区间与一般五次 $(E_{n,5})$**：
   - 开放集合在两层口径下严格区分。就**单项移位覆盖（独立 $W_k \ge 0$）**而言：$k=4$ 的右区间证书覆盖 $1/16$，未覆盖区间为 $[0, 1/16)$。对一切 $k \ge 5$，左角点 $[0, 1/16]$ 均处于开放状态，且与右区间之间存在中段空隙 $(1/16, 1/8)$（对应 $n=7, k \in \{5,6,7\}$ 及 $n=8, k=5$）与 $(1/16, 1/4)$（对应 $n=8, k \in \{6,7,8\}$）——合并右区间后，三谱 $(E_{7,5})$ 仅在 $k \in \{2,3\}$ 覆满 $[0,1]$、$k=4$ 开放 $[0, 1/16)$、$k \in \{5,6,7\}$ 开放 $[0, 1/8)$；三谱 $(E_{8,5})$ 仅在 $k \in \{2,3\}$ 覆满 $[0,1]$、$k=4$ 开放 $[0, 1/16)$、$k=5$ 开放 $[0, 1/8)$、$k \in \{6,7,8\}$ 开放 $[0, 1/4)$。就**单一乘子族 Pólya 乘子组合覆盖**而言：该层不声称任何单个移位 $W_k \ge 0$；左角点 $[0, 1/16]$ 虽已认证 $n=7,8$ 各 8 条正 Pólya 乘子组合记录，但各测试乘子族 $(b, \lambda)$ 均在对应 `open_shifts` 上保持开放（未覆满全部需求顶部移位 $j = 2 \dots n + 2b$），因此 $(E_{7,5})$ 与 $(E_{8,5})$ 均保持 `closed: false`。
   - 在 $d = 3$ 情形下，由于三维矩阵至多含三个互异特征值，任意半正定 $B \succeq 0$ 的五次 **$n = 6$ 已由全区间三谱 $(E_{6,5})$ 证书在等级 B 完整覆盖**（尚待升级至等级 A），因此三维五次的开放前沿自 **$n \ge 7$** 及连续极限 $(\mathcal{C}_5)$ 开始（此前第六轮已表明 $d = 3$ 朴素 Newton 主元在 $n = 6, 7$ 取负，故对全 $n \ge 7$ 须在正对角同余对称 M-矩阵坐标上构造类似四次三供体比较的新型吸收机制）；在一般维数下，任意谱 $(E_{5,5})$（$A$ 含 $\ge 5$ 个互异特征值）仍为开放问题。
3. **一般四谱与五谱六次 $(E_{6,6})$ 及更高阶 $(E_{n,m})$**：
   - 全区间三谱 $(E_{6,6})$ 已在等级 B 闭合，但四谱与五谱一般位置目前仅有固定多谱网格证书。由于 $S^j$（$j \le 3$）半路径锥与对顶点倒数核 $1/((p_1+q_2)(p_2+q_1))$ 均已获精确 NO-GO 障碍，后续六次攻关应聚焦于逐一证正的可分边和/缩放 Laplace 分母、嵌套碰撞单形参数化，或更一般的有理迹 Positivstellensatz 二次模层次。
4. **轨道 5A 等级 B 成果的紧凑 Lean 4 形式化**：
   - 轨道 5A 全部 29 份精确有理证书（含全维四次 $17 \le n \le 36$ 与全区间三谱 $(E_{6,6}), (E_{6,5})$）目前均处于等级 B（`lean: not_run`）。借助靶标 5B-2 已验证成熟的纯 GMP `Nat` 无位运算内核与 `SpecDefeq` 窄导入共享架构，可将其中结构最紧凑的全区间三谱 $(E_{6,6})$ 与 $(E_{6,5})$ 优先纳入下一阶段的等级 A 形式化候选。
