# W4-2 Stage 4 技术设计与实施架构方案（v4）

- **基线实测状态（Stage 3 双盲审通过，`0 P0 / 0 P1 / 0 P2`）**：
  - Lean 4.34.1 源码共 **240** 个 `.lean` 文件，分布在 7 个目录（`RealHamiltonian` 136 模块、`HeliumDianion`、`HeliumSharp`、`LithiumDianion`、`SecondPeriod`、`Universal`、`Obstructions`），其中 **237** 个为已编译主 `.olean` 模块（另含 3 个独立 `Li5FastCore/Sound/Proto` 原型文件）；经 `scripts/audit_all_w4.py` 实测清点得 **11,122** 条唯一声明、**2,619** 条唯一公开定理、**0** 条非标准公理（严格子集 `[propext, Classical.choice, Quot.sound]`）、`forbidden_tokens=0`、`source_skews=0`、`dep_skews=0`、`local_edges=360`。
  - 既有 `lean/W4Ionization/RealHamiltonian/` 已提供真实三维连续自旋-$1/2$ 费米子库仑哈密顿量 `W4Ionization.RealHamiltonian.H Z N`、谱底 `E Z N` 与阈值本征态谓词 `HasEigenLeThreshold Z N`（`Atom.lean:8-16`）。
  - 论文手稿 `paper/main.pdf` 共 **44** 页（`563,404` 字节）。
- **核心架构与红线约束**：
  1. **独立新增目录 `lean/W4Ionization/Unconditional/` 与绝对零回归**：既有 `scripts/build_real_hamiltonian.py:25-38` 会扫描 `lean/W4Ionization/RealHamiltonian/` 并**拒绝**导入 `HeliumDianion`、`LithiumDianion`、`SecondPeriod`、`Universal` 等其他子目录。因此，Stage 4 **全部新增无条件桥接模块**统一置于全新独立目录与命名空间 **`lean/W4Ionization/Unconditional/`**（`namespace W4Ionization.Unconditional`），由独立新构建脚本 **`scripts/build_unconditional.py`** 按本地拓扑依赖编译（显式允许跨目录导入 `RealHamiltonian`、`HeliumDianion`、`LithiumDianion`、`SecondPeriod`、`Universal`）。由此确保既有全部 7 个目录中的 **240 个基线 `.lean` 文件**、`scripts/build_real_hamiltonian.py` 及根目录 `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` 在 Stage 4 全程保持 **100% 只读零回归**。
  2. **纯内核与零非标准公理**：所有新增 `.lean` 模块以 `-DwarningAsError=true` 零告警编译；零 `sorry`、`admit`、`axiom`、`native_decide`、`ofReduceBool`；全传递 `#print axioms` 严格属于 `[propext, Classical.choice, Quot.sound]`。

---

## 1. Stage 4 任务目标、诚实边界与核心无条件主定理

### 1.1 总体目标与结果分层

Stage 4 的核心目标是在既有 136 模块真实三维连续自旋-$1/2$ 费米子库仑哈密顿量 `RealHamiltonian.H Z N` 上构建可复用的三维解析桥接引擎，在 `lean/W4Ionization/Unconditional/` 下证明 **100% 无条件、零抽象谱接口参数、零外部检查器依赖、仅含三条标准公理** 的真实三维非束缚主定理。

严格区分以下五类结果的边界：
- **一般 $Z \ge 4$ 最终猜想（开放问题）**：对一切 $Z \ge 4$ 一致证明 $N_c(Z) \le Z + 1$。Stage 4 的特定元素无条件定理与普适斜率改进**不**构成一般 $Z$ 的 $Z+1$ 证明。
- **Stage 4 必达主线（Wave 1–2，14 个新增 `.lean` 模块）**：
  - **Track 4A（无条件真实三维氦 $N \ge 4$）**：`W4Ionization.Unconditional.real_he_ionization_bound_le_three`。明确声明 Stage 4 **不**实例化遗留 `HeliumSpectralModel`，因此既有 `W4Ionization.HeliumDianion.he_ionization_bound_le_three`（位于 `He4Main.lean`）保持有条件接口原状，与新的无条件主定理严格区分。
  - **Track 4B-1（无条件真实三维锂 $N \ge 6$）**：`W4Ionization.Unconditional.real_li_ionization_bound_le_five`。明确区分无条件锂 $N \ge 6$ 与有条件锂 $N = 5$（既有 `W4Ionization.LithiumDianion.lithium_ionization_bound_le_four_of_tree_check`，位于 `Li5Main.lean`，同时依赖抽象接口 `LithiumSpectralModel` 与外部树检验条件 `hTree`）。
- **Stage 4 条件拓展（Wave 3，隔离 worktree 开发）**：
  - **Track 4B-2（二周期 B–Ne 与无条件氟 $N = 13$）**：在 Wave 1–2 签收并完成 Wave 3 细化规格核查后，在独立 `isolation: "worktree"` 子工作区推进 $p$-通道角向分解、一般 `1s² 2s² 2p^{Z-4}` Slater–Condon 试探态及无条件氟 $N = 13$ 外域下界。
- **Stage 4 有界离线探针（Wave 1，各 ≤ 20 分钟）**：
  - **Track 4C（锂 $N=5$ 107,964 叶树纯核消除）**：已有充分定量证据判定当前纯核展开不具可行性；仅做一次 ≤ 20 分钟角点证书离线探针。即便探针达标，后续 Lean 改造也必须另立独立设计审查，不作为未审 Wave 2 任务直接实施；未达标则立即中止并诚实保留 `replay_li5_exact.py` + `hTree`（且 `Li5Main` 本身仍保留 `LithiumSpectralModel` 与 `hTree` 双条件）。
  - **Track 4D（普适斜率缺口 `0.003581`）**：在 $s \in \{4.55, 4.60, 4.65\}$ 做一次 ≤ 20 分钟阻尼余弦字典扩容离线探针；仅在满足严格下界与编译时间判据时，于独立 `isolation: "worktree"` 启动 `WP-4D-Lean`（且仍诚实保留 `HPSAtomInputS4xx` 与 `hβ` 条件边界）。

### 1.2 两项核心解析突破与无条件主定理签名

既有 `HeliumDianion/He4Main.lean:12-49` 中的 `HeliumSpectralModel` 硬编码了 `rayleigh_ritz_helium : E 2 ≤ heTrialEnergy`（其中 `heTrialEnergy = -247101313344273 / 85106498713900 ≈ -2.9034365` 来自 8 项 6D Hylleraas 关联波函数）。直接形式化 6D Hylleraas 坐标变换雅可比恒等式及交错矩积分需约 2,000–5,000 行高风险代码，而其唯一作用仅是满足该遗留结构字段。

因此，Stage 4 保持 `HeliumDianion/He4Main.lean` 原封不动，直接在 `W4Ionization.Unconditional` 中证明两条无条件物理主定理：

```lean
theorem W4Ionization.Unconditional.real_he_ionization_bound_le_three :
    ∀ N : ℕ, 4 ≤ N →
      W4Ionization.RealHamiltonian.E 2 N = W4Ionization.RealHamiltonian.E 2 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 2 N

theorem W4Ionization.Unconditional.real_li_ionization_bound_le_five :
    ∀ N : ℕ, 6 ≤ N →
      W4Ionization.RealHamiltonian.E 3 N = W4Ionization.RealHamiltonian.E 3 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 3 N
```

Track 4A 直接复用 Stage 3 纯内核认证的 `he4_geometry_ge_25`（`He4TreeData.lean:3207`）及三条 Riccati 证书 `he4S0_valid`、`he4S1_valid`、`he4P0_valid`（`He4RiccatiData.lean:51, 410, 465`），并结合两项初等解析突破：

1. **解析外域下界 $-\frac{13}{10}$**（严格强于遗留接口中的 `-39629/29600 ≈ -1.338818`）：
   - 对非碰撞构型 $x : \mathrm{Fin}\,4 \to \mathbb{R}^3$（`Function.Injective x`）作对分裂（$s = 4, t = 2, u(r) = \frac{4}{r+4}$），将四电子排斥下界化为四个独立单体势之和减去常数 $\frac{t^2}{2s} = \frac{1}{2}$；
   - 取径向超解 $\phi(r) = \frac{r - 7/4}{r} e^{-r/2}$（零点 $7/4 = 1.75$ 严格小于外域边界 $b = 37/20 = 1.85$，留出 $0.10$ 缓冲带），给出 $-\frac{\Delta\phi}{2\phi} = \frac{1}{2(r - 7/4)} - \frac{1}{8}$；
   - 令 $x = r - 7/4 > 0$，单体有效势超出 $-1/5$ 的差值为 $\frac{P(x)}{40\,x\,(4x+7)\,(4x+23)^2}$，其中分子具备精确严格正分解：
     $$P(x) = 192x^4 + 3824x^3 + 1572x^2 - 47531x + 74060 = 192x^4 + 3824(x-2)^2(x+4) + 1572(x-1)^2 + 1501x + 11304 > 0.$$
   - 四电子求和减去 $1/2$ 即得 $4\cdot(-\frac{1}{5}) - \frac{1}{2} = -\frac{13}{10}$，**完全无需外域 Pauli 占据或外域 Sturm 计数**。
2. **双指数 Chandrasekhar 单态试探态给出 `E 2 2 ≤ -143/50`**：
   - 取 $\Psi(s; x_0, x_1) = \bigl(e^{-2 r_0 - \frac{4}{3} r_1} + e^{-\frac{4}{3} r_0 - 2 r_1}\bigr)((s_1 : \mathbb{R}) - (s_0 : \mathbb{R}))$，其精确有理 Rayleigh 商为 $-\frac{759814}{265041} \approx -2.8667791 < -\frac{143}{50}$；仅需 3D 径向指数矩与牛顿球壳平均（`Universal/ThreeChannelEnergy.lean:233` 的 `shell_polar_average`），彻底绕开 6D Hylleraas 变换。
   - **精确余量校核（$U = -143/50$）**：
     - 外域间隙：$U + \frac{39}{25} = -\frac{143}{50} + \frac{78}{50} = -\frac{13}{10}$（精确匹配）；
     - 最终矛盾余量：$2(-\frac{21}{2}) + 2(-\frac{771}{100}) + 25 - 4(-\frac{143}{50}) = \frac{1}{50} > 0$；
     - $N \ge 5$ 直接由 `RealHamiltonian.real_lieb_bound`（`Lieb.lean:14`）闭合。

Track 4B-1 复用同一套径向/牛顿球壳积分库构造锂 `1s² 2s` Slater 行列式（$a = 27/10, b = 7/10$，经 `SlaterTrials.orthogonality_1s_2s` 正交化），证得 `E 3 3 ≤ -7`（且 `E 3 3 ≤ W4Ionization.LithiumDianion.liTrialEnergy`），结合 `LiGe6Data.lean:27, 46, 63`（`liGe6_S0_valid`、`liGe6_S1_valid`、`liGe6_P0_valid`，`p = []`）与 `LiGe6.lean:96`（`li_constant_screen_ge_six`），在 $N \ge 6$ 上余量为 $\delta_N = \frac{16}{25} + \frac{9}{100}(N - 6) \ge \frac{16}{25} > 0$，无条件证明 `real_li_ionization_bound_le_five`。

---

## 2. 既有抽象接口逐字段映射表

### 2.1 `HeliumSpectralModel`（`lean/W4Ionization/HeliumDianion/He4Main.lean:12-49`）

| 字段名 | 既有 `RealHamiltonian` 声明 | Stage 4 新建模块（`lean/W4Ionization/Unconditional/`） | 范围与诚实说明 |
|---|---|---|---|
| `E`, `HasEigenLeThreshold` | `Atom.lean:11, 14` | 沿用 | 直接复用 |
| `hvz_mono`, `eigen_of_lt_threshold` | `Sector.lean:16`, `Binding.lean:35` | 沿用 | 直接复用 |
| `lieb_maximal_charge` | `Lieb.lean:14`, `HeliumBridge.lean:85-92` | 沿用 | 直接闭合 $N \ge 5$ |
| `rayleigh_ritz_helium` | `HeliumBridge.lean:60`（`-9/4`） | `RealHeTrial.lean`：`real_he_chandrasekhar_upper : E 2 2 ≤ -(143/50 : ℝ)` | **不实例化 `HeliumSpectralModel`**；绕开遗留 `-2.9034365` 6D Hylleraas 字段，直接无条件证明 `real_he_ionization_bound_le_three` |
| `empty_core_exterior` | 无 | `RealHe4Exterior.lean`：齐次外域形式下界 `-(13/10 : ℝ) * ‖...‖^2 ≤ formEnergy 2 ...` | 严格强于 `-39629/29600`；Wave 1（`WP-4A2a`） |
| `exteriorEnergy` | 无 | `RealExteriorIMS.lean`：直接接受齐次外域形式下界假设的 IMS 矩引理（可选附薄包装定义） | 消除冗余 `sInf` 非空样板；Wave 1（`WP-4A1`） |
| `radialNegIndex`, `radial_index_mono_ell` | 无 | `RealRadialIndex.lean`：有限维实/复 `negIndex` 及离心单调性 | Wave 1（`WP-4A3`） |
| `riccati_supersolution` | 无 | `RealRiccatiBridge.lean`：对接 `W4Ionization.HeliumDianion.RiccatiCertValid` | Wave 1（`WP-4A3`） |
| `weighted_eigen_occupation` | `WeightedMass.lean`、`BindingBase.lean`、`Multiplier2.lean`、`PhysicalBridge.lean`、`ConfigurationMeasurableEquiv.lean` | `RealEigenstate.lean` + `RealWeightedRemoval.lean` + `RealExteriorIMS.lean` + `RealMollifier.lean` + `RealAngularS0.lean` + `RealPauliOccupation.lean` → `RealHe4Main.lean` | Wave 1–2（`WP-4A1/4A2a/4A4/4A5`） |

### 2.2 `LiGe6Model`（`lean/W4Ionization/LithiumDianion/LiGe6.lean:103-105`）

| 字段名 | 既有 `RealHamiltonian` 声明 | Stage 4 新建模块（`Unconditional/`） | 范围与说明 |
|---|---|---|---|
| `toAtomicSpectralModelZ`（常屏蔽、`p = []`） | `Atom.lean:11,14`, `Sector.lean:16`, `Binding.lean:35` | 复用 `RealEigenstate`、`RealWeightedRemoval`、`RealMollifier`、`RealRadialIndex`、`RealRiccatiBridge`（`GeneralRiccati`）、`RealAngularS0`、`RealPauliOccupation` → `RealLiGe6Main.lean` | Wave 1–2（`WP-4B1b`），零 $p$-轨道、零外域局域化 |
| `rayleigh_ritz_lithium` | 无 | `RealLiTrial.lean`：`E 3 3 ≤ W4Ionization.LithiumDianion.liTrialEnergy` 及 `E 3 3 ≤ (-7 : ℝ)` | 复用 `RealRadialIntegrals.lean` 与 `SlaterTrials.orthogonality_1s_2s`；Wave 2a（`WP-4B1a`） |

### 2.3 `AtomicSpectralModelZ Z`（`lean/W4Ionization/SecondPeriod/SpectralFramework.lean:33-100`）

| 字段名 | 既有声明 | Stage 4 新建模块（`Unconditional/`） | 范围与说明 |
|---|---|---|---|
| `E`, `HasEigenLeThreshold`, `hvz_mono` | `Atom.lean:11,14`, `Sector.lean:16` | 沿用 | 已验证 |
| `radialNegIndex`, `radial_index_mono_ell` | 无 | `RealRadialIndex.lean` | Wave 1（`WP-4A3`）一次通用完成 |
| `riccati_supersolution` | 无 | `RealRiccatiBridge.lean`（对接 `W4Ionization.SecondPeriod.GeneralRiccati.RiccatiCertValid`，含 `reciprocal` 双分支） | Wave 1（`WP-4A3`）一次通用完成 |
| `rayleigh_ritz_1s2_2s2_2p` | 无 | `RealSlaterCondon.lean` | Wave 3 条件推进（`WP-4B2b`，隔离 worktree） |
| `quadratic_removal_constant_screen` | 部分基元 | Wave 2 完成 `p = []` 特例；Wave 3 `RealAngularP1.lean` 补全一般 `p` 列表与 $\ell \ge 2$ Poincaré 常数 `6` | Wave 2 支撑 `LiGe6`；Wave 3 支撑 B–Ne |
| `screenedExteriorEnergy`, `quadratic_removal_empty_core_moment`, `fluorine_exterior_pauli` | `FluorineExteriorBridge.lean:86` 已证 `exterior_index_bounds` | `RealFluorineExterior.lean` + `RealSecondPeriodMain.lean` | Wave 3 条件推进（`WP-4B2c`，隔离 worktree，启动前须过 Wave 3 细化规格核查） |

---

## 3. 共享真实 3D 解析引擎的 6 个核心数学接缝

所有新建模块均置于 `lean/W4Ionization/Unconditional/` 目录与 `namespace W4Ionization.Unconditional` 下，严格遵守 `RealHamiltonian.H Z N` / `E Z N` 参数顺序。

### 接缝 1：任意阈值本征态归一化与一般本征值弱方程（`Unconditional/RealEigenstate.lean`）

- **严禁误用基态引理**：`HasEigenLeThreshold Z N`（`Atom.lean:14-16`）仅给出 $e \le E(Z, N-1)$，允许激发态本征值 $E(Z, N) < e \le E(Z, N-1)$。**严禁调用仅适用于基态 $e = E(Z, N)$ 的 `Variational/WeightedMass.lean:96 ground_weighted_identity` 或 `Fermionic/Multiplier2.lean:222 quantum_ground_multiplier_lipschitz`**。
- **精确证明构造**：
  1. 沿用 `Lieb.lean:26-31` 的归一化方式，由 `(H Z N).graph.smul_mem` 与 `H_graph`（`Atom.lean:21-26`）得到归一化图元 `F : fermionGraph N`（`‖fermionGraphValue N F‖ ^ 2 = 1`），满足一般本征值弱方程：
     $$\forall G : \mathrm{fermionGraph}\ N,\quad \langle G,\ \mathrm{coulombFormOperator}\ Z\ N\ F \rangle_{\mathbb{C}} = (e : \mathbb{C})\,\langle \mathrm{fermionGraphValue}\ N\ G,\ \mathrm{fermionGraphValue}\ N\ F \rangle_{\mathbb{C}}.$$
  2. 以 3 行直接证明两条一般本征值配对引理（无需 $e = E(Z, N)$）：
     - 对任意 `p : FermionMultiplier N`，取 `G := p.apply F` 并结合 `FermionMultiplier.value_weighted_pairing`（`Variational/WeightedMass.lean:90`）；
     - 对任意 `p : FermionLipschitzMultiplier N`，取 `G := p.apply (p.apply F)`（与 `Fermionic/Multiplier2.lean:148-151` 的 `FermionLipschitzMultiplier.value_pairing` 及 `:207-213` 的 `form_ims` 严格一致），直接推出 `(⟪p.apply (p.apply F), coulombFormOperator Z N F⟫_ℂ).re = e * ‖fermionGraphValue N (p.apply F)‖ ^ 2`。
  3. 导出通用非束缚推论 `energy_eq_threshold_of_not_hasEigen`：结合 `real_hvz_mono`（`Sector.lean:16`）与 `real_eigen_of_lt_threshold`（`Binding.lean:35`），由 $\neg \mathrm{HasEigenLeThreshold}\ Z\ N$ 立得 `E Z N = E Z (N - 1)`。

### 接缝 2：纯形式域 SYT Prop. 3.4 `(H2)` 二次权消除与统一屏蔽恒等式（`Unconditional/RealWeightedRemoval.lean`）

本接缝全程在二次形式域 `fermionGraph (n + 1)` 内进行（显式要求 `N = n + 1`、`0 ≤ Z`、`0 < β`，与 `Variational/BindingBase.lean:372` 的 `F : fermionGraph (N + 1)` 和 `energy Z N` 严格对齐），不涉及 $H^2$ 算子域乘法。记 $a(r) := \beta + r^2$。

1. **光滑对称截断与 $1/R_k$ 梯度界**：
   - 取 $\chi_k = \mathrm{truncationMultiplier}\ N\ k$（`RadialBounds/TruncationRadius.lean:109`），$R_k = \mathrm{truncationRadius}\ k = k + 1$（`TruncationRadius.lean:103`）。
   - $\chi_k$ 在 $\{\forall i, \|x_i\| \le R_k\}$ 上等于 $1$（`TruncationRadius.lean:128 truncation_value_one`），在 $\{\exists i, \|x_i\| \ge 2R_k\}$ 上等于 $0$（`TruncationRadius.lean:294 truncation_value_zero`）。
   - 直接复用 `truncation_derivative_bound`（`TruncationRadius.lean:149-166`）第 152–165 行与 `radialPhase_derivative_le`（`Variational/SmoothTransitionBound.lean:169`），保留未放宽的精确 $1/R_k$ 界：
     $$\bigl|\mathrm{lineDeriv}\ \mathbb{R}\ (\chi_k.\mathrm{value})\ x\ (\mathrm{direction}\ i\ a)\bigr| \le \frac{\pi \cdot \mathrm{smoothTransitionBound}}{R_k}.$$
2. **精确 4 行代数对易子证明（单因子 $\chi_k$ 与双因子 $\chi_k^2$ 严格区分）**：
   - 定义光滑二次权 $W(X) = \beta + \sum_{i=1}^N \|x_i\|^2$，对固定 $k$ 构造在 $\{\forall i, \|x_i\| \le 2R_k + 1\}$ 上等于 $W(X)$ 的光滑有界对称乘子 `W_k : FermionMultiplier N`。
   - 令 $u_k := \chi_k F$，则 **$W u_k = \chi_k W F$（仅含单因子 $\chi_k$，而非 $\chi_k^2$）**；而与本征态 $F$ 配对的检验元为 $q_k F := \chi_k^2 W_k F$。在任意坐标导数 $\partial = \partial_{i,a}$ 下展开：
     $$\begin{aligned}
     \partial u_k &= \chi_k \partial F + (\partial \chi_k) F, \\
     \partial(W u_k) &= W \chi_k \partial F + W (\partial \chi_k) F + \chi_k (\partial W) F, \\
     \partial(\chi_k^2 W F) &= \chi_k^2 W \partial F + 2\chi_k W (\partial \chi_k) F + \chi_k^2 (\partial W) F.
     \end{aligned}$$
     逐项计算实部内积差，全部三项 $\operatorname{Re}(F \overline{\partial F})$ 交叉项（系数分别为 $\chi_k W (\partial \chi_k)$、$\chi_k W (\partial \chi_k)$、$\chi_k^2 (\partial W)$）逐点精确抵消：
     $$\operatorname{Re}\bigl(\partial(W u_k)\overline{\partial u_k}\bigr) - \operatorname{Re}\bigl(\partial(\chi_k^2 W F)\overline{\partial F}\bigr) = \bigl(W(\partial\chi_k)^2 + \chi_k(\partial W)(\partial\chi_k)\bigr)|F|^2.$$
   - 在 Lean 中，通过 `FermionMultiplier.form_weighted_packed`（`Variational/WeightedMass.lean:176`）将形式配对拆解为 `weightedFullDensity` 加上动能修正项 $\frac{1}{2}(\mathrm{graphKineticPair}\ (p.\mathrm{apply}\ F)\ F - \mathrm{weightedKinetic}\ F\ p.\mathrm{value})$，再经乘子的几乎处处值与梯度恒等式展开，与上述逐点代数恒等式严格匹配，得到：
     $$\operatorname{Re}\mathcal{Q}_{H_{Z,N}}(W_k u_k, u_k) - e \int W |u_k|^2 = \frac{1}{2}\sum_{s,i,a}\int \bigl(W(\partial_{i,a}\chi_k)^2 + \chi_k(\partial_{i,a} W)(\partial_{i,a}\chi_k)\bigr)|F_s|^2.$$
3. **`e ∫ W |u_k|^2` 的精确消去（无需假设 `e ≤ 0`）**：
   - 将特征值项精确展开为
     $$e \int W |u_k|^2 = \beta e \|u_k\|^2 + \sum_{i=1}^N e \int r_i^2 |u_k|^2.$$
   - 对每个粒子 $i \in \mathrm{Fin}\,N$（$N = n + 1$），定义 `Space` 上连续有界非负函数 $w_k(y) := \min(\|y\|^2, 4R_k^2)$，复合投影 $x \mapsto x_i$ 在 $\mathrm{supp}(u_k) \subset \{\forall j, r_j \le 2R_k\}$ 上恒等于 $r_i^2$。由 `weightedFullDensity_delete`（`Variational/WeightedMass.lean:80`）与 `weighted_core_coordinate`（`Variational/BindingBase.lean:372`）得：
     $$\mathrm{weightedCoreDensity}\ Z\ u_k\ i\ w_k - e \int r_i^2 |u_k|^2 \ge \bigl(E(Z, N-1) - e\bigr)\int r_i^2 |u_k|^2 \ge 0.$$
   - 所有 $r_i^2$ 乘 $e$ 项均被 $(N-1)$-体补集核心能量完全消去；剩余仅含唯一一项 $-\beta e \|u_k\|^2 \ge -\beta U \|u_k\|^2$（仅用到 $e \le E(Z, N-1) \le U$ 与 $\beta > 0$，**不需要 $e \le 0$**）。
   - 同时由逐点复导数恒等式 $\frac{1}{2}\operatorname{Re}(\nabla_i(a(r_i) u_k)\cdot\overline{\nabla_i u_k}) = \frac{1}{2}|\nabla_i(\sqrt{a(r_i)}\, u_k)|^2 - \frac{r_i^2}{2a(r_i)^2}|\sqrt{a(r_i)}\, u_k|^2$ 定义未屏蔽单体形式：
     $$q_\beta[f] := \frac{1}{2}\int_{\mathbb{R}^3} \bigl|\nabla(\sqrt{a(\|x\|)}\,f(x))\bigr|^2\,dx - \int_{\mathbb{R}^3}\Bigl(\frac{Z\beta}{\|x\| a(\|x\|)} + \frac{\|x\|^2}{2a(\|x\|)^2}\Bigr) a(\|x\|)|f(x)|^2\,dx.$$
   - 在 $\nabla\chi_k \neq 0$ 支撑带 $\{R_k < \max_j r_j \le 2R_k\}$ 上，$W \le \beta + 4NR_k^2$、$|\partial_{i,a} W| \le 4R_k$、$|\partial_{i,a}\chi_k| \le C/R_k$，故固定 $k$ 下成立显式有限误差不等式：
     $$\sum_{i=1}^N q_\beta[u_k]_i + \int \Bigl(\sum_{1\le i<j\le N}\frac{\beta + r_i^2 + r_j^2}{\|x_i - x_j\|} - Z\sum_{i=1}^N r_i\Bigr)|u_k|^2 - \beta U \|u_k\|^2 \le C_{\beta, N} \int_{\{\max_j r_j > R_k\}} |F|^2.$$
4. **统一屏蔽单体形式、精确 `+S - S = 0` 恒等式与跨模块声明归属**：
   - **明确唯一声明归属**（消除跨包隐藏依赖，保持 Wave 1 四个 Lean 包完全并行）：
     - `RealWeightedRemoval.lean`（`WP-4A1`）独占定义三维单体形式 $q_\beta[f]$ 与带屏单体形式 $q_\beta^{\mathrm{scr}}[f]$；
     - `RealRadialIndex.lean`（`WP-4A3`）独占定义一维径向检验空间 $D_{\mathbb{R}} / D_{\mathbb{C}}$、一维径向二次型 $Q_{\ell,\tau}[u]$ 及有限维负指标 $\mathrm{negIndex}_{\mathbb{K}}$；
     - `RealAngularS0.lean`（`WP-4A4`，显式依赖 `WP-4A1` 与 `WP-4A3`）同时导入上述两个模块并证明连接三维 $q_\beta^{\mathrm{scr}}$ 与一维 $Q_{0,\tau}$ 的 $4\pi$ 恒等式。
   - 对任意有界连续径向屏蔽函数 $S : \mathbb{R} \to \mathbb{R}$（氦取 $S = \mathrm{he4Screen}$，锂与二周期取 $S \equiv 0$），在 `RealWeightedRemoval.lean` 中统一定义三维屏蔽单体形式：
     $$q_\beta^{\mathrm{scr}}[f] := q_\beta[f] + \int_{\mathbb{R}^3} S(\|x\|)\,|f(x)|^2\,dx.$$
   - 在固定 $k$ 不等式左端同时加 $+\sum_{i=1}^N \int S(r_i)|u_k|^2$ 到单体和、减 $-\sum_{i=1}^N \int S(r_i)|u_k|^2$ 到几何势，是精确的零和恒等式（`+S - S = 0`）：
     - 几何势侧的 $-\sum_{i=1}^4 \mathrm{he4Screen}(r_i)$ 与 `He4Geometry.lean:34-37` 的 `he4GeomPotential` 逐字一致；
     - 单体侧在变换 $\phi(x) = \sqrt{a(\|x\|)}\,f(x)$ 与径向 $u(r) = r\sqrt{a(r)}\,f_{\mathrm{rad}}(r)$ 下有 $|f|^2 = |\phi|^2 / a(r)$，故 $+\int S(r)|f|^2 = +\int \frac{S(r)}{a(r)}|\phi|^2$，精准对接 `RealRadialIndex.lean` 中定义的 1D 径向二次型：
       $$Q_{\ell, \tau}[u] := \int_0^\infty \left[\frac{|u'(r)|^2}{2} + \left(\frac{\ell(\ell+1)}{2r^2} - \frac{Z\beta}{r a(r)} - \frac{r^2}{2 a(r)^2} + \frac{S(r) - \tau}{a(r)}\right)|u(r)|^2\right]dr,$$
       与 `He4Riccati.lean:64-65`（$g = \mathrm{he4ScreenRat} - \tau$）逐字一致；并在 `RealAngularS0.lean` 中对任意光滑紧支撑纯径向函数 $f(x) = f_{\mathrm{rad}}(\|x\|)$ 证明**无权 $L^2(\mathbb{R}^3)$ 精确 $4\pi$ 恒等式**：
       $$Q_{0, \tau}\bigl[r\sqrt{a(r)}\,f_{\mathrm{rad}}(r)\bigr] = \frac{1}{4\pi}\Bigl(q_\beta^{\mathrm{scr}}[f] - \tau\|f\|_{L^2(\mathbb{R}^3)}^2\Bigr).$$
5. **固定 $k$ 单次取极限组装策略**：
   - `RealHe4Main` 与 `RealLiGe6Main` 均在**固定 $k$** 下合并二次权消除、外域 IMS（氦）、几何下界与 Pauli 占据下界，导出显式不等式 $\delta \|u_k\|^2 \le C_{\mathrm{tot}} \int_{\{\max_j r_j > R_k\}} |F|^2$（氦 $\delta = \frac{1}{50}$，锂 $N \ge 6$ 为 $\delta_N \ge \frac{16}{25}$），最后仅取**一次**极限 $k \to \infty$（由控制收敛得 $\|u_k\|^2 \to 1$ 且尾项 $\to 0$），直接导出矛盾。

### 接缝 3：共享复置换不变磨光器（`RealMollifier.lean`）、一般外域 IMS（`RealExteriorIMS.lean`）与氦外域下界（`RealHe4Exterior.lean`）

#### 3A. 共享复值置换不变磨光器与 $H^1$ 强收敛（`Unconditional/RealMollifier.lean`，置于 Wave 1）

- **避免两项既有陷阱**：
  1. Mathlib 的 `ContDiffBump`（`CoulombRadii/FormDomain/HardyMollifier.lean:15`）底层使用 `Nonempty.some`，仅保证中心偶对称 $f(-x) = f(x)$，**不保证粒子置换不变性**；
  2. `RegularizedHardyField.lean:403` 的 `weak_convolution_partial` 是 `OAI.Coulomb` 扁平坐标下的实值引理。
- **直接基于 `OAI.CoulombAtom` 复值基元构造**：
  - 复用 `Variational/WeightedVariance.lean:78, 105, 133` 的复值引理 `convolution_l2_contraction`、`mollified_weak_derivative` 与 `shrinkingBump`（其外半径 `rOut = 2 / (m + 1)`），以及 `FormDomain/WeakChangeVariables.lean:85` 的 `permuteConfiguration π : Configuration N ≃L[ℝ] Configuration N`（保测线性等距）。
  - 定义**置换平均归一化光滑核**：
    $$\bar{\kappa}_m(x) := \frac{1}{N!}\sum_{\pi \in S_N} (\mathrm{shrinkingBump}\ m).\mathrm{normed}\ \mathrm{volume}\ (\mathrm{permuteConfiguration}\ \pi\ x).$$
    由于每个 `permuteConfiguration π` 均保测且保范数，$\bar{\kappa}_m$ 是非负 $C_c^\infty$ 函数、积分为 $1$、支撑半径**严格保持**为 $r_{\mathrm{out}}(m) = 2/(m+1)$，且对一切粒子置换 $\sigma \in S_N$ **严格不变**（$\bar{\kappa}_m(\mathrm{permuteConfiguration}\ \sigma\ x) = \bar{\kappa}_m(x)$）。
  - 对任意紧支撑 `SobolevFermion` 态 $u$（支撑于 $\{r_i \le R\}$），逐自旋分量作卷积 $v_m = \bar{\kappa}_m \star u$：
    1. 自动严格保持费米子反对称性（由变元代换与 $\bar{\kappa}_m$ 置换不变性即得，必要时亦可与 `FermionicDensity.lean:75 fermionAverage` 互证）；
    2. $v_m \in C_c^\infty$，且支撑膨胀不超过 $r_{\mathrm{out}}(m)$（对外域支撑 $\{ \min_i r_i \ge b \}$，当 $2/(m+1) < \varepsilon$ 时，$v_m$ 在 $\{ \min_i r_i \le b - \varepsilon \}$ 上恒等于 $0$）；
    3. 弱导数与卷积交换（直接调用 `mollified_weak_derivative`）；
    4. **$H^1$ 强收敛（$v_m \to u$ 与 $\partial_{i,a} v_m \to \partial_{i,a} u$ 于 $L^2$）**：对一般 $h \in L^2$，由卷积几乎处处收敛 + `convolution_l2_contraction`（$\|\bar{\kappa}_m \star h\|_{L^2} \le \|h\|_{L^2}$）+ 中点 Fatou 引理 + 平行四边形法则，简洁证得 $\|\bar{\kappa}_m \star h - h\|_{L^2} \to 0$；
    5. **库仑势与核势 $H^1$ 连续性**：直接调用复值 `linear_hardy_bound`（`Variational/BindingBase.lean:21-38`，分别作用于单粒子坐标投影 $x \mapsto x_i$ 与粒子差投影 $x \mapsto x_i - x_j$），立得核吸引与电子间排斥在 $H^1$ 强收敛下连续。

#### 3B. 一般外域 IMS 局域化（`Unconditional/RealExteriorIMS.lean`）

- **去 `sInf` 样板的直接齐次外域接口**：主 IMS 定理直接接受**齐次外域形式下界**假设：
  $$\forall G : \mathrm{fermionGraph}\ N,\quad \Bigl(\forall s,\ \forall^{\mathrm{m}} x,\ (\exists i : \mathrm{Fin}\,N,\ \|x_i\| \le b) \to \mathrm{graphComponent}\ s\ \mathrm{none}\ G\ x = 0\Bigr) \implies E_{\mathrm{ext}} \cdot \|\mathrm{fermionGraphValue}\ N\ G\|^2 \le \mathrm{formEnergy}\ Z\ (\mathrm{graphFormVector}\ G),$$
  自动涵盖 $\|g_L.\mathrm{apply}\ F\| = 0$ 的平凡情形，避免引入冗余的 `sInf` 非空性证明。（如需与文档口径对齐，可另附 `exteriorEnergy` 薄包装定义，非空性可复用 `FormDomain/TrialSmoothTest.lean:218-258`。）
- **Lipschitz 局域化与单次 `form_ims`**：
  - 取 $q(x) = \inf_{i : \mathrm{Fin}\,N} \|x_i\|$ 与 $g_L(x) = \min((q(x) - b)_+, L)$，封装为置换对称 `FermionLipschitzMultiplier N`（`Fermionic/Multiplier2.lean:81`）。
  - 利用 Fubini 定理与 `MeasureTheory.Measure.addHaar_sphere`，等半径超曲面 $\{\|x_i\| = \|x_j\|\}$ ($i \neq j$) 及球面 $\{\|x_i\| = b\}$、$\{\|x_i\| = b + L\}$ 均测度为零；在其开补集上几乎处处满足 $\sum_{j,a} (\mathrm{lineDeriv}\ \mathbb{R}\ g_L\ x\ (\mathrm{direction}\ j\ a))^2 \le \mathbf{1}_{\{q(x) \ge b\}}$。
  - 结合接缝 1 的一般本征值 Lipschitz 配对（取 `G := g_L.apply (g_L.apply F)`）与 `FermionLipschitzMultiplier.form_ims`（`Fermionic/Multiplier2.lean:207`），若 $e \le U$ 且 $U + d \le E_{\mathrm{ext}}$（$d > 0$），则对任意 $L > 0$ 有 $d \int g_L^2 |F|^2 \le \frac{1}{2}\int_{\{q \ge b\}} |F|^2$。取 $L = 2R_k$，在 $\mathrm{supp}(u_k)$ 上得固定 $k$ 外域矩不等式：
    $$\int \Bigl((q - b)_+^2 - \frac{1}{2d}\mathbf{1}_{\{q \ge b\}}\Bigr)|u_k|^2 \le \frac{1}{2d}\int_{\{\max_i r_i > R_k\}} |F|^2.$$
  - 对氦（$b = 37/20, d = 39/25, \lambda = 3/10$），逐点有 $\mathrm{he4Moment}(q) \le \mathbf{1}_{\{q \ge b\}}((q-b)^2 - \frac{1}{2d})$，立得固定 $k$ 界：
    $$\frac{3}{10}\int \mathrm{he4Moment}(q(x))|u_k|^2 \le \frac{3}{20d}\int_{\{\max_i r_i > R_k\}} |F|^2.$$

#### 3C. 氦外域 `-13/10` 形式下界（`Unconditional/RealHe4Exterior.lean`）

- **完全解耦**：直接使用外域零支撑谓词 `∀ s, ∀ᵐ x, (∃ i : Fin 4, ‖x i‖ ≤ 37/20) → graphComponent s none G x = 0`，不依赖 `RealExteriorIMS.lean`。
- **碰撞点显式守卫**：对分裂逐点引理显式要求 **`Function.Injective x`**（规避 Lean 中 `1/0 = 0` 在碰撞点破坏不等式的问题）；积分时通过几乎处处单射性与非零核距（`Variational/BindingWeightContinuous.lean:139-143` 的 `configuration_nuclear_ne` 与 `configuration_pair_ne`，复用 `RealHamiltonian/PairLimit.lean:129-132` 模式）自然过渡。
- **光滑矢量场弱配方 + 共享磨光**：
  - 构造全局 $C^\infty(\mathbb{R}^3; \mathbb{R}^3)$ 场 $\widetilde{B}$，在 $\{|x| \ge 9/5 = 1.80\}$ 上等于 $B(x) = -\nabla\log\phi(|x|) = (-\frac{1}{r - 7/4} + \frac{1}{r} + \frac{1}{2})\frac{x}{r}$，在 $\{|x| \le 71/40\}$ 上恒为 $0$。
  - 对截断态 $G_k = \chi_k G$ 用 `RealMollifier.lean` 的置换不变磨光器作 $v_{k,m} = \bar{\kappa}_m \star G_k$：只要 $m \ge 40$（$r_{\mathrm{out}}(m) = 2/(m+1) < 1/20 = 0.05$），$v_{k,m} \in C_c^\infty$ 且在 $\{\exists i, \|x_i\| \le 9/5\}$ 上恒为 $0$。
  - 调用 `RadialBounds/SquareCompletion.lean:37`（`square_completion_integral`）结合对分裂与 SOS 多项式 $P(x) > 0$，得 $\mathrm{formEnergy}\ 2\ v_{k,m} \ge -\frac{13}{10}\|v_{k,m}\|_{L^2}^2$；先由 `RealMollifier` 的 $H^1$ 强收敛 + `linear_hardy_bound` 令 $m \to \infty$，再令 $k \to \infty$，证得齐次外域形式下界 `-(13/10 : ℝ) * ‖fermionGraphValue 4 G‖^2 ≤ formEnergy 2 (graphFormVector G)`。

#### 3D. Track 4A 固定 $k$ 四步符号校核链（`Unconditional/RealHe4Main.lean`）

对反证假设下的归一化阈值本征态 $F$（$Z = 2, N = 4, \beta = 4, U = -143/50$）与 $u_k = \chi_k F$，在**固定 $k$** 下依次合并以下四式（全部符号逐项核对）：
1. **二次权消除**（接缝 2）：
   $$\sum_{i=1}^4 q_4[u_k]_i + \int \Bigl(\sum_{1\le i<j\le 4}\frac{4+r_i^2+r_j^2}{\|x_i - x_j\|} - 2\sum_{i=1}^4 r_i\Bigr)|u_k|^2 - 4U\|u_k\|^2 \le C_1 \int_{\{\max_i r_i > R_k\}} |F|^2.$$
2. **精确 `+S - S = 0` 屏蔽重排 + 外域 IMS 矩界**（接缝 2 + 3B + 3C，注意 $+ \frac{3}{10}\int \mathrm{he4Moment} \le \text{尾项}$ 与 $-\sum_i \mathrm{he4Screen}$ 恰好拼出 `He4Geometry.lean:34-37` 的 `he4GeomPotential`）：
   $$\sum_{i=1}^4 q_4^{\mathrm{scr}}[u_k]_i + \int \mathrm{he4GeomPotential}(x)|u_k|^2 - 4U\|u_k\|^2 \le \Bigl(C_1 + \frac{3}{20 \cdot (39/25)}\Bigr)\int_{\{\max_i r_i > R_k\}} |F|^2.$$
3. **纯内核几何下界**（`He4TreeData.lean:3207 he4_geometry_ge_25`，经 a.e. 非碰撞过渡）：
   $$\int \mathrm{he4GeomPotential}(x)|u_k|^2 \ge 25\|u_k\|^2.$$
4. **屏蔽单体 Pauli 占据下界**（接缝 4 + 5，`he4S0_valid` / `he4S1_valid` / `he4P0_valid`，$\tau_0 = -21/2, \tau_1 = -771/100, \tau_P = -69/10 > \tau_1$）：
   $$\sum_{i=1}^4 q_4^{\mathrm{scr}}[u_k]_i \ge (2\tau_0 + 2\tau_1)\|u_k\|^2.$$
四式相加得固定 $k$ 矛盾不等式：
$$\bigl(2\tau_0 + 2\tau_1 + 25 - 4U\bigr)\|u_k\|^2 = \frac{1}{50}\|u_k\|^2 \le C_{\mathrm{tot}}\int_{\{\max_i r_i > R_k\}} |F|^2.$$
令 $k \to \infty$（$\|u_k\|^2 \to 1$，右端 $\to 0$），得 $\frac{1}{50} \le 0$，矛盾。

### 接缝 4：有限维 `negIndex` 与全结点分段 Riccati–Sturm 桥接（`Unconditional/RealRadialIndex.lean`, `Unconditional/RealRiccatiBridge.lean`）

1. **有限维实/复 `negIndex`（`RealRadialIndex.lean`）**：
   - 在光滑紧支撑径向检验空间 $D_{\mathbb{R}} = \{u : \mathbb{R} \to \mathbb{R} \mid C_c^\infty\text{ on }[0,\infty),\ u(0)=0\}$ 及复值版本 $D_{\mathbb{C}}$ 上，限定 `FiniteDimensional 𝕂 V` 定义 $\mathrm{negIndex}_{\mathbb{K}}(Q) \in \mathrm{ENat}$（参照 `FluorineExteriorBridge.lean:19-50`，避开无限维 `finrank = 0` 退化）。
   - 对实系数二次型 $Q_{\mathbb{C}}(u) = Q_{\mathbb{R}}(\operatorname{Re} u) + Q_{\mathbb{R}}(\operatorname{Im} u)$，若复线性求值映射 $T_{\mathbb{C}} : D_{\mathbb{C}} \to_{\mathbb{C}} (\mathrm{Fin}\,k \to \mathbb{C})$ 的核上非负（由实部/虚部各自满足实核非负性即得），则直接在 $\mathbb{C}$ 上用秩-零度定理证得 $\mathrm{negIndex}_{\mathbb{C}}(Q_{\mathbb{C}}) \le k$，杜绝实/复维数混淆。
2. **全结点分段积分与精确通分分母（`RealRiccatiBridge.lean`）**：
   - 精确对接既有命名空间：**`W4Ionization.HeliumDianion.RiccatiCertValid`**（`He4Riccati.lean:97`）与 **`W4Ionization.SecondPeriod.GeneralRiccati.RiccatiCertValid`**（`GeneralRiccati.lean:85`）。
   - **按全部相邻结点（`s.knots.zip s.knots.tail`）及尾区间 `[endRadius, ∞)` 逐段积分**（而非仅在 `cuts` 处分段）：
     - 在每个普通内部结点与 `endRadius` 处，由 `riccatiStructure` / `structureAndJunctions` 的结点连续性条件，$y(r)$ 连续，相邻两段边界项 $+y(r_j)|u(r_j)|^2$ 与 $-y(r_j)|u(r_j)|^2$ **逐项精确抵消**；
     - 仅在 $0$ 与各极点截点 $c \in \mathrm{cert.cuts}$ 处需取双侧极限：对任意位于 $c$ 任一侧的 $r$，统一使用无序闭区间 **`Set.uIcc c r`** 上的微积分基本定理与 Cauchy–Schwarz 得 $|u(r)|^2 \le |r - c|\int_{\mathrm{uIcc}\,c\,r}|u'|^2$（同时覆盖 $r < c$ 与 $r > c$），与 $y(r)$ 的一阶极点相乘后 $y(r)|u(r)|^2 \to 0$；在 $\infty$ 处由紧支撑为 $0$。
   - **精确通分分母匹配**：
     - 普通区间分支（`W4Ionization.HeliumDianion.riccatiSegmentPoly`、`W4Ionization.SecondPeriod.GeneralRiccati.riccatiSegmentPoly` 当 `!(cert.reciprocal && decide (1 ≤ left.1))`）：多项式由 $2V - y' - y^2$ 乘正分母 **$r a(r)^2 p(r)^2$** 得到；
     - 倒数插值分支（`W4Ionization.SecondPeriod.GeneralRiccati.riccatiSegmentPoly` 当 `cert.reciprocal && decide (1 ≤ left.1)`，见 `GeneralRiccati.lean:47-55`）：乘正分母 **$r^2 a(r)^2 p(r)^2$** 得到；
     - 尾区间分支（$r \ge \mathrm{endRadius}$，`riccatiTailPoly`）：乘正分母 **$r^2 a(r)^2$** 得到。
   - **氦分段线性屏蔽匹配**：调用 `He4Screen.lean:32, 85, 113`（`he4Screen_cast`、`he4Screen_interpolate`、`he4Screen_tail`）将每段有理线性插值 `g` 与实函数 `he4Screen r - cert.tau` 严格相等对应。

### 接缝 5：`PhysicalBridge` Pauli 连接、解耦 $\mathbb{S}^2$ Poincaré（`2`）与有限秩特征基占据（`Unconditional/RealAngularS0.lean`, `Unconditional/RealPauliOccupation.lean`）

1. **`FormVector` ↔ `H1Vector` 精确 Pauli 连接（`RealPauliOccupation.lean`）**：
   - 给定紧支撑光滑反对称 `SobolevFermion` 态 $v$（由接缝 3A 的 `RealMollifier` 产出），先映入 `NeutralAtom.FormDomain`（无须预先归一化），再经 `CoulombRadii/Variational/PhysicalBridge.lean:15-45, 71-105, 132-139`（`flattenConfiguration`、`asH1`、`asH1_antisymmetric`、`asH1_mass`）映入 `Coulomb.H1Vector N`，保持反对称性与 $L^2$ 质量。
   - 利用 `CoulombRadii/FieldAnalysis/ConfigurationMeasurableEquiv.lean:188, 276, 314, 329, 358`（`orbitalCoefficient_pauli`、`CompleteOrbitals`、`HilbertBasis_completeOrbitals`），取 $(N-1)$-体空间的可数规范正交 Hilbert 基 $\{e_m\}_{m \in \mathbb{N}}$，定义光滑紧支撑 1-体切片 $f_m(x_0, \sigma_0) := \sum_{\sigma'}\int_{\mathbb{R}^{3(N-1)}}\overline{e_m(x', \sigma')}\,v(x_0, x'; \sigma_0, \sigma')\,dx'$。
   - 对任意归一化 1-体自旋轨道 $\eta \in L^2(\mathbb{R}^3; \mathbb{C}^2)$，先通过 Mathlib `Orthonormal.exists_hilbertBasis_extension` 将 $\{\eta\}$ 扩充为单体自旋轨道空间的可数规范正交 Hilbert 基，再由该基张量积在 $(N-1)$-体空间上的完备性识别：$\eta$-收缩态 $x' \mapsto \langle \eta, v(\cdot, x') \rangle_{L^2(\mathbb{R}^3;\mathbb{C}^2)}$ 的 $(N-1)$-体 $L^2$ 范数平方精确等于 `orbitalCoefficient_pauli`（`ConfigurationMeasurableEquiv.lean:188`）中固定 `b i = a` 的完整张量系数和，由此由反对称性得：
     $$\|\langle \eta, v(\cdot, -) \rangle_{1}\|_{L^2(N-1)}^2 \le \frac{1}{N}\|v\|_{L^2}^2.$$
     随后对该 $(N-1)$-体收缩向量在任意有限正交族 $\{e_0, \dots, e_{M-1}\}$ 上应用 Bessel 不等式，得：
     $$\sum_{m < M} |\langle \eta, f_m \rangle_{L^2}|^2 \le \|\langle \eta, v(\cdot, -) \rangle_{1}\|_{L^2(N-1)}^2 \le \frac{1}{N}\|v\|_{L^2}^2.$$
2. **解耦的球面平均、$4\pi$ 恒等式与尖锐 $\mathbb{S}^2$ Poincaré（常数 `2`）（`RealAngularS0.lean`，导入 `RealWeightedRemoval` 与 `RealRadialIndex`）**：
   - 将每个切片 $f_m = f_m^{(0)} + f_m^{(\ge 1)}$ 正交分解为球面平均与零均值部分，并在本模块中证明连接 `RealWeightedRemoval.q_β^{scr}` 与 `RealRadialIndex.Q_{0,\tau}` 的无权 $L^2(\mathbb{R}^3)$ $4\pi$ 恒等式。
   - 初等 SOS 证明尖锐 $\mathbb{S}^2$ Poincaré（$\int_{\mathbb{S}^2}|\nabla_{\mathbb{S}^2} g|^2 \ge 2\int_{\mathbb{S}^2}|g|^2$）：
     - $|m| \ge 1$ 分支为**不等式 `≥`**（因左端减去右端后余出非负项 $\frac{(m^2 - 1)h^2}{1 - t^2} \ge 0$，仅在 $|m| = 1$ 时取等）：
       $$(1-t^2)(h')^2 + \frac{m^2}{1-t^2} h^2 - 2h^2 \ge (1-t^2)\Bigl(h' + \frac{t}{1-t^2} h\Bigr)^2 - \frac{d}{dt}(t h^2);$$
     - $m = 0$ 分支（$\int_{-1}^1 h(t)\,dt = 0$）：记 $A(t) := 1 - t^2$、$H(t) := \int_{-1}^t h(s)\,ds$（零均值推出 $H(\pm 1) = 0$ 且 $|H(t)| \le \|h\|_\infty (1 - |t|)$），对实部、虚部分别应用已符号验证的精确双平方和恒等式：
       $$A(h')^2 - 2h^2 = A\Bigl(h' + \frac{2H}{A}\Bigr)^2 + 2\Bigl(h + \frac{2tH}{A}\Bigr)^2 - \frac{d}{dt}\Bigl(4hH + \frac{4tH^2}{A}\Bigr),$$
       在 $[-1+\varepsilon, 1-\varepsilon]$ 积分并令 $\varepsilon \to 0^+$，由有界性与 $H(\pm 1) = 0$ 得边界项严格消失，立得 $\ge 0$。
   - **完全解耦设计**：`RealAngularS0.lean` **不导入 `RealRiccatiBridge.lean`**，而是接受显式径向非负假设 `∀ u ∈ D_ℂ, 0 ≤ Q_{1, τ_P}[u]`，直接推出 $q_\beta^{\mathrm{scr}}[f_m^{(\ge 1)}] \ge \tau_P \|f_m^{(\ge 1)}\|_{L^2}^2$；主定理模块 `RealHe4Main` 与 `RealLiGe6Main` 在组装时分别传入 `he4P0_valid` / `liGe6_P0_valid` 导出的径向界。
3. **有限秩特征基对角化（降序反序处理）与分项 Parseval 极限（`RealPauliOccupation.lean`）**：
   - 固定自旋 $\sigma \in \mathrm{Fin}\,2$ 与截断 $M \in \mathbb{N}$，在有限维复空间 $W_{M,\sigma} = \mathrm{span}_{\mathbb{C}}\{f_0^{(0)}(\cdot,\sigma), \dots, f_{M-1}^{(0)}(\cdot,\sigma)\}$ 上以**无权 $L^2(\mathbb{R}^3)$ 内积**经有限维 Riesz 表示构造自伴线性算子 $T : W_{M,\sigma} \to_{\mathbb{C}} W_{M,\sigma}$（`LinearMap.IsSymmetric T`），精确表示 $q_\beta^{\mathrm{scr}}|_{W_{M,\sigma}}$。
   - 单独处理 $d = \mathrm{finrank}_{\mathbb{C}} W_{M,\sigma} = 0$ 及 $d < k$ 的退化情形；对 $d \ge 1$ 调用 `LinearMap.IsSymmetric.eigenvectorBasis`（Mathlib `Spectrum.lean:300, 312`），**显式注意 `eigenvalues_antitone` 按降序排列特征值**，经 `Fin.revPerm` 反序重排得升序实特征值 $\lambda_1 \le \dots \le \lambda_d$ 与对应 $L^2$-规范正交特征基 $\{\eta_1, \dots, \eta_d\} \subset W_{M,\sigma}$。
   - 因接缝 2 的 $4\pi$ 恒等式 $Q_{0,\tau}[r\sqrt{a}\,\eta_{\mathrm{rad}}] = \frac{1}{4\pi}(q_\beta^{\mathrm{scr}}[\eta] - \tau\|\eta\|_{L^2}^2)$ 在无权 $L^2(\mathbb{R}^3)$ 上**精确成立**，若 $\lambda_k < \tau$ 则 $V_k = \mathrm{span}_{\mathbb{C}}\{r\sqrt{a}\,\eta_{1,\mathrm{rad}}, \dots, r\sqrt{a}\,\eta_{k,\mathrm{rad}}\}$ 为 $k$ 维复子空间且其上 $Q_{0,\tau} < 0$，立即与 $\mathrm{negIndex}_{\mathbb{C}}(Q_{0,\tau}) \le k - 1$ 矛盾。
   - **变号 Parseval 极限 $M \to \infty$ 的严格处理**：**严禁对变号泛函 $q_\beta^{\mathrm{scr}}[f_m]$ 直接使用单调收敛定理**！改将 $q_\beta^{\mathrm{scr}}[f_m]$ 拆分为四项各自非负的积分——加权动能、势能正部、势能负部与 $L^2$ 质量（由 `SobolevFermion` 与 `linear_hardy_bound` 保证每一总和有限），对每一非负项分别由 Parseval/Tonelli 取 $M \to \infty$ 极限后再作减法，并经 `RealMollifier` 的 $H^1$ 连续性传回截断态 $u_k$。

### 接缝 6：3D 径向/牛顿球壳积分库与变分试探态（`Unconditional/RealRadialIntegrals.lean`, `Unconditional/RealHeTrial.lean`, `Unconditional/RealLiTrial.lean`）

- **私有辅助声明重证说明**：既有 `RealHamiltonian/HeliumBridge.lean:11-13`（`singlet`, `singlet_perm`）、`RealHamiltonian/Hydrogenic.lean:10-122` 径向辅助引理，以及 `SecondPeriod/SlaterTrials.lean:92`（`radial_integral`）均为 **`private`**。为保持全部基线文件 100% 只读，这些基础引理在 `Unconditional/RealRadialIntegrals.lean` 与 `Unconditional/RealHeTrial.lean` 中本地重证，零修改基线源码。
- **积分库（`RealRadialIntegrals.lean`）**：建立 3D 球坐标积分、3D 指数矩 $4\pi (n+2)!/\alpha^{n+3}$，并连接 `Universal/ThreeChannelEnergy.lean:233` 的 `shell_polar_average` 证得牛顿球壳定理，精确匹配 `SlaterTrials.triangular`（`SlaterTrials.lean:21`）。
- **氦 Chandrasekhar 试探态（`RealHeTrial.lean`）**：构造双指数单态 `FormVector 2`，验证 `SobolevFermion` 与精确 Rayleigh 商 `-759814/265041 < -143/50`，经 `Variational/Slices.lean:327`（`SobolevFermion.energy_mul_mass_le`）与 `Atom.lean:28`（`E_eq_variational`）导出 **`RealHamiltonian.E 2 2 ≤ -(143/50 : ℝ)`**。
- **锂 `1s² 2s` Slater 行列式（`RealLiTrial.lean`）**：复用 `RealRadialIntegrals.lean` 与 `SlaterTrials.orthogonality_1s_2s`（`SlaterTrials.lean:99`），证得 `E 3 3 ≤ W4Ionization.LithiumDianion.liTrialEnergy` 及 **`E 3 3 ≤ (-7 : ℝ)`**（由 `LiGe6.lean:23 li_trial_energy_le`）。

---

## 4. Track 4B-2、Track 4C 与 Track 4D 技术规格与推进/中止判据

### 4.1 Track 4B-2：二周期 B–Ne 与无条件氟 $N = 13$（Wave 3 条件推进，隔离 worktree）

- **前置门槛**：Wave 1–2 通过编译、公理审计；且在 `WP-4B2c` 启动前须单独完成一份 Wave 3 细化规格核查。所有 Wave 3 模块在独立 `isolation: "worktree"` 开发，仅全量验收通过后合入主任务分支。
- **三项新增组件与四步氟外域解析路径**：
  1. **`RealAngularP1.lean`（`WP-4B2a`）**：补充三个实 $p$-谐波方向正交投影与 $\ell \ge 2$ 尖锐 $\mathbb{S}^2$ Poincaré 常数 `6`，支持一般 `p : List ℚ` 列表与 `occupationLower`。
  2. **`RealSlaterCondon.lean`（`WP-4B2b`）**：补充 $\ell = 1, 2$ 多极球壳角积分，构建 $5 \le Z \le 10$ 的 `1s² 2s² 2p^{Z-4}` Slater 行列式。**实笛卡尔 $p$-轨道防重复计数注记**：对不同轨道同自旋 $p$-$p$ 电子对，能量中的 $L = 2$ 多极贡献为直接项 $-\frac{2}{25}$ 与交换项 $-\frac{3}{25}$（即从能量中减去正交换积分 $\frac{3}{25} F^2$），合计 $-\frac{1}{5}$，恰好匹配 `SecondPeriod/SlaterTrials.lean:49-54` 的 `- (sameSpin : ℚ)/5 * repulsion p p 2 true`（其中 `repulsion p p 2 true > 0` 以负号进入能量，严禁漏计或重复计入直接项 $-\frac{2}{25}$）。
  3. **`RealFluorineExterior.lean` + `RealSecondPeriodMain.lean`（`WP-4B2c`）**：绕过 `FluorineExteriorBridge.lean:98-103` 的无限 `RadialLevels`，直接由纯内核 `exterior_index_bounds`（`FluorineExteriorBridge.lean:86`）建立无条件氟 $N = 13$ 的**屏蔽单体能量和下界 `-11427/200`**，再按 `SpectralFramework.lean:84, 96-103` 扣除对分裂常数 $\frac{t^2}{2s} = \frac{25}{2 \cdot (14/25)} = \frac{625}{28}$，得到**物理外域能量下界 $-\frac{11427}{200} - \frac{625}{28} = -\frac{111239}{1400}$**，须显式完成四步解析推导：
     - **步骤（1）径向外推、严格零迹磨光与次序取极限**：对外域态先作径向外推 $x \mapsto (1+\varepsilon)^{-1} x$，再以半径 $< \varepsilon \cdot (7/50)$ 的 `RealMollifier` 置换不变核卷积，确保光滑态在 $r = 7/50$ 处严格取零，满足 `FluorineExteriorMatrix.lean:684-720` 中 `RadialState` 的内边界 Dirichlet 零迹条件；先令磨光半径 $\to 0$（由 `RealMollifier` 的 $H^1$ 强收敛传递下界），再令外推参数 $\varepsilon \to 0^+$（由缩放 $H^1$ 连续性传回原外域态）；
     - **步骤（2）外域无权径向变换**：在 $(7/50, \infty)$ 上作无权径向代换 $u(r) = r f_{\mathrm{rad}}(r)$，将对分裂后的外域有效势 $-Z/r + (t u(r) - u(r)^2/2)/s$ 精确对接至 `W4Ionization.SecondPeriod.FluorineExterior.radialDensity`（并统一扣除常数 $t^2/(2s)$ 还原物理外域下界 $-\frac{111239}{1400}$）；
     - **步骤（3）实值化对角与复化保持 `RadialIndexLE`**：将有限维轨道张成空间的实部与虚部分别并入实有限维空间进行实对称特征基对角化，再复化，严格保留 `W4Ionization.SecondPeriod.FluorineExterior.RadialIndexLE` 界；
     - **步骤（4）规格前置核查**：`WP-4B2c` 开工前先核对上述三步接口签名的 Wave 3 细化规格。

### 4.2 Track 4C：锂 $N=5$ 107,964 叶树纯核消除（实测中止依据与强化判据）

- **既有实测数据**（严格核验自 `probes/li5_p2_breakthrough/bench_compact_results.json` 与 `li5_geometry_final.json`）：
  1. 全树共 **107,964** 叶（`p12 = 97,425` 占 90.2%，`p1_gram = 9,261`、`triangle = 717`、`outer = 561`），重构叶箱相对宽度中位数为全叶 `0.2110` / `p12` 叶 `0.1825`。
  2. `packed50`（50 叶 `p12` 样本，`decide +kernel`）实测 CPU `3.2248 s/leaf`、墙钟 `4.4762 s/leaf`、`.olean` `136.5 KB/leaf`（`6,825,416 B / 50`）；仅按 `p12` 单独外推（`strict_refit_p12_only`，**不含其余 10,539 非 `p12` 叶与整树组装**，`full_tree = "not_run"`）即需 **875.95 分钟墙钟 / 631.06 分钟（8 槽理想分摊，总 CPU 5,048.49 分钟）/ 11.94 GiB `.olean`**；即便压至 5,000 叶 `p12`，按同速率外推仍需 **46.63 分钟墙钟**（`33.6 分钟` 8 槽理想 CPU 分摊）。
  3. 既有子树嫁接在 22,621 叶切片上对目标 `77/2` 的总叶缩减仅 **`3.86%`**（`p12` 缩减 **`3.59%`**；目标放宽至 `192/5` 时切片缩减方达 `31.4%–32.3%`）。
- **单次 ≤ 20 分钟离线探针（`WP-4C-probe`，`probes/stage4_li5_corner_probe/`，≤ 2 CPUs）与强化 Go 判据**：
  - 探针必须在 22,621 叶切片上运行**真实的递归子树合并叶计数**（明确报告分母、抽样单元与全部 4 类叶层的分层成本），而非仅测局部通过率。
  - **刚性继续判据**：仅当按真实递归子树合并与全分层成本（含 `p12`、`p1_gram`、`triangle`、`outer` 与整树组装）核算后的**全树预算严格 `< 60 min` 墙钟且 `< 2 GiB` `.olean`** 时，才判为可行。
  - **额外诚实边界**：即使探针通过，后续 Lean 改造仍需**另行立项并过独立设计审查**（不直接并入 Wave 2）；且 `Li5Main` 依然同时保留 `LithiumSpectralModel` 与 `hTree` 两项条件。未达标则立即中止并诚实记录。

### 4.3 Track 4D：普适斜率缺口 `0.003581`（精确口径与定向 $s \approx 4.60$ 字典探针）

- **既有精确核验数据**：
  1. **Lean 已认证一致上界**：`Universal/CeilingSharpBridge.lean:411-429`（`variational_ceiling_sharp` / `variational_ceiling_sharp_toReal`）在 Lean 内核内严格证明对所有 $s \ge 1$ 有 `(beta3D s).toReal ≤ 9513/10000`（`951301/1000000` 是离线 `probes/universal_break_1052/ceiling.json:2` 的数值上界，Lean 证书取整为 `9513/10000`，对应斜率下限 `10000/9513 ≈ 1.051193`）。
  2. **81 轮廓数值诊断（未入库临时复算，标为诊断参考）**：对既有 `probes/universal_break_1052/{shell_1_axes,shell_3_axes,tilted_shells,fine_shells}.json` 中 81 组试探轮廓的未入库临时区间复算在 $s \approx 4.636439202$ 处给出 `0.951292347591 ≤ min_j U_j(s) ≤ 0.951292347592`（尚未持久化为 `probes/` JSON；仅作辅助参考，Stage 4 上界事实仍以 Lean 内核已证 `9513/10000` 为准，且暂不重证上界）。
  3. **第 5 通道（$\ell = 4$）对比**：在 $s = 4.3$ 处，5 通道（`channel_5_4.3.json`，`4733/5000 = 0.94660`）减去 4 通道（`channel_4_4.3.json`，`47331/50000 = 0.94662`）为 **`-0.00002`**（略差而非更优）；另既有 `channel_4_4.55.json` 含 108 项、`full_candidate_5_4.6.json` 含 110 项（仅为抽样结果），单一 $s = 4.3$ 对照不足以断定高 $s$ 处瓶颈成因，故“字典扩容可提升 $s \in [4.55, 4.65]$ 下界”作为**待验证假设**交由 `WP-4D-probe` 实测。
  4. **定向探索空间与目标定义**：既有 $s = 4.45$ 认证下界为 `94807/100000`（斜率 `100000/94807 ≈ 1.054774`），与 `10000/9513` 之间缺口为 `0.003581`。本次探针瞄准目标斜率 **$\le 1/0.9495 \approx 1.053186$**（即至少削减 `0.003581` 缺口的 **$\ge 44.3\%$**），但不作“唯一可回收空间”的因果断言。
- **单次 ≤ 20 分钟离线探针（`WP-4D-probe`，`probes/stage4_s460_dict_probe/`，≤ 2 CPUs）与 `WP-4D-Lean` 判据**：
  - 探针须先对既有 `CertS445Part1`–`CertS445Part4` 中的代表分片执行一次实测计时（记录 106 字典项 / 114 波项及各分片实际步数 `248/249/249/249`［合计 995 步］下的真实分片编译耗时，据此校准单位「波项 × 步」成本）；随后按新证书的波项数与**各分片各自步数**分别估算每个分片的编译耗时（绝不把总步数再乘以分片数重复计量），再计算 8 槽调度下的**最长关键路径墙钟时间**，并计入串行前置（`CertS4xxBase` 等）与最终组装（`CertS4xx`）耗时。
  - 仅当（a）在最优指数 $s^* \in \{4.55, 4.60, 4.65\}$ 上达到可认证下界 $\kappa \ge 0.9495$，且（b）具备上述实测分片校准证据并满足 8 槽关键路径总墙钟（含串行前置与最终组装）**$\le 3\text{ h}$** 时，才在独立 `isolation: "worktree"` 启动 `WP-4D-Lean`；**缺失实测耗时基准证据时严禁判 Go**。
  - 证书模块与代数结构命名必须与实际最优指数 $s^*$ 一致（`CertS4xx*` 与 `HPSAtomInputS4xx`，取 `455`/`460`/`465`），且**明确保留 `HPSAtomInputS4xx` 与 `hβ` 的条件结构边界**（绝不修改 `CertS445*`）。

---

## 5. 模块依赖图（DAG）与四波并行工作包划分

### 5.1 新增模块依赖关系图（零隐藏依赖）

```mermaid
flowchart TD
    subgraph Existing["既有 Stage 3 只读基线 (240 源码 / 237 主模块，100% 只读)"]
        E_RH["RealHamiltonian/{Atom,Sector,Binding,Lieb,Core/*}"]
        E_HE["HeliumDianion/{He4TreeData,He4RiccatiData,He4Screen,He4Geometry}"]
        E_LI["LithiumDianion/{LiGe6,LiGe6Data}"]
        E_SP["SecondPeriod/{GeneralRiccati,SlaterTrials,FluorineExteriorBridge,FluorineExteriorMatrix}"]
        E_UN["Universal/{ThreeChannelEnergy,FourChannelArith,CeilingSharpBridge}"]
    end

    subgraph Wave1["Wave 1: 4 个独立 Lean 包 (9 模块) + 2 个 20-min 探针 (6 路全并行)"]
        W1_Build["scripts/build_unconditional.py"]
        W1_Eig["Unconditional/RealEigenstate.lean"]
        W1_Rem["Unconditional/RealWeightedRemoval.lean"]
        W1_IMS["Unconditional/RealExteriorIMS.lean"]
        W1_Mol["Unconditional/RealMollifier.lean"]
        W1_HeExt["Unconditional/RealHe4Exterior.lean"]
        W1_RadInt["Unconditional/RealRadialIntegrals.lean"]
        W1_HeTri["Unconditional/RealHeTrial.lean"]
        W1_Idx["Unconditional/RealRadialIndex.lean"]
        W1_Ric["Unconditional/RealRiccatiBridge.lean"]
        W1_P4C["probes/stage4_li5_corner_probe/"]
        W1_P4D["probes/stage4_s460_dict_probe/"]
    end

    subgraph Wave2a["Wave 2a: 2 路并行 (3 模块)"]
        W2_Ang0["Unconditional/RealAngularS0.lean"]
        W2_Pauli["Unconditional/RealPauliOccupation.lean"]
        W2_LiTri["Unconditional/RealLiTrial.lean"]
    end

    subgraph Wave2b["Wave 2b: 2 路无条件主定理 (2 模块) + 条件隔离 4D"]
        W2_HeMain["Unconditional/RealHe4Main.lean (real_he_ionization_bound_le_three)"]
        W2_LiMain["Unconditional/RealLiGe6Main.lean (real_li_ionization_bound_le_five)"]
        W2_4D["[隔离 worktree] Universal/{CertS4xx*,HPSAlgebraS4xx} (条件)"]
    end

    subgraph Wave3["Wave 3 (条件, 隔离 worktree): Track 4B-2 二周期 B-Ne (4 模块)"]
        W3_Ang1["Unconditional/RealAngularP1.lean"]
        W3_SC["Unconditional/RealSlaterCondon.lean"]
        W3_FExt["Unconditional/RealFluorineExterior.lean"]
        W3_SPMain["Unconditional/RealSecondPeriodMain.lean"]
    end

    subgraph Wave4["Wave 4: 原子审计同步与论文报告交付"]
        W4_Aud["scripts/audit_all_w4.py + audit_w4_full.log"]
        W4_Doc["paper/main.tex + paper/main.pdf + REPORT.md"]
    end

    E_RH --> W1_Eig --> W1_Rem
    W1_Eig --> W1_IMS
    E_RH --> W1_Mol --> W1_HeExt
    E_RH --> W1_RadInt --> W1_HeTri
    E_UN --> W1_RadInt
    W1_Idx --> W1_Ric
    E_HE --> W1_Ric
    E_SP --> W1_Ric

    W1_Rem --> W2_Ang0
    W1_Rem --> W2_Pauli
    W1_Idx --> W2_Ang0 --> W2_Pauli
    W1_Mol --> W2_Pauli
    W1_RadInt --> W2_LiTri
    E_LI --> W2_LiTri
    E_SP --> W2_LiTri

    W1_Rem --> W2_HeMain
    W1_IMS --> W2_HeMain
    W1_HeExt --> W2_HeMain
    W1_HeTri --> W2_HeMain
    W1_Ric --> W2_HeMain
    W2_Pauli --> W2_HeMain
    E_HE --> W2_HeMain

    W1_Rem --> W2_LiMain
    W1_Ric --> W2_LiMain
    W2_Pauli --> W2_LiMain
    W2_LiTri --> W2_LiMain
    E_LI --> W2_LiMain

    W1_P4D -.->|"满足 κ>=0.9495 且 <=3h"| W2_4D
    E_UN -.-> W2_4D

    W2_Ang0 --> W3_Ang1
    W2_Pauli --> W3_Ang1
    W1_RadInt --> W3_SC
    E_SP --> W3_SC
    W3_Ang1 --> W3_FExt
    W1_Mol --> W3_FExt
    W1_IMS --> W3_FExt
    E_SP --> W3_FExt
    W3_Ang1 --> W3_SPMain
    W3_SC --> W3_SPMain
    W3_FExt --> W3_SPMain
    W1_Rem --> W3_SPMain
    W1_Ric --> W3_SPMain

    W2_HeMain --> W4_Aud
    W2_LiMain --> W4_Aud
    W2_4D -.-> W4_Aud
    W3_SPMain -.-> W4_Aud
    W4_Aud --> W4_Doc
```

### 5.2 四波并行工作包表（包间严格写权不重叠；包内箭头表示串行次序）

| 波次 | 工作包 | 独占写入文件白名单（均位于 `Conjectures/UniversalIonization/Stage7/` 下） | 前置依赖、工作区模式与交付物 |
|---|---|---|---|
| **Wave 1** | `WP-4A1` | `scripts/build_unconditional.py`（独占构建器）<br>`lean/W4Ionization/Unconditional/RealEigenstate.lean` → `RealWeightedRemoval.lean`, `RealExteriorIMS.lean` | 无前置；共享工作区；交付 `build_unconditional.py`、一般阈值本征态、形式域 `(H2)` 二次权消除、直接齐次外域 IMS 引理 |
| **Wave 1** | `WP-4A2a` | `lean/W4Ionization/Unconditional/RealMollifier.lean` → `RealHe4Exterior.lean` | 无前置；共享工作区；交付置换平均复磨光器与 $H^1$ 强收敛、解耦氦外域 `-13/10` 齐次形式下界 |
| **Wave 1** | `WP-4A2b` | `lean/W4Ionization/Unconditional/RealRadialIntegrals.lean` → `RealHeTrial.lean` | 无前置；共享工作区；交付 3D 径向/牛顿球壳积分库、Chandrasekhar `E 2 2 ≤ -143/50` |
| **Wave 1** | `WP-4A3` | `lean/W4Ionization/Unconditional/RealRadialIndex.lean` → `RealRiccatiBridge.lean` | 无前置；共享工作区；交付有限维实/复 `negIndex` 与全结点 `He4Riccati` + `GeneralRiccati` 双桥接 |
| **Wave 1** | `WP-4C-probe` | `probes/stage4_li5_corner_probe/*` | 无前置；≤ 20 min、≤ 2 CPUs；22,621 叶切片真实递归子树合并与全分层成本核算 |
| **Wave 1** | `WP-4D-probe` | `probes/stage4_s460_dict_probe/*` | 无前置；≤ 20 min、≤ 2 CPUs；$s \in \{4.55,4.60,4.65\}$ 字典扩容 `κ` 与 `checkWaveCert` 步数/耗时估算 |
| **Wave 2a** | `WP-4A4` | `lean/W4Ionization/Unconditional/RealAngularS0.lean` → `RealPauliOccupation.lean` | 依赖 `WP-4A1`（`RealWeightedRemoval` 的三维 `q_β^{scr}`）、`WP-4A2a`（`RealMollifier`）与 `WP-4A3`（`RealRadialIndex` 的一维 `Q_{ℓ,τ}`）；解耦 `RealRiccatiBridge`；交付 $4\pi$ 恒等式、$\mathbb{S}^2$ Poincaré `2` 与有限秩 Pauli 占据 |
| **Wave 2a** | `WP-4B1a` | `lean/W4Ionization/Unconditional/RealLiTrial.lean` | **仅依赖 `WP-4A2b`**（`RealRadialIntegrals`），与 `WP-4A4` 同回合齐发；交付 `E 3 3 ≤ -7` |
| **Wave 2b** | `WP-4A5` | `lean/W4Ionization/Unconditional/RealHe4Main.lean` | 依赖 `WP-4A1/4A2a/4A2b/4A3/4A4`；交付无条件 `real_he_ionization_bound_le_three` |
| **Wave 2b** | `WP-4B1b` | `lean/W4Ionization/Unconditional/RealLiGe6Main.lean` | 依赖 `WP-4A1/4A3/4A4/4B1a`；交付无条件 `real_li_ionization_bound_le_five` |
| **Wave 2b** *(条件)* | `WP-4D-Lean` | `lean/W4Ionization/Universal/CertS4xx*.lean`<br>`lean/W4Ionization/Universal/HPSAlgebraS4xx.lean` | 仅当 `WP-4D-probe` 通过实测校准硬判据时启动；**在独立 `isolation: "worktree"` 开发**，全量验收通过后再合入 |
| **Wave 2 检查点** | **Track 4A + 4B-1 验收与审计同步** | `scripts/audit_all_w4.py`<br>`audit_w4_full.log` | 同步将 `audit_all_w4.py` 更新至 `254/251`、`HEADLINES` 与 2 条显式 `example` 类型断言；完成 `build_unconditional.py` 零告警编译 + `audit_all_w4.py` 全传递公理审计 |
| **Wave 3a** *(条件)* | `WP-4B2a` | `lean/W4Ionization/Unconditional/RealAngularP1.lean` | 基于已验收 Wave 2 提交在**独立 `isolation: "worktree"`**开发（因 Lean 4.34.1 `SearchPath.findWithExt` 按顶层包 `W4Ionization/` 仅查首个匹配目录而不跨路径回退，子工作区先建立单一完整的本地 `.build/W4Ionization/`，以按文件复制复刻基线 `.olean` 并保持合理 `mtime` 供 `audit_all_w4.py` 检查，再仅向本地 `.build/W4Ionization/` 增量写入本包新 `.olean`）；交付 $p$-投影与 $\ell \ge 2$ Poincaré `6` |
| **Wave 3a** *(条件)* | `WP-4B2b` | `lean/W4Ionization/Unconditional/RealSlaterCondon.lean` | 基于已验收 Wave 2 提交在**独立 `isolation: "worktree"`**与 `WP-4B2a` 并行开发（同上建立单一本地 `.build/W4Ionization/` 复用基线 `.olean`）；交付 B–Ne Slater–Condon 上界 |
| **Wave 3b** *(条件)* | `WP-4B2c` | `lean/W4Ionization/Unconditional/RealFluorineExterior.lean` → `RealSecondPeriodMain.lean` | 先在**隔离集成分支**合并已过审的 `WP-4B2a` 与 `WP-4B2b` 提交并完成 **Wave 3 细化规格核查**，再基于该隔离集成分支启动 `WP-4B2c`（单一本地 `.build/W4Ionization/` 复用基线 `.olean` 并增量编译前两包与本包，同时更新 `mtime` 以通过本地审计）；全审通过后再合入主任务分支 |
| **Wave 4** | `WP-4-Audit` | `scripts/audit_all_w4.py`<br>`audit_w4_full.log` | 若合入了可选 Wave 3 或 `WP-4D-Lean`，按实际新增模块数再次同步更新 `audit_all_w4.py`（`258/255` 或 `+k`）、`HEADLINES` 与 `example` 断言并复跑全量审计（若未合入可选扩展，复核 Wave 2 检查点日志零偏差即可） |
| **Wave 4** | `WP-4-Docs` | `paper/main.tex`, `paper/main.pdf`, `REPORT.md` | 同步论文与报告（须明确相对 `openai/math` `F263` 单原子 $Z+C$ 基线的独立增量价值，逐项标明覆盖核电荷集合、反对称多体库仑模型，并严格区分严格束缚态 $E<\Sigma$ 与阈值本征态 $E=\Sigma$），`tectonic -r 3` 零错误编出 `paper/main.pdf` |

---

## 6. 资源并发纪律、零回归守卫、精确审计与隔离回滚

### 6.2 零回归反向核查与 `audit_all_w4.py` 精确类型验收

1. **零回归反向核查与新增 Lean 白名单核查（仓库根目录执行，分两步独立检验）**：
   - **步骤（a）基线只读零修改/零删除/零重命名核查**（退出码必须为 `0` 且输出为空）：
     ```bash
     git diff --no-renames --diff-filter=MDT --exit-code c20d1f75 -- \
       lean-toolchain lakefile.toml lake-manifest.json \
       Conjectures/UniversalIonization/Stage7/scripts/build_real_hamiltonian.py \
       Conjectures/UniversalIonization/Stage7/lean/
     ```
   - **步骤（b）新增 `.lean` 文件白名单核查**（同时覆盖已提交新增与未跟踪 `.lean` 文件）：
     ```bash
     { git diff --no-renames --diff-filter=A --name-only c20d1f75 -- Conjectures/UniversalIonization/Stage7/lean/; \
       git ls-files --others --exclude-standard -- 'Conjectures/UniversalIonization/Stage7/lean/*.lean' 'Conjectures/UniversalIonization/Stage7/lean/**/*.lean'; } | sort -u
     ```
     所列路径必须**严格全部**位于 `lean/W4Ionization/Unconditional/` 下（以及若 `WP-4D-Lean` 验收合入后的 `lean/W4Ionization/Universal/CertS4xx*.lean` 与 `HPSAlgebraS4xx.lean`）；而 `scripts/build_unconditional.py`、`scripts/audit_all_w4.py`、`audit_w4_full.log`、`probes/stage4_*`、`STAGE4_DESIGN.md`、`paper/main.{tex,pdf}`、`REPORT.md` 属非 `.lean` 工程/文档交付物，不与上述 Lean 白名单冲突。
2. **`scripts/build_unconditional.py` 编译规范**：
   - 扫描 `lean/W4Ionization/Unconditional/**/*.lean`，静态检查禁用词 `sorry|admit|axiom|native_decide|ofReduceBool`；
   - 解析本地 `W4Ionization.*` 依赖并拓扑排序（显式允许跨目录导入已编译的 `RealHamiltonian`、`HeliumDianion`、`LithiumDianion`、`SecondPeriod`、`Universal` 模块）；
   - 以单一 `LEAN_PATH=<track>/.build` 经 `scripts/build_queue.sh lake env lean -DwarningAsError=true --root=<track>/lean -o <track>/.build/...` 增量产出 `.olean`；在 Wave 3 / `WP-4D-Lean` 隔离 worktree 中，由 `build_unconditional.py`（提供显式 `--seed-build <parent_build>` 选项）先将主工作区已编译基线 `.olean` 按文件复制入单一本地 `<worktree_track>/.build/W4Ionization/`（规避 Lean 4.34.1 `SearchPath.findWithExt` 不跨同名顶层包回退的问题，并保持本地文件与 `mtime` 满足 `audit_all_w4.py` 核查），再仅增量编译本工作区新增模块。
3. **`scripts/audit_all_w4.py` 原子更新与显式类型断言（Wave 2 检查点即同步更新，Wave 4 按可选合入项复核/追更）**：
   - **精确模块计数表**：
     - 基线（Stage 3）：`240` 源码 / `237` 主 `.olean`；
     - **Wave 2 检查点**（Track 4A + 4B-1 完工，+14 模块）：立即同步更新 `audit_all_w4.py` 至 **`254` 源码 / `251` 主 `.olean`**、`HEADLINES` 与下述 2 条 `example` 类型断言，完成首次全库公理审计与 Wave 2 签收；
     - 若 Wave 3 验收合入（+4 模块）：追更至 **`258` 源码 / `255` 主 `.olean`** 并补齐对应 `HEADLINES` 与 `example`；
     - 若 `WP-4D-Lean` 验收合入（设新增 $k$ 个 `Universal/CertS4xx*` 与 `HPSAlgebraS4xx` 文件）：上述两项各加 $k$ 并补齐对应 `HEADLINES` 与 `example`。
   - **Track 与 `HEADLINES` 自动对齐**：`audit_all_w4.py:146-148, 166-168` 按目录名提取 track 名并拼接 `W4Ionization.<Track>.<Theorem>`。因所有新模块位于 `Unconditional/` 且处于 `namespace W4Ionization.Unconditional`，在 Wave 2 检查点即将 `inventory()` 计数更新与 `HEADLINES` 中的 `"Unconditional.RealHe4Main": ["real_he_ionization_bound_le_three"]`、`"Unconditional.RealLiGe6Main": ["real_li_ionization_bound_le_five"]` **原子同步更新**（Wave 4 如有可选合入项再同步追更）。
   - **显式 Statement 类型断言（效仿 `scripts/build_real_hamiltonian.py:133-141`）**：在 `audit_all_w4.py` 的 `PROBE` 中加入显式 Lean `example` 精确类型核验，杜绝任何隐藏抽象结构参数或弱化命题：
     ```lean
     example : ∀ N : ℕ, 4 ≤ N →
         W4Ionization.RealHamiltonian.E 2 N = W4Ionization.RealHamiltonian.E 2 (N - 1) ∧
         ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 2 N :=
       W4Ionization.Unconditional.real_he_ionization_bound_le_three

     example : ∀ N : ℕ, 6 ≤ N →
         W4Ionization.RealHamiltonian.E 3 N = W4Ionization.RealHamiltonian.E 3 (N - 1) ∧
         ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 3 N :=
       W4Ionization.Unconditional.real_li_ionization_bound_le_five
     ```
     （若 Wave 3 或 `WP-4D-Lean` 合入，按同样格式补齐对应主定理的显式 `example` 类型断言。）
   - 全量运行 `python3 -B scripts/audit_all_w4.py` 刷新 `audit_w4_full.log`，要求 `forbidden_tokens=0`、`nonstandard=0`、`source_skews=0`、`dep_skews=0`。
