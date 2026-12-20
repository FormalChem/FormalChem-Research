# W4-2 Stage 6 架构与实现设计方案（v4 定稿｜锁定基线 `ce5482dc`）

> **定位与范围**：基于 Stage 5 双路一次签收基线 **`ce5482dc`**（Lean `4.34.1` + Mathlib `d13f23b7`；`308` 源码 / `305` 编译主 `.olean`；`32,205` 唯一声明 / `4,455` 唯一公开定理；`30` 主定理 / `13` 条显式 `example` 断言；全库零外部检查器依赖），本设计锁定 Stage 6 三条主线：**Track 6A**（最高优先级必达：消除 `LithiumSpectralModel`，在连续三维反对称库仑算子 `RealHamiltonian.H 3 N` 上 **100% 纯内核无条件证出 $\mathrm{Li}^{2-}$ 禁行定理 $N_c(3) \le 4$**）、**Track 6B**（在 `RealHamiltonian.H 2 2` 上 **100% 无条件证出中性氦 22 项多指数 Hylleraas Temple 双侧界 `E 2 2 ≥ -1451869/500000`［彻底消除外部 Bazley–Fox］、基态单重性与距离 `≤ 3/500`、无条件基态矩/投影矩/奇宇称极化率，以及受限径向与角向连续强制性**，并附 1 个条件型 Stage 7 桥接接口 `RealHe3WeightedBridge`）与 **Track 6C**（收获无条件 $O(Z^{7/3})$ 全体原子稳定性下界 `real_atomic_stability_Z73`，并归档 `Probe-6C1` $\mathrm{Be}^{2-}$ 11.5 倍缺口压缩至 `0.130 Ha` 与 `Recon-6C2` 多尺度 52 模块 `DEFER` 结论），同时在 Wave 4 文档更新中一次清零 Stage 5 R1 留下的全部 7 项非阻断 P2。
>
> **v3 修订记录（关闭 Design Review B R2 全部 1 P0 / 2 P1 与 Design Review A 全部 7 P1 / 6 P2）**：
> - **P0-2 & P2-2**：更正截断外区矩 `cut_exterior_moment` / `cut_exterior_moment_second` 方向为**上界** $\langle M_j\rangle_{u_k} \le \frac{\lambda_j}{2D_j}\operatorname{tailMass}(F,k)$，显式保留 `removalConstant (5/2) 5`，给出精确最终截断不等式 $\frac{191}{20000}\|u_k\|^2 \le \bigl(\mathrm{removalConstant}(\tfrac{5}{2},5) + \frac{19844120955}{44878228816}\bigr)\operatorname{tailMass}(F,k)$；
> - **P1-2（B & A）**：彻底废除三角不等式草图，给出 `outer_coulomb_dvalues_bound` 的两步纯初等无 PDE 证明（球面 $\sum|y_i-y_j|^2 \le r^2 R^2$ + 立方不等式 $2a^{-1}+a^2/b^3 \ge 3/b$ 导出 `dValues`；实心球均值柱坐标公式 + 极小集最大范数点逐坐标归至 $\{|x|=R\}\cup\{|x|=L\}$ 并令 $L\to\infty$）；
> - **P1-1（A）/ P1-5a（B）**：将两处 `OAI.CoulombAtom.spaceBasis` 修正为代码库真实符号 `OAI.CoulombAtom.spaceDirections`（`Forms.lean:224`）；
> - **P1-3 & P2-3（A & B）**：归档并写入实测纯 `Init` 原型主记录 [proto_cert_bench.json](probes/stage6_li5_uncond_probe/proto_cert_bench.json)（**27** 径向密度、**12,468** 压缩项［`27.35×`］、1536-bit 打包、158 行、**17.46 s** 墙钟 / **17.78 s** CPU、Lean `RssAnon = 1,521,960 KiB`［`1.45 GiB`］ / `VmHWM = 1,965,332 KiB`［`1.87 GiB`］、公理 `[propext]`、`exact_match_replay = true`）；
> - **v4 终审定稿补齐（关闭 Review B R3 1 P1 + 1 P2 与 Review A R2 1 P1 + 2 P2）**：在 `outer_coulomb_dvalues_bound` 中显式在穿孔紧环域 $K_\delta = K \setminus \bigcup_j B(y_j,\delta)$ 上极小化以规避 Lean `1/0 = 0`；将 `IsHeGroundSpatialSinglet` / `heOddPolarizability` 中的 `Spins 2` 修正为 `Fin 2` 字面量（`0`/`1`）；同步 4 处原型主记录数值；将 `radial_kernel_eq_cert` 对齐至 `RealLiAnionCert.{kernel,scale}` 33 槽码表；写明 `WP-6B2a` 可直接复用基线 `RealHeTrial.real_he_chandrasekhar_upper`（`E 2 2 ≤ -143/50 < -5/2`），真正零依赖 `WP-6B1c`。
> - **P1-4（A）**：补齐 `RealLiAnionCert.liCert`、`RealLiAnionIntegrals` 径向核归约（`RealRadialIntegrals.integral_triangular`）与单电子 $H^1$ 弱导数精确签名；
> - **P1-5 & P2-6（A）**：完整写出 `real_he3_constrained_radial_weight` 的 SymPy 验证纯解析平方配方恒等式（含 $(m w^2 - F)' = m' w^2 \implies 0 \le J \le m$ 与 $b = a_0/2 \in [1, 15/14]$），补齐 `secondMinRadius`、`li5RadialFormComplex` 与 `RadialTestComplex` 字段说明；
> - **P1-6（A）& P1-5b（B）**：在 `RealHeGroundSymmetry` 中锁定零 Perron–Frobenius 的 15 行纯线性代数证明（由 `RealHeBareSeparator` 的秩一投影 $H_{2,2} \ge -\frac{5}{2} - \frac{3}{2}P_{1s^2,\mathrm{singlet}}$ 直接推出三重态能隙 $\ge -5/2$ → 基态必为纯自旋单重态且由简单性取实值），并将弱本征方程与正交补能隙经对称/反对称分解无损推广至**完整空间 $H^1(\mathbb{R}^6)$ 形式域**（合法支持单坐标乘子 $g(x)\phi(x,y)$）；
> - **P1-7（A）**：补全 `IsHeGroundSpatialSinglet` 及 5 个矩量/极化率谓词的精确 Lean `def` 块；
> - **P2-1 / P2-4 / P2-5（A）**：将条件型 `RealHe3WeightedBridge.lean` 拆为独立 Wave 1 包 `WP-6B3b` 并明确标注为 Stage 7 条件接口（不计入无条件头条）；在 `RealLi5WeightedRemoval` 中补齐 $5! = 120$ 排序扇区置换反对称归约步骤。

---

## 1. 硬性边界与零回归基线锁

1. **基线只读锁（`ce5482dc`）**：
   - 既有全部 **`308`** 个 `.lean` 文件、`scripts/build_real_hamiltonian.py`、`lean-toolchain`、`lakefile.toml`、`lake-manifest.json` 严格 **100% 只读**（0 修改、0 删除、0 重命名）。
   - Stage 6 全部新增 Lean 模块**一律位于** `Conjectures/UniversalIonization/Stage7/lean/W4Ionization/Unconditional/` 下。
   - **构建脚本一次性白名单（关闭 P0-4）**：仅允许在 `Conjectures/UniversalIonization/Stage7/scripts/build_unconditional.py` 的 `ALLOWED` 集合中新增 `"HeliumSharp"`（已于 Wave 1 启动前完成，使 `RealHeConstrainedRadial` 可合法导入既有已编译的 `W4Ionization.HeliumSharp.{He3Weight,He3Moments}`，零改动任何冻结 `.lean` 文件）。
2. **公理与零禁用词红线**：
   - 全部新增定理传递公理严格 $\subseteq [\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}]$；
   - 零 `sorry`、零 `admit`、零 `axiom`、零 `native_decide`、零 `ofReduceBool`、零 `unsafe`、零 `opaque`、零 `partial`；全量 `-DwarningAsError=true` 零告警。
3. **算力与内存配额**：
   - 单进程私有匿名内存 **`RssAnon < 4 GiB`**，峰值常驻内存 **`VmHWM < 11 GiB`**（含共享只读 `Mathlib.olean` ~`6.2 GiB`）；
   - 并行开发波次期间**严禁运行无参 `build_unconditional.py`**，必须显式传入本工作包模块名；Wave 0.5 纯 `Init` 归约实测原型已完成并归档（`proto_cert_bench.json`：1536-bit / 158 行 / 墙钟 `17.46 s` / Lean `RssAnon = 1.45 GiB` / `VmHWM = 1.87 GiB`），全部 8 路 Wave 1 包通过 `build_queue.sh`（8 槽）自动排队。

---

## 2. 必达旗舰主线 Track 6A：$\mathrm{Li}^{2-}$ 禁行 $N_c(3) \le 4$ 100% 纯内核无条件化

### 2.1 目标无条件主定理签名（零 `LithiumSpectralModel`、零 `hTree`）

- 在 `lean/W4Ionization/Unconditional/RealLiAnionTrial.lean` 中定义并导出（`verify_axioms.sh` 精确归属该模块，关闭 P2-2）：
  ```lean
  theorem W4Ionization.Unconditional.real_li_anion_upper :
      W4Ionization.RealHamiltonian.E 3 4 ≤ -(374851 / 50000 : ℝ)
  ```
- 在 `lean/W4Ionization/Unconditional/RealLi5Main.lean` 中导入 `RealLiAnionTrial` 与 `RealLi5WeightedRemoval` 并导出：
  ```lean
  theorem W4Ionization.Unconditional.real_li_ionization_bound_le_four :
      ∀ N : ℕ, 5 ≤ N →
        W4Ionization.RealHamiltonian.E 3 N = W4Ionization.RealHamiltonian.E 3 (N - 1) ∧
        ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 3 N
  ```

**直接证明策略（区别于完整实例化旧 `LithiumSpectralModel`）**：
- 对 $N \ge 6$，直接复用 Stage 4 已证毕的无条件定理 `W4Ionization.Unconditional.real_li_ionization_bound_le_five`（`RealLiGe6Main.lean`）；
- 对 $N = 5$，直接在 `RealHamiltonian.H 3 5` 上证明 `real_li5_not_hasEigen : ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 3 5`，再由 `energy_eq_threshold_of_not_hasEigen (by decide : 1 ≤ 3) (by decide : 2 ≤ 5)` 同步导出 `E 3 5 = E 3 4`。
- **口径诚实声明**：本阶段在 `RealHamiltonian.H 3 N` 上无条件证明了全部 $N \ge 5$ 的严格非束缚与阈值本征态排除（$N_c(3) \le 4$），与完整实例化旧 `LiGe6Model` / `LithiumSpectralModel` 抽象结构体的区别将在论文与报告中如实区分；$N_c(3) = 4$ 下界（$E(3,4) < E(3,3)$）涉及三电子中性锂能量下界 $E(3,3) > -7.49702\ \mathrm{Ha}$，不混入本阶段验收。

### 2.2 四条核心数学接缝的精确规格

#### 接缝 6A-1：纯 STO 角关联电子对乘积 $\mathrm{Li}^-$ 变分上界（`RealLiAnionCert.lean` + `RealLiAnionIntegrals.lean` → `RealLiAnionTrial.lean`）

Wave 0 `Recon-6A`（[results.json](probes/stage6_li5_uncond_probe/results.json)、[replay.py](probes/stage6_li5_uncond_probe/replay.py)）已独立复放并经 Design Review B 二次复算验证，零显式 $r_{12}$ 的纯 STO 四电子试探态 `pair_product_9s7p4d` 精确达到 `-7.497028304319404... Ha < -374851/50000 = -7.49702 Ha`（余量 `8.3043 × 10⁻⁶ Ha`）：

1. **基组、齐次化原点正则性与自旋构造（关闭 P2-1）**：
   - 仅两种指数 $\zeta \in \{1/2, 4\}$，两组对称整数矩阵 $C_\ell, D_\ell$ 共 166 个独立整数系数：
     - $\ell = 0$（9 个）：$\zeta = 1/2$ 幂次 $n \in \{0,1,2,3\}$；$\zeta = 4$ 幂次 $n \in \{0,1,2,3,4\}$；
     - $\ell = 1$（7 个）：$\zeta = 1/2$ 幂次 $n \in \{1,2\}$；$\zeta = 4$ 幂次 $n \in \{1,2,3,4,5\}$；
     - $\ell = 2$（4 个）：$\zeta = 4$ 幂次 $n \in \{2,3,4,5\}$。
   - **齐次化原点正则性**：对 $\ell \in \{0,1,2\}$，利用 $(|x||y|)^\ell P_\ell(\hat{x}\cdot\hat{y}) = Q_\ell(x, y)$（$Q_0 = 1$、$Q_1 = \langle x, y\rangle$、$Q_2 = \frac{3}{2}\langle x, y\rangle^2 - \frac{1}{2}|x|^2|y|^2$），每一基项写为 $Q_\ell(x,y)\,|x|^{n-\ell}|y|^{m-\ell} e^{-\zeta_1|x| - \zeta_2|y|}$（全部满足 $n - \ell \ge 0$、$m - \ell \ge 0$）。在 `RealLiAnionIntegrals.lean` 中公开证明单电子函数 $x \mapsto P(x)|x|^k e^{-\zeta |x|}$（$P$ 为光滑多项式、$k \in \mathbb{N}$、$\zeta > 0$）属于 $H^1(\mathbb{R}^3)$ 且弱导数在 $x \neq 0$ 处等于经典导数（不依赖 `RealSlaterCondon.lean:1351-1371` 的 `private` 引理），**绝不对 $\hat{x}=x/|x|$ 在原点求导**。
   - 对称空间对函数 $C(x,y), D(x,y)$ 构造 $T(0123) = C(01)D(23) + D(01)C(23)$，在两上两下扇区取 $\Psi_{\uparrow\downarrow\uparrow\downarrow} = T(0123) - T(0321)$ 并按电子置换符号延拓至全部 6 个两上两下自旋态（其余取零），精确质量与能量分子共享公因子 **$12(4\pi)^4$**（`exact.py:1-7`，两者相除时精确约去）。
2. **解析积分桥接、27 径向密度压缩与已实测纯 `Init` 整数证书（关闭 P1-3, P1-4, P2-3）**：
   - **压缩收缩与 Wave 0.5 实测基准（[proto_cert_bench.json](probes/stage6_li5_uncond_probe/proto_cert_bench.json)、[proto_cert_gen.py](probes/stage6_li5_uncond_probe/proto_cert_gen.py)）**：
     - 全基组（20 个 STO 基函数，$\zeta \in \{1/2, 4\}$）仅有 **27** 种互异径向密度 $(N, \alpha)$（其中 **26** 种直接密度）、**922** 个互异径向核 $R_L$（按 $L = 0..4$ 为 `351 / 266 / 186 / 91 / 28`），将原始 `341,056` 项 `op` 双线性收缩压缩 **`27.35×`** 至 **`12,468`** 项；
     - Lean `4.34.1` 纯 `Init` 原型（`158` 行，1536-bit 打包位宽）在 `CRNT_BUILD_SLOTS=8 CRNT_LEAN_THREADS=2 CRNT_LAKE_JOBS=1` 下实测：**墙钟 `17.46 s`、CPU `17.78 s`、Lean `RssAnon = 1,521,960 KiB`（`1.45 GiB` << `4 GiB`）、`VmHWM = 1,965,332 KiB`（`1.87 GiB` << `11 GiB`）、公理仅 `[propext]`、`exact_match_replay = true`**！
   - **`RealLiAnionCert.lean`（仅 `import Init`）精确导出签名**（与 `proto_cert_gen.py:165-172` 完全一致）：
     ```lean
     theorem W4Ionization.Unconditional.RealLiAnionCert.liCert :
         validKernels = true ∧ norm X < (1 <<< 48) ∧ norm Y < (1 <<< 48) ∧
         validMoments = true ∧ norm S < (1 <<< 320) ∧ norm H < (1 <<< 320) ∧
         0 < mass ∧ 50000 * numerator ≤ -374851 * mass ∧
         mass = massExact ∧ numerator = numeratorExact ∧
         -374851 * mass - 50000 * numerator = gapExact ∧
         one = oneExact ∧ within = withinExact ∧ between = betweenExact := by
       decide +kernel
     ```
   - **`RealLiAnionIntegrals.lean` 解析桥接精确接口**：
     - 复用 `RealHPSSphere.hpsSphere_projection`、`sphereLaw_legendre_reproducing`（6 组 $P_a P_b$ 展开至 $L = 4$）、`HydrogenAngular.surface` 球面测度对齐（$4\pi$ 归一化）与 **`RealRadialIntegrals.integral_triangular`**（`RealRadialIntegrals.lean:324`）：将每个径向核 $R_L(p, a; q, b) = \int_0^\infty \int_0^\infty r_1^p e^{-a r_1} r_2^q e^{-b r_2} \frac{\min(r_1, r_2)^L}{\max(r_1, r_2)^{L+1}}\,dr_1 dr_2$ 拆为 $\{r_1 \le r_2\}$ 与 $\{r_2 \le r_1\}$ 两个三角域，调用 `integral_triangular` 并与 `RealLiAnionCert` 中纯整数递推核表 `K0..K4`（公共缩放 `scale = lcm(2,9,16,4,11,18,25,32)^37` 与 `D`）逐项相等；
     - 公开导出精确中间引理：
       ```lean
       -- 1. 齐次化单电子 STO 弱导数与 H¹ 成员（供 4 电子乘积构造直接复用）
       theorem sto_poly_radial_sobolev (P : OAI.CoulombAtom.Space → ℝ)
           (hP : ContDiff ℝ ∞ P) (hP_poly : ∃ C d : ℝ, 0 ≤ C ∧ 0 ≤ d ∧
             (∀ x, |P x| ≤ C * (1 + ‖x‖) ^ d) ∧
             (∀ a : Fin 3, ∀ x, |fderiv ℝ P x (OAI.CoulombAtom.spaceDirections a)| ≤ C * (1 + ‖x‖) ^ d))
           (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
           ∃ g : Fin 3 → OAI.CoulombAtom.Space → ℂ,
             Integrable (fun x => ((P x * ‖x‖ ^ k * Real.exp (-ζ * ‖x‖) : ℝ) : ℂ)) ∧
             (∀ a, Integrable (fun x => ‖g a x‖ ^ 2)) ∧
             (∀ a, ∀ᵐ x, g a x = fderiv ℝ (fun y => ((P y * ‖y‖ ^ k * Real.exp (-ζ * ‖y‖) : ℝ) : ℂ)) x
               (OAI.CoulombAtom.spaceDirections a))

       -- 2. 三角核 R_L 与纯整数缩放表精确一致（33 槽码表 u, v ∈ [0, 32]，其中 27 个有效密度码见 proto_cert_gen.py:30,53）
       theorem radial_kernel_eq_cert (L u v : ℕ) (hL : L ≤ 4) (hu : u < 33) (hv : v < 33) :
           radialKernelReal L u v =
             (RealLiAnionCert.kernel L u v : ℝ) / (RealLiAnionCert.scale : ℝ)

       -- 3. 质量与形式能分子与纯整数证书精确桥接（共享公因子 12 * (4 * π)^4）
       theorem li_anion_trial_mass_energy_eq :
           ∃ ψ : OAI.CoulombAtom.FormVector 4,
             OAI.CoulombAtom.SobolevFermion ψ ∧
             OAI.CoulombAtom.formMass ψ =
               12 * (4 * Real.pi) ^ 4 * (RealLiAnionCert.mass : ℝ) / (RealLiAnionCert.D : ℝ) ^ 4 ∧
             OAI.CoulombAtom.formEnergy 3 ψ =
               12 * (4 * Real.pi) ^ 4 * (RealLiAnionCert.numerator : ℝ) / (RealLiAnionCert.D : ℝ) ^ 4
       ```
     - `RealLiAnionTrial.lean` 合并 `li_anion_trial_mass_energy_eq`、`RealLiAnionCert.liCert` 与 `VariationalBridge` 一步导出 **`W4Ionization.Unconditional.real_li_anion_upper`**。

#### 接缝 6A-2：两项有序半径外区局域化能隙（`RealLi5Exterior.lean`，关闭 P0-3 & P1-2）

对照 `LithiumDianion/Li5Parameters.lean` 与 `probes/stage6_li5_uncond_probe/results.json:2133-2190` 精确重放值（缓冲 $\varepsilon = 10^{-8}$）：
$$\beta = \frac{5}{2},\quad \theta = \frac{1}{2},\quad B = \Bigl(\frac{23}{20},\ 2\Bigr),\quad D = \Bigl(\frac{22189}{6250},\ \frac{126409}{200000}\Bigr),\quad U = -\frac{374851}{50000} = -7.49702.$$
- 精确目标值：
  - **第 1 外区（$j = 1, b_0 = 23/20$）**：$U + D_0 = -\frac{374851}{50000} + \frac{22189}{6250} = -\frac{197339}{50000} = -3.94678\ \mathrm{Ha}$；
  - **第 2 外区（$j = 2, b_1 = 2$）**：$U + D_1 = -\frac{374851}{50000} + \frac{126409}{200000} = -\frac{1372995}{200000} = -6.864975\ \mathrm{Ha}$。

1. **前置引理 1：外电子通用库仑排斥归约 `outer_coulomb_dvalues_bound`（关闭 B & A P1-2，零 PDE 理论的纯初等两步证明）**：
   - 定义精确有理常数表（逐项满足 $d_m^2 \le \binom{m}{2}^2 (m-1)/(2m)$，`norm_num` 一步检验）：
     ```lean
     def dValues : ℕ → ℚ
       | 0 => 0 | 1 => 0 | 2 => 1 / 2
       | 3 => 173205 / 100000 | 4 => 3674234 / 1000000 | 5 => 6324555 / 1000000 | _ => 0

     theorem outer_coulomb_dvalues_bound {m : ℕ} (hm : m ≤ 5) {R q : ℝ} (hR : 0 < R)
         (x : Fin m → OAI.CoulombAtom.Space) (hinj : Function.Injective x)
         (houter : ∀ i, R ≤ ‖x i‖) :
         -(Finset.sup' (Finset.range (m + 1)) ⟨0, by simp⟩
             (fun i => q * (i : ℝ) - (dValues i : ℝ))) / R ≤
           ∑ i : Fin m, -(q / ‖x i‖) +
             ∑ i : Fin m, ∑ j : Fin m, if i < j then 1 / ‖x i - x j‖ else 0
     ```
   - **纯初等两步证明链（完全取代不足的 `1/(2r_j)` 三角界）**：
     - **步骤 (a) 球面库仑排斥下界（15 行纯代数）**：设 $r \ge 2$ 个互异点 $y_1,\dots,y_r \in \mathbb{R}^3$ 满足 $|y_i| = R > 0$，记 $M = \binom{r}{2}$、$s_{ij} = |y_i - y_j| > 0$。由 $\sum_{i<j}|y_i - y_j|^2 = r\sum_i|y_i|^2 - \|\sum_i y_i\|^2 \le r^2 R^2$，对每对 $(i,j)$ 取 $b := R\sqrt{\frac{2r}{r-1}}$ 并应用初等立方不等式 $(a - b)^2(a + 2b) \ge 0 \implies 2 a^{-1} + a^2/b^3 \ge 3/b$，求和得 $2\sum_{i<j} s_{ij}^{-1} + \frac{r^2 R^2}{b^3} \ge \frac{3M}{b}$，因 $r^2 R^2 = M b^2$ 即得 $\sum_{i<j} \frac{1}{|y_i - y_j|} \ge \frac{M}{R}\sqrt{\frac{r-1}{2r}} \ge \frac{d_r}{R}$；
     - **步骤 (b) 实心球平均逐坐标归约至 $\{|x| = R\} \cup \{|x| = L\}$ 并令 $L \to \infty$（约 80 行初等积分，零 PDE 依赖；显式穿孔紧集规避 Lean `1/0 = 0`）**：固定其余 $m-1$ 个互异点 $y_j$ 与任意 $L > \max_i |x_i|$，记当前坐标为 $x_0 \in K \setminus \{y_j\}$（$K = \{R \le |x| \le L\}$），函数 $h(x) := -q/|x| + \sum_j 1/|x - y_j|$。因在 $x \to y_j$（$x \ne y_j$）时 $h(x) \to +\infty$，选取充分小 $\delta > 0$（且 $\delta < \min_j |x_0 - y_j|$）使对一切满足 $x \in K \setminus \{y_j\}$ 且存在 $j$ 令 $|x - y_j| < \delta$ 的点均有 $h(x) > h(x_0) + 1$。在非空紧穿孔集 $K_\delta := K \setminus \bigcup_j B(y_j, \delta)$（$x_0 \in K_\delta$）上 $h$ 连续，故存在非空紧极小集 $S_{\min} := \arg\min_{x \in K_\delta} h(x)$，其不仅满足 $S_{\min} \cap \{y_j\} = \emptyset$（且自动严格远离 $\partial B(y_j, \delta)$），而且对全部 $x \in K \setminus \{y_j\}$ 满足 $h(x_*) \le h(x)$（彻底规避 Lean 实数 `1/0 = 0` 的碰撞点陷阱！）。取 $x_* \in S_{\min}$ 使 $|x_*|$ 最大。若 $R < |x_*| < L$，令 $\rho := \frac{1}{2}\min(|x_*|-R, L-|x_*|, \min_j |x_* - y_j| - \delta) > 0$；对任意 $c > \rho$，柱坐标初等积分 $\int_{B(0,\rho)} \frac{dx}{|x - c e_3|} = 2\pi\int_{-\rho}^\rho (\sqrt{\rho^2+c^2-2cz} - (c-z))\,dz = \frac{4\pi\rho^3}{3c} = |B(0,\rho)|/c$ 结合 `LinearIsometryEquiv.measurePreserving` 给出 $\frac{1}{|B(x_*,\rho)|}\int_{B(x_*,\rho)} h = h(x_*)$，迫使 $h \equiv h(x_*)$ 在 $\overline{B(x_*,\rho)} \subset K_\delta$ 上成立，在 $x_* + \frac{\rho}{2}\frac{x_*}{|x_*|} \in S_{\min}$ 处与 $|x_*|$ 最大性矛盾！故必有 $|x_*| \in \{R, L\}$。对 $m$ 个坐标逐一归约保持单射性，得 $x'$ 满足 $|x'_i| \in \{R, L\}$ 且能量不增；舍去涉及 $|x'_j| = L$ 粒子的非负排斥项，对 $|x'_i| = R$ 的 $r$ 个粒子用步骤 (a)，得下界 $-\frac{\max_{0\le i\le m}(qi - d_i)}{R} - \frac{m\max(q, 0)}{L}$，令 $L \to \infty$ 即证毕！
2. **第 1 外区（$r_{(1)}(x) := \min_i |x_i| > 23/20$，零 IMS 误差）**：
   - 取 $R = \frac{23}{20} - 10^{-8}$、$\lambda = \frac{3051831}{5000000}$、$\sigma = \frac{17019211}{10000000}$、向量场 $F(x) = \bigl(\lambda + \frac{1}{r} - \frac{1}{r-R}\bigr)\hat{x}$；
   - 结合 `outer_coulomb_dvalues_bound`，精确缓冲代价为 $\frac{1512932275191596217081}{383333330000000000000} \approx 3.946779882645728 < 3.94678 = -(U + D_0)$，严格正余量 **`44985803782919 / 383333330000000000000 ≈ 1.1735427 × 10⁻⁷ Ha`**！
   - 导出形式能下界 **`real_li5_exterior_gap_one`**，并与既有 `RealExteriorIMS.cut_exterior_moment`（`RealExteriorIMS.lean:338`）联用直接给出截断态上 $M_0$ 矩通道的**期望上界** $\langle M_0\rangle_{u_k} \le \frac{\lambda_0}{2 D_0}\operatorname{tailMass}(F, k)$。
3. **第 2 外区（$r_{(2)}(x) > 2$，双扇区平滑 IMS，分量局部下界再求和恢复对称性，关闭 P1-2b & P2-6）**：
   - 精确定义对称、Lipschitz 常数 1 的二阶序统计半径：
     ```lean
     def secondMinRadius (x : OAI.CoulombAtom.Configuration 5) : ℝ :=
       ‖x (Tuple.sort (fun i : Fin 5 => ‖x i‖) ⟨1, by decide⟩)‖
     ```
     严格证明其置换不变性、1-Lipschitz 连续性，以及在 $\{r_{(2)}(x) > b\}$ 上至多 1 个电子满足 $|x_i| \le b$；
   - 在区带 $(a, b)$（$a = \frac{2918153}{5000000}$、$b = 2$、双端缓冲 $\varepsilon = 10^{-8}$）构造单粒子光滑分区 $\chi_{\mathrm{in}}(r)^2 + \chi_{\mathrm{out}}(r)^2 = 1$ 及 6 个非置换对称的局域化分量 $\Phi_\emptyset(x) = \prod_{j} \chi_{\mathrm{out}}(|x_j|)$ 与 $\Phi_{\{i\}}(x) = \chi_{\mathrm{in}}(|x_i|)\prod_{j\neq i}\chi_{\mathrm{out}}(|x_j|)$（$i \in \mathrm{Fin}\,5$）；
   - **严禁将单个非对称 $\Phi_{\{i\}}$ 传入 `FermionLipschitzMultiplier`**：直接在一般形式域向量（`FormVector 5` / `WeakDerivative`）上对 $\Phi_S \cdot u$ 逐分量应用点态 IMS 梯度恒等式 $\sum_{|S|\le 1} |\nabla(\Phi_S u)|^2 = |\nabla u|^2 + \bigl(\sum_{|S|\le 1}|\nabla \Phi_S|^2\bigr)|u|^2$（在 $\{r_{(2)} > b\}$ 上对任意点至多一个坐标落入 $(a,b)$，故总梯度误差严格 $\le \frac{(355/113)^2}{8(b - a - 2\varepsilon)^2} = \frac{39382812500000000000}{64039798137154078009} \approx 0.614974026239961\ \mathrm{Ha}$），再对各分量分别证局部形式能下界并求和恢复整体置换对称界：
     - **$k = 0$（$\Phi_\emptyset u$，全 5 电子 $|x_j| > a - \varepsilon$）**：$R = a - \varepsilon$、$\lambda = \frac{249547}{250000}$、$\sigma = \frac{15825731}{10000000}$，精确缓冲代价 $\frac{91191924528056446711}{14590764750000000000} \approx 6.249975658613538\ \mathrm{Ha}$；
     - **$k = 1$（$\Phi_{\{i\}} u$，电子 $i$ 在 $|x_i| \le b$ 由 `RealHydrogenGap.hydrogen_projected_gap_scaled` 取 `M = 0` 得 $-9/2$，其余 4 电子 $|x_j| > b - \varepsilon$ 借 $\frac{1}{|x_j - x_i|} \ge \frac{R}{R+b}\frac{1}{|x_j|}$ 屏蔽并取 $R = b - \varepsilon, \lambda = 1/2, \sigma = 2$）**：精确缓冲代价 $\frac{499999996850000005}{79999999400000001} \approx 6.250000007500000\ \mathrm{Ha}$；
   - 合并两扇区最大代价 + IMS 代价 $\approx 6.2500000075 + 0.61497402624 = 6.86497403374 < 6.864975 = -(U + D_1)$，严格正缓冲余量 **`1752328421278586317788066570490207 / 1813516393822459264590212860797903720000 ≈ 9.6626004 × 10⁻⁷ Ha`**！
   - 导出 **`real_li5_exterior_gap_two`** 以及第二序统计量版本 **`cut_exterior_moment_second`**（与 `RealExteriorIMS.cut_exterior_moment` 方向完全一致，给出截断态上 $M_1$ 矩通道的**期望上界** $\langle M_1\rangle_{u_k} \le \frac{\lambda_1}{2 D_1}\,\operatorname{tailMass}(F, k)$，关闭 P0-2！）。

#### 接缝 6A-3：分段线性屏蔽势 Riccati Sturm–Liouville 负指数界（`RealLi5Riccati.lean`，关闭 P0-1 & P2-6）

对照 `LithiumDianion/Li5Riccati.lean:90-112` 与 `Unconditional/RealRadialIndex.lean:30-45`（`RadialTestComplex` 为既有结构，含 `u 0 = 0` 与光滑紧支撑字段）：
1. 在 `RealLi5Riccati.lean` 中，对任意实有效角动量 `ell : ℝ`（`0 ≤ ell`，涵盖整数 `0` 与分数 `61803/100000`）与参数 `tau : ℝ`，精确定义加权径向二次型（记 $a(r) := \frac{5}{2} + r^2$，$S(r) := \mathrm{li5Screen}(r)$）：
   ```lean
   def li5RadialPotential (ell tau r : ℝ) : ℝ :=
     ell * (ell + 1) / (2 * r ^ 2) - 15 / (2 * r * (5 / 2 + r ^ 2)) +
       (W4Ionization.LithiumDianion.li5Screen r - tau) / (5 / 2 + r ^ 2) -
       r ^ 2 / (2 * (5 / 2 + r ^ 2) ^ 2)

   def li5RadialFormComplex (ell tau : ℝ) (u : W4Ionization.Unconditional.RadialTestComplex) : ℝ :=
     ∫ r in Set.Ioi (0 : ℝ),
       ((1 / 2 : ℝ) * ‖deriv u.val r‖ ^ 2 + li5RadialPotential ell tau r * ‖u.val r‖ ^ 2)
   ```
   - **逐项一致性验证**：将括弧中势能（不含离心项）乘以 $2 r a(r)^2$ 精确等于 $-15 a(r) + 2 r a(r)(S(r) - \tau) - r^3$，与 `Li5Riccati.lean:101` 的 `potential` 逐项恒等！核吸引项为 **`-15 / (2 r a(r))`**（$-a(r)\frac{3}{r} = -\frac{15}{2r} - 3r$，$-3r$ 归入 `li5ZeroBarta`，经 $u = \sqrt{a}\,v$ 得 $-\frac{15}{2 r a(r)}$ 与动能交换项 $-\frac{r^2}{2 a(r)^2}$）。
2. 复用 `RealRadialIndex.negIndexComplex`（零改动既有 `RealRadialIndex.lean`）与 `RealRiccatiBridge.lean` 的零点/节点极限/分段 Riccati 配方（支持 `bends`、`cuts` 与任意 `0 ≤ ell`），导出：
   ```lean
   theorem li5_riccati_negIndex_le (cert : LithiumDianion.RiccatiCert)
       (hc : LithiumDianion.RiccatiCertValid cert) :
       negIndexComplex (li5RadialFormComplex (cert.ell : ℝ) (cert.tau : ℝ)) ≤ (cert.cuts.length : ENat)
   ```
   一步得四份负指数界：`li5S0`（`0, -271/20 ≤ 0`）、`li5S1`（`0, -5053/500 ≤ 1`）、`li5S2`（`0, -173/20 ≤ 2`）、`li5P0`（`61803/100000, -9921/1000 ≤ 0`）。

#### 接缝 6A-4：五电子 $\theta = 1/2$ 角向纤维加权移除与无条件终极汇编（`RealLi5WeightedRemoval.lean` → `RealLi5Main.lean`，关闭 P0-2, P1-1, P2-2, P2-5）

1. **精确总权、双矩上界方向与最终截断不等式（关闭 P0-2 & P2-2）**：
   - 以 Stage 4 既有的 `RealWeightedRemoval.lean:136, 691, 740`（`screened_weighted_removal`）为直接起点：五电子总权严格为 $W(X) := \frac{5}{2} + \sum_{i=1}^5 |x_i|^2$。对归一化阈值本征态 `F : fermionGraph 5`（$e \le E(3,4) \le U = -374851/50000$）与截断态 $u_k = \mathrm{cutState}\ F\ k$，`screened_weighted_removal` 给出：
     $$\mathrm{qBetaScreenedSum}(u_k) + \langle\mathrm{screenedPotential}\rangle_{u_k} - \frac{5}{2} U \|u_k\|^2 \le \mathrm{removalConstant}\Bigl(\frac{5}{2}, 5\Bigr)\,\operatorname{tailMass}(F, k).$$
   - 两个外区矩通道（对齐 `LithiumDianion/Li5Tail.lean:16-26` 的 `li5ZeroBarta`）精确定义为：
     $$M_j(X) := \lambda_j \left[(r_{(j+1)}(X) - B_j)_+^2 - \frac{\mathbf{1}_{r_{(j+1)}(X) \ge B_j}}{2 D_j}\right],\qquad \lambda = \Bigl(\frac{2407}{10000},\ \frac{5161}{10000}\Bigr).$$
   - 由 `RealExteriorIMS.cut_exterior_moment`（$j=0$）与 `RealLi5Exterior.cut_exterior_moment_second`（$j=1$）得两个**期望上界**：
     $$\langle M_j\rangle_{u_k} \le \frac{\lambda_j}{2 D_j}\,\operatorname{tailMass}(F, k) \qquad (j = 0, 1),$$
     矩通道总系数严格为 $\sum_{j=0}^1 \frac{\lambda_j}{2 D_j} = \frac{19844120955}{44878228816}$。
   - **将 $\langle M_0 + M_1\rangle_{u_k}$ 叠加至 `screened_weighted_removal` 两端**：左端中 $\mathrm{screenedPotential}(X) + M_0(X) + M_1(X)$ 在按半径排序的坐标下精确等于 `li5ZeroBarta (x ∘ Tuple.sort (‖x ·‖))`（且 $S(|x_i|) = \mathrm{li5Screen}(|x_i|)$ 在径向通道取正、在 `li5ZeroBarta` 取负精确抵消）；右端保留 `removalConstant (5/2) 5`，最终合并截断不等式严格为：
     $$\frac{191}{20000}\|u_k\|^2 \le \left(\mathrm{removalConstant}\Bigl(\frac{5}{2}, 5\Bigr) + \frac{19844120955}{44878228816}\right)\operatorname{tailMass}(F, k).$$
2. **$5! = 120$ 排序扇区归约、Barta 逐电子 $c_i$ 纤维恒等式与多能级 Pauli 占据（关闭 P1-1 & P2-5）**：
   - **排序扇区置换归约（关闭 P2-5）**：由于 `li5_geometry_pure_kernel` 要求 `Monotone r` 且 `li5ZeroBarta` 使用前两小半径 `x 0, x 1`（非置换对称），将全空间 $\mathbb{R}^{15}$ 几乎处处分解为 $5! = 120$ 个互不相交的严格排序扇区 $\Omega_\sigma = \{X : \|x_{\sigma(0)}\| < \cdots < \|x_{\sigma(4)}\|\}$（碰撞及等半径超平面勒贝格测度为 0）。对任意 $\sigma \in S_5$，令 $y = x \circ \sigma$ 映射至标准排序扇区 $\Omega_{\mathrm{id}} = \{r_0 < r_1 < r_2 < r_3 < r_4\}$；因总角动能权重 $\sum_i \frac{a_i}{4 r_i^2} |\nabla_{\mathbb{S}^2, i} u|^2$ 与排序后势能 `li5ZeroBarta (x ∘ Tuple.sort (‖x ·‖))` 均在坐标置换下精确对齐，在每个固定有序半径纤维 $r_0 \le r_1 \le r_2 \le r_3 \le r_4$ 上（先对 $(\mathbb{S}^2)^5$ 积分再对径向积分，完全无需 $f(r)$ 关于 $r$ 的可测性！）调用 **`W4Ionization.Unconditional.li5_geometry_pure_kernel`**，取得 `f : BartaField`（满足 $0 \le c_i \le \frac{a_i}{4 r_i^2}$ 与 `77/2 ≤ li5ZeroBarta y + angularBarta f n`）并在 $(\mathbb{S}^2)^5$ 上用 $\phi_f(n) = \exp\bigl(-\sum_{i<j} K_{ij} n_i \cdot n_j\bigr)$ 完成角向 Barta 配方：
     $$\sum_{i=1}^5 \frac{a_i}{4 r_i^2} \int_{(\mathbb{S}^2)^5} |\nabla_{\mathbb{S}^2,i} v|^2 + \int_{(\mathbb{S}^2)^5} \mathrm{li5ZeroBarta}(y)\,|v|^2 \ge \frac{77}{2}\int_{(\mathbb{S}^2)^5} |v|^2,$$
     在每个扇区 $\Omega_\sigma$ 积分后对全部 $120$ 个互不相交扇区直接求和即精确恢复全空间 $\mathbb{R}^{15}$ 积分下界 $\frac{77}{2}\|u_k\|^2$（不漏、不重任何 $5!$ 因子！）。
   - **径向 + $(1-\theta) = 1/2$ 角向通道与多能级 Pauli 占据**：复用 **`RealAngularP1.lean:1594-1602, 1750-1760`** 的 `finite_occupation` 与 `projected_occupation`（经 `RealMollifier` 光滑紧支撑逼近），结合 `RealLi5Riccati.li5_riccati_negIndex_le`（$s$-通道三能级 `s0, s1, s2` 与所有 $\ell_{\mathrm{sp}} \ge 1$ 高角通道统一由 $(1-1/2)\cdot 2 = 1 > (61803/100000)\cdot(161803/100000)$ 经 `li5P0` 支配），得 5 电子双自旋占据下界 `2*s0 + 2*s1 + min s2 p = -57233/1000`。
   - 令截断索引 $k \to \infty$（`tailMass_tendsto_zero` + `cutState_mass_tendsto`），左端 $\frac{191}{20000}\|u_k\|^2 \to \frac{191}{20000} > 0$ 而右端 $\to 0$，直接导出矛盾；在 `RealLi5Main.lean` 合并 `real_li_ionization_bound_le_five` 导出 **`real_li_ionization_bound_le_four`**！

---

## 3. 必达旗舰主线 Track 6B：无条件中性氦 22 项 Hylleraas Temple 双侧界与 $\mathrm{He}^-$ 连续桥接基石

依据 Wave 0 `Recon-6B`，Stage 6 交付 3 组 **100% 无条件**真实算子成果（共 15 个无条件模块）外加 1 个**条件型 Stage 7 桥接接口**（`RealHe3WeightedBridge.lean`，独立拆为 Wave 1 `WP-6B3b`，不计入无条件头条；合计 16 个新增 `Unconditional/` 模块，约 8,800–15,050 行），将强分隔符 `-35/16` 与全三体连续逆二次型强制性留作 Stage 7 独立主线。

### 3.1 目标无条件主定理精确签名（全无省略号，关闭 P1-5）

1. **Track 6B-1（彻底消除外部 Bazley–Fox 中性氦下界，`RealHeTempleMain.lean`）**：
   ```lean
   theorem W4Ionization.Unconditional.real_he_temple_lower :
       -(1451869 / 500000 : ℝ) ≤ W4Ionization.RealHamiltonian.E 2 2

   theorem W4Ionization.Unconditional.real_he_22_upper :
       W4Ionization.RealHamiltonian.E 2 2 ≤ -(2903723928250691 / 1000000000000000 : ℝ)

   theorem W4Ionization.Unconditional.real_he_ground_simple_and_close :
       ∃ Φ : OAI.CoulombAtom.fermionGraph 2,
         ‖OAI.CoulombAtom.fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧
         W4Ionization.Unconditional.WeakEigen 2 (W4Ionization.RealHamiltonian.E 2 2) Φ ∧
         (∀ G : OAI.CoulombAtom.fermionGraph 2,
           ⟪OAI.CoulombAtom.fermionGraphValue 2 Φ, OAI.CoulombAtom.fermionGraphValue 2 G⟫_ℂ = 0 →
           -(5 / 2 : ℝ) * ‖OAI.CoulombAtom.fermionGraphValue 2 G‖ ^ 2 ≤
             OAI.CoulombAtom.formEnergy 2 (OAI.CoulombAtom.graphFormVector G)) ∧
         ‖OAI.CoulombAtom.fermionGraphValue 2 Φ - W4Ionization.Unconditional.he22NormalizedValue‖ ≤ (3 / 500 : ℝ)
   ```
   - 关键技术锁定：裸氢分隔 `-5/2`（`RealHydrogenGap.hydrogen_projected_gap_scaled` 取 `lam = 2, M = 1` + 秩一 $1s^2$ 单重态）→ 形式版 Temple（无谱测度构造）→ 弱 Hamiltonian 作用 $Y = H\tau \in L^2$（余维三碰撞管分部积分 + `H_graph`，无 $H^2$ 算子理论）→ Mathlib `Real.sum_range_le_log_div`（`x = 1/3, n = 10` 得 $\log 2 \ge \frac{1302374561632216}{1878929321474205}$）+ `Real.pi_lt_d20` + `hasSum_zeta_two`（Temple 余量 `4.0177 × 10⁻⁹ Ha` 超过 `-2.903738`），253 矩阵元按行/小块证明控制内存。

2. **Track 6B-3a（受限径向与三维角向连续强制性，`RealHeConstrainedRadial.lean` → `RealHeAngularWeight.lean` — 独立并行，关闭 A P1-1/P1-5/P2-6 & B P1-5a）**：
   - **纯解析平方配方路线（锁定不使用 `radial.py` 170 单元数值证书）**：
     1. 由既有 `He3Weight.exponential_moment_signs` 与 `exponentialMoment` 连续性经介值定理取实根 $a_0 \in [2, 15/7]$ 使 `exponentialMoment a_0 = 0`，令 $b := a_0 / 2 \in [1, 15/14]$；
     2. 对任意满足 $\int_0^\infty r e^{-2r} u(r)\,dr = 0$ 的 `u : RadialTestComplex`（既有 `RealRadialIndex.lean:30`，含 `u.val 0 = 0` 字段），缩放到 $\tilde{u}(s) := u(b s)$，使 $\int_0^\infty p(s)\tilde{u}(s)\,ds = 0$（$p(s) = s e^{-a_0 s}$），目标化为 $\int_0^\infty (|\tilde{u}'|^2 - W_1 |\tilde{u}|^2)\,ds \ge 0$（$W_1 = \mathrm{radialWeight}\ 1$）；
     3. 记 $w(s) := \frac{4s}{4s^2+5s+4} > 0$、$v(s) := (s-1)w(s) = \mathrm{radialMode}(s)$、$F(s) := -\int_0^s p(t)v(t)\,dt \ge 0$（因总矩为零，$F(0) = F(\infty) = 0$）、$J(s) := F(s)/w(s)^2$、$m(s) := \frac{p(s)(4s^2+5s+4)^2}{32(s+1)} = \frac{e^{-a_0 s}}{2\,e^{\mathrm{radialLog}(s)}}$。直接求导得 $F'(s) = m(s)(w^2)'(s)$ 与 **$(m(s)w(s)^2 - F(s))' = m'(s)w(s)^2$**：由 `He3Weight.radial_log_convex` 知 $\log m$ 严格凹，故 $m$ 在 $(0, s_*]$ 递增、在 $[s_*, \infty)$ 递减（$m(0^+) = m(\infty) = 0$），分别从 $0$ 与 $\infty$ 积分两行即得 **$0 \le J(s) \le m(s)$ 对全部 $s > 0$ 成立**，从而 $\frac{(F^2/w^2)'}{s-1} = J\frac{(w^2)'}{s-1}(2m - J) \le 0$；
     4. 对 $\tilde{u} = w k$、$d := k(1)/J(1)$ 应用已由 SymPy 独立验证（`radial residual 0`）的精确平方配方恒等式：
        $$|\tilde{u}'|^2 - W_1 |\tilde{u}|^2 = w^2\left|k' - \frac{k - d J}{s - 1}\right|^2 + \left(w w'|k|^2 + \frac{w^2 |k - d J|^2}{s - 1}\right)' - 2\operatorname{Re}(\bar{d}\,p\,\tilde{u}) - |d|^2\frac{(F^2/w^2)'}{s-1},$$
        在 $(0, \infty)$ 上积分（边界项消失、$-2\operatorname{Re}(\bar{d}\int p\tilde{u}) = 0$、其余两项非负），回缩至 $r = b s$ 并结合 `He3Weight.full_radius_weight_enclosure r b hr hb hb'`（对全区间 $b \in [1, 15/14]$ 成立，无需将 $b$ 近似为有理数）直接证毕！
   - 精确签名（使用 `OAI.CoulombAtom.spaceDirections`，`Forms.lean:224`）：
     ```lean
     -- RealHeConstrainedRadial.lean (一维受限径向：u : RadialTestComplex 自带 u.val 0 = 0)
     theorem W4Ionization.Unconditional.real_he3_constrained_radial_weight
         (u : W4Ionization.Unconditional.RadialTestComplex)
         (horth : (∫ r in Set.Ioi (0 : ℝ), ((r * Real.exp (-2 * r) : ℝ) : ℂ) * u.val r) = 0) :
         (25 / 6 : ℝ) * (∫ r in Set.Ioi (0 : ℝ),
             W4Ionization.HeliumSharp.radialPotential r * ‖u.val r‖ ^ 2) ≤
           ∫ r in Set.Ioi (0 : ℝ), ‖deriv u.val r‖ ^ 2

     -- RealHeAngularWeight.lean (三维光滑紧支撑复函数 f ⊥ 1s，含奇宇称 1/(20 (r²+2)^{3/2}) 修正)
     theorem W4Ionization.Unconditional.real_he3_angular_weight_coercivity
         (f : OAI.CoulombAtom.Space → ℂ)
         (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
         (horth : (∫ x : OAI.CoulombAtom.Space,
             (Real.exp (-2 * ‖x‖) : ℂ) * f x) = 0) :
         (1 / 200 : ℝ) * (∫ x : OAI.CoulombAtom.Space,
             ∑ a : Fin 3, ‖lineDeriv ℝ f x (OAI.CoulombAtom.spaceDirections a)‖ ^ 2) ≤
           (1 / 2 : ℝ) * (∫ x : OAI.CoulombAtom.Space,
             ∑ a : Fin 3, ‖lineDeriv ℝ f x (OAI.CoulombAtom.spaceDirections a)‖ ^ 2) -
           (33 / 16 : ℝ) * (∫ x : OAI.CoulombAtom.Space,
             (W4Ionization.HeliumSharp.radialPotential ‖x‖ * ‖f x‖ ^ 2 +
              (1 / (20 * (Real.sqrt (‖x‖ ^ 2 + 2)) ^ 3)) * ‖(f x - f (-x)) / 2‖ ^ 2))
     ```
     （偶宇称径向通道由 `real_he3_constrained_radial_weight` 给 `6/25`；全部非径向通道 $\ell \ge 1$ 由 `RealHydrogenAngular.poincare` 与 `He3Weight.nonradial_weight_bound` 给出 `5/21 < 6/25` 且天然覆盖奇宇称 $\frac{f(x)-f(-x)}{2}$；最终 $\frac{1}{2} - \frac{33}{16}\cdot\frac{6}{25} = \frac{1}{200}$ 精确闭合！）

3. **Track 6B-2（Wave 2 参数化 `WP-6B2a` + Wave 3 数值代入 `WP-6B2b`，关闭 A P1-6/P1-7 & B P1-5b）**：
   - **Wave 2 `WP-6B2a`（严格仅依赖 `WP-6B1a`，零依赖 `RealHeTempleMain`，且零 Perron–Frobenius / Lieb–Mattis 依赖！）**：
     - **`RealHeGroundSymmetry.lean`（15 行线性代数确定性路线，关闭 A P1-6 & B P1-5b）**：
       1. 由 `WP-6B1a` 的 `RealHeBareSeparator`（$H_{2,2} \ge -\frac{5}{2} - \frac{3}{2}P_{1s^2,\mathrm{singlet}}$），因为秩一投影 $P_{1s^2,\mathrm{singlet}}$ 严格落在自旋单重态子空间，故对**全部自旋三重态**（`↑↑`, `↓↓`, 对称 `↑↓ + ↓↑`）自动有 $\mathcal{E}(G_{\mathrm{triplet}}) \ge -\frac{5}{2}\|G_{\mathrm{triplet}}\|^2$；
       2. 因 `H 2 2` 与自旋无关，利用基线已无条件证毕的 `RealHeTrial.real_he_chandrasekhar_upper`（`E 2 2 ≤ -(143/50) < -5/2`，零依赖 `WP-6B1c`！），将任意归一化基态 $\Phi$ 正交分解为 $\Phi = \Phi_{\mathrm{singlet}} + \Phi_{\mathrm{triplet}}$，立得 $(-\frac{5}{2} - E(2,2))\|\Phi_{\mathrm{triplet}}\|^2 \le 0 \implies \Phi_{\mathrm{triplet}} = 0$，从而 $\Phi(x,y) = \phi(x,y)\frac{|\uparrow\downarrow\rangle - |\downarrow\uparrow\rangle}{\sqrt{2}}$ 且由费米反对称性自动有 $\phi(x,y) = \phi(y,x)$；再由基态简单性（`RealHeBareSeparator`）与哈密顿量实性（$\overline{\Phi}$ 同为基态）调一次全局相位即得 $\phi$ 实值；
       3. **无损推广至完整空间形式域（关闭 B P1-5b）**：对**任意**（无需交换对称！）空间 $H^1(\mathbb{R}^6)$ 函数 $\psi(x, y)$，作正交对称/反对称分解 $\psi = \psi_+ + \psi_-$（$\psi_\pm(x,y) = \frac{1}{2}(\psi(x,y) \pm \psi(y,x))$）：$\psi_+$ 嵌入自旋单重态、$\psi_-$ 嵌入自旋三重态 `↑↑`（与单重态 $\Phi$ 自动正交！）。因 $\phi$ 交换对称而 $\psi_-$ 反对称，既有 $\langle \phi, \psi_-\rangle = 0$ 且 $\mathcal{E}(\phi, \psi_-) = 0$，从而：
          - 弱本征方程 $\mathcal{E}(\phi, \psi) = E(2,2)\langle\phi, \psi\rangle$ 对**全部** $\psi \in H^1(\mathbb{R}^6)$ 成立；
          - 正交补能隙 $\langle\phi, \psi\rangle = 0 \implies \mathcal{E}(\psi) = \mathcal{E}(\psi_+) + \mathcal{E}(\psi_-) \ge (-5/2)\|\psi\|^2$ 对**全部** $\psi \in H^1(\mathbb{R}^6)$ 成立！
          由此单坐标截断乘子 $g(x)\phi(x,y)$ 可直接在完整空间 $H^1(\mathbb{R}^6)$ 中合法使用！
     - **`RealHeGroundMoments.lean`**：对任意满足 `IsHeGroundSpatialSinglet φ` 与任意正交补能隙参数 $\Delta > 0$，证出参数化通用矩界 $\langle r^2\rangle \le \frac{3}{2\Delta}$、$\operatorname{Var}(r^2) \le \frac{2\langle r^2\rangle}{\Delta}$、$\langle D^2\rangle \le \frac{1}{\Delta}$、$\langle D^4\rangle \le \frac{5}{\Delta^2}$；
     - **`RealHeOddPolarizability.lean`**：参数化定义奇宇称变分极化率 `heOddPolarizability φ` 并证出 $\le 2\langle D^2\rangle / \Delta$。
   - **Wave 3 `WP-6B2b`（仅含 `RealHeProjectedMoments.lean`，依赖 `WP-6B1c` + `WP-6B2a`，精确 `def` 块关闭 A P1-7）**：
     ```lean
     -- 1s 归一化径向轨函 g₁(x) := √(8 / π) * exp (-2 * ‖x‖)
     def he1sOrbital (x : OAI.CoulombAtom.Space) : ℂ :=
       ((Real.sqrt (8 / Real.pi) * Real.exp (-2 * ‖x‖) : ℝ) : ℂ)

     -- 空间单重态嵌入：φ(x, y) = φ(y, x) 对应 fermionGraph 2 中归一化基态 Φ
     def IsHeGroundSpatialSinglet (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : Prop :=
       ∃ Φ : OAI.CoulombAtom.fermionGraph 2,
         ‖OAI.CoulombAtom.fermionGraphValue 2 Φ‖ ^ 2 = 1 ∧
         W4Ionization.Unconditional.WeakEigen 2 (W4Ionization.RealHamiltonian.E 2 2) Φ ∧
         (∀ x y, φ x y = φ y x) ∧
         (∀ s : OAI.CoulombAtom.Spins 2, ∀ᵐ X : OAI.CoulombAtom.Configuration 2,
           OAI.CoulombAtom.graphComponent s none Φ X =
             if s 0 = 0 ∧ s 1 = 1 then (1 / Real.sqrt 2 : ℂ) * φ (X 0) (X 1)
             else if s 0 = 1 ∧ s 1 = 0 then -(1 / Real.sqrt 2 : ℂ) * φ (X 0) (X 1)
             else 0)

     -- 单粒子 1s 投影 P₁ 与正交投影 Q₁ = I - P₁
     def heProj1s (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ)
         (x y : OAI.CoulombAtom.Space) : ℂ :=
       (∫ x' : OAI.CoulombAtom.Space, star (he1sOrbital x') * φ x' y) * he1sOrbital x

     def heQ1s (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ)
         (x y : OAI.CoulombAtom.Space) : ℂ :=
       φ x y - heProj1s φ x y

     def heProjectedOccupancy (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
       ∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space, ‖heQ1s φ p.1 p.2‖ ^ 2

     -- 异坐标压缩矩 m_+ = ‖r_x Q_{1,y} φ‖²（避开同坐标 > 0.095 陷阱）
     def heCrossProjectedR2 (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
       ∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space, ‖p.1‖ ^ 2 * ‖heQ1s φ p.2 p.1‖ ^ 2

     def heOneElectronR2 (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
       ∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space, ‖p.1‖ ^ 2 * ‖φ p.1 p.2‖ ^ 2

     -- 总偶极 z 分量 D(x, y) = x_2 + y_2
     def heDipoleSq (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
       ∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space,
         ((p.1 ⟨2, by decide⟩ + p.2 ⟨2, by decide⟩) ^ 2) * ‖φ p.1 p.2‖ ^ 2

     -- 奇宇称变分极化率 α(φ) := sup { 2 |⟨D φ, ψ⟩|² / (E(ψ) - E(2,2)‖ψ‖²) : ψ ∈ H¹_odd \ {0} }
     def heOddPolarizability (φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ) : ℝ :=
       sSup { v : ℝ | ∃ ψ : OAI.CoulombAtom.FormVector 2,
         OAI.CoulombAtom.SobolevFermion ψ ∧
         (∀ s, ∀ᵐ X, ψ.value s (-X) = -ψ.value s X) ∧
         0 < OAI.CoulombAtom.formEnergy 2 ψ - W4Ionization.RealHamiltonian.E 2 2 * OAI.CoulombAtom.formMass ψ ∧
         v = 2 * ‖∫ p : OAI.CoulombAtom.Space × OAI.CoulombAtom.Space,
               ((p.1 ⟨2, by decide⟩ + p.2 ⟨2, by decide⟩ : ℝ) : ℂ) *
                 star (φ p.1 p.2) *
                 ((1 / Real.sqrt 2 : ℂ) *
                   (ψ.value (fun i : Fin 2 => if i = 0 then (0 : Fin 2) else 1) ![p.1, p.2] -
                    ψ.value (fun i : Fin 2 => if i = 0 then (1 : Fin 2) else 0) ![p.1, p.2]))‖ ^ 2 /
             (OAI.CoulombAtom.formEnergy 2 ψ - W4Ionization.RealHamiltonian.E 2 2 * OAI.CoulombAtom.formMass ψ) }

     theorem W4Ionization.Unconditional.real_he_projected_moments :
         ∃ φ : OAI.CoulombAtom.Space → OAI.CoulombAtom.Space → ℂ,
           IsHeGroundSpatialSinglet φ ∧
           heProjectedOccupancy φ < (19 / 400 : ℝ) ∧
           heCrossProjectedR2 φ < (41 / 500 : ℝ) ∧
           heOneElectronR2 φ < (13 / 10 : ℝ) ∧
           heDipoleSq φ < (4 / 5 : ℝ) ∧
           heOddPolarizability φ < (4 : ℝ)
     ```
4. **条件型 Stage 7 桥接接口（`WP-6B3b`：`RealHe3WeightedBridge.lean`，拆入 Wave 1 独立并行，关闭 A P2-1 & P2-4）**：
   - 仅依赖既有基线 `RealWeightedRemoval.lean`（零等待 `WP-6B1c`！），将 `weighted_commutator`、`removal_form_identity`、`weighted_removal`、`screened_weighted_removal` 专化至 `Z = 2, N = 3` 的**假设阈值本征态** `hF : WeakEigen 2 e F`（明确标为**条件接口**，服务 Stage 7，不计入 Stage 6 无条件主定理头条！）。

---

## 4. 奖励主线 Track 6C 与诚实研究边界

1. **无条件 $O(Z^{7/3})$ 全体原子稳定性下界（`WP-6C-Stab`：`Unconditional/RealAtomicStability.lean`，Wave 1，~150–250 行）**：
   ```lean
   theorem W4Ionization.Unconditional.real_atomic_stability_Z73
       (Z N : ℕ) (hZ : 1 ≤ Z) :
       -(11449 / 10000 : ℝ) * (Z : ℝ) ^ 2 * (min N (2 * Z) : ℝ) ^ ((1 : ℝ) / 3) ≤
         W4Ionization.RealHamiltonian.E Z N

   theorem W4Ionization.Unconditional.real_ground_kinetic_Z73
       (Z N : ℕ) (hZ : 1 ≤ Z) (hN : 1 ≤ N)
       (h : W4Ionization.RealHamiltonian.HasEigenLeThreshold Z N) :
       ∃ F : OAI.CoulombAtom.fermionGraph N,
         ‖OAI.CoulombAtom.fermionGraphValue N F‖ ^ 2 = 1 ∧
         OAI.CoulombAtom.formKinetic (OAI.CoulombAtom.graphFormVector F) =
           -W4Ionization.RealHamiltonian.E Z N ∧
         OAI.CoulombAtom.formKinetic (OAI.CoulombAtom.graphFormVector F) ≤
           (11449 / 10000 : ℝ) * (Z : ℝ) ^ 2 * (min N (2 * Z) : ℝ) ^ ((1 : ℝ) / 3)
   ```
   （$N = 0$ 由 `Atom.lean:28` 变分定义得 `E Z 0 = 0`；$1 \le N \le 2Z$ 由 `real_hydrogen_shell_filling` + 排斥非负得下界；$N > 2Z$ 由 `Charge.lean:21-22` 归纳能量平台 `E Z N = E Z (2 * Z)` 得一致 $O(Z^{7/3})$ 界；动能上界由 `ground_state_virial` 得 $T = -E(Z,N)$。）
2. **Wave 0 `Probe-6C1`（$\mathrm{Be}^{2-}$ 定量突破归档，`PARTIAL`，Lean `not_run`）**：
   - [probes/stage6_be2m_probe/results.json](probes/stage6_be2m_probe/results.json)（`replay.py` 退出码 `0`）：全空间相对阈值缺口由 `1.489 Ha` 压缩 11.5 倍至 **`13/100 = 0.130 Ha`**（$s=3/2$ 加权移除 + 角向 Gram；$s=2$ 为 `149/1000 Ha`），自适应 IMS 首次闭合 `k = 3`（`+0.008234 Ha`），揭示 4 外电子正四面体逃逸精确障碍 **`3√6 - 8 ≈ -0.651531`**；归档入论文与总报告。
3. **Wave 0 `Recon-6C2`（`MultiscaleScreeningInput` 明确 `DEFER`）**：预估 52 新模块 / 32,000 行，独立立项，不在 Stage 6 展开。

---

## 5. Stage 6 四波并行工作包与依赖 DAG（24 个新增 `Unconditional/` 模块）

### 5.1 依赖 DAG

```mermaid
flowchart TD
    subgraph Base["已完工只读基线 (ce5482dc: 308 源码 / 305 主模块) + build_unconditional.py ALLOWED 补入 HeliumSharp"]
        B_ALL["RealHamiltonian + Universal + LithiumDianion + HeliumSharp + Unconditional (68 模块)"]
    end

    subgraph Wave1["Wave 1: 8 路完全独立并行 (零跨包依赖)"]
        W1_A1["WP-6A1 (3 模块):<br/>RealLiAnionCert (Init-only) + RealLiAnionIntegrals<br/>-> RealLiAnionTrial (real_li_anion_upper)"]
        W1_A2["WP-6A2 (1 模块):<br/>RealLi5Exterior<br/>(r_(1)>23/20 & r_(2)>2 + DVALUES + IMS)"]
        W1_A3["WP-6A3 (1 模块):<br/>RealLi5Riccati<br/>(li5S0, S1, S2, P0 Sturm, real ell)"]
        W1_B1a["WP-6B1a (3 模块):<br/>RealHeSpinProjection -> RealHeBareSeparator<br/>-> RealHeTempleForm"]
        W1_B1b["WP-6B1b (3 模块):<br/>RealHylleraasCoordinates -> RealHylleraasMoments<br/>-> RealHylleraasCertificate"]
        W1_B3a["WP-6B3a (2 模块):<br/>RealHeConstrainedRadial -> RealHeAngularWeight<br/>(1/200 连续径向角向余量)"]
        W1_B3b["WP-6B3b (1 模块, 条件接口):<br/>RealHe3WeightedBridge<br/>(Stage 7 He- 加权移除桥接)"]
        W1_C["WP-6C-Stab (1 模块):<br/>RealAtomicStability<br/>(全 Z O(Z^{7/3}) 稳定性)"]
    end

    subgraph Wave2["Wave 2: 3 路并行 (Track 6A 终极汇编 + Track 6B-1 Temple 组装 + 6B-2a 纯参数化矩)"]
        W2_A4["WP-6A4 (2 模块):<br/>RealLi5WeightedRemoval -> RealLi5Main<br/>(real_li_ionization_bound_le_four)"]
        W2_B1c["WP-6B1c (3 模块):<br/>RealHylleraasWeakImage -> RealHe22Trial<br/>-> RealHeTempleMain (E 2 2 >= -2.903738)"]
        W2_B2a["WP-6B2a (3 模块, 零依赖 6B1c):<br/>RealHeGroundSymmetry -> RealHeGroundMoments<br/>-> RealHeOddPolarizability"]
    end

    subgraph Wave3["Wave 3: Track 6B-2b 22 项证书数值代入"]
        W3_B2b["WP-6B2b (1 模块):<br/>RealHeProjectedMoments"]
    end

    subgraph Wave4["Wave 4: 全库审计 (332/329 模块) + 论文/图表/报告同步 (含 Stage 5 7 项 P2 清零)"]
        W4_Aud["WP-6-Audit:<br/>audit_all_w4.py + audit_w4_full.log"]
        W4_Doc["WP-6-Docs:<br/>paper/main.tex + main.pdf + figures + REPORT.md"]
    end

    B_ALL --> W1_A1 & W1_A2 & W1_A3 & W1_B1a & W1_B1b & W1_B3a & W1_B3b & W1_C
    W1_A1 & W1_A2 & W1_A3 --> W2_A4
    W1_B1a & W1_B1b --> W2_B1c
    W1_B1a --> W2_B2a
    W2_B1c & W2_B2a --> W3_B2b
    W2_A4 & W3_B2b & W1_B3a & W1_B3b & W1_C --> W4_Aud --> W4_Doc
```

### 5.2 工作包总表（严格写权零重叠、零同波依赖）

| 波次 | 工作包 | 独占写入文件白名单（均位于 `Conjectures/UniversalIonization/Stage7/lean/W4Ionization/Unconditional/`） | 前置依赖 | 预计行数 |
|---|---|---|---|---:|
| **Wave 1** | `WP-6A1` | `RealLiAnionCert.lean`（纯 `Init`）<br>`RealLiAnionIntegrals.lean`<br>`RealLiAnionTrial.lean` | 无新增前置（Wave 0.5 纯 `Init` 原型已实测通过：`17.46 s` / `1.45 GiB`） | 1,600–2,600 |
| **Wave 1** | `WP-6A2` | `RealLi5Exterior.lean` | 无新增前置 | 900–1,500 |
| **Wave 1** | `WP-6A3` | `RealLi5Riccati.lean` | 无新增前置 | 650–1,150 |
| **Wave 1** | `WP-6B1a` | `RealHeSpinProjection.lean`<br>`RealHeBareSeparator.lean`<br>`RealHeTempleForm.lean` | 无新增前置 | 1,750–2,850 |
| **Wave 1** | `WP-6B1b` | `RealHylleraasCoordinates.lean`<br>`RealHylleraasMoments.lean`<br>`RealHylleraasCertificate.lean` | 无新增前置 | 1,850–3,150 |
| **Wave 1** | `WP-6B3a` | `RealHeConstrainedRadial.lean`<br>`RealHeAngularWeight.lean` | 无新增前置（`build_unconditional.py` 已补入 `HeliumSharp`） | 1,500–2,500 |
| **Wave 1** | `WP-6B3b` | `RealHe3WeightedBridge.lean`（条件型 Stage 7 桥接接口） | 无新增前置（仅依赖基线 `RealWeightedRemoval`） | 150–300 |
| **Wave 1** | `WP-6C-Stab` | `RealAtomicStability.lean` | 无新增前置 | 150–250 |
| **Wave 2** | `WP-6A4` | `RealLi5WeightedRemoval.lean`<br>`RealLi5Main.lean` | `WP-6A1`, `WP-6A2`, `WP-6A3` | 1,000–1,700 |
| **Wave 2** | `WP-6B1c` | `RealHylleraasWeakImage.lean`<br>`RealHe22Trial.lean`<br>`RealHeTempleMain.lean` | `WP-6B1a`, `WP-6B1b` | 1,450–2,600 |
| **Wave 2** | `WP-6B2a` | `RealHeGroundSymmetry.lean`<br>`RealHeGroundMoments.lean`<br>`RealHeOddPolarizability.lean` | `WP-6B1a`（仅参数化定理，零依赖 `WP-6B1c`） | 1,750–3,050 |
| **Wave 3** | `WP-6B2b` | `RealHeProjectedMoments.lean` | `WP-6B1c`, `WP-6B2a` | 350–600 |
| **合计** | **12 个 Lean 包** | **24 个新增 `Unconditional/` 模块**（终态 **`332` 源码 / `329` 主模块**） | — | **约 13,100–22,250 行** |

---

## 6. Wave 4 审计扩展、零回归核查与 Stage 5 遗留 7 项 P2 清零清单

### 6.1 `WP-6-Audit`（`scripts/audit_all_w4.py` + `audit_w4_full.log`）

1. **模块计数更新**：`308/305` → **`332/329`**（若有模块合拆微调，严格按实际编译主模块数精确对齐，保持 3 个 `PROTOTYPES` 不变）。
2. **`HEADLINES` 扩展（`30 → 39` 条主定理）**：
   - `"Unconditional.RealLiAnionTrial": ["real_li_anion_upper"]`
   - `"Unconditional.RealLi5Main": ["real_li_ionization_bound_le_four"]`
   - `"Unconditional.RealHeTempleMain": ["real_he_temple_lower", "real_he_22_upper", "real_he_ground_simple_and_close"]`
   - `"Unconditional.RealHeAngularWeight": ["real_he3_angular_weight_coercivity"]`
   - `"Unconditional.RealHeProjectedMoments": ["real_he_projected_moments"]`
   - `"Unconditional.RealAtomicStability": ["real_atomic_stability_Z73", "real_ground_kinetic_Z73"]`
3. **`PROBE` 新增显式 `example` 精确类型断言（`13 → 19+` 条）**：对 `real_li_ionization_bound_le_four`、`real_li_anion_upper`、`real_he_temple_lower`、`real_he_22_upper`、`real_atomic_stability_Z73`、`real_ground_kinetic_Z73` 全部添加逐字签名锁定。
4. **相对 `ce5482dc` 三步零回归与禁用词扫描**（同时覆盖已跟踪与未跟踪新增文件）：
   - (a) `git diff --no-renames --diff-filter=MDT --exit-code ce5482dc -- lean-toolchain lakefile.toml lake-manifest.json Conjectures/UniversalIonization/Stage7/scripts/build_real_hamiltonian.py Conjectures/UniversalIonization/Stage7/lean/` 退出码 `0` 为空；
   - (b) 白名单外新增 `.lean` 文件为空；
   - (c) 新增全部 24 个 `Unconditional/` 源码去注释扫描 `unsafe|opaque|partial` 为 `0` 命中。

### 6.2 `WP-6-Docs`

除全面同步 Track 6A（**无条件 $\mathrm{Li}^{2-}$ 禁行 $N_c(3) \le 4$**，并如实区分直接无条件证明与旧 `LithiumSpectralModel` 抽象接口）、Track 6B（无条件中性氦 22 项 Hylleraas Temple 双侧界、基态矩/投影矩与受限径向/角向 `1/200` 强制性 + Stage 7 路线）、Track 6C（无条件 $O(Z^{7/3})$ 稳定性 + `Probe-6C1` $\mathrm{Be}^{2-}$ `0.130 Ha` 与 `3√6 - 8` 四面体障碍）外，**必须逐项清零 Stage 5 R1 留下的全部 7 项非阻断 P2 及 Design Review B P2-3 补点**：

1. **`main.tex:2580`**：删除“绝对截断误差消失需要有限 3.45 阶矩”的必要性断言（2.95 阶矩已足够）；
2. **`main.tex:2629–2631`**：明确区分 `hydrogen_projected_gap_scaled`（`ContDiff ℝ ∞` + `HasCompactSupport`）与 `RealHydrogenFilling.lean:289–321` 的全 $H^1$ 形式域推广；
3. **`main.tex:1938–1942`**：硼钉扎斜率 `5728981/50000000` 准确标为 `slope_dictionary_upper` 上界（已有正斜率见证 `56697/500000`），并明确 `m=8` 在 `(1,17)` 失效的是六点对偶测度可行性；
4. **`main.tex:1948–1957`、`REPORT.md:86`**：明确硼 $P_2$-Gram 144/1,008 行为数值搜索规模、每组 4 行精确重放与固定单矩方案的候选范围；
5. **`main.tex:1588`**：补充 87,580 叶对应深度 31 全零前缀（切成 32 棵子树）而非根节点单一顶层分支；
6. **`REPORT.md:4, 110`、`main.tex:622–625, 2923–2930`**：准确限定“现行证明路径零外部检查器”（历史遗留 `lithium_ionization_bound_le_four_of_tree_check` 仍保留 `hTree`）与“指定重点定理显式类型锁定”；
7. **`generate_figures.py:482, 773–811`、`main.tex:2791–2803`**：Figure 1(b) 缩小条件标签范围（不把 Lieb 等既有无条件界归入 `Others Cond.`），Figure 1(a) 图注删去 `only`（三通道下界在 $s=4.7, 4.8$ 亦下降）；同步将 Figure 2 的 Li $N=5$ 数据、图例与注记升级为 **unconditional 3D** 样式！
