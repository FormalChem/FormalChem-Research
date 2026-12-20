# W4-2 Stage 5 技术设计与实施架构方案（v2）

- **子项目路径**：`Conjectures/UniversalIonization/Stage7`
- **版本修订说明（v1 → v2）**：
  - 整合已完工的 Wave 0 `Probe-5B` 精确有理核验结果（`probes/stage5_he3_verify_probe/results.json`），将原计划于 Wave 1 的 `WP-5B-probe` 从执行表移除；
  - 将 `WP-5A3` 拆分为 Wave 1 双路并行 `WP-5A3a` / `WP-5A3b` 与 Wave 2 `WP-5A3c`，缩短关键路径，并解除 `WP-5A2` 与 `WP-5A1` 在 Wave 1 的跨包依赖。
- **Stage 4 终审基线实测状态（`b1bf4d40`，`audit_w4_full.log` 实测）**：
  - Lean `4.34.1` + Mathlib `d13f23b7` 源码共 **258** 个 `.lean` 文件，分布于 8 个目录（`RealHamiltonian` 136、`Universal` 35、`LithiumDianion` 27+3、`Unconditional` 18、`HeliumDianion` 17、`SecondPeriod` 12、`HeliumSharp` 6、`Obstructions` 4），其中 **255** 个为已编译主 `.olean` 模块（另含 3 个列入 `scripts/audit_all_w4.py:18 PROTOTYPES` 且 `.build/` 中无 `.olean` 的独立 `Li5Fast{Core,Sound,Proto}` 原型文件）；经 `scripts/audit_all_w4.py` 实测得 **13,421** 条唯一声明（累计 13,451）、**3,105** 条唯一公开定理（累计 3,135）、**26** 条主定理通过 `verify_axioms.sh`、**0** 条非标准公理（严格子集 `[propext, Classical.choice, Quot.sound]`）、`forbidden_tokens=0`、`source_skews=0`、`dep_skews=0`、`local_edges=416`。
  - 论文手稿 `paper/main.pdf` 共 **48** 页（`590,847` 字节），Tectonic `-r 3` 零错误、零 Overfull、27 条文献 100% 双向匹配。
- **核心架构与绝对红线**：
  1. **100% 只读零回归基线**：既有 **258** 个 `.lean` 文件、`scripts/build_real_hamiltonian.py` 以及根目录 `lean-toolchain`、`lakefile.toml`、`lake-manifest.json` 在 Stage 5 全程保持 **100% 只读零修改、零删除、零重命名**。
  2. **统一落点于 `lean/W4Ionization/Unconditional/`（含 `Unconditional/Li5Cert/`）**：Stage 5 全部新增 Lean 模块均置于 `lean/W4Ionization/Unconditional/`（Track 5A 主线 14 个模块位于 `Unconditional/` 顶层；Track 5C-Kernel 核心与桥接 4 个模块位于 `Unconditional/`，分片纯内核证书位于 `Unconditional/Li5Cert/`）。经源码核验，`scripts/build_unconditional.py:50-51` 与 `scripts/audit_all_w4.py:61-62,200` 均已通过 `rglob("*.lean")` 递归扫描并支持 `Unconditional` 子目录与跨目录导入（`ALLOWED = {"RealHamiltonian", "HeliumDianion", "LithiumDianion", "SecondPeriod", "Universal", "Unconditional"}`）。
  3. **纯内核零非标准公理与禁用关键字边界**：全部新增 `.lean` 模块以 `-DwarningAsError=true` 零告警编译；新增代码严禁 `sorry`、`admit`、`axiom`、`native_decide`、`ofReduceBool`、`unsafe`、`opaque`、`partial`（其中 `unsafe`/`opaque`/`partial` 针对新增 `Unconditional/` 源码独立扫描，避免误报未修改基线文件中的注释）；全环境 `collectAxioms` 传递公理足迹严格满足 $\subseteq [\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}]$。

---

## 1. Stage 5 总体目标、两条必达主线与诚实边界

Stage 4 已在真实三维连续自旋-$1/2$ 费米子库仑哈密顿量 `W4Ionization.RealHamiltonian.H Z N` 上无条件证得 8 个具体元素（He $N \ge 4$、Li $N \ge 6$、B–Ne）的非束缚与阈值本征态排除。Stage 5 聚焦于消除剩余体系中**两处最高价值且工程完全可控的条件与外部依赖**：

1. **必达主线 Track 5A（全体正整数 $Z \ge 1$ 的 100% 无条件 $s = 4.45$ 普适电离界）**：
   - 在真实三维连续多体库仑算子 `RealHamiltonian.{H, E, HasEigenLeThreshold}` 上彻底消除 `W4Ionization.Universal.HPSAtomInputS445` 条件结构，新增 **14** 个模块，直接证明对一切整数核电荷 $Z \ge 1$ 成立：
     $$N < \frac{100000}{94807} Z + \frac{34}{5} Z^{1/3} \approx 1.054774\,Z + 6.8\,Z^{1/3}$$
     以及对应的非束缚与阈值本征态排除定理（`E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N`）。
   - 该定理一次性把全库从“8 个轻元素无条件 + 普适斜率有条件”升级为“**全体整数 $Z \ge 1$ 普适 $1.054774 Z + 6.8 Z^{1/3}$ 无条件成立**”，且无需先证明阈值态有限 $3.45$ 阶矩，也无需形式化尖锐 Lieb–Thirring 不等式。

2. **必达主线 Track 5C-Kernel（100% 纯内核消除全库最后一个外部检查器 `hTree` / `replay_li5_exact.py`）**：
   - 基于 Wave 0 `Probe-5C` 实测通过的 `GO` 路线（纯 `Init` 384-bit Kronecker 整数反射核 + 混合树压缩，`0.3076 CPU s/leaf`、`3,623 B/leaf`、全树 16,516 叶预测 `16.32 min` 8 槽墙钟与 `0.245 GiB` `.olean`），将原 107,964 叶 `li5_geometry_final.json` 完整压缩为 ~16,516 叶后，先拆分为多个小型子树（每子树 `≤ 50–100` 叶）再按负载装箱均衡分配至 $K$ 个独立分片（$K \in [16, 32]$，默认 $K = 32$，平均单分片墙钟 `~243.83 s`，全树总模块数 `4 + K = 36`），在强制通过**单满额分片标定核验**后全量并行编译，并在零 `native_decide` 下直接证明无 `hTree` 前提的 `li5_geometry_pure_kernel` 与 `lithium_ionization_bound_le_four_pure_kernel`。
   - 完工后，**整个 W4 仓库实现零外部 Python/C 检查器信任依赖**（全部计算机辅助证书 100% 在 Lean 4 内核完成核验）。

3. **严格诚实的项目边界（Stage 5 明确不强推、如实定标）**：
   - **Track 5C 算子接口边界**：`Track 5C-Kernel` 消除的是外部几何树前提 `hTree`；`lithium_ionization_bound_le_four_pure_kernel` 仍以 `M : W4Ionization.LithiumDianion.LithiumSpectralModel` 为前提。将 `LithiumSpectralModel` 实例化到 `RealHamiltonian.H 3 5` 需要 7 个独立连续分析模块（含关联 4 电子 $\mathrm{Li}^-$ 试探态 $E(3,4) \le -374851/50000$、双次序统计量外区界 $q_1 > 23/20$ 与 $q_2 > 2$、分数角动量屏蔽 Riccati 与 $(\mathbb{S}^2)^5$ Barta 纤维积分，详见 `probes/stage5_li5_sos_probe/seams.json`），明确留待 **Stage 6** 独立攻关。
   - **Track 5B（氦尖锐 $N_c(2) = 2$ 无条件化）**：`Recon-5B` 精确评估需 14 个新模块、约 **23,500–41,500 行**。Wave 0 `Probe-5B` 已完成全部离线精确算术与连续算子核验（`probes/stage5_he3_verify_probe/results.json`）：中性氦 22 项多指数 Hylleraas 试探态给出 `GO`（精确能量 `-2.903723928250691 Ha`、方差 `0.0000056794`、裸分隔 `-5/2` 下 Temple 下界 `-2.903738 Ha > bazleyFloor -2.9037474 Ha`、基态距离 `≤ 3/500`），且单指数 22 维 4 次空间已被严格排除；但 Liang §7 连续逆二次型状态为 **`partial`**，总体判定为 Stage 5 **`NO-GO`**（且现有证据下 Stage 6 无条件化亦为 `NO-GO`）。因此 Stage 5 **不新增任何 Track 5B `.lean` 文件**，直接将 `Probe-5B` 实测结果写入论文与总报告。
   - **Track 5D（$\mathrm{Be}^{2-}$ 与二周期 B–Ne 紧化）**：Wave 0 `Probe-5D` 已给出精确有理数 `NO-GO` 判定，Stage 5 **不新增 Track 5D Lean 模块**，但将其三项重要定量突破完整写入 `paper/main.tex` 与 `REPORT.md`。
   - **`MultiscaleScreeningInput`（斜率 1 亚线性界）**：经 `Recon-5A` 核实依赖中性 Thomas–Fermi 解、配置涨落库仑误差 $K = \mathbb{E}_\psi D(\sum_i \eta_{1/Z}(\cdot - x_i) - n_{\mathrm{TF}})$ 与多尺度 IMS 及半拉普拉斯重标定，明确单列为独立 Thomas–Fermi / 多尺度大型工程，不纳入 Stage 5。

---

## 2. 必达主线 Track 5A：全体整数 $Z \ge 1$ 无条件 $s = 4.45$ 普适电离界

### 2.1 目标无条件主定理签名（零 `HPSAtomInputS445`）

在既有 `Universal/HPSAlgebraS445.lean:10-11` 与 `Universal/HPSAlgebraS4.lean:107-111` 中，`HPSAtomInputS445 Z N β A` 等价于以下三条抽象命题：
- `lieb : (N : ℝ) < 2 * Z + 1`
- `meanfield : ∀ r : ℝ, 0 < r → r ≤ 1/3 → β * N ≤ (1 + (184147/80000) * r^2) * A + (1 + (89/60) * r^2) / r`
- `kinetic_bound : A < Z + (448753/125000) * Z * (N : ℝ) ^ (-(2 : ℝ) / 3)`

其中固定有理常数为：
$$s = \frac{89}{20},\quad \kappa = \frac{94807}{100000},\quad a = \frac{184147}{80000},\quad b = \frac{s}{3} = \frac{89}{60},\quad k_{\mathrm{HPS}} = \frac{448753}{125000}.$$
既有 `Universal/CertS445.lean:43-54` 已在纯内核证得 `beta3D_s445_ge : (94807/100000 : ℝ) ≤ (beta3D (89/20)).toReal` 以及 `fermion_ionization_s445_Z1_of_beta3D`（无需重证或修改任何四通道字典/波网格证书）。

Track 5A 在 `lean/W4Ionization/Unconditional/RealHPSMain.lean` 中对 `β := (W4Ionization.Universal.beta3D (89/20)).toReal` 构造真实物理见证并直接导出以下两条 **100% 无条件公开主定理**：

```lean
theorem W4Ionization.Unconditional.real_fermion_ionization_s445_Z1
    (Z N : ℕ) (hZ : 1 ≤ Z)
    (h : W4Ionization.RealHamiltonian.HasEigenLeThreshold Z N) :
    (N : ℝ) < (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * (Z : ℝ) ^ ((1 : ℝ) / 3)

theorem W4Ionization.Unconditional.real_ionization_s445_nonbinding
    (Z N : ℕ) (hZ : 1 ≤ Z)
    (hN : (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * (Z : ℝ) ^ ((1 : ℝ) / 3) ≤ N) :
    W4Ionization.RealHamiltonian.E Z N = W4Ionization.RealHamiltonian.E Z (N - 1) ∧
    ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold Z N
```

注：
1. `RealHamiltonian.H Z N` 的核电荷参数为 `Z : ℕ`，故上述定理覆盖**全部正整数核电荷 $Z \ge 1$**。
2. `real_ionization_s445_nonbinding` 由 `real_fermion_ionization_s445_Z1` 反证得 `¬ HasEigenLeThreshold Z N`；由于既有 `Unconditional/RealEigenstate.lean:52` 的 `energy_eq_threshold_of_not_hasEigen` 显式要求 `hN : 2 ≤ N`，此处先由 `1 ≤ Z` 与 $Z^{1/3} \ge 1$ 推出
   $$(N : \mathbb{R}) \ge \frac{100000}{94807}\cdot 1 + \frac{34}{5}\cdot 1 > 7.85 \implies 2 \le N,$$
   再直接调用 `energy_eq_threshold_of_not_hasEigen hZ hN2 hnot` 同步导出 `E Z N = E Z (N - 1)`。
3. 字段 `lieb` 已由 `RealHamiltonian/Lieb.lean:14` 的 `real_lieb_bound` 一步反证取得：
   `have hlieb : (N : ℝ) < 2 * Z + 1 := lt_of_not_ge fun hN => (real_lieb_bound Z N hZ hN).2 h`.

### 2.2 四条核心数学接缝的精确规格（供双盲审查逐式核验）

所有实空间动能归一化严格对齐 `RealHamiltonian/Core/.../Model.lean:12-45` 与 `FormDomain/Form.lean:237-247` 的 Hartree 单位制（$T = \frac{1}{2}\sum_{\sigma,i,a}\int |\partial_{ia} F_\sigma|^2$，`Spins N := Fin N → Fin 2`），不混用论文中单位拉普拉斯约定。

#### 接缝 5A-1：阈值基态选取与变分伸缩 Virial 恒等式（`Unconditional/RealHPSGroundVirial.lean`）

1. **基态选取引理 `normalized_threshold_ground_state`**：
   - 既有 `RealEigenstate.lean:21` 的 `normalized_threshold_eigenstate` 仅给出 $e \le E(Z, N - 1)$，允许激发态本征值 $E(Z, N) < e \le E(Z, N - 1)$，不足以直接对 $F$ 做变分伸缩求极小。
   - 因此在 `HasEigenLeThreshold Z N`（$Z \ge 1, N \ge 1$）下分两支构造满足 **`e = E Z N`** 的归一化基态 `F : fermionGraph N`（`‖fermionGraphValue N F‖ ^ 2 = 1`）：
     - **分支 1（$E(Z, N) < E(Z, N - 1)$）**：调用 `RealHamiltonian/Binding.lean:14-35` 的 `strict_binding_ground_state`，取得能量严格等于 $E(Z, N)$ 的归一化基态。
     - **分支 2（$E(Z, N) = E(Z, N - 1)$）**：对已知阈值本征态应用 `RealHamiltonian/Sector.lean:16-26` 的 `real_hvz_mono` 与 `eigenvalue_ge_E`，由 $E(Z, N) \le e \le E(Z, N - 1) = E(Z, N)$ 夹出 $e = E(Z, N)$。
   - **前置形式能量等式与弱方程衔接**：由于 `RealHamiltonian/Core/OAI/Analysis/CoulombIonization/Fermionic/Multiplier.lean:203-207` 的 `quantum_ground_form_equation` 将 `hF : formEnergy Z (graphFormVector F) = energy Z N` 作为输入前提，先对本征态 `F` 做 `H_graph` 自配对（利用 `H_graph F = e • F`、`coulombFormOperator_inner`、`e = E Z N` 与 `‖fermionGraphValue N F‖ ^ 2 = 1`）证得 `formEnergy Z (graphFormVector F) = energy Z N`，再调用 `quantum_ground_form_equation` 得到全形式域弱方程。
2. **精确伸缩 Virial 恒等式 `ground_state_virial`**：
   - 直接复用既有 `Unconditional/RealFluorineExterior.lean:61,94,101,127,133` 中对一般粒子数 $N$ 公开证毕的伸缩引理族（其中 `kinetic`、`nuclear`、`repulsion` 要求 `hn : 0 < N`，在主区域 $N \ge 1$ 自动满足）：
     - `dilateForm_sobolev`（`:61`）：`SobolevFermion (dilateForm c u)`
     - `dilateForm_mass`（`:94`）：`formMass (dilateForm c u) = c ^ (3 * N) * formMass u`
     - `dilateForm_kinetic`（`:101`）：`formKinetic (dilateForm c u) = c ^ (3 * N - 2) * formKinetic u`
     - `dilateForm_nuclear`（`:127`）：`formNuclear (dilateForm c u) = c ^ (3 * N - 1) * formNuclear u`
     - `dilateForm_repulsion`（`:133`）：`formRepulsion (dilateForm c u) = c ^ (3 * N - 1) * formRepulsion u`
   - 对任意 $c > 0$，将 `formEnergy Z (dilateForm c (graphFormVector F))` 除以缩放质量因子 $c^{3N}$ 得商 $c^{-2} T + c^{-1}(V - Z U)$，再做参数反演 $c \leftrightarrow c^{-1}$（即取 $u_c := \mathrm{dilateForm}\ c^{-1}\ (\mathrm{graphFormVector}\ F)$ 并除以质量 $c^{-3N}$，利用 `formMass (graphFormVector F) = 1`），精确恢复归一化 Rayleigh 商：
     $$\mathcal{Q}_{Z,N}(F_c) := \frac{\mathrm{formEnergy}\ Z\ u_c}{\mathrm{formMass}\ u_c} = c^2 T + c(V - Z U),$$
     其中 $T := \mathrm{formKinetic}\ F$、$U := \mathrm{formNuclear}\ F = \langle\sum_{i=1}^N |x_i|^{-1}\rangle_F$、$V := \mathrm{formRepulsion}\ F = \langle\sum_{1\le i<j\le N}|x_i - x_j|^{-1}\rangle_F$。
   - 由 `Variational/Slices.lean:327`（`SobolevFermion.energy_mul_mass_le`）与 `Atom.lean:28`（`E_eq_variational`），二次函数 $c \mapsto c^2 T + c(V - Z U)$ 对一切 $c > 0$ 有下界 $E(Z, N) = T + V - Z U$ 且在 $c = 1$ 取到最小值，导数在 $c = 1$ 处为零，即证得精确 Virial 恒等式：
     $$2T + V = Z U.$$

#### 接缝 5A-2：正则化实幂加权移除与倍增尺度相对截断误差（`RealHPSMoments`, `RealHPSPowerMultiplier`, `RealHPSPowerRemoval`, `RealHPSCutoff`）

记配置矩与对势为：
$$M_p(X) := \sum_{i=1}^N |x_i|^p,\qquad P_s(X) := \sum_{1\le i<j\le N}\frac{|x_i|^s + |x_j|^s}{|x_i - x_j|},\qquad s = \frac{89}{20}.$$

1. **正则化实幂乘子与固定截断加权移除**：
   - 在固定截断索引 $k \in \mathbb{N}$（截断半径 $R_k := \mathrm{truncationRadius}\ k = k + 1$，截断态 $u_k := \mathrm{cutState}\ F\ k = \chi_k F$，支撑于 $\{\forall i, |x_i| \le 2 R_k\}$）下，引入光滑正则化单粒子权：
     $$w_\varepsilon(y) := (\varepsilon^2 + |y|^2)^{s/2},\qquad p_\varepsilon(y) := (\varepsilon^2 + |y|^2)^{s/4},\qquad \varepsilon > 0.$$
   - 在 $\{|y| > 2 R_k\}$ 外施加统一光滑截断使其成为全局有界 `SmoothMultiplier`，并通过 `Fermionic/Sum.lean:123`（`SmoothMultiplier.sumSquares_apply`）组装为置换对称乘子 $W_{\varepsilon,k}(X) = \sum_{i=1}^N w_{\varepsilon,k}(x_i)$。
   - 调用 `Unconditional/RealWeightedRemoval.lean:282-295`（`weighted_commutator`）、`Variational/WeightedMass.lean:80,176`（`weightedFullDensity_delete`、`FermionMultiplier.form_weighted_packed`）与 `Variational/BindingBase.lean:372-390`（`weighted_core_coordinate`，将每个 $w_\varepsilon(x_i)$ 与 $(N-1)$-体补集能量配对，利用 $e \le E(Z, N-1)$ 精确消去全部 $e \int W_{\varepsilon,k}|u_k|^2$ 项）。
   - **动能配方与 Hardy 修正**：明确区分用于动能 Hardy 修正的平方根权 $|y|^{s/2}$（对应 $p_\varepsilon(y)$）与分母矩平方根 $|y|^{(s-1)/2}$（出现在 `FourChannelLower.lean:360`）。由复值 `Variational/BindingBase.lean:21-38`（`linear_hardy_bound`），对固定 $k$ 令 $\varepsilon \downarrow 0^+$（全在紧支撑 $\{|x_i| \le 2R_k\}$ 上由控制收敛与 `RealMollifier.lean:521 StrongL2.weighted_kinetic` 传递），完成精确配方：
     $$\frac{1}{2}\operatorname{Re}\int \nabla(|y|^s u)\cdot \overline{\nabla u} = \frac{1}{2}\int |\nabla(|y|^{s/2} u)|^2 - \frac{s^2}{8}\int |y|^{s-2}|u|^2 \ge -\frac{s^2 - 1}{8}\int |y|^{s-2}|u|^2,$$
     其中精确有理常数为 $\frac{s^2 - 1}{8} = \frac{(89/20)^2 - 1}{8} = \frac{7521}{3200}$。从而对固定 $k$ 证得加权移除不等式：
     $$\langle P_s \rangle_{u_k} \le Z \langle M_{s-1} \rangle_{u_k} + \frac{7521}{3200} \langle M_{s-2} \rangle_{u_k} + \mathcal{E}_k.$$
2. **倍增尺度相对截断误差引理（彻底绕开有限 $3.45$ 阶矩证明）**：
   - 若沿用 Stage 4 二次权的绝对误差做法，仅能得到 $|\mathcal{E}_k| \lesssim R_k^{s-2}\,\mathrm{tailMass}(F, k)$，无法仅凭 $\mathrm{tailMass} \to 0$ 推出趋零。
   - **改用相对误差与二进尺度选择**：定义单调非负量
     $$D(k) := \langle M_{s-1} \rangle_{u_k} = \sum_\sigma \int \chi_k(X)^2 M_{s-1}(X) |F_\sigma(X)|^2\,dX.$$
   - 由于 `truncationRadius k = k + 1`，精确倍增索引为 `2 * k + 1`（满足 $R_{2k+1} = 2 R_k$）。截断交换子误差 $\mathcal{E}_k$ 仅支撑在导数带 $\{R_k \le \max_i |x_i| \le 2 R_k\}$ 上；在该带上，一方面 $|\partial \chi_k| \le C_0 / R_k$、`W` 及其导数按 $R_k^s$ / $R_k^{s-1}$ 增长，另一方面 $M_{s-1}(X) \ge R_k^{s-1}$ 且 $\chi_{2k+1}(X) = 1$（`TruncationRadius.lean:128`）。故存在仅依赖 $s, N$ 的显式常数 $C_{s,N} > 0$，使
     $$|\mathcal{E}_k| \le \frac{C_{s,N}}{R_k}\,D(2k + 1).$$
   - 同时由 $\|F\|^2 = 1$ 与 `cutState_mass_tendsto`，存在 $k_0$ 使对一切 $k \ge k_0$ 有 $0 < D(k) \le N (2 R_k)^{s-1}$。因为 $s - 1 = \frac{69}{20} = 3.45 < 4 = \log_2 16$，必存在任意大的索引 $k$ 同时满足
     $$D(2k + 1) \le 16\,D(k)\qquad\text{且}\qquad \frac{16\,C_{s,N}}{R_k} < \frac{7521}{4000000} Z N^{-2/3}.$$
     （反证：若从某 $k_1$ 起沿倍增序列 $k_{j+1} = 2 k_j + 1$ 恒有 $D(k_{j+1}) > 16 D(k_j)$，则 $16^j D(k_1) < D(k_{j+1}) \le N (2^{j+1} R_{k_1})^{3.45}$，两端除以 $2^{3.45 j}$ 后左端按 $2^{0.55 j} \to \infty$，立得矛盾。）
   - 由此，在**同一个足够大的有限索引 $k$**（同时满足接缝 5A-4 的二次矩下界门槛）下，所有积分与 $\varepsilon \downarrow 0$ 极限全在固定紧集上完成，相对截断误差严格小于 $\frac{7521}{4000000} Z N^{-2/3}$，**完全无需证明原始阈值态 $F$ 具有有限 $3.45$ 阶矩**。

#### 接缝 5A-3：平移球面涂抹与三阶 Taylor 有限通道上界（`RealHPSSphere`, `RealHPSSmearing`, `RealHPSMeanField`）

为保持 Wave 1 严格零跨包耦合，`WP-5A2`（`RealHPSSphere.lean`、`RealHPSSmearing.lean`）中全部配置逐点定理均采用**显式展开的有限和**（$\sum_{i : \mathrm{Fin}\,N} \|x_i\|^{s-1}$ 与 $\sum_{i < j} (\|x_i\|^s + \|x_j\|^s)/\|x_i - x_j\|$）表述，不导入 `WP-5A1` 的 `RealHPSMoments.lean`；随后在 Wave 3 `WP-5A5`（`RealHPSMeanField.lean`）中一步改写为 `M_p` 与 `P_s` 并积分。

1. **配置逐点平移球面试探测度（`RealHPSSphere.lean`）**：
   - 对非奇异配置 $X = (x_1, \dots, x_N) \in (\mathbb{R}^3)^N$（由 `IntegratedStability.lean:34 configuration_ae_nonsingular` 知几乎处处满足 $x_i \neq 0$ 且 $x_i \neq x_j$）与任意涂抹比 $r \in (0, 1/3]$，定义以各电子位置为中心、半径为 $r |x_i|$ 的均匀球面混合概率测度：
     $$\mu_{X,r} := \frac{1}{N} \sum_{i=1}^N (\omega \mapsto x_i + r |x_i| \omega)_\# \sigma,\qquad \sigma = \texttt{sphereLaw}.$$
   - 复用 `Universal/SphereProjection.lean:14-46`、`Universal/LegendreSphere.lean:124,804,1056,1456` 与 `Universal/VariationalBridge.lean:25,333,377,834`（Funk–Hecke、Fourier 衰减、无原子性模板）。**特别说明**：既有 `Universal/VariationalBridge.lean:482`（`shell_coulomb_pair_le`）仅覆盖**同心球面与非负多项式**情形，不适用于平移双球心；因此 `RealHPSSphere.lean` 与 `RealHPSSmearing.lean` 直接证明平移球面的 Fourier 衰减界、平移点电荷核的多极 Legendre 投影及相切极限，确认 $\mu_{X,r}$ 构成合法的 `W4Ionization.Universal.CoulombTrial (89/20)`，从而由 `CertS445.beta3D_s445_ge` 与 `CoulombVariation.lean:8-33` 直接给出配置逐点下界：
     $$\beta_{89/20}^{\mathrm{3D}} \cdot N \int |y|^{s-1}\,d\mu_{X,r}(y) \le \frac{N}{2}\iint \frac{|y|^s + |z|^s}{|y - z|}\,d\mu_{X,r}(y)\,d\mu_{X,r}(z).$$
2. **三阶 Taylor 上界、精确三步相交球面单调性证明与有理余量核对（`RealHPSSmearing.lean`）**：
   - 令 $p := s/2 = 89/40 \in (2, 3)$、$U := 1 + r^2$、$t \in [-1, 1]$。对单球面径向矩，精确球面平均系数为 $M_j(r) := \frac{(1+r)^{j+2} - (1-r)^{j+2}}{2r(j+2)}$，记分母系数 $D := M_{s-1}(r)$、自能分子系数 $H := M_s(r)$（自相互作用贡献为 $\frac{H}{r} \sum_i |x_i|^{s-1}$）。
   - 因为 $2 < p < 3$，函数 $t \mapsto (U + 2rt)^p$ 的四阶导数 $16 p(p-1)(p-2)(p-3) r^4 (U+2rt)^{p-4}$ 在 $[-1, 1]$ 上**严格为负**，故三阶 Taylor 多项式在 $[-1, 1]$ 上构成**全局精确上界**（彻底省去无限二项级数与 Bernstein 认证）：
     $$(U + 2rt)^p \le U^p + 2pr U^{p-1} t + 2p(p-1) r^2 U^{p-2} t^2 + \frac{4}{3}p(p-1)(p-2) r^3 U^{p-3} t^3.$$
   - 将 $t^2 = \frac{1}{3}P_0(t) + \frac{2}{3}P_2(t)$ 与 $t^3 = \frac{3}{5}P_1(t) + \frac{2}{5}P_3(t)$ 代入，得仅含 $\ell = 0, 1, 2, 3$ 四个 Legendre 通道的精确展开：
     - **$\ell = 0$（球平均项）**：$\widetilde{H} := U^p + \frac{2}{3}p(p-1) r^2 U^{p-2}$。
       - 分母下界：$D = \frac{1}{2}\int_{-1}^1 (1+rt)^s\,dt \ge 1 + \frac{s(s-1)}{6}r^2 = 1 + \frac{2047}{800}r^2$；
       - 分子上界：由 $0 < p - 2 < 1$ 得 $U^{p-2} \le 1 + (p-2)r^2$，并对 $U^p$ 在 $x = r^2 \in (0, 1/9]$ 上应用二阶 Taylor 拉格朗日余项 $U^p \le 1 + px + \frac{p(p-1)}{2}(1 + \frac{p-2}{9})x^2$，相加得：
         $$\widetilde{H} \le 1 + \Bigl(p + \frac{2}{3}p(p-1)\Bigr)r^2 + \left[\frac{p(p-1)}{2}\Bigl(1+\frac{p-2}{9}\Bigr) + \frac{2}{3}p(p-1)(p-2)\right]r^4 = 1 + \frac{9701}{2400}r^2 + \frac{231133}{128000}r^4.$$
       - 与 $(1 + b r^2) D$ 逐次比较（$b = 89/60$）：$r^2$ 项精确相等（$\frac{89}{60} + \frac{2047}{800} = \frac{9701}{2400}$），$r^4$ 项具备严格正余量：
         $$\frac{231133}{128000} < \frac{89}{60}\cdot\frac{2047}{800} = \frac{182183}{48000}\quad\Longrightarrow\quad H \le \widetilde{H} \le (1 + b r^2) D.$$
     - **$\ell = 1$（偶极项）**：由 $t^3 = \frac{3}{5}P_1 + \frac{2}{5}P_3$ 合并 $t$ 与 $t^3$ 项，精确偶极系数为：
       $$A_1 = 2pr U^{p-1} + \frac{4}{5}p(p-1)(p-2) r^3 U^{p-3} = \frac{89}{20} r U^{49/40} + \frac{39249}{80000} r^3 U^{-31/40} > 0,$$
       系数严格为正，对 $\ell = 0, 2, 3$ 任何有理余量均无影响。
     - **相离、相切与相交双球面的锁定三步证明顺序**（对全部有序电子对 $(i, j)$，$i \neq j$）：
       1. **第 1 步（先积无权第 2 球面）**：对每个有序对 $(i, j)$，先对无权第 2 球面 $\sigma_j(z)$ 应用牛顿球壳定理：
          $$\int \frac{1}{|y - z|}\,d\sigma_j(z) = \frac{1}{\max(r|x_j|,\, |y - x_j|)} \le \frac{1}{|y - x_j|},$$
          作用于非负分子 $|y|^s \ge 0$（从而直接消除两球面重叠区域复杂的双球相交核）；随后在第 1 球面 $\sigma_i(y)$ 上将 $|y|^s = |x_i|^s (U + 2rt)^p$ 替换为上述三阶 Taylor 上界多项式。
       2. **第 2 步（对第 1 球面做有限阶 Legendre 投影）**：令 $d := |x_i - x_j| > 0$。第 1 球面 $S(x_i, r|x_i|)$ 对点电荷 $1/|y - x_j|$ 的 $\ell$ 阶 Legendre 投影给出精确径向因子 $\frac{1}{2\ell + 1}\frac{\min(r|x_i|, d)^\ell}{\max(r|x_i|, d)^{\ell + 1}}$（对 $\ell = 0, 2, 3$ 恒有 $\frac{\min(r|x_i|, d)^\ell}{\max(r|x_i|, d)^{\ell + 1}} \le \frac{1}{d}$，与球面是否相交无关）。对 $\ell = 1$ 偶极项将 $(i, j)$ 与 $(j, i)$ 对称化配对，其和为
          $$-\frac{A_1}{3 d}\bigl(f_d(|x_i|)x_i - f_d(|x_j|)x_j\bigr)\cdot(x_i - x_j),\qquad f_d(u) := u^{s-1}\frac{\min(r u, d)}{\max(r u, d)^2}.$$
       3. **第 3 步（双支连续严格单调推出对称化偶极和 $\le 0$）**：当 $r u \le d$ 时 $f_d(u) = r u^s / d^2$（$s = 89/20 > 0$），当 $r u \ge d$ 时 $f_d(u) = d u^{s-3} / r^2$（$s - 3 = 29/20 > 0$）。两支在 $r u = d$ 处连续衔接且在两支上均严格递增（从而 $u \mapsto u f_d(u)$ 亦严格递增），故向量场 $x \mapsto f_d(|x|)x$ 在 $\mathbb{R}^3$ 上单调，对每对 $\{i, j\}$ 恒有 $\bigl(f_d(|x_i|)x_i - f_d(|x_j|)x_j\bigr)\cdot(x_i - x_j) \ge 0$，对称化偶极总和 **$\le 0$**。
     - **$\ell = 2, 3$（四极与八极项）**：利用 $|P_2| \le 1$、$|P_3| \le 1$ 及上界 $\frac{\min(r|x_i|, d)^\ell}{\max(r|x_i|, d)^{\ell + 1}} \le \frac{1}{d}$，其对非对角项 $(1 + a r^2)$ 的系数贡献分别至多为：
       $$c_{\ell=2} = \frac{4}{15}p(p-1)\Bigl(1 + \frac{p-2}{9}\Bigr),\qquad c_{\ell=3} = \frac{8}{315}p(p-1)(p-2),$$
       两者之和严格小于 $a - b = \frac{184147}{80000} - \frac{89}{60}$，精确余量为：
       $$(a - b) - (c_{\ell=2} + c_{\ell=3}) = \frac{2317}{40000} > 0.$$
   - 合并四通道即得配置逐点均值场不等式（对所有非奇异 $X$ 与 $0 < r \le 1/3$）：
     $$\beta_{89/20}^{\mathrm{3D}}\,N\,\sum_{i=1}^N |x_i|^{s-1} \le (1 + a r^2)\,\sum_{1\le i<j\le N}\frac{|x_i|^s + |x_j|^s}{|x_i - x_j|} + \frac{1 + b r^2}{r}\,\sum_{i=1}^N |x_i|^{s-1}.$$
3. **固定截断态积分导出 `meanfield`（`RealHPSMeanField.lean`，Wave 3）**：
   - 将上述展开有限和一步改写为 `WP-5A1` 定义的 `M_{s-1}` 与 `P_s`。对接缝 5A-2 选定的同一截断态 $u = \mathrm{cutState}\ F\ k$，定义 $A_k := \frac{\langle P_s \rangle_u}{\langle M_{s-1} \rangle_u}$（分子分母共享质量因子，无需重归一化；由 `BindingNuclearSum.lean:71-97` 与紧支撑保证可积且分母严格为正）。将配置逐点不等式乘以 $\sum_\sigma |u_\sigma(X)|^2$ 并全空间积分、除以 $\langle M_{s-1} \rangle_u$，即对一切 $r \in (0, 1/3]$ 得到 `HPSAtomInputS445.meanfield`。

#### 接缝 5A-4：氢原子填壳下界与三次切线二次矩比（`RealHydrogen{Radial,Angular,Gap,Filling}`, `RealHPSKinetic`）

本接缝彻底绕开尖锐 Lieb–Thirring 不等式的形式化，将最重的分析输入归结为经典氢原子单粒子谱填壳下界：

1. **氢原子全角动量填壳下界（拆分为 Wave 1 双路并行 `WP-5A3a`/`WP-5A3b` + Wave 2 `WP-5A3c`）**：
   - 目标不等式：对任意归一化反对称 $N$-电子 `SobolevFermion` 态与任意 $\lambda > 0$，证明
     $$T - \lambda U \ge -C_H \lambda^2 N^{1/3},\qquad C_H := \frac{11449}{10000} > (3/2)^{1/3} \approx 1.144714.$$
   - 证明结构与并行解耦：
     - **径向谱（`WP-5A3a`：`RealHydrogenRadial.lean`，Wave 1）**：对任意角动量 $\ell \in \mathbb{N}$ 与主量子数 $n \ge \ell + 1$，通过拉盖尔径向波函数与阶梯/因式分解算子建立单粒子径向哈密顿量在 $n$ 层以上的精确能级 $-\lambda^2 / (2 n^2)$ 与剩余谱隙下界；与角向模块 100% 独立。
     - **球谐完备性（`WP-5A3b`：`RealHydrogenAngular.lean`，Wave 1）**：建立 $L^2(\mathbb{S}^2)$ 球谐函数正交完备分解、角向通道分解、通道维数 $2\ell + 1$ 及主量子数 $n$ 的总双自旋容量 $2\sum_{\ell=0}^{n-1}(2\ell+1) = 2 n^2$；与径向模块 100% 独立。
     - **单体物理谱隙与 Pauli 填壳下界（`WP-5A3c`：`RealHydrogenGap.lean` → `RealHydrogenFilling.lean`，Wave 2）**：
       - `RealHydrogenGap.lean` 合并 `WP-5A3a` 与 `WP-5A3b`，建立三维 $H^1(\mathbb{R}^3)$ 物理单粒子谱隙（排除前 $m$ 个满壳层后下界 $\ge -\lambda^2 / (2(m+1)^2)$）并作 $\lambda$-缩放。
       - `RealHydrogenFilling.lean` 复用 `Unconditional/RealPauliOccupation.lean:16-39,600-691` 的单体切片、Parseval 与 `finite_slice_pauli`（`:600-605`）。**接口衔接显式预算**：由于 `finite_slice_pauli` 要求 `FormVector (n+1)` 具有连续代表（`hc : ∀ s, Continuous (u.value s)`）且给出**单坐标**投影占据上界 `≤ formMass u / N`（从而对 $m$ 个正交轨道单坐标占据 `≤ (m / N) * formMass u`），`RealHydrogenFilling.lean` 显式包含三步桥接：（i）借助 `RealMollifier.lean` 用光滑紧支撑反对称态逼近一般 `SobolevFermion u`；（ii）对连续代表逐坐标应用 `finite_slice_pauli` 并对全部 $N$ 个坐标 $i : \mathrm{Fin}\,N$ 求和，得到总占据上界 `≤ m * formMass u`（即每轨道总占据 $\le 1$）；（iii）取 Sobolev $H^1$ 极限传回一般 `SobolevFermion u`。最后结合满壳层总容量 $N_m = \frac{m(m+1)(2m+1)}{3}$、总能量 $-m\lambda^2$ 及未满末层分段线性插值与立方根凹性，证得 $E_{\mathrm{fill}}(N) \ge -(3/2)^{1/3}\lambda^2 N^{1/3} \ge -C_H \lambda^2 N^{1/3}$。
   - **外部只读参考蓝本与零污染重建策略**：外部 Apache-2.0 仓库 `formalchem-pde-lean`（HEAD `28973c0`，与此前记录在所引 3 文件上完全一致，Lean 4.36.0）中的 `FormalChemPDE/OpenR3/Hydrogenic{Gap,Shells,Completeness}.lean` 已含 `hydrogenic_pauli_lower`（`HydrogenicGap.lean:2959`，其中 `:2948` 为 `hydrogenic_pauli_lower_succ`）、`hydrogenic_gap_physical_H1`（`:3587`）、`HydrogenicShells.lean:25,2984` 与 `HydrogenicCompleteness.lean:287,1375,1729` 的完整证明蓝本。由于其工具链为 Lean 4.36.0 + TauCeti，Stage 5 **绝不修改本仓 `lakefile.toml` 或引入外部依赖**，而是将上述文件作为**只读数学蓝本**，在 `Unconditional/RealHydrogen*.lean` 中面向本仓 Lean `4.34.1` 的 `Space`、`FormVector`、`SobolevFermion` 与 `RealPauliOccupation` 独立自包含重建。
2. **Virial 与三次切线推出截断二次矩下界及高阶矩比（`RealHPSKinetic.lean`）**：
   - 将 $\lambda = 2Z/3$ 代入氢填壳下界，并结合接缝 5A-1 的 Virial 恒等式 $2T + V = ZU$（即 $T = \frac{Z}{2}U - \frac{1}{2}V$），立即消去 $T$ 得到：
     $$\frac{Z}{3} U + V \le \frac{8}{9} C_H Z^2 N^{1/3}.$$
   - 对主区域 **$N \ge 9$ 且 $N > Z$**（由 $Z, N \in \mathbb{N}$ 得 $N - 1 \ge Z$），设特征尺度与截断态 $u = \mathrm{cutState}\ F\ k$ 的质量、二次矩为：
     $$L := \frac{150}{229}\frac{N^{2/3}}{Z},\qquad m := \|u\|^2,\qquad S_2 := \langle M_2 \rangle_u.$$
   - **反证 $S_2 > N m L^2$**：假设 $S_2 \le N m L^2$。应用初等三次切线不等式（对一切 $t, d > 0$，由 $(t - d)^2(t + 2d) \ge 0$ 立得）：
     $$\frac{1}{t} \ge \frac{3}{2d} - \frac{t^2}{2 d^3}.$$
     - 核吸引项取 $d = L$，积分得 $U_u \ge \frac{3}{2L} N m - \frac{1}{2 L^3} S_2 \ge \frac{N m}{L}$；
     - 电子排斥项取 $d = \frac{3}{2}L$，结合拉格朗日恒等式 $\sum_{1\le i<j\le N}|x_i - x_j|^2 = N\sum_{i=1}^N |x_i|^2 - \bigl|\sum_{i=1}^N x_i\bigr|^2 \le N M_2(X)$，积分得：
       $$V_u \ge \frac{N(N-1)}{2}\cdot\frac{m}{L} - \frac{N S_2}{2 (3L/2)^3} \ge \frac{N m}{L}\Bigl(\frac{N-1}{2} - \frac{4N}{27}\Bigr) \ge \frac{Z N m}{3 L}$$
       （最后一步由 $N \ge 9 \implies \frac{N-1}{2} - \frac{4N}{27} = \frac{19 N - 27}{54} \ge \frac{N-1}{3} \ge \frac{Z}{3}$ 成立）。
     - 因 $0 \le \chi_k^2 \le 1$，有 $U_u \le U$ 且 $V_u \le V$，代入 Virial-填壳组合界得：
       $$\frac{2}{3}\cdot\frac{229}{150}\,m\,Z^2 N^{1/3} = \Bigl(\frac{Z}{3}\frac{Nm}{L} + \frac{ZNm}{3L}\Bigr) \le \frac{8}{9}\cdot\frac{11449}{10000}\,Z^2 N^{1/3}.$$
     - 消去 $Z^2 N^{1/3} > 0$，在 $m = 1$ 时左端严格超过右端精确余量：
       $$\frac{2}{3}\cdot\frac{229}{150} - \frac{8}{9}\cdot\frac{11449}{10000} = \frac{229}{225} - \frac{11449}{11250} = \frac{1}{11250} > 0.$$
     - 由 `RealWeightedRemoval.lean` 的 `cutState_mass_tendsto`（$m = \|u_k\|^2 \to 1$），存在 $k_{\mathrm{mom}}$ 使对一切 $k \ge k_{\mathrm{mom}}$ 必有 **$S_2 > N m L^2$**。
   - **二次矩推出 $(s-2)/(s-1)$ 矩比与严格动能余量**：
     - 对一切 $t \ge 0$ 与 $s = 89/20$，证初等逐点不等式（分 $t \in [0, 1]$ 与 $t \ge 1$ 两支比较 $t^{s-2}$ 与 $(1+t)/2$）：
       $$t^{s-2} - t^{s-1} \le \frac{1 - t^2}{2}.$$
     - 令 $t = |x_i| / L$ 对 $i$ 求和并在 $u_k$ 上积分，由于 $S_2 > N m L^2$ 使右端积分 $\frac{1}{2}(N m - S_2 / L^2) < 0$，立得：
       $$\frac{\langle M_{s-2} \rangle_{u_k}}{\langle M_{s-1} \rangle_{u_k}} \le \frac{1}{L} = \frac{229}{150} Z N^{-2/3}.$$
     - 乘以接缝 5A-2 的 Hardy 系数 $\frac{7521}{3200}$：
       $$\frac{7521}{3200}\cdot\frac{229}{150} = \frac{574103}{160000} < \frac{448753}{125000} = k_{\mathrm{HPS}},$$
       留出严格正余量：
       $$k_{\mathrm{HPS}} - \frac{574103}{160000} = \frac{7521}{4000000}\quad\Longrightarrow\quad \text{可用相对截断误差预算} = \frac{7521}{4000000} Z N^{-2/3}.$$
     - 在 $k \ge k_{\mathrm{mom}}$ 中按接缝 5A-2 选取满足相对截断误差 $< \frac{7521}{4000000} Z N^{-2/3}$ 的二进索引 $k$，即得严格 `kinetic_bound`：$A_k < Z + \frac{448753}{125000} Z N^{-2/3}$。
3. **小粒子数分支（$N \le Z$ 或 $N \le 8$）的精确闭合（`RealHPSMain.lean`）**：
   - **主定理直接闭合路径**：对 `real_fermion_ionization_s445_Z1`：
     - 若 $N \le Z$，因 $\frac{100000}{94807} > 1$ 且 $\frac{34}{5} Z^{1/3} > 0$，结论 $(N : \mathbb{R}) < \frac{100000}{94807} Z + \frac{34}{5} Z^{1/3}$ 平凡成立；
     - 若 $N \le 8$，结合无条件 `real_lieb_bound`（$N < 2Z + 1$）：当 $Z = 1$ 时 $N \le 2 < \frac{100000}{94807} + \frac{34}{5} \approx 7.8548$；当 $Z \ge 2$ 时 $\frac{100000}{94807} \cdot 2 + \frac{34}{5}\cdot 2^{1/3} > 2.109 + 8.567 > 10.67 > 8 \ge N$，直接由数值算术闭合！
     - 若 $N \ge 9$ 且 $N > Z$，构造真实物理见证 `HPSAtomInputS445 (Z : ℝ) N (beta3D (89/20)).toReal A_k` 并调用既有 `Universal.fermion_ionization_s445_Z1_of_beta3D`。
   - **可选全范围结构实例化**：若同时提供辅助定理 `real_hps_atom_input_s445`，须区分 $N = 0$ 与 $N \ge 1$（因在 Lean 中 `(0 : ℝ) ^ (-(2 : ℝ) / 3) = 0`，此时 `kinetic_bound` 退化为 `A < Z`）：
     - $N = 0$：取代数见证 **`A = 0`**（由 $Z \ge 1$ 得 $0 < Z$，且 `meanfield` 为 $0 \le (1 + b r^2)/r$ 平凡成立）；
     - $1 \le N \le Z$：取代数见证 **`A = Z`**（此时 $N^{-2/3} > 0$，满足 $Z < Z + k_{\mathrm{HPS}} Z N^{-2/3}$）；
     - $Z < N \le 8$：取代数见证 **`A = N - 1`**（利用已证 $\beta \le 4769/5000$ 与 $N \le 2Z$ 逐项验证）。

### 2.3 Track 5A 完整 14 模块清单与七工作包划分

| 工作包 | 波次 | 新增 Lean 模块（全部位于 `lean/W4Ionization/Unconditional/`） | 核心交付内容 | 预计行数 |
|---|---|---|---|---:|
| **`WP-5A1`** | Wave 1 | `RealHPSMoments.lean`<br>`RealHPSPowerMultiplier.lean`<br>`RealHPSPowerRemoval.lean`<br>`RealHPSCutoff.lean` | 配置矩 $M_p$ 与对势 $P_s$ 可积性；正则化实幂乘子 $w_\varepsilon, p_\varepsilon$ 与平方和组装；Hardy $\frac{7521}{3200}$ 修正与固定截断加权移除；倍增尺度相对误差 $<\frac{7521}{4000000} Z N^{-2/3}$ 存在性 | 1,800–3,100 |
| **`WP-5A2`** | Wave 1 | `RealHPSSphere.lean`<br>`RealHPSSmearing.lean` | 展开有限和表述（零依赖 `WP-5A1`）：平移球面测度 $\mu_{X,r}$、平移 Fourier 衰减、点电荷多极投影与 `CoulombTrial (89/20)`；三阶 Taylor 四通道、精确三步相交球面偶极单调性与配置逐点均值场不等式 | 1,350–2,300 |
| **`WP-5A3a`** | Wave 1 | `RealHydrogenRadial.lean` | 全角动量 $\ell \in \mathbb{N}$ 径向氢谱与拉盖尔阶梯/因式分解下界（与 `WP-5A3b` 100% 独立） | 1,400–2,600 |
| **`WP-5A3b`** | Wave 1 | `RealHydrogenAngular.lean` | $L^2(\mathbb{S}^2)$ 球谐完备性、角向通道分解与 $2n^2$ 壳层容量（与 `WP-5A3a` 100% 独立） | 1,400–2,600 |
| **`WP-5A3c`** | Wave 2 | `RealHydrogenGap.lean`<br>`RealHydrogenFilling.lean` | 合并 `WP-5A3a` + `WP-5A3b` 得三维 $H^1$ 单体谱隙；光滑紧支撑逼近 + 复用 `RealPauliOccupation.finite_slice_pauli` 全 $N$ 坐标求和 + Sobolev 极限，证得 $T - \lambda U \ge -\frac{11449}{10000}\lambda^2 N^{1/3}$ | 1,900–3,700 |
| **`WP-5A4`** | Wave 3 | `RealHPSGroundVirial.lean`<br>`RealHPSKinetic.lean` | 阈值基态选取（先经 `H_graph` 自配对证 `formEnergy = energy` 再调 `quantum_ground_form_equation`）与复用 `dilateForm_*`（除 $c^{3N}$ + $c \leftrightarrow c^{-1}$）得精确 Virial $2T + V = ZU$；三次切线二次矩下界 $S_2 > N m L^2$（余量 $1/11250$）与严格 `kinetic_bound` | 650–1,200 |
| **`WP-5A5`** | Wave 3 | `RealHPSMeanField.lean`<br>`RealHPSMain.lean` | 将 `WP-5A2` 展开有限和改写为 `M_p`/`P_s` 并对截断态 $u_k$ 积分得 `meanfield`；小 $N$ 分支闭合、导出 $2 \le N$ 衔接 `energy_eq_threshold_of_not_hasEigen` 与两条无条件最终主定理 | 400–750 |
| **Track 5A 合计** | **Wave 1–3** | **14 个新增模块** | **全体正整数 $Z \ge 1$ 100% 无条件 $s = 4.45$ 普适电离界** | **约 8,900–16,250 行** |

---

## 3. 必达主线 Track 5C-Kernel：100% 纯内核消除 `hTree` / `replay_li5_exact.py`

### 3.1 目标纯内核主定理签名（零 `hTree`、零 `native_decide`）

在 `lean/W4Ionization/Unconditional/Li5PureMain.lean` 中，彻底消除 `LithiumDianion/Li5Main.lean:24-49` 的外部树检验前提 `(tree : Li5Tree) (hTree : checkLi5Tree tree = true)`，直接导出两条纯内核主定理（不修改任何基线 `LithiumDianion/*.lean` 文件）：

```lean
theorem W4Ionization.Unconditional.li5_geometry_pure_kernel
    (r : W4Ionization.LithiumDianion.Index → ℝ)
    (hm : Monotone r) (h0 : ∀ i, 0 ≤ r i) :
    W4Ionization.LithiumDianion.AngularFibreBound r (77 / 2)

theorem W4Ionization.Unconditional.lithium_ionization_bound_le_four_pure_kernel
    (M : W4Ionization.LithiumDianion.LithiumSpectralModel) :
    ∀ N : ℕ, 5 ≤ N → M.E N = M.E (N - 1) ∧ ¬ M.HasEigenLeThreshold N
```

- **证明衔接（零修改基线）**：`LithiumDianion/Li5Model.lean:39-46` 中的 `M.weighted_removal` 直接接受 `(∀ r : Index → ℝ, Monotone r → (∀ i, 0 ≤ r i) → AngularFibreBound r G)`，不依赖原 `checkLi5Tree` 谓词！因此 `Li5PureMain.lean` 只需将 `li5_geometry_pure_kernel` 直接传入 `M.weighted_removal`（配合既有 `li5S0_valid`、`li5S1_valid`、`li5S2_valid`、`li5P0_valid`、`li5_effective_angular`）闭合 $N = 5$，并与 `lithium_ionization_bound_le_five M N` 合并闭合 $N \ge 6$。
- **全域覆盖**：`li5_geometry_pure_kernel` 在 $r_4 \le 700$（$[0, 700]^5$ 有序根盒）调用纯内核验证的完整混合树定理 `li5_pure_tree_root_ok`，在 $r_4 > 700$ 复用既有 `LithiumDianion/Li5Tail.lean:51` 的 `li5_geometry_tail`（与 `LithiumDianion/Li5Tree.lean:41` 的尾区调用方式完全一致），从而覆盖全部有序非负五半径构型。

### 3.2 `Probe-5C` 实测基准与 `GO` 架构依据

Wave 0 `Probe-5C`（`probes/stage5_li5_sos_probe/results.json` 与 `integer50Batch.log`）已完成真实 Lean 4.34.1 `decide +kernel` 标定并给出明确 `GO` 判定：

| 指标 | Stage 3/4 `packed50` 基线 | Stage 5 `integer50`（384-bit Kronecker 纯 `Init` 核） | 改进幅度 / 门槛 |
|---|---:|---:|---|
| 切片叶数（22,621 原叶 / 412 根） | 5,078（Stage 4 割线合并） | **3,431**（LP 重拟合 + 精确张量 Bernstein，压缩率 **84.83%**） | 较原叶缩减 $6.59\times$ |
| 单 `p12` 张量叶 CPU 耗时 | `3.2248 s/leaf` | **`0.3076 s/leaf`**（墙钟 `0.2978 s/leaf`，`max_rss = 814,672 KiB`） | **`10.48×` 加速**（较本地 `old10` 提速 `7.32×`） |
| 单 `p12` 张量叶 `.olean` 体积 | `136,508 B/leaf` | **`3,623.2 B/leaf`**（源码 `1,164 B/leaf`） | **`37.68×` 缩小**（较本地 `old10` 缩小 `42.44×`） |
| 全切片 2,633 张量叶精确扫描 | — | `overflow_pairs=0`, `pair_failure=0`, `scalar_failure=0`, `max_bound_bits=337 < 383` | 46-bit 防进位安全余量，`minslack = 1.699e-5` |
| 全树 107,964 叶外推总叶数 | 24,338 叶 | **16,516 叶**（`p12_tensor=12,449`, `p1_gram=2,632`, `p12_legacy=686`, `outer=448`, `triangle=301`, `16,515` 分裂） | — |
| 全树 8 槽并行墙钟预测 | `195.09 min`（Stage 4） | **`16.32 min`**（32 均衡分片均值 **`~243.83 s/shard`**；压力测试 `32.06 min`；2,000 次重抽 95% 区间 `[14.41, 18.17] min`；总 CPU `2.20 h`） | 远低于 `< 60 min` 门槛 |
| 全树 `.olean` 体积预测 | `2.642 GiB`（Stage 4） | **`0.245 GiB`**（压力测试 `0.292 GiB`，32 分片均值 `~7.8 MiB/shard`） | 远低于 `< 2 GiB` 门槛 |
| 实测公理足迹（`integer50Batch.log`） | — | `#print axioms ok0` = **`[propext]`**（零 `native_decide`） | 纯内核通过 |

同时，`Probe-5C` 已对 Putinar 8 次 SOS SDP（52 根切片，缩减至 288 叶 / 89.71%，预计全树约 11,109 叶）给出 `NO-GO`（不足以压至 5,000–7,000 叶且引入 35+20+20+20 Gram 矩阵校验复杂度），故 **Track 5C-Kernel 明确不采用 Putinar SOS**，完全走更简洁快速的 384-bit Kronecker 整数张量 + 少量遗留叶混合树路线。

### 3.3 384-bit Kronecker 整数核、自包含 Mathlib 完备桥接与均衡小子树装箱分片

#### WP-5C1：纯 `Init` 反射核与 100% 自包含 Mathlib 完备性桥接（2 模块）

> **强制隔离约束（关闭 P0-1）**：`Li5FastCore`、`Li5FastSound`、`Li5FastProto` 均被排除在 `scripts/audit_all_w4.py:18 PROTOTYPES` 中且 `.build/` 内不存在对应 `.olean`。因此 **`Li5PureCore.lean` 与 `Li5PureSound.lean` 严禁导入任何 `Li5Fast*` 模块**；二者 100% 自包含，只允许导入正式主库模块（`Li5Box`、`Li5BartaForm`、`Li5Leaf`、`Li5Tree`、`Li5Tail`、`Li5Model` 等）。

1. **`Unconditional/Li5PureCore.lean`（严格 `import Init` — 零 Mathlib 导入、零原型导入）**：
   - **极低编译内存**：因不加载 6.2 GiB `Mathlib.olean`，50 叶探针实测单进程仅 `~0.55–0.81 GiB`；后续 32 个满额混合分片（408–567 叶）实际编出 `VmHWM` 为 `1.937–2.372 GiB`（峰值 `Shard27` `2,487,440 KiB`，`RssAnon 1.526–1.956 GiB`），远低于 `11 GiB / 4 GiB` 警戒线。
   - **384-bit Kronecker 打包张量检验器 `checkSeg`**：
     - 64-bit zigzag 整数解码 `readZ` 提取盒端点 $(l_i, h_i)$、Barta 边权 $K_{ij}$、平移 $s_i$、30 个平面系数 $(u_k, y_k, m_k)$ 与偶极/四极 Gram 因子 $U, V$；以公共分母 $d, W$ 规约后用 `Nat.gcd` 约分，全程纯 `Int` 运算。
     - 对角向双分箱区间 $[a/512, z/512] \subset [-1, 1]$，构造度 $(4, 4, 5)$ 齐次三元 Bernstein 多项式：
       $$F = \bigl((2n + 5r^2) q w^2\bigr)^2 w - 4 D P^2,$$
       通过 Kronecker 代换 $X = B$、$Y = B^5$、$T = B^{25}$（基数 $B = 2^{384}$，共 $5 \times 5 \times 6 = 150$ 个 384-bit 槽位，总宽 57,600 bit，符号掩码 `mask = ((1 <<< 57600) - 1) / (B - 1) <<< 383`）将全部 150 个 Bernstein 系数打包进单个大整数。
     - **显式防进位守卫**：先以绝对值三角不等式算出全部 150 项系数的统一上界 `bound` 并检验 `decide (bound < (base : Int) / 2)`（即严格 $< 2^{383}$，切片实测最大仅 337 bit），再以单次位运算 `(((F + mask).toNat &&& mask) == mask)` 同时判定全部 150 个 Bernstein 系数非负。
     - 配合 1,024 分箱贪心连续覆盖 `cover` 覆盖完整角区间 $[-1, 1]$。
   - **一维径向精确整数下界 `lower`**：使用 $10^{12}$ 网格下界与 16 段精确有理 `screenCells`、2 组 `moments`（`b_0 = 23/20, d_0 = 22189/6250, λ_0 = 2407/10000`；`b_1 = 2, d_1 = 126409/200000, λ_1 = 5161/10000`），通过通分整数二次函数极小值判定覆盖端点与驻点。
   - **独立纯 `Init` 盒与纯净混合树检查器 `PureBox` / `MixedLeaf` / `MixedTree` / `checkMixedTreeAt`**：因正式 `Li5Box`（`LithiumDianion/Li5Box.lean:1`）依赖 Mathlib，故在 `Li5PureCore.lean` 内定义纯 `Init` 盒类型 `PureBox`（5 维有理区间 `Int/Nat`）及其 `pureNormalize`、`pureChild` 操作；`MixedTree` 仅含 5 类实际叶（`tensorP12`、`legacyP12`［含百万网格回退，应对 `~686` 残余叶］、`p1Gram`、`triangle`、`outer`）与二元分裂节点 `.split axis cut lower upper`，`checkMixedTreeAt : PureBox → MixedTree → Bool` 全程仅依赖 `Init`；**彻底废弃任何 `.externalBox` 占位叶构造器**。
2. **`Unconditional/Li5PureSound.lean`（100% 自包含，仅导入 `Li5PureCore`、Mathlib 与正式主库 `LithiumDianion.{Li5Box,Li5BartaForm,Li5Leaf,Li5Tree,Li5Tail}`）**：
   - **盒桥接引理（`toLi5Box`）**：自包含定义 `toLi5Box : PureBox → Li5Box`，并证明 `toLi5Box_normalize` 与 `toLi5Box_child` 精确保持 `Li5Box` 的归一化与子盒分裂语义。
   - **定理 1（Kronecker 防进位提取引理）**：证明对任意 150 维整数向量 $c_\alpha$，若每槽 $|c_\alpha| < 2^{383}$（或 $\sum_\alpha |c_\alpha| < 2^{383}$），则 `(((∑ c_α B^α + mask).toNat &&& mask) == mask) = true` 蕴含 $\forall \alpha,\, 0 \le c_\alpha$。
   - **定理 2（三元齐次 Bernstein 闭盒非负性与单向充分性）**：由全部 150 个 Bernstein 系数 $\ge 0$ 推出多项式 $F(x, y, t) \ge 0$ 在完整闭盒 $[l_i/d, h_i/d] \times [l_j/d, h_j/d] \times [a/512, z/512]$ 上处处成立（显式涵盖闭边界与退化点 $l = h$），进而作为**单向充分条件**推出目标单侧角向对势不等式（平方形式上的 $F \ge 0$ 严格强于目标单侧角向不等式，非等价关系）。
   - **定理 3（角覆盖、一维整数下界与混合叶语义）**：证明 `cover` 完整覆盖 $[-1, 1]$、`lower` 忠实蕴含 `li5Screen` 与双 `li5Moment` 下界、GCD 约分与整数 Barta/Gram 运算与实数 `BartaField.Admissible` 及 `bartaPotential` 精确对齐，并将全部 5 类混合叶统一归约至 `LithiumDianion.FibreBound r (77/2)`（经 `.toAngular` 导出 `AngularFibreBound r (77/2)`）。
   - **定理 4（逐子盒完备性定理 `checkMixedTreeAt_sound`）**：对任意纯 `Init` 子盒 `box : PureBox` 与不含占位叶的完整混合子树 `tree : MixedTree`，证明
     `checkMixedTreeAt box tree = true → ∀ r, Monotone r → (toLi5Box box).Mem r → AngularFibreBound r (77 / 2)`
     （内部归结自 `FibreBound r (77 / 2)` 并经 `.toAngular` 转换），直接支持多个独立子盒定理按 `W4Ionization.LithiumDianion.li5Box_child_cover`（`LithiumDianion/Li5Box.lean:37-40`）零缝隙拼接至 `Li5Box.root = [0, 700]^5`。

#### WP-5C2：全树小子树均衡装箱导出、强制单分片标定核验与并行内核编译

1. **原始树极度不均衡诊断与小子树装箱切分（`probes/stage5_li5_sos_probe/export_full_tree.py` + `scripts/gen_li5_pure_shards.py`）**：
   - 经结构实测，原始 `probes/li5_p2_breakthrough/li5_geometry_final.json`（107,964 叶）高度偏斜：若仅在顶层切出 32 棵子树，最大单棵子树即含 **`87,580 / 107,964`** 叶（占比 > 81%），直接按顶层子树分片将严重破坏并行负载均衡。
   - 因此，确定性离线生成器 `probes/stage5_li5_sos_probe/export_full_tree.py`（产出汇总摘要 `probes/stage5_li5_sos_probe/full_tree_summary.json`）先在完整 107,964 叶树上执行 LP 平面重拟合 + 精确度 $(4,4)$ 径向 Bernstein 检验 + 贪心 1,024-bin 角覆盖 + 遗留叶百万网格回退，输出约 **16,515–16,516** 叶的压缩混合树并完成 100% 精确有理自检（`overflow_pairs = 0`, `pair_failure = 0`, `scalar_failure = 0`, `minslack > 0`）；随后**先递归将压缩树切分为大量小型子树（每子树 `≤ 50–100` 叶）**，再按 CPU 负载权重（`p12_legacy` ~`7×`、`p1_gram` ~`2×`、`p12_tensor` `1×`）执行多子树贪心装箱（bin-packing），将多个小子盒装入 **$K$** 个均衡分片（$K \in [16, 32]$，默认 $K = 32$，每分片约 516 叶、平均编译墙钟 **`~243.83 s`**［约 4.06 分钟］、8 槽总墙钟 **`~16.32 min`**、单分片 `.olean` 约 `7.8 MiB`、总 `.olean` `0.245 GiB`）。
   - `scripts/gen_li5_pure_shards.py` 依据装箱清单生成全部 Lean 源文件：
     - `lean/W4Ionization/Unconditional/Li5Cert/Shard01.lean` … `ShardK.lean`（每分片仅 `import W4Ionization.Unconditional.Li5PureCore`，零 Mathlib 导入；分片内对其装箱的每个小子盒 `j` 以 `decide +kernel` 独立证明 `checkMixedTreeAt box_{XX,j} tree_{XX,j} = true`［`box_{XX,j} : PureBox`］或等价合取列表定理，供上游经 `checkMixedTreeAt_sound` 逐子盒提取 `∀ r, Monotone r → (toLi5Box box_{XX,j}).Mem r → AngularFibreBound r (77 / 2)`）。
     - `lean/W4Ionization/Unconditional/Li5PureTree.lean`：导入 `Li5PureSound` 与全部 $K$ 个分片，从各分片提取全部独立子盒定理，并严格沿顶层骨架分裂路径逐节点调用 `W4Ionization.LithiumDianion.li5Box_child_cover`（`Li5Box.lean:37-40`），零遗漏、零占位叶地向上拼接为 `li5_pure_tree_root_ok : ∀ r, Monotone r → Li5Box.root.Mem r → AngularFibreBound r (77 / 2)`。
     - `lean/W4Ionization/Unconditional/Li5PureMain.lean`：组合 `li5_pure_tree_root_ok` 与 `LithiumDianion/Li5Tail.lean:51` 的 `li5_geometry_tail`，证出 `li5_geometry_pure_kernel` 与 `lithium_ionization_bound_le_four_pure_kernel`。
2. **强制单满额分片标定核验（扇出前置条件）**：
   - 在 `WP-5C2` 启动全量 $K$ 分片并行编译之前，**必须先单独编译 1 个真实满额混合分片**（约 516 叶，包含真实比例的 `p12_tensor`、`p1_gram`、`p12_legacy`、`outer`、`triangle` 叶），以 `/usr/bin/time -v` 与 `/proc/<pid>/status` 实测其 `RssAnon`、`VmHWM`、单分片墙钟与 `.olean` 体积。
   - 若实测单分片满足 `RssAnon < 4 GiB`（`VmHWM < 11 GiB`）且按 8 槽外推全量墙钟 `< 60 min`，方可放行全量 $K$ 分片扇出；否则先在 `gen_li5_pure_shards.py` 中调整分片数 $K$（或子树上限）重新标定至严格满足预算后再扇出。
3. **显式模块参数并行编译纪律（严禁 Wave 2 期无参编译）**：
   - Wave 2 期间 `WP-5A3c` 与 `WP-5C2` 并行运行，**严禁在 `WP-5C2` 内调用无参 `python3 -B scripts/build_unconditional.py`**（避免误编 `WP-5A3c` 尚在编辑中的半成品文件）。
   - **审计内存与速度保证**：每分片仅暴露少量顶层定理且全树总 `.olean` 仅 `~0.245 GiB`，`scripts/audit_all_w4.py` 的全环境 `collectAxioms` 仅增加少量只读映射页，远低于 `RssAnon < 4 GiB`（`VmHWM < 11 GiB`）上限。

---

## 4. Track 5B、Track 5D 与 `MultiscaleScreeningInput` 的诚实边界与定量资产整合

### 4.1 Track 5B（$\mathrm{He}^-$ 尖锐 $N_c(2) = 2$）：Wave 0 `Probe-5B` 已完工核验与诚实延后

- **`Recon-5B` 工程规模评估**：在 `Unconditional/` 上无条件证明 `real_he_exact_Nc_eq_two` 预计需 **14 个新模块、约 23,500–41,500 行**（远超既有整个 `Unconditional/` 13,871 行体量）。
- **已完工的 Wave 0 `Probe-5B` 精确有理核验结果（`probes/stage5_he3_verify_probe/results.json`，256-bit `gmpy2` + `python-flint` Arb 外包区间，验证全程无优化器）**：
  1. **中性氦 22 项多指数 Hylleraas 试探态验证 `GO`（成功消除外部 Bazley 下界依赖）**：
     - 精确 Rayleigh 商能量：**`-2.903723928250691 Ha`**（区间 `[-29037239282506911/10^16, -2903723928250691/10^15]`）；
     - 残差方差：**`0.0000056794`**（区间 `[14198527183229/2.5e18, 56794108732917/10^19]`，残差范数 `~0.00238315`）；
     - 仅依赖无外部假设的裸分隔符 `-5/2`（丢弃电子排斥得 $h(1)+h(2)$ 与 1s² 独一基态），Temple 下界达 **`-2.903738 Ha`**（`sufficient_rounded_floor = -1451869/500000`），严格高于外部 `bazleyFloor = -14518737/5000000 = -2.9037474 Ha`（正余量 `~9.404e-6 Ha`）；
     - 相位对齐基态 $L^2$ 距离 **`≤ 3/500`**（裸分隔符 `-5/2` 下；若使用条件较尖分隔符 `-35/16` 则为 `≤ 1/300`）。
  2. **单指数 22 维 4 次 Hylleraas 空间被严格排除**：
     - `conventional_quartic`（22 维，68 条二进路径，340 个系数矩阵，严格正定）证明：在 `-35/16` 分隔符下，没有任何公共指数 $t$-偶 4 次 Hylleraas 函数能借 Temple 下界达到 `-14518737/5000000`。
  3. **激发密度矩压缩顺序辨析**：
     - 同坐标投影 $r^2$ 矩 $\langle Q_1 r_1^2 Q_1 \rangle$ 的严格下界已超过 `41/500`（`~0.10528`），而异坐标投影矩 $\langle Q_1 r_2^2 Q_1 \rangle$ 上界 `< 41/500`（`~0.06000`），二者不可互换。
  4. **Liang §7 连续逆二次型状态为 `partial` → Stage 5 `NO-GO`（现有证据下 Stage 6 亦 `NO-GO`）**：
     - 全部标量界（$\theta \le 48/67$、$\eta$ 移位 `-9269/3200`、受限径向 Schur 补 `passed = true`、角向 `5/21 < 6/25`）均已核验通过；
     - 但离线证据中缺失 Liang v2 §§4–8 原文，且连续型 $C[\eta] = q[\eta] - \|\eta\|^2/200$ 在 $K \cap H^1$ 上的正定性以及 (6.14)–(7.6) 的逆二次型控制不等式（含奇宇称修正系数 `1/20`）均无法由标量 (7.6) 推得。
  - **Stage 5 处置结论**：Wave 0 `Probe-5B` 已全部完工，不再列为 Wave 1 任务；Stage 5 零新增 Track 5B `.lean` 文件，仅将上述核验数据与诚实阻塞如实写入 Wave 4 论文与总报告。

### 4.2 Track 5D（$\mathrm{Be}^{2-}$ 与二周期 B–Ne）：`NO-GO` 定标与三项精确定量突破入文

Wave 0 `Probe-5D`（`probes/stage5_be2m_and_2p_probe/results.json`）对全部所测路线给出精确有理数 `NO-GO` 判定（Stage 5 不新增 Track 5D Lean 模块），但取得了**三项具有实质学术价值且经精确有理算术认证的定量推进**，全部纳入 Wave 4 论文与总报告：

1. **$\mathrm{Be}^{2-}$（$Z=4, N=6$）Laplace 切线 PSD 核屏蔽下界与 IMS $k = 2$ 扇区首次闭合**：
   - `D1a` 紧凑 186 行列式 STO-CI 将阈值上界推进至 $E(4,5) \le E(4,4) \le -146301238199/10000000000 = -14.6301238199\ \mathrm{Ha}$（较单 $\zeta$ `-14.457740 Ha` 提升 `0.172 Ha`）。
   - `D1b` 基于 $1/d = \frac{2}{\sqrt{\pi}}\int_0^\infty e^{-t^2 d^2}\,dt$ 的 Laplace 切线 PSD 核屏蔽将 $B_{12}$ 内球严格下界提升至 **`-15.983677 Ha`**（精确有理数 `-639347085795274040461705496296141/40000000000000000000000000000000`），较 Stage 3 屏蔽基 Bazley–Fox（`-17.675708 Ha`）大幅跃升 **`+1.692031 Ha`**（全空间严格下界 `-16.119028 Ha`）。
   - **IMS 扇区 $k = 2$ 正式闭合**：借助外区 $Z_{\mathrm{eff}} = 2$ 耦合削减与内区两电子 Temple 试探态，IMS $k = 2$（2 内 4 外）严格下界达 `-14.504700 Ha`，相对 CI 阈值实现严格正余量 **`+0.125424 Ha`**（至此 $k = 0, 1, 2$ 三扇区全部闭合；$k = 3, 4, 5, 6$ 仍未闭合，余量在 `-1.394` 至 `-1.779 Ha`）。同时系统记录 Plummer 逆 Gram Bazley–Fox（`-17.444` 至 `-17.518 Ha`）与直接磁扇区上限（`-17.288` 至 `-17.393 Ha`）。
2. **2-RDM DQG SDP 精确对偶认证与有限维到连续谱传递零增益诊断**：
   - `D1c` 在 $B_{12}$ 上建立 157 变量对称化 2-RDM DQG SDP（精确 Beta 矩 + 整数化对偶 PSD 因子），在有限多项式空间上得到严格有理对偶下界 `-14.356100 Ha`（`-143561004330209507183/10000000000000000000`，对照 PySCF FCI `-14.323832 Ha`）。
   - 但经平移 Hardy 与单体迹界将有限子空间投影 $P$ 传递至连续谱全空间时，非对角耦合范数上界 $\|QHP\| \le 10550783474469/62500000000 \approx 168.81$ 导致原始二阶 $2\times 2$ 耦合下界骤降至 **`-183.984386 Ha`**（$B_{12}$ 上；全空间为 `-184.052401 Ha`），最终连续谱组合下界由独立全形式界主导：在 $B_{12}$ 上有限到连续谱损失为 **`1.627577 Ha`**（`-14.356100 → -15.983677 Ha`），在全空间上损失为 **`1.762927 Ha`**（`-14.356100 → -16.119028 Ha`），两者均有 **`SDP_increment = 0`**——清晰揭示有限基 2-RDM SDP 在连续谱原子非束缚问题上的定量瓶颈。
3. **二周期所有整数阶（$\forall k \ge 1, \ell \ge 0$）对偶障碍定理（突破 Stage 3 有限字典局限）**：
   - `D2` 利用 Laplace 积分表示导出一致衰减界 $|P_\ell(t)| \le \sqrt{\frac{\pi}{2\ell(1-t^2)}}$，将 Stage 3 仅限于有限多项式字典（$1 \le k \le 16, 0 \le \ell \le 8$）的障碍升级为覆盖**全体整数阶 $k \ge 1, \ell \ge 0$** 的精确有理对偶认证：
     - **全整数阶认证直接覆盖 `m = 13` 与 `m = 7`**：
       - **氖 $N = 14$（`m = 13`）**：有理支撑测度（$L = 2400, K = 200$）证明对**任意**有限整数 $(k \ge 1, \ell \ge 0)$ 字典均成立 **$\gamma_{13} \le 449803969/50000000 = 8.99607938 < 9$**（斜率上限 `-0.00392062`），彻底排除单矩二次移除在任意有限整数多项式角-径字典下闭合 Ne $N = 14$ 的可能；
       - **硼 $N = 8$（`m = 7`）**：全整数阶给出 $\gamma_7 \le 205728981/50000000$；
     - **硼常屏蔽分支（`m = 8`）的独立球面上界**：有限字典（$1 \le k \le 16, 0 \le \ell \le 16$）上的 6 点测度虽给出 $\gamma_8 \le 98239613/20000000 < 5$，但在字典外 **$k = 1, \ell = 17$** 处出现违例 **`-1.0657526 < -1`**；因此 `m = 8` 超出有限字典的结论改由独立的 8 点球面上界 **`2459411/500000 = 4.918822 < 5`** 确立。即便替换 B–Ne 全部中性原子阈值为紧凑 120 行列式 STO-CI 上界，B $N = 8$ 的 $P_2$-Gram 最佳余量仍为 `-1.935190 Ha`。

### 4.3 `MultiscaleScreeningInput` 独立立项边界

既有 `Universal/HPSAlgebraS4.lean:7-13` 的 `MultiscaleScreeningInput Z N K` 要求建立配置级库仑涨落 $K = \mathbb{E}_\psi D(\sum_i \eta_{1/Z}(\cdot - x_i) - n_{\mathrm{TF}}) \le 10^6(3 + \log Z)Z^2$ 与多尺度外区粒子移除不等式，并涉及从单位拉普拉斯草图到真实半拉普拉斯算子的全常数重标定。Stage 5 诚实维持其条件边界，将之作为独立 Thomas–Fermi / 多尺度后续项目单列。

---

## 5. 模块依赖图（DAG）与四波并行工作包计划

### 5.1 Stage 5 完整模块依赖 DAG（零隐藏依赖、零基线修改、零原型导入）

```mermaid
flowchart TD
    subgraph Base["既有 Stage 4 只读基线 (b1bf4d40: 258 源码 / 255 主模块，100% 只读)"]
        B_RH["RealHamiltonian/{Atom,Sector,Binding,Lieb,Core/*}"]
        B_UNC["Unconditional/{RealEigenstate,RealWeightedRemoval,RealMollifier,RealPauliOccupation,RealFluorineExterior}"]
        B_UNIV["Universal/{CertS445,HPSAlgebraS445,FourChannelLower,VariationalBridge,LegendreSphere,SphereProjection}"]
        B_LI5["LithiumDianion/{Li5Box,Li5BartaForm,Li5Leaf,Li5Tree,Li5Tail,Li5Model,Li5Main,Li5RiccatiData}"]
    end

    subgraph Wave0["Wave 0 (已完工只读资产)"]
        W0_B["Probe-5B (已完工):<br/>probes/stage5_he3_verify_probe/results.json"]
        W0_D["Probe-5D (已完工):<br/>probes/stage5_be2m_and_2p_probe/results.json"]
    end

    subgraph Wave1["Wave 1: 5 路并行 Lean 开发 (零跨包依赖，含 WP-5A3 双路并行拆分)"]
        W1_A1["WP-5A1 (4 模块):<br/>RealHPSMoments -> RealHPSPowerMultiplier<br/>-> RealHPSPowerRemoval -> RealHPSCutoff"]
        W1_A2["WP-5A2 (2 模块, 展开有限和):<br/>RealHPSSphere -> RealHPSSmearing"]
        W1_A3a["WP-5A3a (1 模块):<br/>RealHydrogenRadial"]
        W1_A3b["WP-5A3b (1 模块):<br/>RealHydrogenAngular"]
        W1_C1["WP-5C1 (2 模块, 零 Li5Fast* 导入):<br/>Li5PureCore (Init-only) -> Li5PureSound"]
    end

    subgraph Wave2["Wave 2: 2 路并行 (氢谱隙与 Pauli 填壳 + Track 5C 小子树装箱与分片编译)"]
        W2_A3c["WP-5A3c (2 模块):<br/>RealHydrogenGap -> RealHydrogenFilling"]
        W2_C2["WP-5C2 (导出/装箱 + 单分片标定 + K 分片 + 2 模块):<br/>export_full_tree.py + gen_li5_pure_shards.py<br/>-> Li5Cert/Shard01..K -> Li5PureTree -> Li5PureMain"]
    end

    subgraph Wave3["Wave 3: Track 5A 动力学与最终主定理汇编 (WP-5A4 -> WP-5A5)"]
        W3_A4["WP-5A4 (2 模块):<br/>RealHPSGroundVirial -> RealHPSKinetic"]
        W3_A5["WP-5A5 (2 模块):<br/>RealHPSMeanField -> RealHPSMain<br/>(real_fermion_ionization_s445_Z1 / nonbinding)"]
    end

    subgraph Wave4["Wave 4: 全库审计同步、论文与报告更新、双盲预提交复核"]
        W4_Aud["WP-5-Audit:<br/>scripts/audit_all_w4.py + audit_w4_full.log<br/>(308/305 模块 @ K=32, 30 主定理, 13 example)"]
        W4_Doc["WP-5-Docs:<br/>paper/main.tex + main.pdf + paper/figures/<br/>+ generate_figures.py + REPORT.md"]
    end

    B_RH --> W1_A1
    B_UNC --> W1_A1
    B_RH --> W1_A2
    B_UNIV --> W1_A2
    B_RH --> W1_A3a
    B_RH --> W1_A3b
    B_LI5 --> W1_C1

    W1_A3a --> W2_A3c
    W1_A3b --> W2_A3c
    B_UNC --> W2_A3c

    W1_C1 --> W2_C2
    B_LI5 --> W2_C2

    B_RH --> W3_A4
    B_UNC --> W3_A4
    W1_A1 --> W3_A4
    W2_A3c --> W3_A4

    W1_A1 --> W3_A5
    W1_A2 --> W3_A5
    W3_A4 --> W3_A5
    B_UNIV --> W3_A5

    W3_A5 --> W4_Aud
    W2_C2 --> W4_Aud
    W4_Aud --> W4_Doc
    W0_B -.->|"仅写入诚实边界与 Stage 6 依据"| W4_Doc
    W0_D -.->|"写入三项定量突破"| W4_Doc
```

### 5.2 四波并行工作包总表（严格写权零重叠、零同波依赖）

| 波次 | 工作包 | 独占写入文件白名单（均位于 `Conjectures/UniversalIonization/Stage7/` 下） | 前置依赖与核心交付物 |
|---|---|---|---|
| **Wave 1** | `WP-5A1` | `lean/W4Ionization/Unconditional/RealHPSMoments.lean`<br>`lean/W4Ionization/Unconditional/RealHPSPowerMultiplier.lean`<br>`lean/W4Ionization/Unconditional/RealHPSPowerRemoval.lean`<br>`lean/W4Ionization/Unconditional/RealHPSCutoff.lean` | 无新增前置；交付配置矩、正则化实幂乘子、Hardy `7521/3200` 加权移除与倍增尺度相对截断误差存在性 |
| **Wave 1** | `WP-5A2` | `lean/W4Ionization/Unconditional/RealHPSSphere.lean`<br>`lean/W4Ionization/Unconditional/RealHPSSmearing.lean` | 无新增前置（展开有限和，零依赖 `WP-5A1`）；交付平移球面 `CoulombTrial (89/20)`、三阶 Taylor 四通道、精确三步相交球面偶极单调性与配置逐点均值场不等式 |
| **Wave 1** | `WP-5A3a` | `lean/W4Ionization/Unconditional/RealHydrogenRadial.lean` | 无新增前置（参考只读 `formalchem-pde-lean` @ `28973c0` 自包含重建）；交付全角动量 $\ell$ 径向氢谱下界 |
| **Wave 1** | `WP-5A3b` | `lean/W4Ionization/Unconditional/RealHydrogenAngular.lean` | 无新增前置（与 `WP-5A3a` 100% 独立）；交付 $L^2(\mathbb{S}^2)$ 球谐完备性、角向通道分解与 $2n^2$ 壳层容量 |
| **Wave 1** | `WP-5C1` | `lean/W4Ionization/Unconditional/Li5PureCore.lean`<br>`lean/W4Ionization/Unconditional/Li5PureSound.lean` | 无新增前置（严禁导入 `Li5Fast*`、无 `.externalBox` 占位叶）；交付纯 `Init` 384-bit Kronecker 整数核 + 混合树检验器，以及自包含 Mathlib 完备性桥接 `checkMixedTreeAt_sound` |
| **Wave 2** | `WP-5A3c` | `lean/W4Ionization/Unconditional/RealHydrogenGap.lean`<br>`lean/W4Ionization/Unconditional/RealHydrogenFilling.lean` | 依赖 `WP-5A3a` + `WP-5A3b`；交付三维 $H^1$ 单体谱隙，以及光滑逼近 + `RealPauliOccupation.finite_slice_pauli` 全 $N$ 坐标求和 + Sobolev 极限得氢填壳下界 $T - \lambda U \ge -\frac{11449}{10000}\lambda^2 N^{1/3}$ |
| **Wave 2** | `WP-5C2` | `probes/stage5_li5_sos_probe/export_full_tree.py`<br>`probes/stage5_li5_sos_probe/full_tree_summary.json`<br>`scripts/gen_li5_pure_shards.py`<br>`lean/W4Ionization/Unconditional/Li5Cert/Shard01.lean`…`ShardK.lean`（$K \in [16,32]$，默认 $K=32$）<br>`lean/W4Ionization/Unconditional/Li5PureTree.lean`<br>`lean/W4Ionization/Unconditional/Li5PureMain.lean` | 依赖 `WP-5C1`（禁止无参 `build_unconditional.py`，须显式传模块名）；小子树切分（`≤ 50–100` 叶）与负载均衡装箱 + **强制单满额分片标定核验** + 8 槽并行编出 $K$ 分片，经 `li5Box_child_cover` 拼接并交付无 `hTree` 的两条纯内核主定理 |
| **Wave 3** | `WP-5A4` | `lean/W4Ionization/Unconditional/RealHPSGroundVirial.lean`<br>`lean/W4Ionization/Unconditional/RealHPSKinetic.lean` | 依赖 `WP-5A1` + `WP-5A3c`；交付阈值基态选取、精确 Virial $2T+V=ZU$、三次切线二次矩下界 $S_2 > N m L^2$ 与严格 `kinetic_bound` |
| **Wave 3** | `WP-5A5` | `lean/W4Ionization/Unconditional/RealHPSMeanField.lean`<br>`lean/W4Ionization/Unconditional/RealHPSMain.lean` | 依赖 `WP-5A1` + `WP-5A2` + `WP-5A4`（其中 `RealHPSMeanField` 仅依赖 `WP-5A1`+`WP-5A2`，可与 `WP-5A4` 流水衔接，`RealHPSMain` 待 `WP-5A4` 完毕即汇编）；交付固定截断 `meanfield`、小 $N$ 闭合与两条全体整数 $Z \ge 1$ 无条件主定理 |
| **Wave 4** | `WP-5-Audit` | `scripts/audit_all_w4.py`<br>`audit_w4_full.log` | 依赖 `WP-5A5` + `WP-5C2`；更新模块计数（$308/305$ @ $K=32$）、`HEADLINES`（30 条）与 4 条新增显式 `example` 类型锁定，执行全量零回归检查、新增源码禁用词扫描与全环境公理审计 |
| **Wave 4** | `WP-5-Docs` | `paper/main.tex`<br>`paper/main.pdf`<br>`paper/figures/`<br>`scripts/generate_figures.py`<br>`REPORT.md` | 依赖 `WP-5-Audit`（并整合已完工 Wave 0 `Probe-5B` / `Probe-5D` 资产）；同步 Track 5A/5C-Kernel 主定理、Track 5D 三项进展、Track 5B/5C-Model 诚实边界与 3 项 Stage 4B P2 润色；`tectonic -r 3` 零错编译并单次本地原子提交（严禁 `git push`） |

---

## 6. 构建队列纪律、内存边界、零回归守卫与 Wave 4 审计/文档清单

### 6.2 绝对零回归与禁用词三步核查命令（以 `b1bf4d40` 为唯一基线）

在 Wave 4 提交前，必须在仓库根目录执行以下三步核查并确认 100% 返回退出码 `0`：

1. **步骤（a）基线只读零修改 / 零删除 / 零重命名核查**（退出码必须为 `0` 且输出为空）：
   ```bash
   git diff --no-renames --diff-filter=MDT --exit-code b1bf4d40 -- \
     lean-toolchain lakefile.toml lake-manifest.json \
     Conjectures/UniversalIonization/Stage7/scripts/build_real_hamiltonian.py \
     Conjectures/UniversalIonization/Stage7/lean/
   ```
2. **步骤（b）新增 `.lean` 文件白名单强制断言**（含已提交与未跟踪文件；若存在任何落在 `lean/W4Ionization/Unconditional/` 之外的新增 `.lean` 文件则立刻非零退出）：
   ```bash
   bad=$( { git diff --no-renames --diff-filter=A --name-only b1bf4d40 -- Conjectures/UniversalIonization/Stage7/lean/; \
            git ls-files --others --exclude-standard -- \
              'Conjectures/UniversalIonization/Stage7/lean/*.lean' \
              'Conjectures/UniversalIonization/Stage7/lean/**/*.lean'; } \
          | sort -u \
          | grep -v '^Conjectures/UniversalIonization/Stage7/lean/W4Ionization/Unconditional/' || true )
   test -z "$bad" || { echo "FAIL: disallowed new lean files:"; echo "$bad"; exit 1; }
   ```
3. **步骤（c）新增 `Unconditional/` 源码 `unsafe` / `opaque` / `partial` 独立扫描**（仅扫描相对 `b1bf4d40` 新增的 `Unconditional/` `.lean` 文件并剔除注释，避免误报既有只读基线文件中的注释词）：
   ```bash
   python3 -B -c '
   import pathlib, re, subprocess, sys
   root = pathlib.Path(".")
   added = subprocess.check_output(
       ["git", "diff", "--no-renames", "--diff-filter=A", "--name-only", "b1bf4d40", "--",
        "Conjectures/UniversalIonization/Stage7/lean/W4Ionization/Unconditional/"],
       text=True).splitlines()
   untracked = subprocess.check_output(
       ["git", "ls-files", "--others", "--exclude-standard", "--",
        "Conjectures/UniversalIonization/Stage7/lean/W4Ionization/Unconditional/*.lean",
        "Conjectures/UniversalIonization/Stage7/lean/W4Ionization/Unconditional/**/*.lean"],
       text=True).splitlines()
   pat = re.compile(r"\b(unsafe|opaque|partial)\b")
   hits = []
   for rel in sorted(set(added + untracked)):
       src = (root / rel).read_text()
       src = re.sub(r"/-.*?-/", "", src, flags=re.S)
       src = re.sub(r"--.*", "", src)
       if pat.search(src):
           hits.append(rel)
   if hits:
       print("FAIL: forbidden unsafe/opaque/partial in new Unconditional files:", hits)
       sys.exit(1)
   print("PASS: 0 unsafe/opaque/partial in", len(set(added + untracked)), "new Unconditional files")
   '
   ```

### 6.3 Wave 4 `WP-5-Audit`：`audit_all_w4.py` 精确更新与显式类型锁定

1. **模块计数更新**（以推荐 $K = 32$ 分片为例；若全树标定后微调为其他 $K$ 值则同步替换为 $276 + K$ / $273 + K$）：
   - 基线（Stage 4）：`258` 源码 / `255` 主 `.olean`；
   - 新增 Track 5A：`+14` 模块；
   - 新增 Track 5C-Kernel：`+4` 核心/桥接/组装模块 + `$K$`（默认 `32`）个 `Li5Cert/Shard*.lean` = `+36` 模块；
   - **Stage 5 终态**：**`308` 源码 / `305` 主 `.olean`**（`PROTOTYPES` 仍保持既有 3 个 `Li5Fast` 原型文件不变）。
2. **`HEADLINES` 扩展（`26 → 30` 条主定理）**：
   在 `scripts/audit_all_w4.py:21-46` 中新增两项条目（轨道前缀自动映射为 `W4Ionization.Unconditional.`）：
   ```python
   "Unconditional.RealHPSMain": [
       "real_fermion_ionization_s445_Z1",
       "real_ionization_s445_nonbinding",
   ],
   "Unconditional.Li5PureMain": [
       "li5_geometry_pure_kernel",
       "lithium_ionization_bound_le_four_pure_kernel",
   ],
   ```
3. **4 条新增显式 `example` 精确类型断言（`9 → 13` 条）**：
   在 `scripts/audit_all_w4.py` 的 `PROBE` 中追加以下 4 条精确签名断言，杜绝任何隐藏结构参数或弱化命题：
   ```lean
   example :
       ∀ (Z N : ℕ), 1 ≤ Z →
         W4Ionization.RealHamiltonian.HasEigenLeThreshold Z N →
         (N : ℝ) < (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * (Z : ℝ) ^ ((1 : ℝ) / 3) :=
     W4Ionization.Unconditional.real_fermion_ionization_s445_Z1

   example :
       ∀ (Z N : ℕ), 1 ≤ Z →
         (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * (Z : ℝ) ^ ((1 : ℝ) / 3) ≤ N →
         W4Ionization.RealHamiltonian.E Z N = W4Ionization.RealHamiltonian.E Z (N - 1) ∧
         ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold Z N :=
     W4Ionization.Unconditional.real_ionization_s445_nonbinding

   example :
       ∀ (r : W4Ionization.LithiumDianion.Index → ℝ),
         Monotone r → (∀ i, 0 ≤ r i) →
         W4Ionization.LithiumDianion.AngularFibreBound r (77 / 2) :=
     W4Ionization.Unconditional.li5_geometry_pure_kernel

   example :
       ∀ (M : W4Ionization.LithiumDianion.LithiumSpectralModel) (N : ℕ), 5 ≤ N →
         M.E N = M.E (N - 1) ∧ ¬ M.HasEigenLeThreshold N :=
     W4Ionization.Unconditional.lithium_ionization_bound_le_four_pure_kernel
   ```
4. 运行 `python3 -B scripts/audit_all_w4.py > audit_w4_full.log`，要求 `forbidden_tokens=0`、`nonstandard=0`、`source_skews=0`、`dep_skews=0`、`PASS: 305 modules, 30 headline theorems`（或对应实测 $K$ 计数）。

### 6.4 Wave 4 `WP-5-Docs`：论文、图表与总报告同步清单（含 3 项 Stage 4B P2 润色）


1. **主线成果同步**：
   - 将 Track 5A 全体正整数 $Z \ge 1$ 无条件普适界 `real_fermion_ionization_s445_Z1` / `real_ionization_s445_nonbinding` 写入摘要、主定理表、证明专节与 `REPORT.md`；明确指出此前有条件的 `HPSAtomInputS445` 已完全无条件化。
   - 将 Track 5C-Kernel 纯内核消除 `hTree` / `replay_li5_exact.py`（384-bit Kronecker 整数反射核、107,964 → ~16,516 叶压缩、小子树负载均衡装箱、`li5_geometry_pure_kernel`、`lithium_ionization_bound_le_four_pure_kernel`）写入论文、信任边界表与 `REPORT.md`，声明全库已达成**零外部检查器依赖**，同时诚实保留 `LithiumSpectralModel` 的条件边界说明。
   - 整合 `Probe-5D` 三项精确有理定量进展（$\mathrm{Be}^{2-}$ `-15.983677 Ha` Laplace PSD 核屏蔽与 IMS $k=2$ `+0.125424 Ha` 闭合、2-RDM DQG SDP 连续谱传递损失 `1.627577 Ha` [$B_{12}$] / `1.762927 Ha` [全空间] 与 `-183.984386 Ha` 原始二阶耦合零增益诊断、全整数阶 $k \ge 1, \ell \ge 0$ 氖 $N=14$ 对偶障碍 $\gamma_{13} \le 449803969/50000000 < 9$ 与 `m = 7` 全阶认证及 `m = 8` 独立 8 点球面上界 `2459411/500000 < 5`）以及已完工 Wave 0 `Probe-5B` 的精确有理核验结果与 Stage 6 路线边界。
2. **解决 3 项 Stage 4B R2 P2 润色项**：
   - **`paper/main.tex:141-143`**：精修“严格束缚 $E(Z,N) < E(Z,N-1)$ / 严格非束缚 $E(Z,N) = E(Z,N-1)$ / 无阈值本征态 $\neg\mathrm{HasEigenLeThreshold}\ Z\ N$”三者之间的对比措辞，消除字面歧义。
   - **`paper/main.tex:349, 2908`**：明确标清 Be $N_c(4) \le 6$ 来自前期独立零盒子形式化（不属于当前 W4 审计清单内的无条件 Lean 定理），与其余 8 个无条件元素及全体 $Z \ge 1$ 普适界口径完全一致。
   - **`scripts/generate_figures.py:697-704`**：将裕度图柱状标签中的粒子数作用域精确对齐至对应证书实际生效值（如 `He ($N=3$, cond.)`、`He ($N=4$, leg. cond.)`、`Li ($N=5$, cond.)`），并将 Li $N=5$ 注释由 `ext. Q tree` 同步更新为 `pure-kernel Lean tree`，重跑脚本刷新 `paper/figures/` 下全部图表。
3. **编译、双盲预提交复核与单次原子提交**：
   - 以 `tectonic -r 3 paper/main.tex` 编译出零错误、零 Overfull、零未定义引用的 `paper/main.pdf`；
