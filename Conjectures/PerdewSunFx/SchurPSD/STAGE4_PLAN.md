# W4-1B Stage 4 工程与科研实施方案（`STAGE4_PLAN.md` · Revision 4）

- **任务标识**：Wave 4 Track 5 — W4-1B Stage 4（Perdew–Sun 精确交换紧界猜想 $F_x \le 1.174$，精确阈值 $C_{\mathrm{PS}} = \frac{1174}{1000}\cdot\frac{3}{4}(6/\pi)^{1/3} = 1.09243721447384342935\dots$，三维单自旋通道 $q=1$）
- **基线提交**：分支 `t3/w4-perdew-sun-bound`，Stage 3 签收提交 `21223235be75eef4f71fbdd61fcbe056908c3078`（双路零上下文终审签收：`0 P0 / 0 P1`；21 个 Lean 4.34.1 模块 / 329 条公开定理全量审计通过；纯 Lean 全密度纪录 `C ≤ 1.141033081649`；C++17 连续纪录 `C ≤ 1.093694517702` / `F_x ≤ 1.175351175125`，复验记录见 `stage3_track_b2_lean_cert/FINE_RECORD_REPLAY.txt`；Stage 3 全部 20/20 严格 RFC 8259 JSON 通过）。
- **预设计探针入库前提**：本 `STAGE4_PLAN.md` 通过双路设计盲审（`0 P0 / 0 P1`）后、派发任何实现子代理之前，先将 `STAGE4_PLAN.md` 与经路径脱敏和 `.gitignore` 清理后的 `stage4_probe_lean_1100/`、`stage4_probe_m1_infimum/` 必要基线资产（含可容忍缺省历史日志且脱敏路径的 `assemble.py`）提交为一笔独立的前置本地 commit（比照 Stage 3 `58e75b15`），确保实现阶段起点 `git status --short` 洁净且全部探针核心数据可由 commit 复现。
- **硬性边界**：全部改动严格限定于 `attempts/Conjectures/W4_PerdewSunNewTools/` 内；既有 21 个 Lean 模块严格只读、零修改、零回归；纯 CPU/RAM（零 GPU、零 Slurm、无 `sudo`，并发上限 ≤ 18 物理核、活跃进程树峰值 RAM 统一上限 **≤ 40 GiB** 严格低于 48 GiB 硬线）；零 ELF / 零缓存入库；严禁 `git push`（仅本地原子 commit）；面向人文档严格由 Gemini/Claude 撰写。

---

## 1. 预设计探针实测结论（开工前决定性依据）

### 1.1 Probe 4A-0（`stage4_probe_lean_1100/PROBE_4A0_RESULT.json`）— 纯 Lean 内核 `< 1.100` 架构可行性
1. **4 宽度纯 Hermite（base 模式，零三角/零对数/零 Yukawa）离线连续破 `1.100`**：
   - **`e40_210s60rk25pad`（主候选）**：4 宽度、秩 7、**24 个 Gaussian 分组**、**25 个 $h$ knots**，离线 C++17 外向舍入连续证成 **`C ≤ 1.099840561231`**（由精确有理目标计算 12 位向上舍入 **$F_x \le 1.181956090270$**），二阶保留面板 **451** 个、多项式子叶 **16,968** 个；
   - **`e40_210s60rk25`（冲刺候选 A）**：4 宽度、秩 7、24 个 Gaussian 分组、25 个 $h$ knots、144 标量，离线连续证成 **`C ≤ 1.098973712832`**（向上舍入 **$F_x \le 1.181024521841$**），二阶保留面板 **535** 个、多项式子叶 **33,848** 个；
   - **`e50_650w56rk15`（冲刺候选 B）**：5 宽度、秩 10、15 个 $h$ knots，离线 **`C ≤ 1.096776052303`**；`e50_650xrk48`：**`1.095499806004`**；`extra8lightr`（8 宽度）：**`1.094105001088`**；
   - 以上纯 base Hermite 核在代数上直接匹配既有 `M1MellinAPI.MellinReducedOK`（`h(u)=u g(u)`，`Fin nE × Fin 3`），可直接对接既有 `M1ContactBridge.lean` 的有限秩（`m1_mellin_contact_bound_ennreal`）与可数有限迹（`m1_mellin_contact_bound_countable_trace`）双终定理，无需修改既有桥定理。
2. **Lean 4.34.1 纯内核 `decide +kernel` 微基准与实测分析模块内存（零 `native_decide`、零公理）**：
   - 旧 392 叶二进盒分片：`68.44 s`（壁钟），峰值 RSS `3.03 GiB`；
   - 新 4 宽度纯 Hermite 216 次节点求值（仅节点求值代理，不含实数 soundness、余项、尾界与覆盖）：`41.35 s`（壁钟），峰值 RSS `0.54 GiB`；
   - 既有完整 Mathlib 导入分析模块实测峰值 RSS（`stage3_track_b2_lean_cert/TIER_COST_CURVE.json:837–897`）：`M1MellinCertDataAPI` `6.66 GiB`，`GaussianReal` `7.52 GiB`。因此新分析模块单进程按 **8–9 GiB** 预算，与纯数值 `decide +kernel` 分片（`≤ 3.5 GiB`）区分开。
3. **关键瓶颈与严格原型驱动路径**：
   - 裸 0 阶二进盒在 `e40_210s60rk25pad` 上下界已达 `1,043,019` 盒（不可行）；沿用 17×17=289 点 Cauchy 插值在 451 面板上需 `130,339` 次求值（约 210 分钟，超预算）。
   - Probe 4A-0 的 9 节点情景（`e40_210s60rk25pad` 451 面板 × 9 = 4,059 次求值，节点求值分量估算约 `392.8 s` / 2 槽）明确标为 **`hypothetical local remainder keeping panel count fixed, unproved`**，且不包含多项式、余项、尾界与汇编耗时。
   - **因此 Stage 4 不预设未论证的 451 面板假定**：WP-4A-1 必须先在离线用**真实局部 2 阶 Taylor–Bernstein 判据**（锁定 2 阶模型）生成完整覆盖并统计真实面板数、子叶数与唯一 `exp` 求值数，随后在 Milestone 1 对**最大工作量分片 + 完整 `M1HermiteTaylor.lean` 实数 soundness**做真实端到端 Lean 编译与数值余量检验，达标后再展开全分片。
4. **Track A 紧凑纯 Lean 模块实测蓝图（按 Probe 4A-0 `track_A` 精确核算）**：
   - **19 原子低对比度**：4 模块合计 **~840 LOC**，暖编译估算 **110–380 s**（75 区间有理 Bernstein 复算确认阈值 $M^2 Q_\rho / I^3 \le 1.1678097$ 处立方裕量约 $8.314\times 10^{-9} > 0$，无需锐 HLS）；
   - **非对称双液滴障碍**：3 模块合计 **~1,230 LOC**（有理复算确认 `C_PS < 1093136/1000000 < 1.093136495743... ≤ Y/Icloud`）；
   - **常接触算子谱障碍**：3 模块合计 **~1,210 LOC**（有理复算确认 $M=1$ 立方比 `4096/2187 > 1.174^3`）。

### 1.2 Probe 4B-0（`stage4_probe_m1_infimum/PROBE_4B0_RESULT.json`）— M1 下确界诊断现状
1. **当前夹逼区间为 `STILL_INCONCLUSIVE`（认证宽度 `0.001877`，目标宽度 `0.0003`）**：
   - 逼近 $C_1$ 的已认证全谱可行原始见证下界：`1.091817185786181`（有限壳层标记平方 + 正对角，严格 $A<1, M<1$，全谱正定）；
   - 有限字典复 Hermitian Mellin 对偶（`ex2`，26 高斯 + 4 Yukawa 白化为 27 径向方向 + 接触，11 个 $\omega$ 频点，55 轮）：训练值 `1.093628493466`，三组有限网格修补后 **`1.093631419137`**（仅为有限采样网格修补值，**不能**替代已认证连续上界；有限白化字典上最小定价特征值仍为 `-0.007664`）；
   - 既有 C++17 连续认证上界：`1.093694517702`（`stage3_track_b2_lean_cert/FINE_RECORD_REPLAY.txt`，距 $C_{\mathrm{PS}}$ 余 `0.0012573`）。
2. **对 Track 4B 的结构性指导**：
   - 在固定列上加入 483 条非耦合标量三点割，仅使对偶目标由 `1.093628493493` 降至 `1.093627999541`（`stage4_probe_m1_infimum/ex2_refit.json` 与 `PROBE_4B0_RESULT.json` `beyond_m1_recommendations.gain_fixed_columns = 4.9395e-7`），远不足以解释 `0.0012573` 缺口；同时 Probe 4B-0 明确指出环收缩恒等式 $\int \operatorname{Re}(\gamma_{xy}\gamma_{yz}\gamma_{zx})\,dz = |\gamma_{xy}|^2$ **仅对正交投影成立**（一般 $0\le\gamma\le 1$ 存在反例，必须先证投影统一常数再经 `StructuralObstructions.projection_bound_all_contractions` + `M1ContactBridge.countable_trace_fatou` 提升）。

---

## 2. 外部实践与文献处置（External Practice Disposition）

- **本轮文献与基线核验日期**：`2026-12-13`（基于本地已核验论文与仓内文献账本，未联网改动外部依赖）。
- **最近外部替代方案**：Ye Li（Phys. Rev. A **114**, 062811, DOI `10.1103/mqsm-pwgn`, 2026-12-10，及公开交换证书仓库 `pkupkupku123/improvement-lieb-oxford-bound`）的 $C \le 1.2097$；我方已认证纯 Lean 纪录 `1.141033` 低于其 `0.0687`，Stage 4 目标 `< 1.100` 将低于其 `> 0.1097`。

| 外部基准 / 实践 | 日期与来源 | 处置结论 | 说明与本阶段采用边界 |
|---|---|---|---|
| Lewin–Lieb–Seiringer（LMP 2022, `arXiv:2203.12473` Thm 4 / Eq. 30）$C \le 1.2490$ | 2022 | `adopted`（外部基准） | 公开历史基线；未重跑其证书。 |
| Ye Li（Phys. Rev. A 114, 062811, DOI `10.1103/mqsm-pwgn`）$C \le 1.2097$ | 2026-12-10 | `adopted`（外部基准） | 既有最强外部纯交换上界（`m3_n2/M3_ANALYSIS.md:184` 已核录）；未重跑其证书。 |
| Gunnar Pálsson `arXiv:2612.12980`（77 模块纯 Mathlib Lean 4 库仑底座） | 2026-12 | `adopted`（只读架构借鉴） | 借鉴分片组织与纯 Mathlib 零自定义公理审计范式，不改动 `lakefile.toml` 与 Mathlib。 |
| Frank–Lieb 锐 HLS 常数（`arXiv:1010.5821` Thm 2.1） | 2010 | `adopted`（显式前提参数） | 在 `ConstantContactSharp.lean` 中以 `SharpCoulombHLS` 显式参数化；下界障碍与 $M=1$ 立方比较完全无条件。 |
| 17×17 Lobatto 289 点 Cauchy 插值面板（`m1_cert_10938/verify_m1_mellin.cpp`） | Stage 2–3 内部基线 | `rejected`（纯 Lean）；`adopted`（兼容字典 C++17 复验） | 纯 Lean 路径因 130k 求值超预算改用局部 2 阶 Taylor–Bernstein 面板；原版 C++17 仅经 `certify_m1_mellin.py` 驱动并满足其完整格式与活跃 Yukawa 尾界约束。 |
| 非耦合标量三点割与局部 2-RDM $Q/G$ 松弛（Stage 3 WP-A1 `lift.py` / Probe 4B-0 `ex2_refit.json`） | Stage 3–4 内部实测 | `rejected`（单用不扩展） | 实测仅降 `4.9395e-7`，且 Stage 3 已证局部 $Q/G$ 松弛可退化为既有容量约束；WP-4B-2 仅接受显式规避该退化的跨壳耦合机制。 |

---

## 3. 并行工作包拆解、接口规范与写权矩阵

严格按写权互不重叠拆分为 **7 个并行工作包**（`WP-4A-0` 与其余独立研究包无串行阻塞；`WP-4A-3` 在 `WP-4A-2` 完成并释放 Lean 槽位后启动以严守活跃内存预算；最终由主控统一注册模块、严格编译、审计与提交）：

### 3.0 WP-4A-0（Stage 3 R4 遗留 3 项极轻脚本 P2 清理）
- **写权**：`lean/verify_all.sh`、`stage3_track_a3_counterexample_scan/make_summary.py`（仅改脚本，**不直接覆盖**已提交的 Stage 3 `summary.json`/`tables.md`/`run_log.txt`：重跑至临时输出与已提交文件做 diff 确认科学值一致，并在临时目录运行一次性负测试探针后清理，不新增通用测试框架）。
- **精确 3 项修补**：
  1. `lean/verify_all.sh` 词法器优先识别并剥离 Lean 4 guillemet 标识符 `«...»`（避免误触 `r"` 或关键字，一次性负测试验证 `def «partial» := 0` 与 `«r»"sorry"` 行为，且确保 21 个既有 Lean 模块零回归）；
  2. `make_summary.py` 新增有限非布尔数值检查 `_is_finite_num` 与非空字符串 `family` 校验；
  3. `make_summary.py` **先完成全部输入与同步校验、再渲染 Markdown 表格**；任何解析/类型/非有限异常均产出可严格 `allow_nan=False` 序列化的 `GATE_FAILED` 诊断 JSON（不把原始非法字段带入输出、不抛异常）。

### 3.1 Track 4A — 纯 Lean 4.34.1 内核攻坚（零 `native_decide`、零 `sorry`、`-DwarningAsError=true`、仅标准三公理）

#### WP-4A-1：纯 Lean 4.34.1 全密度新纪录 `C < 1.100`（局部 2 阶 Taylor–Bernstein 4 宽度纯 Hermite 引擎）
- **目标与统一降级阶梯**：
  - **主目标**：以 **`e40_210s60rk25pad`**（`C ≤ 1.099840561231 < 1.100`，24 个 Gaussian 分组，25 个 $h$ knots）作为主候选，在 100% 纯 Lean 4.34.1 内核证成 **`C ≤ 1.09985 < 1.100`**（有限秩 + 可数有限迹双版）；
  - **冲刺目标**：仅当 Milestone 1 实测吞吐对主目标有 ≥ 2× 预算余量时，再尝试 `e40_210s60rk25`（`C ≤ 1.09898`）或 5 宽度 `e50_650w56rk15`（`C ≤ 1.0968`）；
  - **统一诚实降级阶梯与终极回退**（全文档唯一口径）：`1.09985 → 1.105 → 1.115 → 保留既有 1.141033081649`（若 `1.115` 或 `M1HermiteTaylor.lean` 解析模块本身超出预算仍未闭合，则完整保留已审计纪录 `1.141033081649` 不受影响，并将全部实测成本曲线写入 `stage4_track_4a1_lean_hermite/STAGE4_COST_CURVE.json`）。
- **写权**：
  - Python 搜索与生成目录：`stage4_track_4a1_lean_hermite/`（含 `.gitignore` 忽略 `.work/`）；
  - 新增 Lean 模块（绝不修改既有 21 模块；原型编译产出放在 `stage4_track_4a1_lean_hermite/.work/`，与正式 `.lake/build/` 严格隔离）：
    - `lean/PerdewSunSchurPSD/M1HermiteTaylor.lean`（复杂度与资源预算：~600–1,000 LOC，暖编译壁钟 ≤ 300 s，峰值 RSS ≤ 8–9 GiB）：完整证明纯 Hermite（base 模，$m\le 2$）的**全部核心分析义务**：
      1. 局部 2 阶二维 Taylor–Bernstein 面板实数 soundness，含全部 3 阶混合偏导数余项（显式补充 $z^j e^{-z}$ 超过 `M1MellinCertDataExp.NHas.joint` $j \le 4$ 上限的新引理或有界区间因式分解，以及尺度分母界）；
      2. 非凸分段线性 $h(u)$ 与 $h(\theta u)$（实测 `e40_210s60rk25pad` 相邻斜率存在 `0.19238 → -0.16470` 变号，`e40_210s60rk25` 为 `0.19838 → -0.16305`）的逐面板下界检验：必须分别核验两端点及面板内**全部跨越的 $h$ knots**；
      3. 经由既有 `M1MellinCertDataAPI.reduced_iff_radial` 对接 `MellinReducedOK`，补齐纯 E 直接尾符号（与 Probe 4A-0 专用纯 E 尾界逻辑一致）、小 $\theta$ 与大 $u$ 交叉角落覆盖、$g(u)=h(u)/u \ge 0$、矩可积性与精确有理成本上界；
    - `lean/PerdewSunSchurPSD/M1HermiteCertCommon.lean`：有理证书常量与公共检查器；
    - `lean/PerdewSunSchurPSD/M1HermiteShard0.lean` .. `M1HermiteShardK.lean`（$K \le 11$，共 ≤ 12 个纯 `Nat` `decide +kernel` 零公理分片）；
    - `lean/PerdewSunSchurPSD/M1HermiteCertified.lean`：汇总全分片并调用既有 `M1ContactBridge.m1_mellin_contact_bound_ennreal` 与 `m1_mellin_contact_bound_countable_trace`，导出 `m1_hermite_all_density_ennreal` 与 `m1_hermite_countable_trace`。
- **分阶段严格验收：Milestone 1（单分片与解析核心原型）vs 最终全分片内核定理**：
  1. **Milestone 1 — 离线全覆盖复算 + 解析核心与最大分片 Lean 原型验证**（通过后才允许展开全分片）：
     - 离线用与 Lean 完全一致的局部 2 阶 Taylor–Bernstein 判据生成完整覆盖，统计真实面板数、子叶数、唯一 `exp` 求值数与尾段数，确认离线完整核验通过并选出**最大工作量分片**；
     - 在 `.work/` 中用 `lean -DwarningAsError=true` 端到端编译 `M1HermiteTaylor.lean`（壁钟 ≤ 300 s、峰值 RSS ≤ 9 GiB）与最大工作量分片（壁钟 ≤ 300 s、峰值 RSS ≤ 3.5 GiB），且计入公共证明与最终汇编后 2 槽总壁钟预计 ≤ 40 分钟；
     - 确认离线全覆盖与最大分片实测上界加上解析尾与公共成本严格满足 **`C ≤ 1.09985 < 1.100`**（保留正裕量）；否则立即按统一阶梯调整缓冲/目标重测。
  2. **最终全内核验收**：仅当**全部 $K+1$ 个分片与 `M1HermiteCertified.lean`** 在正式 `.lake/build/` 中经 `lean -DwarningAsError=true` 与 `verify_all.sh` 全量公理审计通过后，方可宣布新的纯 Lean 全密度纪录（Milestone 1 本身不构成最终定理证书）。

#### WP-4A-2：纯 Lean 4.34.1 形式化 19 原子低对比度定理（4 模块 ~840 LOC，显式可积性与对比度前提）
- **目标**：在**绝不修改既有 21 个模块**的前提下，完整形式化 19 原子（75 区间有理 Bernstein）低对比度定理，分别验收两版公开定理：
  - **正密度严格版** `m2_low_contrast_lt_ps`：对任意有限秩三维单自旋 1-RDM $\gamma$，显式假定 `Integrable (fun x => density γ x ^ (4/3))`、`Integrable (fun x => density γ x ^ 2)`、$M = \int\rho > 0$、$I = \int\rho^{4/3} > 0$、$Q_\rho = \int\rho^2 > 0$ 且 **`hc : M^2 * Q_ρ ≤ (11678097 / 10000000) * I^3`**，证成严格不等式 $-E_x[\gamma] < \frac{1174}{1000} C_{\mathrm{Dirac}} I$；
  - **一般非严格版（含零密度退化）** `m2_low_contrast_le_ps`：保留上述**相同可积性前提与同一对比度前提 `hc : M^2 * Q_ρ ≤ (11678097 / 10000000) * I^3`**，**仅移除三个严格正性假设**（$M>0, I>0, Q_\rho>0$），证成 $-E_x[\gamma] \le \frac{1174}{1000} C_{\mathrm{Dirac}} I$。
- **写权（按 Probe 4A-0 4 模块完整蓝图，~840 LOC，暖编译估算 110–380 s，分析模块峰值 RSS ≤ 9 GiB）**：
  - 辅助目录：`stage4_track_4a2_lean_lowcontrast/`；
  - 新增 4 个 Lean 模块（因 `M2UniformCertified.lean` 的 `CellModel.eval`/`fullModel_sound`/`cellOK_sound`/`sumCells_sound`/`continuous_f_M2`/`list_sinc_bound` 为 `private`，`M2RationalCertificate.lean` 的 `cellOK` 写死 13 原子，且 `StructuralObstructions.finite_hartree_of_moment`（`StructuralObstructions.lean:1200`）亦为 `private`，全部在新模块内参数化自包含重证，不改旧文件、不弱化公开定理前提）：
    1. `lean/PerdewSunSchurPSD/M2ContrastData.lean`（~180 LOC）：参数化 `cellOKFor` 与 19 原子 75 区间 `decide +kernel` 零公理数据；
    2. `lean/PerdewSunSchurPSD/M2ContrastRadial.lean`（~300 LOC）：泛化径向积分、连续性、`sinc` 上界与解析尾界 soundness 证明；
    3. `lean/PerdewSunSchurPSD/SchurPSDL2Cost.lean`（~260 LOC）：复用公开的 `SchurPSDDuality.schur_psd_exchange_dual`、`radial_integral_three` 与 `sinc_sum_psd`，自包含重证由 $L^1 \cap L^{4/3}$ 导出 `HasCoulombEnergy (density γ)`（比照 `integrableOn_ball_of_norm_le_rpow`，约 45 行），并借鉴 `scaled_dual_integrable` 思路（无需其逐点密度上界前提）经 $2\rho(x)\rho(y) \le \rho(x)^2 + \rho(y)^2$、对称性、平移与 Fubini 独立完整证明 `DualIntegrable` 全部 5 项义务与缩放 PSD；
    4. `lean/PerdewSunSchurPSD/M2LowContrast.lean`（~100 LOC）：对正密度取 $s^3 = \frac{2 B_{19} Q_\rho}{(9/13)M}$ 由精确有理立方比较导出严格 `< C_PS`，对 $M=0$ 或 $I=0$ 退化情形（$\rho = 0$ a.e.）闭合非严格 `≤ C_PS`。

#### WP-4A-3：纯 Lean 4.34.1 形式化 Track A 两大方法障碍定理（6 模块，显式量词、可积性与前提）
- **目标与显式前提边界**：
  1. **非对称双液滴固定 $\mu = s_+$ 变接触分格障碍**（3 模块，~1,230 LOC）：
     - `lean/PerdewSunSchurPSD/TwoCellCompression.lean`（~650 LOC）：形式化两格各单位质量、规定 $M, T=0, s, \mu=s_+$、允许任意有符号 $\delta$、$d\ge 0$、实际正部 $R$ 与二次型序 `AdmissibleTwoCellScreen core screen`，证连续到标量压缩不等式；
     - `lean/PerdewSunSchurPSD/TwoDropletMoments.lean`（~480 LOC）：显式计算核 `151/150`（半径 1）与晕 `149/150`（半径 10000，距 10002）云团的精确牛顿壳层与 Beta 矩；
     - `lean/PerdewSunSchurPSD/TwoDropletObstruction.lean`（~100 LOC）：在显式前提 `AdmissibleTwoCellScreen core screen` 下证 `C_PS < 1093136/1000000 < Y / Icloud`（明确针对规定分格屏蔽代价，非交换能反例）。
  2. **常接触零对残差算子谱障碍**（3 模块，~1,210 LOC，单模块峰值 RSS ≤ 9 GiB）：
     - `lean/PerdewSunSchurPSD/ConstantContactProjection.lean`（~160 LOC）：在显式前提 `AdmissibleFormPrice ρ F μ c` 与 `AdmissibleTrial ρ μ f`（明确包含 **`Integrable (fun x => a x * f x)`、价格配对项可积性与 `0 < ∫ f^2`**，杜绝 Mathlib Bochner 实积分把不可积函数默认值赋为 `0` 导致的伪正交！截断与积分域约定沿用 `stage3_track_a2b_operator_spectral/extremal.py:25–32`）及 `horth : ∫ a f = 0` 下，无条件证投影试探下界 `D(a*f) / ∫ f^2 ≤ formCost ρ F μ c`；
     - `lean/PerdewSunSchurPSD/ConstantContactBubble.lean`（~900 LOC）：先证无条件 $\varepsilon$-见证下界（对任意 $M>0$、$\varepsilon>0$ 构造显式球壳-晕密度达到 $\frac{2}{3}(4M/\sqrt{\pi})^{2/3}-\varepsilon$）及严格 $M=1$ 立方超限 `4096/2187 > (1174/1000)^3`，显式固定量词序 $\sup_{\rho:\int\rho=M}\inf_{F,\mu,c}$ 并在证明非空有界后对接实数 `sSup`；
     - `lean/PerdewSunSchurPSD/ConstantContactSharp.lean`（~150 LOC）：在显式前提 `SharpCoulombHLS` 下证上界与等式 `sSup (zeroResidualCosts M) = (2/3)*(4*M/√π)^(2/3)`。
- **写权**：辅助目录 `stage4_track_4a3_lean_obstructions/` + 上述 6 个新增 `.lean` 模块。

---

### 3.2 Track 4B — 决战 `0.0012573` 最终壁垒与定向反例排查

#### WP-4B-1：M1 尺度协变 Mellin-PSD 族下确界攻关（严格拆分为“兼容认证”与“扩展探索”双路径）
- **对偶侧（严格拆分两条路径，消除与原版 C++17 验证器的格式与尾界冲突）**：
  - **路径 1A（原版兼容认证路径）**：限定在未修改的 `m1_cert_10938/verify_m1_mellin.cpp`（`:129–155, 296–317`）与 `M1MellinAPI.lean` 完整兼容范围内：
    - 实数分离 `E/Y` 块、`base/cos/gau` 调制、Hermite 阶数 **$m \le 2$**（JSON `orders` 必须使用规范有理数字符串 `["0/1","1/1","2/1"]`）、`0 < np, ny, nb < 100`、`1 < nk < 2000`、每块 `0 < rank < 500`，且 **`ny > 0` 并至少包含活跃 Yukawa 项以在原版 `negative_direct_tail()` 中严格满足 `res.hi < 0`**（纯 E 块配虚拟 Y 速率会被原版尾界拒绝）、精确二进 knots（`kn[0]=0, hv[-1]=0, hv ≥ 0, alpha > 0`）；传入 C++ 的全部整数（分子分母）绝对值 `< 2^53`（仅由 Python 核算的 `c0` 为任意精度有理数，不受 `2^53` 限制，与基线 `110048866859610553087201/302231454903657293676544` 一致）；
    - 规范复验驱动强制调用 **`m1_cert_10938/certify_m1_mellin.py <input> --verify <binary>`**（核算接触成本、精确有理目标与完整连续覆盖，比照 `stage3_track_b2_lean_cert/FINE_RECORD_REPLAY.txt` 基线 `1.093694517702`，队列变量遵守 §4.1 `CRNT_BUILD_SLOTS=8`；严禁仅跑裸 C++ 二进制而跳过目标核算）。
  - **路径 1B（扩展核探索路径）**：探索复 Hermitian 正弦项、Gaussian–Yukawa 混合项、纯 E 无 Yukawa 块或 $m \le 4$ Laguerre 块；**明确不送入原版 `verify_m1_mellin.cpp`**。先用小型真实复数/混合块在 `stage4_track_4b1_m1_infimum/` 内完成端到端实数核公式、定向舍入独立验证器（含目标核算与自测）、区间余项与解析尾界原型，再决定是否扩大字典；未过独立连续认证的有限网格结果一律仅记为采样数值。
  - **硬停止规则与口径**：
    - 有限白化字典定价在满足以下**任一条件**时立即停止：固定白化规范下最小定价特征值 `> -1e-5`、达到 150 轮、**达到 20 分钟壁钟上限**或**达到 7 GiB 峰值 RSS 上限**；
    - 分别记录（i）有限定价结果与停机原因，（ii）独立细网格留出残差，（iii）连续认证上界，（iv）严格夹逼宽度（沿用 `PROBE_4B0_RESULT.json:goal_width = 0.0003` 作为决断目标宽度）；明确有限定价停机不等于无穷维收敛，若宽度达标但仍跨越 $C_{\mathrm{PS}}$ 诚实保持 `UNDECIDED`。
- **原始侧（严格构造性全谱 PSD 证明标准）**：
  - 废除无保证的逐频 Gram 假定；**必须先冻结从优化变量到非负 $p_\theta(u)$ 的显式映射**，并同时证明 4 项条件：（1）完整变系数移位算子 $K$ 的全局平方分解，（2）接触交叉项 $B=K1$ 满足 $K \succeq B B^*$，（3）所有半径 $r \ge 0$ 满足 $M(r) \le 1$ 与 $A \le 1$，（4）能量弱对偶下界。
  - 优先在 `stage4_probe_m1_infimum/exact_lower.py` 的严格标记平方 + 正对角构造上拓展新自由度（如非平凡双壳/多尺度正定混合）；缺上述任一项全局证明时，**严禁宣布 M1 障碍定理**，仅记为数值候选。
- **写权**：`stage4_track_4b1_m1_infimum/`（只读复用 `stage4_probe_m1_infimum/`）。

#### WP-4B-2：超越 M1 — 真正利用费米子 $0 \le \gamma \le 1$ 谱约束的新不等式机制
- **分级物理回归硬基准（明确区分“一般收缩”与“投影专属”适用域）**：
  - **所有声称对一般收缩 $0 \le \gamma \le 1$ 成立的不等式**：必须零违背通过全部物理态回归（UEG、Lane–Emden、core-halo、双液滴、Walsh、二模 $3/8>1/4$、非对称双液滴 `151/150 + 149/150`，**以及 2×2 部分占据矩阵 $\gamma_A = \frac{1}{4}\begin{pmatrix}3&1\\1&3\end{pmatrix}$ 与 $\gamma_B = \begin{pmatrix}4/5&3/10\\3/10&2/5\end{pmatrix}$**），任何违背立即拒绝；
  - **显式标注 `scope: projection_only` 的投影专属约束**（如正交投影 $\gamma^2=\gamma$ 环收缩恒等式）：必须零违背通过全部满占据投影物理态回归；同时以 $\gamma_A, \gamma_B$ 作为**适用域边界守卫验证**（在 $\gamma_A, \gamma_B$ 上非对角环收缩项分别为 $3/32 \neq 1/16$ 与 $27/250 \neq 9/100$），确保绝不被误用于一般部分占据收缩。
- **三条反退化机制（每条开工前先显式写出跨壳共享变量、规范不变性、连续提升与同旧退化构造 `lift.py`/`spectral.py` 的分离验证）**：
  1. **投影环收缩恒等式 + 严格提升链**：将 $\int \operatorname{Re}(\gamma_{xy}\gamma_{yz}\gamma_{zx})\,dz = |\gamma_{xy}|^2$ 严格限定为 `scope: projection_only`（删除任何针对一般收缩的伪逐点不等式），耦合跨空间壳层的平滑 $3\times 3$ 行列式窗口检验在全谱列重优化与独立留出上能否压低对偶界；若对所有有限秩投影证得同一常数 $C > 0$，经由 **`StructuralObstructions.projection_bound_all_contractions`**（显式提供 `0 < C`）推广至全部有限秩收缩，再接 **`M1ContactBridge.countable_trace_fatou`** 推广至可数有限迹 1-RDM（若直接处理部分占据，仅使用合法算子恒等式 $\gamma^2 = \gamma - \gamma(1-\gamma)$ 与 Cauchy–Schwarz $|\gamma^2_{xy}| \le \sqrt{(\gamma^2)_{xx}(\gamma^2)_{yy}}$）。
  2. **自由 $\mu(x)$ 与正交模式压缩 $Q/G$ 联合变分（明确 Slater/准自由假设）**：在非对称双液滴（`151/150, 149/150`）与同心壳上放开 Stage 3 WP-A2c 的固定 $\mu=s_+$ 约束，检验自由 $\mu(x)\ge 0$ 与非局域屏蔽及正交模式压缩 2-RDM $Q/G$ 正性（验证与 Stage 3 `lift.py` 局部退化构造严格不同）能否消除 `1.093136` 障碍。
  3. **从 `M3NonSphericalN2.general_N_cp_kernel_identity` 出发的 $N \ge 3$ 投影谱约化**：显式建立从 $\mathbb{C}P^{N-1}$ 核恒等式（`γ.occ = fun _ => 1`）到双轨道乘积交换能的算子映射（不混淆单轨道矩阵 $\langle\phi_i, K_{\mathrm{scr}}\phi_j\rangle$ 与交换能），探索能否改善 $N\ge 3$ 或普适 $N=2$ 界（`1.1808`）。
- **写权**：`stage4_track_4b2_beyond_m1/`。

#### WP-4B-3：定向真反例排查补充（复数涡旋轨道 + 多中心 $p,d$ 基 + 更大 $N$ 与 $N=8$ Lane–Emden）
- **扫描范围**：
  1. **真正复数涡旋轨道（正则三维基）**：采用光滑正则三维复轨道 $(x \pm iy)^{|m|}e^{-a|r|^2}$（$m=1,2,3$）、复环面涡旋叠加与多中心复线性组合；采用**归一化规范不变量判据**——要求归一化环虚部 $|\operatorname{Im}(\gamma_{xy}\gamma_{yz}\gamma_{zx})|/|\gamma_{xy}\gamma_{yz}\gamma_{zx}| > 10^{-6}$（远高于 binary64 在共同相位秩一态 $v_j = e^{i\theta_j}/\sqrt{3}$ 上的 $\sim 3.5\times 10^{-18}$ 舍入噪声）且经高精度（`decimal`/`mpmath`）复核确认，同时对纯规范变换实态回归确认归一化虚部 $< 10^{-12}$；
  2. **多中心 $p, d$ 笛卡尔高斯基 + 更大 $N$（$N \in \{4, 8, 12, 16, 20, 24, 32\}$）+ 非对称多壳层/核-晕构型**；
  3. **补完 $N=8$ Lane–Emden 接触后重叠扫描**：先在接触点 $L/R=2.0$ 校准误差至 $\le 10^{-4}$，并在**实际重叠点**（如 $L/R=1.5, 1.2$）独立复核角向/径向求积阶数收敛性。
- **专属复数与大基组独立复核标准（比照 `stage3_track_a3_counterexample_scan/verify_gate.py:78–95, 335–364`）**：
  - 在 `stage4_track_4b3_vortex_counterexample/` 内实现完整独立重建：从保存的轨道参数重新构造 $S, P, \rho, X, I$，严格检验 **$P = C\operatorname{diag}(n)C^\dagger$**（`C.conj().T @ S @ C` 正交归一）、Hermiticity、重叠矩阵 $S \succ 0$、广义谱 $SPSx=\lambda Sx$（$0\le\lambda_i\le 1$）及精确物理迹 $N_{\mathrm{phys}}=\operatorname{Tr}(PS)$；
  - **真正独立的分子 $X$ 与分母 $I$ 误差判据**：交换能 $X$ 必须在覆盖 $N \le 32$ 的两条独立积分路线间交叉核对（如解析笛卡尔高斯基 ERI 对照独立三维球径向/Becke 或 Fourier 空间库仑积分，**严禁**仅用同一预计算 ERI 张量的两种收缩互相充当独立验证）；分母 $I = \int \rho^{4/3}$ 必须由两套独立阶数/网格求积交叉验证相对误差 $< 10^{-5}$（远严于会使 $C_1$ 误跨 $C_{\mathrm{PS}}$ 的 `0.06%` 偏差），并配精确整数/高精度 `cube_test` 判定；
  - 严格保留三态输出（`GATE_FAILED` / `CANDIDATE_REQUIRES_VERIFICATION` / `UNDECIDED`）：输入或覆盖校验失败一律输出 `GATE_FAILED`，**同时在独立字段/文件 `raw_exceedances` 中完整保留全部原始浮点超线记录**（任何原始超线永不静默丢弃或降格为 `UNDECIDED`）；所有 JSON 严格 RFC 8259（`allow_nan=False`，拒绝重复键）。
- **写权**：`stage4_track_4b3_vortex_counterexample/`（独立目录，绝不改动 Stage 3 `stage3_track_a3_counterexample_scan/` 产物）。

---

## 4. 严格受控的并发资源、队列与调度表

### 4.1 CPU、队列与总内存统一硬预算（活跃进程树峰值 RAM ≤ 40 GiB < 48 GiB，≤ 14–18 物理核）
- **队列与物理核防重叠协议**：保留共享宿主机的 `CRNT_BUILD_SLOTS=8`（遵守 `scripts/build_queue.sh:2` 全局一致锁规定），由主控在本 worktree 内**硬性限制同时活跃的 Lean 编译进程 ≤ 2 个**，分别经外层显式 `taskset` 固定到互斥双核对 **`10-11`** 与 **`12-13`**（绝不与全量数值包并发开启 3–4 路 Lean；所有数值子进程显式导出 `OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2`）。
- **以“活跃进程树剩余内存预算”为核心调度依据**（不用 `MemAvailable` 替代本项目的 40 GiB 硬上限）：主控按实测分析模块峰值 `8–9 GiB` 预留，确保任意时刻活跃任务预算和严格 **≤ 39 GiB ≤ 40 GiB < 48 GiB**。

| 工作包 | 执行模型 | 写权目录 / 新增 Lean 模块 | 互斥物理核亲和 | 单包峰值 RAM 硬预算 | 并发波次（防超 40 GiB） |
|---|---|---|---|---:|---|
| `WP-4A-0` | 主控（Gemini） | `lean/verify_all.sh`, `stage3_track_a3_counterexample_scan/make_summary.py` | 轻量本地 | ≤ 1 GiB | Wave 1（几分钟即完） |
| `WP-4A-1` | `codex` `gpt-6.3-astra xhigh` | `stage4_track_4a1_lean_hermite/`, `M1Hermite*.lean` | Python `5-7`；Lean `10-11`（队列，与 Python 分阶段不同时占满） | ≤ 9 GiB（分析 Lean ≤ 9 / 分片 Lean ≤ 3.5 / Python ≤ 4） | Wave 1（先过 Milestone 1） |
| `WP-4A-2` | `codex` `gpt-6.3-astra high` | `stage4_track_4a2_lean_lowcontrast/`, `M2ContrastData/Radial`, `SchurPSDL2Cost`, `M2LowContrast` | Lean `12-13`（队列） | ≤ 9 GiB（完整 Mathlib 分析模块） | Wave 1 |
| `WP-4A-3` | `claudeAgent` `claude-opus-5-5` | `stage4_track_4a3_lean_obstructions/`, `TwoCell*/TwoDroplet*/ConstantContact*`（6 模块） | Lean `12-13`（严格接续 4A-2 完成后启动，复用槽位） | ≤ 9 GiB（不与 4A-2 同时活跃） | **Wave 1b（4A-2 完后启）** |
| `WP-4B-1` | `codex` `gpt-6.3-astra xhigh` | `stage4_track_4b1_m1_infimum/` | `0-2`（3 核） | ≤ 7 GiB | Wave 1 |
| `WP-4B-2` | `codex` `gpt-6.3-astra xhigh` | `stage4_track_4b2_beyond_m1/` | `3-4`（2 核） | ≤ 6 GiB | Wave 1 |
| `WP-4B-3` | `claudeAgent` `claude-opus-5-5` | `stage4_track_4b3_vortex_counterexample/` | `8-9`（2 核） | ≤ 6 GiB | Wave 1 |
| **同时活跃峰值合计** | — | 全部写权严格互不重叠 | **10 数值核 + 4 Lean 核 = 14 物理核（≤ 18）** | **`1 + 9 + 9 + 7 + 6 + 6 = 38 GiB`（严格 ≤ 40 GiB < 48 GiB）** | 任意时刻 ≤ 2 路 Lean |

---

## 5. 验收、严格编译审计、JSON 边界与回滚条件

1. **开工前硬前提**：
   - 本 `STAGE4_PLAN.md` 通过双跨模型零上下文 `design-review`（`codex` `gpt-6.3-astra xhigh` + `claudeAgent` `claude-opus-5-5 xhigh`），双路均达到 **`0 P0 / 0 P1`**；
   - 随即先提交前置本地 commit 固化 `STAGE4_PLAN.md` 与清理后的 `stage4_probe_lean_1100/`、`stage4_probe_m1_infimum/` 基线（路径脱敏、`assemble.py` 兼容缺省历史日志 + `.gitignore` 忽略 `.work/`、`*.log`、`*.npz` 与缓存），确保全部实现包从洁净 commit 启动。
2. **新增 Lean 源码统一严格编译与全量审计（主控集成）**：
   - 所有分包完成后，由主控按拓扑依赖顺序在 `.lake/build/lib/lean/PerdewSunSchurPSD/` 下对**全部新增 `.lean` 源文件执行 `lean -DwarningAsError=true` 严格编译**（原型 `.work/` 产物与正式 `.olean` 完全隔离）；
   - 主控核对 `lean/PerdewSunSchurPSD/*.lean` 全目录源码清单与 `lean/verify_all.sh` 模块注册表、命名空间、全部公开声明（含 `theorem` / `@[simp] theorem` / 新声明形式）一一对应；
   - 因 `verify_all.sh:129` 启动时默认截断目标日志文件，正式审计**强制使用 `verify_all.sh --log <scratch_path>`** 运行至完全退出码 `0` 后，再原子替换正式 `FullAxiomAudit.log`（失败时原已签收 `FullAxiomAudit.log` 完好不动），确认零 `sorry`/`admit`/`native_decide`/禁忌词，仅 `[propext, Classical.choice, Quot.sound]` 或 `[]`。
3. **JSON 严格验收范围与历史资产边界**：
   - 使用统一严格校验器（RFC 8259：`parse_constant` 拒绝 `NaN`/`Infinity` + `object_pairs_hook` 拒绝重复键）检验 **Stage 3 全部 20/20 JSON + Stage 4 全部新增 JSON（含 `STAGE4_COST_CURVE.json`、各包 `summary.json` 及探针 `PROBE_*_RESULT.json`）**，要求 100% 通过；
   - 历史遗留的 0 字节文件 `m1_push_1174/repaired_tighter_certificate.json`（HEAD 中既已存在）明确列为**只读不动历史资产**（未经本人授权不删除亦不伪造），不计入 Stage 3–4 严格 JSON 校验失败项。
4. **交付前跨模型代码盲审与原子提交**：
   - 所有新增 Lean 与核心代码经双路独立跨模型代码盲审（非作者、零父历史，`0 P0 / 0 P1`）；
   - 由 Gemini/Claude 更新 `REPORT.md`（无个人绝对路径泄露）；
   - 按路径清点归档（无 `.work/`、无 `__pycache__`、无 ELF、无个人路径泄露，保留必要失败证据与可复现 JSON/脚本），在 `t3/w4-perdew-sun-bound` 提交本地原子 commit（严禁 `git push`，`git status --short` 为空），汇报新 SHA 进入总控 §21 双路终审。
