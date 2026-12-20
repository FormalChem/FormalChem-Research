# W4-1B Stage 3 双轨攻坚设计方案（v2 · 已合并 Codex GPT-6.3-Astra 与 Claude Opus 5.5 双路盲审修订）

- **基线提交**：分支 `t3/w4-perdew-sun-bound`，commit `02f9d8a454b222c1a4fd5efef71252957c08a1f2`（已通过 Claude Opus 5.5 R2 + GPT-6.2-Astra R4 双路零上下文对抗性审查，`0 P0 / 0 P1`）。
- **唯一可写目录**：`attempts/Conjectures/W4_PerdewSunNewTools/`（严禁改动 `ChemPaperLib/`、`Papers/`、`vendor/`、`lakefile.toml`、`lean-toolchain`、`lake-manifest.json`；严禁 `git push`）。
- **资源硬边界**：纯 CPU/RAM，全部并行任务总逻辑 CPU 亲和数与 OS 线程严格受控（总 CPU 核预算 $\le 20$，总 RSS $\le 48\text{ GiB}$），零 GPU / 零 Slurm。Lean 构建**一律走仓内 `./scripts/build_queue.sh`**（禁止私设 `/tmp` 锁文件，禁止绕过队列直接起多路 `lake`）。
- **精确常数口径**（三维单自旋通道 $q=1$，$0 \preceq \gamma \preceq I$，$\rho(x)=\gamma(x,x)$）：
  - Dirac 常数：$C_{\mathrm{Dirac}} := \frac{3}{4}(6/\pi)^{1/3} \approx 0.9305257363491$（$F_x = 1$）；
  - $N=1$ Lane–Emden（$n=3$）锐常数：$C_1 \approx 1.0918171857861902$（$F_x \approx 1.1733336792$）；
  - **Perdew–Sun 原猜想精确阈值（禁止向下舍入）**：
    $$C_{\mathrm{PS}} := \frac{1174}{1000}\,C_{\mathrm{Dirac}} = \frac{1174}{1000}\cdot\frac{3}{4}\left(\frac{6}{\pi}\right)^{1/3} = 1.092437214473843429352359996\dots$$
    在所有 Lean 与有理认证中**一律采用精确立方比较** $\frac{32\pi}{81} C^3 \lessgtr \left(\frac{1174}{1000}\right)^3$（或 `1174 / 1000 * diracConstant`）：
    - 证伪门槛严格为 $X(\gamma) / I[\rho] > C_{\mathrm{PS}}$（即存在显式有理数 $q$ 满足 $q^3 \cdot \frac{32\pi}{81} > (1174/1000)^3$ 且 $X(\gamma) \ge q \cdot I[\rho]$，$0 < I[\rho] < \infty$）；
    - 正向证明门槛严格为存在有理数 $q$ 满足 $q^3 \cdot \frac{32\pi}{81} < (1174/1000)^3$ 且对所有状态成立 `extendedExchangeMagnitude γ ≤ ENNReal.ofReal q * extendedDensityMoment γ`（非零有限矩态同时推出严格比值 $X/I \le q < C_{\mathrm{PS}}$）。
  - **当前 M1 连续严格认证纪录**（C++17 + Python `Fraction`）：有理上界 $q_{\mathrm{rec}} = 1093740834191 / 10^{12} < 1093741 / 10^6$（$F_x \le 1.175400949663 < 1.175401$），距 $C_{\mathrm{PS}}$ 余 `0.00130362`；
  - **当前 M1 纯 Lean 4.34.1 内核纪录**（零 C++ TCB）：$C \le 1188/1000 = 1.188$（`M1CertData.lean` + `M1AllDensityCertified.lean`）。

---

## 1. 外部实践与 2024–2026 文献处置（External Practice Disposition）

本轮检索日期：**2026-12-13**；复核了 Ye Li 仓库与 Pálsson Lean 档案。

| 文献 / 既有资产 | 核心结果与方法 | Stage 3 处置 | 具体理由与落点 |
|---|---|---|---|
| **Lewin–Lieb–Seiringer (LMP 2022, arXiv:2203.12473)** | HF 交换界 $C \le 1.2490$、一般 $C_{\mathrm{LO}} \le 1.5765$ | `adopted`（历史基线） | 已超越（C++17 `1.093741`、纯 Lean `1.188`），继续作对照 |
| **Ye Li（2026 年 10 月投稿 Phys. Rev. A 手稿与公开证书仓库）** | $C_{\mathrm{LO}} \le 1.5342$、纯交换证书 $C \le 1.2097$（`pkupkupku123/improvement-lieb-oxford-bound`） | `adopted`（历史基线） | 已超越，继续作交换基线（注：系投稿手稿及公开证书，非已刊定稿） |
| **Gunnar K. Pálsson (Dec 2026, arXiv:2612.12980; `scatterer/lieb-oxford-lean-archive`)** | 证明多体总 $C_{\mathrm{LO}} < C_0 \approx 1.4508$：减去局域密度屏蔽势并保留正重叠能 $\langle L\rangle$ 与密度变化能；Lean/Mathlib 4.36.0 共 77 模块（73 证明 + 2 声明 + 2 审计，串行 17–30 min） | `pilot-verify`（轨道 A2）+ `adopted`（仅借鉴模块分离与独立审计结构） | (1) 轨道 A2 借鉴其非局域中和半径与重叠/密度变化思路（须针对交换孔独立重证，不直接套用多体 $\langle L\rangle$）；(2) 轨道 B2 仅借鉴分片与独立审计组织方式，**不以 4.36.0 耗时外推本机 4.34.1 数值分片性能** |
| **Csirik (Oct 2026, arXiv:2610.20910)** | Jellium 与 UEG 能量相等 | `not applicable` | 仅涉均匀极限，不控制非均匀间隙 |
| **Mazziotti 2-RDM $P/Q/G/T_1/T_2$ 与我方 `beyond_schur_attack` §3.5** | 三半占球（3×3 有限模压缩）上，粒子–空穴联合相位条件将 Schur 9.8% 间隙闭合（`0.863168 → 0.778543 = physical`） | `pilot-verify`（轨道 A1） | 此前仅是**有限模**结果且未与 `1.09374` 底座联合；轨道 A1 必须先建立严格连续空间提升，再测试增量收益 |
| **Stage 1–2 单块局域 Schur-PSD（`m1_cert_10938`、`m1_beyond/multiscale_obstruction`）** | 14 阶 Mellin 调制停在 `1.0935–1.0937`，连续极限位于 $[1.091817, 1.093741]$ | `rejected`（禁止原地微调单块参数） | 仅作轨道 A1/A2 的对偶底座与轨道 B2 的纯 Lean 内核化目标 |
| **Stage 1–2 已证壁垒（`StructuralObstructions.lean`、`track_a_proj_wigner`）** | 排除：(1) 纯上侧迹浴盆（$N=216$ 球地板 `1.10838`）；(2) 单球/两球非负跨区模板（下限 `1.45079`）；(3) 绝对值/正部三点代理（Walsh $M^{1/6}$ 发散）；(4) 带符号 $D_k$ + 可加两点边权（退化为 $X\le D[\rho]$）；(5) 固定紧 $G$-探针与二次规范 Husimi（规范提升下趋零）；(6) 二模三区纯乘积界（$3/8 > 1/4$） | `adopted`（硬禁区约束） | 轨道 A 所有新构造必须逐条通过这 6 项禁区回归检查 |

---

## 2. 既有代码基线与接口冻结策略

- **既有 8 个已审计 Lean 模块（187/187 PASS，`lean/verify_all.sh`）**：Stage 3 全程**严格只读不改**。
- **冻结接口模块（`lean/PerdewSunSchurPSD/M1MellinAPI.lean`）**：在 WP-B1/B2 放量前由 WP-B1 率先落地并冻结，统一以下对象，消除 B1/B2 合并返工：
  1. **连续无奇点 $\varphi$ 辅助函数**（解决 Codex P0-3）：统一定义
     $$\varphi(z) := \int_0^1 e^{-sz}\,ds,$$
     导出 $\varphi(0)=1$ 与 $z\ne 0$ 时 $\varphi(z)=(1-e^{-z})/z$；成对 Yukawa 核按等率连续闭式 $\frac{a^2 b^2}{4\pi(a+b)} e^{-\min(a,b)r}\varphi(|b-a|r)$ 统一表达（$a=b$ 时自动等于 $\frac{a^3}{8\pi}e^{-ar}$，不再依赖零测集排除）。
  2. **完整 Mellin + Yukawa + Degree-2 Hermite 核与接触代价结构** `MellinCertSpec`（含 7 块/多块 Bochner 调制、$m\le 2$ Hermite、Yukawa 与接触代价 $c_0 = \sum_{b,r} v_{b,r,0}^2$）。
  3. **显式接口签名**：
     - 核正性（含接触项）定理签名 `mellin_contact_psd_on_truncation`（由 WP-B1 承担独立内核证明，彻底补齐 `DERIVATION_AND_CONTACT_TERM.md:320` 的 $m=2$ Hermite + Yukawa `hF` 缺口）；
     - 归约不等式谓词 `MellinReducedOK spec`（由 WP-B2 在纯 Lean 内核用 `decide +kernel` 证明，零 `native_decide`）。

---

## 3. 轨道 A：正面决战 Perdew–Sun 原猜想本体（$C \le C_{\mathrm{PS}}$，证出或证伪）

拆分为 **3 个写权完全不相交的并行子包**，全部允许三个诚实结果分支：**突破（`BREAKTHROUGH`）**、**严格障碍（`OBSTRUCTION`）**、或**未决（`PARTIAL/UNDECIDED`，保留原始残差、适用范围与最近可验证证书）**。各子包仅在自身目录内产出独立证书，**绝不修改 `m1_cert_10938/`**。

### 3.1 WP-A1：合法连续三点行列式 + 规范协变 Hadamard 联合对偶（`stage3_track_a1_3pt_2rdm/`）
- **严格连续空间提升接口（解决 Codex P0-1 & P1-1 & Claude P1-5）**：
  - **严禁**把有限模 $0\le A\le I_3$ 相位区间条件直接套用于连续点核 $P(x_i,x_j)$ 或未经修正的块质量 $b_{ij}$（二模反例 $3/8>1/4$ 已证该做法非法！）；
  - **注记**：依据 `StructuralObstructions.lean:1253`（`projection_bound_implies_contraction_bound`），“不失一般性设 $\gamma=P$ 为正交投影”仅在**对一切有限秩正交投影证明统一常数 $X(P) \le C\cdot I[\rho]$** 后才可抬升至一般收缩 $0\preceq\gamma\preceq I$，不可在泛函层面直接跳过检验。
  - 采用以下**两条数学上严格合法的连续提升路线**：
    1. **路线 A1-a（连续带符号三点环测度与行列式测度联合框架）**：对任意投影 $P$，在合法三角形域 $\mathcal{T}_3 := \{(a_1,a_2,a_3,r_{12},r_{23},r_{31}) : r_{ij}\text{ 满足三角不等式}\}$（扣除整体缩放后 5 维连续变量）上**分别定义**带符号三点环测度 $\nu_{\mathrm{ring}}$（承载 $s_{123} := \operatorname{Re}(P(x_1,x_2)P(x_2,x_3)P(x_3,x_1))$，**绝不**用 $|P_{12}P_{23}P_{31}|$ 或正部替换，避免 Walsh $M^{1/6}$ 发散）与三点行列式非负测度 $\nu_{D_3}$（承载 $D_3(x_1,x_2,x_3) \ge 0$），避免将二者边缘权重混用：
       - **原始可行性约束（Primal feasibility）**：(i) 逐点 $D_3(x_1,x_2,x_3) = \rho_1\rho_2\rho_3 - \rho_1|P_{23}|^2 - \rho_2|P_{31}|^2 - \rho_3|P_{12}|^2 + 2 s_{123} \ge 0$（对秩 $N$ 投影满足边缘 $\int D_3\,dx_3 = (N-2)D_2$，因此**不**单独对 $D_3$ 施无 $N$-依赖的可加边缘化，仅对不可分一次齐次三体核 $W_3 \ge 0$ 施 $\iiint W_3 D_3 \ge 0$）；(ii) 精确投影环缩并恒等式 $\int_{\mathbb{R}^3} s_{123}\,dx_3 = |P(x_1,x_2)|^2$（与 $N$ 无关，作为连接 $\nu_{\mathrm{ring}}$ 与二点测度 $\mu_2$ 的精确等式约束）；(iii) 显式二点边缘一致性约束。
       - **对偶目标方向（Dual witness）**：拉格朗日对偶将非负乘子 $W_3 \ge 0$ 配于 $D_3 \ge 0$、将自由实乘子 $\lambda(x_1,x_2)$ 配于等式 $\int s_{123}\,dx_3 - |P_{12}|^2 = 0$，通过消去自由符号变量 $s_{123}$（要求对偶项中 $s_{123}$ 系数为零：$2 W_3 + \text{sym}(\lambda) = 0$ 仅在允许子空间或带界耦合下成立）来紧缩二点有效核的上界，从而避免符号方向相抵空转。
    2. **路线 A1-b（多模修正块压缩 + 规范协变 Hadamard $B = wP$）**：
       - 若使用三区块质量，仅使用已证的多模修正不等式 $\sum_{i<j} b_{ij} \le \prod d_i + \prod(1-d_i) + \frac{1}{2}\sum_i(d_i^2 - b_{ii})$（严格限定于 $Q\in[1,2]$ 区域）；
       - 对 Hadamard 探针 $B(x,y)=w(a(x),a(y),|x-y|)P(x,y)$，显式要求 $w$ 为 $1/2$-齐次且 $\iint |wP|^2 < \infty$，检验 $\operatorname{Tr}(B^* P B(I-P)) \ge 0$（严格在任意局部规范变换 $U_\phi$ 下不变）。
- **门控与消融实验（Gate A1-0 & Gate A1-1）**：
  - **Gate A1-0（合法性回归门控，必先通过）**：在真实物理态（UEG、Lane–Emden、core-halo、multi-droplet、$8^k$ Walsh 投影、二次 chirp 态）及二模 $3/8>1/4$ 反例上验证：全部物理态严格可行（无误杀、Walsh 与 chirp 不发散），且原二点 Schur 对偶可无损嵌入。
  - **Gate A1-1（同分辨率三步消融）**：在同一离散化上依次对比：(i) 原始二点 Schur 底座 $\to$ (ii) 补齐同分辨率完整频谱约束后的二点 Schur（排除 `lp_atoms.csv` 已有的 `H_min=-0.481` 伪效应）$\to$ (iii) 叠加带符号三点/多模/Hadamard 约束后的联合对偶值，准确量化纯粹超越 Schur 的真实降幅，并给出 `BREAKTHROUGH` / `OBSTRUCTION` / `UNDECIDED` 明确分叉。

### 3.2 WP-A2：下侧 Schur-PSD + 非局域行乘子联合泛函与 Pálsson 交换孔屏蔽（`stage3_track_a2_nonlocal_palsson/`）
- **修正后的严格联合泛函与端点核验（解决 Claude P0-1 & Codex P1-2）**：
  - 对任意允许的接触修正下侧 Schur-PSD 核族 $F \in \mathcal{F}_{\mathrm{adm}}$（显式带有依赖 $F$ 自身的接触系数 $c_0(F) := \sum_{b,r} v_{b,r,0}^2 \ge 0$，满足 $c_0(0)=0$，且对一切有限秩 1-RDM 满足 $c_0(F)\int\rho^2/a^2 + \iint F_{\mathrm{off}}|\gamma|^2 \ge 0$）与任意可测非负行乘子 $\mu : \mathbb{R}^3 \to [0,\infty)$，定义
    $$\mathcal{J}_{F,\mu}[\rho] := c_0(F)\int_{\mathbb{R}^3}\frac{\rho(x)^2}{a(x)^2}\,dx + \int_{\mathbb{R}^3}\rho(x)\mu(x)\,dx + \frac{1}{2}\iint_{\mathbb{R}^3\times\mathbb{R}^3}\left(\frac{1}{|x-y|} + 2F_{\mathrm{off}}(x,y) - \mu(x) - \mu(y)\right)_+\rho(x)\rho(y)\,dx\,dy.$$
  - **严格证明**（Codex P1-2 已独立验证）：令 $q=|\gamma|^2 \le \rho_x\rho_y$、$\int q(x,y)\,dy \le \rho_x$，则
    $$X(\gamma) \le c_0(F)\int\frac{\rho^2}{a^2} + \frac{1}{2}\iint\left(\frac{1}{|x-y|}+2F_{\mathrm{off}}\right)q \le \mathcal{J}_{F,\mu}[\rho].$$
  - **严格两端点核验（修正旧稿两处误述）**：
    - 在任意总质量 $\int\rho = 1$ 的纯态（含 $N=1$ Lane–Emden）上，取 $F=0$（此时 $c_0(0)=0$！）与 $\mu \equiv 0$，得 $\mathcal{J}_{0,0}[\rho] = D[\rho] \le C_1 I[\rho]$（`1.091817 < C_PS`）；
    - 在有限秩均匀域密度 $\rho = \rho_0\mathbf{1}_\Omega$ 上，取 M2 13 原子纯下侧 Schur-PSD 核 $F_{\mathrm{M2}}$（$c_0(F_{\mathrm{M2}})=0$）与 $\mu \equiv \alpha\rho_0^{1/3}$，得 $\mathcal{J}_{F_{\mathrm{M2}},\mu}[\rho] \le 1.038715\,I[\rho]$（`< C_PS`；不声称在发散的无限体积 UEG 上直接求 $\iint \rho\rho/r$）；
    - 当 $\int\rho < 1$ 或支撑无界导致中和半径 $R_\rho(x) := \inf\{R \ge 0 : \int_{B(x,R)}\rho \ge 1\}$ 无有限解时，显式约定 $R_\rho(x) = +\infty$（对应 $\mu(x) = 0$，自然退化回 $N=1$ 端点！）。
  - **同步探索 Pálsson 交换孔屏蔽势分解**：在交换孔 $0\le h_x(y)\le\rho(y), \int h_x\le 1$ 上，研究能否构造独立于多体 $\langle L\rangle$ 的交换孔专属屏蔽势 $w_x(y)$ + 密度变化正剩余项，或与下侧 $F$ 联合将 $\mathcal{J}_{F,\mu}[\rho]$ 显式上界化为对所有密度一致成立的常数 $C < C_{\mathrm{PS}}$。
- **门控（Gate A2-1 & Gate A2-2）**：
  - **Gate A2-1（数值筛选 / 必要条件）**：在有限密度测试库（有限大均匀球 $N=216$、Lane–Emden、多液滴、core-halo、双层陡变密度、反向对抗优化密度 $\rho$）上求解 $\inf_{F\in\mathcal{F},\,\mu\ge 0} \mathcal{J}_{F,\mu}[\rho]/I[\rho]$，明确该测试只给出必要条件（不替代全密度 $\sup_\rho$ 证明）。
  - **Gate A2-2（严格分叉）**：
    - `BREAKTHROUGH`：给出**显式全局构造** $\rho \mapsto (F_\rho, \mu_\rho)$（或统一存在性证明）并严格证明对所有允许密度 $\mathcal{J}_{F_\rho,\mu_\rho}[\rho] \le q\cdot I[\rho]$（$q < C_{\mathrm{PS}}$）；
    - `OBSTRUCTION`：给出具体密度 $\rho^*$ 与对称非负 $q(x,y) \le \rho^*\rho^*$（$\int q \le \rho^*$），证明该 $q$ 对允许核族中**全部** $F$ 满足接触修正下侧正性且 $\frac{1}{2}\iint q/|x-y| > C_{\mathrm{PS}} I[\rho^*]$；
    - `UNDECIDED`：若筛选数值 $< C_{\mathrm{PS}}$ 但尚无全局显式构造，或受限于有限字典，如实记录残差、测试集范围与最近可验证界。

### 3.3 WP-A3：大 $N$（$N\in\{2,3,4,5,6,8,10,12,16\}$）破缺对称性反例搜索与接触后微扰分析（`stage3_track_a3_counterexample_scan/`）
- **修正后的物理与内存工程方案（解决 Codex P0-2 & P1-3 & Claude P2-5/P2-8）**：
  1. **接触后重叠与非光滑微扰分析**：Lane–Emden 液滴紧支（半径 $R_{\mathrm{LE}}$），中心距 $L \ge 2 R_{\mathrm{LE}}$ 时 $X/I \equiv C_1$ 恒定；因此重点研究**首次接触后重叠**（$L < 2 R_{\mathrm{LE}}$）、同心/偏心轨道旋转与分数占据路径 $\lambda_i(t)$（显式追踪真空区 $t^{4/3}$ 非整数幂行为，不预设二阶光滑性或严格二阶负定性），数值检验 $X/I - C_1$ 是否存在正上升方向。
  2. **低内存分块直接收缩的大 $N$ 变分扫描**：扫描 $N \in \{2,3,4,5,6,8,10,12,16\}$（抽样集合），覆盖实/复 $s,p,d,f$ 高斯基（含多高斯近似尖点基，直接作为合法有限秩高斯态评估，不声称精确拟合 Slater 尖点）、柱面/环面/多面体壳层、非共线多中心、复涡旋与分数占据 $\lambda_i \in (0,1]$。**禁止构造完整 4 指标 ERI 张量**（166 基函数单个 `float64` 张量即占 5.66 GiB、`complex128` 占 11.31 GiB，构造期多副本可达 22.6 GiB），全部采用**按壳层/批次直接收缩（Direct SCF 风格）**将峰值 RSS 硬控在 $\le 4\text{ GiB}$！
  3. **严格反例复核与 Lean 门槛**：
     - 筛选阈值先用 `> C_1`（`1.0918172`），一旦发现 `> C_1` 立即用三套独立求积校验**分子 $X$（解析 ERI + 独立求积）与分母 $I = \int\rho^{4/3}$（细球坐标 + 细笛卡尔 + Lebedev）**，并核查正交归一与占据范围；
     - 只有严格满足 $X/I > C_{\mathrm{PS}} = \frac{1174}{1000}C_{\mathrm{Dirac}} \approx 1.0924372144738434\dots$（含严格误差棒留白）才触发冻结轨道系数、有理化正交归一构造与纯 Lean 4 `FiniteRankRDM` 内核反例定理（含 `Integrable ρ^{4/3}`、`exchangeMagnitude γ ≥ q * ∫ρ^{4/3}` 及立方比较 $q > C_{\mathrm{PS}}$）。

---

## 4. 轨道 B：100% 纯 Lean 4.34.1 内核化（零 C++17 TCB、零纸面桥、零 `native_decide`）

### 4.1 WP-B1：基于 $S_n$ 截断 + AM–GM 接触界的极简接触项桥与新核族 `hF` 内核证明（`M1MellinAPI.lean` + `M1ContactBridge.lean`）
采纳 Codex P1-4 的革命性简化路线 + Codex P0-3/P1-6 + Claude P1-1/P1-2，彻底省去 6 块重型 Mathlib 依赖，将证明压缩到清晰、自洽、零 `sorry`：
1. **先冻结 `M1MellinAPI.lean`**：定义 $\varphi(z)=\int_0^1 e^{-sz}\,ds$、完整的 Mellin（`1`, $\cos(\omega\log t)$, $e^{-\beta\log^2 t}$）+ 阶 $m\le 2$ Hermite–Laguerre + Yukawa 核与接触代价 $c_0$，以及抽象归约条件 `MellinReducedOK`。
2. **`M1ContactBridge.lean` 核心证明链（无需重建可测轨道、无需 $C_c^\infty$ 稠密性、无需 Gram–Schmidt、无需 Young/HLS！）**：
   - 令 $a(x) := \rho(x)^{1/3}$，对任意 $n \in \mathbb{N}_+$ 定义截断集
     $$S_n := \{x \in \mathbb{R}^3 : \|x\| \le n,\; 1/n \le a(x) \le n\}$$
     （仅依赖 `density γ` 的可测性，由 `FiniteRankRDM.overlap_integrable` 直接给出，无需单独假设单个 $\phi_i$ 可测！）。
   - 将统一 Fourier 振幅乘以 $\mathbf{1}_{S_n}(x)$ 与动量正高斯阻尼 $e^{-\varepsilon\|k\|^2}$，直接应用既有 `schur_psd_integral_nonneg` 得 $Q_{\varepsilon,n} \ge 0$。
   - **接触项一步 AM–GM 上界（无需对接触项取 $\varepsilon\to 0^+$！）**：利用 $|\Phi_b|\le 1$、$|\gamma(x,y)|^2\le\rho(x)\rho(y)$、AM–GM $2uv\le u^2+v^2$ 与 $\int G_\varepsilon = 1$，对**任意** $\varepsilon>0$ 直接得到：
     $$\sum_{b,r} v_{b,r,0}^2 \iint_{S_n\times S_n} G_\varepsilon(x-y)\frac{\Phi_b(\log(a(x)/a(y)))}{a(x)a(y)}|\gamma(x,y)|^2 \le c_0 \int_{S_n} \frac{\rho(x)^2}{a(x)^2}\,dx = c_0\int_{S_n}\rho(x)^{4/3}\,dx.$$
   - **新核族 `hF` 内核证明（补齐 $m=2$ Hermite 与 Yukawa）**：
     - $m\le 2$ Hermite–Laguerre 特征逆 Fourier 变换（推广 `M1AllDensityMaster.lean:95` 的高斯二阶矩至阶 $d\le 4$）；
     - 单个 Yukawa 交叉项保持 $e^{-\varepsilon\|k\|^2}$ 正阻尼经 Laplace–Gaussian 积分后取 $\varepsilon\to 0^+$；成对 Yukawa 项利用 $O(\|k\|^{-4}) \in L^1(\mathbb{R}^3)$ 直接由 Fubini + $\varphi(z)=\int_0^1 e^{-sz}\,ds$ 导出（含等率闭式 $\frac{a^3}{8\pi}e^{-ar}$）；
     - 固定 $n$ 时非接触核在 $S_n\times S_n$ 上受统一界 $C_n(1 + 1/\|x-y\|)$ 支配，由控制收敛令 $\varepsilon\to 0^+$ 得截断接触正性：
       $$c_0\int_{S_n}\rho^{4/3} + \iint_{S_n\times S_n} F_{\mathrm{off}}|\gamma|^2 \ge 0.$$
   - **提升与单调收敛 $n\to\infty$**：在 $S_n\times S_n$ 上结合 `MellinReducedOK` 与原行质量界，最后对非负交换能积分直接应用 Mathlib `lintegral_iSup'` 令 $n\to\infty$，无条件导出：
     - `m1_mellin_contact_bound_of_integrable`（实值有限秩版）；
     - `m1_mellin_contact_bound_ennreal`（无任何额外可积假设的 `ENNReal` 有限秩版）；
     - `m1_mellin_contact_bound_countable_trace`（**新增可数谱有限迹 1-RDM 扩展**，证 $\rho_M\uparrow\rho$、核逐点 a.e. 收敛并应用 Fatou 引理，使纯 Lean 终定理真正覆盖无限秩有限迹 1-RDM！）。
   - **门控区分**：WP-B1 完成即交付“条件终定理（以 `MellinReducedOK` 为显式参数，含新族 `hF` 全内核证明）”；待 WP-B2 证出具体证书的 `MellinReducedOK` 后合并为“无条件记录定理”。

### 4.2 WP-B2：抗溢出、原型实测驱动的纯 Lean 4.34.1 内核区间认证（`stage3_track_b2_lean_cert/` + `lean/PerdewSunSchurPSD/M1Mellin*.lean`）
严格修正 Codex P0-4 / P1-5 与 Claude P1-4，**严禁分离定点求值大多项式 × 极小指数，严禁无实测承诺虚假编译时长**：

1. **Step B2-0（已完成实测基准，产物 `stage3_track_b2_lean_cert/PROTO_B2_0_BENCHMARK.json` & `M1MellinProto.lean`）**：
   - 在无重 Mathlib 导入的纯 `Nat` Lean 4.34.1 模块中，采用**联合 $z^j e^{-z}$ 衰减截尾 + 小 $\theta$ 归一化（$V/t^2$ 与 $V/(u t^3)$）+ 退化点换元 $x=(1-t)/(1+t)$ 与 16 阶 $\varphi(z)$ 级数 + 面板级 25 节点 $(4,4)$ 二元 Lagrange–Bernstein 模型**，**全部 4 类真实困难算例通过纯内核 `decide +kernel`**（零 `native_decide`）：
     - 大 $z$ 失败点（$\theta=1, u=16, p=800, z=102400$）：紧致包围 $V \in [-22.304342791, -22.304342790]$，彻底消除 `+462` 舍入爆炸；
     - 等率退化面板（$\theta\in[0.999,1], u\in[0.5,0.55]$）：80 节点精确通过（$W \le 2.9\times 10^{-5} < 3.0\times 10^{-5}$）；
     - 小 $\theta$ 尾部（$\theta\in(0, 2^{-33}]$，分界 $u=64$）：零下溢通过；
     - 活跃紧约束 56 因子面板（$\theta_0=0.7, u_0=0.6718$）：直接区间与 $(4,4)$ 二元 Bernstein 面板均通过。
   - **实测耗时与内存硬数字（`Lean 4.34.1`、`CRNT_BUILD_SLOTS=2`）**：
     - 既有 877 叶 `M1CertData.lean` 锚点：纯编译 **47 s**（含排队 65.36 s），峰值 RSS **1.07 GiB**（1,121,128 KiB）；
     - 仅编译定义启动基线：**6.23 s**，0.81 GiB（848,132 KiB）；
     - 单个 56 因子面板：**15.58 s**，1.81 GiB（1,902,528 KiB）；
     - 10 面板批次（205 去重节点）：**40.44 s**（**边际 2.76 s/面板**），峰值 RSS **3.94 GiB**（4,133,752 KiB）；
     - **原型定点细节注记（Codex R2 P2）**：原型中 `M1MellinProto.lean:141–143` 的 `pref + 1` 在第 7 宽度 $p$ 上不足以逐项向上舍入（真值在 `pref+3` 与 `pref+4` 之间）；正式 `M1MellinInterval.lean` 实数 soundness 证明必须采用**严格向上除法 + 严格向上平方根**（或显式证明累计误差界），绝不沿用 `pref + 1`；
     - **关键外推结论**：在 JSON 的两组 56 因子（13 宽度 $\times$ 13 衰减 = 195 组 Gaussian + 169 组 Yukawa）knot 候选 `K1`（62 knots，4,216 面板，JSON 键名 `tiers.tier1`）与 `K2`（136 knots，4,823 面板，JSON 键名 `tiers.tier2`）上，双槽纯内核预计需 **2.37–2.72 小时（25 节点/面板）至 33.4–38.2 小时（289 节点/面板）**，**不支持承诺 5–30 分钟直接编译原 56 因子全证书**！

2. **基于实测数据的递进门控推进路线（B2-0b 探针 $\to$ 交付档位 Tier 1 $\to$ Tier 2 压缩门控）**：
   - **Step B2-0b（实数层 + 低因子实测准入探针，可在 `M1MellinAPI.lean` 冻结前立即启动）**：
     1. 离线（Python，通过同一 2 槽队列限流）专门面向 Lean 内核成本重新优化**真正低因子** Mellin+Yukawa+Hermite+Contact 候选（$4\text{--}6$ 宽度 $\times 4\text{--}6$ 衰减 + $2\text{--}4$ 调制块；单面板内核成本按组访问数 $\propto (2p+p^2+y^2)$ 近似缩放），产出真实全域低因子候选（首选 `< 1.10`，降级目标 `< 1.105`）；
     2. 编写 `M1MellinInterval.lean`（采用严格向上除法/向上平方根与完整实数 soundness 证明）并在**代表性分片（含实数层、覆盖树与聚合开销）**上实测单分片编译耗时与峰值 RSS，据此反算总面板预算与是否进入全量构建。
   - **Step B2-1（交付档位 Tier 1：纯内核端到端闭环，实测预算 $\le 15$ 分钟）**：
     - **交付要求**：`M1MellinInterval.lean`（完整实数 soundness）+ 低因子分片 `decide +kernel` + `M1ContactBridge.lean` 端到端闭环，100% 零 `native_decide`、零 `sorry`、零自定义公理；
     - **质量目标与诚实降级分支**：首选常数 **`C < 1.10`**，降级目标 **`C < 1.105`**；若经实测准入后两档均无法在 $\le 15$ 分钟预算内达成，则交付该预算内最紧的 100% 可复现纯内核端到端证书（显著优于既有 `1.188`），并归档实测成本曲线与 `UNDECIDED` 诊断，绝不硬撑或虚假承诺。
   - **Step B2-2（交付档位 Tier 2 纪录级压缩门控：向 `C < 1.093741` 或轨道 A 新突破 `< C_PS` 冲刺）**：
     - 在 Tier 1 贯通后，离线开展“因子稀疏化 + 自适应粗细面板（仅在紧约束带加密、大裕度区大步长）”压缩实验，计入覆盖树与聚合开销后定量测算达成 `C < 1.093741`（或轨道 A 突破界 `< C_PS`）的预计双槽 wall-clock：
       - 若外推总编译时间 $\le 45$ 分钟且单分片峰值 RSS $\le 4.5\text{ GiB}$ $\implies$ 启动全量分片纯 Lean 内核构建并产出精确有理严格上界 $q < 1093741/10^6$（或 $q < C_{\mathrm{PS}}$）的无条件终定理；
       - 若压缩后仍超出 45 分钟预算 $\implies$ 交付在 $\le 45$ 分钟预算内可 100% 复现的最紧纯 Lean 内核证书，同时如实归档实测成本曲线与 `UNDECIDED` 说明，绝不以 `native_decide` 或 C++ 冒充纯内核。

---

## 5. 并行工作包、互斥 CPU 亲和掩码与严格写权矩阵

设计复审（0 P0）通过后，5 个工作包立即并行启动：**WP-A1/A2/A3 独占核 `0–9`**，**WP-B1 与 WP-B2（含 B2 的全部离线 Python/C++ 求解器与全部 Lean 编译）共同受控于核 `10–17` 上的 2 槽队列**，实现硬核互斥、零重叠。WP-B1 率先冻结 `M1MellinAPI.lean`，在此期间 WP-B2 同步推进无依赖的 Step B2-0b（离线低因子搜索 + `M1MellinInterval.lean` 实数层）不空转：

| 工作包 | 模型 / 通道 | 严格独占写权路径 | 互斥 CPU 掩码与 RSS 硬限 | 关键交付与门控 |
|---|---|---|---|---|
| **WP-A1** | `codex` (`gpt-6.3-astra` `xhigh`) | `stage3_track_a1_3pt_2rdm/` | `taskset -c 0-2`（3 核）、`OMP/OPENBLAS=2`、进程树 RSS ≤ 6 GiB | Gate A1-0 合法性回归 $\to$ Gate A1-1 同分辨率三步消融 |
| **WP-A2** | `codex` (`gpt-6.3-astra` `xhigh`) | `stage3_track_a2_nonlocal_palsson/` | `taskset -c 3-5`（3 核）、`OMP/OPENBLAS=2`、进程树 RSS ≤ 6 GiB | Gate A2-1 联合泛函筛选 $\to$ Gate A2-2 全局构造 / 障碍 / 未决 |
| **WP-A3** | `claudeAgent` (`claude-opus-5-5` `high`) 或 `codex` (`gpt-6.3-astra` `high`) | `stage3_track_a3_counterexample_scan/` | `taskset -c 6-9`（4 核）、`OMP/OPENBLAS=2`、进程树 RSS ≤ 6 GiB（无全量 ERI 张量） | 接触后微扰 + $N\le 16$ 分块直接扫描 + 三网格复核（阈值精确 $C_{\mathrm{PS}}$） |
| **WP-B1** | `codex` (`gpt-6.3-astra` `xhigh`) | `lean/PerdewSunSchurPSD/M1MellinAPI.lean`（先冻结）、`M1ContactBridge.lean`、`stage3_track_b1_bridge/` | 走 `taskset -c 10-17` 2 槽队列（槽 0=核 10–13，槽 1=核 14–17）、RSS ≤ 8 GiB | 冻结 `M1MellinAPI.lean` $\to$ 新族 `hF` + $S_n$/AM–GM 接触桥 + 可数有限迹 Fatou 定理 |
| **WP-B2** | `codex` (`gpt-6.3-astra` `xhigh`) | `stage3_track_b2_lean_cert/`、`lean/PerdewSunSchurPSD/M1MellinInterval.lean`、`M1MellinCertData*.lean`、`M1MellinShard*.lean`、`M1MellinCertified.lean` | **全部离线 Python/C++ 优化与 Lean 编译一律走同一 `taskset -c 10-17` 2 槽队列**（`OMP/OPENBLAS=2`）、RSS ≤ 10 GiB | Step B2-0b（低因子候选 + `M1MellinInterval.lean` 实数层 + 代表分片实测）$\to$ Tier 1 $\to$ Tier 2 门控 |
| **主控（Gemini）** | `antigravity_t3` (`gemini-4-neon`) | `STAGE3_PLAN.md`、`REPORT.md`、`lean/verify_all.sh`、`lean/PerdewSunSchurPSD/FullAxiomAudit.log`、最终拓扑重编与 git commit | 审计与重编同样继承 `taskset -c 10-17` 2 槽队列环境变量 | 接口验收、最终拓扑重编、`verify_all.sh` 增补与全量公理审计、面向人文稿与盲审闭环 |

- **总资源与进程树监控硬保障**：
  - 轨道 A 独占逻辑 CPU `0–9`（10 核，RSS ≤ 18 GiB）；轨道 B 全部离线求解与 Lean 编译独占逻辑 CPU `10–17`（2 槽 × 4 核 = 8 核，RSS ≤ 18 GiB）$\implies$ **全线物理核并集硬锁在 18 核（≤ 20 上限），总 RSS ≤ 36 GiB（≤ 48 GiB 上限），零核冲突**。
  - 各工作包在长计算脚本中记录 `/usr/bin/time -v`（RSS、wall time）并在超内存阈值时立刻中止退避；工作包自查公理时仅直接调用 `./scripts/verify_axioms.sh <Module> ...`，**严禁**调用会覆盖 `FullAxiomAudit.log` 的 `lean/verify_all.sh`（该脚本由主控在里程碑独占运行）。
- **Lean 构建与 B2 离线任务统一队列命令**（沿用 `lean/build_m2.sh` 规范，严禁改 `lakefile.toml`）：
  ```bash
  CRNT_BUILD_SLOTS=2 CRNT_LAKE_JOBS=2 CRNT_LEAN_THREADS=2 \
    taskset -c 10-17 ./scripts/build_queue.sh lake env lean -DwarningAsError=true \
    -o ".lake/build/lib/lean/PerdewSunSchurPSD/<Module>.olean" \
    "attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/<Module>.lean"
  ```
- **面向人文稿红线**：任何面向人的最终报告/论文/图脚本一律仅由 Gemini 或 Claude 撰写，严禁 Codex/GPT 撰写面向人的成稿。

---

## 6. 验收、回滚与失败降级条件

1. **Lean 验收硬标准**：新增全部模块按拓扑顺序重编并通过 `-DwarningAsError=true`（零警告零错误）、`0 sorry`、**零自定义 `axiom`**、`0 native_decide`，由主控纳入 `lean/verify_all.sh`（更新模块列表、定理计数与上游依赖时间戳检查）并通过 `./scripts/verify_axioms.sh` 仅依赖 `[propext, Classical.choice, Quot.sound]`（纯计算数据模块零公理）。
2. **轨道 A 三分支验收标准**：
   - `BREAKTHROUGH`：上界证破 $C_{\mathrm{PS}}$（精确立方比较）须经连续全域区间认证并接入纯 Lean 内核（若为多点/非局域新证书类型，另行单过一次接口设计盲审）；反例证破 $C_{\mathrm{PS}}$ 须给出冻结系数的 `FiniteRankRDM` 纯 Lean 内核定理（含 `Integrable ρ^{4/3}`、`exchangeMagnitude γ ≥ q * ∫ρ^{4/3}` 与 $q > C_{\mathrm{PS}}$）。
   - `OBSTRUCTION`：须给出可独立复验的有理/区间可行原始见证，且严格遵守全部允许核的约束条件。
   - `UNDECIDED`：如实保留原始残差、测试范围与最近可验证证书，停止无效放量。
3. **轨道 B 三分支验收标准**：
   - `FULL_RECORD`：纯 Lean 4.34.1 内核（零 C++ TCB、零 `native_decide`）端到端证通 `M1ContactBridge`（含新族 `hF` 与可数有限迹 Fatou）+ `q < 1093741/10^6`（或轨道 A 新突破 `< C_PS`）；
   - `TIER1_CLOSED`：纯 Lean 4.34.1 内核端到端证通 `M1ContactBridge` + 低因子紧凑证书（首选 `< 1.10`，降级 `< 1.105`，预算内可复现），Tier 2 若超 45 分钟预算则诚实归档实测成本曲线并保留既有 C++17 `1.0937408` 证书；
   - `UNDECIDED`：若连低因子 `< 1.105` 亦超出预算，交付 `M1ContactBridge` 条件终定理 + 预算内可复现的最紧纯内核证书，如实记录实数层/字典瓶颈，不降格冒充已证。
4. **回滚纪律**：任何路线失败时，既有 8 个 Lean 模块（187 定理）与 `m1_cert_10938` 原证书原封不动；每个里程碑做本地原子 commit（严禁 `git push`），交付前经 Claude + Codex 双路零上下文对抗性 `code-review` 达 `0 P0 / 0 P1` 后回报总控。
