# W4-1B：精确交换紧界研究总报告——全局 $F_x < 1.174$ 与非极化阈值 $C < 0.867\cdot 2^{1/3}$ 的计算机辅助证明

本报告汇总该研究在三维单自旋通道（$q=1$）精确交换能上界问题上的全部可复现成果：纯 Lean 4.34.1 内核形式化（冻结基线 **34 模块、402 条公开定理**，另加 **14 模块连续分析桥**）、严格定向舍入与高精度 `Arb` 计算机辅助连续认证、实三维量子化学扫描与数学壁垒结论。最新认证结果已同时越过**两项**全局比较阈值：

$$-E_x[\gamma] \le C_{\mathrm{cert}}\int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx,\qquad
C_{\mathrm{cert}} \le 1.0922910772332 < C_{0.867} = 1.0923515502589 < C_{\mathrm{PS}} = 1.0924372144738,$$
$$F_x \le 1.173843 < 1.174,\qquad C_{\mathrm{cert}}/2^{1/3} \le 0.866952002528 < 0.867 .$$

---

## 1. 核心问题与阶段总判断

对任意三维单自旋 1-RDM $0 \preceq \gamma \preceq I$（密度 $\rho(x)=\gamma(x,x)$，局部尺度 $a(x)=\rho(x)^{1/3}$），研究交换能泛函
$$-E_x[\gamma] = \frac{1}{2}\iint_{\mathbb{R}^3\times\mathbb{R}^3}\frac{|\gamma(x,y)|^2}{|x-y|}\,dx\,dy \le C \int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx.$$

单自旋通道（$q=1$）精确基准常数与三阈值严格区分（与配套论文 `paper/main.tex` Table 1 完全对齐）：
- **Dirac 均匀费米海常数**：$C_{\mathrm{Dirac}} = \frac{3}{4}(6/\pi)^{1/3} \approx 0.9305257363491$（$C_{\mathrm{Dirac}}^3 = 81/(32\pi)$，对应 $F_x = 1$）。
- **既往外部基准**：Lewin–Lieb–Seiringer（LMP 2022, arXiv:2203.12473）$C \le 1.2490$；Ye Li（Phys. Rev. A 114, 062811, 2026 年 12 月发表手稿与公开证书）$C \le 1.2097$。

围绕精确交换紧界，本报告严格区分三项紧密相邻的全局数值阈值以及第四项独立的逐点局部不等式，不作混淆：

| 阈值 / 不等式 | $C$（$q=1$ 自旋极化） | $C / 2^{1/3}$（$q=2$ 自旋非极化） | $F_x = C / C_{\mathrm{Dirac}}$ | 本工作状态 |
|---|---:|---:|---:|---|
| **全局增强因子对比阈值 $F_x \le 1.174$**（本工作采用的较宽十进制全局对比阈值 $C_{\mathrm{PS}} = \frac{1174}{1000}C_{\mathrm{Dirac}}$，动机源于 SCAN 与 Perdew–Ruzsinszky–Sun–Burke 2014，`arXiv:1403.5832`） | $1.0924372145$ | $0.8670680$ | $1.1740000$ | **已严格证成**（裕度 $\ge 1.4613 \times 10^{-4}$，`cube_sign_1174 = -1`） |
| **本工作认证上界 $C_{\mathrm{cert}}$（`stage6_track_6a_break_0867`，66 块）** | **$\le 1.0922910773$** | **$\le 0.8669520026$** | **$\le 1.1738430$** | **C++17 SSE2 定向舍入 + 192 位 `Arb` 认证；同时越过 `0.867` 与 $C_{\mathrm{PS}}$** |
| **非极化精确十进制阈值 `0.867`**（Perdew–Sun 2022 式 (34) 及 Crisostomo 等 2023 式 (36)，$C_{0.867} = 0.867 \cdot 2^{1/3}$） | $1.0923515503$ | $0.8670000$ | $1.1739079$ | **已严格证成**（精确有理立方检验 `cube_sign_0867 = -1`，$C_{0.867} - C_{\mathrm{cert}} \ge 6.0473 \times 10^{-5}$） |
| **单轨道 Lane–Emden（$n=3$）锐常数 $C_1$** | $1.0918171858$ | $0.8665759$ | $1.1733337$ | **尚未触达**（在 $C$ 上尚差 $4.739 \times 10^{-4}$） |
| **SCAN 逐点局部增强因子 $F_x(\mathbf{r}) \le 1.174$** | *逐点局部能量密度不等式* | — | — | **独立局部问题**（非全局积分界推论） |

**最新总判断（2026-12-15）：非极化阈值 `0.867` 已被越过**：
1. **全非均匀三维认证上界同时越过 `0.867` 与 $C_{\mathrm{PS}}$（`stage6_track_6a_break_0867`，裁决 `M1_CERTIFIED_BELOW_0867`，`aspiration_met: true`）**：
   - 证书由 66 块精确有理 Hermitian 半正定（均秩亏）Laguerre–Mellin（`E6`，成对次数 12、12 个高斯宽度）+ Yukawa（14 个衰减率，最慢 `1/256`）谱核构成：49 个 `E` 块（1 `base`、1 `gau`，唯一非二进参数 `blocks[1].parameter = 3/10`、47 `cos`）+ 17 个 `Y` 块（1 `base`、16 `cos`），222 个因子行、357,850 个保留 Gram 条目、61 个复块、1,997 个二进径向节点（几何网格覆盖 $[0,1024]$，$h(0) \approx 0.494417$，$h(1024)=0$）。全部 38,755 项有理参数中仅上述一项非二进，其余 38,754 项分母不超过 $2^{77}$ 且除 $c_0$ 外均小于 $2^{53}$。
   - 精确有理上界 `362975969851102926448794717490187945021870615858801403 / 332306998946228968225951765070086144000000000000000000`（54 位分子与 54 位分母）：严格向上 12 位 **`1.092291077234`**、36 位 `1.092291077233183838746681409121253316`；$F_x \le$ **`1.173842951963`**；非极化比 $C/2^{1/3} \le$ **`0.866952002528`**。成本分解为 $\alpha = 51216721760025/2^{46} \approx 0.727833391921$、$c_0 = 54960601249252262339985/2^{77} \approx 0.363698750461$ 与 hat 成本 $4\pi\int_0^{1024} u h(u)\,du \approx 7.589349 \times 10^{-4}$。
   - **两项精确有理立方判定**：`cube_sign_0867 = -1`（右端 $2\cdot 867^3 = 1{,}303{,}428{,}726$）与 `cube_sign_1174 = -1`，前者是不含 $\pi$ 的整数比较 $1000^3 C_{\mathrm{cert}}^3 < 2\cdot 867^3$（精确差值为有理数 $-216463.0477\ldots$），后者以 32 项交替 Machin 展开给出 $\pi_{\mathrm{lo}} < \pi < \pi_{\mathrm{hi}}$ 后做整数算术判定；由此得裕度 $C_{0.867} - C_{\mathrm{cert}} \ge 6.047302567 \times 10^{-5}$（存有精确有理下界 `margin_exact_lower`）与 $C_{\mathrm{PS}} - C_{\mathrm{cert}} \ge 1.4613 \times 10^{-4}$，并把 LLS `1.2490` 至 $C_1$ 的间隙闭合 **99.6985%**。
   - **连续覆盖（两种余项常数）**：保守 DCT 余项（`c/4, 136`）16,832 个已估面板 / 9,764 个接受、1,471,706 个多项式盒、**463,961 叶**、`211.20 s`；标准余项（`c/2, 24`）8,900 / 5,798、1,327,491 盒、**418,296 叶**、`126.88 s`。67 个径向尾带（$U \ge 768$）SSE2 向上舍入最大比值 **`0.24083390431307186`**、最小裕度下界 **`0.5525557949556635`**；未缩放直接触尾包络自 $U = 768$ 起严格为负（上界 $-4.629142\times 10^{-12}$）。小尺度带以 $\theta \in (0, 2^{-21}]$ 解析闭合（$h$ 地板 $2^{-48} \approx 3.5527\times 10^{-15}$）。
   - **ISA 与符号审计**：19,322 条指令，38 条硬件 `sqrtsd`，**0 FMA、0 x87、0 外部 `sqrt` 或超越函数**；69 个导入符号全为 C/C++ 运行时、线程与舍入控制（含 `fegetround`/`fesetround`/`fetestexcept`/`frexp`/`ldexp`/`nearbyint`/`nextafter`），`nm` 与 `readelf` 结论一致。
   - **192 位 `Arb` 独立复核**：66 块 $H_b = V_b^*V_b$ 精确因子化；20 组 Hankel 恒等式最大误差 $5.3968 \times 10^{-50}$（0 组因零分母排除）；9 个极端角点 0 违背；2,496 个边缘子格（700 完整 + 1,796 收缩至半宽 $2^{-28}$）0 违背、0 未决，最差上界 $-4.8299 \times 10^{-15}$（第 6 带）。
   - **3/3 负测试拒收**：内点（$\theta = 13/16$，$u = 3/16$，下界 `7.822468e-4`）、极端（$\theta = 10^{-30}$，$u = 1024$，下界 `1.696767e-73`）、振荡（$\theta = 1$，$u = 1024$，下界 `1136.400429`），三者均以 exit code 1 拒收并给出反例见证。
   - **原始下界与诚实夹逼**：全谱构造性原始下界 `1.091817185786182128`（192 位 `Arb`，立方判定符号 `-1`），夹逼宽度 **`4.7389144700171042194 × 10⁻⁴`**。该下界虽在显示位数上与 $C_1$ 重合，但**不主张**其严格高于 $C_1$：`primal_above_C1_established = false`，故不声称达到或超过 Lane–Emden 锐常数。
   - **单命令复验**：`bash replay.sh verify`（编译 + 3/3 负测试 + 两种连续覆盖 + 四组 192-bit `Arb` 审计 + 一组精确有理审计 + 原始下界 + 与 `summary.json` 的逐字段相等断言），合计 `389.64 s`（2 线程）。
   - **搜索轨迹（仅诊断）**：步 365 种子 `1.0922797765`（求解 `660.87 s`）经 53 步 continuation 降至步 418 的 `1.0922527824`（最终补间距 `2.88e-16`，`482.55 s` 墙钟 / `1178.16 s` CPU），细化网格 `3505 × 1997` 后抬升 `+3.8295e-5`；抬升后 9,499,976 点角向 holdout 记录**零正亏损**。该轨迹不构成证明的任何部分。
2. **新增 14 模块连续分析桥（`lean/PerdewSunSchurPSD6`，与冻结基线零重叠）**：见第 7 节；公开定理数、源码行数与峰值内存三项数值集中在第 7 节的回填表中维护。
3. **纯 Lean 内核重演可行性门（`stage6_track_6b2_lean_1100`，裁决 `FALLBACK_RETAINED`）**：四个候选档位（`10999/10000` 的 $d=6$ 与 $d=8$、`110495/100000`、`11149/10000`）在 8 槽 `9,000 s` 墙钟上限下全部失败——乐观「最快单块」外推为 `11,512`–`26,522 s`，完整投影为 `56,809`–`124,196 s`；且实到整数 soundness 归约在四档均未完成。故未放置任何部分模块，纯 Lean 无条件全密度纪录仍为 **`C ≤ 1.141033081649`**（`PerdewSunSchurPSD.M1MellinCertified`）。

**Stage 5 历史总判断（2026-12-14，已被上条取代，归档留存）**：
1. **三维单自旋全局增强因子界 $F_x < 1.174$（$C < C_{\mathrm{PS}} = 1.174\,C_{\mathrm{Dirac}}$）已获计算机辅助严格证成（`Stage 5 破线证书`，裁决 `M1_CERTIFIED_BELOW_PS`）**：
   - 采用尺度协变复 Hermitian Laguerre–Mellin（`E6`，成对次数 12，12 个高斯宽度）+ Yukawa（14 个衰减率，最慢速率 `1/256`）共 127 块 Hermitian 半正定（PSD，均为秩亏）谱核（719 行、124 复块、1,997 个二进径向节点；全部 110,146 项精确有理参数中仅 `blocks[1].parameter = 3/10` 为非二进有理数，其余 110,145 项为二进有理数），结合相位无关复接触项 $c_0 = \sum |V_{r,0}|^2$（22 位分子与 22 位分母 $2^{72}$）与孤立秩 1 负最慢 Yukawa 非对角接触项（$-2^{-18}$，对角代价 $2^{-30}$ 已计入 $c_0$），经独立 C++17 x86-64 SSE2 定向舍入（`FE_UPWARD`、`asm volatile` 标量指令，`objdump` 复核 0 FMA / 0 x87 / 0 `libm` 超越函数导入）连续覆盖与 192 位 `Arb` 审计，严格证成对一切三维单自旋局部迹类 1-RDM $0 \preceq \gamma \preceq I$（$\rho = \mathrm{diag}(\gamma) \ge 0$，$\int\rho^{4/3} < \infty$）恒成立：
     $$-E_x[\gamma] \le C_{\mathrm{cert}}\int_{\mathbb{R}^3}\rho(x)^{4/3}\,dx, \qquad C_{\mathrm{cert}} \le \mathbf{1.0924064020593627} < C_{\mathrm{PS}}, \qquad F_x \le \mathbf{1.1739668870905156} < \mathbf{1.174}$$
     （精确有理上界 `217808575858796647219199466474800296324335334017389711 / 199384199367737380935571059042051686400000000000000000`，54 位分子与 54 位分母；严格向上 12 位上界 `1.092406402060`、6 位上界 `1.092407`，对应 $F_x$ 12 位向上上界 `1.173966887091`、6 位向上上界 `1.173967`；较 $C_{\mathrm{PS}}$ 严格低 **`3.081241448 × 10⁻⁵`**，经 32 项双侧 Machin $\pi$ 精确有理立方检验确认 `cube_sign = -1`；将 LLS `1.2490` 至 $C_1$ 的间隙缩小 **99.63%**）。**显式边界**：本证成严格建立的是全局 $F_x < 1.174$（$C < C_{\mathrm{PS}}$），**尚未触达**更严格的精确非极化十进制阈值 `0.867`（$C_{0.867} = 0.867 \cdot 2^{1/3}$，尚差 `5.48518 × 10⁻⁵`）与单轨道锐常数 $C_1$（尚差 `5.892 × 10⁻⁴`），且不蕴含 SCAN 逐点局部增强因子界 $F_x(\mathbf{r}) \le 1.174$。保守余项覆盖（`486,060` 叶、`184.23 s`）与标准余项覆盖（`402,251` 叶、`114.834 s`）均通过并完成全域连续覆盖认证（全部 67 个 $U=768$ 径向尾带在 `tail_slab` 下通过，SSE2 向上舍入最大比值 **`0.8477901739447268`**［`0x1.b2118dbdecedfp-1 < 1`］、最小裕度下界 **`0.11065283133370862`**［`0x1.c53be73c9bfc8p-4`］；同时拒收 3/3 扰动负测试）；192 位 `Arb` 独立复核全部 127 块 Hermitian 半正定性、20 组 Hankel 恒等式、9 个极端角点及 2,496 个边缘子格（其中 704 个覆盖完整子格 `shift = 0`，1,792 个半径收缩至子格半宽的 $2^{-28}$ `shift = 28`，0 违背）。此前同阶段中间里程碑 `Stage 5 热启动`（`stage5_track_5a_m1_squeeze`）已给出热启动上界 `1.092642142799`（6 位向上 `1.092643`，$F_x \le 1.174221$，`319,924` 叶）与全谱原始下界 `1.091817185786182128`，将 M1 锥确界夹逼至 $[1.091817185786, 1.092406402060]$（宽 `5.892 × 10⁻⁴`）。
   - **信任边界严格区分**：上述 `1.092406402060 < C_PS` 属于 **C++17 定向舍入 + 192 位 `Arb` 计算机辅助证明**，尚未迁入 Lean 4 内核（`not_run`）；**纯 Lean 4.34.1 内核**全非均匀连续纪录保持为 **`C ≤ 1.141033081649`**（`M1MellinCertified.lean`）。精确形式化边界：`M1MellinAPI.lean` 形式化**实系数**与 `Fin 3` 径向阶次（成对阶次至多 `4`），`M1ContactBridge.lean:1684-1690` 覆盖 `FiniteRankRDM` 与 `CountableFiniteTraceRDM`（要求 `Summable occ` 即有限总迹）；将一般局部迹类压缩算子 $0 \preceq \gamma \preceq I$（总迹未必有限）经空间耗尽/谱分解归约至有限迹可数轨道模型，以及将 M2 由有限秩推广至一般迹类算子，均为纸面标准推论而尚未在 Lean 4 内核形式化。
2. **纯 Lean 4.34.1 内核资产扩至 34 模块、402/402 条公开定理全部通过审计（零 `sorry`、零 `native_decide`、仅标准三公理）**：
   - **Stage 5 同心壳（新增 3 模块、1,197 LOC、27 条公开定理 + 五组同心壳 160 位张量 / 256 位主认证 `Arb` 认证）**：`CoreTangent`（7 定理）与 `TwoDropletUpper`（10 定理）在纯 Lean 内核对非对称双液滴云团严格证成 $-E_x[\gamma] < \frac{1092011}{1000000} I < C_{\mathrm{PS}} I$（有限秩与可数有限迹双版），与 Stage 4 固定 $\mu=s_+$ 障碍形成严格对照；`LocalizedAngularDual`（10 定理）形式化任意阶 Legendre Gram 恒等式 $P_n(\langle\hat x,\hat y\rangle)$ 与局域角向 Schur–PSD 对偶。配合 113 个角向通道的精确有理 $\mathrm{LDL}^\top$ 分解与 160 位张量 / 256 位主认证 `Arb` 积分，五组同心壳剖面全部严格证低于 $C_{\mathrm{PS}}$（严格向上 6 位上界：`Lane N=2: 1.076590`、`N=3: 1.073311`［12 位上界 `1.073310403726`］、`N=4: 1.082225`、`p0 N=8: 1.085115`、`p0 N=64: 1.092179`［12 位上界 `1.092178254025`，最大增强因子 $F_x \le 1.173722$］）。
   - **Stage 5 覆盖缩放（纯 Lean 高次覆盖缩放研究，诚实保留回退 `FALLBACK_RETAINED`）**：生成 20 份高次 Bernstein 离线覆盖（`116,080` 叶，80 位定点中心复算 `0` 失败）与 43 个原型模块（`775` 条公开定理，含 `560` 条零公理分片定理）；即便在最宽松的 `1.115` 档位与最优 6 次下，乐观 8 槽中心核验预测耗时仍达 `62.96 min > 45 min` 单机预算，故全部原型隔离存放并完整保留既有纯 Lean 全密度纪录 `1.141033081649`。
3. **校准三维量子化学扫描（Stage 5 量子化学扫描，258 个互异已验物理态，裁决 `UNDECIDED`）**：基于 `PySCF 2.15.1` 覆盖 5 条物理轴（基组收敛、1–3 周期原子离子、7 分子键解离、CASSCF/MP2/FCI 分数占据自然轨道、51 个真复数时间反演破缺态），全部 258 态通过双独立交换路线（最大相对差 `1.65 × 10⁻¹⁵`）、双 DFT 网格（最大相对散布 `3.06 × 10⁻⁷`）及 51/51 真复数见证 60 位 `Decimal` 复核（最大相对偏差 `2.22 × 10⁻¹⁶`），全局最高比值 `1.088397958`（压缩 $\mathrm{H}_2$，$R=0.5\,\text{\AA}$，低于 $C_{\mathrm{PS}}$ 达 `4.039 × 10⁻³`），`18/18` 自测通过，与 `Stage 5 破线证书` 证明完全一致。

**Stage 4 历史总判断（2026-12-13，归档留存）**：
1. **任意非均匀三维密度下的全局增强因子对比阈值 $F_x \le 1.174$（$C \le C_{\mathrm{PS}}$）以及更严格的 Perdew–Sun（2022）精确非极化阈值 `0.867` / $C_1$ 当时仍为未决（`UNDECIDED`）**：尚未获得全密度无条件证明，亦未在复数涡旋轨道、多中心 $p,d$ 基（$N \le 32$）或 $N=8$ Lane–Emden 接触后重叠中发现任何物理反例（Stage 4 反例排查 扫描 404 条记录 / 356 个互异物理态，含 121 个实空间规范不变真复数态，其中验证集全部 23 个真复数态经 60 位 `decimal` 独立复核；全局最高比值 `1.091792669 < C_1 < C_PS`，零超线、零精度失败）。
2. **全非均匀三维连续认证上界首次压破 $F_x < 1.175$，距 $C_{\mathrm{PS}}$ 缩至 `0.001` 以内（Stage 4 M1 下确界）**：
   - 经未改动原版 C++17 外向舍入验证器（路径 1A，`compatible.json`）证成 $C \le \mathbf{1.093481136424}$、$F_x \le \mathbf{1.175121862523}$；
   - 经扩展复 Hermitian C++17 外向舍入验证器（路径 1B，`extended_refined.json`）证成全密度连续新纪录
     $$C \le \mathbf{1.093356981798}, \qquad F_x \le \mathbf{1.174988438351} < 1.175$$
     （较 Stage 3 纪录 `1.093694517702` 再降至少 `3.375e-4`，将 LLS `1.2490` 至 $C_1$ 的间隙缩小 **99.02%**，距 $C_{\mathrm{PS}}$ 仅余 **`0.0009198`**）。结合全谱正定原始构造下界 `1.091817185786182128`，M1 认证夹逼区间宽度降至 **`0.0015398`**（仍跨越 $C_{\mathrm{PS}}$ 且宽于目标 `0.0003`，如实记为 `UNDECIDED`）。
3. **纯 Lean 4.34.1 内核资产扩至 31 模块、375/375 条公开定理全部通过审计（零 `sorry`、零 `native_decide`、仅标准三公理）**：
   - **Stage 4 低对比度形式化（4 模块、1,073 LOC、12 条公开定理）**：将 Stage 3 的 19 原子（75 区间）低对比度非均匀密度定理完整迁入纯 Lean 4.34.1 内核（零公理 `decide +kernel` 数据证书 + 端到端实分析证明 `m2_low_contrast_lt_ps` 与 `m2_low_contrast_le_ps`），严格证成对一切满足 $M^2 Q_\rho \le \frac{11678097}{10000000} I^3$ 的三维有限秩 1-RDM 成立 $-E_x[\gamma] < \frac{1174}{1000} C_{\mathrm{Dirac}} I$（退化零密度取 $\le$）。
   - **Stage 4 障碍形式化（6 模块、2,143 LOC、34 条公开定理）**：在真三维连续空间中完整形式化两条方法障碍定理——（i）非对称双液滴固定 $\mu=s_+$ 两格屏蔽代价障碍（`AdmissibleTwoCellScreen` 前提下 `C_PS < 1093136/1000000 < Y/Icloud`，明确限定为方法受限障碍、非交换能反例）；（ii）常接触零对残差算子谱障碍（无条件 $\varepsilon$-见证下界、$M=1$ 立方比 `4096/2187 > (1174/1000)^3`，以及显式 `SharpCoulombHLS` 前提下的锐上确界等式）。
   - **Stage 4 局部 Hermite 探索（诚实保留回退，`FALLBACK_RETAINED`）**：4 宽度纯 Hermite 局部 2 阶 Taylor–Bernstein 实分析原型（85 条定理，202.92 s / 7.29 GiB RSS）编译通过，但 Milestone 1 实测三档目标（`1.09985 / 1.105 / 1.115`）对应 `15,816 / 10,505 / 8,085` 个 Taylor 面板，纯内核 `decide +kernel` 每 300 s 仅完成 `5–6` 个面板，超出阶段算力预算；按 `STAGE4_PLAN.md` 统一降级规则未增入正式模块，完整保留既有纯 Lean 全非均匀纪录 **`C ≤ 1.141033081649`**。
4. **超越 M1 的新机制评估（Stage 4 超越 M1，`UNDECIDED`）**：放开固定 $\mu=s_+$ 并引入自由 $\mu(x) \ge 0$ 与正交模式压缩 2-RDM $Q/G$ 后，在非对称双液滴上严格消除 `1.093136` 障碍（解析上界 `< 1.092077 < C_PS`，192 节点求积 `1.090521514`），但同心壳族仍高于 $C_{\mathrm{PS}}$；投影环收缩耦合三点窗口在有限网格仅带来 `3.88e-7` 额外降幅（`1.093630503631`，未连续认证）；$\mathbb{C}P^{N-1}$ 谱约化将条件秩 2 常数由 $\frac{2163}{2000}C_1 \approx 1.180800$ 改善至 **$\frac{5397}{5000}C_1 \approx 1.17850747$**，但 $N \ge 3$ 界随 $N$ 增长。

**Stage 3 总判断（归档留存）**：
1. **任意非均匀三维密度下的全局增强因子对比阈值 $F_x \le 1.174$（$C \le C_{\mathrm{PS}}$）以及更严格的 Perdew–Sun（2022）精确非极化阈值 `0.867` / $C_1$ 当时仍为未决（`UNDECIDED`）：尚未获得全密度无条件证明，亦未发现任何物理反例**（Stage 3 反例扫描 覆盖 $N\in\{1,2,3,4,5,6,8,10,12,16\}$ 十大几何族及 Lane–Emden 接触后重叠与分数高角动量掺杂，全部严格低于 $C_1$；但在两个显式非均匀子类——低对比度密度族 $N^2\int\rho^2/I^3 \le 1.1678097$ 与缩放 Lane–Emden 族 $0 < N \le 2.962$——上已严格证破 $C_{\mathrm{PS}}$）。
2. **连续严格外向舍入全非均匀上界再破纪录**：经 IEEE-754 外向舍入 C++17 区间验证器（基于 `m1_cert_10938/verify_m1_mellin.cpp`，仅将并发线程循环从 6 调整为 2 以遵守双槽队列，零区间/舍入/尾界判据改动）与精确有理复算，证成对任意非均匀三维密度均成立
   $$C \le \mathbf{1.093694517702}, \qquad F_x \le \mathbf{1.175351175126}$$
   （较 Stage 2 纪录 `1.093740834191` 再降 `4.63e-5`，将 LLS `1.2490` 至 $C_1$ 的间隙闭合 **98.81%**，距 $C_{\mathrm{PS}}$ 仅余 **`0.0012573`**）。
3. **纯 Lean 4.34.1 内核重大突破（21 模块、329 条公开定理，零 C++ TCB、零 `sorry`、零 `native_decide`、零自定义公理）**：
   - **纯内核全非均匀上界推进至新纪录**：$C \le \frac{1141033081649}{10^{12}} \approx \mathbf{1.141033081649}$（`M1MellinCertified.lean`，较 Stage 2 纯 Lean 纪录 `1.188` 骤降 **`0.047`**，严格优于 Ye Li `1.2097` 与 LLS `1.2490`），同时覆盖**任意有限秩 `FiniteRankRDM N`** 与**任意可数有限迹 `CountableFiniteTraceRDM`**（无限秩有限迹 Fatou 扩展）；
   - **彻底消除纸面接触项桥与外部 `hF` 假设**：`M1MellinAPI.lean` + `M1ContactBridge.lean` 在 Lean 4.34.1 内核完整形式化 $S_n$ 截断 + AM–GM 一步接触上界、四阶 Hermite–Laguerre Fourier 矩、Yukawa 单列阻尼极限与等率连续闭式（$\varphi(z)=\int_0^1 e^{-sz}\,ds$）、三族 Bochner Mellin 调制及可数有限迹 Fatou 定理；
   - **完整 Mellin + Yukawa + Hermite 实数 soundness 区间引擎落地，并诚实定界**：`M1MellinCertDataCore/Exp/Trig/Radial/API` + `M1MellinInterval` + `M1MellinShardActive` 完成严格向上舍入、联合 $z^j e^{-z}$ 衰减尾、相对 $\theta$ 尺度与 5×5 代表活跃分片纯内核验证；经实测成本曲线（`stage3_track_b2_lean_cert/TIER_COST_CURVE.json`），完整 Mellin+Yukawa 全域插值纯内核构建超出 15/45 分钟预算，按 `STAGE3_PLAN.md` §6 第 3 条诚实归入 **`UNDECIDED` 分支**（交付完整条件终定理 + 预算内最紧无条件纯内核纪录 `1.141033081649`）。

---

## 2. 核心硬交付物总览

| 交付方向 | 关键常数 / 结论 | 认证方式与口径 | 源码与审计路径 |
|---|---|---|---|
| **全非均匀 3D 连续认证（最新纪录，`stage6_track_6a_break_0867`）** | **$C \le 1.092291077234 < C_{0.867} < C_{\mathrm{PS}}$**，$F_x \le 1.173842951963 < 1.174$，$C/2^{1/3} \le 0.866952002528 < 0.867$（两项裕度分别 $\ge 6.0473\times 10^{-5}$ 与 $\ge 1.4613\times 10^{-4}$；距 $C_1$ 尚差 $4.739\times 10^{-4}$） | C++17 SSE2 定向舍入（66 块 `E6` 12 次 + `Y`、1,997 knots、保守 `463,961` 叶 `211.20 s` / 标准 `418,296` 叶 `126.88 s`，67 尾带最大比值 `0.240834 < 1`）+ 192 位 `Arb`（66 块、20 Hankel、9 角点、2,496 边缘子格）+ 3/3 负测试 + 两项精确有理立方判定（未迁入 Lean 内核） | `stage6_track_6a_break_0867/record_cert_0867.json`, `verify_m1_laguerre.cpp`, `audit_0867.py`, `primal_shell.py`, `summary.json`, `search.json`, `ANALYSIS.md`, `replay.sh` |
| **Lean 4.34.1 连续分析桥（14 模块，`lean/PerdewSunSchurPSD6`）** | 复 Hermitian 12 次 Laguerre–Mellin + Yukawa 正性、孤立负最慢射线接触、逐带倍增尾带、单侧小尺度带、物理面板 16 次 Chebyshev–Lobatto DCT-I（迭代 Rolle、精确首一 Lobatto 节点多项式、复 Cauchy 17 阶导传递、仿射帽不变性、任意 `ComplexCertSpec` 复圆盘全纯包络）与有限系数尾界；另含 6 条无条件全局见证定理 | Lean 4.34.1 纯内核（拓扑 DAG；零 `sorry` / `native_decide` / `ofReduceBool` / `Lean.trustCompiler`，仅标准三公理；每模块峰值 `RssAnon` < 4 GiB） | `lean/PerdewSunSchurPSD6/`（`BUILD_METRICS.json`, `STAGE6_BRIDGE_AUDIT.log`，14 个 `.lean` 模块） |
| **纯 Lean `< 1.100` 内核重演可行性门（`stage6_track_6b2_lean_1100`）** | `FALLBACK_RETAINED`：四档候选全部超出 8 槽 `9,000 s` 上限（乐观 `11,512`–`26,522 s`，完整投影 `56,809`–`124,196 s`），且实到整数 soundness 未完成；纯 Lean 纪录保持 `1.141033081649` | 逐档最快单块外推 + 单块孤立算术基准（`tier_1095`：7 块 / 62 行 / `69.74 s` / `.olean` `3.73 MB` / `RssAnon` `123.6 MB`）；明确标注该基准虚部清零、不构成全密度证明 | `stage6_track_6b2_lean_1100/summary.json`, `PHASE0_GATE.json`, `STAGE6_LEAN_SCALING.json` |
| **全非均匀 3D 连续认证（Stage 5 突破，`Stage 5 破线证书`）** | **全局 $F_x \le 1.1739668870905156 < 1.174$**（$C \le 1.0924064020593627 < C_{\mathrm{PS}}$，裕度 `3.081e-5`，`cube_sign = -1`；未触达精确非极化 `0.867`、$C_1$ 及逐点 SCAN） | C++17 SSE2 定向舍入（127 块 `E6` 12 次 + `Y`、1,997 knots、保守 `486,060` 叶 `184.23 s` / 标准 `402,251` 叶 `114.834 s`，67 尾带最大比值 `0.847790 < 1`）+ 192 位 `Arb`（127 块、20 Hankel、9 角点、2,496 边缘子格）+ 3/3 负测试（未迁入 Lean 内核） | `stage5_track_5a_push/record_cert.json`, `verify_m1_laguerre.cpp`, `summary.json`, `ANALYSIS.md`, `replay.sh` |
| **全非均匀 3D 中间热启动与全谱下界（Stage 5，`Stage 5 热启动`）** | 对偶上界 `1.092642142799`（6 位向上 `1.092643`，$F_x \le 1.174221$），全谱原始下界 `1.091817185786182128` | C++17 定向舍入（29 块、`319,924` 叶）+ 192 位 `Arb`（为 `Stage 5 破线证书` 热启动基线） | `stage5_track_5a_m1_squeeze/summary.json`, `replay.sh` |
| **超越 M1 同心壳认证与局域角向形式化（Stage 5，`Stage 5 同心壳`）** | 5 组同心壳全部 `< C_PS`（6 位向上 `1.073311`–`1.092179`，$F_x \le 1.173722$）；非对称双液滴纯 Lean `< 1.092011 < C_PS`；任意阶 Legendre 局域角向对偶 | 160 位张量 / 256 位主认证 `Arb` + 113 通道精确有理 $\mathrm{LDL}^\top$（14/14 回归 PASS）+ Lean 4.34.1 纯内核 3 模块 27 定理（`CoreTangent`, `TwoDropletUpper`, `LocalizedAngularDual`） | `stage5_track_5b_beyond_m1/summary.json`, `lean/PerdewSunSchurPSD/CoreTangent.lean`, `TwoDropletUpper.lean`, `LocalizedAngularDual.lean` |
| **纯 Lean 高次覆盖缩放研究（Stage 5，`Stage 5 覆盖缩放`）** | `FALLBACK_RETAINED`：保留纯 Lean 全密度纪录 **`C ≤ 1.141033081649`** | 20 份高次 Bernstein 离线覆盖（`116,080` 叶、`0` 失败）+ 43 原型模块（`775` 定理、`560` 零公理）；乐观 8 槽 `1.115` 中心耗时 `62.96 min > 45 min`，零新增正式模块 | `stage5_track_5c_lean_1100/summary.json`, `STAGE5_LEAN_COST_CURVE.json`, `DATA_NOTES.md` |
| **校准 3D 量子化学扫描（Stage 5，`Stage 5 量子化学扫描`）** | 258 互异物理态（5 轴、51 真复数态），全局最高 `1.088397958 < C_1 < C_PS`（`UNDECIDED`） | `PySCF 2.15.1` 双交换路线（`1.65e-15`）+ 双 DFT 网格（`3.06e-7`）+ 51/51 复见证 60 位 `Decimal`（`2.22e-16`）+ `18/18` 自测 PASS | `stage5_track_5d_pyscf_scan/summary.json`, `ANALYSIS.md`, `verify_gate.py` |
| **全非均匀 3D 连续认证（Stage 4 归档纪录，路径 1B）** | **$C \le 1.093356981798$**，**$F_x \le 1.174988438351 < 1.175$**（距 $C_{\mathrm{PS}}$ `0.0009198`） | 扩展复 Hermitian C++17 外向舍入（12 宽度、13 衰减、21 块、86 虚部行、1,112 二进 knots、5,291 接受面板、263,986 叶，75.84 s）+ 精确有理复算；同步附全谱原始下界 `1.091817185786182128`（夹逼宽度 `0.0015398`，`UNDECIDED`） | `stage4_track_4b1_m1_infimum/extended_refined.json`, `verify_extended.cpp`, `certify_extended.py`, `primal.py`, `summary.json` |
| **全非均匀 3D 连续认证（Stage 4 原版验证器新纪录，路径 1A）** | **$C \le 1.093481136424$**，$F_x \le 1.175121862523$ | 未改动原版 C++17 外向舍入（`verify_m1_mellin.cpp` + `certify_m1_mellin.py`，12 宽度、1 衰减、17 块 / 175 因子、216 knots、5,729 接受面板、8,768,480 叶，120.35 s）+ 精确有理复算 | `stage4_track_4b1_m1_infimum/compatible.json`, `DATA_NOTES.md`, `summary.json` |
| **低对比度 3D 非均匀子类纯 Lean 认证（Stage 4，Stage 4 低对比度形式化）** | **$M^2 Q_\rho \le \frac{11678097}{10000000} I^3 \implies -E_x[\gamma] < C_{\mathrm{PS}} I$**（退化零密度取 $\le$） | Lean 4.34.1 纯内核（4 模块、1,073 LOC、12 条公开定理；19 原子 × 75 区间 `decide +kernel` 零公理，端到端仅标准三公理） | `lean/PerdewSunSchurPSD/M2ContrastData.lean`, `M2ContrastRadial.lean`, `SchurPSDL2Cost.lean`, `M2LowContrast.lean`, `stage4_track_4a2_lean_lowcontrast/summary.json` |
| **两大 3D 连续方法障碍纯 Lean 形式化（Stage 4，Stage 4 障碍形式化）** | （i）非对称双液滴固定 $\mu=s_+$ 两格屏蔽代价 $> 1.093136 > C_{\mathrm{PS}}$；（ii）常接触零残差算子谱 $\varepsilon$-见证下界、`4096/2187 > 1.174^3` 及 `SharpCoulombHLS` 下锐 `sSup` 等式 | Lean 4.34.1 纯内核（6 模块、2,143 LOC、34 条公开定理，仅标准三公理；明确限定为方法障碍，非交换能反例） | `lean/PerdewSunSchurPSD/TwoCellCompression.lean`, `TwoDropletMoments.lean`, `TwoDropletObstruction.lean`, `ConstantContactProjection.lean`, `ConstantContactBubble.lean`, `ConstantContactSharp.lean`, `stage4_track_4a3_lean_obstructions/summary.json` |
| **Stage 4 局部 2 阶 Hermite 纯 Lean 探索（Stage 4 局部 Hermite 探索）** | `FALLBACK_RETAINED`：保留纯 Lean 全密度纪录 **`C ≤ 1.141033081649`** | 实分析原型（85 定理，202.92 s / 7.29 GiB RSS）通过；Milestone 1 `15,816 / 10,505 / 8,085` Taylor 面板在 `decide +kernel` 下仅 `5–6` 面板 / 300 s，按统一阶梯诚实回退 | `stage4_track_4a1_lean_hermite/summary.json`, `STAGE4_COST_CURVE.json`, `taylor.lean.in` |
| **Stage 4 超越 M1 机制与复数涡旋反例排查** | 自由 $\mu(x)+Q/G$ 消除非对称双液滴障碍（解析 `< 1.092077` / 192 节点 `1.090522`），同心壳仍超线；$\mathbb{C}P^{N-1}$ 秩 2 界改善至 $\frac{5397}{5000}C_1 \approx 1.178507$；404 记录 / 356 互异态（121 真复数态）与 $N=8$ Lane–Emden 重叠无反例（最高 `1.091793 < C_1`） | 分级物理回归（含部分占据边界守卫）+ 精确有理复算 + 双独立 $X/I$ 交叉核验与 60 位 `decimal` 规范不变量复核（均如实记 `UNDECIDED`） | `stage4_track_4b2_beyond_m1/summary.json`, `DATA_NOTES.md`, `stage4_track_4b3_vortex_counterexample/summary.json`, `ANALYSIS.md`, `verify_gate.json` |
| **全非均匀 3D 连续认证（Stage 3 归档纪录）** | **$C \le 1.093694517702$**，$F_x \le 1.175351175126$（6 位向上 `1.175352`） | C++17 外向舍入（12 宽度、13 衰减、7 块、137 knots、4,826 接受面板、125,617 叶；验证器仅线程数 `6→2`；`.work/12_7_0_2_b.json` 为未入库搜索种子，最终入库证书 `fine_12_13_trim.json` 完全自包含并经 `certify_m1_mellin.py --verify` 独立全量复验）+ 精确有理复算 | `stage3_track_b2_lean_cert/fine_12_13_trim.json`, `FINE_RECORD_REPLAY.txt`, `repair_fine.py` |
| **全非均匀 3D 连续认证（Stage 2 归档基线）** | $C \le 1.093740834191 < 1.093741$，$F_x \le 1.175401$ | C++17 外向舍入（82,783 叶，34.17 s，原版未改 `verify_m1_mellin.cpp`）+ Python 标准库 `Fraction` | `m1_cert_10938/verify_m1_mellin.cpp`, `certify_m1_mellin.py`, `m1_mellin_certificate.json`, `DERIVATION_AND_CONTACT_TERM.md` |
| **全非均匀 3D 纯 Lean 内核当前纪录（Stage 3，Stage 4 完整保留）** | **$C \le \frac{1141033081649}{10^{12}} \approx 1.141033081649$**（$F_x \le 1.226225$，有限秩与可数有限迹双版，零 C++ TCB） | Lean 4.34.1 纯内核（4 宽度 `[3,7,13,23]`、秩 3、37 knots、2,912 叶 + 精确伸缩；`decide +kernel`，零 `native_decide`） | `lean/PerdewSunSchurPSD/M1MellinCertDataGaussian.lean`, `M1MellinCertDataGaussianReal.lean`, `M1MellinCertified.lean` |
| **接触项桥与新核族 `hF` 纯 Lean 内核证明（Stage 3）** | 消除 `DERIVATION_AND_CONTACT_TERM.md` 纸面桥与实系数 `Fin 3` 径向阶次（成对阶次至多 4）Hermite / Yukawa / Bochner Mellin 的外部 `hF` 假设；涵盖 `FiniteRankRDM` 与 `CountableFiniteTraceRDM`（`Summable occ`） | Lean 4.34.1 纯内核（`M1MellinAPI` 9 条 + `M1ContactBridge` 12 条，仅标准三公理；归约不等式 `MellinReducedOK` 为显式参数） | `lean/PerdewSunSchurPSD/M1MellinAPI.lean`, `M1ContactBridge.lean` |
| **Mellin/Yukawa 区间实数 soundness 引擎（Stage 3）** | 严格向上算术、联合 $z^j e^{-z}$ 尾、`log`/`cos`/`yukawaPhi` 与代表性 5×5 活跃分片纯内核证通；全域 Mellin 插值记为 `UNDECIDED` | Lean 4.34.1 纯内核（8 模块、85 条公开定理 PASS；`M1MellinShardActive` 仅为单面板演示，非全域 Mellin 证书） | `lean/PerdewSunSchurPSD/M1MellinCertDataCore/Exp/Trig/Radial/API/Low.lean`, `M1MellinInterval.lean`, `M1MellinShardActive.lean`, `stage3_track_b2_lean_cert/TIER_COST_CURVE.json` |
| **全非均匀 3D 纯 Lean 早期纪录（Stage 2 保留）** | $C \le 1188/1000 = 1.188$（3 宽度、秩 2、14 knots、877 叶） | Lean 4.34.1 纯内核（零 C++ TCB） | `lean/PerdewSunSchurPSD/M1CertData.lean`, `M1AllDensityCertified.lean` |
| **均匀域/有界密度有限秩 1-RDM 纯 Lean 认证（M2）** | **有界密度 $X \le 1.038715\,\rho_{\max}^{1/3}\int\rho$；均匀域 $X/\int\rho^{4/3} \le 1.038715$**（$F_x < 1.11627$），13 原子 | Lean 4.34.1 纯内核（`FiniteRankRDM`；一般迹类推广为纸面推论） | `lean/PerdewSunSchurPSD/M2RationalCertificate.lean`, `M2UniformCertified.lean`, `m2_ueg/` |
| **任意非球 $N=2$ 分析与形式化（M3）** | 分离液滴锐常数 $C_1$（含取等）；普适 $\frac{2163}{2000}C_1 \approx 1.180800$ | Lean 4.34.1（显式标量前提）+ CPU 复核 | `lean/PerdewSunSchurPSD/M3NonSphericalN2.lean`, `m3_n2/` |
| **6 条结构与障碍定理形式化（Stage 2）** | Mellin 酉等价、空间副本、浴盆 $q$-地板（$N=216$ 球 $> 1.1083$）、Edmonds 匹配与二模 $3/8>1/4$、规范提升 $G$-探针趋零、$f(Q)$ 锐性与标记 Gram $C_1$ | Lean 4.34.1（45/45 公开定理 PASS，标准三公理） | `lean/PerdewSunSchurPSD/StructuralObstructions.lean` |
| **Stage 3 轨道 A：正面突破、障碍与反例扫描** | 两大子类严格过线（低对比度 $N^2\int\rho^2/I^3 \le 1.1678097 \implies < C_{\mathrm{PS}}$；缩放 Lane–Emden $0 < N \le 2.962 \implies \le C_1$）；两条新算子障碍定理；$N\le 16$ 十大几何族无反例（最高 `1.088662 < C_1`） | 精确有理算术复核 + 数值消融 + 三求积与广义特征值核验（均诚实标注 `UNDECIDED` / 方法受限 `OBSTRUCTION`） | `stage3_track_a1_3pt_2rdm/`, `stage3_track_a2_nonlocal_palsson/`, `stage3_track_a2b_operator_spectral/`, `stage3_track_a2c_variable_contact/`, `stage3_track_a3_counterexample_scan/` |

---

## 3. Lean 4.34.1 全套 34 模块公理审计汇总（402/402 PASS）

> 说明：该 34 模块基线保持**完全冻结**（402 条公开定理、纯 Lean 全密度纪录 `1.141033081649` 均未改动）。另有一套**新增 14 模块连续分析桥** `PerdewSunSchurPSD6`（与基线零文件重叠，730 条公开定理、15,399 行源码、峰值 `RssAnon` `1,285.9 MiB`），其模块清单与审计口径见第 7 节。

运行 `bash attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_all.sh`（严格校验：全部 34 个磁盘 `.lean` 模块均在注册表中、`.olean` 存在且新于源码、**上游依赖 `.olean` 时间戳拓扑序**、Stage 4 审计加固 已加固词法器以优先剥离 Lean 4 guillemet 标识符 `«...»`、零 `sorry`/`admit`/`native_decide`/`axiom`/`opaque`/`constant`/`unsafe`/`partial`/`run_cmd`/`elab`/`syntax`/`macro`/`@[extern]`/`ofReduceBool`/`implemented_by`——仅对基线既有模块 `M1AllDensityMaster.lean:794` 单处本地 tactic macro 做精确行白名单放行，并覆盖含 `@[simp] theorem` 在内的全部显式公开定理），**34 模块（21 基线 + 4 `Stage 4 低对比度形式化` + 6 `Stage 4 障碍形式化` + 3 `Stage 5 同心壳`）共 402/402 显式公开定理全部通过 `./scripts/verify_axioms.sh`**（仅依赖 `[propext, Classical.choice, Quot.sound]` 或更少；完整记录见 `lean/PerdewSunSchurPSD/FullAxiomAudit.log`）：

| 模块 | 公开定理数 | 阶段 | 核心形式化内容与适用范围 |
|---|---:|---|---|
| `SchurPSDDuality` | 27 | Stage 1–2 | `FiniteRankRDM`、交换空穴、Schur-PSD 主对偶与 `ENNReal` 推广 |
| `M2RationalCertificate` | 1 | Stage 1–2 | M2 13 原子 91 区间有理证书（`decide +kernel`） |
| `M2UniformCertified` | 28 | Stage 1–2 | 有限秩均匀域/有界密度端到端界与严格 `m2_ueg_constant_lt_1038715` |
| `M3NonSphericalN2` | 27 | Stage 1–2 | Bloch $S^2$ / $\mathbb{C}P^{N-1}$、Birman–Schwinger、分离液滴锐 $C_1$ 与 $\frac{2163}{2000}C_1$ |
| `M1AllDensityMaster` | 20 | Stage 1–2 | 尺度协变 Gaussian–Mellin 正定算子与主提升定理 `mellin_majorant_lift` |
| `M1CertData` | 29 | Stage 1–2 | 3 宽度 877 叶证书数据与双解析尾（零公理） |
| `M1AllDensityCertified` | 10 | Stage 1–2 | 端到端全内核界 $C \le 1188/1000$（实值与 `ENNReal` 双版） |
| `StructuralObstructions` | 45 | Stage 2 | 全部 6 组结构与障碍定理 |
| `M1MellinAPI` | 9 | Stage 3 | 冻结接口：`yukawaPhi`（$\int_0^1 e^{-sz}ds$）、完整 Mellin/Yukawa/Hermite 核与 `MellinReducedOK` |
| `M1ContactBridge` | 12 | Stage 3 | 四阶 Hermite + Yukawa + Bochner `hF` 证明、$S_n$/AM–GM 一步接触桥、有限秩与可数有限迹 Fatou 终定理 |
| `M1MellinCertDataCore` | 39 | Stage 3 | 纯 `Nat` 严格定向舍入算术（`div_up`/`ceilRoot_ge`/`NBox`/`SBox`，含 `@[simp]` `R_zero`/`R_add`） |
| `M1MellinCertDataExp` | 10 | Stage 3 | `expNeg` 与抗溢出联合 $z^j e^{-z}$ 衰减尾实数 soundness |
| `M1MellinCertDataTrig` | 6 | Stage 3 | `negLog` 与 `cos` 范围归约实数 soundness |
| `M1MellinCertDataRadial` | 9 | Stage 3 | `yukawaPhi`、严格 `(x/π)^{3/2}` `pref`（无 `+1` 近似）与成对 Yukawa soundness |
| `M1MellinInterval` | 8 | Stage 3 | 二维覆盖树、表达式求值、`certified_panel`、小 $\theta$/大 $u$ 相对尺度尾 |
| `M1MellinCertDataAPI` | 11 | Stage 3 | 区间原语对接 `M1ContactBridge`（`reduced_iff_radial`、`m1_mellin_bound_of_radial`） |
| `M1MellinCertDataLow` | 0 | Stage 3 | 5×5 代表活跃分片数据（纯定义模块，已过 `.olean` 与上游依赖校验） |
| `M1MellinShardActive` | 2 | Stage 3 | 5×5 活跃分片单面板演示（`decide +kernel` + 实数界，非全域 Mellin 证书） |
| `M1MellinCertDataGaussian` | 28 | Stage 3 | 4 宽度 `[3,7,13,23]` 秩 3 共 2,912 叶 `decide +kernel` 证书（零公理） |
| `M1MellinCertDataGaussianReal` | 6 | Stage 3 | 2,912 叶实数连续域覆盖（$C \le 1.142348478$） |
| `M1MellinCertified` | 2 | Stage 3 | 精确伸缩得无条件纯内核纪录 **$C \le 1.141033081649$**（有限秩与可数有限迹双版） |
| `M2ContrastData` | 2 | **Stage 4 低对比度形式化** | 19 原子 × 75 区间有理 Bernstein 证书（`decide +kernel`，零公理 `[]`） |
| `M2ContrastRadial` | 5 | **Stage 4 低对比度形式化** | 19 原子 `sinc` 混合核连续性、径向可积性与解析成本上界 soundness |
| `SchurPSDL2Cost` | 3 | **Stage 4 低对比度形式化** | 由 $L^1 \cap L^{4/3}$ 导出 `HasCoulombEnergy`、$L^2$ 对偶可积性与缩放 PSD |
| `M2LowContrast` | 2 | **Stage 4 低对比度形式化** | 端到端低对比度终定理 `m2_low_contrast_lt_ps`（严格 `< C_PS`）与 `m2_low_contrast_le_ps`（含零密度退化） |
| `TwoCellCompression` | 1 | **Stage 4 障碍形式化** | 非对称双格固定 $\mu=s_+$ 屏蔽代价从 3D 连续压缩至标量不等式（`AdmissibleTwoCellScreen` 前提） |
| `TwoDropletMoments` | 16 | **Stage 4 障碍形式化** | 核 `151/150`（半径 1）+ 晕 `149/150`（半径 10000，距 10002）精确 3D 牛顿壳层势、能量与矩界 |
| `TwoDropletObstruction` | 2 | **Stage 4 障碍形式化** | `cPS_lt_gauge` 与 `two_droplet_cost_gt_ps`（`C_PS < 1093136/1000000 < Y/Icloud`，方法障碍） |
| `ConstantContactProjection` | 4 | **Stage 4 障碍形式化** | 含显式可积性前提 `AdmissibleTrial` 的常接触零残差二次型投影试探下界 `projected_trial_le_cost` |
| `ConstantContactBubble` | 8 | **Stage 4 障碍形式化** | 无条件球壳-晕 $\varepsilon$-见证下界、`cube_ratio_obstruction`（`4096/2187 > 1.174^3`）与 `sharp_gt_cPS` |
| `ConstantContactSharp` | 3 | Stage 4 障碍形式化 | 显式 `SharpCoulombHLS` 前提下的锐上界与 `sSup` 等式 `constant_contact_sharp_of_hls` |
| `CoreTangent` | 7 | **Stage 5 同心壳** | 自由核切线价函数 `corePrice` 可积性与核切线对偶上界 `core_tangent_upper` |
| `TwoDropletUpper` | 10 | **Stage 5 同心壳** | 非对称核-晕双液滴严格次 $C_{\mathrm{PS}}$ 终定理 `two_droplet_upper` / `two_droplet_upper_countable`（`< 1092011/1000000 < C_PS`） |
| `LocalizedAngularDual` | 10 | **Stage 5 同心壳** | 任意阶 Legendre Gram 恒等式 `angular_gram_identity`（每阶 $2\ell+1$ 特征）与局域角向 Schur–PSD 对偶 `localized_angular_dual` |
| **合计** | **402** | **34 模块** | **402/402 PASS（`FullAxiomAudit.log`）** |

---

## 4. Stage 3 轨道 A 攻坚与数学壁垒总结

### 4.1 严格过线（$< C_{\mathrm{PS}}$）的两大显式非均匀密度子类（Stage 3 非局域 Palsson / Stage 3 变接触）
1. **低对比度三维密度族定理**（`stage3_track_a2_nonlocal_palsson/summary.json`, `stage3_track_a2c_variable_contact/certificates.py`）：
   - 借助既有 13 原子 M2 证书优化尺度，对一切满足 $N^2 \int\rho^2 / I^3 \le 1.1633$ 的三维密度严格得 $J/I \le 1.092429015 < C_{\mathrm{PS}}$；
   - 进一步采用 19 原子 M2 有理 Bernstein 证书（Python 精确有理复算，立方裕度 $> 0$，未做 Lean 复验）将对比度阈值抬高至 **$N^2 \int\rho^2 / I^3 \le 1.1678097$**（严格向上舍入上界 **`1.092437213 < C_PS`**，实测精确近似值 `1.092437212151637`）。
2. **缩放 Lane–Emden 族（$0 < N \le 2.962$）定理**（`stage3_track_a2_nonlocal_palsson/classes.py`, `stage3_track_a2c_variable_contact/certificates.py`）：
   - 基于单位质量极值子的二阶变分不等式 $D(f) \le \frac{2}{9}C_1\int f^2/A^2$，显式构造接触修正下侧 PSD 核证成对全部缩放 Lane–Emden 密度 $0 < N \le 2.962$（Stage 3 非局域 Palsson 初始为 $2.9$，Stage 3 变接触 扩至 $2.962$）均成立 $J/I \le C_1 < C_{\mathrm{PS}}$（以单位质量锐优化子定理为前提）。
   - 同时给出纸面证明：对任意满足行约束 $\int q(x,y)\,dy \le \rho(x)$ 且满足乘积约束 $q(x,y) \le \rho(x)\rho(y)$ 的可数完全正核 $q=\sum_l f_l \otimes f_l$（$f_l\ge 0$），恒成立 $X_q/I \le C_1$，不能构成超 $C_{\mathrm{PS}}$ 障碍（两条约束相互独立且均不可缺省：缺行约束时取 $\rho=2p,\,q=\rho\otimes\rho$ 得 $2^{2/3}C_1 \approx 1.733152 > C_{\mathrm{PS}}$；缺乘积约束时取 $\rho=p/2,\,q=2\rho\otimes\rho$ 满足行约束且得 $2^{1/3}C_1 \approx 1.375603 > C_{\mathrm{PS}}$，见 `stage3_track_a2_nonlocal_palsson/classes.py` 与 `summary.json`）。

### 4.2 新确立的数学壁垒与消融结论（Stage 3 三点消融 / Stage 3 算子谱 / Stage 3 变接触）
1. **带符号三点行列式 + 规范协变 Hadamard 消融（Stage 3 三点消融，`UNDECIDED`）**：
   - 通过全部物理态回归（UEG、Lane–Emden、core-halo、multi-droplet、$8^k$ Walsh、二次 chirp 及二模 $3/8>1/4$ 反例）；
   - 由 `stage3_track_a1_3pt_2rdm/run.py` 直接输出 `ablation_scope = "training_grid_only_unverified_on_holdout"`：仅限训练网格的三步消融为 `1.0936144 → 1.0935522 → 1.0935514`（额外降幅 `7.95e-7`），但留出网格上存在正缺口 `0.01536 / 0.01673 / 0.01737`（比 delta 大数个量级），且 513 维全谱最小特征值为 `-0.130`，因此**不能**将其解读为已认证的超越 Schur 改进。
2. **常数接触零配对余项算子谱精确障碍（Stage 3 算子谱，方法受限 `OBSTRUCTION`）**：
   - 结合 Frank–Lieb 锐 HLS 常数（arXiv:1010.5821）与算子序证明：屏蔽核无法改善零余项常数接触算子谱界，且固定质量下的精确上确界为
     $$\sup_{\int\rho=N}\inf_{F_{\mathrm{scr}},\mu} \frac{J_{\mathrm{spectral}}}{I} = \frac{2}{3}\left(\frac{4N}{\sqrt{\pi}}\right)^{2/3} \xrightarrow{N\to\infty} \infty.$$
3. **变接触单位质量分格构造的双面边界（Stage 3 算子谱 & Stage 3 变接触，方法受限 `OBSTRUCTION`）**：
   - 正向：`stage3_track_a2b_operator_spectral/hybrid.py` 的位置依赖接触分格将 Stage 3 非局域 Palsson 剩余 3 个三维重叠液滴（`droplets_2_d1.1` / `adversarial_overlap` / `droplets_8_d1.45`）的**网格条件代价**压至 $C_1$ 以下——粗网格回放（`replay` / level 0）为 `1.091381 / 1.090885 / 1.091806`，最细归档网格（`archived_finest` / level 2）为 `1.091381 / 1.090885 / 1.091791`（均为离散网格条件估计、**未认证连续谱**，且三组对应含 $C_1$ 修正估计值 `1.091826 / 1.091831 / 1.091818–1.091830` 均高于 $C_1$）；
   - 障碍：`stage3_track_a2c_variable_contact/barrier.py` 构造质量 `151/150` 与 `149/150`（半径 `1` 与 `10000`）的非对称双团，严格证明在固定 $\mu=s_+$ 下对任意两格分区、任意可行变接触及二次型正定屏蔽均有 $J/I \ge 1.0931364957 > C_{\mathrm{PS}}$（原上界公式推广至全部整数 $N\ge 3$），且同心壳偶极模式给 $N^{2/3}$ 增长下界（`N=64` 为 `3.67456`）。

### 4.3 大 $N\le 16$ 反例搜寻与接触后微扰（Stage 3 反例扫描，`UNDECIDED`，无反例）
- 详见 `stage3_track_a3_counterexample_scan/ANALYSIS.md`、`summary.json`、`verify_gate_G.json`：
  - **Part 1（Lane–Emden 接触后重叠与分数高角动量掺杂）**：最高值为 $L/R=1.90$ 处的 `1.0918171834`（$L/R=2.00$ 为 `1.0918171826`，与 $C_1$ 差 $3.2\times 10^{-9}$）；无任何超越 $C_1$ 的上升方向（$N\ge 3$ 处的微小非单调落在已披露的 $N\ge 3$ 系统误差内；$N=8$ 重叠扫描未完成已如实披露）；分数 $p_z/d_{z^2}$/径向节点掺杂（$\lambda\in[10^{-3},0.3]$）全部拉低比值（非光滑 $\lambda^{4/3}$ 项积分为 $\int_{\{\rho_0=0\}}|\varphi|^{8/3}$）。
  - **Part 2（$N\in\{1,2,3,4,5,6,8,10,12,16\}$ 十大几何族，183 态严格区分物理迹 $N_{\mathrm{phys}}=\operatorname{Tr}(PS)$ 与中心数/基函数数）**：165 组整数迹态满足 $\max|N_{\mathrm{phys}}-N|=2.61\times 10^{-10}$，18 组分数迹 `ring_frac` 态记为 `N=null`（全部 JSON 严格符合 RFC 8259，零 `NaN`）。对全部 **10/10** 目标 $N$ 最优态执行 `verify_gate.py` 单次同步门控：
    - 重建与目标集完整校验成功 **`10/10`**（`target_set_complete=true`、`partial=false`，强制校验目标集完整性、分组键/`N`/`N_phys`/重建 $\operatorname{Tr}(PS)$ 一致性与同环境重建偏差 `0.0`，跨环境浮点/BLAS 典型偏差 $\sim 10^{-15}$，任一失配即非零退出）；
    - 广义特征值 $SPSx = \lambda Sx$（等价于对称化 $S^{1/2}PS^{1/2}$）实测占据范围 $[0.9999999999999957,\,1.0000000000000104]$，最大正交误差 $2.89\times 10^{-15}$；
    - $I=\int\rho^{4/3}$ 校验采用两套共享八次幂权重、仅节点数不同的分中心分区规则及几何自适应第三规则：第三规则标记有效 **`8/10`**（`N=4` 四面体与 `N=12` 二十面体因 `rmax > 8` 记为 `third_quadrature_valid=false`），全集最大散布 `2.68e-6`；
    - 独立实球谐多极交换能（$L_{\max}=6$）实际执行 **`6/10`**（$N=1,2,3,4,5,12$，其中 $N=4,5,12$ 相对偏差分别为 `2.85% / 7.07% / 4.47%`；延展链 $N=6,8,10,16$ 未执行并记为 `null`）；
    - 单态立方比较 `32π·1000³·r³ − 81·1174³` 采用 **60 位**十进制（仅消除比较舍入、不消除上游浮点求积误差），独立代数自检残差采用 **90 位**十进制动态实算为 `-7.63e-90`；反例冻结要求全项校验通过且量纲一致保守数值下界 $r(1-\delta_X)/(1+\delta_I)-\delta_{\mathrm{rebuild}} > C_{\mathrm{PS}}$（该下界属数值交叉筛查而非严格区间证明；`make_summary.py` 拒绝 `partial=true` 或不完整门控且原始扫描永不直出 `COUNTEREXAMPLE`）；
    - 全局最高仅为单高斯精确值 **`1.088662108 < C_1 < C_PS`**（另识别并清除了早期校准中 16 球分布于 $\pm 24$ 时单中心球面积分引入的 `+4.5×10⁻²` 历史诊断误差——无单独归档原始网格；`ring_vortex` 理论上与 `ring` 规范等价，数值上 $N\le 12$ 达 $\le 5.83\times 10^{-11}$、$N=16,R=1.0$ 因复数收缩舍入相差 `2.48e-6`，未覆盖真正复涡旋）。

---

## 5. Stage 4 双轨攻坚与审查总结

Stage 4 依据经双路独立设计审查通过的 `STAGE4_PLAN.md`（Revision 4），在保持既有 21 个 Lean 模块零修改的前提下，按写权互斥并行推进 **Track 4A（纯 Lean 形式化与审计加固）** 与 **Track 4B（M1 下确界、超越 M1 机制与复数涡旋反例排查）** 共 7 个工作包。

### 5.1 Stage 4 审计加固 与 Stage 4 局部 Hermite 探索：审计脚本加固及纯 Lean 4.34.1 局部 2 阶 Hermite 探索（`FALLBACK_RETAINED`）
1. **脚本加固（Stage 4 审计加固）**：
   - `lean/verify_all.sh` 词法扫描器优先识别并剥离 Lean 4 guillemet 标识符 `«...»`（避免误触 `r"` 或禁用关键字），同时补充对磁盘全部 `.lean` 文件的注册完整性检查，31/31 模块全部通过；
   - `stage3_track_a3_counterexample_scan/make_summary.py` 新增有限非布尔数值检查 `_is_finite_num` 与非空字符串 `family` 校验，并调整为先完成全部输入与同步校验再渲染输出（异常统一产出严格 RFC 8259 的 `GATE_FAILED` 诊断 JSON）。
2. **纯 Lean 局部 2 阶 Taylor–Bernstein 探索与实测成本曲线（Stage 4 局部 Hermite 探索，`stage4_track_4a1_lean_hermite/summary.json`, `STAGE4_COST_CURVE.json`）**：
   - **候选证人**：4 宽度纯 Hermite（base 模式）`e40_210s60rk25pad`（24 个 Gaussian 分组、25 个 $h$ knots，离线连续上界 `1.099840561231 < 1.100`）；
   - **实分析原型通过**：`taylor.lean.in` 与有理证人原型在 Lean 4.34.1 内核以 `exit 0` 编译通过（壁钟 `202.92 s`、用户态 `154.02 s`、峰值 RSS `7,646,272 KiB ≈ 7.29 GiB`、0 错误），产出 **85 条定理**（仅依赖标准三公理），完成齐次 2 阶 Taylor 余项、9 点 Bernstein 控制、非凸分段线性 $h$ 跨越内节点下界、小 $\theta \in (0, 2^{-32}]$ 全角落（含任意大 $u$）以及条件定理 `witness_reduced` / `budget_ok`；
   - **Milestone 1 精确成本曲线与诚实回退**：以与 Lean 一致的离线局部 2 阶 Taylor–Bernstein 判据复算三档目标，并测试最重分片在 `decide +kernel`（零公理、299 s 限时）下的真实吞吐：

| 目标档位 | 离线精确上界（12 位向上） | 总面板（Taylor / 直接） | 多项式子叶数 | 唯一 `exp` 求值数 | 最重分片面板数 | `decide +kernel` 实测（~299 s） | 状态 |
|---|---:|---:|---:|---:|---:|---|---|
| `1.09985` | `1.099840561231` | `17,047`（`15,816` / `1,231`） | `48,780` | `1,269,554` | `1,354` | 完成 `5` 面板（`299.33 s`，`848,020 KiB`） | `timeout` |
| `1.105` | `1.104948405613` | `11,735`（`10,505` / `1,230`） | `20,694` | `858,120` | `873` | 完成 `5` 面板（`299.05 s`，`883,576 KiB`） | `timeout` |
| `1.115` | `1.114848405613` | `9,318`（`8,085` / `1,233`） | `10,863` | `669,469` | `689` | 完成 `6` 面板（`299.21 s`，`846,164 KiB`） | `timeout` |

   - **结论与归档边界**：因 `decide +kernel` 吞吐约为 `5–6` 面板 / 300 s，即使在最宽松的 `1.115` 档位下最重分片仍需逾百倍于单分片 300 s 的预算，资源核验未通过（`resource_gate = "failed"`、`lean_numerical_certificate = false`）。按 `STAGE4_PLAN.md` 统一降级规则未将原型增入正式 31 模块（`official_modules_added = []`），原已审计的纯 Lean 全密度纪录 **`C ≤ 1.141033081649`**（`lean/PerdewSunSchurPSD/M1MellinCertified.lean`）保持完整有效。

### 5.2 Stage 4 低对比度形式化：19 原子低对比度定理纯 Lean 4.34.1 形式化（4 模块、12 条公开定理）
- **核心产物**（`stage4_track_4a2_lean_lowcontrast/summary.json`，合计 **1,073 LOC**，编译峰值 RSS `7,191,032 KiB ≈ 6.86 GiB`）：
  1. `lean/PerdewSunSchurPSD/M2ContrastData.lean`（243 LOC，2 条公开定理）：将 Stage 3 `stage3_track_a2c_variable_contact/summary.json` 中的 19 原子 × 75 区间有理 Bernstein 证书以 `decide +kernel` 完整形式化，`contrast_dimensions` 与 `contrast_cells_checked` **零公理（`axioms = []`）**通过；
  2. `lean/PerdewSunSchurPSD/M2ContrastRadial.lean`（519 LOC，5 条公开定理）：自包含证明 19 原子 `sinc` 混合核的连续性、原子频率及权重严格为正（混合核正定）、径向可积性与解析成本上界（`area_upper = 27460309417/10^12`，`B_upper = 8626910632974981812144066767199 / (2.5×10^{31})`）；
  3. `lean/PerdewSunSchurPSD/SchurPSDL2Cost.lean`（196 LOC，3 条公开定理）：仅从 $L^1 \cap L^{4/3}$ 导出 `HasCoulombEnergy`，无须逐点密度上界即证明 `DualIntegrable` 与缩放 PSD（`schur_psd_l2_cost`, `schur_scaled_sinc_psd`）；
  4. `lean/PerdewSunSchurPSD/M2LowContrast.lean`（115 LOC，2 条公开定理）：在显式可积性（$\rho^{4/3}, \rho^2$）与对比度前提 $M^2 Q_\rho \le \frac{11678097}{10000000} I^3$ 下，经精确有理立方比较（严格正裕度 $\approx 8.314 \times 10^{-9}$）导出：
     - 正密度严格版 `m2_low_contrast_lt_ps`：$-E_x[\gamma] < \frac{1174}{1000} C_{\mathrm{Dirac}} I$；
     - 一般非严格版 `m2_low_contrast_le_ps`（移除严格正性前提，涵盖 $\rho = 0$ a.e. 退化）：$-E_x[\gamma] \le \frac{1174}{1000} C_{\mathrm{Dirac}} I$。

### 5.3 Stage 4 障碍形式化：两大三维连续方法障碍定理纯 Lean 4.34.1 形式化（6 模块、2,143 LOC、34 条公开定理）
- **核心产物**（`stage4_track_4a3_lean_obstructions/summary.json`，全部 6 模块合计 **2,143 LOC**、34 条公开定理、仅标准三公理、总编译时间 `704.52 s`、峰值 RSS `7,129,752 KiB ≈ 6.80 GiB`；明确归类为方法受限 **`OBSTRUCTION`**，而非交换能反例）：
  1. **非对称双液滴固定 $\mu = s_+$ 两格屏蔽代价障碍（3 模块、1,200 LOC、19 条公开定理）**：
     - `TwoCellCompression.lean`（512 LOC，1 条公开定理 `two_cell_compression`）：将两单位质量格、固定 $\mu = s_+$、允许任意有符号变接触与二次型正定屏蔽的三维连续代价压缩为显式标量不等式；
     - `TwoDropletMoments.lean`（616 LOC，16 条公开定理）：在三维连续空间精确证明球壳牛顿势定理（`newton_ball`/`newton_inside`/`newton_outside`）与核 `151/150`（半径 `1`）、晕 `149/150`（半径 `10000`、中心距 `10002`）云团的精确能量 `Dcore = 1299657/850000` 及 $I_{\mathrm{cloud}}^3$ 精确有理上界；
     - `TwoDropletObstruction.lean`（72 LOC，2 条公开定理 `cPS_lt_gauge`, `two_droplet_cost_gt_ps`）：在显式全称前提 `AdmissibleTwoCellScreen coreDensity haloDensity s` 下证成
       $$C_{\mathrm{PS}} = \frac{1174}{1000} C_{\mathrm{Dirac}} < \frac{1093136}{1000000} < \frac{s.Y(\rho_{\mathrm{core}}, \rho_{\mathrm{halo}})}{I_{\mathrm{cloud}}}.$$
       该结论严格限定于上述固定 $\mu = s_+$ 两格屏蔽代价框架，不构成对原交换能猜想的反例。
  2. **常接触零对残差算子谱障碍（3 模块、943 LOC、15 条公开定理）**：
     - `ConstantContactProjection.lean`（100 LOC，4 条公开定理）：在显式包含 `Integrable (fun x => a ρ x * f x)`、价格配对可积性与 `0 < ∫ f^2` 的 `AdmissibleTrial` 前提下（杜绝 Mathlib Bochner 积分将不可积函数默认为 0 引起的伪正交），无条件证明投影试探下界 `projected_trial_le_cost`；
     - `ConstantContactBubble.lean`（749 LOC，8 条公开定理）：无条件证明 $\varepsilon$-见证下界 `eps_witness`（对任意 $M>0, \varepsilon>0$ 存在非负质量 $M$ 密度使全部容许屏蔽代价严格高于 $\frac{2}{3}(4M/\sqrt{\pi})^{2/3}-\varepsilon$）、$M=1$ 精确有理立方超限 `cube_ratio_obstruction`（`4096/2187 > (1174/1000)^3`）及 `sharp_gt_cPS`（$C_{\mathrm{PS}} < \mathrm{sharpConst}\ 1$）；
     - `ConstantContactSharp.lean`（94 LOC，3 条公开定理）：在显式前提 `SharpCoulombHLS`（Frank–Lieb 锐 HLS 常数）下证成上界与精确上确界等式 `constant_contact_sharp_of_hls`：$\sup_{\int\rho=M}\inf_{F,\mu,c} \mathrm{formCost} = \frac{2}{3}(4M/\sqrt{\pi})^{2/3}$。

### 5.4 Stage 4 M1 下确界：M1 全非均匀连续认证新纪录与全谱原始下界（`UNDECIDED`）
详见 `stage4_track_4b1_m1_infimum/summary.json` 与 `DATA_NOTES.md`（峰值单进程 RSS `1,365,824 KiB ≈ 1.30 GiB`，纯 CPU）：
1. **对偶侧双路径全非均匀连续认证（均经精确有理目标核算与外向舍入连续覆盖）**：
   - **路径 1A（未改动原版 `m1_cert_10938/verify_m1_mellin.cpp` + `certify_m1_mellin.py`，输入 `compatible.json`）**：12 宽度、1 活跃 Yukawa 速率、216 knots、17 块（175 精确 Gram 因子），150 轮有限白化定价（停机最小定价特征值 `-0.002029`）并经 `1207×1721` 修补及 `883×1097` 独立偏移留出检验（正残差 `0.0`）；连续覆盖经 `5,729` 个接受面板、`8,768,480` 个最终紧致覆盖叶（`120.35 s`）证成
     $$C \le \mathbf{1.093481136424}, \qquad F_x \le \mathbf{1.175121862523}$$
     （精确有理上界 `5677678669520254804371704120278692342600957715050949 / 5192296858534827628530496329220096000000000000000000`）。
   - **路径 1B（扩展复 Hermitian C++17 外向舍入验证器 `verify_extended.cpp` + `certify_extended.py`，输入 `extended_refined.json`）**：先在小型混合/纯 E/$m=4$ 原型上完成定向舍入、自测与连续覆盖校验（`C ≤ 5.290891660305`），再在复 Hermitian $E$（$m \le 2$，频点 $\omega \in \{0, 0.5, \dots, 7, 8, 9, 10, 12\}$）+ 实 $Y$ 字典上运行 150 轮有限定价（停机最小定价特征值 `-0.001150`），初版 216 knots（`extended.json`）证成 `C ≤ 1.093385868897`；冻结 Gram 因子与 $\alpha$ 后执行单遍 1,112 二进 knots 径向细化（`extended_refined.json`，21 块、86 虚部行，独立偏移留出 `883×1133` 正残差 `0.0`，`5,291` 接受面板、`263,986` 叶、`75.84 s`），**刷新全非均匀三维连续认证纪录**：
     $$C \le \mathbf{1.093356981798}, \qquad F_x \le \mathbf{1.174988438351} < 1.175$$
     （精确有理上界 `1089990532194506022268754956572329156481010244242615211 / 996920996838686904677855295210258432000000000000000000`；C++ 侧额外 2-ulp 整数核验对应 $C \le 1.093356981800$、$F_x \le 1.174988438353 < 1.175$）。该纪录较 Stage 3 `1.093694517702` 再降至少 **`3.375e-4`**，将距 $C_{\mathrm{PS}}$ 的间隙首次压缩至 `0.001` 以下（**`0.0009198`**）。同时诚实记录：两条路径均在 150 轮停机且存在负定价特征值，不推断无穷维最优点；路径 1B 兼具额外频点与轮次，不做单一正弦项归因。
2. **原始侧全谱 PSD 下界与夹逼区间（`primal.py`）**：
   - 采用构造性全谱分解 $K = c T_\omega^* T_\omega + 2w e^{-k}$ 与 $B=K1,\ BB^* \preceq M(0)K \preceq K$，严格满足 $A \le 1$ 及全部半径 $r \ge 0$ 上的 $M(r) \le 1$（零逐频 Gram 假定），借三次插值与更细径向细分得到精确全谱原始下界 **`1.091817185786182128`**（精确有理值见 `summary.json` `lower_exact`，较 Stage 4 探针的 `9.26e-16` 增量来自细化插值而非超越 $C_1$ 障碍）。
   - **M1 认证夹逼区间**：`[1.091817185786182128, 1.093356981798]`，认证宽度上界 **`0.0015398`**（仍大于决断目标 `0.0003` 且跨越 $C_{\mathrm{PS}}$），故 M1 下确界相对 $C_{\mathrm{PS}}$ 的方位仍为 **`UNDECIDED`**。

### 5.5 Stage 4 超越 M1：超越 M1 的三条费米子谱约束机制评估（`UNDECIDED`）
详见 `stage4_track_4b2_beyond_m1/summary.json` 与 `DATA_NOTES.md`（不改变全密度连续认证纪录）：
- **分级物理回归零违背**：全部 10 个满占据投影态与 2 个部分占据边界守卫矩阵 $\gamma_A$（环收缩 `3/32 ≠ 1/16`）、$\gamma_B$（`27/250 ≠ 9/100`）均零违背通过（初始错误的 flag 公式因在 `UEG_periodic` 出现 `-0.3325` 违背已被拒绝并留档）。
1. **自由 $\mu(x) \ge 0$ + 非局域屏蔽 + 正交模式压缩 2-RDM $Q/G$（准自由 Wick/Slater 假设）**：
   - **消除非对称双液滴（`151/150, 149/150`）固定 $\mu=s_+$ 障碍（`1.0931365`）**：在核内取显式 $\mu(r)=1/(1+r)-1/2$、$\lambda=1/4$、零屏蔽（$F=0$），经精确有理立方比较（$\pi < 355/113$）证成解析上界 **`1.092076119 < 1.092077 < C_PS`**（投影专属 `ring` 给 `1.092091626 < C_PS`，仅行约束则仍为 `1.093262419 > C_PS`）；192 节点径向求积消融依次降至 `1.091836`（自由 $\mu$）→ `1.091759`（加屏蔽）→ `1.090551`（加区域环）→ **`1.090521514`**（加 $Q/G$）。
   - **同心壳壁垒仍在**：在 `lane`（$N=2,3,4$）与 `p0`（$N=8,64$）同心壳上，192 节点最优上界分别为 `1.139993 / 1.156357 / 1.165379 / 1.180188 / 1.202139`，全部仍显著高于 $C_{\mathrm{PS}}$（`concentric_all_below_PS = false`）。
2. **投影环收缩恒等式 + 平滑 3 点窗口（`scope: projection_only`）**：
   - 在有限训练网格（`158×283`、16 轮联合重定价）与 3 组偏移留出/回放网格修补后，有限代价仅从 `1.093630892030`（M1）微降至 **`1.093630503631`**（额外降幅 **`3.88e-7`**），且活跃权重全部来自 `Jordan` 分配，环专属分配（`mixed`/`projection`）权重均为 `0.0`；未做连续认证，依托 `StructuralObstructions.projection_bound_all_contractions` + `M1ContactBridge.countable_trace_fatou` 的提升链前提尚未建立（`premise_established_here = false`）。
3. **基于 `M3NonSphericalN2.general_N_cp_kernel_identity` 的 $\mathbb{C}P^{N-1}$ 投影谱约化（`scope: projection_only`）**：
   - 显式建立双轨道乘积交换能与 $\mathbb{C}P^{N-1}$ 核恒等式的算子映射（误差 $\le 6.67 \times 10^{-16}$）；在沿用 M3 标量 Lane–Emden 与角向输入的前提下（7 次、64 有理 Bernstein 子区间精确立方校验），将普适秩 2 条件常数由 **`2163/2000 C_1 ≈ 1.180800`** 改善至 **`5397/5000 C_1 ≈ 1.17850747`**（系数降幅 `21/10000`）；但 $N \ge 3$ 维数相关角向界随 $N$ 增长（$N=3$: `1.3830`, $N=4$: `1.4894`, $N=8$: `2.1526`, $N=16$: `3.3148`, $N=64$: `8.1931`），无秩一致增益。

### 5.6 Stage 4 反例排查：复数涡旋轨道、多中心 $p,d$ 基与 $N=8$ Lane–Emden 定向反例排查（`UNDECIDED`，0 超线）
详见 `stage4_track_4b3_vortex_counterexample/summary.json`、`ANALYSIS.md` 与 `verify_gate.json`：
- **扫描规模与记录台账**：共筛查 **404 条记录（356 个互异物理态；其中 48 个满秩复 $p$ 投影退化重合于 $S^{-1}$）**，另有 50 个几何与 $N$ 不兼容构型显式记入 `construction_failures`（不静默丢弃），全集 **0 条超越 $C_{\mathrm{PS}}$、0 条超越 $C_1$**，全局最高比值为 **`1.091792669 < C_1 < C_PS`**：
  - **F1（正则三维复数涡旋轨道 $(x\pm iy)^{|m|}e^{-a|r|^2}$，$m=1,2,3$，环面与多中心组合）**：45 条记录、13 个真复数态，最高比值 `1.028739`（单轨道 $m=1, a=0.7$）；时间反演破缺的秩 $\ge 2$ 复混合态均低于 `0.84`。
  - **F2（多中心 $p,d$ 笛卡尔高斯基，$N \in \{4,8,12,16,20,24,32\}$，投影与一般收缩）**：348 条记录、108 个真复数态，粗扫描最高比值 `1.000152`、轴对称链精确重建最高比值 `1.002109677`（$N=32$ 共轴链投影，均远低于 $C_1$）。
  - **F3（$N=8$ Lane–Emden 接触后重叠，8-高斯拟合单液滴复现 $C_1$ 至 $2.2 \times 10^{-5}$，立方体 8 液滴 Löwdin 正交化）**：11 个间距态从接触点 $L/R=2.0$ 的 **`1.091792669`** 单调递减至 $L/R=0.7$ 的 `1.061140`，无任何接触后上升趋势；在真实重叠点 $L/R=1.5, 1.2$ 独立复核径向阶数（36 vs 64，相对差 $\le 5.81 \times 10^{-7}$）与角向阶数（`18×36` vs `30×60`，相对差 $\le 2.70 \times 10^{-8}$）收敛性。
- **实空间规范不变复数核验**：在重建 1-RDM 核 $\gamma(x,y)$ 上计算归一化三点环不变量 $\mathcal{R}(x,y,z) = |\operatorname{Im}(\gamma_{xy}\gamma_{yz}\gamma_{zx})|/|\gamma_{xy}\gamma_{yz}\gamma_{zx}|$，全集识别 **121 个真复数态**（$\mathcal{R} > 10^{-6}$，最高达 `0.999999999965`），并对**全部 121 个**真复数态的已保存空间证人三元组用 **60 位 `decimal`** 直接独立复算（不重搜、全部通过，最大相对误差 `2.26 × 10⁻¹⁶`）；其余 283 条记录归类为有限探测网格 `no_nonzero_ring_on_probe_grid`（其中 280 条在探测网格上 $< 10^{-12}$），逐轨道全局 $U(1)$ 纯规范相位回归残差为 `1.425 × 10⁻¹⁴ < 10⁻¹²`。
- **独立双路线交叉核验（`verify_gate.py`，92 个完整重建态；`selftest.py` 56/56 通过）**：覆盖前 30 高比值态、全部 11 个 $N=8$ Lane–Emden 态、8 个最高复不变量态、全部 9 个 $f$ 轨道态与前 5 个 $d$ 轨道态、3 个涡旋壳层态及全部 52 条 $N \ge 16$ 共轴链。交换能 $X$（解析 McMurchie–Davidson ERI 对照 `erf` / 轴对称 Fourier / 三维 Fourier 独立积分）相对差 $\le 2.7 \times 10^{-6}$；分母 $I$（共轴链采用精确轴对称双阶次，相对差 $\le 8 \times 10^{-10}$；一般几何采用 Becke 幂次 8 vs 13 双分区，相对差 $\le 7.1 \times 10^{-6}$）；60 位十进制立方判定。结果：**0 原始超线、0 重建超线、0 重建/谱合法性失败、0 精度失败**，验证集最高比值 `1.091792686`（`F3 emden_N8 L/R=2.0`），裁决 **`UNDECIDED`**。

### 5.7 Stage 4 独立审查记录

全部核心设计与实现均经非作者、零父历史的独立异构审查（同一材料不交回作者自审），最终全部以零阻断项通过：
- **设计审查（`STAGE4_PLAN.md` Revision 4）**：两路独立设计审查均给出通过结论，零阻断项、零重要项。
- **代码审查（10 个新增 Lean 模块 + `lean/verify_all.sh` + `lean/PerdewSunSchurPSD/FullAxiomAudit.log`）**：两路独立代码审查均给出可接受结论，零阻断项、零重要项。
- **代码审查（Stage 4 M1 下确界 C++17 `1.093357` + Stage 4 超越 M1 + Stage 4 审计加固/Stage 4 局部 Hermite 探索）**：零阻断项、零重要项。
- **代码审查（Stage 4 反例排查）**：经多轮对抗边界深挖（覆盖原始超线保留、不可哈希畸形记录、溢出数字 `1e320`/`10**320`、实空间 121/121 见证直检与独立双端加载）后签收，零阻断项、零重要项、零轻微项。

---

## 6. Stage 5 成果汇总：全局 $F_x < 1.174$ 突破、局域角向认证与量子化学扫描

Stage 5 按 `STAGE5_PLAN.md` 并行推进四个工作包，并在 M1 压缩突破至 `1.092643`（精确 `1.092642142799`）后增设冲刺工作包 `Stage 5 破线证书`，最终以计算机辅助严格证明在三维单自旋通道确立全局增强因子界 $F_x < 1.174$（$C < C_{\mathrm{PS}} = 1.174\,C_{\mathrm{Dirac}}$），同时严格区分尚未触达的非极化精确十进制阈值 `0.867`（$C_{0.867}$）、单轨道锐常数 $C_1$ 及 SCAN 逐点局部界 $F_x(\mathbf{r}) \le 1.174$。

### 6.1 `Stage 5 热启动` 与 `Stage 5 破线证书`：全非均匀三维 M1 证明严格确立全局 $F_x < 1.174$（`M1_CERTIFIED_BELOW_PS`）

1. **中间热启动里程碑（`Stage 5 热启动`，`stage5_track_5a_m1_squeeze/summary.json`）**：
   - 将复 Hermitian Laguerre–Mellin 字典扩展至 `E6`（成对次数 12）与 14 项 Yukawa（29 块、1,997 knots），经 C++17 定向舍入连续覆盖（`319,924` 叶）与 192 位 `Arb` 审计，将全密度上界由 Stage 4 的 `1.093357` 压降至 **`1.092642142799`**（6 位向上 `1.092643`，$F_x \le 1.174221$），并给出全谱原始下界 `1.091817185786182128`（192 位 `Arb` 复核）。
2. **最终突破证书（`Stage 5 破线证书`，`stage5_track_5a_push/summary.json`, `ANALYSIS.md`）**：
   - 在 `Stage 5 热启动` 基础上经 Nesterov–Todd 缩放混合定价（`NT-blend`，307–313 步）与径向细化，构建 127 块精确复 Hermitian 半正定（PSD，均为秩亏）谱核（65 块 `E`［1 `base` + 1 `gau` + 63 `cos`］、62 块 `Y`［1 `base` + 61 `cos`］，719 行、483,575 矩阵元、124 复块；全部 110,146 项有理参数中仅高斯衰减指数 `blocks[1].parameter = 3/10`（$e^{-\beta(\log\theta)^2}$ 中 $\beta = 3/10$，对应频率方差 $2\beta = 3/5$）为非二进有理数，其余 110,145 项为二进有理数）、$\alpha = 51155806178591/2^{46} \approx 0.726968$、相位无关复接触项 $c_0 = 1724187098293233122445/2^{72} \approx 0.365111$（22 位分子与 22 位分母）、孤立最慢 Yukawa 射线 `[1/32768, -1/8]`（速率 `1/256`，精确负非对角接触系数 `-1/262144 = -2^-18`，对角代价 `2^-30` 已计入 $c_0$，使 $u \ge 768$ 时未缩放直接接触尾项满足 $\Delta_{\mathrm{direct}}/e^{-u/256} \le -4.630131 \times 10^{-12} < 0$）以及 1,997 节点径向包络（hat 代价仅 `3.2785 × 10⁻⁴`）。
   - **精确目标与三阈值定位**：精确有理上界 `upper_exact = 217808575858796647219199466474800296324335334017389711 / 199384199367737380935571059042051686400000000000000000`（54 位分子与 54 位分母），严格向上舍入得 **$C \le 1.0924064020593627$**（12 位向上 `1.092406402060`、6 位向上 `1.092407`）、**$F_x \le 1.1739668870905156 < 1.174$**（12 位向上 `1.173966887091`、6 位向上 `1.173967`）；32 项双侧 Machin $\pi$ 有理立方检验得 **`cube_sign = -1`**，严格证成低于 $C_{\mathrm{PS}}$ 达 **`3.081241448 × 10⁻⁵`**。按第 1 节三阈值对照表，该证书尚未触达精确非极化十进制阈值 `0.867`（$C_{\mathrm{cert}}/2^{1/3} = 0.8670435\ldots > 0.867$，尚差 `5.48518 × 10⁻⁵`）或 $C_1$（尚差 `5.892 × 10⁻⁴`），且与逐点局部 SCAN 界 $F_x(\mathbf{r}) \le 1.174$ 属不同问题。
   - **多路独立复验（编译后总耗时 `348.98 s`，2 线程纯 CPU）**：
     - C++17 x86-64 SSE2 定向舍入连续覆盖（`verify_m1_laguerre.cpp`，`FE_UPWARD`、`asm volatile`，`objdump` 复核 0 FMA / 0 x87 / 0 `libm` 超越函数导入）：明确断言 Hermitian 包络对称性（`:152`），在 `negative_direct_tail()`（`:471–515`）采用精确第 `idx` 行、第 `0` 列索引，并在 `tail_slab()`（`:574–626`）强制执行 `cutoff >= U` 与 `negative_direct_tail()` 先置校验（$a=0$ 时由最慢 Yukawa 直接吸收 $u A_0$ 而无除零），同时对 $a > 0$ 显式计入定向舍入的未缩放单接触上界 $A_0 / t$（`:590–591`）；保守 Stage-4 DCT 余项（`c/4, 136`）以 **`486,060` 叶**（`184.23 s`）通过，标准 DCT 余项（`c/2, 24`）以 **`402,251` 叶**（`114.834 s`）通过；全部 **67 个径向尾带**（66 个常规 $\theta$-带 + 1 个小尺度带）在 $U=768$ 下均通过，SSE2 向上舍入最大比值 **`0.8477901739447268`**（`0x1.b2118dbdecedfp-1 < 1`）、最小裕度下界 **`0.11065283133370862`**（`0x1.c53be73c9bfc8p-4`）；小 $\theta \in (0, 2^{-21}]$ 解析通过；同时正确拒收 3/3 扰动负测试（`interior` / `extreme` / `oscillatory`，`1.378 s`）；
     - 192 位 `Arb` 五项独立审计全部通过：`hermitian_psd`（127 块精确 $H=V^*V$ 半正定性与 3D 谱二次型，`0.561 s`）、`sign_audit`（负接触定向、12 组 Yukawa 探针、3D 径向与复非径向球例及有符号 Loewner 边界确认 `false`，`0.685 s`）、`laguerre_d56`（20 组 $k+l \le 12$ Hankel 积分最大误差 $\le 5.40 \times 10^{-50}$，`0.08 s`）、`point_arb`（9 个极端角点 0 违背，`0.644 s`）、`marginal_arb`（39 个保守边缘叶周边 `2,496` 子格，其中 `704` 个覆盖完整子格 `shift = 0`、`1,792` 个半径收缩至子格半宽的 $2^{-28}$ `shift = 28`，0 违背、0 未决，最紧上界 `-4.828 × 10⁻¹⁵`，`45.272 s`）。
   - **显式未执行项（`not_run`）**：将该 127 块 12 次复接触证书迁入 Lean 4.34.1 内核的形式化验证（以及 M1 锥最优性证明、GPU、Slurm）尚未执行。

### 6.2 `Stage 5 同心壳`：超越 M1 同心壳 160 位张量 / 256 位主认证 `Arb` 认证与 3 个新 Lean 4.34.1 模块

详见 `stage5_track_5b_beyond_m1/summary.json`（总耗时 `129.59 s`，峰值 RSS `516,024 KiB`）：
1. **五组同心壳全部严格证低于 $C_{\mathrm{PS}}$**（打破 Stage 4 自由 $\mu + Q/G$ 在 `1.1400–1.2021` 的壁垒）：在 113 个角向通道上采用精确有理 $\mathrm{LDL}^\top$ 零主元检验与 `Arb` Chebyshev/Bernstein 细分积分（张量阶段 160 位 `Arb`，主认证 256 位 `Arb`），五组剖面全部获得严格负立方检验与向上舍入上界（6 位向上上界，括号内附 12 位上界）：
   - `Lane N=2`（15 通道）：**`1.076590`**（`1.076589593281`）；`Lane N=3`（15 通道）：**`1.073311`**（`1.073310403726`）；`Lane N=4`（15 通道）：**`1.082225`**（`1.082224572038`）；
   - `p0 N=8`（21 通道）：**`1.085115`**（`1.085114644339`）；`p0 N=64`（47 通道）：**`1.092179`**（`1.092178254025`，最大增强因子 $F_x \le 1.173722$；五组全部严格 `< C_PS`）；
   - 全部 14/14 有限元物理回归测试（含复壳层与部分占据态）零违背通过。
2. **新增 3 个纯 Lean 4.34.1 正式模块（1,197 LOC、27 条公开定理、仅标准三公理）**：
   - `CoreTangent.lean`（187 LOC，7 定理）：形式化核切线价函数 `corePrice` 与核切线对偶上界；
   - `TwoDropletUpper.lean`（395 LOC，10 定理）：在非对称核-晕双液滴（`151/150` + `149/150`，半径 `1` / `10000`，距 `10002`）上严格证成 $-E_x[\gamma] < \frac{1092011}{1000000} I < C_{\mathrm{PS}} I$（覆盖 `FiniteRankRDM` 与 `CountableFiniteTraceRDM`）；
   - `LocalizedAngularDual.lean`（615 LOC，10 定理）：在纯内核形式化任意自然数阶 Legendre Gram 恒等式 $P_n(\langle\hat x,\hat y\rangle)$（每阶 $2\ell+1$ 特征）及局域角向 Schur–PSD 对偶。

### 6.3 `Stage 5 覆盖缩放`：纯 Lean 4.34.1 高次 Bernstein 覆盖缩放研究（`FALLBACK_RETAINED`）

详见 `stage5_track_5c_lean_1100/summary.json`、`STAGE5_LEAN_COST_CURVE.json` 与 `DATA_NOTES.md`：
- 生成 **20 份真实高次离线覆盖**（12 份秩 7 覆盖目标 `1.0999 / 1.105 / 1.115`，8 份秩 6 覆盖目标 `1.105 / 1.115`，阶次 $d \in \{4,6,8,10\}$，192 位 `Arb` 余项），全部 **`116,080`** 个 Bernstein 叶节点通过 80 位定点中心独立复算（`0` 失败）；对照 Stage 4 2 次覆盖在 `1.09985` 档位所需的 `17,047` 个总面板，Stage 5 高次覆盖在 `1.0999` 档位的总面板数压缩至 `5,524`（4 次）、`2,967`（6 次）、`2,148`（8 次）与 `1,805`（10 次）。
- 编译并审计 **43 个纯内核原型模块**（`proto/M1Int*.lean`，`775` 条公开定理，含 `560` 条零公理无 Mathlib `Init` 分片定理；`Init` 分片峰值 RSS `1.11 GiB < 2 GiB`，Mathlib 原型峰值 RSS `7.26 GiB < 7.8 GiB`）。
- 尽管高次显著压缩面板数，8 次与 10 次单中心核验开销剧增，最优阶次落在 6 次（最快单中心样本 `14.31 s`）；按乐观 8 槽并行折算，仅中心核验耗时在 `1.0999 / 1.105 / 1.115` 三档分别达 **`76.56 / 69.40 / 62.96 min`**（尚未计入余项、直接面板与全局拼接），均超过 45 分钟（`2,700 s`）单机预算。按计划统一回退规则，全部原型保留于 `stage5_track_5c_lean_1100/` 隔离目录，零新增未注册模块，既有纯 Lean 全密度纪录 **`C ≤ 1.141033081649`** 完整保留。

### 6.4 `Stage 5 量子化学扫描` 与 `Stage 5 论文升级`：校准三维量子化学扫描与论文图表升级

1. **校准三维量子化学扫描（`Stage 5 量子化学扫描`，`stage5_track_5d_pyscf_scan/summary.json`, `ANALYSIS.md`）**：
   - 使用 `PySCF 2.15.1`（纯 CPU、2 线程）在 5 条物理轴上完成 **258 个互异已验单自旋物理态**（去重 23 条重复记录，显式跳过 2 条空 $\beta$ 通道，0 占据越界）：A1 基组收敛（16 态，H/He/$\mathrm{H}_2$ 至 `aug-cc-pV5Z`、Li 至 `cc-pV5Z`，最高 `1.085131`）、A2 1–3 周期原子离子与双自旋通道（86 态，最高 `1.084699`）、A3 七双原子分子键解离曲线（74 态，最高 **`1.088397958`** 于压缩 $\mathrm{H}_2$ $R=0.5\,\text{\AA}$，低于 $C_1$ `3.419 × 10⁻³`、低于 $C_{\mathrm{PS}}$ `4.039 × 10⁻³`）、A4 CASSCF/MP2/FCI 分数占据自然轨道（31 态，最高 `1.071985`）、A5 真复数时间反演破缺态（51 态，最高 `1.053349`）。
   - 100% 物理态经双独立交换路线（AO `get_jk` 对称+反对称 vs 分块 MO 收缩，`max_X_rel_diff = 1.65 × 10⁻¹⁵`）、双独立 DFT 网格（`treutler_L5` vs `mura_knowles_L7`，`max_I_spread = 3.06 × 10⁻⁷`）及 51/51 真复数见证 60 位 `Decimal` 复算（`max_rel_dev = 2.22 × 10⁻¹⁶`）独立复验，`18/18` 对抗自测全过，统一裁决 `UNDECIDED`（无反例，与 `Stage 5 破线证书` 证明完全吻合）。
2. **配套英文论文与矢量图升级（`Stage 5 论文升级`）**：
   - 全面升级 `paper/main.tex`、`paper/main.pdf`（26 页）与 `paper/make_figures.py`（从磁盘实测 JSON 重新生成全部 5 幅矢量图），并补充 `stage5_track_5a_push/ANALYSIS.md` 与本总报告 Stage 5 章节，严格区分 Lean 4.34.1 内核定理与 C++17/`Arb` 计算机辅助证明边界及三阈值口径。

### 6.5 Stage 5 极端复核台账与历史归档资产说明

- **Stage 5 双路极端复核与定向修订**：
  - 委托两路零父历史的独立异构审查对全仓 Stage 5 成果（C++17 验证器、192 位 `Arb` 审计、34 模块 Lean 套件、26 页配套论文及历史归档清单）执行双路独立复核，并据此定向完成以下五项修订：
    1. **三阈值口径严格区分**：在 `paper/main.tex`（Table 1）、`REPORT.md` 与 `stage5_track_5a_push/ANALYSIS.md` 全文统一区分全局 $F_x < 1.174$（$C < C_{\mathrm{PS}}$，已证成）、精确非极化十进制 `0.867`（$C_{0.867}$，未触达）、单轨道锐常数 $C_1$（未触达）以及 SCAN 逐点局部界 $F_x(\mathbf{r}) \le 1.174$（独立局部问题）；
    2. **`verify_m1_laguerre.cpp` `tail_slab` 字面完备化与重跑刷新**：增补 Hermitian 包络对称性断言（`:152`）、`negative_direct_tail()` 精确第 `idx` 行第 `0` 列索引（`:471–515`）、`tail_slab()` 中 `cutoff >= U` 与 `direct_tail_verified` 先置护栏（`:577–578`）以及 $a > 0$ 时未缩放单接触上界 $A_0 / t$ 的显式定向舍入累加（`:590–591`）；重跑 `bash replay.sh verify` 刷新 `summary.json` 与 `verification.log`（总耗时 `348.98 s`，全部 67 尾带 SSE2 向上舍入最大比值 `0.8477901739447268` / `0x1.b2118dbdecedfp-1 < 1`，最小裕度下界 `0.11065283133370862` / `0x1.c53be73c9bfc8p-4`，`objdump` 仍确认 0 FMA / 0 x87 / 0 `libm` 超越函数导入），并同步更新 `paper/main.tex`、`paper/main.pdf`、`ANALYSIS.md` 与本报告；
    3. **干净检出论文构建步骤补齐**：在 `paper/main.tex` 附录与本报告第 7 节补充说明 `.gitignore` 忽略 `*.pdf` 时须先生成 5 幅矢量图再编译 `main.tex`；
    4. **历史归档资产透明化清理**：如下条所记。
- **历史归档资产透明度说明**：
  1. 早期归档清单 `m1_all_density/run_manifest.json:43` 与 `m1_push_1174/summary.json:238` 中原记录的本机绝对路径已转换为仓库相对路径（`attempts/Conjectures/W4_CoupledCluster/pylibs`），未修改任何数值结果或证书数据；
  2. 早期 0 字节文件 `m1_push_1174/repaired_tighter_certificate.json` 为历史归档中遗留的空占位文件，原样保留于归档目录中未作改动。

---

## 7. 非极化阈值突破、14 模块连续分析桥与内核重演可行性门

### 7.1 新认证纪录（`stage6_track_6a_break_0867`）

证书、审计与负测试的完整技术说明见 `stage6_track_6a_break_0867/ANALYSIS.md`；本节仅记录结论与信任边界。裁决 `M1_CERTIFIED_BELOW_0867`（`aspiration_met: true`），精确有理上界

```
362975969851102926448794717490187945021870615858801403
/ 332306998946228968225951765070086144000000000000000000
= 1.09229107723318383874668140912125331...
```

严格向上 12 位 `1.092291077234`、36 位 `1.092291077233183838746681409121253316`；$F_x \le 1.173842951963$；$C/2^{1/3} \le 0.866952002528$。两项精确有理立方判定符号均为 `-1`（`cube_sign_0867`、`cube_sign_1174`），裕度分别为 $\ge 6.047302567 \times 10^{-5}$ 与 $\ge 1.4613 \times 10^{-4}$。**未主张**：逐点 SCAN 局部界、$C_1$ 可达性，以及原始下界严格高于 $C_1$（`primal_above_C1_established = false`）。

### 7.2 新增 14 模块连续分析桥（`lean/PerdewSunSchurPSD6`）

该命名空间为**纯增量**资产：34 模块基线未被修改，纯 Lean 全密度纪录仍为 `1.141033081649`。全桥按拓扑序由 14 个模块组成（`S6Phase` → `S6Laguerre` → `S6GaussianMoment` → `S6HankelPair` → `S6ComplexGram` → `S6SlowRay` → `S6ComplexSchur` → `S6TruncationSet` → `S6YukawaUniform` → `S6TailSlab` → `S6SmallScale` → `S6ChebyshevLobatto` → `S6CompactInterior` → `S6Assembly`），在内核内证明：

- 复 Hermitian 12 次 Laguerre–Mellin 与 Yukawa 正性、Mellin 相位与复 Gram 互易性 `Re[D(a)^* H_b D(b)]`；
- 孤立秩 1 负最慢 Yukawa 射线接触（速率 `1/256`，非对角系数 `-2^{-18}` 对应对角代价 `2^{-30}`）；
- 逐带倍增尾带（$U \ge 768$）与单侧小尺度带（$\theta \in (0, 2^{-21}]$）；
- 物理面板 16 次 Chebyshev–Lobatto DCT-I 的完整 soundness 链：迭代 Rolle 定理、精确首一 Lobatto 节点多项式 $4((b-a)/4)^{17}$、复 Cauchy 17 阶导传递、仿射帽不变性、任意 `ComplexCertSpec` 的复圆盘全纯包络，以及有限系数尾界与小尺度界；
- 6 条**无条件**全局交换见证定理：`micro_zero_cert_*`（零块见证，基于恒消失的 `zeroComplexSpec`，代价 $1+\pi$）、`slowRay_cert_*`（$2 + 2^{-30} + (63/250)\pi$）、`dct_witness_*`（$1+8\pi$，两带变截止 $[1,2]$ 证书，$U_{\mathrm{slab}} = 2 > 1$）。

**诚实披露三项**：（a）`cBlockAbsWeight` 采用逐行模长乘积和 $\sum_l \lVert v_{l,i}\rVert\lVert v_{l,j}\rVert \ge |H_{ij}|$，按三角不等式逐项支配真实 Gram 模 $|H_{ij}|$；而 C++ 验证器对 `cos` 模块采用 $\lvert\Re H_{ij}\rvert + \lvert\Im H_{ij}\rvert$，这是 $|H_{ij}|$ 的另一个上界。二者都支配 $|H_{ij}|$，但一般互不支配，且在秩 1 块上就已不同：实际证书秩 1 块 `blocks[11]`（`E/cos0.625`，条目 $(0,1)$）的逐行模长乘积和为 $\approx 0.133976341421$，而 C++ `cos` 权重为 $\lvert\Re H_{ij}\rvert + \lvert\Im H_{ij}\rvert \approx 0.180267391208$。（b）桥内的通用有限系数接口（`smallScaleSpecBound` 与 `smallScaleKernelOK_of_specBound`；经 `s6DirectHermCharge`、`directTailCharge` 表述的 `DirectTailSignOK`）只对抽象的 `ComplexCertSpec` 陈述，当前**无法**在实际 66 块证书上实例化：在该证书上 $U = 768$ 处仅 `blocks[12]` 第 0 行（列 0 与 78，即接触列配宽度 $p_{12} = 800$，半整数因子 $U(p/\pi)^{3/2} \approx 3.1\times 10^{6}$）一项即可贡献 $\approx 3.3\times 10^{4}$，而 $t_0 = 2^{-21}$、剖面地板 $h_{\min} = 2^{-48}$ 的 `SmallScaleOK` 只允许 $M \le (2^{-48} - 2^{-63})/2^{-41} \approx 7.8\times 10^{-3}$；同时 `s6DirectHermCharge` 仅保留 Hermite 接触列的端点值、丢弃 C++ 验证器保留的高斯衰减 $e^{-su^2}$，故无法为该证书证成 `DirectTailSignOK`。另注：示例有理数据 `stage6SmallScale` 取 $\alpha = 1.09229$、$h_{\min} = 2^{-35}$，与实际证书的 $\alpha \approx 0.727833$、$h_{\min} = 2^{-48}$ 不同。（c）本桥形式化的是**连续分析 soundness 归约**，66 块 $< 0.867$ 证书本身仍由 C++17/`Arb` 流水线复算，论文中没有任何内核定理断言 `1.092291077234`。

**最终实测度量**（来源：`lean/PerdewSunSchurPSD6/BUILD_METRICS.json` 与 `STAGE6_BRIDGE_AUDIT.log`，`14/14` 模块全过，`fail=0`，与论文 `paper/main.tex` 顶部宏完全同步）：

| 指标 | 最终实测值 | 口径 |
|---|---:|---|
| 公开定理数 | 730 | `totals.public_theorem_count`（编译环境全量枚举，论文宏 `\BridgeThmCount`） |
| 源码行数 | 15,399 | `totals.source_lines`（论文宏 `\BridgeLineCount`） |
| 峰值 `RssAnon` | 1,285.9 MiB | `totals.rss_anon_peak_kib / 1024 = 1,316,748 / 1024`（远低于 `4 GiB` 上限，论文宏 `\BridgePeakRss`） |
| 总 `.olean` 大小 | 36,612,056 B | `totals.olean_bytes`（约 `34.92 MiB`） |
| 拓扑序编译墙钟 | 678.96 s | `totals.wall_seconds`（单进程 `CRNT_BUILD_SLOTS=8 CRNT_LEAN_THREADS=2`） |

### 7.3 纯 Lean `< 1.100` 内核重演可行性门（`stage6_track_6b2_lean_1100`）

裁决 `FALLBACK_RETAINED`。四档候选（`10999/10000` 的 $d=6$ 与 $d=8$、`110495/100000`、`11149/10000`）在 8 槽 `9,000 s` 墙钟上限下全部失败，且失败于**两个独立理由**：

| 候选档位 | 次数 $d$ | 乐观最快单块外推（s） | 完整 8 槽投影（s） | 判定 |
|---|---:|---:|---:|---|
| `10999/10000` | 6 | 13,998 | 77,291 | 失败（墙钟 + soundness） |
| `10999/10000` | 8 | 26,522 | 67,513 | 失败（墙钟 + soundness） |
| `110495/100000` | 6 | 12,689 | 124,196 | 失败（墙钟 + soundness） |
| `11149/10000` | 6 | 11,512 | 56,809 | 失败（墙钟 + soundness） |

（i）**墙钟**：乐观外推已全部超过 `9,000 s`；（ii）**soundness**：实到整数归约在四档均未完成——Gram 参数到通用导数表与阶乘、打包整数求值器给出的每个实混合导数包络、打包控制到多项式的进位不变量、直接叶 soundness 与完整内部铺砌均待补。故未放置任何部分模块。

**单块孤立基准（`tier_1095`，仅作算术规模测量）**：7 块 / 62 行 / 参考面板序号 1,991（共 2,064）的高 $u$ 面板，`69.74 s`、`.olean` `3.73 MB`、峰值 `RssAnon` `123.6 MB`，两条公开定理零公理。该基准的见证生成器把虚部整体清零、并以共享绝对行界丢弃相位符号，**连抵消主导面板都未刻画**，不构成全密度证明；按同等代价盲目复制到 2,064 个参考面板得串行 `143,936 s`、理想 8 槽 `17,992 s` 与 `7.71 GB` 的 `.olean`。该复算与上表四档投影是**两种不同的探针设计**（单个高 $u$ 面板的盲目复制 vs. 每档「最快完整编译块」外推），口径不同、不直接可比；但两者各自独立地超过 `9,000 s` 上限。

---

## 8. 复现入口

以下**每一段独立命令块（尤其是含 `cd` 的命令块）均假定从工作区根目录启动**。凡需 `python-flint` 或 `pyscf` 的脚本（如 `Stage 5 同心壳` 与 `Stage 5 量子化学扫描`），请将环境变量 `PY` 指向已安装 `python-flint` 与 `pyscf` 的 Python 3.12 解释器（例如 `export PY=/path/to/python3.12`；默认回退为 `python3`）。

### 8.1 最新认证、连续分析桥与可行性门的复验

1. **非极化阈值 `0.867` 破线证书全量复验（$C \le 1.0922910772331839$，$F_x \le 1.173842951963$）**——单命令完成编译、3/3 负测试、两种连续覆盖、四组 192-bit `Arb` 审计 + 一组精确有理审计、原始下界，并与 `summary.json` 逐字段比对（需 `python-flint`）：
   ```bash
   bash attempts/Conjectures/W4_PerdewSunNewTools/stage6_track_6a_break_0867/replay.sh verify
   ```
2. **14 模块连续分析桥内核审计**（拓扑序 `.olean` 产物置于 `.lake/build/lib/lean/PerdewSunSchurPSD6/`；度量记录见 `BUILD_METRICS.json`、审计日志见 `STAGE6_BRIDGE_AUDIT.log`）：
   ```bash
   CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2 \
     bash attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_stage6_bridge.sh
   ```
   `verify_stage6_bridge.sh` 是**审计脚本而非独立编译入口**：它要求 14 个模块的 `.olean` 已按拓扑序构建完成（并检查 `.olean` 相对源码及其上游依赖的新鲜度）；全新检出须先按 `BUILD_METRICS.json` 记录的 `build_queue.sh` 命令逐模块编译，再运行该脚本。
3. **内核重演可行性门记录复算**（`replay.py` 会**重新执行**整套逐档基准编译并**覆写**已入库的测量记录，而非只读回放）：
   ```bash
   bash attempts/Conjectures/W4_PerdewSunNewTools/stage6_track_6b2_lean_1100/replay.sh
   ```


1. **Lean 4.34.1 全部 34 模块 402 定理全量审计**（注：`verify_all.sh` 审计 `.lake/build/lib/lean/PerdewSunSchurPSD/*.olean` 预编译产物；全新检出须先运行 `mkdir -p .lake/build/lib/lean/PerdewSunSchurPSD` 并按拓扑顺序运行 `lake env lean -DwarningAsError=true -o .lake/build/lib/lean/PerdewSunSchurPSD/<模块>.olean attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/<模块>.lean` 编译 34 个模块，复验时建议加 `--log /tmp/stage5_full_axiom_audit.log` 避免覆盖已入库日志）：
   ```bash
   CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2 \
     taskset -c 10-17 bash attempts/Conjectures/W4_PerdewSunNewTools/lean/verify_all.sh \
     --log /tmp/stage5_full_axiom_audit.log
   ```
2. **Stage 5 破线证书全非均匀三维破线证明完整复验（$C \le 1.0924064020593627 < C_{\mathrm{PS}}$，$F_x \le 1.1739668870905156 < 1.174$）**：
   ```bash
   bash attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5a_push/replay.sh verify
   ```
3. **Stage 5 热启动与全谱原始下界、五组同心壳 `Arb`（需 `python-flint`）、高次覆盖纯 Lean 缩放与 258 态 PySCF（需 `pyscf`）复验**：
   ```bash
   bash attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5a_m1_squeeze/replay.sh verify
   ```
   ```bash
   # 从仓库根目录运行；PY 指向含 python-flint 的 Python 3.12 环境
   cd attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5b_beyond_m1
   PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 "${PY:-python3}" -B verify_arb.py
   ```
   ```bash
   # Stage 5 覆盖缩放 纯 Lean 高次覆盖缩放复现（支持 generate / offline / lean / record 四个阶段）
   bash attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100/replay.sh generate
   bash attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100/replay.sh offline
   bash attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100/replay.sh lean
   bash attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5c_lean_1100/replay.sh record
   ```
   ```bash
   # 从仓库根目录运行；PY 指向含 pyscf 的 Python 3.12 环境
   cd attempts/Conjectures/W4_PerdewSunNewTools/stage5_track_5d_pyscf_scan
   PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 "${PY:-python3}" -B selftest.py
   PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 "${PY:-python3}" -B verify_gate.py
   ```
4. **Stage 4 M1 C++17 双路径归档纪录独立复验（路径 1A `C ≤ 1.093481136424`，路径 1B `C ≤ 1.093356981798` / `F_x ≤ 1.174989 < 1.175`）**：
   ```bash
   bash attempts/Conjectures/W4_PerdewSunNewTools/stage4_track_4b1_m1_infimum/replay.sh verify
   ```
5. **Stage 4 超越 M1 机制复现与复数涡旋/多中心反例排查核验**（各命令块均从仓库根目录启动）：
   ```bash
   cd attempts/Conjectures/W4_PerdewSunNewTools/stage4_track_4b2_beyond_m1
   PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 "${PY:-python3}" -B run.py
   ```
   ```bash
   cd attempts/Conjectures/W4_PerdewSunNewTools/stage4_track_4b3_vortex_counterexample
   PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 "${PY:-python3}" -B selftest.py
   PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 "${PY:-python3}" -B verify_gate.py
   ```
6. **Stage 3 M1 C++17 归档纪录独立复验（$C \le 1.093694517702$，$F_x \le 1.175352$，自包含入库证书 `fine_12_13_trim.json`，无需未入库搜索种子 `.work/12_7_0_2_b.json`）**（从仓库根目录启动）：
   ```bash
   cd attempts/Conjectures/W4_PerdewSunNewTools/m1_cert_10938
   mkdir -p .work
   g++ -std=c++17 -O3 -frounding-math -fno-fast-math -ffp-contract=off -pthread verify_m1_mellin.cpp -o .work/verify_m1_mellin
   PYTHONDONTWRITEBYTECODE=1 python3 -B certify_m1_mellin.py \
     ../stage3_track_b2_lean_cert/fine_12_13_trim.json --verify .work/verify_m1_mellin
   ```
   （注：`stage3_track_b2_lean_cert/repair_fine.py` 记录了由未入库搜索种子 `.work/12_7_0_2_b.json` 生成候选的过程；最终入库的有限有理证书 `fine_12_13_trim.json` 完全自包含，上述命令即可独立完成全量连续域与精确有理复验。）
7. **Stage 2 M1 C++17 归档基线复验（$C \le 1.093740834191$，原版未改 `verify_m1_mellin.cpp`）**（从仓库根目录启动）：
   ```bash
   cd attempts/Conjectures/W4_PerdewSunNewTools/m1_cert_10938
   mkdir -p .work
   g++ -std=c++17 -O2 -frounding-math -fno-fast-math -ffp-contract=off -pthread verify_m1_mellin.cpp -o .work/verify_m1_mellin
   PYTHONDONTWRITEBYTECODE=1 python3 -B certify_m1_mellin.py --verify .work/verify_m1_mellin
   ```
8. **Stage 3 轨道 A 复现**：分别见 `track_a_proj_wigner/verify.py --check` 及 `stage3_track_a1_3pt_2rdm/run.sh`、`stage3_track_a2_nonlocal_palsson/run.sh`、`stage3_track_a2b_operator_spectral/run.sh`、`stage3_track_a2c_variable_contact/run.sh`、`stage3_track_a3_counterexample_scan/verify_gate.py`。
9. **配套英文论文从干净 Git 检出编译（输出 29 页 `paper/main.pdf`）**：
   - 因仓库 `.gitignore` 忽略生成的 `*.pdf` 文件，在全新 Git 检出中**必须先在 `attempts/Conjectures/W4_PerdewSunNewTools/paper/` 目录运行 `python3 -B make_figures.py` 生成全部 5 幅矢量 PDF 插图**，再用 `tectonic` 编译 `main.tex`（从仓库根目录启动）：
   ```bash
   cd attempts/Conjectures/W4_PerdewSunNewTools/paper
   PYTHONDONTWRITEBYTECODE=1 python3 -B make_figures.py
   tectonic -X compile main.tex
   ```
