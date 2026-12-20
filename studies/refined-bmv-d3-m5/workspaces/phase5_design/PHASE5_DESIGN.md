# T5 Phase 5 技术设计方案：一般阶精细 BMV 猜想的数学主攻、定向证伪与紧凑 Lean 4 形式化

> **文档状态**：技术设计修订稿（v2，已完成数学严谨性修订、形式化实现口径对齐与仓库归档校准）  
> **目标分支**：`conjecture/t5-refined-bmv`  
> **冻结基线**：`5fca0b3c86f963cc73006640c847b28dcec09696`（Phase 1–4C 已验证冻结基线）  
> **设计依据与仓内交付归属**：`Conjectures/RefinedBMV/phase5_design/literature_survey.md` 与已提交的 `Conjectures/RefinedBMV/phase5_design/probes_5b/probe_5b_results.json`（后者用于 R5 确定性生成与前置基准）。前期设计前本地探索日志（`probes_5a/`、`probes_5c_counterexample/`）属于未纳入 Git 版本库的本地试验记录；凡被采纳的精确数学证书、独立验证脚本与机器形式化证明均归档于已提交交付目录 `phase5_general_m/`、`lean_phase5_r3/` 与 `lean_phase5_r5/`。

---

## §0 目标、冻结基线与硬边界

### 0.1 核心数学命题与 Phase 5 总体目标

设矩阵维数 $d \in \mathbb{N}_+$，$A \in \mathrm{PSD}_d(\mathbb{C})$ 为半正定矩阵，$B \in \mathrm{Herm}_d(\mathbb{C})$ 为 Hermitian 矩阵（奇数阶 $m$ 须满足 $B \in \mathrm{PSD}_d(\mathbb{C})$）。归一化词迹平均记为
$$\mathcal{W}_{n,m}(A, B) := \binom{n+m}{m}^{-1} \operatorname{Re}\operatorname{Tr}\big([t^m](A + tB)^{n+m}\big) = \frac{1}{\binom{n+m-1}{m-1}} \sum_{\substack{c_1 + \cdots + c_m = n \\ c_j \ge 0}} \operatorname{Re}\operatorname{Tr}\big(B A^{c_1} B A^{c_2} \cdots B A^{c_m}\big).$$
Phase 5 围绕三族精细 Bessis–Moussa–Villani（Refined BMV）不等式推进：
1. **有限阶均匀分布词强不等式 $(E_{n,m})$**：$\mathcal{W}_{n,m}(A, B) \ge \operatorname{Tr}\big((A^{n/m} B)^m\big)$（$n, m \ge 1$）；
2. **指数下界猜想 $(L_{n,m})$**：对 $\alpha, \beta \in \mathrm{Herm}_d(\mathbb{C})$，$\mathcal{W}_{n,m}(e^\alpha, e^\beta) \ge \operatorname{Tr}\big(e^{n\alpha + m\beta}\big)$（由 Araki–Lieb–Thirring（ALT）不等式与词平均对称性恒有 $(E_{n,m}) \implies (L_{n,m}) \iff (L_{m,n})$）；
3. **连续极限不等式 $(\mathcal{C}_m)$**（取 $A = e^{H/n}$ 并令 $n \to \infty$）：对 $H \in \mathrm{Herm}_d(\mathbb{C})$ 与容许 $B$，
   $$m!\,[t^m]\operatorname{Tr}\big(e^{H+tB}\big) \ge \operatorname{Tr}\big((e^{H/m}B)^m\big).$$

在既有 Phase 1–4C 已将全维全 $n$ 三次主定理推至 Lean 4.34.1 内核验证、并将 $d=3$ 四次零间隙（R5）与全阶局部定理（R3）推进至精确解析/整数算术验证的基础上，Phase 5 采用**双轨并行、证伪伴随**的总体策略：
- **Track 5A（一般阶 $m \ge 4$ 新数学方法主攻与 Tier B 精确证书体系）**：立即固化并独立重放前期探针已达零残差的三项前沿突破（全维任意 Hermitian $B$ 四次 $n = 17 \dots 32$、全区间三谱 $(E_{6,6})$、全区间三谱 $(E_{6,5})$），并向全维全 $n$ 四次 / $(\mathcal{C}_4)$、三谱五次左尾及高谱 $(E_{5,5})/(E_{6,6})$ 边界推进；
- **Track 5A 伴随双轨证伪（常驻反例检验模块）**：坚持证明与证伪并行推进原则——当任意证明路线遭遇尖锐对偶障碍或未覆满边界时，同步触发复相位定向优化、多档精度 Arb 区间独立重放、精确有理/高斯有理见证构造与 Lean 4 内核反证检查；
- **Track 5B（Lean 4.34.1 紧凑 Tier A 形式化）**：在严格隔离于 Phase 1–4C 的新目录下，先通过 30 分钟 **Phase-0 `SpecDefeq.lean` 前置核验**，再以紧凑架构分两波推进机器形式化——第一波优先交付 **R3**（全阶 $m \ge 3$ 维数无关局部精化 BMV 定理，~17.5 min 串行编译），第二波推进 **R5**（$d = 3, m = 4$ 全 $n \ge 1$ 与 $n = \infty$ 任意 Hermitian $B$ 零间隙四次定理），并预留可选紧凑有理 SOS 拓展（Target 5B-3）。

### 0.2 冻结基线与不可变红线

1. **基线不可变性**：核验范围覆盖**提交历史、暂存区（staged index）与工作树（working tree）中的全部已提交冻结基线文件**——不仅要求 `git diff --diff-filter=MDCR 5fca0b3c86f963cc73006640c847b28dcec09696..HEAD` 严格为空，且要求 `git diff --cached --diff-filter=MDCR`、`git diff --diff-filter=MDCR` 对全部冻结基线文件均严格为空（零修改、零删除、零重命名、零覆盖任何已提交基线文件）。
2. **禁止改动清单**：
   - `Papers/`、`lean-toolchain`、`lakefile.toml`、`lake-manifest.json`；
   - `Conjectures/RefinedBMV/lean/`（含冻结 `Foundation.lean` 与 `ArakiLiebThirring.lean`）及全部 Phase 1–4C 既有代码、证书与报告；
   - `Conjectures/RefinedBMV/phase5_design/probes_5b/` 下已提交的 R5 确定性生成与前置基准脚本及输出（设计前本地探索日志 `probes_5a/` 与 `probes_5c_counterexample/` 未纳入 Git 版本库，凡采纳的精确证书、验证脚本与形式化证明均归档于下方正式交付目录）。
3. **新增目录隔离与共享模块唯一归属**：
   - Track 5A 交付目录：`Conjectures/RefinedBMV/phase5_general_m/`；
   - Track 5B 交付目录：`Conjectures/RefinedBMV/lean_phase5_r3/`（**唯一存放 6 个共享连续极限与基础模块**及 R3 专属模块）与 `Conjectures/RefinedBMV/lean_phase5_r5/`（通过 `LEAN_PATH` / lakefile 直接导入 `lean_phase5_r3/` 中的 6 个共享模块，**零副本复制**；若触发可选 Target 5B-3，置于独立目录 `Conjectures/RefinedBMV/lean_phase5_sos/`，同样零重复导入共享模块）。

### 0.3 严格证据分级与当前诚实状态

Phase 5 全程严禁混淆不同证据等级。所有结论、日志、表头与最终报告必须显式标注所属等级及审核状态：

| 证据等级 | 严格准入标准 | 当前探针基线状态 | Phase 5 目标状态 |
| :--- | :--- | :--- | :--- |
| **Tier A**（内核形式化证明） | Lean 4.34.1 通过 `./scripts/verify_axioms.sh --statement-module` 审计，依赖公理严格限于 `[propext, Classical.choice, Quot.sound]`，零 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`opaque`/`implemented_by`/`extern`/`ofReduceBool`/`ofReduceNat`/`skipKernelTC` | R3、R5 均处于 `Tier_A: false`、`full_Lean_build: not_run`、`full_Lean_axiom_audit: not_run`（仅 19 条原型引理通过三公理审计） | 第一波完成 R3 全定理 Tier A；第二波完成 R5 全定理 Tier A（受第 3.3 节构建时间准则约束） |
| **Tier B**（精确算术/解析证明） | 零求解器依赖的独立精确整数/有理数/Arb 校验（多项式/词迹恒等式残差严格等于有理数 `0`，全部 $LDL^\top$ 主元严格为正）或完整严格解析证明；Lean `not_run` | 设计前本地探索实验（未纳入 Git）产出 68 份精确有理证书候选（含全维四次 $n=17\dots 32$、三谱全区间 $(E_{6,6})/(E_{6,5})$），尚待入库独立重放；已提交的 `probes_5b/` 完成 R5 全 9 仿射行 Python 精确整数重放 `passed` | 将采纳证书固化入 `phase5_general_m/`，通过零求解器依赖验证器 `verify_phase5_general_m.py` 全量独立重放并完成技术复核 |
| **Numerical Search**（数值搜索与极值几何） | 浮点优化、SDP 数值边际、L-BFGS-B/Cayley/Nelder-Mead 采样与 120 位 Arb 候选点复核；**绝不构成对不等式的证明，非认证负边际亦不构成证伪** | 设计前本地数值反例探索（未纳入 Git）完成 22,154 次优化 / 4,778,775 次评估，0 个认证反例（41 个浮点负值与 1,110 个近零决赛点经 120 位 Arb 重放全部非负） | 在 `phase5_general_m/` 中以 WP-5A4 常驻伴随，提供极值结构洞察；若检出 Arb 严格负上界，则升级构造精确有理见证并交 Lean 4 内核证伪 |

### 0.4 硬件、内存、存储与技术核验边界

- **`.olean` 体积硬上限**：Phase 5 新增全部 `.olean` 文件总计严格 `< 200 MB`（初版设计预算为 R3 + R5 联合 `159.37 MB`，含 Phase-0/顶层薄桥接与规范模块总计 `< 161 MB`；可选 5B-3 增量 `< 30 MB` 且总计 `< 190 MB`）；
- **单次构建内存上限与实时约束**：常规内部模块目标 `< 6.0 GiB` Peak RSS，顶层薄桥接与单进程硬上限 `< 8.0 GiB`；R5 并发编译槽数按实测单槽 Peak RSS 严格分级（仅当单槽 `≤ 5.0 GiB` 时允许 4 槽并行，位于 `(5.0, 6.0] GiB` 时自动限至 3 槽，并行总内存上限 `< 24 GiB`），并以 `limit_rss.py` 配合 `systemd-run --user --scope`（设置 `MemoryMax` 且 `MemorySwapMax=0`）强约束真实物理内存；
- **磁盘空间红线**：当前 NVMe 可用空间约 `586 GiB`，全程须保持 `> 500 GiB`（预计完工并清理瞬态构建文件后可用空间仍 `> 580 GiB`）；
- **算力与环境边界**：纯本机 CPU 执行，零 GPU、零 Slurm 作业；Python 脚本统一使用 `python3 -B` 配合单线程环境变量运行，依赖口径明确分层：Track 5A 主验证器 `phase5_general_m/verify_phase5_general_m.py` 与汇总脚本 `phase5_general_m/solvers/make_findings.py` 为 **100% 纯 Python 标准库**（零第三方依赖），可选探索脚本中 `phase5_general_m/counterexample_watch/corner_watch.py` 依赖 `numpy`/`scipy`、`phase5_general_m/solvers/continuum_c4_split.py` 依赖 `mpmath`，Track 5B 模块生成脚本 `lean_phase5_r5/generate_r5.py` 依赖 `python-flint`（各可选及生成依赖均置于 `math-cert-venv`）；Lean 编译统一经 `./scripts/build_queue.sh` 调度；
- **技术核验准入标准**：Tier A 结论以 Lean 4.34.1 内核三公理审计（`[propext, Classical.choice, Quot.sound]`）与显式 `Spec` 定理签名比对为准；Tier B 结论以零求解器依赖的独立精确有理/整数算术重放为准；
- **仓库路径规范**：全部新增代码、证书、脚本、日志与文档中均使用仓库相对路径，不包含任何宿主机个人绝对路径。

---

## §1 文献调研结论与前期探索路线评估矩阵

### 1.1 文献调研核心数学工具提炼

基于 `Conjectures/RefinedBMV/phase5_design/literature_survey.md`（57 篇文献），Phase 5 的数学工具箱聚焦四类能够严格绕开前 7 轮障碍的理论支柱，同时明确排除了两项负向刚性方向（Garbe–Wei 2026 与 Damase–Khare 2026 排除算子 Loewner 序与单词正性捷径；Potapov–Skripka–Sukochev 2013 表明 $m \ge 3$ 的高阶 Koplienko 谱移函数不再一致定号）。**文献核验口径声明**：下文引用的全部 2026 年 arXiv 条目（含 Rey-Bellet 2026、Dinh–Le–Vuong 2026、Garbe–Wei 2026、Damase–Khare 2026、Shen–Guo–Liu–Zhi 2026 及 `leanprover/sos` 2026）均属**二级引用，未独立核验；无任何 WP 的阻断步骤依赖上述条目**。

1. **迹联合谱测度与二阶 Pinching 正平面测度**：
   - **Heinävaara（2025, *Invent. Math.*）** 确立了对任意 Hermitian $(A, B)$ 存在正平面 Borel 测度 $\mu_{A,B}$，且该测度在**原点之外（$\mathbb{R}^2 \setminus \{(0,0)\}$）唯一**（Prop. 3.9），可将有限阶词平均与连续极限左侧统一写为正平面矩：
     $$\mathcal{W}_{n,m}(A, B) = (n+m)(n+m+1)\int_{\mathbb{R}^2} a^n b^m\,d\mu_{A,B}(a,b), \quad m!\,[t^m]\operatorname{Tr}(e^{H+tB}) = \int_{\mathbb{R}^2}\big(a^2+2(m+1)a+m(m+1)\big)e^a b^m\,d\mu_{H,B}(a,b).$$
   - **Rey-Bellet（2026，二级引用、未独立核验）** 用 Curry–Schoenberg B-样条显式刻画其连续密度；**Dinh–Le–Vuong（2026，二级引用、未独立核验）** 构造了谱 pinching 二阶缺陷的紧支撑正平面测度 $\zeta_{A,B}$（总质量 $\frac{1}{2}\|B - \mathcal{E}_A(B)\|_2^2$），给出 $\mathcal{W}_{n,m}(A,B) = \operatorname{Tr}(A^n \mathcal{E}_A(B)^m) + m(m-1)\int a^n b^{m-2}\,d\zeta_{A,B}$；**Sutter–Berta–Tomamichel（2017）** 提供多矩阵复插值解析框架。
2. **连续四次对顶点双曲积分分裂与无界秩 Schur 乘子核**：
   - 对 Hermite–Genocchi 单纯形积分 $6[h_0,h_1,h_2,h_3]\exp$ 作对顶点配对变换 $s = u_0 + u_2 \in [0,1]$，得到精确恒等式：
     $$6[h_0,h_1,h_2,h_3]\exp = 6\int_0^1 s(1-s)\,e^{\frac{s}{2}(h_0+h_2)+\frac{1-s}{2}(h_1+h_3)}\frac{\sinh\!\big(\frac{s}{2}(h_0-h_2)\big)}{\frac{s}{2}(h_0-h_2)}\frac{\sinh\!\big(\frac{1-s}{2}(h_1-h_3)\big)}{\frac{1-s}{2}(h_1-h_3)}\,ds.$$
   - $s = 1/2$ 处指数因子恰好恢复目标 $e^{(h_0+h_1+h_2+h_3)/4}$，而因子 $\frac{\sinh(c\Delta)}{c\Delta}$ 正是无穷可分正定核 $\frac{c\Delta}{\sinh(c\Delta)}$（**Bhatia–Kosaki 2007**、**Kosaki 2008/2011/2022**）的倒数。在统一 Fourier 变换约定 $\widehat{f}(\xi) = \int_{-\infty}^{\infty} e^{i\xi x} f(x)\,dx$ 下，$1/\cosh x$ 的 Fourier 变换为 $\pi / \cosh(\pi\xi/2) > 0$，$x/\sinh x$ 的 Fourier 变换为 $\pi^2 / (2\cosh^2(\pi\xi/2)) > 0$（由 Bochner 定理，严格正 Fourier 密度仅保证正定性，**单凭严格正 Fourier 密度不足以蕴含无穷可分性**；$1/\cosh x$ 与 $x/\sinh x$ 的无穷可分性系由 Bhatia–Kosaki 与 Kosaki 通过条件正定性 / Lévy–Khintchine 表示另行证得。此外，关于移位广义余弦核 $1/(\cosh(at)(\cosh t + \beta))$：精确正定边界 $\beta \in (-1, 1]$ 与 $\beta > 1$ 失正定适用于 **$0 \le a < 1/2$**；当 $a \ge 1/2$ 时［例如 $a = 1/2$ 且 $\beta > 1$，严格对齐 Kosaki 定理 15］，乘积 $1/(\cosh(at)(\cosh t + \beta))$ 仍可保持正定，详见 `literature_survey.md` §1.2）。这从根源上解释了第 6 轮原始半路径核具有无界多负特征值的现象，并指明须以无界秩正定核（Kosaki 双曲核 $\frac{1}{\cosh(\alpha\Delta)}$、$\frac{\alpha\Delta}{\sinh(\alpha\Delta)}$ 或经逐一证明正性的成对 Cauchy–Stieltjes Laplace 核）作为分母乘子。
3. **超越 $S^j$ 的有理与迹多项式 Positivstellensatz**：
   - **Burgdorf–Klep–Povh（2016）** 与 **Collins–Dykema–Torres-Ayala（2010）** 划定了无分母循环 SOHS 的失效边界（其中 $(p,k)=(12,6)$ 对应归属在对外发表或论文引用前须核对原始文献精确主定理编号）；**Klep–Magron–Volčič（2022）** 的迹多项式二次模层次与 **Klep–Scheiderer–Volčič（2022）** 的有理迹 Positivstellensatz 提供了绕开第 7 轮 $S^j$（$j \le 3$）障碍的严格代数路径。
4. **紧凑反射型 Lean 4 形式化范式**：
   - 借鉴 **`leanprover/sos`（2026，二级引用、未独立核验）** 的无平方根有理 $LDL^\top$ 冻结模式、**Shen–Guo–Liu–Zhi（2026，二级引用、未独立核验）** 的可计算稀疏多项式反射与 **Magron–Safey El Din（2018）** 的精确有理投影，遵循“单一可验证内核 + 扁平打包数据载荷”原则，彻底避免 Phase 4A 式的万文件 `.olean` 膨胀。

### 1.2 前期三路探针完整 GO / PARTIAL / NO-GO 裁决矩阵

前期设计前探索累计完成了：**Track 5A 本地探索**（日志 `probes_5a/` 未纳入 Git，采纳证书迁入 `phase5_general_m/`）547 次 Clarabel 求解（491 `Solved` / 38 `AlmostSolved` / 16 `SolverError` / 2 `NumericalError`）、1,152 次 L-BFGS-B 优化（685 收敛）、68 份精确有理证书；**Track 5B 前置基准**（已提交于 `phase5_design/probes_5b/`）49 项 Mathlib/RefinedBMV API 核验、19 条三公理原型引理审计与 R5 全 9 行精确整数重放；**Track 5C 本地反例探索**（日志 `probes_5c_counterexample/` 未纳入 Git，常驻模块归档于 `phase5_general_m/`）22,154 次多算法优化 / 4,778,775 次评估（4 个目标群、34 个体制）、41 个浮点负值（最小仅 $-1.865\times 10^{-16}$，无任何低于 $-10^{-14}$ 者）与 1,110 个近零决赛点的 120 位 Arb 独立重放（全部非负，0 个认证反例）。

综合裁决矩阵如下：

| 探针路线 / 编号 | 所属轨道 | 裁决结论 | 核心量化证据与精确域 | Phase 5 行动定位 |
| :--- | :--- | :--- | :--- | :--- |
| **`1C_all_dimensions`**（全维任意 Hermitian $B$ 四次 $n=17\dots 32$） | Track 5A | **GO** | 16 份精确有理 $LDL^\top$ 证书，**3,016 正主元**、清分母前 **54,072 个目标单项式**、`max_residual = 0`（奇数无分母，偶数在原谱变量 $a=(x^4,y^4,z^4,w^4)$ 上含 Laplace 分母 $4/(x^4+y^4+z^4+w^4)$） | **WP-5A1 立即固化与独立重放**，并作为 WP-5A2 向全 $n$/$(\mathcal{C}_4)$ 推进的起点 |
| **`2_E66` 区间法**（全区间三谱 $(E_{6,6})$） | Track 5A | **GO** | 覆满 $\rho \in [0, 1]$ 含左右双尾，任意重数、任意 Hermitian $B$；10 份精确有理 Gram 证书（L 侧 5 块 854 主元 + R 侧 5 块 938 主元 = 1,792 主元，**36,450 次标号词求值**，`max_residual = 0`） | **WP-5A1 立即固化与独立重放**；评估作为可选 Target 5B-3 紧凑形式化 |
| **`3_three_levels` $n=6$**（全区间三谱 $(E_{6,5})$） | Track 5A | **GO** | 覆满 $\rho \in [0, 1]$，任意重数、$B \succeq 0$；12 份精确有理 Gram 证书（左尾乘 $(s^2+t)$ Pólya 因子 7 块 618 主元 + 右侧 5 块 441 主元 = 1,059 主元，15,309 次求值，`max_residual = 0`） | **WP-5A1 立即固化与独立重放** |
| **`3_three_levels` $n=7, 8$ 右区间**（三谱 $(E_{7,5}), (E_{8,5})$） | Track 5A | **GO（右区）/ PARTIAL（左尾）** | $(E_{7,5})$ 覆满 $\rho \in [1/8, 1]$（6 块 601 主元、8,019 求值，`residual = 0`）；$(E_{8,5})$ 覆满 $\rho \in [1/4, 1]$（7 块 785 主元、10,206 求值，`residual = 0`）；左尾 $\rho < 1/8$ 与 $\rho < 1/4$ 未闭合 | 右区间纳入 WP-5A1 归档；左尾与全 $n$ 五次由 **WP-5A3** 主攻 |
| **`2_E66` / `3_E55` / `2_schur` 固定多谱网格** | Track 5A | **GO（固定谱）/ PARTIAL（一般谱）** | 17 份精确有理网格证书（$(E_{5,5})$ 4 组五谱、$(E_{6,6})$ 9 组三/四/五谱、缩放 Cauchy 核 `scale = 8 max(A)` 4 组网格，均 `residual = 0`）；无限制单形未决 | 指导 **WP-5A3** 嵌套碰撞参数化与经证正性的可分边和/缩放 Laplace 分母探索 |
| **`1A_endpoint_gram`**（固定端点 $(i,k)$ 向量 Gram 锥） | Track 5A | **PARTIAL（有前景）** | 共计 **72 个样本**（含 **54 个有限阶样本 + 18 个连续 $(\mathcal{C}_4)$ 样本**）100% `Solved`（`min_eig >= 0.00628` 有限 / `>= 0.01153` 连续、`max_rel <= 2.75e-13`），尚无解析有理闭式 | 与对顶点双曲核联合用于 **WP-5A2** 攻关 $(\mathcal{C}_4)$ |
| **`1C_rank`**（低秩极值与谱碰撞诊断） | Track 5A | **PARTIAL** | 1,152 次 L-BFGS-B（685 收敛），显式构造三簇退化秩 2 碰撞机制使 $D(B)/D(|B|) \to 0$（最小 `1.16e-9`），无一般维数约化定理 | 解释尾部奇点几何，不再寻求“朴素高维归约至 $d=3$” |
| **Track 5B R3 形式化蓝图** | Track 5B | **GO（第一波，先过 Phase-0）** | 49 项 API 核验、19 条原型引理三公理通过；17 核心模块（含 6 共享）、10,423 行、**60.58 MB** `.olean`、**4.9 GiB** Peak RSS、~17.5 min 串行 | **Target 5B-1 优先第一波交付 Tier A** |
| **Track 5B R5 紧凑形式化蓝图** | Track 5B | **GO（有条件，第二波）** | 消除全部 568 个固定低阶行（`M = n - 1` 无序仿射 Newton 湮灭 + 3 供体平方），9 仿射行全 27,784,829 个正整数系数重放 0 负元；59 个 R5 专属核心模块（复用 R3 的 6 个共享模块，合 65 模块）、新增 98.79 MB `.olean`、5.5 GiB RSS；**风险**：`fast_clean_build: not_established`（串行估测 ~23.5 h，且 4 瓦片分文件带来 8,729,655 次冗余前缀扫描） | **Target 5B-2 第二波交付**，须先执行多点微基准并比较按行连续扫描与 4 路切分 |
| **Track 5C 定向证伪探针** | Track 5C | **GO（常驻伴随）** | 22,154 启动 / 4,778,775 评估，覆盖 4 目标群 34 体制（注：设计前本地探索日志中 `n=0` 表示连续极限 $(\mathcal{C}_m)$，原始探索日志未纳入 Git）；41 浮点负值经 120 位 Arb 确认为 28 正 + 13 标量零；1,110 决赛点全严格正；认证反例 = `0` | 升级为 `phase5_general_m/` 中的 **WP-5A4 常驻双轨证伪模块** |
| **`1A_pair_gauge`**（$P, Q, P+Q$ 展平张量模迹零规范） | Track 5A | **NO-GO（精确障碍）** | 180 案例（72 完整 + 108 预解），极小极大相对误差严格 $= 1$；$W_{iiii}=0$ 强制 $(i,i)$ 行为零，无法支撑唯一单项式 $B_{ii}^2|B_{ij}|^2$ 的 $W_{iiij}>0$；任何保原轨道的 PSD Schur 乘积同受此限 | **永久关闭**，严禁 Phase 5 投入算力 |
| **`1B_trace_squares`**（标量两点迹平方线性组合） | Track 5A | **NO-GO（精确障碍）** | 60 对反例构造：$\operatorname{Tr}(f(A)Bg(A)B)$ 仅依赖 $|B_{ij}|^2$，翻转单边相位使 $D$ 变化 $16W > 0$（最小差 `0.030545`）而特征误差精确为 `0.0`；连带符号测度亦不可表示 | **永久关闭**，严禁 Phase 5 投入算力 |
| **第 7 轮命题 12 障碍**（$(E_{6,6})$ $S^j$ 分母半路径锥） | 既有基线 | **NO-GO（精确障碍）** | 对 $F = h_6 - 462\prod x_i$ 与分母 $S^j$（$j \le 3$），存在精确整数分离泛函配对值 **$-5\,551\,938$** | **永久关闭** $S^j$（$j\le 3$）半路径锥；仅在经证正性的非 $S^j$ 分母或全循环/迹多项式空间探索 |
| **六次对顶点和分母倒数核**（$(x_0+x_3)(x_1+x_4)(x_2+x_5)$ / $K(p,q)=\frac{1}{(p_1+q_2)(p_2+q_1)}$） | 理论复核新增 | **NO-GO（精确障碍，取代 `literature_survey.md:202`）** | 在路径 $(1,2)$ 与 $(2,1)$ 上，$K(p,q)=\frac{1}{(p_1+q_2)(p_2+q_1)}$ 生成 $2\times 2$ 矩阵 $\begin{pmatrix} 1/9 & 1/8 \\ 1/8 & 1/9 \end{pmatrix}$，其最小特征值 **$\lambda_{\min} = -1/72 < 0$**，非普适半正定 Schur 乘子；且在第 7 轮精确整数矩表上与目标清分母多项式配对值 **$\Lambda(FD) = -529\,675\,642 < 0$** | **永久关闭** $(x_0+x_3)(x_1+x_4)(x_2+x_5)$ 路线；仅保留逐一证明正性的可分边和分母与缩放 Laplace 核 $2/(u_p+u_q)$ |

### 1.3 Track 5C 与 Track 5A 的深层数学协同机理

设计前本地反例探索（`probes_5c_counterexample/`，未纳入 Git；后续常驻检验脚本与产物归档于 `phase5_general_m/`）不仅在 478 万次评估中实现了“零认证反例”的压力测试，更通过对全部 34 个体制极值候选点的谱-秩结构解剖，为 Track 5A 的两项核心突破提供了直接的几何解释：

1. **顶部谱行范数坍缩与近秩一极值现象**：
   - 在自由谱（`cycle_gap` `all`）的 34 个体制中，**33/34 组的极值点满足顶部特征空间投影行范数 $\|P_{\max} B\|_F < 10^{-3}$**（中位数仅 $2.51 \times 10^{-5}$；在 `norm_gap` 下更是 **34/34 组**低于 $10^{-3}$，中位数 $1.01 \times 10^{-7}$），同时 $B$ 的**中位稳定秩（$\|B\|_F^2 / \|B\|_{\mathrm{op}}^2$）低至 `1.00013`**（`1.0001287`），且 33/34 组经生成森林重相位后近实；
   - 相反，一旦固定 $A$ 的谱（`fixed_spectra`，排除特征值极端分离与碰撞），34 组中 **0/34 组**满足 $\|P_{\max} B\|_F < 10^{-3}$（中位数跃升至 `0.4097`），中位稳定秩回升至 `2.796`。
2. **为何直接解释 Track 5A 的两项突破**：
   - **解锁全维四次 $n = 17 \dots 32$ 的机理**：当 $A$ 的最大特征值（主导锚点）趋于无穷占优时，极值输入自动压低 $P_{\max} B$ 使主导锚点上的低阶差分贡献坍缩。此前无约束多项式 SDP 在 $n \ge 19$ 时因这一退化方向而出现大量近零特征值与严重数值病态；Track 5A 在 `high_degree.reduce_basis` 中对 $(x, z, y)$ 单项式基显式施加**主导锚点几何级数递推约束** $c[d-j-k, j, k] = c[d-j-k+1, j, k-1]$（对含分母块施加直接零约束）。需要说明的是，该约束属于有效的**充分搜索空间限制**（其必要性与极值因果等价尚未证明），但在实践中精确切除了退化零空间，使 $n = 19 \dots 32$ 仅在 `recovery.py:34` 执行**单次初始仿射投影**后即直接满足精度与正定要求，无需任何后续交替投影迭代（`projection_steps = 0` 表示主循环迭代次数为 0，而非未执行初始投影），从而全部完成严格正定有理恢复。
   - **解锁全区间三谱 $(E_{6,6})$ 与 $(E_{6,5})$ 的机理**：Track 5A 的 `1C_rank` 证明，当两个特征值碰撞（$A_0 = A_1 \ne A_2$）且 $B = uu^* + \varepsilon vv^*$ 时，分子为 $O(\varepsilon^4)$ 而分母为 $O(\varepsilon^2)$，使相对间隙在秩 2 边界趋于 $0$。这正是此前三谱 $(E_{6,6})$ 在左右尾部 $(0, 1/16)$ 与 $(15/16, 1)$ 难以被普通谱网格覆盖的根本原因。Track 5A 采用**谱碰撞投影路径基**（坍缩路径指示子 + 标签-1 差分基，配短路径 $w$ 幂权与有理变量替换 $t = w^2 / (L(1+w^2))$），在碰撞奇点 $t \to 0^+$ 处逐阶匹配渐近零阶，从而一次性覆满整个 $\rho \in [0, 1]$ 区间。

---

## §2 Track 5A 实施方案（一般阶 $m \ge 4$ 新数学方法主攻与 Tier B 精确证书体系）

### 2.1 目录组织与独立验证架构

Track 5A 全部正式代码、精确证书载荷与验证脚本置于独立目录 `Conjectures/RefinedBMV/phase5_general_m/`：

```text
Conjectures/RefinedBMV/phase5_general_m/
├── verify_phase5_general_m.py      # 独立、零求解器依赖的 100% 纯 Python 标准库精确有理主验证器
├── certs/
│   ├── quartic_all_dim/            # WP-5A1(a): 全维四次 n=17..32 精确有理证书及索引清单
│   ├── three_level_e66/            # WP-5A1(b): 全区间三谱 (E_{6,6}) 10 块精确证书
│   ├── three_level_e65/            # WP-5A1(c): 全区间三谱 (E_{6,5}) 12 块精确证书
│   └── extensions/                 # WP-5A1/5A3: (E_{7,5})/(E_{8,5}) 及新增证书
├── solvers/                        # WP-5A2/5A3 构造与搜索脚本（与验证器物理隔离）
├── counterexample_watch/           # WP-5A4 常驻双轨证伪驱动、Arb 重放与见证导出
└── FINDINGS_PHASE5A.json           # 结构化机器可读汇总（含全部精确检验统计与等级标注）
```

**独立验证器铁律（`verify_phase5_general_m.py`）**：
- 严禁导入 `cvxpy`、`clarabel` 或任何生成器内部代码；`verify_phase5_general_m.py` 与汇总脚本 `solvers/make_findings.py` 均为 **100% 纯 Python 标准库**实现（仅依赖 `fractions.Fraction`、`json`、`math`、`decimal` 等标准库模块，零第三方依赖）；可选探索脚本按功能与主验证器物理隔离，其中 `counterexample_watch/corner_watch.py` 依赖 `numpy`/`scipy`，`solvers/continuum_c4_split.py` 依赖 `mpmath`；
- 所有输入证书必须自包含变换矩阵与精确有理 Gram/下三角载荷；验证器从原始定义（$h_n$、$e_r$、标签闭合词迹）独立重建目标多项式或词求值，核验：（1）所有 $LDL^\top$ 主元在 $\mathbb{Q}$ 上严格大于 $0$；（2）对每一块基变换矩阵 `transform`（如 `reduce_basis` 输出）显式断言其**行满秩**（方阵情形断言行列式非零），确保从约化基到原单项式基的同余变换 $T^\top M T$ 无退化丢维与隐蔽约束遗漏；（3）恒等式左右两端差值在 $\mathbb{Q}$ 上**精确等于 `0`**；（4）所有域延拓步骤（严格正谱到零特征值的连续性延拓、ALT 桥接参数、Pólya 正乘子非负性）均有显式逻辑断言覆盖。

### 2.2 工作包详述与停机回退准则

#### WP-5A1（立即固化与独立重放，优先度最高）

将探针阶段已达到 `residual = 0` 的三项核心突破（及 $(E_{7,5})/(E_{8,5})$ 右区间与 17 份固定谱网格参考证书）整理为规范、自包含、零个人路径的 Tier B 精确证书包，并执行全量独立重放：

1. **子项 5A1(a)：全维任意 Hermitian $B$ 四次 $(E_{n,4})$（$n = 17 \dots 32$）**
   - **精确数学机制（原谱变量与四次根变量严格分离，承接已提交基线 `general_m_frontier_r6/quartic.py:18-32` 并由 `phase5_general_m/verify_phase5_general_m.py` 独立重放；设计前本地探索脚本 `probes_5a/` 未纳入版本库）**：
     - 记 $n = 4q + r$（$r \in \{0, 1, 2, 3\}$），**严格区分原始谱变量** $a = (a_0, a_1, a_2, a_3) = (x^4, y^4, z^4, w^4)$ 与**四次根变量** $(x, y, z, w)$（先在严格正谱 $x, y, z, w > 0$ 即 $A \succ 0$ 上证明）。
     - **多项式主块与清分母系数**：全部约化 Gram 核块均构造在原始谱变量 $a$ 上，经行满秩整数变换 `transform` 形成端点对 $(a_0, a_2)$ 对称核 $K(a_0, a_1, a_2, a_3)$，令旋转和 $z(a) := K(a_0, a_1, a_2, a_3) + K(a_1, a_2, a_3, a_0)$。定义清分母因子 $\mathrm{den}(a) := 1$（奇数 $n$，`total = 0`）或 $\mathrm{den}(a) := \frac{a_0 + a_1 + a_2 + a_3}{4} = \frac{x^4 + y^4 + z^4 + w^4}{4}$（偶数 $n$，`total = 1`）。
     - **根式桥中间比较项与显式平方分解**：令中间比较项为 $\mathrm{Mid}_n(a) := (xyzw)^{4q} e_r(a) / \binom{4}{r}$（$r \in \{0, 1, 3\}$），以及 $r = 2$ 时替换为 $\mathrm{Mid}_n(a) := (xyzw)^{4q} (x^4 z^4 + y^4 w^4) / 2$。桥接系数精确为 **$2\binom{n+3}{3}$**：记
       $$\mathrm{RadicalBridge}_n(x, y, z, w) := 2\binom{n+3}{3}\Big(\mathrm{Mid}_n(x^4, y^4, z^4, w^4) - (xyzw)^n\Big).$$
       当 $r = 0$ 时 $\mathrm{RadicalBridge}_n \equiv 0$；当 $r \in \{1, 3\}$（3 块）与 $r = 2$（2 块）时，`general_m_frontier_r6/quartic.py:18-32` 将 $\mathrm{RadicalBridge}_n(x, y, z, w)$ 显式展开为四次根变量上带正有理权重 $\binom{n+3}{3}/2$ 的对顶点旋转平方和。
     - **清分母多项式恒等式**：令 $\mathrm{stretch}(f, 4)(x, y, z, w) := f(x^4, y^4, z^4, w^4)$。当 `local = 0` 时，证书在四次根变量 $(x, y, z, w)$ 上满足零残差清分母恒等式：
       $$z(x^4, y^4, z^4, w^4) + \mathrm{den}(x^4, y^4, z^4, w^4)\cdot \mathrm{RadicalBridge}_n(x, y, z, w) = \mathrm{den}(x^4, y^4, z^4, w^4)\cdot 2\Big(h_n(x^4, y^4, z^4, w^4) - \binom{n+3}{3}(xyzw)^n\Big).$$
     - **固定端点 Laplace 分解与零特征值连续延拓**：在严格正谱 $x, y, z, w > 0$（$A \succ 0$）上，将上式两边同除以 $\mathrm{den}(x^4, y^4, z^4, w^4) > 0$。偶数 $n$ 时分母倒数为 $\frac{4}{x^4 + y^4 + z^4 + w^4} = 4\int_0^\infty e^{-t(x^4 + z^4)} e^{-t(y^4 + w^4)}\,dt$，在固定对顶点 $(x, z)$（及旋转后的 $(y, w)$）处自然可分为对 $(x, z)$ 与 $(y, w)$ 的正定乘积积分，故全部 Gram 块与根式桥对所有四元闭路加权求和严格 $\ge 0$，证得 $A \succ 0$ 情形；随后利用有限维迹泛函 $A \mapsto \mathcal{W}_{n,4}(A, B)$ 与 $A \mapsto \operatorname{Tr}((A^{n/4} B)^4)$ 在 $A \succeq 0$ 上的连续性，令 $A_\varepsilon = A + \varepsilon I$（$\varepsilon \to 0^+$）即严格延拓至含零特征值的全部半正定 $A \succeq 0$。
   - **数学推论边界**：结合 Phase 4C 既有 $1 \le n \le 16$ 结论，将全维任意 Hermitian $B$ 四次 $(E_{n,4})$ 的无条件前沿翻倍至 **$1 \le n \le 32$**；进而对半正定输入 $A, B \succeq 0$，由词平均对称性与 ALT（令 $r = n/4 \ge 1$，有 $\operatorname{Tr}((B^{1/r} A)^n) \le \operatorname{Tr}((A^r B)^4) \le \mathcal{W}_{n,4}(A, B) = \mathcal{W}_{4,n}(B, A)$）立即推得全维 **$(E_{4,n})$（$4 \le n \le 32$）** 及 **$(L_{n,4}), (L_{4,n})$（$1 \le n \le 32$）**。
   - **独立验证验收指标**：16 阶证书共 **3,016 个严格正有理主元**、清分母前覆盖 **54,072 个目标单项式**、`residual == 0`，且每一阶的全部基变换矩阵 `transform` 均通过行满秩断言。特别针对探针中 Clarabel 报 `NumericalError`（$n=32$）与 `AlmostSolved`（$n=17, 24, 28, 30$）的 5 阶，独立验证器完全忽略求解器日志，直接从原始定义核验清分母有理恒等式、`transform` 行满秩与 $LDL^\top$ 主元正性。

2. **子项 5A1(b)：全区间三谱 $(E_{6,6})$（$\rho \in [0, 1]$，任意重数，任意 Hermitian $B$）**
   - **精确数学机制**：设 $A$ 至多 3 个互异特征值 $a < b < c$（退化情形由连续性或二元谱定理涵盖），归一化为 $s = a/(c-a) \ge 0$、$\rho = (b-a)/(c-a) \in [0, 1]$。左半侧 $\rho \in [0, 1/2]$ 令 $g = (0, t, 1), t = \rho$；右半侧 $\rho \in [1/2, 1]$ 反标号令 $g = (1, 1-t, 0), t = 1-\rho$；再作有理覆盖映射 $t = w^2 / (2(1+w^2))$（$w \in \mathbb{R}$ 严格覆满 $[0, 1/2)$，端点 $t = 0, 1/2$ 由连续性闭合）。将六次缺陷按 $s^{6-k}$（$k = 2 \dots 6$，$k=0,1$ 恒零）展开为 5 个移位系数块，每块以长度 3 谱投影路径 $P_a B P_i B P_j B P_c$ 的坍缩指示子与标签-1 差分基构造 Hilbert–Schmidt 平方和（旋转求和等于 $6$ 倍目标，完全不依赖投影算子秩/特征值重数）。
   - **独立验证验收指标**：10 份精确有理 Gram 证书（L 侧 5 块 854 正主元 + R 侧 5 块 938 正主元 = **1,792 正主元**），清乘 $(1+w^2)^k$ 后两端均为关于 $w$ 的次数 $\le 2k$ 偶多项式，在插值节点 $w = 0, \dots, k$ 上对全部标号词完成 **36,450 次精确有理求值**（每侧 18,225 次），全部满足 `residual == 0`，完整补齐了此前中带 $[1/16, 15/16]$ 以外的左右双尾（包含单点求解器失败的 $(0, 1, 1024)$）。

3. **子项 5A1(c)：全区间三谱 $(E_{6,5})$（$\rho \in [0, 1]$，任意重数，$B \succeq 0$）**
   - **精确数学机制**：在相同三谱平移坐标 $s + g$ 下，利用 $n = 6 = 5\cdot 1 + 1$，先将左侧目标与中间比较项 $(\prod_{j=1}^5 a_j) \cdot e_1(a)/5$ 做差；在矩阵层面设 $C = A^{1/2} B A^{1/2} \succeq 0$，由正单部合成恒等式识别比较项恰等于 $\mathcal{W}_{4,1}(C, C^{1/2} A C^{1/2})$，再经由 ALT 指数 $5/1$ 精确过渡至 $\operatorname{Tr}((A^{1/5}C)^5) = \operatorname{Tr}((A^{6/5}B)^5)$。右侧 $[1/2, 1]$ 直接得 5 块精确 Gram 证书（441 正主元，6,075 次求值）；左侧 $[0, 1/2]$ 为消去边界负系数，引入严格正的 **Pólya 乘子 $(s^2 + t)$**（展开为 $W_j + t W_{j-2}$，$j = 2 \dots 8$，其中 $j=7,8$ 提取公因子 $t$，$s=t=0$ 取连续极限），以中心插入 $B \succeq 0$ 的 3 步路径平方和得 7 块精确 Gram 证书（618 正主元，9,234 次求值）。
   - **独立验证验收指标**：12 份精确有理证书合计 **1,059 正主元**、**15,309 次精确有理求值**，`residual == 0`；同步将 $(E_{7,5})$ 右区间 $\rho \in [1/8, 1]$（6 块 601 主元）与 $(E_{8,5})$ 右区间 $\rho \in [1/4, 1]$（7 块 785 主元）及 17 份固定多谱网格证书纳入同一验证器归档核验。

- **停机/回退规则**：WP-5A1 为确定性固化任务，必须在 Track 5A 首日优先完成；若独立验证器检出任何一份探针证书存在非零残差、隐藏分母奇点或变换矩阵定义不一致，立即暂停依赖该证书的一切下游声明并修正对应桥接定义。

#### WP-5A2（主攻全维四次全 $n$ 与连续极限 $(\mathcal{C}_4)$）

- **核心数学思路**：将两条已在探针/文献中展示强可行性的路线合流，冲击全维任意 Hermitian $B$ 的**一致全 $n$ 四次定理**与**连续极限 $(\mathcal{C}_4)$**：
  1. **路线 A（主导锚点 Gram 家族的渐近与统一构造）**：深入分析 WP-5A1 中 $n = 17 \dots 32$ 精确有理 Gram 矩阵的块谱衰减与约束子空间维数规律，测试引入探针 `extra_e2` 恒等式 $e_2 = (x+y+z)(x+w+z) - (x^2+xz+z^2)$（其倒数几何级数自然产生秩一正定因子）是否能将所需多项式次数上界压低或实现跨 $n$ 的统一递推模板；同时探索大 $n$ 渐近尾部估计（将 $n \ge N_0$ 统一归约至带误差控制项的连续核）。
  2. **路线 B（对顶点双曲分裂 + 无界秩 Kosaki / Cauchy–Stieltjes Schur 乘子核）**：以 `1A_endpoint_gram`（对固定 $(i, k)$ 构造 $v_j = B_{ij}B_{jk}$ 的端点 Gram 锥，探针 18/18 连续样本均以显著正裕量 `min_eig >= 0.01153` 求解成功）为基础，结合 §1.1 的对顶点双曲分裂恒等式，在节点数 $k = 5, 6, 8, 12$ 的等距与指数分级对数谱（跨度至 $10^8$）上检验 Kosaki 双曲分母 $\frac{1}{\cosh(\alpha\Delta)}$、$\frac{\alpha\Delta}{\sinh(\alpha\Delta)}$ 及成对 Cauchy–Stieltjes Laplace 核的旋转平均分解，搜索与节点数 $k$ 无关的一致解析正定积分核。
- **独立验证准入标准**：
  - 若得到全维 $(\mathcal{C}_4)$ 或大 $n$ 一致解析证明，须给出完整无缺口的 Bochner / Fourier / Stieltjes 正定性证明链，并经高精度 Arb 在 100+ 极端对数谱上独立数值核验恒等式残差 $< 10^{-80}$；
  - 若推高有限阶全维前沿（例如 $n = 33 \dots 40$），每新增一阶须通过 `verify_phase5_general_m.py` 的有理 $LDL^\top$ 零残差验证。
- **停机/回退规则与精确对偶障碍认定标准**：严格执行有界探索预算（最多 2 轮方案迭代，单次 SDP 求解时限 $\le 20\,\mathrm{min}$、内存 $\le 6\,\mathrm{GiB}$）。若路线 B 在节点数增至 $k = 12$ 且谱跨度达 $10^8$ 时出现数值最小特征值转负，**数值负特征值或浮点对偶向量仅作为启动深入核查与 WP-5A4 启发式搜索的触发信号，绝不直接等同于精确锥障碍**。欲正式宣称“连续四次端点双曲锥的精确结构障碍”，必须独立验证：（i）精确有理或整数对偶矩阵全部半正定；（ii）对偶泛函严格满足全部线性等式约束（零残差）；（iii）与目标项的精确配对值严格小于 $0$。达成上述精确障碍或耗尽 2 轮预算后即停止在无界秩双曲核上继续投入算力。

#### WP-5A3（主攻五次左尾与高谱 $(E_{5,5}), (E_{6,6})$ 边界）

按投入产出比排序推进三项子攻关：

1. **子攻关 5A3-1（三谱 $(E_{7,5}), (E_{8,5})$ 左尾闭合与全 $n$ 三谱五次探索）**：
   - 将 WP-5A1(c) 在 $(E_{6,5})$ 左尾验证有效的 Pólya 乘子 $(s^2+t)$ 推广为高次/非对称 Pólya 乘子 $(s^2 + c t)^p$ 或 $(s^2 + t)(s + \alpha t)$，配合合并投影基与 ALT 低阶桥接（$r = 2, 3$ 时通过 $C = A^{q/2} B A^{q/2}$ 归约至已证的 $(E_{3,2})$ 与 $(E_{2,3})$ 再施加 ALT 指数 $5/2, 5/3$），主攻闭合 $(E_{7,5})$ 的 $\rho \in [0, 1/8)$ 与 $(E_{8,5})$ 的 $\rho \in [0, 1/4)$；
   - 同步以 `literature_survey.md` 排名 3 方案，在 $d = 3$ 实对称 M-矩阵坐标上测试供体加权 AM–GM 能否吸收第 6 轮在 $n = 6, 7$ 暴露的负 Newton 主元。需要明确两项数学边界：$C = L(w) + \operatorname{diag}(d)$（$w \ge 0, d \ge 0$）**仅覆盖非负行和（对角占优）对称 M-矩阵**，覆盖一般对称 M-矩阵须进一步引入正对角同余 $D(L(w) + \operatorname{diag}(d))D$（$D = \operatorname{diag}(u), u > 0$）；同时，$d = 3$ 矩阵结论**不能直接提升为任意重数三谱结论**（任意重数三谱涉及任意秩投影块而非标量 $3\times 3$ 矩阵元）。
2. **子攻关 5A3-2（四谱 $(E_{6,6})$ 与五谱 $(E_{5,5})$ 嵌套碰撞参数化）**：
   - 依托探针已在 4 组五谱 $(E_{5,5})$ 与 4 组四/五谱 $(E_{6,6})$ 固定网格上取得零残差精确有理证书的实证基础，将三谱标号坍缩基推广至四谱/五谱嵌套碰撞坐标（nested-collision coordinates），尝试先闭合四谱 $(E_{6,6})$ 的主要子单形区域，再向五谱 $(E_{5,5})$ 推进。
3. **子攻关 5A3-3（超越 $S^j$ 的可分边和分母与缩放 Laplace 核检验）**：
   - **已证伪路线正式移除（取代 `literature_survey.md:202`）**：精确代数复核已严格证伪六次对顶点和分母倒数核 $K(p, q) = \frac{1}{(p_1 + q_2)(p_2 + q_1)}$（对应清分母多项式 $(x_0+x_3)(x_1+x_4)(x_2+x_5)$）作为普适半正定 Schur 乘子的假设——在路径 $(1,2)$ 与 $(2,1)$ 上该核给出 $\begin{pmatrix} 1/9 & 1/8 \\ 1/8 & 1/9 \end{pmatrix}$（$\lambda_{\min} = -1/72 < 0$），且在第 7 轮精确整数矩表上测得 $\Lambda(FD) = -529\,675\,642 < 0$。该分母家族已列入 §1.2 永久 NO-GO 清单，不再投入任何算力。
   - **保留候选与严格准入约束**：仅保留**跨切分可分的边和分母**及探针 `2_schur` 已在 4 组网格验证成功的**缩放 Laplace 核 $2/(u_p + u_q)$**（`scale = 8 max(A)`），且**每一候选分母/乘子核的半正定性必须逐一独立证明**，不得凭与单因子 $(x_i+x_j)^{-1}$ 的形式类比推定正性。同时须严格遵守两项代数约束：（a）**第 7 轮 9 次矩表不能直接复用于 12 次目标**（例如乘以 6 项边和乘积 $\prod_{i=0}^5 (x_i+x_{i+1})$ 将目标次数由 6 抬升至 12，必须为 12 次目标独立构造匹配次数的对偶/矩表）；（b）**任何经 Schur 权重修饰的目标均须重新验证原旋转求和恒等式**，避免因权重破坏旋转不变性而偏离原始无权缺陷。

- **停机/回退规则**：
  - 5A3-1 中若 Pólya 乘子次数 $\le 3$ 仍无法使 $(E_{7,5})$ 或 $(E_{8,5})$ 左尾取得严格正主元，或 SDP 单块变量数超 `10,000` / 单次求解超 `30 min`，立即停机并将负边际方向交 WP-5A4 检索对应左尾反例；
  - 5A3-2 若嵌套碰撞单形维数导致 SDP 内存需求 `> 6 GiB`，降级为覆盖关键碰撞棱边/面片并明确界定开放区域；
  - 5A3-3 仅当在**次数匹配**的对偶空间中构造出满足精确有理/整数 PSD、全部线性约束零残差且配对严格为负的对偶证书时，方可正式判定该候选分母家族为精确锥障碍（NO-GO）；单纯数值负特征值仅触发复查与 WP-5A4 启发式检索。

#### WP-5A4（双轨定向证伪——常驻反例检验模块）

为贯彻证明与证伪并行推进原则，将定向反例搜索流程固化为 `phase5_general_m/counterexample_watch/` 下的 WP-5A4 常驻模块，与 WP-5A2/5A3 形成**证明受阻即刻转向定向证伪**的联动协议。首先需要显式界定记号：**在连续极限与有限阶统一扫描格式中（含设计前未纳入 Git 的本地反例探索记录），`n = 0` 表示连续极限 $(\mathcal{C}_m)$，而非有限阶 `ConjectureE d 0 m`**（后者因 $A^0 = I$ 恒为 $\mathcal{W}_{0,m}(A, B) = \operatorname{Tr}(B^m)$ 的平凡恒等式）。

- **四类严格区分的形式化证伪目标**：
  1. **有限阶半正定反例**：`¬ ConjectureE d n m`（$A \succeq 0, B \succeq 0$，$n \ge 1, m \ge 1$）；
  2. **偶数阶任意 Hermitian $B$ 扩展反例**：$A \succeq 0$、不定号 $B \in \mathrm{Herm}_d(\mathbb{C})$（偶数 $m$ 扩展形式，与冻结 `ConjectureE` 明确分栏记录，绝不混同）；
  3. **连续极限 $(\mathcal{C}_m)$ 反例**：$H \in \mathrm{Herm}_d(\mathbb{C})$ 与容许 $B$ 下 $m!\,[t^m]\operatorname{Tr}(e^{H+tB}) < \operatorname{Tr}((e^{H/m}B)^m)$（以高精度 Arb 严格负上界认证，或构造充分大有限阶 $n$ 的精确有理见证导出连续极限失效）；
  4. **指数下界反例**：`¬ ConjectureL d n m`（$\alpha, \beta \in \mathrm{Herm}_d(\mathbb{C})$）。
- **显式触发条件与去重规则**（满足任一条即触发，并按 `(target_class, d, n, m, spectral_region, trigger_source)` 键去重，防止同一体制因求解器重复报错而反复触发冗余扫描）：
  1. WP-5A2 或 WP-5A3 任一子路线得到尖锐对偶障碍向量或 SDP 最小特征值持续为负；
  2. 任一未覆满尾部边界（特别是 $(E_{7,5})$ $\rho \in (0, 1/8)$、$(E_{8,5})$ $\rho \in (0, 1/4)$、四谱/五谱嵌套碰撞角点、$(\mathcal{C}_4)$ 大维数 $d \in \{5, 6, 8\}$ 与大跨度非均匀谱、高阶偶数 $m \in \{8, 10\}$ 非实 Hermitian $B$）；
  3. 理论分析提示的新极端机制（如多簇同时碰撞、多相位挫折环 frustrated ring）。
- **搜索预算、停机规则与升级认证协议**：
  1. **预算与硬停机**：每个触发体制设置独立上限（多起点优化 $\le 500$ 次、目标函数评估 $\le 2 \times 10^5$ 次），单轮总计算预算严格封顶 **`≤ 8 CPU-hours / 轮`**；达上限且零严格负 Arb 区间即按本轮无反例记录停机；
  2. **定向优化层**：以对偶伪矩（**明确声明：对偶伪矩仅作为启发式初始种子，不保证对应可实现的矩阵对 $(A, B)$**）或未闭合区间端点为初始化，混合执行 L-BFGS-B、投影梯度、Cayley 等谱流与无导数 Nelder-Mead/Powell，同时监控 `cycle_gap`、`norm_gap` 与 `commutator` 目标（保留全部复相位非实图表与签名图表）；
  3. **Arb 严格复核与精度倍增规则**：所有双精度负值及每组前 8 个极小候选点强制送入独立实现的 Arb 精确字递推 / 块三角指数包络验证，初始精度 120 位十进制（400 bit）；**一旦任意候选的 Arb 包络区间跨零（$\text{lo} < 0 < \text{hi}$），立即按 `120 → 240 → 480 → 960` 位逐级倍增精度重算**，直至符号严格分离或确认为精确代数零点（如标量谱或对易输入）；
  4. **Tier A 证伪升级层**：一旦检出任意候选满足 **Arb 缺陷区间严格上界 $< 0$**，立即在精确有理数 $\mathbb{Q}$ 或高斯有理数 $\mathbb{Q}(i)$ 上构造保域（PSD 或 Hermitian）显式矩阵见证 $(A_0, B_0)$，导出最小自包含 Lean 4.34.1 模块验证对应上述四类目标之一的否定命题，并执行 `./scripts/verify_axioms.sh` 审计，将反例直接提升为 Tier A 级结论。

---

## §3 Track 5B 实施方案（Lean 4.34.1 紧凑 Tier A 形式化：R3 与 R5）

### 3.1 独立目录架构、Phase-0 `SpecDefeq.lean` 前置核验与窄导入内存控制策略

`probe_5b_results.json` 揭示了一项关键工程事实：冻结的 `Conjectures/RefinedBMV/lean/Foundation.lean` 顶部使用了全量 `import Mathlib`，导致单模块导入 `Interfaces.lean` 时 Peak RSS 高达 **6.57 GiB**（高于 `6.0 GiB` 常规目标）；而仅保留 21 行精准 `Mathlib.*` 导入的窄导入探针将 11 个原型模块的联合 Peak RSS 压低至 **3.32 GiB**（节省约 3.25 GiB）。

为在**绝对零修改冻结基线 `Foundation.lean`** 的前提下兼顾 `< 6.0 GiB` 常规峰值内存目标与 `./scripts/verify_axioms.sh --statement-module` 的严格 `isDefEq` 签名绑定，Track 5B 采用**唯一共享底座 + 逐字同源窄导入 + 强制 Phase-0 前置核验**架构：

1. **目录隔离与 6 个共享模块的唯一存放位置**：
   - **`Conjectures/RefinedBMV/lean_phase5_r3/`**：**唯一存放 6 个共享底座与连续极限模块**（窄导入逐字同源副本 `Phase5Foundation`、`Phase5ALT`，加上 `Interfaces`、`CompositionMoments`、`WordSeries`、`ContinuumLimit`，合计 3,853 行、`20.75 MB` `.olean`），以及 R3 专属的 **11 个证明模块**、Phase-0 核验模块 `SpecDefeq.lean`、顶层冻结导出模块 `Phase5R3Final.lean` 与规范对照模块 `Phase5R3Spec.lean`；
   - **`Conjectures/RefinedBMV/lean_phase5_r5/`**：通过 `LEAN_PATH` / lakefile 直接导入 `lean_phase5_r3/` 中的上述 6 个共享模块（**零副本复制，零重复 `.olean`**），仅存放 R5 专属的 **59 个核心内部证明与压缩重放模块**（12 个核心代数/ soundness 模块 + 9 个 `AffineSource` + 36 个 `AffineReplay`［若微基准选定按行连续扫描则缩减为 9 个连续行模块］+ `QuinticNonneg` + `QuarticTheorem`，共 `15,006` 行、`98.79 MB` `.olean`），外加顶层冻结导出模块 `Phase5R5Final.lean` 与规范对照模块 `Phase5R5Spec.lean`；
   - **可选拓展 `Conjectures/RefinedBMV/lean_phase5_sos/`**：若触发 Target 5B-3，同样零重复导入 `lean_phase5_r3/` 中的共享模块。
2. **强制 30 分钟 Phase-0 前置核验（实施 R3/R5 任何证明代码前必须先行通过）**：
   - 在独立内部命名空间（例如 `RefinedBMV.Phase5Base`）下，建立仅依赖 21 行窄 `Mathlib.*` 导入的 `Phase5Foundation.lean` 与 `Phase5ALT.lean`，其 9 项核心定义（`wordProd`, `wordSum`, `wordAvg`, `ConjectureE`, `compositions`, `kappaKernel`, `deltaKernel`, `pathWeight`, `ConjectureL`）必须在源码上与冻结 `Foundation.lean:23–123` 和 `ArakiLiebThirring.lean:14` **逐字完全一致（verbatim identical），零任何“轻量改写”**；
   - 在 `lean_phase5_r3/SpecDefeq.lean` 中**同时导入**冻结 `Foundation` / `ArakiLiebThirring` 与内部 `Phase5Foundation` / `Phase5ALT`，对上述全部 9 项定义逐条验证严格内核定义相等（`example : @RefinedBMV.Phase5Base.<decl> = @RefinedBMV.<decl> := rfl`），确保窄导入与全量 Mathlib 在 `MatrixOrder`、`ComplexOrder`、`CFC`、`Matrix.Norms.L2Operator` 等类型类实例上无任何非定义等价（non-`isDefEq`）分歧；
   - 在 `lean_phase5_r3/Interfaces.lean` 中修复 `probes_5b/Interfaces.lean:17` 的括号优先级写法为 `(max |b i| |b j|) ^ (m - 2)`，并在 Phase-0 同步重新编译审计 `energy_zero`、`strict_centered` 与 `Dm_lower`；
   - 构造一个正式的 **`Spec` 定理声明**（必须是 `theorem` 声明，绝不直接传入 `def ... : Prop`——因 `./scripts/verify_axioms.sh` 校验目标为 `.thmInfo` 且在 `withTransparency .all` 下直接对 `info.type` 与 `spec.type` 执行 `isDefEq`），完整跑通 `./scripts/verify_axioms.sh --statement-module <SpecModule> <TargetModule> <DeclName>=<SpecDecl>` 并实测共导入顶层模块的 Peak RSS（确认 `< 8.0 GiB` 硬上限）。**Phase-0 任一项未通过，严禁进入 R3/R5 正式开发**。
3. **窄导入核心 + 最薄顶层冻结导出与规范模块**：
   - 全部核心数学证明与位掩码计算模块（R3 全部 17 个核心模块与 R5 全部 **59 个专属核心内部模块**）均**仅依赖 `Std` 或经 Phase-0 核验的 21 行窄 `Mathlib.*` 导入**（绝不传递导入全量 `Mathlib`），保证所有主力构建模块 Peak RSS 严格处于 **`≤ 4.9 GiB`（R3）** 与 **`≤ 5.5 GiB`（R5）**；
   - 仅在每个目标最后一层最薄的桥接导出模块（`Phase5R3Final.lean` 与 `Phase5R5Final.lean`，代码量 `< 120` 行，不含任何大计算或重 tactic）同时导入冻结 `Foundation`、`ArakiLiebThirring` 与内部主定理，依托 Phase-0 已证的内核 `rfl` 定义相等性直接导出**逐字使用冻结 `ConjectureE` / `ConjectureL` / `wordAvg`** 的最终公开定理，并由对应规范模块（`Phase5R3Spec.lean` / `Phase5R5Spec.lean`，仿照 Phase 4A `AllNCubicMasterSpec.lean` 写出独立显式 `theorem` 签名，零 `sorry`、零 `axiom`）通过 `./scripts/verify_axioms.sh --statement-module` 完成内核审计（顶层薄模块实测 Peak RSS 预计 `6.5–6.6 GiB`，严格低于 `< 8.0 GiB` 硬上限）。

### 3.2 精确 Lean 4.34.1 定理签名

以下核心命题与定义承接 `Conjectures/RefinedBMV/phase5_design/probes_5b/probe_5b_results.json`（及 `probes_5b/Interfaces.lean`，其中第 17 行 `energy` 的幂运算已显式补全括号为 `(max |b i| |b j|) ^ (m - 2)`；正式实现时在 `lean_phase5_r3/Interfaces.lean` 中同步修正并重新审计 `energy_zero`），直接衔接冻结 `Foundation.lean` 的 `wordAvg` / `ConjectureE` / `deltaKernel` / `pathWeight` 与冻结 `ArakiLiebThirring.lean` 的 `ConjectureL`（作用域 `open Matrix NormedSpace`、`open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator`、`set_option autoImplicit false`）：

```lean
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d n m : ℕ}

-- 连续极限与有限阶统一缺陷定义
def defect (n m : ℕ) (A B : Mat d) : ℝ :=
  (wordAvg n m A B).re - (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re

def coeff (m : ℕ) (H B : Mat d) : ℝ :=
  iteratedDeriv m (fun t : ℝ => (exp (H + t • B)).trace.re) 0

def continuousDefect (m : ℕ) (H B : Mat d) : ℝ :=
  coeff m H B - (((exp ((m : ℝ)⁻¹ • H) * B) ^ m).trace).re

-- Target 5B-1 (R3) 完整接口定义
def radius (m : ℕ) : ℝ :=
  1 / (559872 * 4^(m-2) * (m : ℝ)^2 * ((m : ℝ)^2 - 1))

def shape (m : ℕ) (B : Mat d) : Prop :=
  B.IsHermitian ∧ (Even m ∨ B.PosSemidef)

def energy (m : ℕ) (K B : Mat d) (h : B.IsHermitian) : ℝ :=
  let b := h.eigenvalues
  let X := Unitary.conjStarAlgAut ℂ _ (star h.eigenvectorUnitary) K
  ∑ i, ∑ j, ‖X i j‖^2 * (b j - b i)^2 * (max |b i| |b j|) ^ (m - 2)

def centered (m : ℕ) (H K : Mat d) (c r : ℝ) : Prop :=
  K.IsHermitian ∧ ‖K‖ ≤ 1 ∧ 0 ≤ r ∧ r ≤ radius m ∧ H = c • (1 : Mat d) + r • K

def window (m : ℕ) (H : Mat d) : Prop :=
  ∃ K c r, centered m H K c r

def LocalBound (d n m : ℕ) : Prop :=
  ∀ (A B K : Mat d) (c r : ℝ), A.PosDef → ∀ h : shape m B,
    centered m ((n : ℝ) • CFC.log A) K c r →
    Real.exp c * r^2 * energy m K B h.1 / (8 * m * ((m : ℝ)+1)) ≤ defect n m A B

def LocalC (d m : ℕ) : Prop :=
  ∀ (H B K : Mat d) (c r : ℝ), H.IsHermitian → ∀ h : shape m B,
    centered m H K c r →
    Real.exp c * r^2 * energy m K B h.1 / (8 * m * ((m : ℝ)+1)) ≤ continuousDefect m H B

def LocalE (d n m : ℕ) : Prop :=
  ∀ A B : Mat d, A.PosDef → B.PosSemidef → window m ((n : ℝ) • CFC.log A) →
    (((A ^ ((n : ℝ) / m) * B) ^ m).trace).re ≤ (wordAvg n m A B).re

def LocalL (d n m : ℕ) : Prop :=
  ∀ α β : Mat d, α.IsHermitian → β.IsHermitian → window m ((n : ℝ) • α) →
    ((exp ((n : ℂ) • α + (m : ℂ) • β)).trace).re ≤
      (wordAvg n m (exp α) (exp β)).re

def TargetR3 : Prop :=
  ∀ d m : ℕ, 3 ≤ m → LocalC d m ∧
    ∀ n : ℕ, 1 ≤ n → LocalBound d n m ∧ LocalE d n m ∧ LocalL d n m

-- Target 5B-2 (R5) 完整接口定义
def E4 (n : ℕ) : Prop :=
  ∀ A B : Mat 3, A.PosSemidef → B.IsHermitian →
    (((A ^ ((n : ℝ) / 4) * B) ^ 4).trace).re ≤ (wordAvg n 4 A B).re

def C4 : Prop :=
  ∀ H B : Mat 3, H.IsHermitian → B.IsHermitian → 0 ≤ continuousDefect 4 H B

def TargetR5 : Prop :=
  C4 ∧ ∀ n : ℕ, 1 ≤ n → E4 n ∧ ConjectureE 3 n 4 ∧ ConjectureL 3 n 4
```

### 3.3 Target 5B-1：R3 全阶 $m \ge 3$ 维数无关局部精化 BMV 定理（优先第一波交付）

- **规模与工程指标**（取自 `probe_5b_results.json` 模块图）：
  - **6 个共享底座模块**（基础声明、ALT 封装、`Interfaces`、`CompositionMoments`、`WordSeries`、`ContinuumLimit`，合计 3,853 行、20.75 MB `.olean`、4.6 GiB Peak RSS、~321 s 串行）+ **11 个 R3 专属模块**（`Spectral`, `Energy`, `Quadratic`, `QuadraticTrace`, `WordSwaps`, `HilbertSchmidt`, `DyadicShells`, `FirstExit`, `MarkedTrace`, `TailBound`, `LocalTheorem`）；
  - **总计 17 个模块、约 10,423 行、60.58 MB `.olean`、4.9 GiB Peak RSS、约 1,053 s（~17.5 min）串行编译**。
- **既有探针基础**：
  - 49 项所需 Mathlib 4.34.1 与冻结 `RefinedBMV` API 已全部在本地实测通过（包括 `CFC.exp_log`, `CFC.log_exp`, `CFC.cfc_rpow`, `Matrix.IsHermitian.spectral_theorem`, `Matrix.l2_opNorm_diagonal`, `tendsto_tsum_of_dominated_convergence`, `HasFPowerSeriesOnBall.factorial_smul`, `iteratedDeriv_eq_iteratedFDeriv`, `Finset.sum_pow_eq_sum_piAntidiag` 等）；3 个冻结私有辅助引理（`exp_smul_eq_rpow`, `deltaKernel_const`, `sum_compositions_perm`）已验证无痛替代方案；
  - 7 条 R3 核心原型引理（`localE_of_bound`, `localL_of_localE`, `Dm_lower`, `energy_zero`, `strict_centered`, `ball_iff`, `spectral_window`）已通过三公理审计；
  - `local_operator.py` 数值重放覆盖 33 样本 / 660 词对，最坏相对误差 `7.75e-16`。
- **模块依赖图与待补齐的 8 个核心分析证明步骤**：

```mermaid
flowchart TD
    F["基础声明与冻结桥接 (Foundation / ALT / Interfaces)"]
    CM["CompositionMoments (合成阶乘矩与双插入恒等式)"]
    WS["WordSeries (绝对收敛迹词展开)"]
    CL["ContinuumLimit (控制收敛与 m 阶导数)"]
    SP["Spectral (算子范数与谱直径 — 原型已验)"]
    EN["Energy (零能量等价于交换 — 原型已验)"]
    QD["Quadratic (符号 Dm 端点下界 — 原型已验)"]
    QT["QuadraticTrace (二阶协方差迹到能量下界)"]
    SW["WordSwaps (反转后双标记换位子)"]
    HS["HilbertSchmidt (两 HS 因子 + 其余 L2 算子范数)"]
    DS["DyadicShells (有限二进壳层分解与加权交叠)"]
    FE["FirstExit (不相交弧段与首次逃逸代价)"]
    MT["MarkedTrace (锚点与分支求和: 192*4^(m-2)*k^5*S)"]
    TB["TailBound (k^7 优级数与收敛半径)"]
    LT["LocalTheorem (恢复 exp(c), 导出 TargetR3)"]

    F --> CM
    F --> WS
    F --> SW
    CM --> WS
    WS --> CL
    F --> CL
    F --> EN
    CM --> QT
    WS --> QT
    EN --> QT
    QD --> QT
    EN --> HS
    HS --> DS
    SP --> DS
    DS --> FE
    SW --> FE
    FE --> MT
    MT --> TB
    WS --> TB
    QT --> LT
    TB --> LT
    CL --> LT
```

- **边界、语义边界与严谨性核查清单**：
  1. **空维数与零半径**：维数 $d$ 含 $d = 0$ 空矩阵退化情形自然成立；半径 $r = 0$ 情形下 $H = c I$ 与任意 $B$ 交换，即使取非零 $K$ 两侧缺陷与下界均为 $0$；
  2. **`centered` 的一般性**：`centered m H K c r` 允许**任意容许中心 $c$ 与半径 $0 \le r \le \mathrm{radius}(m)$**（满足 $H = cI + rK, \|K\| \le 1$），严格强于固定取谱中点与半谱径的特殊形式；
  3. **奇偶分流与局部/全局区分**：严格保持 `shape m B := B.IsHermitian ∧ (Even m ∨ B.PosSemidef)`，绝不对奇数 $m$ 误证不定号 Hermitian 扩展（`odd_signed_extension = false`）。同时显式注明：**R3 的 `LocalE` 前提要求 `A.PosDef`（严格正定）且位于局部谱窗口 `window m ((n : ℝ) • CFC.log A)` 内，并不蕴含冻结全局 `ConjectureE` 或 `ConjectureL`**（与 `probe_5b_results.json` 记录 `local_implies_frozen_global_E_or_L: false` 严格一致）；
  4. **`ContinuumLimit` 显式分析交付项**：模块须在 Lean 4 内核中逐项完成：（a）**解析性与可微性**（借助 `HasFPowerSeriesOnBall` 确立 $t \mapsto \operatorname{Tr}(e^{H + tB}).\mathrm{re}$ 在 $t = 0$ 处的 `AnalyticAt` / `DifferentiableAt`，并证明连续线性实部映射 `.re` 与 `iteratedDeriv m` 可交换）；（b）**绝对收敛优级数**（在 $L^2$ 算子范数下以 $d \|B\|^m \|H\|^k / k!$ 控制全部词和与双级数）；（c）**逐项求和与极限交换**（绝对可和双级数 Fubini/Cauchy 乘积交换 + Tannery 控制收敛定理），最终无缺口导出 `coeff m H B = ∑' k, (wordAvg k m H B).re / k!` 及 $A_n = \exp(H/n) \to$ 连续缺陷的极限过渡。

### 3.4 Target 5B-2：R5 $m=4, d=3$ 全 $n \ge 1$ 及 $n=\infty$ 任意 Hermitian $B$ 零间隙四次定理（第二波交付）

#### 3.4.1 压缩突破机制与模块化架构

原始 R5（`general_m_frontier_r5/FINDINGS_R5.json`）包含 568 个固定低阶行（9,802,279 个固定混合主元）、9 个仿射行与 88 张连续极限图表，累计 40,462,313 个混合验证单元（45,689,366 条目），直接形式化不可行。Track 5B 探针实现了**三重架构压缩**：

1. **彻底消除全部 568 个固定低阶前缀行与 88 张独立连续图**：
   - 将所有 $n \ge 1$ 统一参数化为 $M = n - 1 \ge 0$，在对数间隙 $(s, t) \in [0, \infty)^2$（$x = e^s, y = e^t$）上对 9 个仿射组合行执行**无序仿射 Newton 湮灭**（`Unordered.lean` 的 `Chain` 逆向递推：$(e^{-\lambda s} F)' = e^{-\lambda s} F_{\text{next}}$，**不要求速率严格单调排序、允许速率重合**），配合 3 组精确有理供体二次型（`three_forms`：$\frac{1}{2}x^2-xy+y^2$、$\frac{15}{16}x^2-xy+\frac{2}{3}y^2$、$\frac{3}{2}x^2-xy+\frac{1}{6}y^2$）；
   - Python 完整精确整数重放已验证：`fixed_prefix_rows = 0`，全部 9 个仿射行（95,668 个源单元、193,672 个混合主元、173,435 个非零主元）展开为 **27,784,829 个正整数 $M$-系数**、5,227,053 个零系数、**0 个负系数**；
   - 连续极限 `C4` 不再重放 88 张独立连续图表，而是由已证的全体有限阶 `E4 n` 经由共享模块 `ContinuumLimit` 取 $n \to \infty$ 直接推得。
2. **源字-工作位宽解耦压缩（`compact_column` 30.11× `.olean` 缩减）**：
   - 9 个仿射行的未投影源数据总量仅 **6.63 MB**（对应 9 个 `AffineSource` 模块，总 `.olean` 约 24 MB）；
   - 通过在 Lean 4 内核内部按位解包 2-adic 源字并动态投影，单列 `.olean` 从物化投影列的 `7.45 MB` 降至 `247 KB`（压缩比 **30.11×**），彻底规避了物化全部投影列导致 `343.65 MB` `.olean` 显著超限的风险。
3. **纯三公理代数桥接已原型验证，并补全五项关键 soundness 与奇异 $A$ 延拓义务**：
   - `Schur.lean`、`Walk.lean`、`WalkBridge.lean`、`Unordered.lean` 中 12 条核心引理（含 `schur_iff`、`tri_bound`、`walk_sum`、`paths_eq_quad`、`paths_of_strict`、`frozen_of_strict`、`chain_nonneg`、`donor`、`three_forms`）已全部通过三公理审计，构成 `StrictAlgebra n → E4 n ∧ ConjectureE 3 n 4 ∧ ConjectureL 3 n 4` 的条件主干。
   - **必须由 R5 专属模块在 Lean 4 内核中补齐的五项关键证明义务**：
     1. **`BinaryEdge` 严格正性引理（弥补 `chain_nonneg` 仅给 $\ge 0$ 的缺口）**：`Unordered.chain_nonneg` 仅导出非负性（$\ge 0$），不足以证明 `edgeM W B` 严格正定（`Matrix.PosDef`）。因此 `BinaryEdge` 须额外证明严格正性链引理（链条非负且某一步在 $x = 0$ 处存在严格正主元常数项时，在 $x > 0$ 上严格为正），并直接实例化审定见证：**`W1` 在索引 `5` 处取得首个严格正主元（常数项 `276480 > 0`），二元行列式 $4 W_1 W_3 - W_2^2$ 在索引 `10` 处取得首个严格正主元（常数项 `42807066624000 > 0`）**；
     2. **`SourceIdentity` 直接绑定实际 `AffineSource` 载荷**：`SourceIdentity` 必须直接依赖 `AffineSource`（见下方依赖图 `AS --> SI`），证明代数 recipe 与 `AffineSource` 中实际打包的二进制源字逐项精确一致，杜绝验证对象与重放载荷脱节；
     3. **`RadixSoundness` / `SweepCorrectness` 位打包完备性三项证明**：在 Lean 内核中显式证明：（a）采用自适应列段位宽重编码时多项式语义严格不变；（b）任何零通道裁剪前，被丢弃的高/低位通道在代数上**恒等于零**；（c）批量打包中逐项非负性（或带偏移符号高度界）与长度上界均严格成立，彻底排除跨通道借位与进位污染；
     4. **`QuarticTheorem` 奇异 $A \succeq 0$（含零特征值 $a_i = 0$）完整收尾**：`WalkBridge.lean:56–66` 中 `StrictAlgebra n` 仅刻画严格正且互异的特征值（`∀ i, 0 < a i`, `Function.Injective a`）。`QuarticTheorem` 须显式闭合奇异 `A.PosSemidef`（$a_i = 0$）情形：在矩阵层面严格证明 $A \mapsto \mathcal{W}_{n,4}(A, B)$ 与 $A \mapsto \operatorname{Tr}((A^{n/4}B)^4)$ 在 $A \succeq 0$ 上的连续性（或核验经特征值摄动 `WalkBridge.paths_of_strict` + `hermitian_of_paths` 的连续性等价通道），对 $A_\varepsilon = A + \varepsilon I$（$\varepsilon > 0$，严格正特征值）应用 `E4 n` 后取极限 $\varepsilon \to 0^+$，确保 `E4 n` 与 `ConjectureE 3 n 4` 对含零特征值的奇异半正定矩阵无缺口成立。

R5 专属 **59 个核心内部模块**（约 15,006 专属行、**98.79 MB 专属 `.olean`**），通过直接导入 `lean_phase5_r3/` 中唯一存放的 **6 个共享模块**（零复制，合并共 65 模块、18,859 行、119.54 MB，Peak RSS 5.5 GiB），依赖图如下：

```mermaid
flowchart TD
    SH["唯一共享底座 (位于 lean_phase5_r3/, 6 模块: Phase5Foundation / Phase5ALT / Interfaces / ContinuumLimit 等)"]
    SC["Schur -> Walk -> WalkBridge (3 模块, 原型已验)"]
    UN["Unordered (无序链与三供体平方, 原型已验)"]
    PE["PoleExpansion (重数至多 3 合流差商)"]
    NT["NewtonTensor (二维混合无序链)"]
    RS["RadixSoundness (自适应位宽不变性 / 零通道恒零 / 零借位)"]
    IS["IntegerSweep (Std-only 位打包算术与批量检验)"]
    SWC["SweepCorrectness (整数递推与逐项长度/非负界蕴含混合主元非负)"]
    BE["BinaryEdge (严格正链引理: W1 索引5=276480, 行列式索引10=42807066624000)"]
    BP["BorderPolynomial (16P 展开与 12 边界系数)"]
    AS["AffineSource (9 模块: 6.63 MB 打包源载荷)"]
    SI["SourceIdentity (recipe 与实际 AffineSource 打包载荷精确绑定)"]
    AR["AffineReplay (基准36瓦片 或 微基准胜出之9连续行模块)"]
    QN["QuinticNonneg (三供体组装与 StrictAlgebra)"]
    QT["QuarticTheorem (奇异 A 连续延拓 A+eps*I -> E4 / ConjectureE / ConjectureL / C4)"]

    SH --> SC
    SH --> PE
    UN --> NT
    IS --> SWC
    RS --> SWC
    NT --> SWC
    PE --> BE
    SWC --> BE
    SC --> BP
    BE --> BP
    PE --> SI
    BP --> SI
    RS --> SI
    AS --> SI
    IS --> AS
    AS --> AR
    IS --> AR
    SI --> QN
    AR --> QN
    SWC --> QN
    UN --> QN
    BE --> QN
    QN --> QT
    SC --> QT
    SH --> QT
```

#### 3.4.2 构建耗时风险诚实评估与四级缓解计划

必须如实记录：`probe_5b_results.json` 将 R5 的快速全量构建明确标记为 **`fast_clean_build: not_established`**。按单样本列（行 `311`、`l=12`、`8,778` 次更新、`33.68 s`）向全部 `21,656,866` 次（$x$ 向 `14,289,371` + $y$ 向 `7,367,495`）扫描更新线性外推，R5 串行估测达 **`84,703 s`（~23.5 h，其中 `AffineReplay` 占 `83,094 s` / ~23.1 h）**。此外，结构开销分析进一步揭示了一项先前低估的瓶颈：**将每行拆分为 4 个独立 `.olean` 瓦片模块（共 36 模块）会导致局部 `let` 投影状态无法跨 `.olean` 共享，额外产生 `8,729,655` 次冗余前缀更新（仅此一项即带来约 `8.10 h` 的无效扫描耗时）**；同时高阶最重行（`122+3/2*032`，`139×221`，`2,368 bits`）的大整数操作数可能存在超线性退化风险。

为此，Phase 5B-2 制定严格的四级实测驱动加速与硬止损机制：

1. **多点缩放先导微基准校验（开工首要动作，不经此步不铺开全量重放模块）**：
   - 严格落实并扩展 `probe_5b_results.json` `next_measurement` 规格：先实现 `IntegerSweep`、`RadixSoundness` 核心位掩码语义，在**最重行 `122+3/2*032`（`139×221`, `2,368 bits`）的早、中、晚三个代表性列段**及**一条完整中等规模行**上执行端到端 Lean 4 内核实测（源字解码 + 动态投影 + `by decide +kernel`），专门检测位宽增大时是否存在超线性时间退化；
   - **直接对比两套重放架构**：在同一批实测样本上正面基准测试 **方案 I（按行连续扫描：9 个独立行模块并行编译，单模块内连续复用投影前缀，彻底消除跨瓦片 `8,729,655` 次冗余前缀更新，并把仿射因子乘法拆分为小整数乘法加位移）** 与 **方案 II（原有 4 路列切分 36 模块）**，按真实耗时、实测 Peak RSS 与**磁盘实际 `.olean` 字节总数**（非外推值）择优定型。
2. **三项经内核 soundness 证明支撑的计算加速杠杆**：
   - **杠杆 A（自适应列段位宽 + 仿射乘法拆分为小整数乘与位移）**：在 `RadixSoundness` 中将 $2^{\text{bits}_s} > 2 H_s$ 参数化为按列段动态收紧的局部高度界，并证明自适应位宽重编码保持多项式求值严格不变；同时将高阶仿射因子乘法拆分为小整数乘法与位移，压低 GMP 大整数乘法开销；
   - **杠杆 B（自适应分组宽度与经证恒零通道裁剪）**：实测 Lean 4 内核下 `group_width ∈ {1, 2, 4, 8}` 的真实吞吐（探针已提示 8 路分组在 Python 端反慢 `1.219×`），并在 Lean 内核中先证明高/低位零阶通道**恒等于零**后再行裁剪（覆盖全部 33,011,882 槽中的 5,227,053 个零槽，占 15.8%），同时证明批量打包逐项非负与长度界杜绝跨通道借位；
   - **杠杆 C（按行连续扫描取代跨 `.olean` 瓦片切分）**：若先导微基准确认单行连续模块在内存硬限内编译通过，直接采用 9 个按行连续扫描模块（彻底消除跨 `.olean` 瓦片的 `8,729,655` 次冗余前缀计算，约节省 `8.10 h` 串行扫描量）；仅当个别最重行单文件内存超限时，才对该单行启用最小粒度切分。
3. **真实物理内存硬约束与分级有界并行编译**：
   - 全部 R5 编译作业必须经由 **`limit_rss.py` 配合 `systemd-run --user --scope -p MemoryMax=... -p MemorySwapMax=0`** 运行，彻底杜绝以 swap 掩盖物理内存超限，并启用累计墙钟 `12 h` 硬计时停止；
   - **统一的并发槽位与内存红线（消除阈值冲突）**：
     - 仅当微基准实测单槽 Peak RSS **`≤ 5.0 GiB`** 时，方允许启用 **4 槽并发**（总物理内存 `≤ 20.0 GiB < 24 GiB`）；
     - 若单槽 Peak RSS 处于 **`(5.0, 6.0] GiB`**，自动收紧至 **3 槽并发**（总物理内存 `≤ 18.0 GiB`）；
     - 常规内部重放模块单槽目标 **`< 6.0 GiB`**（硬回退阈值 `> 6.0 GiB`），顶层全量 Mathlib 薄桥接模块（`Phase5R3Final` / `Phase5R5Final` / `SpecDefeq`）执行全仓单进程硬上限 **`< 8.0 GiB`**。
4. **独立交付与硬止损/回退准则（绝不阻塞 R3）**：
   - R3（Target 5B-1，~17.5 min）与 R5（Target 5B-2）完全解耦，R3 率先完成全部编译与三公理审计归档；
   - 若多点微基准实测表明：在应用按行连续扫描/杠杆 A–C 与合规并发槽位后，R5 累计墙钟时间预计仍 **`> 12 h`**、或单槽物理峰值内存 **`> 6.0 GiB`**、或实测总 `.olean` 超出 `< 200 MB` 红线，则立即触发预设回退：完整保留并审计 R5 全部代数桥接、无序 Newton 理论、`BinaryEdge` 严格正性、`RadixSoundness`/`SweepCorrectness` 及绑定 `AffineSource` 的 `SourceIdentity` 的 Lean Tier A 形式化，保留 9 仿射行全量精确整数重放作为 Tier B 算术认证，暂停超耗时全量内核展开并转入进一步的代数表示重构评估。

#### 3.4.3 实现阶段架构演进与模块口径说明

> **实现对齐说明**：上述 §3.4.1–§3.4.2 保留了开工前的 76 核心模块（R3 17 模块 + R5 59 模块）与初版模块命名规划。在正式实现阶段，为使全量列级内核检验在受控内存下高效并行完成，R3 正式实现为 **29 个 Lean 模块**，R5 原 59 模块规划演进并由 **1,451 个按列切分（per-column）Lean 模块架构**取代（含 **66 个手写核心与桥接模块 + 1,385 个按列生成模块**），**R3 + R5 合并正式 Lean 模块总计 1,480 个（`R3: 29 + R5: 1,451 = 1,480`）**；其中 R5 确定性生成脚本 `lean_phase5_r5/generate_r5.py` 依赖 `python-flint`，实际落地的核心模块名称为 `NewtonChain`、`Kronecker` / `Poles` / `MixedPoles`、`PackedSweep`、`Border`、`BorderSymmetry` / `Donors` / `StrictAlgebra`（对应初版规划中的 `Unordered`/`NewtonTensor`、`PoleExpansion`、`IntegerSweep`、`BorderPolynomial`、`QuinticNonneg` 等组件）。尽管按列细粒度拆分显著增加了模块文件数，但实测资源开销仍严格优于设计预算：R3 与 R5 合并 `.olean` 总体积为 **`106.18 MB ≤ 159.37 MB`**（远低于 `< 200 MB` 硬上限），单进程 Peak RSS **`≤ 7.5 GiB`**（满足 `< 8.0 GiB` 单进程硬上限）。

### 3.5 可选拓展 Target 5B-3（紧凑有理 SOS 证书的 Tier A 增量形式化）

仅在 Target 5B-1 验收通过、且主线 `.olean` 与时间预算均有明确余量时，评估将 WP-5A1 中最紧凑的精确有理 SOS 证书接入单一 `leanprover/sos` 风格反射校验器（无平方根有理 $LDL^\top$ + 扁平整数数组，零 `native_decide`）：
- **候选目标**：优先为全区间三谱 $(E_{6,6})$（10 份精确有理 Gram 矩阵，数据结构高度规整）或精选低阶全维四次 $(E_{n,4})$；
- **硬准入红线**：独立置于 `Conjectures/RefinedBMV/lean_phase5_sos/` 并零重复导入 `lean_phase5_r3/` 中的共享底座；整体增量必须严格满足新增 `.olean < 30 MB`、Phase 5 全部目录合并 `.olean < 190 MB`、单次编译 `< 15 min`、Peak RSS `< 4.0 GiB`，且不得挤占 Target 5B-1/5B-2 的主线周期。

---

## §4 磁盘、内存、时间预算与验收标准

### 4.1 综合资源预算表

| 资源维度 | R3（含唯一 6 共享模块） | R5 专属（59 核心模块，零复制共享） | R3 + R5 联合总计 | Track 5A（Tier B + 5C） | 硬红线 / 目标约束 | 裕量判断 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **Lean 模块数** | 17 核心（初版规划；实测正式模块 **29 个**） | 59 核心（初版规划；实测按列拆分架构 **1,451 模块** = 66 手写 + 1,385 生成，见 §3.4.3） | **76 核心**（初版规划；实测正式模块总计 **1,480 个** = R3 29 + R5 1,451） | 0（若发现反例另计 1 证伪模块） | 体积与内存受控，杜绝 `.olean` 膨胀 | 满足（实测合并 `.olean` `106.18 MB ≤ 159.37 MB`） |
| **代码行数（估）** | ~10,423（+ <250 薄桥接） | ~15,006（+ <200 薄桥接） | **~25,429**（核心） | ~2,500（Python 验证与搜索） | 清晰可审计 | 满足 |
| **新增 `.olean` 体积** | 60.58 MB（唯一存放 6 共享 20.75 MB） | 98.79 MB（零重复共享） | **159.37 MB**（预算；实测 R3+R5 合并 **`106.18 MB`**） | 0 MB（JSON 证书 `< 20 MB`） | 硬上限 **`< 200 MB`**（磁盘实测验收） | 满足（实测余量 `> 93 MB`） |
| **单进程 Peak RSS** | 4.9 GiB（主力） | 5.5 GiB（主力） | **5.5 GiB**（顶层薄桥接 ~6.57 GiB；实测峰值 `≤ 7.5 GiB`） | `< 2 GiB` | 常规目标 `< 6.0 GiB` / 硬上限 **`< 8.0 GiB`**；`≤ 5.0 GiB` 允许 4 槽，否则限 3 槽 | 满足（`limit_rss.py` + `systemd-run` 零 swap 强限，总内存 `< 24 GiB`） |
| **NVMe 磁盘净占用** | ~0.07 GiB | ~0.12 GiB | **< 0.25 GiB** | `< 0.1 GiB` | 可用空间 **`> 500 GiB`** | 当前 `586 GiB`，完工保持 **`> 580 GiB`** |
| **构建/计算时间** | ~17.5 min（串行） | 按行连续扫描 + 多槽目标 2–6 h（4 路切分含 8.10 h 冗余前缀；未优化串行 ~23.5 h） | **~2.5–6.5 h**（墙钟目标） | WP-5A1 `< 5 min`；WP-5A4 `≤ 8 CPU-h/轮` | 纯本机 CPU，零 GPU/Slurm；R5 累计墙钟硬止损 `12 h` | 须经 R5 多点微基准确认 |

### 4.2 端到端技术验收标准

Phase 5 交付必须逐项通过以下五项硬性技术验收，缺一不可：

1. **基线不可变性全面检验（历史 + 暂存区 + 工作树）**：
   - `git diff --diff-filter=MDCR 5fca0b3c86f963cc73006640c847b28dcec09696..HEAD`、`git diff --cached --diff-filter=MDCR` 与 `git diff --diff-filter=MDCR` 对全部冻结基线文件输出均严格为空；
   - `Papers/`、`lean-toolchain`、`lakefile.toml`、`lake-manifest.json`、Phase 1–4C 既有目录及已提交的 `phase5_design/probes_5b/` 确定性生成与基准文件全部保持完整不变（未入库的本地探索目录 `probes_5a/`、`probes_5c_counterexample/` 不作为版本库基线证据）。
2. **仓库相对路径规范检验**：
   - 对全部 Phase 5 新增代码、证书、脚本、日志与文档执行宿主机绝对路径扫描，个人或本机绝对路径出现次数严格为 `0`，全部统一使用仓库相对路径。
3. **Tier A（Lean 4.34.1）严格 Phase-0 核验、内核与公理审计及奇异 $A$ 收尾检验**：
   - **Phase-0 前置核验记录完整**：`lean_phase5_r3/SpecDefeq.lean` 对全部 9 项核心定义以 `rfl` 验证逐字同源定义相等；`lean_phase5_r3/Interfaces.lean` 已修正 `(max |b i| |b j|) ^ (m - 2)` 并重审 `energy_zero`；正式 `Spec` 定理（非 `def ... : Prop`）通过 `--statement-module` 实测并记录 Peak RSS；
   - **最终公开定理三公理与签名审计**：所有最终公开定理逐条经显式 `Spec` 定理模块运行：
     ```bash
     ./scripts/verify_axioms.sh --statement-module <SpecModule> <TargetModule> <DeclName>=<SpecTheoremDecl>
     ```
     依赖公理严格落入 `[propext, Classical.choice, Quot.sound]`；
   - **R5 奇异 `A.PosSemidef`（含零特征值 $a_i = 0$）闭合核验**：审计 `QuarticTheorem` 已在 Lean 内核中通过 $A_\varepsilon = A + \varepsilon I$（$\varepsilon \to 0^+$）连续性延拓或等价特征值摄动通道严格覆盖含零特征值的奇异 $A \succeq 0$，且 `BinaryEdge` 严格正性、`SourceIdentity` 对 `AffineSource` 的直接绑定、`RadixSoundness` 位宽/零通道/防借位证明全部归入三公理闭包；
   - **静态与干净环境复现**：全量源码静态审计确认零 `sorry`、`admit`、`axiom`、`native_decide`、`unsafe`、`opaque`、`implemented_by`、`extern`、`ofReduceBool`、`ofReduceNat`、`skipKernelTC`；实测磁盘 `.olean` 总字节数 `< 200 MB`（且共享模块无重复）；在干净检出（clean checkout）环境下可完整复现构建与审计，**除 Mathlib 上游官方缓存外，不依赖任何 Phase-5 局部缓存或临时补丁**。
4. **Tier B（Track 5A 精确证书）独立重放验证**：
   - 在单线程隔离环境下运行 `PYTHONDONTWRITEBYTECODE=1 python3 -B Conjectures/RefinedBMV/phase5_general_m/verify_phase5_general_m.py`，全部收录证书通过：（a）$LDL^\top$ 主元严格正；（b）全部基变换矩阵 `transform` 行满秩（方阵行列式非零）；（c）清分母与原变量恒等式残差精确等于 `0`；（d）域延拓与桥接逻辑断言全部通过；并输出可核验的 `FINDINGS_PHASE5A.json`（显式区分 Tier B 与 Numerical 项）。
5. **独立技术复核与交付归档完整性**：
   - 对 Track 5A 精确证书与解析证明、Track 5B Lean 4 形式化定理签名与公理闭包及最终技术报告执行独立复核，确认证据等级（Tier A / Tier B / Numerical Search）标注准确，所有数学声明均可直接对应至已提交目录（`phase5_general_m/`、`lean_phase5_r3/`、`lean_phase5_r5/` 与 `phase5_design/probes_5b/`）中的可重放产物。

---

## §5 关键技术勘误与风险处置记录

本设计 v2 围绕数学严谨性、形式化健全性与计算资源边界完成了系统修订，核心技术勘误与风险处置记录汇总如下：

1. **数学推导与边界勘正**：
   - **全维四次变量分离与根式桥恒等式**：对照已提交基线 `general_m_frontier_r6/quartic.py:18-32` 及独立重放实现 `phase5_general_m/verify_phase5_general_m.py`（设计前本地探索脚本 `probes_5a/` 未纳入版本库），在 §2.2 WP-5A1(a) 中严格分离原谱变量 $a = (x^4, y^4, z^4, w^4)$ 与四次根变量 $(x, y, z, w)$，更正偶数分母为 $4/(x^4+y^4+z^4+w^4)$，补全中间比较项 $(xyzw)^{4q} e_r(a)/\binom{4}{r}$（$r=2$ 为 $(xyzw)^{4q}(x^4z^4+y^4w^4)/2$）、桥接系数 $2\binom{n+3}{3}$、清分母恒等式、固定端点 Laplace 分解及严格正谱到零特征值的连续性延拓；同时在 §2.1 强化 `verify_phase5_general_m.py` 对全部 `transform` 矩阵的行满秩断言。
   - **六次对顶点和分母倒数核正式证伪移除**：将 $K(p, q) = \frac{1}{(p_1+q_2)(p_2+q_1)}$（即 $(x_0+x_3)(x_1+x_4)(x_2+x_5)$）从 WP-5A3 移除并永久列入 §1.2 NO-GO 障碍清单（反例矩阵 $\begin{pmatrix} 1/9 & 1/8 \\ 1/8 & 1/9 \end{pmatrix}$ 具 $\lambda_{\min} = -1/72 < 0$，且在第 7 轮矩表上 $\Lambda(FD) = -529\,675\,642 < 0$，正式取代 `literature_survey.md:202`）。
2. **Track 5B 形式化核心风险系统处置**：
   - **Phase-0 `SpecDefeq.lean` 前置核验与共享模块唯一归属**：废除自相矛盾的“轻量改写 + 相等引理 + `isDefEq`”表述，改为 9 项冻结核心定义逐字同源窄导入 + 30 分钟强制 Phase-0 `rfl` 共导入核验 + 正式 `Spec` 定理 `--statement-module` 实测；明确 6 个共享模块唯一位于 `lean_phase5_r3/`（`20.75 MB`），`lean_phase5_r5/` 零复制导入（初版设计预算 76 核心模块、`159.37 MB` `.olean`；实现阶段 R3 落地 29 模块、R5 演进为 1,451 按列模块架构，合并总计 **1,480 个正式 Lean 模块**且实测合并 `.olean` 仅 `106.18 MB`，见 §3.4.3）。
   - **R5 奇异 $A$、位打包 soundness 与按行连续扫描**：在 `QuarticTheorem` 中补全 $A_\varepsilon = A + \varepsilon I$（$\varepsilon \to 0^+$）奇异 $A$ 连续延拓；补齐位宽不变性、零通道恒零、批量防借位、`BinaryEdge` 严格正链见证（索引 `5` 常数项 `276480` 与索引 `10` 常数项 `42807066624000`）与 `SourceIdentity` 直接绑定 `AffineSource`（`AS --> SI`）；正视 4 路瓦片切分 `8,729,655` 次冗余前缀更新（~`8.10 h`），将先导微基准升级为早/中/晚多点缩放 + 按行连续扫描与小整数乘/位移拆分正面对比，并以 `limit_rss.py` + `systemd-run --user --scope`（`MemorySwapMax=0`）落实统一分级内存红线（`≤ 5.0 GiB` 开 4 槽、否则限 3 槽，硬止损 `> 6.0 GiB` 或累计 `> 12 h`）。
3. **Track 5A 对偶判据、证伪规范与数值精度口径校准**：
   - 确立精确锥障碍三要素（精确有理/整数 PSD、全约束零残差、严格负配对），注明第 7 轮 9 次矩表不可直接用于 12 次目标且 Schur 权重须重验旋转恒等式；
   - 明确连续极限与有限阶统一扫描记录（含设计前未入库的本地探索日志）中 `n = 0` 代表连续极限 $(\mathcal{C}_m)$，拆分四类证伪目标并定额 `≤ 8 CPU-h/轮`、触发去重、Arb 跨零精度倍增（`120→240→480→960` 位）与对偶伪矩启发式定位；
   - 校准多项关键实证数据与数学边界：端点 Gram 样本总计 `72`（`54` 有限 + `18` 连续）；全维四次偶数阶精确最小 $LDL^\top$ 主元在 $n=20$ 为 `0.09672`、$n=30$ 为 **`0.04480`**（`0.04045` 为 Clarabel 数值最小特征值）、$n=32$ 为 `0.11679`（Clarabel 数值最小特征值为 `0.02564`）；`energy` 括号修正为 `(max |b i| |b j|) ^ (m - 2)`；补全 `variable {d n m : ℕ}` 与文献核验口径（含 $1/\cosh x$、$x/\sinh x$ Fourier 变换与无穷可分性区分，以及 $a = 0$ 移位余弦核 $1/(\cosh t + \beta)$ 精确正定边界与 $a > 0$ 情形对齐 Kosaki 定理 15 的勘正）。
