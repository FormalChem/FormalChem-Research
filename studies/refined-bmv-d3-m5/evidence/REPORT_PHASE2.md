# 精细 Bessis–Moussa–Villani 下界：Phase 2 全维突破与 $(E_{5,5})$ 结构诊断报告

## 0. 范围与增量界定

本报告记录 Phase 2 阶段的成果，全部内容为在提交 `09fa331`（Milestone 1：$(E_{5,5})$ 三谱与 $d=3$ 全谱、全维 $(E_{12,3})$、全维 Hermitian $(E_{4,4})$、$d=3$ 的 $(5,3)$ 与 $(4,4)$，共 20 项 Lean 主定理）之上的**纯增量交付**。`09fa331` 中的任何文件（`REPORT.md`、`Main.lean`、`Foundation.lean`、`Papers/` 等）在本阶段未被修改。Phase 1 的数学表述、记号约定与三层证明边界（Hägele `arXiv:2611.00129v1`、外部仓库 `the-omega-institute/trureturing@59f5f1f5`、本次工作）已在 `REPORT.md` 第 0–3 节完整给出，本报告不再重复，仅在需要衔接处引用。

增量由三部分构成：

1. **全维三次无限制族**（`lean/AllDimCubic.lean`）：14 项任意维 Lean 4.34.1 主定理，覆盖 $(E_{11,3}), (E_{13,3}), (E_{15,3}), (E_{18,3})$ 及其 $(L_{n,3})/(L_{3,n})$ 推论，并附精确算术下逐度验通的 `UpperPSD` 极值核证书（Python 已验、Lean 未形式化）。
2. **全维四次任意 Hermitian $B$ 族**（`lean/AllDimQuartic.lean`）：16 项任意维 Lean 4.34.1 主定理，覆盖 $(E_{8,4}), (E_{11,4}), (E_{12,4}), (E_{16,4})$ 在 $A \succeq 0$、$B$ 为任意 Hermitian（**不要求 $B \succeq 0$**）下的成立性及其 $(L_{n,4})/(L_{4,n})$ 推论。
3. **全维无限制 $(E_{5,5})$ 的结构诊断**（`assault_e55/`、`assault_e55_v2/`）：完整证书尚未获得；本轮给出有限网格与平移系数的精确有理正面结论、若干精确有理对偶不可行证书、以及在连续四谱归一化三角形上由 $25/64$ 提升至 $169/256$ 的认证面积推进。

---

## 1. Phase 2 总体成果

### 1.1 主定理计数

Phase 2 新增 **30 项任意维无限制 Lean 4.34.1 主定理**，累计独立主定理 **50 项**：

| 来源 | 模块 | 主定理数 | 参数范围 |
| :--- | :--- | :---: | :--- |
| Milestone 1（`09fa331`） | `Main.lean` | 20 | $(E_{5,5})$ 三谱与 $d=3$；全维 $(12,3)$、$(6,3)$、$(4,4)$；$d=3$ 的 $(5,3),(4,4)$；$\min(n,m)\le 2$ 与 $d\le 2$ |
| Phase 2 | `AllDimCubic.lean` | 14 | 全维 $(E_{11,3}),(E_{13,3}),(E_{15,3}),(E_{18,3})$ 及 $L$ 推论 |
| Phase 2 | `AllDimQuartic.lean` | 16 | 全维 $(E_{8,4}),(E_{11,4}),(E_{12,4}),(E_{16,4})$（任意 Hermitian $B$）及 $L$ 推论 |
| **合计** | | **50** | |

### 1.2 认证条件

30 项新增定理全部满足下列四项条件，审计记录见 `lean/AllDimCubic-verification.log` 与 `lean/AllDimQuartic-verification.log`：

- **零 `sorry`**：源码与编译输出中均无 `sorry`、`sorryAx`。
- **不使用 `native_decide`**：不存在 `Lean.ofReduceBool` 或 `Lean.trustCompiler` 依赖；全部数值恒等式以 `decide` 在归纳构造的有理系数多项式上完成内核归约。
- **公理闭包**：经 `./scripts/verify_axioms.sh` 对每项导出声明执行定理存在性、模块来源、精确类型签名与 `#print axioms` 传递闭包核验，结果严格等于 Lean 标准逻辑三公理
  $$\texttt{[propext, Classical.choice, Quot.sound]},$$
  分别报告 `[verify_axioms] PASS: 14 declaration(s)` 与 `[verify_axioms] PASS: 16 declaration(s)`。

### 1.3 编译实测

全部模块以 `./scripts/build_queue.sh`（单任务 `workers=2`、绑定 4 物理逻辑核）在 `leanprover/lean4:v4.34.1` 下独立编译，构建环境为 `LEAN_PATH` 隔离的独立 `.olean` 目录：

| 模块 | 依赖 | 编译 Wall Time | 备注 |
| :--- | :--- | :---: | :--- |
| `Foundation.lean` | — | 19 s（cubic 轮）/ 38 s（quartic 轮） | 复用 Phase 1 源码，未改动 |
| `ArakiLiebThirring.lean` | `Foundation` | 15 s / 21 s | 复用 Phase 1 源码，未改动 |
| `AllDimCubic.lean` | 上述两者 | 482 s | 首次并行调度出现 `exit=143`（资源抢占），隔离串行构建通过 |
| `AllDimQuartic.lean` | 上述两者 | 618 s | 仅有未使用变量 `hx`、`hz` 的 linter 警告，无错误 |

---

## 2. 全维四次任意 Hermitian $B$（`AllDimQuartic.lean`，16 项定理）

### 2.1 数学陈述

对任意有限维 $d \in \mathbb{N}$、$A \in \mathrm{PSD}_d(\mathbb{C})$ 与**任意** Hermitian 矩阵 $B \in \mathrm{Herm}_d(\mathbb{C})$，`AllDimQuartic.lean` 证明
$$\operatorname{Re}\operatorname{Tr}\big((A^{n/4}B)^4\big) \le \operatorname{Re}\mathcal{A}_{n,4}(A,B),\qquad n \in \{8, 11, 12, 16\},$$
其中 $\mathcal{A}_{n,m}$ 为 `REPORT.md` 第 0 节定义的归一化词迹平均。四项均不假设 $B \succeq 0$，亦不假设 $B$ 与 $A$ 可交换。取 $B \succeq 0$ 并经矩阵指数桥接即得对应的 $(L_{n,4})$ 与 $(L_{4,n})$。

幂次均按连续函数演算实数幂 `CFC.rpow`（即 $A^{n/4}$）严格定义：$n \in \{8,12,16\}$ 时化简为整数幂 $A^2, A^3, A^4$；$n = 11$ 处源码为 `A ^ ((11 : ℝ) / 4)`（`AllDimQuartic.lean:3419`，`#check` 打印时省略 `: ℝ` 标注显示为 `A ^ (11 / 4)`），即严格的实数分数幂 $A^{11/4}$，与标准 $(E_{11,4})$ 陈述完全一致。

### 2.2 16 项定理清单

| 序号 | 定理名（`RefinedBMV.*`） | 类型签名（核对源码与 `#check` 原文） |
| :---: | :--- | :--- |
| 1 | `refinedBMV_E_allDim_8_4_hermitian` | `{d} (A B : Matrix (Fin d) (Fin d) ℂ) → A.PosSemidef → B.IsHermitian → ((A^2 * B)^4).trace.re ≤ (wordAvg 8 4 A B).re` |
| 2 | `conjectureE_allDim_8_4` | `(d : ℕ) → ConjectureE d 8 4` |
| 3 | `conjectureL_allDim_8_4` | `(d : ℕ) → ConjectureL d 8 4` |
| 4 | `conjectureL_allDim_4_8` | `(d : ℕ) → ConjectureL d 4 8` |
| 5 | `refinedBMV_E_allDim_11_4_hermitian` | `… A.PosSemidef → B.IsHermitian → ((A ^ ((11 : ℝ) / 4) * B)^4).trace.re ≤ (wordAvg 11 4 A B).re` |
| 6 | `conjectureE_allDim_11_4` | `(d : ℕ) → ConjectureE d 11 4` |
| 7 | `conjectureL_allDim_11_4` | `(d : ℕ) → ConjectureL d 11 4` |
| 8 | `conjectureL_allDim_4_11` | `(d : ℕ) → ConjectureL d 4 11` |
| 9 | `refinedBMV_E_allDim_12_4_hermitian` | `… ((A^3 * B)^4).trace.re ≤ (wordAvg 12 4 A B).re` |
| 10 | `conjectureE_allDim_12_4` | `(d : ℕ) → ConjectureE d 12 4` |
| 11 | `conjectureL_allDim_12_4` | `(d : ℕ) → ConjectureL d 12 4` |
| 12 | `conjectureL_allDim_4_12` | `(d : ℕ) → ConjectureL d 4 12` |
| 13 | `refinedBMV_E_allDim_16_4_hermitian` | `… ((A^4 * B)^4).trace.re ≤ (wordAvg 16 4 A B).re` |
| 14 | `conjectureE_allDim_16_4` | `(d : ℕ) → ConjectureE d 16 4` |
| 15 | `conjectureL_allDim_16_4` | `(d : ℕ) → ConjectureL d 16 4` |
| 16 | `conjectureL_allDim_4_16` | `(d : ℕ) → ConjectureL d 4 16` |

### 2.3 精确有理 $LDL^\top$ 证书结构

四项证书均由纯对顶点（`opposite_vertices`）分解给出：四步闭合路径中的顶点交叉项共轭成对，故仅用 $B = B^*$ 即可将缺陷写为有限个 Gram 型半正定块之和，无需 $B \succeq 0$ 提供的对角或 Schur 乘积正性。这与 Phase 1 的 $(E_{4,4})$ 机制同源，但参数范围扩展至 $n \in \{8,11,12,16\}$。每项证书给出：显式有理 Gram 矩阵、无平方根精确有理 $LDL^\top$ 分解、逐块最小主元、清分母后的齐次多项式次数上界，以及在正整数张量网格上逐系数的零残差核验。

| 参数 $(n,m)$ | 块大小 | 最小主元（逐块） | Gram 元素最大分母 | 清分母次数上界 | 每坐标节点数 | 张量网格点 | 系数残差 | 网格残差 |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| $(8,4)$ | $7,5,4,3,4,3,6,4,10$ | $\frac{84574854303843557}{454389836529184768},\ \frac{252116959218466113}{1354580890841619104},\ \dots,\ \frac{95}{512},\ \dots$ | $98304$ | 9 | 10 | 10 000 | `0` | `0` |
| $(11,4)$ | $8,6,14,1,1,1$ | $\frac{357386913497839009}{898724634537186480},\ \frac{33074722911}{78773358496},\ \frac{726583203847598072356388684774101373}{1650763256974803323872105547652137568},\ 182,\ 182,\ 182$ | $128$ | 44 | 45 | 4 100 625 | `0` | `0` |
| $(12,4)$ | $12,9,8,6,8,6,10,7,17$ | $\frac{1834987806203942342151142839755441229515642342193685684667862066052921934271}{11816497168478226134948735402991648542628377737633484775872220968858910800000},\ \dots$ | $16800000$ | 13 | 14 | 38 416 | `0` | `0` |
| $(16,4)$ | $18,14,13,10,13,10,15,11,26$ | $\frac{2373525717033225914332775813268193007905133653721516317821368047928515048071277020642190753693525260617155901197}{201258231203234419804371720478117271725692894682450522962469733797158360367424701462523425949474429081272182800000},\ \dots$ | $113846400000$ | 17 | 18 | 104 976 | `0` | `0` |

三项结构性要点：

1. **$(E_{8,4})$ 的九块低次数核**：块结构 $(7,5,4,3,4,3,6,4,10)$ 含两个主元同为 $\frac{95}{512}$ 的 $4\times 4$ 块，清分母次数上界仅 $9$，是全维四次族中次数最低的证书。
2. **$(E_{11,4})$ 的四次根秩一块构造**：主证书为 `degree = 11`、`root = 1`、`near_balanced = true`、清分母次数 $11$ 的八分块核；由于 $4 \nmid 11$，$11$ 次层数无法被四次幂直接吸收，故另设 `root_bridge` 子证书（根次 $4$、清分母次数 $44$、每坐标 $45$ 个正整数节点），把残余项提升为三个显式单项式差的秩一 $1\times1$ 块，其 Gram 元素与主元均恰为整数 $182$：

| 桥接块 | 单项式差（指数四元组，系数） | Gram | 主元 |
| :---: | :--- | :---: | :---: |
| 1 | $[5,11,6,+1] - [6,11,5,-1]$ | $[\![182]\!]$ | 182 |
| 2 | $[6,10,6,+1] - [5,12,5,-1]$ | $[\![182]\!]$ | 182 |
| 3 | $[4,12,6,+1] - [6,12,4,-1]$ | $[\![182]\!]$ | 182 |

三个块的单位下三角列分母均为 $1$，即桥接部分不含任何有理运算。这一构造的要点是以四次根代换把 $11$ 次项中无法被其余八个块吸收的残余（在 $x,y,z,w$ 的齐次分层下落在三个单项式差上）以精确整数主元一次吸收，避免了更高次数上的分母膨胀：主证书八块的最大 Gram 分母仅为 $128$。
3. **$(E_{12,4})$ 的单次 $(x+y+z+w)/4$ 分母**：证书的 `common_denominator_powers` 为 $[0,0,1,0,0,0,0]$，即在七个候选取分母因子
   $$\frac{x+z}{2},\quad \frac{y+w}{2},\quad \frac{x+y+z+w}{4},\quad \frac{x+y}{2},\quad \frac{z+w}{2},\quad \frac{y+z}{2},\quad \frac{w+x}{2}$$
   中仅第三个因子出现一次，其余幂次全为零。九个块的 Gram 元素分母统一整除 $16800000 = 2^{8}\cdot 3\cdot 5^{5}\cdot 7$，清分母次数上界 $13$，是四次族中唯一由单一总次数分母控制的证书。

$(E_{12,4})$ 另有一份在 $B \succeq 0$ 下成立的 Schur 型变体证书（$13$ 个块，在九个 Hermitian 版块之后附加两个 $2\times2$ 与两个 $1\times1$ 子块，其主元依次为 $\frac{121971983071}{441399700000}$、$\frac{553}{2500}$、$\frac{9999717}{100000}$、$\frac{22269}{100000}$，清分母次数同为 $13$），其块结构包含 Phase 1 的 $(4,4)$ 核并在此基础上加 Schur 补，构成从 Hermitian 版到双半正定版的一条可核验退化路径。

### 2.4 验证命令

```
python3 -B verify_quartic.py e84_certificate.json      # 10000 点张量网格，系数与网格残差均为 0
python3 -B verify_quartic.py e114_certificate.json     # 4100625 点
python3 -B verify_quartic.py e124_certificate.json     # 38416 点（Hermitian 版）
python3 -B verify_quartic.py e124_schur_certificate.json  # 38416 点（双半正定版）
python3 -B verify_quartic.py e164_certificate.json     # 104976 点
```

`verify_quartic.py` 逐块核验以下五项，任一失败即中止：Gram 矩阵对称性；有理 $LDL^\top$ 主元与证书高精度记录逐项相等且全部严格为正；单位下三角因子的重建等式 $G = L D L^\top$；清分母后恒等式在正整数张量网格上的逐点求值为零；以及系数的精确有理比较。半正定边界通过 $A \mapsto A + \varepsilon I$ 与连续性处理，与 Lean 侧的 `PosSemidef` 假设对接。

---

## 3. 全维三次无限制（`AllDimCubic.lean`，14 项定理）

### 3.1 数学陈述与定理清单

对任意有限维 $d$ 与任意 $A, B \in \mathrm{PSD}_d(\mathbb{C})$，无条件成立
$$\operatorname{Tr}\big((A^{n/3}B)^3\big) \le \mathcal{A}_{n,3}(A,B),\qquad n \in \{11, 13, 15, 18\},$$
其中 $n \in \{15,18\}$ 处 $n/3 = 5, 6$ 为整数，源码以 `((A^5 * B)^3)`、`((A^6 * B)^3)` 直接给出；$n \in \{11,13\}$ 处经由 `ConjectureE d n 3` 定义。由 Araki–Lieb–Thirring 桥接得 $(L_{n,3})$ 与 $(L_{3,n})$。这填补了 `REPORT.md` 第 4 节第 2 条所列缺口中的 $n \in \{11, 13, 15, 18\}$ 四项。结合既有工作的 $3 \le n \le 10$ 与 Phase 1 的 $n = 12$，全维无限制 $m = 3$ 的已证参数集合为
$$\{3, 4, \dots, 10\} \cup \{11, 12, 13, 15, 18\},$$
剩余的最小未证参数为 $n = 14$（同族的 $(14,3)$ 尝试未取得正裕度）以及 $n \in \{16, 17\}$ 与 $n \ge 19$ 的各值。

| 序号 | 定理名（`RefinedBMV.*`） | 类型签名（`#check` 原文） |
| :---: | :--- | :--- |
| 1 | `conjectureE_allDim_11_3` | `(d : ℕ) → ConjectureE d 11 3` |
| 2 | `conjectureL_allDim_11_3` | `(d : ℕ) → ConjectureL d 11 3` |
| 3 | `conjectureL_allDim_3_11` | `(d : ℕ) → ConjectureL d 3 11` |
| 4 | `conjectureE_allDim_13_3` | `(d : ℕ) → ConjectureE d 13 3` |
| 5 | `conjectureL_allDim_13_3` | `(d : ℕ) → ConjectureL d 13 3` |
| 6 | `conjectureL_allDim_3_13` | `(d : ℕ) → ConjectureL d 3 13` |
| 7 | `conjectureE_allDim_15_3` | `(d : ℕ) → ConjectureE d 15 3` |
| 8 | `refinedBMV_E_allDim_15_3` | `{d} (A B : Matrix (Fin d) (Fin d) ℂ) → A.PosSemidef → B.PosSemidef → ((A^5 * B)^3).trace.re ≤ (wordAvg 15 3 A B).re` |
| 9 | `conjectureL_allDim_15_3` | `(d : ℕ) → ConjectureL d 15 3` |
| 10 | `conjectureL_allDim_3_15` | `(d : ℕ) → ConjectureL d 3 15` |
| 11 | `conjectureE_allDim_18_3` | `(d : ℕ) → ConjectureE d 18 3` |
| 12 | `refinedBMV_E_allDim_18_3` | `… A.PosSemidef → B.PosSemidef → ((A^6 * B)^3).trace.re ≤ (wordAvg 18 3 A B).re` |
| 13 | `conjectureL_allDim_18_3` | `(d : ℕ) → ConjectureL d 18 3` |
| 14 | `conjectureL_allDim_3_18` | `(d : ℕ) → ConjectureL d 3 18` |

### 3.2 固定有理 Gram–Cauchy 精确 $LDL^\top$ 证书

先用精确 PSD 暴露面压缩（exposed-face compression）：把半正定锥上被目标函数强制为零的行、以及被其余块强制为秩一的子块整体消去，使原本在数值求解中趋于零裕度的方向从可行域中消失，从而在压缩后的低维边界上恢复正裕度。压缩后的线性系统再以纯有理 Gram–Cauchy 核求解，得到固定（非参数化）有理 $LDL^\top$ 分解。

| 参数 $(n,m)$ | 根次 | 块大小 | 精确 $LDL^\top$ 秩 | 方程数 | 压缩后仿射秩 | 数值最大裕度 | 清分母次数上界 | 每坐标节点数 | 张量网格点 | 系数残差 |
| :--- | :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(11,3)$ | 3 | $12,12,12,10$ | $12,12,12,10$ | 170 | 78 | $0.3924898579415502$ | 45 | 46 | 97 336 | `0` |
| $(13,3)$ | 3 | $14,13,13,12$ | $14,13,13,12$ | 221 | 96 | $0.1990209450303747$ | 51 | 52 | 140 608 | `0` |
| $(15,3)$ | 1 | $6,5,5$ | $6,5,5$ | 46 | 22 | $0.2184186478895317$ | 21 | 22 | 10 648 | `0` |
| $(18,3)$ | 1 | $8,7,7,7$ | $8,7,7,7$ | 71 | 37 | $0.24898640618803802$ | 27 | 28 | 21 952 | `0` |

其中根次（`root`）指出现在核里的立方根代换次数：$n = 11, 13$ 时 $3 \nmid n$，比较项 $A^{n/3}$ 需三次根代换，故 `root = 3`；$n = 15, 18$ 时 $3 \mid n$，核中不出现根式，`root = 1`。压缩过程的可复现记录见 `assault_cubic/cuberoot_gram_campaign.log` 与 `assault_cubic/rank_gram_campaign.log`：

- $(11,3)$：压缩后秩 $78$、方程 $170$，数值阶段最大裕度 $0.3924898579415502$，随后以有理重建恢复精确证书；
- $(13,3)$：压缩后秩 $96$、方程 $221$，最大裕度 $0.1990209450303747$，恢复成功；
- $(14,3)$：同族尝试（根次 $3$、块 $15,14,13,14$）最大裕度 $-0.007709754719972859$，**未恢复**，即 $n = 14$ 不在本轮已证之列；
- $(15,3)$ 与 $(18,3)$：根次 $1$ 路径的压缩后仿射秩分别为 $22$ 与 $37$，数值最大裕度 $0.2184186478895317$ 与 $0.24898640618803802$，四块与三块主元全部严格为正，`exact_status` 均为 `recovered`。

四份证书的 `legacy`、`exposed_zero_faces` 标志均为 `true`、`exact_status` 均为 `recovered`，即正裕度恢复对全部四项一致地依赖暴露面压缩与有理重建这两步。

每一块的有理 Gram 矩阵、单位下三角因子与主元序列固化在 `e11_cuberoot_rank_faces.certificate.json`（约 43 KB）、`e13_cuberoot_rank_faces.certificate.json`（约 56 KB）、`e15_order_2_legacy_rank_faces.certificate.json`、`e18_order_3_legacy_rank_faces.certificate.json` 中，由 `verify_gram.py` 逐块核验对称性、`LDL^\top` 重建、主元正性与网格零残差。

### 3.3 独立极值核路线：`UpperPSD` 的逐度精确验证

`UpperPSD`（等价形式 $F_{st} \le 0$）是把全维 $m = 3$ 的无条件证明归约为单变量解析不等式的那条路线。本轮以独立于主证明的极值核（ordered/extreme kernel）方向，在 Python 精确算术中逐度验通如下范围（`assault_cubic/verification_summary.json`）：

- **连续度数覆盖**：$1 \le n \le 36$ 全部通过；
- **跳点补充**：$n \in \{39, 42, 45, 48, 60\}$ 全部通过；
- **证书形态**（以 $n = 34$ 为例，`ordered_degree_extension.json`）：在根代换 `root_substitution = 3`、齐次次数 $102$ 下，四个整数多项式 $Z$（次数 $102$，$5356$ 个正系数）、$Q_0$（次数 $200$，$20301$ 个正系数）、$P_0$（次数 $402$，$81406$ 个正系数）与因子恒等式
  $$Z^2 Q_0^3 - P_0^2$$
  （次数 $804$，$321332$ 个正系数、**$0$ 个负系数**）全部满足；$Q_0$ 在最高次数 $v$ 上的系数为 $1$，因子恒等式系数残差为 `0`，状态记为 `verified`。
- **零中心 Fourier 正性**：另行在 $n \in \{11, 13, 14, 15, 18, 32, 64\}$ 处核验零中心 Fourier 多项式的非负性（`zero_center_verification.json`，状态均为 `nonnegative`，例如 $n = 64$ 时次数 $826$、提取因子 $x^{128}$、余项次数 $190$ 的两叶分解）。

**验证边界（必须显式区分）**：上述 `UpperPSD` 结果均为 **Python 精确算术验证已通过**，其在 Lean 中的形式化为 **`not_run`**；`verification_summary.json` 亦明确记录 `"uniform_all_degrees": "not_proved"`。即：本路线提供的是逐度有限的精确证据与对统一解析证明的结构性支持，不构成对全部 $n \ge 1$ 的定理，也不计入第 1.1 节的 30 项主定理。

---

## 4. 全维 $(E_{5,5})$ 攻坚的精确结构诊断与四谱推进

### 4.1 结论状态

**全维无限制 $(E_{5,5})$ 与 $(L_{5,5})$ 尚未获得完整证书。** `assault_e55_v2/verification.json` 将目标状态记为 `partial`，并明确记录 `"unrestricted_primal_certificates": []`、`"unrestricted_tensor_grid_verification": "not_run"`。截至本报告，任意维、任意谱的 $(E_{5,5})$ 仍仅在三特征值谱与 $d \le 3$ 全谱处成立（`09fa331`）。以下四项为本轮取得的阶段性精确结果与障碍定位。

### 4.2 有限谱网格上的零残差严格正定五环核

在 $A$ 的五点谱网格上，全部 $3^5 = 243$ 条闭合指标路径与 $\binom{10}{5} = 252$ 个平衡词（$126$ 个合成间隙）组装为五环有理核，并按五维块给出精确 $LDL^\top$ 分解。`assault_e55/verification.json` 的 `finite_grid` 段记录：

| 网格 | 节点 | 环块数 | 轨道路径等式 | 有序路径等式 | 精确残差 | 最小缩放特征值 |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| 5 点（标准） | $0,\frac18,\frac14,\frac12,1$ | 5 | 377 | 3 125 | `0` | $2.9967\times10^{-6}$（次数 5） |
| 5 点（极值扇区） | 同上 | 8 | 377 | 3 125 | `0` | $3.3860\times10^{-6}$ |
| 5 点（近标量） | $0,\frac9{10},\frac{99}{100},\frac{999}{1000},1$ | 5 | 377 | 3 125 | `0` | $7.0980\times10^{-12}$ |
| 5 点（宽距夹近） | $0,\frac1{1000},\frac25,\frac{401}{1000},1$ | 5 | 377 | 3 125 | `0` | $3.8659\times10^{-8}$ |
| 6 点 | $0,\frac1{16},\frac18,\frac14,\frac12,1$ | 6 | 888 | 7 776 | `0` | $1.3926\times10^{-8}$ |
| 8 点 | $0,\frac1{32},\frac1{16},\frac18,\frac14,\frac12,\frac34,1$ | 8 | 3 536 | 32 768 | `0` | $6.3101\times10^{-11}$ |

全部网格的系数残差精确为 `0`，即每块的有理 $LDL^\top$ 分解与目标核在有理数域上恒等。近标量网格的裕度降至 $7.1\times10^{-12}$，八点网格与宽距夹近网格分别为 $6.3\times10^{-11}$ 与 $3.9\times10^{-8}$；三点均远小于标准五点网格的 $2.9967\times10^{-6}$，表明谱集中与网格加密都使连续化时的裕度显著衰减。

### 4.3 平移系数的任意维精确有理 Gram 证书

在 $A$ 的五值谱分解下将五环核按 $t$ 的幂次分层，任意维部分只需控制平移系数。本轮对 $F_2 \ge 0$ 与 $F_4 \ge 0$ 给出 $5\times 5$ 精确有理 Gram 证书（`assault_e55/verification.json` 的 `degree_reduction.arbitrary_dimension_degrees = [2,4]`，`shift_of_each_coefficient = "exact"`，`quadratic_kernel = "exact"`）。$F_4$ 的证书（`rational_degree_4.json`）为：

$$G_4 = \begin{pmatrix}
\frac{343}{3} & \frac{1843}{12} & -\frac{389}{6} & -\frac{601}{4} & -\frac{317}{12}\\[2pt]
\frac{1843}{12} & \frac{5477}{6} & -\frac{2923}{12} & -675 & -\frac{887}{12}\\[2pt]
-\frac{389}{6} & -\frac{2923}{12} & \frac{455}{2} & \frac{601}{4} & -\frac{104}{3}\\[2pt]
-\frac{601}{4} & -675 & \frac{601}{4} & 585 & 45\\[2pt]
-\frac{317}{12} & -\frac{887}{12} & -\frac{104}{3} & 45 & 45
\end{pmatrix}$$

该矩阵在单调基（`basis = monomial`、`root = 1`、`face_reduction = true`）下清分母总次数 $4$，$10$ 个分块方程，$4$ 个正主元（一个主元为零，对应 $A$ 的平移自由度），在每坐标 $5$ 个正整数的张量网格上 $3\,125$ 条等式全部零残差。

这一结果的意义在于：把全维 $(E_{5,5})$ 的困难**完全隔离**到 $F_0$（$t$ 的零次项，即 $A$ 的五值谱退化到单点时的核）与 $F_1, F_3, F_5$ 的非多项式部分，而平移方向本身在任意维已严格成立。$F_2$ 的证书仅以摘要形式记录于 `degree_reduction.arbitrary_dimension_degrees`，未单独存档矩阵；其验证范围与 $F_4$ 同为 $5\times5$ 块、每坐标 $5$ 个节点的 $3\,125$ 条张量网格等式。

### 4.4 精确有理对偶不可行证书

本轮给出五份精确有理对偶不可行证书（`assault_e55_v2/verification.json` 的 `exact_dual_obstructions`），每份均由有理对偶变量、逐块半正定秩记录与严格负的对偶配对值构成，配对值为负即证明对应模型无可行解：

| 模型 | 秩次 $k$ | 对偶配对值 | 对偶 PSD 块的秩 |
| :--- | :---: | :--- | :--- |
| 边模型 $RE S^1$ | 1 | $-\dfrac{7493}{10^{13}}$ | $5,9,14,20,20,20$ |
| 边模型 $RE S^2$ | 2 | $-\dfrac{27458701}{2\times10^{16}}$ | $5,9,9,14,20,20,20,27,20$ |
| 平方对边模型 $RE S^1$ | 1 | $-\dfrac{7493}{10^{13}}$ | $5,9,14,20,20,20,0,0$（提升后新增两块为零） |
| 平方对边模型 $RE S^2$ | 2 | $-\dfrac{27458701}{2\times10^{16}}$ | $5,9,9,14,20,20,20,27,20,0,0,0$ |
| 分离模型 | — | $-\dfrac{393790853}{10^{13}}$ | $9,9,14,20,20,27$ |

同时，局部分母极点方向的轨道结构不交性亦以精确代数不可行给出：`pole_rotation_orbits.json` 记录不变量因子 $S$，并对局部极点 $L, E, D, X, Y$ 各给出唯一的转轮轨道（例如 $L$ 的轨道为 $\{1,2,3,4\},\{0,2,3,4\},\{0,1,3,4\},\{0,1,2,4\},\{0,1,2,3\}$，$E$ 为 $\{2,3\},\{3,4\},\{0,4\},\{0,1\},\{1,2\}$），在极点幂次任意（`local_pole_powers = "arbitrary"`）的前提下，齐次局部 Gram 模型在次数 $3$（$5$ 个方程、$2$ 维块）与次数 $5$（$16$ 个方程、$5$ 维块）处均为 `exact_affine_inconsistent`，并给出左零见证向量（次数 $3$：$\frac1{540},\frac1{1080},\frac1{1080},0,0$，目标配对 $1$；次数 $5$：$\frac1{30},\frac1{60},\frac1{60},\frac1{60},\frac1{60},0,0,\frac1{60},0,\dots$）。

**障碍的准确边界**：上述不可行性**不**排除全维 $(E_{5,5})$。联合模型随秩次 $k$ 增大而收敛，$k = 5$ 时最小特征值被压至 $-1.1310590087\times10^{-7}$（`edge1_s5_monomial_block_verification.json`，$406$ 个方程，清分母总次数 $15$，$9$ 个块，规模 $5,43,23,14,82,47,20,62,82$，耗时 $313.7$ s），状态为 `unresolved` 而非不可行；$k = 3, 4$ 同样为 `unresolved`（最小特征值 $-2.1611\times10^{-5}$ 与 $-7.7108\times10^{-7}$）；$k = 6$ 在 $6$ GiB 与 $7$ GiB 内存限制下两次以退出码 $-6$ 中止，故 `exact_infeasibility_verified = false`。因此可确证的结论是：**低秩（$k \le 2$）联合模型、分离模型与齐次局部极点模型被精确排除，而 $k \ge 3$ 的联合模型既未被证明存在也未被证明不存在**，裕度随 $k$ 单调减小且逐次接近零，提示完整证书需要在更高秩次或非多项式（如高阶对称 Laplace、极值核）方向取得。

### 4.5 连续四谱归一化三角形的认证面积推进

把五环核按中间谱坐标 $t \in [0,1]$ 作分段有理 Bernstein 展开后，$(E_{5,5})$ 的连续证明等价于在归一化三角形 $\{(t_1,t_2) : 0 \le t_1 \le t_2 \le 1\}$ 上给出分段精确有理 $LDL^\top$ 证书。本轮把认证面积由 $25/64$（$39.06\%$）提升到

$$\frac{169}{256} \approx 66.02\%,$$

新增 $69/256$，剩余待证面积 $87/256$（`assault_e55_v2/triangle_verification.json`）：

- 累计核验单元 $91$ 个（新增 $69$ 个），覆盖的次数档为 $3$ 与 $5$；
- 精确 $LDL^\top$ 块 $11\,284$ 个，系数等式 $383\,656$ 条，精确残差 `0`；
- 三条边界边 $t_1 = 0$、$t_1 = t_2$、$t_2 = 1$ 全部核验，并单独验证端点条带（`triangle_endpoint_degree5_…_verification.json`）；
- 源侧三谱证书与全局平移系数（次数 $2$ 与 $4$）亦经独立复核（`three_spectrum_source_verified = true`）；
- `full_normalized_triangle_verified = false`，且**该四谱结论全部为 Python 精确验证，Lean 形式化为 `not_run`**，不计入第 1.1 节主定理。

$25/64 \to 169/256$ 的推进在结构上说明：四谱三角形对次数对 $\{3,5\}$ 的核验并非均匀覆盖，本轮新增的 $69$ 个单元使累计覆盖达到 $91$ 个（相对基线 $22$ 个），剩余 $87/256$ 尚未认证。认证面积为必要条件而非充分条件，故该结果只给出"$(E_{5,5})$ 在三角形 $66.02\%$ 的面积上成立"这一陈述，不构成全三角形或全谱的结论。

---

## 5. 后续攻关路线

### 5.1 完成全维 $(E_{5,5})$

1. **高阶对称 Laplace 路线**：在 4.4 节已排除低秩联合模型的基础上，把核的测试函数类由单项式扩张到对称 Laplace 型（`assault_e55/laplace_*` 已给出次数对 $(6,6)$、$(7,6)$ 的块规模 $70$–$110$），目标是在 $k \ge 3$ 的联合模型中把 $-1.1\times10^{-7}$ 的负裕度转为正。
2. **非多项式极值核路线**：与 3.3 节的 `UpperPSD` 结构对齐，把 $F_0$ 层从多项式 Gram 放宽到极值核，直接对 $A$ 的五值谱参数作单变量解析估计，避免组合爆炸。
3. **补完备化剩余 $87/256$**：以 4.5 节的 $91$ 个已核验单元为种子，对内部剩余区域作自适应细分并保持有理证书，同时把已认证的 $169/256$ 部分先行形式化为 Lean 定理（当前为 `not_run`），使四谱结论从"部分认证"升级为"部分机器验证"。
4. **资源边界**：$k = 6$ 的两次中止均发生在 $6$–$7$ GiB 内存上限，精确模主元选取与 $8$ GiB 限制下的 `faer` 分解是已记录的可行恢复手段；继续推进需在更大内存下重跑，而非算法改动。

### 5.2 把 `UpperPSD`（$F_{st} \le 0$）推广至全部 $n \ge 1$

3.3 节已在 $1 \le n \le 36$ 与 $n \in \{39,42,45,48,60\}$ 逐度取得因子恒等式 $Z^2 Q_0^3 - P_0^2 \equiv$（全正系数），验证边界为 Python 精确算术。解析化的技术路径为：

1. 提取 $Z, Q_0, P_0$ 关于 $n$ 的显式系数公式（现由整数多项式直接给出，尚无关于 $n$ 的闭式）；
2. 证明 $Z^2 Q_0^3 - P_0^2$ 的全正系数性对一切 $n$ 成立，等价于对 $\sqrt{Z^2 Q_0^3}$ 与 $P_0$ 的比较给出统一估计；
3. 在 Lean 中以归纳或生成函数论证完成全 $n$ 形式化，取代当前的逐度 `decide`。

若 1–3 完成，$m = 3$ 的全维无限制证明将由"逐参数证书"转为"统一解析定理"，并直接闭合 3.1 节剩余的 $n = 14$ 及更高阶缺口。

---

## 6. 文件索引与复现

| 用途 | 路径 |
| :--- | :--- |
| 全维三次 Lean 源码 / 验证日志 | `lean/AllDimCubic.lean` / `lean/AllDimCubic-verification.log` |
| 全维四次 Lean 源码 / 验证日志 | `lean/AllDimQuartic.lean` / `lean/AllDimQuartic-verification.log` |
| 三次证书与逐度汇总 | `assault_cubic/verification_summary.json`、`e11_/e13_/e15_/e18_*.certificate.json`、`ordered_degree_sweep.json`、`ordered_degree_extension.json` |
| 四次证书与核验器 | `assault_quartic/e{84,114,124,124_schur,164}_certificate.json`、`verify_quartic.py` |
| $(E_{5,5})$ 有限网格与对偶 | `assault_e55/verification.json`、`rational_degree_4.json`、`pole_rotation_orbits.json` |
| $(E_{5,5})$ 联合模型与四谱 | `assault_e55_v2/verification.json`、`triangle_verification.json`、`triangle_certificates.json` |

复现命令（在仓库根目录执行）：

```
./scripts/verify_axioms.sh AllDimCubic   <14 项定理全名>
./scripts/verify_axioms.sh AllDimQuartic <16 项定理全名>
cd Conjectures/RefinedBMV/assault_quartic && python3 -B verify_quartic.py e114_certificate.json
cd Conjectures/RefinedBMV/assault_cubic    && python3 -B verify_gram.py e11_cuberoot_rank_faces.certificate.json
cd Conjectures/RefinedBMV/assault_e55_v2   && python3 -B search.py --verify edge1_s1_monomial_congruence_certificate.json
```

定理全名清单见第 2.2 与 3.1 节表格，`verify_axioms.sh` 的完整调用行见两份验证日志首部。
