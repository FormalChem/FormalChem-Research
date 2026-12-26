# 中文深度导读：从局部势能面误差到催化可观测量

**论文标题**：From Local Potential-Surface Error to Catalytic Observables: Machine-Checked Transfer Bounds for Saddle Persistence, Correlated Error Certification, OER/HER Ranking, and Degree-of-Rate-Control

**署名**：FormalChem Collaboration（项目发起与学术监督：Keqin Hu (Oasis Era)，hkq@lvzhou.tech）

- **论文正文**：[`paper/main.pdf`](paper/main.pdf)（35 页，A4；源码 [`main.tex`](paper/main.tex)、参考文献 [`references.bib`](paper/references.bib)）
- **矢量图与脚本**：[`paper/figures/`](paper/figures/)（3 张矢量 PDF + [`make_figures.py`](paper/figures/make_figures.py)，直接读取 `evidence/benchmark_results.json`）
- **Lean 4.36.0 形式化源码**：[`lean/FormalChemResearch/MLIPFaithfulness/`](../../lean/FormalChemResearch/MLIPFaithfulness/)（12 模块，2,059 行，133 条公开定理，217 条公开源码声明，`chemlib@v0.29.0` + `FormalChem@v0.6.3`，`nonstandard=0`）
- **CPU 基准工具**：[`tools/mlip_faithfulness/`](tools/mlip_faithfulness/)（使用说明见 [`tools/README.md`](tools/README.md)）
- **数值证据**：[`evidence/benchmark_results.json`](evidence/benchmark_results.json)（provenance 为 `literature_dft_with_synthetic_error_box`）

---

## 1. 论文解决的问题

机器学习原子间势（MLIP）被广泛用于催化剂筛选，但测试集上的小能量或力误差本身并不保证：预测的过渡态是否仍存在、Morse 指标是否保持、自由能排序是否忠实、决速步骤是否不变。本文建立从局部势能面误差预算到电化学可观测量的严格传递链，并在 Lean 4.36.0 中逐条核验全部核心定理。

论文分为两大支柱与一个传递层：

1. **支柱 A（局部持久性与势垒传递）**：在有限维内积切片的闭球上，给定参考势 $V$ 的指数一临界点、谱隙 $\gamma$、Hessian Lipschitz 常数 $L$，以及预测量 $W$ 的能量、力和 Hessian 预算 $(\varepsilon_E,\varepsilon_F,\varepsilon_H)$，证明存在唯一延拓临界点、Morse 惯性保持、值误差与两点势垒误差显式上界。四个尖锐反例给出失效边界：
   - 任意小全局能量与力误差即可翻转 Morse 指标（解析反例 $F_t$）；
   - 二次势的非退化 Hessian 阈值可低至 $\gamma$（而非 $\gamma/2$）；
   - 三次势临界点存在的精确力阈值是 $\varepsilon_F=\gamma^2/(2L)$，阈值处两简单根合并为唯一重根；
   - 绝对能量与力误差一致趋于零时，相对势垒误差可恒为 $1$。
2. **支柱 B（相关误差精确认证）**：
   - 对仿射分数 $S_i(x+\delta)=a_i\cdot(x+\delta)+b_i$ 与误差盒 $|\delta_r|\le\varepsilon_r$，严格胜者在整个盒上稳健的充要条件是加权半径 $\operatorname{rad}(a_i-a_j,\varepsilon)$ 小于名义分数差；当两分数梯度在某个正误差半径坐标上严格同号时，该半径严格小于各自半径之和，这正是相关误差认证优于统一 Lipschitz 界的数学来源。
   - **OER 四电子步能**：步能仿射于三个中间体自由能，中心差分常数精确为 $(1,2,2,1)$；过电位误差上界 $\le 2\varepsilon$ 且可达；势决定步（PDS）的稳健唯一性等价于 $\varepsilon<\Gamma_i(U,G)$ 的精确 margin 条件；并证明标度族存在平坦最优线段，排除一致线性隔离界。
   - **物理程度速率控制（DRC）**：将单环微动力学稳态流的 $\log J$ 对无量纲势垒坐标 $w$ 求导，证明控制系数 $C_i(p,\eta)=\sigma_i(\eta)$（Christiansen 分母归一化行贡献）；在行与状态独立误差盒下给出精确充要判据，在共享描述符误差下给出可证充分判据。
   - **HER 两路径 Volmer--Heyrovsky--Tafel 模型**：推导稳态 odds 方程、电流闭式、偏不对称参数 $a>1$ 的 $|\mathrm{d}\log y/\mathrm{d}t|<1$ 与 $|\mathrm{d}\log J/\mathrm{d}t|\le 2$，并通过对偶反射覆盖 $a<1$，从而得到全局界 $|\mathrm{d}(\log J/\beta)/\mathrm{d}g|\le 1$；对称分支有精确闭式 $2\sinh w/\cosh(\beta g/2)$ 及独立/共享区间排序判据。
   - **后验 MAE 反例**：相同 MAE $=0.02$ eV 的两组扰动可分别保持与逆转 OER 排序；更小的 MAE $=0.01$ eV 可逆转更大的 MAE 所保持的排序。
3. **端到端传递**：把局部延拓点、电子能量与振动/溶剂化/参比修正合成有效误差 $\varepsilon_{\mathrm{eff}}=\varepsilon_{\mathrm{el}}+\varepsilon_{\mathrm{corr}}$，再经自由能分解传递到 OER PDS/排序、HER 活性排序与物理 DRC 排序定理，并包含共享误差变体。

---

## 2. 数值证据与口径边界

基准数据来自文献 DFT 吸附自由能：

- **OER**：Gunasooriya & Nørskov, *ACS Energy Lett.* 2020, 5(12), 3778–3787（DOI `10.1021/acsenergylett.0c02030`）Table 2 的 17 组氧化物，重新从三列 $(\Delta G_{*\mathrm{OH}},\Delta G_{*\mathrm{O}},\Delta G_{*\mathrm{OOH}})$ 计算四步自由能；
- **HER**：Ekspong, Gracia-Espino, Wågberg, *J. Phys. Chem. C* 2020, 124(38), 20911–20921（DOI `10.1021/acs.jpcc.0c05243`）Table 1 footnote b 的 10 种 fcc(111) 金属；
- **误差盒**：每个自由坐标独立均匀误差 $[-\varepsilon,+\varepsilon]$，$\varepsilon\in\{0.02,0.05,0.10,0.15\}$ eV；每组每档 131,072 轮（seed 20261223, PCG64）；
- **动力学参数**：假设 $T=298.15$ K、$\beta=f=38.9217$ V$^{-1}$、$U=1.23$ V、drive $0.10$ V、$E_a=1.0$ eV、$\alpha=0.5$、$\nu=n=1$、$\tau=1$，HER 取 $a\in\{1,2\}$。

关键结果（$\varepsilon=0.10$ eV，统一 Lipschitz $\to$ 各任务的认证覆盖率）：

| 任务 | 覆盖率变化 | 事后 MAE 接受集错误率 | 本文认证接受集错误率 |
|---|---:|---:|---:|
| OER 电位决定步 B4 | 23.5% $\to$ 29.4% | 8.59% | 0.00% |
| OER 决速主项 B1term | **0.0% $\to$ 64.7%** | 1.96% | 0.00% |
| OER 物理 DRC B1drc | **17.6% $\to$ 64.7%** | 3.00% | 0.00% |
| OER 独立排序 Oprod | 0.0% $\to$ 3.1% | **16.70%** | 0.00% |
| OER 共享排序 Osh | **0.0% $\to$ 27.1%** | 12.39% | 0.00% |
| HER $a=1$ 独立排序 | 64.4% $\to$ 64.4% | 6.40% | 0.00% |
| HER $a=1$ 共享排序 | 64.4% $\to$ 80.0% | 4.32% | 0.00% |
| HER $a=2$ 独立排序 | 26.7% $\to$ 66.7% | 6.02% | 0.00% |
| HER $a=2$ 共享排序 | **26.7% $\to$ 82.2%** | 3.90% | 0.00% |

在该档位，非空认证接受集的观测错误率均为 $0.00\%$；有严格逆转的任务，检出率为 $100\%$。没有严格逆转时检出率记为 N/A：B1term 的 $0.02$ eV 档、共享 DRC 的 $0.02$ 和 $0.05$ eV 档。OER 独立排序的事后 MAE 接受集错误率为 **16.70%**。独立 DRC 使用充要判据，共享 DRC 使用充分判据；对称 HER 使用精确区间判据，非对称 HER 使用固定等距网格与全局导数余项界。中心差分最大误差不超过 $1.61\times10^{-12}$。

**严格边界声明**：吸附自由能是真实文献 DFT 数值；误差盒为合成设定，不来自实际 MLIP 推理；动力学参数为假设设定，不冒充实测湿实验速率。分子动力学稳定性与无碰撞长时模拟不在本文范围，列为独立后续工作。

---

## 3. 形式化与信任边界

- **代码位置**：[`lean/FormalChemResearch/MLIPFaithfulness/`](../../lean/FormalChemResearch/MLIPFaithfulness/)，12 模块，2,059 行；上游锁为 `chemlib@v0.29.0` + `FormalChem@v0.6.3` + `mathlib@v4.36.0` + `Lean 4.36.0`。
- **声明计数**：133 条公开 `theorem`（另有 9 条私有辅助 `theorem`，共 142 条）、71 个公开 `def`、10 个 `structure`、3 个 `abbrev`，共 217 条公开源码声明。
- **公理审计**：`Audit.lean` 含 133 条 `#print axioms` 指令（每条公开定理一条）；0 `sorry`，0 `native_decide`，仅依赖标准三公理 `[propext, Classical.choice, Quot.sound]`，`nonstandard=0`。
- **模块分布**（详表见论文第 31 页 Table 3）：
  - `ErrorBudget.lean`（126 行，12 条）：误差盒、逆角、线性界、精确稳健胜者、半径代数、序分离。
  - `SaddleContinuation.lean`（143 行，6 条）：切片数据、压缩映射、局部持久性、半间隙与力半径推论。
  - `Inertia.lean`（161 行，9 条）：谱分裂、Rayleigh 比较、Morse 惯性保持、一阶鞍点、矩阵转移。
  - `Counterexamples.lean`（205 行，16 条）：解析指标翻转、Hessian 阈值、三次分岔、力阈值、相对势垒反例。
  - `OER.lean`（181 行，21 条）：仿射步能、过电位界、PDS margin、平坦最优线段、OER 传递。
  - `PhysicalDRC.lean`（283 行，20 条）：行导数、精确独立 DRC、共享认证、物理 DRC 传递。
  - `HER.lean`（456 行，24 条）：VHT 稳态、对数导数界、对称闭式、对偶反射、HER 传递。
  - `FreeEnergy.lean`（203 行，16 条）：剖面界、自由能分解、minimax 与 Eyring 传递。
  - `RankingExamples.lean`（124 行，8 条）：孤立峰定位、等/更小 MAE 的 OER 排序反例。
  - `Benchmark.lean`（17 行，0 条）：基准元数据记录（不含证明内容）。
  - `Main.lean`（21 行，1 条）：重导出与观测余量排序推论。
  - `Audit.lean`（139 行，0 条）：公理审计（133 条条目）。
- **正文与形式化对应**：论文第 9 节给出正文数学结果与 Lean 声明的逐条对照（Table 4–7，第 31–33 页，列出 120 条位置记录，覆盖 116 条公开定理及 `OER.steps` 定义，每条附完整限定声明名与 `文件:行号`；全部 133 条公开定理均由 `Audit.lean` 独立执行公理审计）；正文数学区（第 9 节之前）不含任何 Lean 声明名、`.lean` 文件名或 `\codepath` 等代码宏。

---

## 4. 编译与核验记录

在 `paper/` 目录使用 `/home/hkq/.local/opt/tectonic/tectonic -X compile main.tex` 编译（2026-12-26）：

- **退出码 0**；**0 Error**；**0 Undefined reference/citation**；`pdftotext main.pdf - | grep '??'` 计数为 **0**；仅出现两处 Underfull `\hbox` 警告与 `main.bbl` 重跑提示。
- **PDF 页数：35**；`pdfinfo`：`Title` 为完整论文标题，`Author` 为 `FormalChem Collaboration`，A4。
- **ASCII 纪律**：`main.tex` 非 ASCII 字节数为 0，全部破折号使用 ASCII `--`/`---`。
- **arXiv 兼容验证**：本机 TinyTeX 缺少 `xurl.sty`，原生 `pdflatex` 在加载样式包时因 `File 'xurl.sty' not found` 停止（实况记录）。在仓库外临时目录放置仅用于测试的本地 `xurl` shim 后，`pdflatex` → `bibtex` → `pdflatex` ×2 全部退出码 0，无其他报错；仓库内未添加任何 shim 或 TeX 中间文件。
- **目视核验**：使用 `pdftoppm -png -r 150` 渲染首页、全部含图页（第 5、29、30 页）、关键表格页（第 27、28、31、32、33 页）与末页，逐页确认无重叠、无裁切、无公式溢出，临时 PNG 已删除。

---

## 5. 逐节页码导读（`main.pdf`，共 35 页，均经 `pdftotext` 逐页核准）

| 内容 | 页码 |
|---|---:|
| 标题、摘要 | 1 |
| 摘要续、信任边界框、目录开始 | 2 |
| 1 Introduction | 3–4 |
| 2 Error boxes, robust rankings, and local potential data | 4–8 |
| 2.1 Finite error boxes and exact affine comparison | 5 |
| 2.2 Isolated level-set localization | 7 |
| 2.3 Local potential-surface data | 8 |
| 3 Pillar A: local persistence, inertia, and barrier transfer | 8–13 |
| 3.1 Existence and uniqueness of the continued critical point | 8 |
| 3.2 Morse inertia and index-one persistence | 10 |
| 3.3 Value and barrier errors | 11 |
| 3.4 Sharp boundaries and counterexamples | 11–13 |
| 4 Pillar B: correlated error certification for catalysis | 13–21 |
| 4.1 OER: four-step overpotential certification | 13–15 |
| 4.2 Physical degree of rate control under correlated errors | 15–17 |
| 4.3 HER: two-path Volmer--Heyrovsky--Tafel sensitivity | 17–20 |
| 4.4 Post-hoc mean-absolute-error counterexamples | 20–21 |
| 5 End-to-end transfer from local potential surfaces to catalysts | 21–25 |
| 5.1 Free-energy decomposition and effective error | 21–22 |
| 5.2 OER transfer | 22–23 |
| 5.3 HER transfer | 23–24 |
| 5.4 Degree-of-rate-control transfer | 24–25 |
| 6 CPU benchmark: certification coverage and safety | 26–28 |
| 6.1 Provenance, protocol, and scope | 26 |
| 6.2 Coverage and accepted-set error | 26–28 |
| 7 Discussion: what is and is not certified | 27–28 |
| 8 Conclusion | 28 |
| 9 Formal Verification and Declaration Correspondence | 29–34 |
| 10 Code and data availability | 34 |
| References | 34–35 |

**图页码**：

| 图 | 内容 | 页码 |
|---|---|---:|
| Figure 1 | 端到端 A→B 误差传递架构与理论边界 | 5 |
| Figure 2 | 17 组 OER 氧化物 + 10 组 HER 金属 131,072 轮覆盖率与安全性对比 | 29 |
| Figure 3 | 反例与紧性几何（A4.3/A4.1、B3 孤立峰与 OER 平坦线段、B5 排序反转） | 30 |

**表页码**：

| 表 | 内容 | 页码 |
|---|---|---:|
| Table 1 | 四档 $\varepsilon$ 下统一 Lipschitz 与各任务的认证覆盖率 | 27 |
| Table 2 | $\varepsilon=0.10$ eV 下事后 MAE 与各任务的认证错误率/检出率 | 28 |
| Table 3 | Lean 4.36.0 模块架构、行数与公开定理计数 | 31 |
| Table 4 | 声明对照第 1 部分：误差盒、稳健排序、孤立峰、局部持久性 | 31 |
| Table 5 | 声明对照第 2 部分：OER 四步认证、物理 DRC、MAE 反例 | 32 |
| Table 6 | 声明对照第 3 部分：HER 两路径 VHT 敏感性与对偶反射 | 33 |
| Table 7 | 声明对照第 4 部分：自由能分解与端到端传递 | 33 |

---

## 6. 复现命令

```bash
# Lean 构建与公理审计（chemlib@v0.29.0 + FormalChem@v0.6.3 + Lean 4.36.0）
lake build FormalChemResearch.MLIPFaithfulness.Main FormalChemResearch.MLIPFaithfulness.Audit

# 仓库验证驱动（重建 Main + Audit 并核对全部 133 条公理报告）
python3 -B scripts/verify.py mlip-mechanism-faithfulness --in-tree-only

# 生成论文 PDF
(cd studies/mlip-mechanism-faithfulness/paper && "${TECTONIC:-tectonic}" -X compile main.tex)

# 从 JSON 证据重绘三张矢量图
python3 -B studies/mlip-mechanism-faithfulness/paper/figures/make_figures.py

# 复现 CPU 基准（0 GPU，numpy/scipy）
PYTHONPATH=studies/mlip-mechanism-faithfulness/tools \
python3 -B -m mlip_faithfulness.cli benchmark \
  --trials 131072 --seed 20261223 \
  --out studies/mlip-mechanism-faithfulness/evidence/benchmark_results.json
```

## 7. 相关文件

- 英文说明：[`README.md`](README.md)
- 工具说明：[`tools/README.md`](tools/README.md)
- Lean 源码：[`lean/FormalChemResearch/MLIPFaithfulness/`](../../lean/FormalChemResearch/MLIPFaithfulness/)
- 仓内出版物规范：[`templates/README.md`](../../templates/README.md)
