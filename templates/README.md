# FormalChem Research Series — 论文模板与图表样式

本目录是 FormalChem-Research v3.0 出版级统一排版与绘图的**唯一正本**：

- `formalchem-paper.sty` — 轻量、非侵入式 LaTeX 样式包（`tectonic` 与 TinyTeX `pdflatex` 双引擎兼容）；
- `formalchem_figstyle.py` — 共享 Matplotlib 出版级矢量绘图样式模块；
- `README.md` — 本操作手册（Wave 2 全部论文迁移与绘图代理的直接依据）。

每篇论文在 `studies/<slug>/paper/` 内**逐字节拷贝** `formalchem-paper.sty`（保证单篇 `paper/` 目录自包含、可独立投稿 arXiv）；`scripts/check_repo.py --require-v3-papers` 会校验 23 份副本与正本逐字节一致。**Wave 2 禁止修改 `templates/` 正本**，发现样式问题统一回报主控修订。

---

## 1. `formalchem-paper.sty` 契约

### 1.1 样式包接管的内容（论文不得重复定义）

| 项目 | 样式包行为 |
|---|---|
| 字体（默认） | 加载 `lmodern` + `microtype` |
| 字体（`[nofont]`） | 跳过 `lmodern`，保留 `microtype`（供 `newtxtext,newtxmath` 论文使用） |
| 编码 | 加载 `[T1]{fontenc}` |
| 版心 | `geometry`：`a4paper, margin=2.2cm, headheight=14pt, footskip=24pt` |
| 颜色 | 以 `[dvipsnames]` 加载 `xcolor`，定义统一色板 |
| 表格/图注/URL | `booktabs`、`array`、`tabularx`、`caption`（`font=small, labelfont=bf, skip=8pt`）、`xurl` |
| 图形 | `tikz`（加载 `arrows.meta,positioning,calc,shapes.geometric,backgrounds`，定义 `fcNode`/`fcBox`/`fcAccent`/`fcArrow`/`fcLabel`）、`tcolorbox`（`skins,breakable`） |
| 章节标题 | `titlesec`：section/subsection 为海军蓝无衬线粗体，subsubsection 为石板灰；兼容 `cleveref` 与 `\appendix` |
| 页眉页脚 | `fancyhdr`：首页 `plain`（仅居中页码、无眉线）；正文页左短标题、右 `FormalChem Research Series`、细灰横线、底居中页码 |
| 链接与 PDF 元数据 | `hyperref`：`colorlinks=true, linkcolor=fcNavy, citecolor=fcTeal, urlcolor=fcNavy, pdfauthor={FormalChem Collaboration}`，`pdftitle` 由 `\fcPaperMeta` 设置 |
| 首页视觉 | 顶部系列眉标（`FORMALCHEM RESEARCH SERIES · MACHINE-CHECKED CHEMISTRY` + 海军蓝细线 + 青色短线）、标题区、首页研究元信息条（Study slug · Domain · Verification level · Toolchain） |
| 信任边界框 | `\begin{fcVerificationBox}[可选标题] ... \end{fcVerificationBox}`（可跨页） |
| 断行代码路径 | `\fcCodepath{...}`（主宏）及 `\providecommand{\codepath}{...}`（`xurl` + `\ttfamily\small`）与 `\setlength{\emergencystretch}{3em}` |

统一色板（与 `formalchem_figstyle.py` 精确一致）：

| 名称 | Hex |
|---|---|
| `fcNavy` | `#1B365D` |
| `fcTeal` | `#1D6F8A` |
| `fcAmber` | `#B45309` |
| `fcCoral` | `#B91C1C` |
| `fcSlate` | `#475569` |
| `fcTint` | `#F4F7FA` |
| `fcRule` | `#CBD5E1` |

内置 TikZ 样式：`fcNode`（海军蓝细边白底圆角节点）、`fcBox`（浅底灰边框）、`fcAccent`（青色强调框）、`fcArrow`（石板灰细箭头）、`fcLabel`（小号无衬线标签）。

### 1.2 样式包明确不接管（论文保持原样）

- **不定义/不覆盖 `\newtheorem`**：各篇定理环境、编号方式（`\newtheorem*`、手工编号 `\namedthm` 等）全部保留；
- **不加载 `natbib`/`biblatex`**：各篇数字制或作者年份制引用样式全部保留；
- **不覆盖数学简写宏**：样式内辅助宏均以 `\fc...` 命名或 `\providecommand`，不触碰 `\R`、`\eps`、`\dd` 等论文宏。

### 1.3 Preamble 迁移规则（强制顺序）

1. **拷贝样式包**：
   ```bash
   cp templates/formalchem-paper.sty studies/<slug>/paper/formalchem-paper.sty
   ```
2. **删除与样式包冲突的重复加载**（否则在现代 LaTeX 内核下会静默保留旧选项、覆盖统一外观，或产生 option clash；注意检查同一行连写多条 `\usepackage` 的情况，如 `coulomb-hk-vrep/paper/main.tex` 第 8 行同行加载 `geometry` 与 `caption`，须拆开只删冲突包）：
   - `\usepackage[...]{geometry}`
   - `\usepackage[...]{xcolor}`（若论文在加载后立刻 `\definecolor` 自定义颜色，则把这组 `\definecolor` 移到样式包加载之后）
   - `\usepackage[...]{caption}`、`\usepackage[font=...,skip=...]{caption}` 及覆盖性的 `\captionsetup{...}`（如 `font=`、`skip=`、`width=`；仅保留必要的内容级设置）
   - `\usepackage{fancyhdr}` 以及论文自建的 `\pagestyle{fancy}` / `\fancyhf{}` / `\fancyhead` / `\fancyfoot` / `\renewcommand{\headrulewidth}` 块
   - `\usepackage[...]{hyperref}` 与论文自写的 `\hypersetup{...}`（把 `pdftitle`、`pdfsubject`、`pdfkeywords` 改由 `\fcPaperMeta` 传入）
   - `\usepackage{titlesec}` 与 `\titlespacing*` 覆盖（章节标题由样式包统一）
   - `\usepackage{lmodern}`（默认字体由样式包加载；`[nofont]` 论文原本就不应加载 `lmodern`）
   - `\usepackage{microtype}`、`\usepackage{xurl}`、`\usepackage{booktabs}`、`\usepackage{tikz}` 可删（样式包已加载）；若论文有自定义 `\usetikzlibrary{...}` 可保留
   - 论文自定义的 `\NewDocumentCommand{\codepath}` / `\newcommand{\codepath}`（如 `fancher-horowitz-tur/paper/main.tex`）：须删除以统一复用样式包的 `\codepath`（否则会报 `Command '\codepath' already defined`），或改用 `\fcCodepath`
   - 论文自定义的 `\renewcommand\section{\@startsection...}` / `\renewcommand\subsection{...}`（如 `coulomb-hk-vrep` 的紧凑章节 hack）须删除，以使用统一样式
   - 论文自设的 `\setlength{\emergencystretch}{...}` 须删除（样式包统一设为 `3em`）
3. **保持加载顺序**：
   ```latex
   % 1) 编码与字体包（newtxtext,newtxmath 等）或 natbib
   \usepackage[numbers,sort&compress]{natbib}   % 若论文使用 natbib（数字制或作者年份制均可）
   % 2) 样式包（newtx 论文必须加 [nofont]）
   \usepackage{formalchem-paper}                % 或 \usepackage[nofont]{formalchem-paper}
   % 3) cleveref 必须在样式包之后（样式包已加载 hyperref）
   \usepackage[nameinlink,capitalize,noabbrev]{cleveref}  % 若论文使用 cleveref
   % 4) 论文自己的 \newtheorem、数学宏、颜色定义（自定义 \definecolor 必须在样式包之后）
   ```
   - **`[nofont]` 用法**：使用 `newtxtext,newtxmath` 的论文（如 `coulomb-hk-vrep`、`electrocatalysis-limits`）必须写 `\usepackage[nofont]{formalchem-paper}`；其余论文用默认 `\usepackage{formalchem-paper}`。
   - **`subcaption` 用法**：`subcaption` 必须在 `caption` 之后加载，因此写在 `\usepackage{formalchem-paper}` 之后（如 `fancher-horowitz-tur`）。
   - `\pdfstringdefDisableCommands{...}`（如有）保留在样式包加载之后。
4. **调用 `\fcPaperMeta`**（在 preamble 中、`\begin{document}` 之前，位于 `\title`/`\author`/`\date` 附近）：
   ```latex
   \fcPaperMeta{
     slug=dynamic-electrocatalysis,
     domain=Dynamic electrocatalysis,
     level=Kernel-verified,
     shorttitle=Strict limits for pulsed electrocatalysis,
     pdftitle={Strict Limits and Design Rules for Pulsed Electrocatalysis: A Machine-Checked Envelope Theory from Pure-Potential No-Go to Capacitive Frequency Cutoffs},
     subject={Pulsed electrocatalysis; Lean 4; formal verification},
     keywords={pulsed electrocatalysis; Sabatier limit; Lean 4}
   }
   ```
   也支持多个花括号分组写法：`\fcPaperMeta{slug=...}{domain=...}{level=...}{shorttitle=...}{pdftitle=...}`。

   键说明：

   | 键 | 必填 | 含义 |
   |---|---|---|
   | `slug` | 是 | 研究目录名，显示于元信息条 `Study slug`（等宽字体） |
   | `domain` | 是 | 研究领域短语，显示于 `Domain`（建议 ≤ 28 字符，避免换行） |
   | `level` | 是 | 验证级别短语，显示于 `Verification level`（如 `Kernel-verified`、`Analytic proofs + kernel-checked certificates`） |
   | `shorttitle` | 建议 | 正文页眉左侧短标题（纯文本，建议 ≤ 55 字符；缺省回退到 `pdftitle`） |
   | `pdftitle` | 是 | PDF `Title` 元数据（纯文本，不得含 `$...$`、`\\` 或裸 `^`/`_`/`&`/`%`/`#`；若必须出现脱字符须用 `\string^`，或改写为纯 ASCII 文本并经 `pdfinfo` 核验零丢字；缺失会发 `\PackageWarning`） |
   | `lean` | 否 | 元信息条 `Toolchain`，默认 `Lean 4.36.0` |
   | `subject` | 否 | PDF `Subject` 元数据 |
   | `keywords` | 否 | PDF `Keywords` 元数据 |

   **注意**：
   - `pdftitle` 中若含逗号，必须用花括号包住整个值（`pdftitle={...}`）；编译后务必用 `pdfinfo main.pdf` 肉眼核对 `Title` 未被静默吞字符（例如 `2^(1/3)` 若不写 `2\string^(1/3)` 会被吞成 `2(1/3)`）。
   - **章节标题数学与 0 hyperref 警告**：凡 `\section` / `\subsection` / `\subsubsection` 标题中含数学公式（例如 `perdew-sun-exact-exchange/paper/main.tex` 中多处裸数学标题），必须用 `\texorpdfstring{$...$}{plain text}` 包裹，否则会产生 `Token not allowed in a PDF string` 警告。
5. **首页样式**：`\maketitle` 自动输出系列眉标、标题、作者、日期与元信息条，并自动使用 `plain` 页眉；论文中 `\maketitle` 之后的 `\thispagestyle{fancy}`（如 `electrocatalysis-limits`）须删除，否则首页会出现正文页眉。
6. **信任边界框**：在摘要后或结论处使用，例如：
   ```latex
   \begin{fcVerificationBox}[Trust boundary and scope of verification]
   The continuum proofs are analytic; the finite-dimensional spectral and
   algebraic certificates are kernel-checked in Lean~4.36.0 with zero
   \texttt{sorry}. Long identifiers such as \codepath{FixedWDAndSI1/all_N_si1}
   break cleanly.
   \end{fcVerificationBox}
   ```
   可选标题留空则只显示色条与浅底框。
7. **保留项**：标准署名 `FormalChem Collaboration`、首页项目脚注 `Keqin Hu (Oasis Era), hkq@lvzhou.tech`、论文自己的 `\title`/`\author`/`\date`、摘要、`\tableofcontents`、`\newtheorem`、`natbib`/`cleveref` 选项、`\bibliographystyle`/`\bibliography`（或手写 `thebibliography`）。

### 1.4 双引擎编译命令

```bash
# 发布主引擎（生成入库 main.pdf；确保 tectonic 在 PATH 中或通过 TECTONIC 指定）
cd studies/<slug>/paper
TECTONIC="${TECTONIC:-$(command -v tectonic)}"
"$TECTONIC" main.tex

# arXiv 兼容引擎（必须在临时副本目录中验证，避免 TeX 中间文件入库）
cd /path/to/temp/copy/paper
TINYTEX="${TINYTEX:-$(dirname "$(command -v pdflatex)")}"
if grep -q '\\bibliography{' main.tex; then
  "$TINYTEX/pdflatex" -interaction=nonstopmode main.tex
  "$TINYTEX/bibtex" main
  "$TINYTEX/pdflatex" -interaction=nonstopmode main.tex
  "$TINYTEX/pdflatex" -interaction=nonstopmode main.tex
else
  # 手写 thebibliography（如 coulomb-hk-vrep）：不强跑 bibtex；
  # 至少两遍 pdflatex，若末遍仍提示 Label(s) may have changed 再补一遍至收敛
  "$TINYTEX/pdflatex" -interaction=nonstopmode main.tex
  "$TINYTEX/pdflatex" -interaction=nonstopmode main.tex
  "$TINYTEX/pdflatex" -interaction=nonstopmode main.tex
fi
```

TinyTeX 最小安装可能缺少样式包依赖的宏包；若报 `File ... not found`，用
`tlmgr install tcolorbox titlesec fancyhdr xurl newtx pdfcol tikzfill xpatch xstring carlisle fontaxes oberdiek tex-gyre txfonts` 补齐。

验收标准：双引擎退出码 0、0 Error、0 Undefined citation/reference、0 hyperref 警告、0 Overfull `\hbox` > 5pt；`pdfinfo main.pdf` 的 `Title` 非空且准确、`Author` 含 `FormalChem Collaboration`。

### 1.5 快速自检清单（Wave 2 每篇交付前）

- [ ] `studies/<slug>/paper/formalchem-paper.sty` 与 `templates/formalchem-paper.sty` 逐字节一致；
- [ ] preamble 无重复 `geometry`/`xcolor`/`caption`/`fancyhdr`/`hyperref`/`titlesec`/`lmodern` 加载；
- [ ] `cleveref`（如有）在 `formalchem-paper` 之后；`[nofont]` 论文带 `[nofont]`；
- [ ] `\fcPaperMeta` 的 `slug`/`domain`/`level`/`shorttitle`/`pdftitle` 全部填写且 `pdftitle` 为纯文本；
- [ ] 信任边界摘要使用 `fcVerificationBox`；长 Lean 标识符/路径使用 `\codepath{...}`；章节标题数学已用 `\texorpdfstring` 包裹；
- [ ] `tectonic` 主编译与临时副本 `pdflatex` 兼容编译均通过；
- [ ] `pdfinfo` 确认 `Title`（零吞字）与 `Author`；
- [ ] 改动文本与生成的 PDF（`pdftotext`）零本机绝对路径泄漏；
- [ ] 用 `pdftoppm -png -r 150` 渲染首页、含图页与末页并目视检查无重叠、无裁切、无错位；
- [ ] 工作树内无 `.aux`/`.log`/`.out`/`.toc`/`.bbl`/`.blg`/`.fls`/`.fdb_latexmk` 等 TeX 中间文件。

---

## 2. `formalchem_figstyle.py` 用法

```python
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from formalchem_figstyle import (
    apply_formalchem_style, savefig_clean,
    PALETTE, COLORS, NAVY, TEAL, AMBER, CORAL, SLATE, TINT, RULE,
)

apply_formalchem_style()

fig, ax = plt.subplots(figsize=(3.4, 2.4))      # 单栏宽约 3.4 in，双栏约 6.9 in
ax.plot(x, y, color=PALETTE[0], label=r"$m(\tau)$")
ax.plot(x, z, color=PALETTE[1], label=r"criterion")
ax.set_xlabel(r"$\tau$")
ax.set_ylabel(r"$m(\tau)$")
ax.legend(loc="best")
savefig_clean(fig, "figures/my_figure.pdf")     # 矢量 PDF，tight bbox，pad_inches=0.05
plt.close(fig)
```

约定：

- 颜色一律取 `PALETTE[i]` 或 `COLORS["navy"]` 等命名色，**禁止**在论文绘图脚本中另写十六进制色值；
- 序列顺序 `PALETTE` 为色盲友好：`fcNavy → fcTeal → fcAmber → fcCoral → fcSlate → violet → deep green-teal → raspberry`；
- `apply_formalchem_style()` 设置：`pdf.fonttype=42`、`ps.fonttype=42`、无衬线正文 + STIX 数学、隐藏上/右坐标轴线、浅灰细网格、轴标签 9.5pt、刻度 8.5pt、图例 8.5pt、图例无边框；
- 输出图注字号由 LaTeX `caption` 统一（`font=small, labelfont=bf, skip=8pt`），图中文字不小于 8.5pt；
- 模块自测：`python3 templates/formalchem_figstyle.py`（在 `tempfile.TemporaryDirectory()` 中生成示例 PDF 并校验非空）。
