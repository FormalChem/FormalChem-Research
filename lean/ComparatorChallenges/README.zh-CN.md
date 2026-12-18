# Comparator 挑战

> 中文译本，对应英文 [`ComparatorChallenges/README.md`](README.md)，以英文版为准。
> 同步标记：与英文页同提交维护。

面向 FormalChem 头条结论的最小导入、自包含 Lean 4 陈述目标，参考 `openai/math` 中的 comparator challenges。

> **当前状态：** 共八份挑战。一份已证——[`ComplexBalancedGAC.lean`](ComplexBalancedGAC.lean)，登记条目 `M1-GAC-Comparator`，其声明为 `comparator_globalAttractor`，经 [`lean/Papers/ComplexBalancedGAC/ComparatorAdapter.lean`](../Papers/ComplexBalancedGAC/ComparatorAdapter.lean) 在 `standard_only` 公理下 `proved`。另七份为 `statement_audited`：每份以一个已证见证对应一个尚未证明的一般命题，经独立审查并固定在 [`registry/statement_hashes.json`](../../registry/statement_hashes.json) 中，一般命题本身在仓内尚无证明。

| 挑战 | 域 | 陈述要求什么 | Lean 声明 |
|---|---|---|---|
| [`CoulsonRushbrooke.lean`](CoulsonRushbrooke.lean) | `Structure` | 对对角块为零、跨部键级非负的二分 Hückel 矩阵，$P(-\lambda) = (-1)^{p+q}P(\lambda)$，且每个特征值 $\lambda$ 都有 $-\lambda$ 与之镜像 | `AlternantPairing`, `alternantPairing_witness` |
| [`OnsagerReciprocity.lean`](OnsagerReciprocity.lean) | `Thermodynamics` | 细致平衡处，线性化质量作用 Jacobian 经正对角加权后对称 | `Reciprocity`, `reciprocity_witness` |
| [`BrillouinStationarity.lean`](BrillouinStationarity.lean) | `QuantumChemistry` | 对对称的 $F$ 与正交占据投影 $P$，在任意反对称旋转生成元下的驻值性推出 $(1-P)FP = 0$ | `FockProjectorStationarity`, `fockProjectorStationarity_witness` |
| [`OneDIsingCorrelation.lean`](OneDIsingCorrelation.lean) | `StatisticalMechanics` | 有限开边界 Ising 链、至少一条键、均匀近邻耦合 $J$、外场为零且 $\beta > 0$ 时，对 $i \le j$ 有 $\langle\sigma_i\sigma_j\rangle = \tanh(\beta J)^{j-i}$ | `CorrelationDecay`, `correlationDecay_witness` |
| [`FloryHugginsSpinodal.lean`](FloryHugginsSpinodal.lean) | `PolymerAndSoftMatter` | 在单形上驻值且切空间 Hessian 正定，是严格局部极小的充分条件 | `SpinodalCriterion`, `spinodalCriterion_witness` |
| [`NernstPlanckEquilibrium.lean`](NernstPlanckEquilibrium.lean) | `Electrochemistry` | 在一维电池中，单一物种的零通量微分方程推出 Boltzmann 浓度分布 $c(x) = c(0)\,e^{-\kappa z(\phi(x)-\phi(0))}$ | `ZeroFluxEquilibrium`, `zeroFluxEquilibrium_witness` |
| [`GaleNikaidoInjectivity.lean`](GaleNikaidoInjectivity.lean) | `Kinetics` | 若速率常数严格为正，且质量作用速度场的 Jacobian 在整个正正交象限内均为 P-矩阵，则该场在该象限内单射 | `InjectivityCriterion`, `injectivityCriterion_witness` |

## 为什么要这个目录

大型形式化库会积累辅助模块、战术与领域抽象。它们便于证明，却不利于审计：想弄清"究竟断言了什么"的读者，不该被迫从库的内部反推。

因此，comparator 挑战是一个尽可能少机械装置的单文件陈述。审稿人可以直接读它，独立的证明者——人或自动工具——可以针对同一个 Lean 类型签名提交替代证明。

## 规范

每个挑战位于 `lean/ComparatorChallenges/<ChallengeSlug>/`，或作为独立的 `lean/ComparatorChallenges/<ChallengeSlug>.lean`（Lean 模块名 `ComparatorChallenges.<ChallengeSlug>`）。

1. **最小导入。** 只用 Lean core 与 Mathlib，以及（确实必要时的）零公理的、经审计的 `Chemlib` 定义。不得含证明工程辅助、自定义战术或非标准公理。
2. **显式物理假设。** 每个经验或范围假设（质量作用、Butler–Volmer 动力学、位点守恒、平均场相互作用、理想溶液化学势）都以类型化参数或假设结构出现在挑战签名中。解答必须在完全相同的全称陈述上成立，不得加强假设或特化参数。
3. **零 `sorry` 解答。** 每个被主张的解答都在挑战陈述下零 `sorry` 编译。挑战文件可以包含已证见证；一般命题的证明放在独立文件中。独立的语义审计记录只读归档于 [`../../docs/AUDIT_ARCHIVE.md`](../../docs/AUDIT_ARCHIVE.md)。

`autoImplicit = false` 与 `relaxedAutoImplicit = false` 在 `lakefile.toml` 中全项目设置，所以挑战里的未绑定标识符会报错，而不是被悄悄泛化。

## 验证

本仓提供三个自洽的验证入口，均不需要外部 CI 脚手架。

1. **内核编译。** 每个挑战在本仓锁定的工具链下编译：

   ```bash
   lake build ComparatorChallenges.<ModuleName>
   ```

   Lean 内核逐条核对证明与陈述类型。挑战文件使用最小导入（Lean core 与 Mathlib，以及在确实必要时经审计的 `chemlib` 定义），不含项目自定义战术。

2. **声明锁。** 受审计的陈述源码以哈希锁定于 [`../../registry/statement_hashes.json`](../../registry/statement_hashes.json)，用于确认仓内陈述与受审计版本逐字节一致：

   ```bash
   python3 -B scripts/check_statement_hashes.py
   ```

   逐文件打印一行，仅当全部摘要一致时退出码为 `0`。

3. **审计归档。** 独立双盲语义审计记录只读归档于 [`../../docs/AUDIT_ARCHIVE.md`](../../docs/AUDIT_ARCHIVE.md)，含双方裁决与保守的联合裁决。

七个 `statement_audited` 挑战将一个未证的一般命题与一个已证见证配对；声明锁与审计归档都不为一般命题提供证明，因为本仓并无该证明。

## 与完整库的关系

挑战是从论文形式化写出的，而不是反过来：`M1-GAC-Comparator` 由论文套件中的 `ComparatorAdapter.lean` 消解，内核审计的正是该适配器。目录描述的是元数据与已登记定理集合——条目 ID、域、路径、状态、公理配置与声明——而不是两个 Lean 签名的定义等价性。想要最强保证的读者应直接对读两份陈述；与外部 `comparator` 式检查工具的定义性签名比较不在本归档提供。
