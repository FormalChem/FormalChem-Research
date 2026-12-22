# The Perdew–Sun Exact-Exchange Bound Suite (`F_x < 1.174`, `C / 2^(1/3) < 0.867`)

This directory archives the complete Lean 4.36.0 formalization suite (`Conjecture-PerdewSun-ExactExchangeBound`, domain `QuantumChemistry`, status `proved`) addressing the tight global bound conjectured by Perdew and Sun (2022) for the Kohn–Sham / Slater exact-exchange energy of a single spin channel.

It contains **two complementary Lean 4.36.0 formalization milestones** (both zero-`sorry`, zero-`native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

1. **Flagship Unconditional All-Rank & Compact-Operator Proof (`Stage7CClosure/` + `Stage7BridgeRepair/` + `SchurPSD/lean/`, standalone workspace — 5,237 modules, 122,460 audited declarations; the full closure is preserved in tag `v2.0-pre-cleanup-archive`, with `Stage7CClosure/TraceClass.lean` retained in the live tree):** proves unconditionally in the Lean 4.36.0 kernel that
   $$-E_x[\gamma] \le C \int_{\mathbb{R}^3} \rho(x)^{4/3}\,\mathrm{d}x, \qquad C < 1.09235112, \qquad \frac{C}{2^{1/3}} < 0.86699966 < 0.867, \qquad F_x = \frac{C}{C_{\mathrm{Dirac}}} < 1.17390748 < 1.174,$$
   closing **99.660%** of the gap from Lewin–Lieb–Seiringer ($1.2490$) to the Lane–Emden $n = 3$ constant $C_1 = 1.091817185786\ldots$, simultaneously for **every finite-rank Pauli 1-RDM, every countable-rank Pauli 1-RDM, every trace-class 1-RDM, and every compact or trace-class positive self-adjoint operator $0 \le T \le 1$ on $L^2(\mathbb{R}^3, \mathbb{C})$**.
   - **arXiv-ready manuscript:** [`studies/perdew-sun-exact-exchange/paper/main.pdf`](../../../studies/perdew-sun-exact-exchange/paper/main.pdf) ([`main.tex`](../../../studies/perdew-sun-exact-exchange/paper/main.tex), 25 pages).

2. **Root-Buildable Catalog Suite (`Sub120/`, `N2Bridge/`, `Core/`, `N2/` — 290 modules, 61 registered declarations in [`formalization.yaml`](../../../registry/formalization.yaml)):** archives the earlier scale-localized sine-window milestone ($C_{\mathrm{pol}} \le 1.1158556$, $F_x < 1.20$, breaking the additive-envelope barrier $\frac{3}{2}(\pi/6)^{1/3} \approx 1.208994$) and the exact three-dimensional two-electron Bloch-sphere identity and conditional radial transfer theorem (`N2Bridge/`).
   - **Earlier milestone manuscript:** superseded by the current compiled paper [`paper/main.pdf`](../../../studies/perdew-sun-exact-exchange/paper/main.pdf); the earlier draft is preserved in the tag `v2.0-pre-cleanup-archive`.

---

## Formal statement and normalizations

For a single spin channel in $\mathbb{R}^3$, let $0 \le T \le 1$ be any admissible fermionic one-body reduced density matrix on $L^2(\mathbb{R}^3, \mathbb{C})$ with integral kernel $\gamma(x,y) = \sum_n \nu_n \varphi_n(x)\overline{\varphi_n(y)}$ ($0 \le \nu_n \le 1$, orthonormal $\{\varphi_n\}$) and density $\rho(x) = \sum_n \nu_n |\varphi_n(x)|^2$. The Slater (Hartree–Fock) exact-exchange magnitude is
$$-E_x[\gamma] = \frac{1}{2} \iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{|\gamma(x,y)|^2}{|x-y|}\,\mathrm{d}x\,\mathrm{d}y,$$
and we seek universal upper bounds $-E_x[\gamma] \le C \int_{\mathbb{R}^3} \rho(x)^{4/3}\,\mathrm{d}x$. Relative to the Dirac exchange constant $C_{\mathrm{Dirac}} = \frac{3}{4}(6/\pi)^{1/3} \approx 0.9305257363$, a single-spin constant $C$ induces:
- the **spin-unpolarized (closed-shell) constant** $C / 2^{1/3}$ (Perdew–Sun 2022 Eq. (34) / Crisostomo et al. 2023 Eq. (36) decimal benchmark `0.867`);
- the **global exchange enhancement factor** $F_x = C / C_{\mathrm{Dirac}}$ (Perdew–Ruzsinszky–Sun–Burke 2014 / SCAN global comparison benchmark `1.174`).

Published general-density bounds lie above the additive-envelope barrier $\frac{3}{2}(\pi/6)^{1/3} \approx 1.2089940$: Lewin–Lieb–Seiringer (2022) give $C \le 1.2490$ and Ye Li (2026) gives $C \le 1.2097$.

---

## Formally Proved Results

### 1. Unconditional Global `F_x < 1.174` & `C / 2^(1/3) < 0.867` Across All Operator Classes (`Stage7CClosure/`)

Built on the 25-module analytic prerequisite chain (`SchurPSD/lean/` + `Stage7BridgeRepair/`, the latter archived in tag `v2.0-pre-cleanup-archive`) plus 5,212 `Stage7CClosure` modules (**5,237 Lean 4.36.0 modules**, **227,270 lines**, **122,460 audited declarations**, zero `sorry`/`admit`/custom `axiom`/`native_decide`/`ofReduceBool`/`trustCompiler`, axioms strictly `{propext, Classical.choice, Quot.sound}`):

- **Exact rational constant (`Stage7CClosure/Objective.lean`):**
  $$C = \frac{1088987767448256003590016516291247329005352527828459227}{996920996838686904677855295210258432000000000000000000} \approx 1.0923511199999999\ldots$$
  - `Stage7C.C_lt`: $C < 109235112 / 100000000 = 1.09235112$.
  - `Stage7C.targets.1`: $C / 2^{1/3} < 866999658503320374 / 10^{18} < 0.86699966 < 0.867$.
  - `Stage7C.targets.2`: $F_x = C / (\frac{3}{4}(6/\pi)^{1/3}) < 1173907477600585971 / 10^{18} < 1.17390748 < 1.174$.
- **Complete domain closure (`Stage7CClosure/Unconditional.lean`):** discharges all **133/133 temporal bands**, all **18,057/18,057 compact interior leaves** (`remaining = 0`), all **134/134 `TailChecks` slabs** (including direct tail decay at $U = 768$ from the isolated negative slowest Yukawa column $y_0 = 1/256$), and all **58 small-scale panels** ($t \le 2^{-25}$) via direct nonpositivity ($u \cdot \mathrm{complexResidual} \le 0$) and the 80-bit signed radial / radix-packed / variable-order Chebyshev–Lobatto kernel engine (exponential cutoff `64`), exporting:
  - `Stage7C.remaining_sign_unconditional`, `Stage7C.bridge_unconditional`, `Stage7C.reduced_slice_unconditional`;
  - `Stage7C.extended_exchange_unconditional`, `Stage7C.extended_unpolarized_unconditional` (zero-hypothesis `ℝ≥0∞` forms for every `FiniteRankRDM N`);
  - `Stage7C.exchange_unconditional`, `Stage7C.unpolarized_unconditional` (Bochner $L^{4/3}$ forms for every `FiniteRankRDM N`).
- **Countable-rank, trace-class, and compact-operator spectral extension (`Stage7CClosure/TraceClass.lean` & `UnconditionalTraceClass.lean`):** via finite-rank truncation, Cauchy–Schwarz + Fatou's lemma (explicitly handling Mathlib's `ENNReal.toReal ⊤ = 0` convention), an exact injective embedding `FiniteRankRDM.toCountableRankRDM`, and a Lean-proved spectral decomposition on `OrbitalL2 = Lp ℂ 2 volume`, exports all 9 unconditional declarations:
  - `Stage7C.countable_extended_exchange_unconditional` & `Stage7C.countable_extended_unpolarized_unconditional` (zero-hypothesis `ℝ≥0∞` bounds for every `CountableRankRDM`);
  - `Stage7C.countable_exchange_unconditional` & `Stage7C.countable_unpolarized_unconditional` (Bochner bounds for `CountableRankRDM` with explicit `∀ᵐ x, countableDensity γ x < ⊤`);
  - `Stage7C.traceClass_exchange_unconditional` & `Stage7C.traceClass_unpolarized_unconditional` (Bochner bounds for every `TraceClassRDM`, discharging a.e. finiteness automatically);
  - `Stage7C.compact_operator_exchange_unconditional` (spectral representation + `ℝ≥0∞` bounds for every compact positive self-adjoint $0 \le T \le 1$ on $L^2(\mathbb{R}^3, \mathbb{C})$);
  - `Stage7C.traceClass_operator_exchange_unconditional` (spectral representation + `ℝ≥0∞` and Bochner bounds for every trace-class positive self-adjoint $0 \le T \le 1$ on $L^2(\mathbb{R}^3, \mathbb{C})$).

### 2. Earlier Root-Buildable Milestones (`Sub120/` & `N2Bridge/`, registered in `formalization.yaml`)

1. **Slater Exchange Bound Below the Negative-Correlation Barrier (`Sub120/`, 234 modules, 7 registered theorems in `Sub120/Sub120MainBound.lean`):**
   - Polarized bound: $-E_X[\Phi] \le \frac{2789639}{2500000}\int \rho^{4/3} = 1.1158556\int\rho^{4/3}$ (`PerdewSunFx.Sub120.slater_exchange_bound_polarized_11159`).
   - Enhancement factor: $F_x \le \frac{2997917}{2500000} = 1.1991668 < \frac{6}{5} = 1.20$ (`slater_exchange_enhancement_factor_11992`, `slater_exchange_enhancement_factor_lt_120`).
   - Closed-shell unpolarized bound: $2(-E_X[\Phi]) \le \frac{1107069}{1250000}\int(2\rho_\uparrow)^{4/3} = 0.8856552\int(2\rho_\uparrow)^{4/3}$ (`slater_exchange_bound_unpolarized_08857`).
   - Explicit comparisons against the earlier signed bound (`1.1396978`) and the additive-envelope barrier $\frac{3}{2}(\pi/6)^{1/3} = 1.2089940$.
2. **Exact Two-Electron Radial Transfer (`N2Bridge/`, 18 modules, 54 registered theorems):**
   - Exact monopole-plus-spin identity `PerdewSunFx.N2.n2_radial_exchange_monopole_split`: $-E_X[\Phi] = \frac{1}{2}N[\rho] + \frac{1}{2}\sum_{\alpha=1}^{3} D[\rho n_\alpha]$.
   - Sharp $\mathbb{S}^2$ dipole bounds (`shellSpinIntegral_le_monopole_dipole`, `sphereArea_coulomb_L2_dipole`).
   - Conditional radial transfer theorem (`radialSlaterN2_bound`, `radialSlaterN2_deficit` with spin deficit $\kappa_{\mathrm{Lean}} = 1/1000$): under radial symmetry, `FiniteCoulomb (density φ)`, $\rho^{4/3} \in L^1$, $C \ge 27/25$, and `OneElectronRadialCoulombBound C`, proves $-E_X[\Phi] \le C\int\rho^{4/3} - \frac{1}{1000} J_{\mathrm{nonrad}}$.
3. **Supporting Frozen Baseline (`SchurPSD/lean/PerdewSunSchurPSD/`, 34 modules):**
   - Earlier real-coefficient Gaussian–Mellin kernel bound $C \le 1.141033081649$ (`M1MellinCertified.lean`), uniform-density M2 bound $C \le 1.038715$, low-contrast density subclass theorem, and formalized method-obstruction theorems.

---

## Trust Boundaries and Open Scope

We keep verification tiers strictly separate and never conflate non-Lean records with Lean theorems:

- **Lean 4.36.0 kernel-verified (`Stage7CClosure/`):** $C < 1.09235112$, $C/2^{1/3} < 0.86699966 < 0.867$, $F_x < 1.17390748 < 1.174$ across all finite-rank, countable-rank, trace-class, and compact self-adjoint $0 \le T \le 1$ 1-RDMs (`5,237` modules, `122,460` declarations, standard axioms only).
- **Lean 4.36.0 kernel-verified (`Sub120/` + `N2Bridge/`):** earlier finite-rank sine-window bound $C \le 1.1158556$ ($F_x < 1.20$) and conditional $N = 2$ radial transfer theorem (`290` root-buildable modules, `61` registered declarations).
- **Non-Lean numerical records (NOT kernel-checked in Lean):**
  - `SchurPSD/stage6_track_6a_break_0867/`: a 66-block complex Hermitian certificate verified via x86-64 SSE2 directed-rounding C++17 interval arithmetic + 192-bit `Arb`, reaching $C \le 1.0922910773$ ($C/2^{1/3} \le 0.8669520026$, $F_x \le 1.173843$).
  - `certificates/record_cert.json`: earlier 14-channel exact-rational (`fractions.Fraction`) search record reaching $C \le 1.1094715$ ($F_x \le 1.1923061$).
  - Independent finite variational and quantum-chemistry (`PySCF`) searches approach $C_1$ from below without exceeding $C_1$; they provide lower-bound diagnostics only.
- **What remains open:**
  1. **Sharp attainment at the Lane–Emden $n = 3$ constant $C_1 = 1.091817185786\ldots$** (remaining gap $\approx 5.34 \times 10^{-4}$ in $C$ from the Lean-certified constant).
  2. **The pointwise local SCAN enhancement inequality $F_x(\mathbf{r}) \le 1.174$** (logically distinct from global integral exchange bounds).
  3. **The many-body indirect Coulomb Lieb–Oxford constant $C_{\mathrm{LO}}$** (this suite proves the Kohn–Sham / Slater / 1-RDM exact-exchange constant).

---

## Directory Layout

| Path | Contents | Modules | Build Mode |
|---|---|---:|---|
| [`Stage7CClosure/`](../../../studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure/) | Unconditional `F_x < 1.174` / `C/2^(1/3) < 0.867` closure (37-block complex Laguerre–Mellin + Yukawa cert, 133/133 bands, 18,057/18,057 leaves, 80-bit Lobatto engine, `TraceClass.lean`, `UnconditionalTraceClass.lean`); the live tree retains `TraceClass.lean` and the full 5,237-module closure is preserved in tag `v2.0-pre-cleanup-archive` | 5,212 | Archived; standalone (`verify.py` in tag) |
| `Stage7BridgeRepair/` | Repaired analytic bridge (`S7DirectTailDecay`, `S7SmallScaleSplit`, `S7Assembly`); archived in tag `v2.0-pre-cleanup-archive` | 3 | Superseded prerequisite |
| [`SchurPSD/`](../../../studies/perdew-sun-exact-exchange/workspaces/SchurPSD/lean/) | 48-module standalone Lean workspace (`lean/PerdewSunSchurPSD/` 34-module baseline + `lean/PerdewSunSchurPSD6/` 14-module complex analytic bridge; 22 modules in `Stage7CClosure` transitive base) + non-Lean C++17/`Arb` certificates and report | 48 | Standalone / Prerequisite |
| [`Sub120/`](Sub120/) | Earlier 5-channel sine-window `F_x < 1.20` formalization (7 registered theorems) | 234 | Root `lake build` |
| [`N2Bridge/`](N2Bridge/) | Two-electron Bloch-sphere identity and conditional radial transfer theorem (54 registered theorems) | 18 | Root `lake build` |
| [`Core/`](Core/) & [`N2/`](N2/) | Shared radial analyser and $N=2$ supporting machinery + `Main.lean` | 38 | Root `lake build` |
| [`certificates/`](../../../studies/perdew-sun-exact-exchange/evidence/certificates/) | Earlier `Sub120/` and exact-rational numerical records | — | Data |
| [`paper/`](../../../studies/perdew-sun-exact-exchange/paper/) | Preserved companion manuscript for the earlier `Sub120/` ($F_x < 1.20$) and `N2Bridge/` milestone | — | LaTeX source |

---

## Reproduction & Verification

### Full unconditional `F_x < 1.174` & `C / 2^(1/3) < 0.867` audit (`Stage7CClosure/`, archived)

The full 5,237-module Stage 7C closure and its verifier are preserved in the immutable tag `v2.0-pre-cleanup-archive`. From a checkout of that tag with Lean `v4.36.0` and prebuilt Mathlib `v4.36.0` in `.lake/packages/`:

```bash
git checkout v2.0-pre-cleanup-archive
cd studies/perdew-sun-exact-exchange/workspaces/Stage7CClosure
python3 -B verify.py ../../../../.lake/packages -j 32
```

This performs a clean static scan, dependency-ordered cold kernel build of all **5,237 modules** (`-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`), and exhaustive `Lean.collectAxioms` audit across all **122,460 declarations**. Measured pure-CPU cold-rebuild envelope on 32 cores: `~2.7 hours` (`9,802 s` wall time, peak per-process RSS `10.81 GiB` for the `5,235`-module finite-rank closure; incremental compile of `TraceClass.lean` + `UnconditionalTraceClass.lean` + axiom audit takes `~42 s` on 1 core).

### Earlier root-buildable `Sub120/` + `N2Bridge/` suite

From the repository root:

```bash
lake build Conjectures.PerdewSunFx.Main
python3 -B scripts/check_statement_hashes.py
```

---

## References

- E. H. Lieb, *A lower bound for Coulomb energies*, Phys. Lett. A **70** (1979), 444–446.
- E. H. Lieb and S. Oxford, *Improved lower bound on the indirect Coulomb energy*, Int. J. Quantum Chem. **19** (1981), 427–439.
- G. K.-L. Chan and N. C. Handy, *Optimized Lieb–Oxford bound for the exchange-correlation energy*, Phys. Rev. A **59** (1999), 3075–3077.
- J. P. Perdew, A. Ruzsinszky, J. Sun, and K. Burke, *Gedanken densities and exact constraints in density functional theory*, J. Chem. Phys. **140** (2014), 18A533.
- J. Sun, A. Ruzsinszky, and J. P. Perdew, *Strongly constrained and appropriately normed semilocal density functional*, Phys. Rev. Lett. **115** (2015), 036402.
- M. Lewin, E. H. Lieb, and R. Seiringer, *Improved Lieb–Oxford bound on the indirect and exchange energies*, Lett. Math. Phys. **112** (2022), 92 ([arXiv:2203.12473](https://arxiv.org/abs/2203.12473)).
- J. P. Perdew and J. Sun, *The Lieb–Oxford lower bounds on the Coulomb energy, their importance to electron density functional theory, and a conjectured tight bound on exchange*, in *The Physics and Mathematics of Elliott Lieb*, vol. II, EMS Press (2022), 165–178 ([arXiv:2206.09974](https://arxiv.org/abs/2206.09974)).
- S. Crisostomo et al., *Seven useful questions in density functional theory*, Lett. Math. Phys. **113** (2023), 42 ([arXiv:2207.05794](https://arxiv.org/abs/2207.05794)).
- Y. Li, *Improvement on the Lieb–Oxford Bound*, Phys. Rev. A **114** (2026), 062811.

## Attribution & License

FormalChem Collaboration (project initiation, supervision, verification review, and full scholarly responsibility: Keqin Hu, `Oasis Era`, `hkq@lvzhou.tech`; developed with AI assistance from Claude, Gemini, and GPT). Released under the [Apache-2.0](../../../LICENSE) license.
