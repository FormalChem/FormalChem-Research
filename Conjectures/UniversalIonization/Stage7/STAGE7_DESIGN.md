# Stage 7 Technical Design Specification (v3) — W4-2 (Atomic Ionization Conjecture)

> **Baseline Commit**: `46014e9213ff43973607304d55d6470dc1daea5f` (Stage 6 + Stage 6B dual-signed-off baseline: `332` `.lean` sources / `329` compiled main `.olean`s / `92` `Unconditional/` modules / `40` audited headline theorems / `23` explicit verbatim `example` assertions / `0` forbidden tokens / `0` nonstandard axioms).
> **Scope Calibration**: Stage 7 commits all of its Lean 4 formalization capacity to **four positive proof tracks** (7A, 7B-1, 7B-2B, 7B-2C), retaining the standalone refutation/obstruction probes (7B-2A universal radial-weight ceiling and 7B-3 $\mathrm{Be}^{2-}$ interior counterexample) as non-Lean probe records without opening a standalone refutation Lean track.

---

## 0. Hard Invariants & Freeze Boundary

### 0.1 Frozen Baseline Files (ZERO Edits Allowed)
The following assets from baseline `46014e9213ff43973607304d55d6470dc1daea5f` are **100% frozen** throughout Stage 7:
- All **332** baseline `.lean` files under `Conjectures/UniversalIonization/Stage7/lean/` (329 main + 3 prototypes `Li5Fast{Core,Sound,Proto}.lean`);
- `Conjectures/UniversalIonization/Stage7/scripts/build_real_hamiltonian.py`;
- `Conjectures/UniversalIonization/Stage7/scripts/build_unconditional.py` (`ALLOWED = {"RealHamiltonian", "HeliumDianion", "HeliumSharp", "LithiumDianion", "SecondPeriod", "Universal", "Unconditional"}` admits **every** Stage 7 Lean module with zero edits because no Stage 7 Lean module imports `W4Ionization.Obstructions.*`);
- `lean-toolchain` (Lean 4.34.1), `lakefile.toml`, `lake-manifest.json`;
- No external Lean packages (`leanprover-sos` Lean 4.33.1 / `leancert` Lean 4.36.0) are added to `lakefile.toml`.

### 0.2 Verification, Build & Resource Red Lines
1. **Zero Forbidden Constructs**: Every new `.lean` file MUST contain zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `unsafe`, `opaque`, or `partial`, and compile with `-DwarningAsError=true` (`0` warnings).
2. **Axiom Rules (Exact Distinction)**:
   - Every audited Mathlib/Unconditional Lean declaration MUST have transitive axioms `⊆ [propext, Classical.choice, Quot.sound]`.
   - Pure `import Init` `Nat`/`Int`-only kernel checkers (`RealLi7{Trial,Band,High}Arithmetic`, `RealHPS7WaveCore`, `RealHPS7WaveData`, `RealHPS7WaveShard00..23`) MUST depend ONLY on `[]` or `[propext]`.
   - Pure `import Init` `Rat`-based rational witness tables (`RealHPS7FiniteWitness`, mirroring `Virial` in `spec_summary.json`) are permitted standard axioms `⊆ [propext, Classical.choice, Quot.sound]`.
4. **Hard Single-Process Memory Limits (Binary Units Throughout)**: Every individual `.lean` module MUST compile under **`RssAnon < 4.0 GiB`** (`4,194,304 KiB`) and **`VmHWM < 11.0 GiB`** (`11,534,336 KiB`). Every analytical module is scoped to **`≤ 950` LOC**; large arithmetic/certificate tables are sharded into pure `import Init` files under `< 2.0 GiB RssAnon`.
5. **No Personal Paths / No Bytecode**: All Python scripts run with `PYTHONDONTWRITEBYTECODE=1 python3 -B` (zero `__pycache__`), using `Path(__file__).resolve()` instead of personal absolute paths.


## 1. Wave 0 / Wave 0.5 Evidence Triage & Honest Verification Boundary

### 1.1 Stage 7 Track Triage Summary (4 Positive Lean Tracks + 2 Non-Lean Probe Records)

| Track | Scientific Target | Wave 0 / 0.5 Verdict | Verified Probe Evidence vs `not_run` Boundary | Stage 7 Scope |
|---|---|---|---|---|
| **7B-2C** | **Upgraded All-$Z$ & Finite-$Z$ Bound**: $N_c(Z) < \frac{200000}{189667}Z + \frac{6285333}{1000000}Z^{1/3}$, Virial/ball $\frac{1084899}{200000}Z^{1/3}$, $N_c(73)\le 97$, $N_c(118)\le 148$ | **GO** | `probes/stage7_universal_probe/spec_summary.json`: **Verified in `/tmp` Lean**: `UniformSpec.calibrated` & `UniformSpec.nonbinding` (147 terms / 2,487 cells / 385,485 transitions), 236-row `Virial` rational witness (`15.8 s`, `257.4 MiB RssAnon`), conditional `UniformSpec.ball` & `ChargeSpec.charge73/118`. **`not_run`**: pure-`Init` 24-shard rewrite (eliminating the `10.43 GiB RssAnon / 16.52 GiB VmHWM` 10-shard spike), `BallComparison` & `MomentLimit` continuum proofs | **Formalize in Lean 4 (35 modules, Waves 1–2)** |
| **7A** | **Unconditional Pure-Kernel $N_c(2)=2$ ($\mathrm{He}^-$ Exclusion)**: `real_he_excited_lower` ($\mu=-35/16$), `real_he_spatial_gap` ($\mu-E\ge 5/7$), `real_he_ionization_bound_le_two`, `real_he_exact_Nc_eq_two` | **GO** | `probes/stage7_he3_coercivity_probe/summary.json`: **Verified**: Part A Schur slack `1/225`, $\mu-E-5/7 \ge \frac{13567497754837}{7\times 10^{15}}$; Part B all scalar margins strictly positive (`η` excess `>1/200` by `2.16\times 10^{-3}`, simplified `(7.6)` slack `6713/96000`, gradient `43/5000 > 1/200`); 63 target signatures elaborated with local helper symbols & conditional `exact_of_strict` kernel-checked. **`not_run`**: unconditional continuum Lean proofs & per-module resource runs | **Formalize in Lean 4 (63 modules, Waves 1–3; shares 19-module spine with 7B-1)** |
| **7B-1** | **Unconditional Pure-Kernel Exact $N_c(3)=4$**: `real_li_three_lower` ($-\frac{14991}{2000} \le E(3,3)$, `+1.520 mHa` margin above $-\frac{374851}{50000}$), `real_li_exact_Nc_eq_four` | **GO** | `probes/stage7_li3_lower_probe/compress_summary.json`: **Verified in `/tmp` Lean** (pure `Init`, 0 axioms): 55-term `Li⁺` Hylleraas (`3.90 s`, `370 MiB RssAnon`), 152-node tridiag+rank-1 radial (`2.05 s`, `126 MiB`), 54-node tridiag non-radial (`0.93 s`, `69 MiB`) — **6.88 s total**; `transcendental_bounds`, `scalar_minimum`, `lower_of_form`, `exact_of_form` kernel-checked; bare gap `-45/8` only. **`not_run`**: continuum Lean proofs, matrix soundness, Arb-to-Lean interval replay | **Formalize in Lean 4 (29 incremental modules on shared spine, Waves 1–3)** |
| **7B-2B** | **Unconditional Asymptotic Neutrality**: `real_asymptotic_neutrality_sublinear` ($\forall Z\ge 1, \forall N > Z + 180 Z^{8/9}$, $E(Z,N)=E(Z,N-1)\wedge\neg\mathrm{HasEigenLeThreshold}\ Z\ N$) | **GO** | `probes/stage7_universal_probe/spec_summary.json`: **Verified in `/tmp` Lean**: `ScreeningSpec.{smallNat,ground,iterate,scalar,fromAnalytic}`, `RotationSpec.strong`, `CoulombSpec.{laplace,gaussian,hfDiagonal,antisymmetric,endpoint,heatConstant,positive}`. **`not_run`**: analytic estimates (`SliceContract`..`FarComparison`) proving the `Estimates` hypothesis of `fromAnalytic` | **Formalize in Lean 4 (29 modules, Waves 1–3)** |
| **7B-2A** | Universal Non-Power Radial-Weight Ceiling, scoped to the discrete shell convolution and finite-shell envelope ($\kappa_f \le 9513/10000$; hence $1/\kappa_f \ge 10000/9513$ whenever $\kappa_f > 0$) | **Offline Probe Complete (Non-Lean)** | `probes/stage7_universal_probe/spec_summary.json`: 95-coefficient pure-`Init` convolution verified (`19.9 s`, `565.4 MiB RssAnon`, `[propext]`); 97 shell bounds (`27` radial + `70` polar) passed `/tmp` Lean (`9.08 GiB RssAnon / 15.18 GiB VmHWM`). Kept as a non-Lean probe record rather than a standalone Lean track | **Document as certified probe obstruction in `REPORT.md` & `paper/main.tex` (0 Lean modules)** |
| **7B-3** | $\mathrm{Be}^{2-}$ ($Z=4, N=6$) Unconditional $N_c(4)\le 5$ | **NO-GO** | `probes/stage7_be2m_probe/summary.json`: full-space deficit reduced `0.130 → 0.1095 Ha` (`-219/2000 ≤ E(4,6)-E(4,5) ≤ 0`), `k=0..3` positive, `k=4..6` negative (`-0.0532, -0.0286, -0.1172 Ha`), positive-measure interior counterexample (`-1.210574742`) refuting scaled `Li5` screening | **Do NOT attempt Lean $N_c(4)\le 5$; document honestly in `REPORT.md` & `paper/main.tex` (0 Lean modules)** |

### 1.2 Runtime Pruning Policy
Stage 7 concentrates 100% of Lean implementation capacity on the four positive proof tracks above (`156` new Lean modules total). No standalone counterexample Lean track is opened. During Waves 1–3, if an internal intermediate strengthening lemma stalls, the worker immediately runs an exact rational/Arb check to test whether the intermediate constant is tight or false (never mistaking floating-point error for a counterexample), pruning or adjusting parameters cleanly rather than grinding blindly. Already-completed offline refutations (7A `1s,2s,2p`-only rank `< 26` obstruction & bare `-5/2` failure in Liang §5; 7B-1 bare pair / 24-CSF radial Temple variance failures; 7B-2A universal radial-weight ceiling `9513/10000` & large-$s$ $\kappa_s \to 1/2$; 7B-3 scaled-`Li5` interior counterexample `-1.210574742`) are documented transparently as non-Lean probe results in `REPORT.md` and `paper/main.tex`.

---

## 2. Track 7B-2C — Upgraded All-$Z$ Dictionary ($\kappa = 189667/200000$) & Virial/Ball Finite-$Z$ Bounds

### 2.1 Mathematical Formulation & Pure-`Init` 24-Shard RAM Fix
- **Source Data**: `probes/stage7_universal_probe/{candidate.py,finite.py,spec_kernel.py,spec_uniform.py,spec_finite.py,spec_summary.json}`.
- **Upgraded 4-Channel Certificate (`s = 4.45`)**:
  - 147 dictionary terms, 155 waves, 930 rotations, 2,487 cells, 385,485 transitions → proves `β_{3D}(89/20) ≥ 189667/200000` (`0.948335`), yielding:
    $$N_c(Z) < \frac{200000}{189667} Z + \frac{6285333}{1000000} Z^{1/3}.$$
- **Mandatory RAM Fix (Eliminating `10.43 GiB RssAnon / 16.52 GiB VmHWM`)**:
  In `spec_summary.json`, evaluating Mathlib-dependent `FourChannel.checkWaveCert_sound` across 10 shards peaked at `10,931,656 KiB` (`10.43 GiB`) `RssAnon` and `17,326,488 KiB` (`16.52 GiB`) `VmHWM`, violating §0.2's `4.0 GiB / 11.0 GiB` limits. We mirror Stage 5's `Li5PureCore`/`Li5PureSound` pattern:
  1. `RealHPS7WaveCore.lean` (**pure `import Init`**, ~620 LOC): includes a self-contained exact unreduced integer-fraction layer (`structure Q` with `pos : 0 < d`, `Add`/`Mul`/`Div`, intentionally omitting gcd reduction and isomorphic to `Li5PureCore.Q`) plus `checkWaveCell` / `checkWavePart` mirroring `Universal/FourChannelArith.lean`'s `fourResidualTerms` & `checkWaveGrid` with zero Mathlib import (`[propext]` or `[]`).
  2. `RealHPS7WaveData.lean` (**pure `import Init`**, ~380 LOC): encodes the 147 dictionary terms, 155 waves, and 930 rotations in `Q`.
  3. **24 balanced pure-`Init` shards** `RealHPS7WaveShard00.lean` .. `RealHPS7WaveShard23.lean` (~160 LOC each, ~16k transitions per shard, `decide +kernel`, zero Mathlib): keeps EVERY shard strictly under `< 2.0 GiB RssAnon`, `< 3.5 GiB VmHWM`, `< 45 s`, axioms `⊆ [propext]`.
  4. `RealHPS7WaveSound.lean` (~420 LOC): Mathlib bridge proving `RealHPS7WaveCore.checkPart = true →` `Universal.FourChannel` cell soundness across all 24 shards → `beta3D (89 / 20) ≥ 189667 / 200000`.
  5. `RealHPS7Calibrated.lean` (~160 LOC): connects `beta3D_s445_v2` to `W4Ionization.Unconditional.real_hps_meanfield` & `hps_cutoff_with`.
- **Uniform-Ball Virial Upgrade & Finite-$Z$ Bounds (`1 ≤ Z ≤ 118`)**:
  - Cross-track dependency (explicitly ordered in Wave 2 after Wave 1 `WP-7B2B-1`): `RealHPS7BallComparison` imports `RealSublinearGaussian` and `RealSublinearSmear` from Wave 1 `WP-7B2B-1` to prove the uniform-ball potential comparison (`c = 997690/2146689`, `e = 3146689/4293378`, sharpening the $Z^{1/3}$ coefficient to `1084899/200000 = 5.424495`).
  - `RealHPS7FiniteWitness` (pure `import Init`, `Rat`-based, `390` LOC, standard axioms) replays all 236 rational witnesses (`15.8 s`, `257.4 MiB RssAnon` measured in `spec_summary.json`).

### 2.2 Work Packages & Exact Target Signatures (`35` modules, ~8,550 LOC)
- **`WP-7B2C1` (Wave 1, 28 modules, ~5,420 LOC)**: `RealHPS7WaveCore`, `RealHPS7WaveData`, `RealHPS7WaveShard00`..`RealHPS7WaveShard23`, `RealHPS7WaveSound`, `RealHPS7Calibrated`.
  - Declared in `Unconditional.RealHPS7Calibrated`:
    ```lean
    theorem real_fermion_ionization_s445_v2 (Z N : ℕ) (hZ : 1 ≤ Z) (he : HasEigenLeThreshold Z N) :
        (N : ℝ) < (200000 : ℝ) / 189667 * Z + (6285333 : ℝ) / 1000000 * (Z : ℝ) ^ ((1 : ℝ) / 3)

    theorem real_ionization_s445_nonbinding_v2 (Z N : ℕ) (hZ : 1 ≤ Z)
        (hN : (200000 : ℝ) / 189667 * Z + (6285333 : ℝ) / 1000000 * (Z : ℝ) ^ ((1 : ℝ) / 3) ≤ N) :
        E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N
    ```
- **`WP-7B2C2` (Wave 2, 7 modules, ~3,130 LOC; depends on Wave 1 `WP-7B2C1` + Wave 1 `WP-7B2B-1` `RealSublinear{Gaussian,Smear}`)**: `RealHPS7VirialLambda` (~110), `RealHPS7BallPotential` (~520), `RealHPS7BallComparison` (~650), `RealHPS7MomentLimit` (~660), `RealHPS7VirialUniform` (~290), `RealHPS7FiniteWitness` (~390), `RealHPS7FiniteMain` (~510).
  - Declared in `Unconditional.RealHPS7VirialUniform`:
    ```lean
    theorem real_fermion_ionization_s445_virial (Z N : ℕ) (hZ : 1 ≤ Z) (he : HasEigenLeThreshold Z N) :
        (N : ℝ) < (200000 : ℝ) / 189667 * Z + (1084899 : ℝ) / 200000 * (Z : ℝ) ^ ((1 : ℝ) / 3)
    ```
  - Declared in `Unconditional.RealHPS7FiniteMain`:
    ```lean
    theorem real_ionization_bound_Z73_le_97 (N : ℕ) (hN : 98 ≤ N) :
        E 73 N = E 73 (N - 1) ∧ ¬ HasEigenLeThreshold 73 N

    theorem real_ionization_bound_Z118_le_148 (N : ℕ) (hN : 149 ≤ N) :
        E 118 N = E 118 (N - 1) ∧ ¬ HasEigenLeThreshold 118 N
    ```

---

## 3. Track 7A & Shared 19-Module Core-Valence Spine — Unconditional Pure-Kernel $N_c(2) = 2$

### 3.1 Frozen Unified Interface for the Shared 19-Module Core-Valence Spine
Both Track **7A** ($\mathrm{He}^-$, $Z=2, N=3$) and Track **7B-1** ($\mathrm{Li}$, $Z=3, N=3$) share the core-valence creation-operator decomposition $\psi = Af + \eta$ ($Q A^*\eta = 0$). To eliminate all interface ambiguity between `Recon-7A` (`Good φ`) and `Probe-7B1` (`bound u φ`), Wave 1 freezes **one single `(Z : ℕ)` (`hZ : 1 ≤ Z`) interface** (using explicit `(Z : ℝ)` casts wherever real nuclear charge appears) in `RealHe7One` / `RealHe7OneGround` / `RealHe7Kernel`:
- **Hydrogenic 1s orbital at charge `(Z : ℕ)` (`hZ : 1 ≤ Z`)**: `RealHe7One` introduces `abbrev Orb := Lp ℂ 2 (volume : Measure Space)`, `OrbH := weakGraph spaceDirections`, `TriH := weakGraph (sectorDirections 3)`, `TriL := Lp ℂ 2 (volume : Measure (Configuration 3))`; `hyd1s (Z : ℝ) : Orb` (unit $L^2$ normalized $(Z^3/\pi)^{1/2} e^{-Z r}$, matching `he1sOrbital` at $Z=2$), `hyd1sPair (Z : ℝ) : HeSpatial.L` (`hyd1s Z ⊗ hyd1s Z`), `perpZ (Z : ℝ) (f : Orb) : Prop := ⟪hyd1s Z, f⟫_ℂ = 0`, `Q₀Z (Z : ℝ) : Orb →L[ℂ] Orb`.
- **Unified Core Predicate (replacing both `Good φ` and `bound u φ` inside shared modules, consistent with `HeSpatial.Wave := Space → Space → ℂ` and `HeSpatial.amp`)**:
  ```lean
  def CoreBound (Z : ℕ) (u : HeSpatial.H1) (φ : HeSpatial.Wave) : Prop :=
    ‖HeSpatial.val u‖ ^ 2 = 1 ∧ HeSpatial.exchange u = u ∧
      WeakEigen (Z : ℝ) (E Z 2) (HeSpatial.lift u) ∧ HeSpatial.Represents u φ

  noncomputable def pairMass (Z : ℕ) (φ : HeSpatial.Wave) : ℝ :=
    ‖∫ X, star (hyd1sPair (Z : ℝ) X) * HeSpatial.amp φ X‖ ^ 2
  ```
  - All shared contraction/overlap/sector bounds take `(Z : ℕ) (hZ : 1 ≤ Z)` and are stated in terms of `CoreBound Z u φ`, `(Z : ℝ)`, `E Z 2`, and `1 - pairMass Z φ` (NEVER hardcoded `19/400`, `19/200`, `-(3/2)`, or `E 2 2`!).
  - Track 7A instantiates at `Z = 2`, recovering `1 - pairMass 2 φ ≤ 2 * heProjectedOccupancy φ < 19/200` (and `‖Q_z φ‖² = heProjectedOccupancy φ < 19/400`) from `W4Ionization.Unconditional.real_he_projected_moments`; Track 7B-1 instantiates at `Z = 3`, using its certified `pairMass 3 φ` lower bound directly!
- **Exact Parameterization Split of the 19 Shared Modules** (`18` entries from `probes/stage7_li3_lower_probe/compress_dag.py:12-23` plus `RealHe7Channels` from `probes/stage7_he3_coercivity_probe/summary.json`, placed in Wave 1 `WP-7A-Base` upstream of `Cross`/`ExchangeForm` to eliminate any cross-WP cycle):
  - **Strictly charge-independent (4 modules)**: `RealHe7One`, `RealHe7Contract`, `RealHe7Remove` (deleted-pair `W` & projections only), `RealHe7Pauli` (charge-independent Pauli identity taking orbital/projection arguments).
  - **Explicitly parameterized by `(Z : ℕ)` (`(Z : ℝ)` cast) / `hyd1s (Z : ℝ)` / `E Z 2` / `CoreBound Z u φ` (15 modules)**: `RealHe7OneGap` (`Z²/8` & `3Z²/8`), `RealHe7OneGround` (`hyd1s (Z : ℝ)`, `-Z²/2`), `RealHe7TriForm` (`(Z : ℝ)` & `E Z 2`), `RealHe7Spin` (`(Z : ℝ)` & `E Z 2`), `RealHe7Kernel` (normalized symmetric `H1` kernel), `RealHe7KernelBound` (`1 - pairMass Z φ`), `RealHe7Create`, `RealHe7Channels` (`L_χ`, `J_χ`, `Vcost`), `RealHe7TriProject` (`hyd1s (Z : ℝ)`), `RealHe7TriSectors` (`hyd1s (Z : ℝ)`), `RealHe7Decompose` (contraction constant `< 1`), `RealHe7Overlap` (`1 - pairMass Z φ`), `RealHe7FreeSectors` (`Z²` & `hyd1s (Z : ℝ)`), `RealHe7Cross`, `RealHe7ExchangeForm`.

### 3.2 Part A — Neutral Helium Excited-Spectrum Floor $\mu = -35/16$ & Gap $\ge 5/7$
- **Source**: `probes/stage7_he3_coercivity_probe/summary.json` (Section `A`, all 13 rational slacks verified).
- **Proof Chain (Zero inverse repulsion matrices)**:
  1. Extend `W4Ionization.Unconditional.hydrogen_projected_gap_scaled` at $Z=2, M=3$ to $H^1$ via bounded shell projections $S_{11}, S_2, S_3$ (dims $1, 8, 18$; orthogonal complement $\ge -17/8 = -35/16 + 1/16$).
  2. Distance contraction on $S_2, S_3$ ($d=|x-y|$): $2s$ direct $1007/324$, exchange $-448/19683$, $t \le 47/15$ (slack $1003/393660$), coarse $2p$ squared slack $61/900$, $n=3$ slack $1/16$, cross-coupling $|⟨v,du⟩|^2 \le (45/4-t^2)‖v‖^2$, scalar Schur slack $1/225$.
  3. Set $g = (5/16) S_2 F + (5/144) S_3 F$ and integrate $|F - d g|^2 / d \ge 0$ → $H_{2,2} \ge -35/16 - (29/16) S_{11}$.
  4. On any ground-orthogonal test $G \perp \Phi_0$, add $c\Phi_0$ with $c = -⟨1s^2, G⟩/⟨1s^2, \Phi_0⟩$, invoke `he_weak_split` and `real_he_22_upper` → unconditional excited-spectrum floor `HeComplementFloor Φ (-(35/16))` and full spatial gap (covering BOTH singlet and triplet core slices!):
     - Declared in `Unconditional.RealHe7Excited`:
       ```lean
       theorem real_he_excited_lower :
           ∀ Φ : fermionGraph 2, ‖fermionGraphValue 2 Φ‖ ^ 2 = 1 →
             WeakEigen 2 (E 2 2) Φ → HeComplementFloor Φ (-(35 / 16 : ℝ))
       ```
     - Declared in `Unconditional.RealHe7SpatialGap`:
       ```lean
       theorem real_he_spatial_gap :
           ∀ φ : HeSpatial.Wave, IsHeGroundSpatialSinglet φ →
             HeSpatial.Gap φ (-(35 / 16 : ℝ) - E 2 2) ∧ (5 / 7 : ℝ) ≤ -(35 / 16 : ℝ) - E 2 2
       ```
     *(Recall `HeSpatial.Gap φ Δ` means `(E 2 2 + Δ) ‖v‖² ≤ energyOf v` on `v ⊥ φ`, so `Δ = -(35/16) - E 2 2 ≥ 5/7` yields the exact absolute floor `-(35/16)`!)*

### 3.3 Part B — Unconditional 3-Body Continuous Coercivity & Exact $N_c(2) = 2$
- **Source**: `probes/stage7_he3_coercivity_probe/summary.json` (Sections `B5`, `B67`, `B8`, `lean.bridge.B`).
- Bypasses `he3_not_hasEigen_of_screened_margin`'s conditional `hmargin` hypothesis AND bypasses unbounded inverse operators via scalar integral interpolation:
  1. Sum all 8 ordered spin components directly; decompose $\psi = Af + \eta$ ($Q A^*\eta = 0$).
  2. Sector decomposition ($n \in \{0,1,2\}$, $b_3=0$, $b_2 \le (19/200)‖\eta‖^2$, $\theta=2/3 < 48/67$) + `real_he_spatial_gap` + `real_he_22_upper` gives $q[\eta] \ge R_{sv} + \delta_\theta \|\eta\|^2$ with $\delta_\theta \ge 7161428250691/10^{15} > 1/200$.
  3. Complete interaction squares with $U f = (L_\chi(f), J_\chi(f), C f)$, $D=\mathrm{diag}(d,d,10/9)$, $T=1+t/2$; isotropy + reflection $J = I - 2vv^*$ + `real_he_projected_moments` yield $A_2(Qw) \le 2T\|bw\|^2$ ($b=\sqrt{r^2+2}$ even, $\sqrt{r^2+21/10}$ odd; simplified `(7.6)` slack `6713/96000`, even square slack `7/32`).
  4. Scalar integral interpolation ($w = \frac{s^2}{s^2+b^2}w + \frac{b^2}{s^2+b^2}w$, Tonelli + $\int_0^\infty \frac{d^2}{s^2+d^2}\,ds = \frac{\pi d}{2}$) yields $A_1(Qw) \le 2T\langle w, bw\rangle$.
  5. Choose $w = b^{-1}f, g = Qw$; combine with `W4Ionization.Unconditional.real_he3_constrained_radial_weight` (`25/6`) and `real_he3_angular_weight_coercivity` (`1/200`, extended to $H^1$ via compact bump density) → $q[\psi] \ge \frac{43}{5000}\|\nabla f\|^2 + \frac{1}{200}\|\eta\|^2 > 0$ for all $\psi \neq 0$.
  6. Final stitch (`normalized_threshold_eigenstate` + `energy_eq_threshold_of_not_hasEigen` + `W4Ionization.Unconditional.real_he_ionization_bound_le_three` + `real_he_plus_energy` + `real_he_22_upper`):
     - Declared in `Unconditional.RealHe7Bound`:
       ```lean
       theorem real_he_ionization_bound_le_two (N : ℕ) (hN : 3 ≤ N) :
           E 2 N = E 2 (N - 1) ∧ ¬ HasEigenLeThreshold 2 N
       ```
     - Declared in `Unconditional.RealHe7Main`:
       ```lean
       theorem real_he_exact_Nc_eq_two :
           E 2 2 < E 2 1 ∧ ∀ N : ℕ, 3 ≤ N → E 2 N = E 2 (N - 1) ∧ ¬ HasEigenLeThreshold 2 N
       ```

### 3.4 Complete 63-Module Assignment for Track 7A (`32,030` LOC planned, max `675` LOC/module)
Every single module from `probes/stage7_he3_coercivity_probe/summary.json:431-493` (`13 + 13 + 11 + 13 + 13 = 63` modules, including `RealHe7SectorIdentity` and `RealHe7RemoveCross`!) is assigned with 0 cycles and 0 same-wave dependencies (verified by `graphlib.TopologicalSorter`):
- **`WP-7A-Base` (Wave 1, 13 modules)**: `RealHe7One`, `RealHe7OneGap`, `RealHe7OneGround`, `RealHe7Contract`, `RealHe7TriForm`, `RealHe7Spin`, `RealHe7Kernel`, `RealHe7KernelBound`, `RealHe7Create`, `RealHe7Channels`, `RealHe7DistanceIntegral`, `RealHe7Riesz`, `RealHe7AngularDensity`.
- **`WP-7A-PartA` (Wave 2, 13 modules)**: `RealHe7Shell`, `RealHe7ShellSlice`, `RealHe7ShellSum`, `RealHe7ShellMoments`, `RealHe7ShellAngular`, `RealHe7ShellDistanceSq`, `RealHe7DistanceEntries`, `RealHe7ShellDistance`, `RealHe7ShellSchur`, `RealHe7InnerProjection`, `RealHe7Separator`, `RealHe7Excited`, `RealHe7SpatialGap`.
- **`WP-7A-Shared` (Wave 2, 11 modules)**: `RealHe7TriProject`, `RealHe7TriSectors`, `RealHe7Decompose`, `RealHe7Pauli`, `RealHe7Overlap`, `RealHe7Remove`, `RealHe7FreeSectors`, `RealHe7SectorIdentity`, `RealHe7Cross`, `RealHe7ExchangeForm`, `RealHe7RemoveCross`.
- **`WP-7A-PartB1` (Wave 2, 13 modules)**: `RealHe7ContractCost`, `RealHe7Rotation`, `RealHe7Newton`, `RealHe7Exchange`, `RealHe7Residual`, `RealHe7Isotropy`, `RealHe7Reflection`, `RealHe7ChannelSquare`, `RealHe7Parity`, `RealHe7InterpOutput`, `RealHe7InterpInput`, `RealHe7InterpIntegral`, `RealHe7Tangent`.
- **`WP-7A-PartB2` (Wave 3, 13 modules)**: `RealHe7RemoveGap`, `RealHe7Variance`, `RealHe7Eta`, `RealHe7ChannelEstimate`, `RealHe7Square`, `RealHe7Compression`, `RealHe7Interpolation`, `RealHe7Reduction`, `RealHe7Coercivity`, `RealHe7Strict`, `RealHe7Exclusion`, `RealHe7Bound`, `RealHe7Main`.

---

## 4. Track 7B-1 — Unconditional Pure-Kernel Exact $N_c(3) = 4$ ($E(3,3) \ge -14991/2000$)

### 4.1 Mathematical Formulation & Wave 0.5 Compression
- **Source**: `probes/stage7_li3_lower_probe/{compress.py,compress_summary.json}`.
- Proves `-(14991/2000 : ℝ) ≤ E 3 3` (`-7.495500 Ha`, `+1.520 mHa` margin above `W4Ionization.Unconditional.real_li_anion_upper : E 3 4 ≤ -(374851/50000)`), using **ONLY the bare hydrogenic gap `-45/8`**:
  1. **Compressed 55-term 3-exponent `Li⁺` Hylleraas trial** (`5/2, 6, 20`, denominator $10^{14}$, variance $\le 1.16654\times 10^{-5}\text{ Ha}^2$): pure-`Init` `decide +kernel` benchmarked at **`3.90 s`, `370 MiB RssAnon`, `803 MiB VmHWM`, 0 axioms** (using `Hylleraas.log_two_bounds` & `Real.pi_lt_d20`/`pi_gt_d20`).
  2. **Shared 19-module core-valence spine at `Z = 3`**: $\psi = a_\uparrow^*(f)\Phi_{\mathrm{Li}^+} + \eta$, $W_{ij} = 1/r_{ij} + 1/5$, $\Delta = 21557/100000$, $t = 4/11$, 6-exponential STO core density + weighted Cauchy HS error bound.
  3. **Corrected Saddle-Point Identity & $O(n)$ Tridiagonal Certificates**: `IsLeast (Set.range fun μ : ℝ => μ^2/2 + 2*μ*a) (-2*a^2)`; 152-node tridiagonal + 3 boundary scalars + 112-coeff rank-1 exchange (`2.05 s`, `126 MiB RssAnon`, 0 axioms); 54-node pure tridiagonal (`0.93 s`, `69 MiB RssAnon`, 0 axioms).
  4. **RAM/LOC-Safe Splits**: `RealLi7Inertia` (1,050 LOC in probe) is split into `RealLi7BandInertia` (~550 LOC) + `RealLi7HighInertia` (~520 LOC); `RealLi7Enclosures` (1,800 LOC in probe) is split into `RealLi7CellEnclosure` (~630 LOC) + `RealLi7ExchangeEnclosure` (~600 LOC) + `RealLi7MeshEnclosure` (~600 LOC) so **every** analytical module stays `≤ 950` LOC!

### 4.2 Complete 29-Module Assignment (`~16,640` LOC incremental, verified acyclic)
- **`WP-7B1-Arith` (Wave 1, 5 modules, ZERO Wave-1 cross-WP deps)**: `RealLi7TrialArithmetic` (pure `Init`), `RealLi7BandArithmetic` (pure `Init`), `RealLi7HighArithmetic` (pure `Init`), `RealLi7TrialMoments`, `RealLi7TrialImage`.
- **`WP-7B1-Core` (Wave 2, 14 modules; depends ONLY on Wave 1 `WP-7A-Base` + `WP-7B1-Arith`)**: `RealLi7Bare` (imports `RealHe7OneGap`, `RealHe7Contract`), `RealLi7Temple`, `RealLi7Rotation`, `RealLi7Moments`, `RealLi7Projection` (imports `RealHe7Kernel`), `RealLi7Density`, `RealLi7Weights`, `RealLi7Mean`, `RealLi7Harmonics`, `RealLi7Column`, `RealLi7Cell` (imports `RealHe7One`), `RealLi7Saddle`, `RealLi7BandInertia`, `RealLi7HighInertia`.
- **`WP-7B1-Main` (Wave 3, 10 modules; depends ONLY on Waves 1–2)**: `RealLi7Eta`, `RealLi7Squares`, `RealLi7CellEnclosure`, `RealLi7ExchangeEnclosure`, `RealLi7MeshEnclosure`, `RealLi7Modes`, `RealLi7Angular`, `RealLi7Form`, `RealLi7Lower`, `RealLi7Main`.
- Headline exports (matching their exact declaration origin modules):
  - Declared in `Unconditional.RealLi7Lower`:
    ```lean
    theorem real_li_three_lower :
        -(14991 / 2000 : ℝ) ≤ E 3 3
    ```
  - Declared in `Unconditional.RealLi7Main`:
    ```lean
    theorem real_li_exact_Nc_eq_four :
        E 3 4 < E 3 3 ∧ ∀ N : ℕ, 5 ≤ N → E 3 N = E 3 (N - 1) ∧ ¬ HasEigenLeThreshold 3 N
    ```
    *(Combining `real_li_three_lower` with `W4Ionization.Unconditional.real_li_anion_upper` and `W4Ionization.Unconditional.real_li_ionization_bound_le_four`!)*

---

## 5. Track 7B-2B — Unconditional Asymptotic Neutrality ($N_c(Z) \le Z + 180 Z^{8/9}$)

### 5.1 Complete 6-Step Elementary Screening Proof (Zero TF / LT / LO)
- **Source**: `probes/stage7_universal_probe/{screening.py,spec_continuous.py,spec_positive.py,spec_screening.py,spec_summary.json}`.
  1. **Small-$Z$ Shortcut & Minimizer**: If $Z \le 180^9$ then $N > Z + 180 Z^{8/9} \ge 2Z$, closed directly by `W4Ionization.RealHamiltonian.real_lieb_bound`. For $Z > 180^9$ (`Y = Z^{1/9} > 180`), `normalized_threshold_eigenstate` + `real_ground_kinetic_Z73` yields a single normalized minimizer with $A = \int n/r \le 4 Z^{4/3}$.
  2. **Finite Spin Frames, Concave Occupation Rounding & Haar Rotational Averaging**: Extend `Occupation.finite_slice_pauli` to graph slices; split real/imaginary parts; diagonalize finite real Gram matrices; round pairwise occupations by concavity ($J_{ij} - K_{ij} = \frac12\iint (\phi_i(x)\phi_j(y)-\phi_j(x)\phi_i(y))^2/|x-y| \ge 0$, $J_{ii}-K_{ii}=0$); apply `Slater.variational` and Haar averaging on `O(3)` (`Measure.haar`, `RotationSpec.strong` verified) → radial Hartree upper bound $E_N \le T' + V(n')$.
  3. **Gaussian Coulomb Positivity, Spherical Smearing & Layer-Cake Potential Difference**:
     $$e^{-s|x-y|^2} = \left(\frac{4s}{\pi}\right)^{3/2} \int_{\mathbb{R}^3} e^{-2s|x-z|^2} e^{-2s|y-z|^2}\,dz$$
     proves $D(\mu) \ge 0$ (`CoulombSpec.positive` verified). Smearing at $d = Z^{-5/6}/4$ (`hpsSphere_newton`, `hpsSphere_overlap`) gives $\mathbb{E}D(m_X - n) \le K := 8 Z^{11/6}$ and $V(n) \le V(n') + T' - T + K$, with truncated layer-cake identity $V(n) - V(n') = \frac12 \int_0^\infty [(Z-m(t))^2 - (Z-m'(t))^2]/t^2\,dt$.
  4. **Heat-Kernel Coulomb Duality & Bounded Exterior Testing**:
     $$\int_0^\infty \|P_t \mu\|_2^2\,dt = \frac{D(\mu)}{4\pi}, \qquad \int_0^\infty \|\Delta P_t F\|_2^2\,dt \le \frac{\|\nabla F\|_2^2}{2}$$
     Differentiating $P_{2t} F$ yields $|\int F_x d(m_X-n)| \le \sqrt{D(m_X-n)/(2\pi)}\|\nabla F_x\|_2 \le 7\sqrt{u K_X}$ ($\|\nabla F_x\|_2^2 \le 96\pi u$). Bounded Lipschitz multiplier testing (`weightedFullDensity_delete`, `weighted_core_coordinate`) yields $N-Z \le m(5u)-Z + 1 + 2q(u) + 6Nd/u + 14\sqrt{uK} + \sqrt{7N/u}$.
  5. **Near Case ($m(5R)\ge Z$, $R = \frac52 Z^{-1/18}$)**: Cosine cutoff width $w = 2a/Z^{2/9}$ retaining exact trace $Z$ → $N-Z \le (33 + 140 + 1) Z^{8/9} = 174 Z^{8/9} \le 180 Z^{8/9}$.
  6. **Far Case ($m(5R) < Z$) — Exact Tightness Note**: Cosine cutoff on $[r, 17r/16]$ + $Z$ spin-up Dirichlet sine-product cube orbitals in $[17r/16, 19r/16]\times[-r/16, r/16]^2 \subset B_{6r/5}$ (cost $\le 4480 Z^{5/3}/r^2$) → dyadic recursion $q(2r)^2 \le \frac13 q(r)^2 + 4Kr + 17920 Z^{5/3}/r$ → $q(R)^2 \le \frac{12}{5}KR + 107520 Z^{5/3}/R$. **Important implementation constraint**: the final far-case sum is **exact-tight** (`2 * 58 + 63 + 1 = 180 ≤ 180`, 0 slack on the final addition); all positive slack lives inside the intermediate rational roundings (`far_deficit_sq ≤ 58²`, `far_field_sq ≤ 63²`, and `small_terms ≤ 21 ≤ 180²` at `screening.py:143` with margin `32379`, which normalizes to the `+1` budget in `far_total`). Workers MUST preserve both `21 ≤ 180²` and the exact intermediate bounds (`58`, `63`, `1`) from `screening.py:138-145` verbatim!

### 5.2 Complete 29-Module Assignment (`~17,800` LOC, every module `≤ 950` LOC, verified acyclic)
`HeatDual` (`1,550` LOC in probe) is split into `RealSublinearHeatEnergy` (~780 LOC) + `RealSublinearHeatDual` (~800 LOC):
- **`WP-7B2B-1` (Wave 1, 10 modules)**: `RealSublinearGround`, `RealSublinearRotationHaar`, `RealSublinearGaussian`, `RealSublinearCubeOrbitals`, `RealSublinearDyadic`, `RealSublinearRadialMass`, `RealSublinearSliceContract`, `RealSublinearSlaterInt`, `RealSublinearRadialNewton`, `RealSublinearSmear`.
- **`WP-7B2B-2` (Wave 2, 10 modules)**: `RealSublinearSliceGrad`, `RealSublinearSpinFrame`, `RealSublinearFrameSpectral`, `RealSublinearOccRound`, `RealSublinearFiniteHartree`, `RealSublinearRotTrial`, `RealSublinearRadialHartree`, `RealSublinearHeatEnergy`, `RealSublinearHeatDual`, `RealSublinearLayerCake`.
- **`WP-7B2B-3` (Wave 3, 9 modules)**: `RealSublinearConfig`, `RealSublinearExtTest`, `RealSublinearScreenField`, `RealSublinearExtBound`, `RealSublinearRadialIMS`, `RealSublinearNear`, `RealSublinearFar`, `RealSublinearCases`, `RealSublinearMain`.
- Headline export declared in `Unconditional.RealSublinearMain`:
  ```lean
  theorem real_asymptotic_neutrality_sublinear (Z N : ℕ) (hZ : 1 ≤ Z)
      (hN : (Z : ℝ) + 180 * (Z : ℝ) ^ ((8 : ℝ) / 9) < N) :
      E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N
  ```

---

## 6. Non-Lean Probe Records (7B-2A Radial-Weight Ceiling & 7B-3 $\mathrm{Be}^{2-}$ NO-GO)

Both items are strictly non-Lean probe records documented transparently in `REPORT.md` and `paper/main.tex` (never conflated with Lean-proved theorems):
1. **Track 7B-2A (`probes/stage7_universal_probe/`)**: 95-coefficient positive rational convolution across 97 shell rows (`27` radial + `70` polar) yields discrete-shell envelope $\kappa_f \le 9513/10000$ (hence $1/\kappa_f \ge 10000/9513$ when $\kappa_f > 0$; refined `951292397/10^9`, convolution slack ratio `≈ 5.38 × 10³×`); two discrete components have separate scratch Lean checks — the exact rational convolution certificate for fixed `9513/10000` at `z = 5613/6250` (`ExactConvolution.verified`, `19.9 s`, `565.4 MiB RssAnon`, `[propext]`) and the 97 physical shell-row envelopes (`PhysicalRows.massAndUpper` / `polarNonnegative`, `283.0 s`, `≈ 9.08 GiB RssAnon`) — while the refined value and the finite Gram checks in the original probe are pure Python exact rational computations marked `Lean not_run`; large-$s$ 3D asymptotic $\kappa_s = \frac12 + (\frac34 + o(1))\frac{\log(s-1)}{s-1}$, cutoff weight $(r-R)_+^s$ infimum $= 1/2$.
2. **Track 7B-3 (`probes/stage7_be2m_probe/summary.json`, verdict `NO-GO`, `Nc4_le_5_proved = false`, `all_regions_strictly_positive = false`)**:
   - Full-space deficit reduced `0.130 Ha → 0.1095 Ha`: `-219/2000 ≤ E(4,6) - E(4,5) ≤ 0` (`p=3/2, θ=0.233`, 6-electron spherical repulsion exact minimum $6\sqrt{2}+3/2$).
   - Complete IMS `[70, 102]` sector margins relative to $E(4,5)$ (Ha): `k=0: +14.471957`, `k=1: +6.510328`, `k=2: +0.890794`, `k=3: +0.008234`, `k=4: -0.053227`, `k=5: -0.028605`, `k=6: -0.117203`.
   - Ordered exterior gaps (`ordered_exterior` in `summary.json`): $r_{(1)} > 4/5$ (`+5.942972 Ha`), $r_{(2)} > 3/2$ (`+1.410088 Ha`), $r_{(3)} > 5$ (`+0.096419 Ha`, overcoming the bare `3√6 - 8 ≈ -0.651531` tetrahedral escape to infinity).
   - Pure STO-CI neutral Be upper bound `≤ -14.660218 Ha` (`7s5p4d`, `30.095 mHa` improvement over Stage 6); $\mathrm{Be}^{2+}$ 161-term Temple `≥ -13.655594 Ha`（六位小数安全下界，向下取整自 `-13.655593165798923…`）.
   - **Certified interior counterexample**: direct scaling of the `Li5` screened Riccati potential admits a positive-measure interior counterexample with separation certificate upper bound `-1.210574742`, ruling out box refinement under that potential.

---

## 7. Master Wave DAG, Exact Module Allowlists & Finalization

### 7.1 Programmatically Verified 3-Wave Parallel DAG (`156` New Lean Modules)
Every edge of the 156-module graph was checked via `graphlib.TopologicalSorter` against the Wave 0/0.5 probe graphs: **0 missing modules, 0 duplicate modules, 0 cycles, 0 same-wave cross-WP edges, 0 backward-wave edges**. Each WP receives an **exact enumerated module allowlist** (no wildcard/prefix globs!):

| Wave | Work Packages | Exact Module Count | Cross-WP Dependencies | Acceptance Gate |
|---|---|---:|---|---|
| **Wave 1** | `WP-7A-Base` (13), `WP-7B1-Arith` (5), `WP-7B2C1` (28), `WP-7B2B-1` (10) | **56** | **None** (100% mutually independent!) | Independent blind code review |
| **Wave 2** | `WP-7A-PartA` (13), `WP-7A-Shared` (11), `WP-7A-PartB1` (13), `WP-7B1-Core` (14), `WP-7B2C2` (7), `WP-7B2B-2` (10) | **68** | Strictly **Wave 1 only** (`WP-7B2C2` imports Wave 1 `WP-7B2C1` + `RealSublinear{Gaussian,Smear}`; `WP-7B1-Core` imports Wave 1 `WP-7A-Base` + `WP-7B1-Arith`) | Independent blind code review |
| **Wave 3** | `WP-7A-PartB2` (13), `WP-7B1-Main` (10), `WP-7B2B-3` (9) | **32** | Strictly **Waves 1–2 only** | Independent blind code review |
| **Wave 4a** | `WP-7-Audit` | `scripts/audit_all_w4.py`, `audit_w4_full.log` | All Waves 1–3 passed blind review | Independent blind review; inventory and axiom audit green |
| **Wave 4b** | `WP-7-Docs` | `paper/main.tex`, `scripts/generate_figures.py`, `paper/figures/*`, `paper/main.pdf`, `REPORT.md` | Wave 4a passed | Independent authoring; dual independent blind review before acceptance |

### 7.2 Wave 4a Audit Spec (`scripts/audit_all_w4.py`, Exact Origin Modules)
Update inventory guard to `332 + 156 = 488` sources / `329 + 156 = 485` main compiled `.olean`s (3 prototypes untouched); keep `FORBIDDEN` untouched (since frozen `build_unconditional.py` imports it on raw source text and baseline comments mention "partial derivatives"), and add a separate comment-stripped Lean declaration-keyword check for `unsafe`/`opaque`/`partial` in `scripts/audit_all_w4.py` (consistent with §0.2). Add **12 new Stage 7 unconditional headline theorems** (total **`40 + 12 = 52`** audited headlines) under their **exact declaration origin modules** (satisfying `scripts/verify_axioms.sh:57`), plus 13 matching verbatim `example` type assertions (total `23 + 13 = 36`, the twelve headline probes plus `real_ionization_bound_finite_table`):
1. `Unconditional.RealHPS7Calibrated`: `real_fermion_ionization_s445_v2`, `real_ionization_s445_nonbinding_v2` (2)
2. `Unconditional.RealHPS7VirialUniform`: `real_fermion_ionization_s445_virial` (1)
3. `Unconditional.RealHPS7FiniteMain`: `real_ionization_bound_Z73_le_97`, `real_ionization_bound_Z118_le_148` (2)
4. `Unconditional.RealHe7Excited`: `real_he_excited_lower` (1)
5. `Unconditional.RealHe7SpatialGap`: `real_he_spatial_gap` (1)
6. `Unconditional.RealHe7Bound`: `real_he_ionization_bound_le_two` (1)
7. `Unconditional.RealHe7Main`: `real_he_exact_Nc_eq_two` (1)
8. `Unconditional.RealLi7Lower`: `real_li_three_lower` (1)
9. `Unconditional.RealLi7Main`: `real_li_exact_Nc_eq_four` (1)
10. `Unconditional.RealSublinearMain`: `real_asymptotic_neutrality_sublinear` (1)
*(Exact sum: `2 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 12` new headlines → `40 + 12 = 52` total!)*

### 7.3 Wave 4b Paper & Report Scope (Folding in All 3 Stage 6B Non-Blocking Paper P2s)
`WP-7-Docs` updates `paper/main.tex`, `scripts/generate_figures.py`, `paper/figures/*`, `paper/main.pdf`, and `REPORT.md` to present all Stage 7 unconditionally proved milestones alongside clearly labeled non-Lean probe records (7B-2A & 7B-3), AND closes all 3 carried-over Stage 6B paper P2s:
1. `paper/main.tex` (~lines 1351–1352): remove overbroad claim that both routes share no numeric constants besides trial energy;
2. `paper/main.tex` (~lines 184–187): remove uncited speculation on Nam (2022) `5/7` derivation;
3. `paper/main.tex` (~lines 1920–1921): scope `P₁` failure explicitly to the tested schemes and 5-electron case.

Zero LaTeX errors, zero LaTeX warnings, zero package warnings, zero Overfull `\hbox`, zero Overfull `\vbox`, zero undefined references and zero `??`, and zero personal paths (`/(home|mnt|Users)/`) across all files and `pdftotext paper/main.pdf`; benign `Underfull \hbox` line-breaking notices from long monospaced Lean identifiers are recorded honestly rather than suppressed.

### 7.4 Risk Register & Track-Isolation Gates
1. **Verified vs Open Continuum Boundary**: As recorded in §1.1, Wave 0/0.5 verified the arithmetic/certificate layers, target-signature elaborations (with local helper placeholders), and conditional stitches (`exact_of_strict`, `lower_of_form`, `exact_of_form`, `ScreeningSpec.fromAnalytic`, `UniformSpec.ball`, `ChargeSpec.charge73/118`); the full unconditional continuum proofs, `RealHPS7WaveCore` pure-`Init` checker, matrix soundness, and Arb-to-Lean interval replays are `not_run` until Waves 1–3.
2. **RAM Spike Safeguard**: If any pure-`Init` shard (`RealHPS7WaveShard*`) exceeds `3.0 GiB RssAnon`, double the shard count (`24 → 48`) before proceeding.
3. **Track Isolation & Explicit Cross-Track Dependencies**: Track 7B-2C1 (`real_fermion_ionization_s445_v2`) is 100% standalone; Track 7B-2C2 depends on Wave 1 `RealSublinear{Gaussian,Smear}`; Track 7B-1 depends on the 19-module shared spine (`WP-7A-Base` + `WP-7A-Shared`). If any single analytical track encounters an irreducible Lean blocker, all independent completed tracks remain unaffected and audit cleanly without holding up verified milestones.
