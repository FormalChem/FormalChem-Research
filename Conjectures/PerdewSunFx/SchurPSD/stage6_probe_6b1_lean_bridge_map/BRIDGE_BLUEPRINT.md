# Probe 6B-1 — Pure Lean 4.34.1 Continuous-Analysis Bridge: Module Blueprint

Status: design probe (read-only). No `.lean` file of the signed-off suite was created or modified.
Deliverable of Step 6B‑1; the implementation itself is Step 6B‑1‑impl, and the pure‑`Init`
`decide +kernel` shards are Step 6B‑2.

Scope of the object being bridged: the 3D single-spin exchange inequality

    -E_x[γ] = ½ ∬ |γ(x,y)|² / |x−y| dx dy  ≤  C ∫ ρ(x)^{4/3} dx,   C ≤ 1.0924064020593627

with the Stage‑5 degree‑12 Hermitian Laguerre–Mellin + Yukawa + contact certificate, as produced by
`../stage5_track_5a_push/record_cert.json` and verified by `../stage5_track_5a_push/verify_m1_laguerre.cpp`.

---

## 0. Hard constraints that shaped the design

| Constraint | Consequence for the blueprint |
|---|---|
| The 34 signed-off modules in `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD/` must not be modified | All new code goes into a **new** source tree `PerdewSunSchurPSD6/` (new files, new namespace). Nothing is added to the old directory either, because `lean/verify_all.sh` step 0 fails on any `.lean` file in that directory that is not in its `modules` array. |
| `lakefile.toml`, `lean-toolchain`, `verify_all.sh` must not be modified | New modules are compiled by an explicit per-file recipe (`lake env lean -o <build dir>/PerdewSunSchurPSD6/<M>.olean`), with `.lake/build/lib/lean` already on `LEAN_PATH`; no `lean_lib` stanza is added. `PerdewSunSchurPSD.M1MellinAPI` and friends stay importable because their oleans are already in that build dir. |
| Zero `native_decide`, `ofReduceBool`, `sorry`; axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`} | The 6B‑2 shards use `by decide +kernel` only (kernel reduction of `Bool`/`Option`/`Rat` computations), exactly as in `m1_push_1174/CompactCertificate.lean`. |
| Single Lean process `RssAnon < 4 GiB` | Measured below: `import Mathlib` peaks at ≈ 1.37 GiB `RssAnon` (6.8 GiB `VmHWM`, the rest file‑backed olean mmap). So the rule is met even with the inherited `import Mathlib`; it is *not* met if a new Mathlib module has to be **compiled** from source — so no `lake build` of Mathlib targets. |
| `M1ContactBridge`'s Fourier/limit lemmas are `private` | The bridge cannot reuse them by import. They must be restated in the new namespace (`S6Laguerre`, `S6GaussianMoment`, `S6YukawaUniform`). This is the single largest duplicated‑effort item and is budgeted for. |
| `hermiteLaguerre` returns `0` for `d ≥ 5` | Degree‑12 orders cannot go through the existing definition. A new `lag : ℕ → ℝ[X]` polynomial recursion is introduced (already kernel‑checked in the probe, §5). |

---

## 1. Module DAG (14 additive modules, ~200 public theorems)

All modules live in `attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD6/`,
namespace `PerdewSunSchurPSD6`. Every module imports at least one of the signed-off modules, so the
analytic vocabulary (`Space`, `FiniteRankRDM`, `density`, `exchangeHole`, `mellinOffDiagKernel`, …)
is *reused*, not re‑declared.

```
                                   S6Phase                 (Pillar 1, entry)
                                      |
        +-----------------------------+------------------------------+
        |                                                            |
   S6ComplexGram                 S6Laguerre (Pillar 2, entry)   S6TruncationSet (Pillar 3, entry)
        |                             |                              |
   S6ComplexSchur            S6GaussianMoment                 S6YukawaUniform  <-- S6HankelPair
        |                             |                              |            (needs P2 weights)
   S6SlowRay  (rank-1 negative    S6HankelPair ------+              |
               off-diagonal)            |            |              |
                                   S6SmallScale      |        S6TailSlab
                                        |            |              |
                                        +---- S6ChebyshevLobatto ----+
                                                     |
                                             S6CompactInterior
                                                     |
                                              S6Assembly  (interface theorem for 6B-2)
```

Dependency table (edges = `import`):

| # | Module | Imports (6B‑1 or signed‑off) | Purpose | Est. thms |
|---|---|---|---|---|
| 1 | `S6Phase` | `PerdewSunSchurPSD.M1MellinAPI` | complex Mellin phasor `t^{iω}`, real/imag decomposition, reciprocity, multiplicativity, modulus 1 | 9 |
| 2 | `S6ComplexGram` | `S6Phase` | complex Gram `H = V*V` over `Fin rank`, Hermitian/PSD/real‑valued quadratic form, complex block kernel, reciprocity, dilation covariance, contact column `c0` | 16 |
| 3 | `S6ComplexSchur` | `S6ComplexGram` | complex Schur–PSD pairing (generalises `schur_psd_integral_nonneg` to complex amplitudes), contact PSD theorem on `S_n`, `CountableFiniteTraceRDM` global form | 13 |
| 4 | `S6SlowRay` | `S6ComplexGram` | isolated rank‑1 negative off‑diagonal contact `v₀v₁ = −2⁻¹⁸` on the slowest Yukawa ray `y₁ = 1/256`; `yukawaPhi` bounds used by the large‑`u` tail | 11 |
| 5 | `S6Laguerre` | `PerdewSunSchurPSD.M1ContactBridge` | `lag : ℕ → ℝ[X]` with `d! L_d^{(1/2)}` coefficients by the closed recursion; derivative step; degree bound; monomial majorant `lagAbs`; compatibility `lag d = hermiteLaguerre d` for `d ≤ 4` | 19 |
| 6 | `S6GaussianMoment` | `S6Laguerre` | `gaussMoment` re‑derived for **all** `d` (not only `d ≤ 4`), derivative under the integral, `gaussian_moment_cos` for `d ≤ 12` | 16 |
| 7 | `S6HankelPair` | `S6GaussianMoment` | 3D Fourier/Hankel identities: single contact `d ≤ 6`, pair `d+e ≤ 12` with `s = pq/(p+q)` and weights `(s/p)^d (s/q)^e`; complex‑amplitude versions | 21 |
| 8 | `S6TruncationSet` | `S6ComplexSchur` | `S_n` bookkeeping; AM–GM diagonal‑contact bound `L/(ab) ≤ (a⁴+b⁴)/2`; unit heat‑kernel mass; `+c0 ∫_{S_n} ρ^{4/3}` | 18 |
| 9 | `S6YukawaUniform` | `S6TruncationSet`, `S6HankelPair` | single‑Yukawa Newton domination `G_ε * (e^{−μ|·|}/(4π|·|)) ≤ (4π|·|)^{−1}` in `L¹(S_n×S_n)`; pair `L¹` dominated convergence, **both** `v ≠ w` and confluent `v = w` | 22 |
| 10 | `S6TailSlab` | `S6Laguerre`, `S6ComplexGram` | `negativeDirectTail` + `tailSlab`: divide by `t·u > 0`; `a > 0` explicit `A₀/t`; `a = 0` absorption; `R(t,u) ≤ 0` for `u ≥ U` | 17 |
| 11 | `S6SmallScale` | `S6Laguerre`, `S6GaussianMoment` | `SmallScale`: `R(t,u) ≤ 0` for `t ∈ (0,t₀]`, `u ∈ (0,U]` (and `u = 0`), via `lagAbs` and `(s/p)^d ≤ 1` | 15 |
| 12 | `S6ChebyshevLobatto` | `S6Laguerre` | tensor DCT‑I of degree 16: node‑value → continuum enclosure, interpolation remainder `4 M (w/4r)^17` per coordinate, `2√(Σ ε²)` aggregation | 13 |
| 13 | `S6CompactInterior` | `S6ChebyshevLobatto`, `S6TailSlab`, `S6SmallScale` | rational box replay (`Rat`), soundness of the interval evaluator, cover soundness on `(0,1] × (0,U]` | 13 |
| 14 | `S6Assembly` | `S6CompactInterior`, `S6YukawaUniform`, `S6ComplexSchur`, `S6SlowRay` | **interface theorem**: `CompactInteriorOK → GlobalExchangeBound`; reduces the whole certificate to the 6B‑2 shard facts | 8 |

Total ≈ 211 theorems. Any module that turns out heavier than its estimate may be split along the
pillar boundary; no module may merge back into `PerdewSunSchurPSD/`.

---

## 2. Pillar 1 — complex Hermitian Mellin block and negative off-diagonal contact duality

### 2.1 `S6Phase` — the phasor, not `cpow`

Mathlib 4.34.1 has **no** `Complex.cpow_def_of_pos` (verified: unknown identifier); the module is
`Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean` and exposes `Complex.cpow_def_of_ne_zero`.
Avoid `cpow` entirely and define the phase as an exponential:

```lean
def phase (ω t : ℝ) : ℂ := Complex.exp ((ω * Real.log t : ℝ) * Complex.I)
```

Kernel‑checked in the probe (see §5): `phase_re`, `phase_im`, and

```lean
theorem phase_re (ω t R J : ℝ) :
    (phase ω t * ((R:ℂ) + (J:ℂ)*Complex.I)).re
      = R * Real.cos (ω * Real.log t) - J * Real.sin (ω * Real.log t)
```

which is exactly `Re(t^{iω} H_{jk}) = R_{jk} cos(ω log t) − J_{jk} sin(ω log t)`.

Remaining `S6Phase` theorems:

| Theorem | Statement | Ingredients (live‑verified names) |
|---|---|---|
| `phase_zero` | `phase 0 t = 1` | `simp [phase]` |
| `phase_mul` | `0 < a → 0 < b → phase ω (a*b) = phase ω a * phase ω b` | `Real.log_mul`, `Complex.exp_add`, `Complex.ofReal_add` |
| `phase_reciprocal` | `0 < t → phase ω t⁻¹ = conj (phase ω t)` | `Real.log_inv`, `Complex.exp_conj`, `Complex.conj_I`, `map_mul` |
| `phase_norm` | `0 < t → ‖phase ω t‖ = 1` | `Complex.norm_exp`, `Real.exp_eq_one_iff`, `Real.cos_sq_add_sin_sq` |
| `phase_effective` | `R_{jk} cos(ω log t) − J_{jk} sin(ω log t) = phase ω t * (R + iJ)` | `phase_re` |
| `gaussMode_complex` | Gaussian mixture `exp(−β (log t)²)`-weighted `R_{jk}` | `Real.log_inv`, `sq_neg`, `Real.exp_le_one_iff` |

Design note: the existing real `ModMode` is `cos |ω⟩`/`gauss β`; `S6Phase` keeps `ModMode` untouched
and adds the complex factor. `S6ComplexGram` then proves the reduction lemma
`complex block at Im = 0 equals the real MellinBlock of M1MellinAPI`, which is what makes the new
formalisation *backwards compatible* rather than a parallel theory.

### 2.2 `S6ComplexGram` — `H = V*V` and the block kernel

```lean
structure CBlock (ι : Type) where
  mode : ModMode
  rank : ℕ
  v0 : Fin rank → ℂ
  v  : Fin rank → ι → ℂ

def H (B : CBlock ι) (l : Fin B.rank) : ι → ι → ℂ := fun i j => ...
def coeff (B : CBlock ι) (l : Fin B.rank) : Option ι → ℂ    -- none ↦ v0 l
```

The complex Hermitian Gram is `H_b = V_b^* V_b`, i.e. the certificate stores factor rows `V` and the
kernel uses `Re[D(a)^* H_b D(b)]` with `D(a) = a^{iω}` unitary. Two facts must be separated, because
only the first is “for free”:

1. `herm_gram : star (H B l) = H B l` and `psd_gram : 0 ≤ (∑ j ∑ k, conj (x j) * H B l j k * x k).re`
   — needs `star_sum`, `Complex.conj_mul`, `Finset.sum_nonneg` over `normSq`.
2. **Kernel reciprocity under `a <-> b`** — the real proof (`modMode_inv`, `mul_comm`) does *not*
   transfer: the swapped kernel carries the conjugated phase. The correct general statement is

   ```lean
   theorem cBlock_symm (B : CBlock ι) (a b r : ℝ) :
       cBlockKernel B K a b r = cBlockKernel B K b a r
   ```
   proved from `phase_reciprocal` + `Complex.conj_re` + symmetry of the Hermitian factor `K`
   (`K a b r i j = K b a r j i`), *not* from evenness of `cos`. This lemma is the load‑bearing
   point of Pillar 1 and the first thing to prove in `S6ComplexGram`.

3. `cBlock_scale : (t*a) (t*b) (r/t)` with `t > 0` gives `t * cBlockKernel B K a b r`, assembled from
   the already‑proved real scaling lemmas `hermiteSingle_scale`, `hermitePair_scale`,
   `mellinOffDiagKernel_scale` (imported) plus `phase_mul` and `Real.rpow` homogeneity.
4. `c0C : ℝ := ∑ b ∑ l ‖(cE b).v0 l‖^2 + ∑ b ∑ l ‖(cY b).v0 l‖^2`, `c0C_nonneg`, and
   `contact_phase_free : |phase ω t| = 1 → contact coupling does not see the Mellin phase`, which is the
   Lean statement of “the diagonal contact is phase independent” used in CCSD (2.1) of the Stage‑5 analysis.

### 2.3 `S6ComplexSchur` — complex Schur pairing and the contact PSD theorem

`SchurPSDDuality.schur_psd_integral_nonneg` already carries **complex** test functions
`g : Ω → Space → ℂ` and takes `.re` of the Gram pairing, so it is the right substrate; what is missing
is the complex‑amplitude block decomposition `off ↦ ∑_b Re[phase · H_b]` and the reduction that the
real case is recovered when `Im H = 0`.

The target theorem, stated exactly like the existing real one so that it can replace it downstream:

```lean
theorem complex_contact_psd_on_truncation (γ : FiniteRankRDM N) (s : C6CertSpec) {n : ℝ} (hn : 0 < n) :
    let S := mellinTruncation γ n
    0 ≤ c0C s * (∫ x in S, density γ x ^ (4/3:ℝ)) +
      ∫ z : PairSpace in S ×ˢ S,
        cOffDiagKernel s (densityScale γ z.1) (densityScale γ z.2) ‖z.1-z.2‖ * exchangeHole γ z.1 z.2
```

plus the global form `complex_contact_bound_countable_trace` for `CountableFiniteTraceRDM` obtained by
the same Fatou route as `countable_trace_fatou` (imported, hence usable — it is not `private`).

### 2.4 `S6SlowRay` — the isolated rank‑1 negative off‑diagonal contact

Data (from `record_cert.json`, `slowest_ray = [1/32768, −1/8, 0, …]`):

* `v0 l` with `‖v0 0‖² = 2⁻³⁰`, already inside `c0C`;
* the Yukawa ray at `y₁ = 1/256` carries the off‑diagonal coefficient `v0 v1 = −2⁻¹⁸` in both
  orientations, and **no** modulated contribution at `y₁`.

Theorem set:

```lean
def slowRay : CBlock (Fin nY)              -- rank 2, only y₁ non-zero
theorem slowRay_contact : (slowRay.v0 0) * star (slowRay.v0 1) = (-(2:ℂ))^(-18)   -- exact
theorem slowRay_diag_cost : ‖slowRay.v0 0‖^2 = (2:ℝ)^(-30)
theorem yukawaPhi_le_one (z : ℝ) : 0 ≤ z → yukawaPhi z ≤ 1
theorem yukawaPhi_monoOn : MonotoneOn yukawaPhi (Set.Ici 0)
theorem slowRay_dominates (u : ℝ) (hu : 768 ≤ u) :
    -- every faster Yukawa term is bounded by exp(-(y_{i+1} - y_1) u) * |coefficient|
    ...
```

`yukawaPhi` and `yukawaPair_equal` come from `M1MellinAPI` (public) — no duplication needed. This is
the only place where a *negative* off‑diagonal datum enters the certificate; it is what makes the
`u ≥ 768` regime closable without a sign assumption on the whole envelope.

---

## 3. Pillar 2 — degree‑12 Laguerre–Mellin Hankel identities

### 3.1 `S6Laguerre` — replace the `d ≤ 4` case split by a polynomial recursion

Mathlib 4.34.1 has **no** Laguerre polynomial of any kind (grep over `Mathlib/` returns zero hits for
`laguerre`), and the signed‑off `hermiteLaguerre` is a `match` that returns `0` for `d ≥ 5`. Both
block degree 12. The probe (`/tmp`, kernel‑checked) shows the clean replacement works:

```lean
noncomputable def lag : ℕ → ℝ[X]
  | 0 => 1
  | d + 1 => (C ((3:ℝ)/2 + (d:ℝ)) - X) * lag d + X * (lag d).derivative
```

with, all proved in the probe:

```lean
theorem lag_step (d : ℕ) (z : ℝ) :
    (lag (d+1)).eval z = ((3:ℝ)/2 + (d:ℝ) - z) * (lag d).eval z + z * ((lag d).derivative.eval z)
theorem lag_hasDerivAt (d : ℕ) (z : ℝ) :
    HasDerivAt (fun z => (lag d).eval z) ((lag d).derivative.eval z) z
theorem lag_deg : ∀ d, (lag d).natDegree ≤ d
```

This is the exact recurrence `Q_{d+1} = (3/2 + d − z) Q_d + z Q_d'` that the existing
`laguerre_step` encodes by `interval_cases`; the polynomial form removes the `d < 4` restriction at
zero extra cost. `Q_d = d! L_d^{(1/2)}`; sanity values (checked by hand and matching
`M1MellinAPI.hermiteLaguerre`): `Q₁ = 3/2 − z`, `Q₂ = 15/4 − 5z + z²`, `Q₃ = 105/8 − 105/4 z + 21/2 z² − z³`.

Additional lemmas needed downstream:

| Theorem | Use |
|---|---|
| `lag_compat : d ≤ 4 → (lag d).eval z = hermiteLaguerre d z` | proves the new theory *refines* the signed-off one |
| `lag_coeff_bound : |(lag d).coeff k| ≤ (d)! * 3^d` | feeds the absolute majorant |
| `lagAbs d x := ∑_{j≤d} B_{d,j} x^j` with `lagAbs_nonneg`, `lag_eval_abs_le : x ≥ 0 → |(lag d).eval x| ≤ lagAbs d x` | the Lean counterpart of `L[n][j]`/`lag_tail` in the C++ verifier |
| `lagAbs_decay : x ≥ 2d+1 → d/dx (lagAbs d x * e^{−x}) ≤ 0` | monotonicity used by `S6SmallScale` and `S6TailSlab` |
| `lagAbs_scale` (`x ↦ s u²`) | converts the majorant to the `u` variable |

### 3.2 `S6GaussianMoment` — derivative under the Gaussian integral for all orders

The signed‑off proof is `gauss_int` + `laguerre_step` + `gaussMoment_deriv` +
`gaussian_moment_cos`, with the induction capped at `d ≤ 4` only because `laguerre_step` is a case
split. With `lag_hasDerivAt` the same induction runs for arbitrary `d`:

```lean
theorem gaussian_moment_cos (w : Space) (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ k : Space, (‖k‖^2)^d * Real.exp (-b*‖k‖^2) * Real.cos ⟪w,k⟫
      = (Real.pi/b)^(3/2:ℝ) * (b⁻¹)^d * (lag d).eval (‖w‖^2/(4*b)) * Real.exp (-(‖w‖^2/(4*b)))
```

Ingredients, all live‑verified: `hasDerivAt_integral_of_dominated_loc_of_deriv_le`,
`integrableOn_rpow_mul_exp_neg_mul_sq`, `integrable_fun_norm_addHaar`,
`GaussianFourier.integral_cexp_neg_mul_sq_norm_add(_of_euclideanSpace)`, `Integrable.mul_bdd`.
The 6B‑1 implementation should copy the *shape* of `M1ContactBridge.gaussian_moment_cos` verbatim
(it is a public‑API‑free private lemma, so re‑typing it is expected) and drop the `d ≤ 4` hypothesis.

### 3.3 `S6HankelPair` — the certificate identities

Single contact (`d ≤ 6`), in the normalization of the verifier:

```lean
theorem hermite_fourier_six (p : ℝ) (hp : 0 < p) (d : ℕ) (hd : d ≤ 6) (w : Space) :
    (∫ k : Space, ((‖k‖^2/(4*p))^d * Real.exp (-(‖k‖^2/(4*p)))) * Real.cos ⟪w,k⟫) / (2*Real.pi)^3
      = (p/Real.pi)^(3/2:ℝ) * (lag d).eval (p*‖w‖^2) * Real.exp (-(p*‖w‖^2))
```

Pair (`d + e ≤ 12`), with `s = p*q/(p+q)`:

```lean
theorem hermite_pair_fourier (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (d e : ℕ) (h : d + e ≤ 12)
    (w : Space) (hδ : p ≠ q ∨ d*e = 0) :
    -- ∫ (|k|²/(4p))^d e^{-|k|²/(4p)} (|k|²/(4q))^e e^{-|k|²/(4q)} cos(k·w) dk / (2π)³
    --   = (s/π)^{3/2} (s/p)^d (s/q)^e (lag (d+e)).eval (s*|w|²) e^{-s|w|²}
```

Two independent hazards:

* **Composite order.** The product of two Laguerre features of orders `d,e` is a *single* Laguerre of
  order `d+e` only after the reciprocal‑Gaussian convolution (`reciprocal_gauss` in the signed‑off
  module, private). The bridge must re‑derive `∫ exp(−a|k|²) exp(−c|k|²) = (…)^{3/2} exp(−(a+c)|k|²)`
  for the combination and then apply `gaussian_moment_cos` at order `d+e`. This is the step the C++
  verifier performs symbolically (`(s/p)^k (s/q)^l (k+l)! L_{k+l}^{(1/2)}`).
* **Confluent `p = q`.** For equal widths the product feature degenerates to a single √‑type weight; the
  Lean statement must carry a side condition or handle `d*e = 0` explicitly. The certificate's width
  list is dyadic and distinct, so the *instance data* never hits it, but the theorem must not be
  vacuously strong.

---

## 4. Pillars 3 and 4 — truncation limit, uniform Yukawa domination, and the slab/compact bridge

### 4.1 `S6TruncationSet` — AM–GM contact and unit heat‑kernel mass

`S_n = {|x| ≤ n, 1/n ≤ a(x) ≤ n}` is already `mellinTruncation`. New content:

```lean
theorem contact_amgm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1/(a*b) ≤ (a^4 + b^4)/2 / 1  -- as used
theorem heat_mass (b : ℝ) (hb : 0 < b) : ∫ x : Space, heat b ‖x‖ = 1
theorem contact_uniform (γ) (hn : 0 < n) :
    ∫ z : PairSpace in S ×ˢ S, (1/(a z.1 * a z.2)) * exchangeHole γ z.1 z.2
      ≤ ∫ x in S, density γ x ^ (4/3:ℝ)
```

`heat_mass` is `private` in the signed‑off module and must be re‑proved; it needs
`GaussianFourier.integral_rexp_neg_mul_sq_norm` (through `integral_fun_norm_addHaar`) and
`Real.mul_rpow`. Budget 1 day for this module: it is bookkeeping, not new mathematics.

### 4.2 `S6YukawaUniform` — the `ε → 0⁺` limit, including the confluent double pole

Two separate limit theorems, both of the form “integral of the damped kernel over `S_n × S_n` tends to
the undamped one”, with domination that is **uniform in ε ∈ (0,1]**:

1. Single contact:

   ```lean
   theorem yukawa_single_limit (a : ℝ) (ha : 0 < a) (w : Space) (hw : 0 < ‖w‖) :
       Tendsto (fun ε => (∫ k, Real.exp (-ε*‖k‖^2) * (a^2/(a^2+‖k‖^2)) * Real.cos ⟪w,k⟫) / (2*Real.pi)^3)
         (𝓝[>] 0) (𝓝 (a^2/(4*Real.pi*‖w‖) * Real.exp (-a*‖w‖)))
   ```
   plus the Newton‑type domination `‖G_ε * e^{−μ·}/(4π·)‖ ≤ (4π‖·‖)^{−1}` making the pair integral
   `L¹(S_n × S_n)` uniformly — this is what allows exchanging `lim` and `∫∫`.

2. Pair contact — **both** regimes:

   ```lean
   theorem yukawa_pair_limit_offdiag (a b) (ha : 0 < a) (h : a < b) (w) (hw : 0 < ‖w‖) :
       Tendsto (fun ε => dampFT ε (fun k => yFeature a k * yFeature b k) w) (𝓝[>] 0)
         (𝓝 (yukawaPair a b ‖w‖))

   theorem yukawa_pair_limit_diag (a) (ha : 0 < a) (w) (hw : 0 < ‖w‖) :
       Tendsto (fun ε => dampFT ε (fun k => yFeature a k ^ 2) w) (𝓝[>] 0)
         (𝓝 (a^3/(8*Real.pi) * Real.exp (-a*‖w‖)))
   ```
   The diagonal case is the confluent double pole: the resolvent `(a²/(a²+k²))²` has a repeated pole at
   `t = a` in the Laplace variable, so the `v = w` limit needs the derivative‑of‑resolvent identity
   `∫_ε^∞ t e^{−a t} e^{−k² t} dt`, i.e. a `HasDerivAt` in `t` of the resolvent integral, and the
   domination must be uniform in `(a,b)` over the compact set of decay rates of the certificate
   (`yMajor A` with `A = max a b` is the right majorant and is already the pattern used in the
   signed‑off file). `yukawaPair_equal` (public, `M1MellinAPI`) supplies the closed form.

3. Complex weights: replace `yFeature a k * yFeature b k` by `Re[conj (u) * u' * (yFeature a k *
   yFeature b k)]`; the domination is unchanged because `|Re z| ≤ ‖z‖`.

### 4.3 `S6TailSlab` — the large‑`u` half-plane

Faithful Lean transcription of `negative_direct_tail()` and `tail_slab()` in
`stage5_track_5a_push/verify_m1_laguerre.cpp:471–626`:

```lean
def residual (s : C6CertSpec) (α : ℝ) (h : ℝ → ℝ) (t u : ℝ) : ℝ :=
  t^2 * (t*(1 - α*(1+t)*u) + 2*(u * A t u + B t u)) - h u - t^6 * h (t*u)

theorem tailSlab (s : C6CertSpec) (α : ℝ) (h : ℝ → ℝ)
    (a b U : ℝ) (ha : 0 ≤ a) (hab : a < b) (hU : 768 ≤ U)
    (hdirect : DirectTailNegative s U)      -- from S6SlowRay + Laguerre majorants
    (hbook : ∀ t ∈ Set.Icc a b, ∀ u, U ≤ u →
        1/u + 2*(A t u / t + B t u / (t*u)) ≤ α*(1 + t)) :
    ∀ t ∈ Set.Icc a b, ∀ u, U ≤ u → residual s α h t u ≤ 0
```

Three proof obligations that are easy to get wrong and must be explicit in the implementation:

* divide by `t*u > 0` (`div_nonpos_iff₀`-style; `t ≥ a ≥ 0`, `u ≥ U > 0`, so `a = 0` must be handled
  by the separate branch, not by division);
* `a > 0` branch: the unscaled direct contact `A₀` contributes `A₀/t`, bounded by the directed‑rounding
  `A₀/t` term of the verifier (`:590–591`);
* `a = 0` branch: `u*A₀ + B_direct < 0` absorbs it, no division by `a`. The C++ guard
  `direct_tail_verified` (that `negative_direct_tail` was run first) becomes an explicit hypothesis
  here — this is precisely the kind of ordering bug that the pool of `tail_slab` retries in C++ was
  designed to avoid.

### 4.4 `S6SmallScale` — `t ∈ (0,t₀]`, `u ∈ (0,U]`

```lean
theorem smallScale (s : C6CertSpec) (α : ℝ) (h : ℝ → ℝ) (t0 U : ℝ) (h0 : 0 < t0) (hU : 0 < U)
    (hmajor : ∀ t ∈ Set.Ioc 0 t0, ∀ u ∈ Set.Ioc 0 U, residual s α h t u ≤ 0) :
    ∀ t ∈ Set.Ioc 0 t0, ∀ u ∈ Set.Ioo 0 U, residual s α h t u ≤ 0
```
The content is the majorant itself: for `t ≤ t₀` every scaled Gaussian width satisfies `s ≤ p_j t²`,
every weight ratio `(s/p)^d ≤ 1`, `yukawaPhi ≤ 1`, and `a + b t ≥ a`; combine with `lagAbs_decay`
from `S6Laguerre`. Kernel‑verified ingredients: `Real.exp_le_one_iff`, `Real.abs_cos_le_one`,
`div_le_one`, `mul_le_mul_of_nonneg_left`.

### 4.5 `S6ChebyshevLobatto` — the continuum enclosure

The verifier's `N = 16`, degree‑16 tensor DCT‑I, with the documented remainder argument
(`verify_m1_laguerre.cpp`: “the nodal polynomial is a multiple of `(x²−1)U₁₅(x)`, … factor 4 above …
`I_t` contributes at most √32 < 6”). Turn that into:

```lean
theorem dct_enclosure (F : ℝ → ℝ → ℝ) (M : ℝ) (hM : ∀ t u, |iteratedFDeriv …| ≤ M) … :
    ∀ t ∈ I, ∀ u ∈ J, F t u ≤ (⨆ i j, F (nodes i) (nodes j)) + eps
```
with `eps = 24 * M * (width/4 / r)^17` in the conservative branch and `12 * …` in the standard branch.
Mathlib provides no `Polynomial.Chebyshev.mul_T` (name differs) — the blueprint therefore proves the
nodal‑polynomial bound directly from `Polynomial` degree/monicity facts, using only
`Polynomial.natDegree_*`, avoiding the Chebyshev API altogether. `Polynomial.Chebyshev.T` exists if a
cosine parametrisation is preferred later.

### 4.6 `S6CompactInterior` — rational replay and soundness

This is the module that must be *shaped for 6B‑2*, i.e. its hypotheses must be `decide +kernel`‑checkable
from `Rat` data with no `Real` in sight:

```lean
structure S6Box where
  tl th ul uh : ℚ

def replayBox (spec : S6RatSpec) (b : S6Box) : Option ℚ   -- rational upper bound on the residual
def replayTree : ℕ → S6Box → List ℕ → Option (ℕ × List ℕ)  -- same protocol as CompactCertificate.lean
def replaySlabs : ℚ → List S6Slab → Option ℕ             -- suffix‑matching replay

structure CompactInteriorOK (spec : S6RatSpec) : Prop where
  cover : replaySlabs spec.theta0 spec.slabs = some spec.expectedBoxes
  sizes : spec.widths.length ≤ 12 ∧ spec.factors.length ≤ 140 ∧ spec.knots.length ≤ 2000

theorem compactInterior_sound (spec : S6RatSpec) (h : CompactInteriorOK spec) :
    ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ u ∈ Set.Ioo (0:ℝ) 768, residual spec.toCert α h t u ≤ 0
```

`CompactInteriorOK` is a pure `Prop` over `ℚ` with `Decidable` instances derivable by `decide`, so the
6B‑2 shard is literally `theorem cover : CompactInteriorOK spec := by decide +kernel` with
`set_option maxRecDepth 100000` / `maxHeartbeats 0`, exactly the pattern already in
`attempts/Conjectures/W4_PerdewSunNewTools/m1_push_1174/CompactCertificate.lean` (there:
`replaySlabs thetaSmall slabs = some 1755 := by decide +kernel`). The analytic half — that the rational
replay actually bounds the real residual — is `compactInterior_sound`, proved once in 6B‑1 from
`S6ChebyshevLobatto` (interpolation), `S6Laguerre` (majorants) and the rational‑to‑real soundness of the
interval evaluator.

### 4.7 `S6Assembly` — the interface theorem (`CompactInteriorOK → GlobalExchangeBound`)

```lean
theorem global_exchange_bound
    (γ : FiniteRankRDM N) (spec : C6CertSpec) (α : ℝ) (hα : 0 < α) (h : ℝ → ℝ) (hh : ∀ u ≥ 0, 0 ≤ h u)
    (hcover : CompactInteriorOK spec.toRat)            -- 6B-2: decide +kernel
    (hred   : ReducedOK spec α h)                      -- rewrite of the residual inequality
    (htail  : TailOK spec α h)                         -- S6TailSlab
    (hsmall : SmallScaleOK spec α h)                   -- S6SmallScale
    (hgint  : IntegrableOn (fun u => u^2 * h u) (Set.Ioi 0)) :
    exchangeMagnitude γ ≤ (α + c0C spec + 4*Real.pi*∫ u in Set.Ioi (0:ℝ), u^2*h u) *
      ∫ x, density γ x ^ (4/3:ℝ)
```

and the countable‑trace form via `countable_trace_fatou`. The three analytic hypotheses correspond
exactly to the three regions the C++ verifier covers (`[0,768]` interior, `u ≥ 768` tail, `t ≤ t₀`
small scale), so nothing is lost and nothing is hidden in the interface: every hypothesis is either a
6B‑2 kernel computation or a 6B‑1 theorem.

---

## 5. Live verification performed in this probe

All commands were run with `lake env lean` against the repository's Mathlib 4.34.1 build; probe files
lived in a temporary directory outside the repository and were not committed.

### 5.1 Lemma names (existence and exact statements)

| Name | Verdict | Note |
|---|---|---|
| `Complex.exp_re`, `Complex.exp_im`, `Complex.exp_ofReal_mul_I(_re/_im)`, `Complex.ofReal_cos/sin/log/exp/cpow`, `Complex.mul_re/im`, `Complex.normSq_apply`, `Complex.ext` | exist | used directly |
| `Complex.cpow_def_of_pos` | **does not exist** | use `Complex.cpow_def_of_ne_zero` (`Mathlib/Analysis/SpecialFunctions/Pow/Complex.lean:40`) or, preferred, the `phase` definition |
| `Real.cos_sub`, `Real.sin_sub`, `Real.log_mul`, `Real.log_inv`, `Real.rpow_def_of_pos`, `Real.abs_cos_le_one`, `Real.cos_neg` | exist | used directly |
| `Polynomial.hasDerivAt` (`Mathlib/Analysis/Calculus/Deriv/Polynomial.lean:66`) | exists | requires importing `Mathlib.Analysis.Calculus.Deriv.Polynomial`; not reachable from `RingTheory.Polynomial.Hermite.Basic` |
| `Polynomial.derivative{,_mul,_pow,_C,_X,_add,_sub,_one}`, `natDegree_mul_le`, `natDegree_add_le`, `natDegree_sub_le`, `natDegree_C`, `natDegree_X`, `natDegree_derivative_le`, `natDegree_le_iff_coeff_eq_zero` | exist | degree bookkeeping for `lag` |
| `GaussianFourier.integral_cexp_neg_mul_sq_norm_add`, `…_of_euclideanSpace`, `GaussianFourier.integrable_cexp_neg_mul_sq_norm_add` | exist | base Gaussian Fourier transform |
| `integrableOn_rpow_mul_exp_neg_mul_sq`, `integrable_fun_norm_addHaar`, `integral_fun_norm_addHaar` | exist | radial reduction and moment integrability |
| `tendsto_integral_filter_of_dominated_convergence`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `Integrable.mul_bdd`, `integral_mono_ae`, `integral_mono_of_nonneg`, `integral_indicator`, `tendsto_of_tendsto_of_tendsto_of_le_of_le` | exist | the ε→0 and passage machinery |
| `IsCompact.exists_isMinOn`, `IsCompact.exists_forall_le'` | exist | note: **no** `IsCompact.exists_forall_le` in 4.34.1 |
| `Polynomial.Chebyshev.T` | exists | `Polynomial.Chebyshev.mul_T` does **not**; blueprint avoids the API |
| Laguerre polynomials (any namespace) | **absent from Mathlib 4.34.1** | hence `S6Laguerre` |
| `Real.Gamma_natCast` | not found under that name | avoid; `d!` is `Nat.factorial`, no Gamma needed |

### 5.2 Kernel-checked feasibility lemmas (probe file, Mathlib 4.34.1, exit 0)

Compiled successfully (only an unused-variable linter warning):

```lean
noncomputable def lag : ℕ → ℝ[X]
  | 0 => 1
  | d + 1 => (C ((3:ℝ)/2 + (d:ℝ)) - X) * lag d + X * (lag d).derivative

theorem lag_one : lag 1 = (C ((3:ℝ)/2) - X : ℝ[X])
theorem lag_step (d : ℕ) (z : ℝ) :
    (lag (d+1)).eval z = ((3:ℝ)/2 + (d:ℝ) - z) * (lag d).eval z + z * ((lag d).derivative.eval z)
theorem lag_hasDerivAt (d : ℕ) (z : ℝ) :
    HasDerivAt (fun z => (lag d).eval z) ((lag d).derivative.eval z) z
theorem lag_deg : ∀ d, (lag d).natDegree ≤ d
theorem phase_re (ω t R J : ℝ) :
    (Complex.exp ((ω * Real.log t : ℝ) * Complex.I) * ((R:ℂ) + (J:ℂ)*Complex.I)).re
      = R * Real.cos (ω * Real.log t) - J * Real.sin (ω * Real.log t)
theorem phase_im …   -- same with sin/cos swapped
theorem log_inv_mellin (ω t : ℝ) (ht : 0 < t) :
    Real.cos (ω * Real.log t⁻¹) = Real.cos (ω * Real.log t)
```

This settles the two design decisions with the highest schedule risk (no `cpow`, no case split on the
Laguerre order).

### 5.3 Memory measurements (single Lean process, host with other sessions active)

| Import set | `VmHWM` (max RSS) | peak `RssAnon` |
|---|---|---|
| `import Mathlib` | 6.79 GiB | 1.37 GiB |
| targeted: `Gaussian.GaussianIntegral` + `Gaussian.FourierTransform` + `Complex.Log` + `Calculus.Deriv.Polynomial` + `HaarToSphere` + `DominatedConvergence` + `IntervalIntegral.FundThmCalculus` + `Trigonometric.Complex` | 3.10–3.20 GiB | 2.09 GiB |
| `import PerdewSunSchurPSD.M1ContactBridge` (transitively `import Mathlib`) | 7.60 GiB | 2.42 GiB |

Conclusion for the `RssAnon < 4 GiB` rule: the new modules may import the signed-off ones (inherit
`import Mathlib`) — the 6.8 GiB `VmHWM` is dominated by **file‑backed** olean pages, and the anonymous
peak stays at 1.4–2.4 GiB even while elaborating the probe files. What would break the rule is
*compiling* new Mathlib modules, so the build script must never trigger `lake build Mathlib.*`.
Recommended guard in the 6B‑1 build script: run each module under
`systemd-run --scope -p MemoryMax=6G` (or poll `/proc/<lean>/status` for `RssAnon`), and record the
measured `RssAnon` in the module log rather than assuming it.

---

## 6. Build and audit wiring (no forbidden file is touched)

```bash
# per module, from the repository root
export PATH="$HOME/.elan/bin:$PATH"
lake env lean -o .lake/build/lib/lean/PerdewSunSchurPSD6/S6Phase.olean \
    attempts/Conjectures/W4_PerdewSunNewTools/lean/PerdewSunSchurPSD6/S6Phase.lean
```

`lake env` already puts `.lake/build/lib/lean` on `LEAN_PATH`, so `import PerdewSunSchurPSD.M1MellinAPI`
and `import PerdewSunSchurPSD6.S6Phase` both resolve without any `lakefile.toml` edit. The Stage‑6 audit
script should mirror `lean/verify_all.sh` (lexical scan for `sorry`/`native_decide`/`ofReduceBool`/
`axiom`, `#print axioms` per public theorem, expected‑count table) but with
`LEAN_DIR=…/PerdewSunSchurPSD6` and its own module list — **not** by extending the existing script,
which is under the no‑modification rule.

One invariant to preserve deliberately: `lean/verify_all.sh` fails if a `.lean` file appears in
`PerdewSunSchurPSD/` that is not in its module array. Keeping the new tree in a sibling directory
means the Stage‑2–5 audit continues to pass untouched, and the Stage‑6 audit is additive.

---

## 7. Risks, ordered by expected schedule cost

| # | Risk | Evidence | Mitigation |
|---|---|---|---|
| R1 | Duplication of `private` analysis lemmas (`gauss_int`, `gaussian_moment_cos`, `yukawa_fourier_damped_limit`, `yPair_ft_lt`, `yPair_ft_diag`, `heat_mass`, `heat_resolvent`) | `grep private` over `M1ContactBridge.lean` (≈70 private lemmas) | copy‑adapt into `S6GaussianMoment` / `S6YukawaUniform`; budget the largest single block of work here (~40 % of 6B‑1) |
| R2 | Complex reciprocity `cBlock_symm` is *not* the real `modMode_inv` argument | `phase_reciprocal` needs `Complex.conj_re`; `P1` | prove `cBlock_symm` first, before any integral |
| R3 | Confluent Yukawa double pole (`v = w`) in complex form | signed‑off code only has real `yPair_ft_diag` | separate theorem with the derivative‑of‑resolvent route; do not retrofit into the `a < b` proof |
| R4 | Degree‑12 composite Laguerre order: product of two features must collapse to a single `L_{d+e}` | verifier line `(s/p)^k (s/q)^l (k+l)! L_{k+l}^{(1/2)}` | prove the convolution identity first, then instantiate |
| R5 | Chebyshev–Lobatto remainder: no `Polynomial.Chebyshev.mul_T`; nodal bound `2^{-15}` must be proved | probe found the API incomplete for this use | prove the nodal‑polynomial bound from `Polynomial` degree facts; the `(r ≤ c/2 → |arg w| ≤ π/6)` branch needs `Complex.arg` care |
| R6 | `maxHeartbeats` blow‑ups: the signed‑off `trig_psd` already needs `700000` heartbeats, and the complex version squares the term count | `M1ContactBridge.lean:900` | keep complex blocks rank‑small (rank ≤ 3 per block), split lemmas, set per‑theorem heartbeat limits |
| R7 | Build‑time: 14 modules × (~10 s import + several minutes elaboration) | probe: 5–12 s just to import | parallelise per module (independent oleans after DAG order), `CRNT_BUILD_SLOTS` as in the existing script |
| R8 | The `S_n ↑ {ρ > 0}` exhaustion and the `CountableFiniteTraceRDM` embedding remain paper‑level (as recorded in `stage5_track_5a_push/ANALYSIS.md` §5) | not addressed by 6B‑1 | keep it an explicit `not_run` item; do not silently strengthen the statement |

## 8. Acceptance criteria for Step 6B‑1

1. All 14 modules compile with `lake env lean`, zero `sorry`, zero `native_decide`, zero
   `ofReduceBool`; `#print axioms` on every public theorem returns a subset of
   `{propext, Classical.choice, Quot.sound}`.
2. `m1_mellin_contact_bound_of_integrable` ‑ analogue with complex blocks
   (`S6Assembly.global_exchange_bound`) is stated with hypotheses that are *exactly* the three region
   certificates plus the rational cover predicate.
3. The rational cover predicate of `S6CompactInterior` is `Decidable` and computable on `ℚ`, so that
   Step 6B‑2 can prove it by `decide +kernel` with no glue.
4. The 34 signed‑off modules and `lean/verify_all.sh` still pass unchanged (their oleans are untouched).
5. Measured `RssAnon` per module is recorded; no module exceeds 4 GiB.
