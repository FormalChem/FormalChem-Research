# WP-5D-1 — Calibrated PySCF Real-3D Single-Spin Perdew–Sun Exchange Scan

## Object

For a single-spin AO 1-RDM `P = P_R + i P_I` (Hermitian, `0 ≤ γ ≤ 1`) this track
measures, on real 3D quantum-chemistry states, the ratio

    ratio = X / I,   X = 1/2 ∫∫ |γ_σ(x,y)|² / |x−y| dx dy,   I = ∫ ρ_σ(x)^{4/3} dx

against the Perdew–Sun threshold

    C_PS = (1174/1000) · (3/4)(6/π)^{1/3} = 1.0924372144738432,

with the Stage-3 Lane–Emden `N=1` constant `C_1 = 1.0918171857861902` as an
intermediate reference. The sign of `ratio − C_PS` is decided exactly through
the 60-digit Decimal cube test `32·π·1000³·r³ − 81·1174³` (`> 0 ⇔ r > C_PS`),
the same discipline used in Stages 3–4.

This is an empirical screen, not a proof: it searches for a physical
counterexample to the single-spin bound and, finding none, reports `UNDECIDED`.

## Pipeline

- `ps_core.py` — exact constants and the 60-digit cube test; canonical
  physical-state fingerprinting (`-0.0 → +0.0` normalization); natural-orbital
  decomposition `P = Σ_i n_i c_i c_i^H`; two independent exchange routes;
  dual-grid denominator; non-negative normalized real-space ring invariant
  and its 60-digit Decimal recomputation; strict-JSON and output-boundary path
  sanitization helpers.
- `ps_scan.py` — builders for all five axes (with explicit `target_N_sigma`,
  `state_origin`, and real SCF convergence checks), physical-state deduplication,
  and the scan runner writing `scan_results.json`.
- `verify_gate.py` — the independent fail-closed gate verifying 100% of counted
  states and writing `verify_gate.json`.
- `make_summary.py` — bidirectional scan+gate validation (including independent
  distinct-state fingerprinting and live 60-digit Decimal witness audit) writing
  `summary.json`.
- `selftest.py` — numeric benchmarks and adversarial fail-closed checks writing
  `selftest_results.json`.

Environment: `PySCF 2.15.1`, CPU only, 2 threads, peak RSS < 2 GiB (the 160-AO
`H2/aug-cc-pV5Z` state runs the chunked Route-2 contraction at ≈ 1.7 GiB). The
full scan of 258 distinct states completes in `130.8 s`; the gate independently
re-verifies all 258 states (100% coverage) in `108.2 s`.

## Two genuinely independent exchange routes (100% of states)

- **Route 1 (AO exchange matrix).** `pyscf.scf.hf.get_jk(P_R, hermi=1)` for the
  symmetric real part, plus the independent antisymmetric build
  `get_jk(P_I, hermi=0)` for the imaginary part, using the exact sign identity
  `−1/2 Tr(P_I K[P_I]) = +1/2 Σ (μλ|νκ) P_{I,μν} P_{I,λκ}` (verified against the
  dense 4-index `int2e` contraction in `selftest.py` to machine precision).
- **Route 2 (chunked MO contraction).** `X = 1/2 Σ_ij n_i n_j G[i,j]` over the
  occupied complex natural orbitals, half-transforming the bra AO pair over shell
  blocks fetched with `mol.intor('int2e', shls_slice=…)`. The dense `nao⁴` tensor
  is never formed, so it scales cleanly to the 160-AO `H2/aug-cc-pV5Z` state
  (where Route 1 and Route 2 agree to `1.68e-16`, matching `verify_gate.json`).

Across all 258 states the two exchange routes agree to a **maximum relative
difference of `1.65e-15`** (tolerance `1e-6`), and the two independent DFT
grids (`treutler_L5` vs `mura_knowles_L7`) agree to a **maximum relative spread
of `3.06e-7`** (tolerance `1e-5`).

## Calibration (all pass)

| benchmark | exact value | residual | tol |
|---|---|---|---|
| single normalized 1s Gaussian, `2^{-1/2}(4/3)^{3/2}` | 1.0886621079036347 | `1.47e-14` | `< 1e-10` |
| H-atom 1s Slater, `(20/27)π^{1/3}` (aug-cc-pV5Z) | 1.0848828796752024 | `2.26e-6` | `< 1e-4` |
| H-atom exchange `X` | `5/16 = 0.3125` | `5.45e-6` | `< 1e-4` |

The Decimal cube test is correctly signed at `C_PS` and at `C_PS ± 1e-9`.

## Scan coverage (258 distinct verified states, ≥ 200 target met)

Duplicate physical 1-RDMs (closed-shell `α == β` twins, cross-axis repeats) are
removed by a canonical fingerprint over `(atom, basis, charge, spin, cart, P)`
after rounding `P` to 8 decimal places and normalizing `-0.0 → +0.0`, and then
re-checked independently inside both `verify_gate.py` and `make_summary.py`:
**23 duplicates** dropped, **2 empty-channel construction skips** (`H` β-channel
is empty and is never counted), and **0 occupation-bound violations** across
every state.

| axis | states | max ratio | where |
|---|---|---|---|
| A1 basis convergence | 16 | 1.085131 | H / cc-pVDZ |
| A2 atoms, ions, spins (α/β) | 86 | 1.084699 | H / aug-cc-pVDZ |
| A3 bond dissociation | 74 | 1.088398 | H₂ at R = 0.5 Å |
| A4 fractional natural orbitals | 31 | 1.071985 | LiH MP2 at R = 2.2 Å |
| A5 complex broken-TRS | 51 | 1.053349 | B, p₊ / p₋ |

The **global maximum ratio is `1.088397958`** (compressed H₂ at R = 0.5 Å),
with margins **`+3.419e-3` to `C_1`** and **`+4.039e-3` to `C_PS`**. No state
reaches `C_1` or `C_PS`; the cube test is `≤ 0` everywhere, so the scan verdict
is `NO_EXCEEDANCE_ALL_BELOW_C_PS` with zero `CANDIDATE_REQUIRES_VERIFICATION`
flags.

## Physical trends

- **Basis convergence (Axis 1).** The H-atom ratio moves from `1.085131`
  (cc-pVDZ) to `1.084847 → 1.084869 → 1.084881` (aug-cc-pVTZ/QZ/5Z): a total
  drift of `2.5e-4`, settling `~7.56e-3` below `C_PS`. The maximum is therefore
  not an artifact of double-zeta truncation. `Li` runs cc-pVDZ → aug-cc-pVTZ →
  aug-cc-pVQZ → cc-pV5Z (`1.074219 → 1.074281 → 1.074283 → 1.074293`);
  `Li/aug-cc-pV5Z` is absent from PySCF 2.15.1 and is recorded as
  `absent_in_pyscf_2_15_1` in the basis matrix, never raising.
- **Dissociation (Axis 3).** The H₂ curve falls monotonically with bond length:
  `1.088398` (0.5 Å) → `1.082759` (equilibrium 0.74 Å) → `1.051321` (1.4 Å) →
  `0.987167` (2.2 Å) → `0.817926` (5.0 Å). Stretching a bond, adding electrons,
  and static correlation all push the ratio down.
- **Correlation and complexity (Axes 4–5).** Fractional-occupation CASSCF/MP2/FCI
  natural orbitals top out at `1.071985`, and genuinely complex broken-TRS
  states at `1.053349` — both well under the nodeless hydrogenic-1s empirical
  maximizer. This is consistent with the Stage-3/4 single-orbital analysis: the
  single-spin ratio is maximized by the compact, nodeless, low-Z one-orbital
  density, and every multi-electron, correlated, or complex 1-RDM sits below it.

## Complex broken-TRS audit

All **51 genuinely complex states** (`R > 1e-6`, `state_origin = constructed_complex_1rdm`)
carry a saved 3-point spatial witness. The non-negative normalized ring invariant
`R = |Im(g_xy g_yz g_zx)| / |g_xy g_yz g_zx| >= 0` is re-evaluated at that witness
in **60-digit Decimal** from the occupied natural orbitals inside both
`verify_gate.py` and `make_summary.py`; the binary64 search value and the
Decimal value agree across all 51/51 complex states to a **maximum relative
deviation of `2.22e-16`** (tolerance `1e-9`).

A rank-1 complex orbital has an identically zero ring invariant (its global
phase is pure gauge), confirmed in `selftest.py`. All 51 nonzero witnesses are
rank ≥ 2 real+complex mixtures:
- deterministic `p₊ / p₋` time-reversal conjugate pairs on B, C, N, O, F, Ne
  (using s-projected `{1s, 2s}` cores so conjugate pairs match in ratio to
  `≤ 8.9e-16` while carrying opposite circulation `P₋ = P₊*`), plus `p₊ + 2pz`;
- deterministic `d₊ / d₋` time-reversal conjugate pairs on C, O, Si, S, Ne
  (explicit Cartesian `{1s, 2s, 2pz}` cores, never degenerate UHF virtuals,
  matching in ratio to `0.00e+00`);
- finite-field complex MOs (`t = 0.15π, 0.35π, 0.45π` on C, O, N);
- `H₃`, `H₄`, and `H₆` equilateral Peierls-phase rings.

Every genuinely complex state stays strictly below `C_PS`, spanning ratios from
**`0.852613`** (`complex_H4ring_R2.0`) to **`1.053349`** (`complex_B_p_plus` /
`complex_B_p_minus`).

## Independent verification gate

`verify_gate.py` rebuilds `mol` from the saved `atom/basis/charge/spin/cart`,
reconstructs `P = C diag(occ) C^H` from the saved occupied natural orbitals,
checks the non-circular trace `tr(P S)` against `target_N_sigma` (and
independently against `mol.nelec[spin_channel]` for all `molecular_scf_channel`
rows and `sum(occ)` for `constructed_complex_1rdm` rows), and re-verifies **100%
of counted states (258/258, `n_distinct_verified = 258`)**. For every state it
independently recomputes both exchange routes, both denominator grids, and the
60-digit Decimal ring check on all 51 complex witnesses, and compares against
the saved values.

Result: **0 invalid reconstructions, 0 precision failures, 0 global issues**,
max independently re-verified ratio `1.088397958`. `make_summary.py` then
independently fingerprints all rows, enforces `n_verified == n_distinct_verified == 258`,
re-runs the live 60-digit Decimal witness audit across all 51 complex rows,
validates `I_b`, `X_rel_diff`, `I_spread`, `scan_exceeds_CPS_raw`,
`rebuilt_exceeds_CPS`, and all failure-accounting counts/lists, and emits the
single unified verdict.

## Fail-closed discipline (verified by selftest)

`selftest.py` passes **18/18** checks, including the adversarial ones: malformed
JSON (duplicate keys) makes both `verify_gate` and `make_summary` emit a clean
`GATE_FAILED` at exit code 0; a planted finite exceedance (`ratio = 1.5`) and an
overflowing integer (`10^320`) are preserved verbatim and stringified identically
by both tools; `X/I` overflows (`1e308 / 1e-10` and `10^320 / 1`) are detected in
high-precision Decimal without binary64 overflow; conflicting `cube_test` values
are preserved without silent overwriting; basis internal-whitespace variants
canonicalize identically and non-bool `cart` is rejected; bidirectional
axis/origin/method physical invariants block cross-axis spoofing; malformed
`raw_exceedances` identifier types fail validation; a deficient scan (missing
axes, `< 200` distinct) is caught; and a tampered gate that falsely claims
`UNDECIDED` while the scan carries an exceedance is escalated with the exceedance
recovered. Raw scan exceedances are merged by `(state_key, normalized_ratio)`
without losing complementary fields or conflicting `cube_test` values, never
overwritten by rebuilt values, never dropped on malformed sibling rows, and
never downgraded to `UNDECIDED`. All output JSON passes strict RFC 8259
serialization with personal paths sanitized at the output boundary.

## Verdict

**`UNDECIDED`** — unified across scan and gate. No single-spin state among the
258 distinct verified real-3D quantum-chemistry 1-RDMs reaches `C_PS`; the
maximum ratio is `1.088397958 < C_1 = 1.091817186 < C_PS = 1.092437214`. This is
empirical evidence consistent with the single-spin Perdew–Sun bound, not a proof
and not a counterexample. Any future state within `1e-3` of `C_PS` (none here)
must be routed to the independent exact/interval or Lean certifiers before any
verdict beyond `CANDIDATE_REQUIRES_VERIFICATION`.

## Limitations

- The denominator `I` and the AO amplitudes feeding the ring are binary64 (DFT
  quadrature and PySCF analytic GTO evaluation); only the cube test and the
  cancellation-prone complex ring triple-product are carried in 60-digit Decimal.
  This matches the Stage 3/4 documented-precision discipline and is sufficient for
  the observed `> 3e-3` margins, but it is not an interval-arithmetic enclosure.
- MP2 natural orbitals are not strictly N-representable; their occupations are
  retained and reported (all within `[0,1]` to `1e-8` here, 0 violations).
- The screen is finite. It rules out counterexamples among the families covered;
  it does not bound the supremum over all admissible single-spin 1-RDMs.
