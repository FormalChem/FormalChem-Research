# Probe 5D-0 — PySCF Real-3D Single-Spin Perdew–Sun Exchange-Ratio Pilot

Calibrated pilot pipeline (PySCF 2.15.1, CPU, 2 threads) for the single-spin
exchange ratio

    X[gamma_sigma] = 1/2 * int int |gamma_sigma(x,y)|^2 / |x-y| dx dy
    I[rho_sigma]   = int rho_sigma(x)^{4/3} dx
    ratio = X / I   <=   C_PS = (1174/1000) * (3/4) (6/pi)^{1/3}
                          = 1.0924372144738434

Reference constants: `C_Dirac = (3/4)(6/pi)^{1/3} = 0.9305257363491001`,
Stage-3 Lane–Emden `C_1 = 1.0918171857861902`. All numbers live in
`PROBE_5D0_RESULT.json` (strict RFC 8259, no personal paths, no NaN/Infinity).

## Pipeline (files)
- `ps_core.py` — exact constants + 60-digit Decimal `cube_test`
  (`32*pi*1000^3*r^3 - 81*1174^3`); `X` via get_k and via the direct
  `int2e` 4-index contraction; complex Hermitian `P = P_R + i P_I` handled by
  the split `X = 1/2 Tr(P_R K[P_R]) + 1/2 sum (ml|nk) P_{I,mn} P_{I,lk}`
  (positive sign for antisymmetric `P_I`); `I` via two independent DFT grids;
  gauge-invariant 3-point ring invariant `Im[gamma(x,y)gamma(y,z)gamma(z,x)]`.
- `ps_systems.py` — builders (UHF atoms/molecules, CASSCF/MP2 natural
  orbitals, complex broken-TRS states).
- `ps_pilot.py` — calibration + 32-state screen; writes the result JSON.

Run: `OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2
PYTHONDONTWRITEBYTECODE=1 python -B ps_pilot.py` (~13 s wall).

## Calibration (all pass)
| benchmark | exact ratio | residual | tol |
|---|---|---|---|
| single normalized 1s Gaussian primitive, `2^{-1/2}(4/3)^{3/2}` | 1.0886621079036347 | 1.5e-14 | < 1e-10 |
| H-atom 1s Slater, `(20/27)pi^{1/3}` (aug-cc-pV5Z) | 1.0848828796752024 | 2.3e-6 | < 1e-4 |

Numeric H-atom `X = 0.31249455` vs exact `5/16 = 0.3125` (5e-6). Decimal
`cube_test` is correctly signed at `C_PS` and `C_PS ± 1e-9`.

Cross-route health across the whole pilot:
- `X` get_k vs direct `int2e`: max relative difference **4.2e-15** (machine
  precision; checked on every state with `nao <= 36`, including all complex
  states via the explicit `P_I` contraction — zero sign bug).
- `I` two grids (treutler L5 vs mura–knowles L7): max relative spread
  **2.3e-8**.
- Single-spin occupation spectrum of `S^{1/2} P_sigma S^{1/2}` in `[0,1]` for
  every state (0 violations), including CASSCF/MP2 fractional natural orbitals.

## Screen result (32 single-spin states)
Regimes covered: atoms H…Kr (alpha, plus beta for open-shell C/N/O); stretched
H2 (R = 0.74/2.0/4.0 Å, UHF + CASSCF(2,2) natural orbitals); one-electron
stretched H2+; N2 at R = 1.10/2.50 Å (UHF + MP2 natural orbitals); LiH; Be2;
C-atom CASSCF(4,4); and four genuinely complex broken-TRS 1-RDMs.

**Highest ratio observed = 1.0851311 (atom H, alpha).** Margins: to `C_1`
**+6.69e-3**, to `C_PS` **+7.31e-3**. No state reaches `C_PS` (or `C_1`);
`cube_test <= 0` everywhere → overall verdict **NO_EXCEEDANCE_ALL_BELOW_C_PS**.
Zero `CANDIDATE_REQUIRES_VERIFICATION` flags.

Top ratios: H 1.08513, H2(0.74) 1.08276, He 1.08021, LiH 1.07640, Li 1.07422.
The ratio rises toward the nodeless single-orbital / low-Z limit and *falls*
with: more electrons (Kr 0.985), bond stretching (H2 at 4.0 Å → 0.855; H2+
0.831), and static correlation (H2 CASSCF 0.684; N2 MP2 0.974) — i.e. the
hydrogenic 1s density is the empirical pilot maximizer, and every multi-electron
/ correlated / complex 1-RDM sits well below it. This is consistent with the
Stage-3/4 M1 single-orbital analysis.

Complex broken-TRS states are genuinely complex (gauge-invariant ring
invariant `|R| > 1e-6`: C `9.3e-5`, O `8.2e-5`, Ne `1.6e-5`, H3-ring
`3.0e-6`) and all stay below `C_PS` (0.98–1.05). Note a rank-1 complex orbital
has identically-zero ring invariant (its global phase is pure gauge) — a
genuine broken-TRS witness requires rank >= 2 with a real + complex mixture,
which these states realize.

## Track 5D specification (input to STAGE5_PLAN.md)
The pilot pipeline is calibrated and cheap (~0.3–0.9 s/state). Full Track 5D
should scale it along these axes, keeping the same dual-route `X`, dual-grid
`I`, occupation-bound, and ring-invariant guards plus the verdict discipline
(any raw `ratio >= C_PS` → `CANDIDATE_REQUIRES_VERIFICATION`, never
`COUNTEREXAMPLE` without independent double route + 60-digit Decimal `cube_test`
+ external exact certification):

1. **Basis-set convergence / cusp sensitivity.** The reported ratios are at
   cc-pVDZ; extend the high-ratio low-Z states (H, He, Li, H2) through
   aug-cc-pVTZ/QZ/5Z to bound basis-incompleteness drift of the maximum (the
   H-atom aug-cc-pV5Z result already converges `X` to 5e-6). Target: certify
   `sup ratio` margin to `C_1`/`C_PS` is not an artifact of DZ truncation.
2. **Denser real-QC sweep.** Full first/second-row atoms with all ionization
   stages and spin states; bond-dissociation curves (H2, N2, F2, LiH, C2,
   Be2) on a fine grid; both spin channels; ROHF vs UHF vs CASSCF natural
   orbitals to map the ratio landscape vs multiplicity and correlation.
3. **Fractional-occupation stress.** CASSCF/DMRG and FCI natural orbitals for
   strongly correlated stretched systems (push toward the degenerate limit
   where per-spin occupations approach the idempotent boundary), the regime
   most likely to probe the Stage-4 M1 beyond-single-orbital bound.
4. **Complex / magnetic regime.** Systematic p_± / d_± occupations and
   finite-field (GIAO / London-orbital) 1-RDMs across C/N/O/Ne and ring
   molecules (H3, H4, benzene-like), scanning field strength and ring size;
   report ring invariant and 60-digit Decimal ring re-check for every complex
   state, since the complex channel is where the exchange `X` gains its
   antisymmetric `P_I` contribution.
5. **Exact-certification hand-off.** For any state within, say, 1e-3 of `C_PS`
   (none in this pilot), freeze the AO integrals and 1-RDM and route to the
   independent double-route + Decimal `cube_test` + external exact certifier
   before any verdict beyond `CANDIDATE_REQUIRES_VERIFICATION`.

Expected scale: a few hundred states, still CPU-only and minutes-scale per
basis tier; the dominant cost is CASSCF/larger-basis `X`, both already
exercised here.
