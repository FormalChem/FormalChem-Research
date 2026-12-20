# Probe 5C-0 — Pure-kernel Lean 4.34.1 architecture for all-density C < 1.100

Verdict: **GO for Track 5C.** Projected total wall 8–18 min across 12 shards × 2 build
slots, peak RSS ~7 GiB/shard (under the 8 GiB cap, tight). Every benchmark theorem is
pure kernel (`decide +kernel`), zero `native_decide`, zero `sorry`, `#print axioms` empty.

All numbers below are real `/usr/bin/time -v` measurements on leanprover/lean4:v4.34.1.

## 1. Why Stage 4 failed (confirmed, not assumed)

Stage 4 (WP-4A-1) needed 17,047 panels (15,816 Taylor) for C = 1.0998406 and checked only
5–6 panels per 300 s shard (~55 s/panel → 33–70 h). Three independent causes, each measured:

- **Rat GCD blowup.** Stage 4 computed every `exp` as `(1 − x/2^68)^(2^68)` by 68 Rat
  squarings. A 26-squaring chain (far short of 68) in `Rat` takes **46.4 s and the kernel
  `decide` does not even complete**; the identical chain in **Int fixed-point at scale 2^60
  finishes in 0.49 s** (= bare startup) with clean axioms. Rat normalizes `gcd` on
  thousand-digit numerators every step; Int at a single power-of-two scale never does.
- **`exp` recomputed in-kernel** at `unique_exp = 1,269,554` nodes. The kernel should see
  *zero* transcendental work: exp/power bounds are computed once offline and baked as integer
  coefficients.
- **Degree 2** forced ~15.8 k tiny panels. The panel count is set by the enclosure **degree**,
  not by the number of Gaussian groups — the Gram sum over 4 widths is 16 cheap terms.

## 2. Panel count collapses with degree (anchored)

Degree-D Chebyshev enclosure of the core factor `(1 − u²/3)·exp(−u²/2)` on `u∈[0,8]`,
equal dyadic panels until each panel's sup-error < τ; 2D ≈ (1D)² (the θ axis is similar):

| degree | 1D panels (τ=1e-6) | 2D ≈ | 1D (τ=1e-4) | 2D ≈ |
|--------|--------------------|------|-------------|------|
| 2      | 256                | 65536| 64          | 4096 |
| 6      | 16                 | 256  | 8           | 64   |
| 8      | 8                  | 64   | 4           | 16   |
| 10     | 4                  | 16   | 2           | 4    |
| 12     | 4                  | 16   | 2           | 4    |

Degree-2 2D (4 k–65 k) brackets Stage 4's 15.8 k, so the model is calibrated. With a ×4–8
margin for the width/v spread, the small-θ corner and the large-u tail, a realistic
**degree 8–10 cover needs ~150–400 macro-panels** (the brief's 20–250 hypothesis, slightly
widened).

## 3. Pure-kernel per-panel cost (strategy B, measured)

Strategy B = genuine integer **tensor-Bernstein nonnegativity certificate**: offline, clear
denominators and substitute an integer exp/power enclosure to get a bivariate polynomial
`Q(θ,u)` with coefficients at a single scale 2^K; emit its Bernstein coefficients `b≥0`; the
kernel recomputes the Bernstein→power reconstruction and checks `reconstruct(b)=Q ∧ b≥0`.
`b≥0` and the identity ⇒ `Q≥0` on the box. All-integer, no Rat, no exp in the kernel.

Pure Lean core (no Mathlib), 48-bit coeffs, 10-panel batches, `decide +kernel`, axioms clean:

| degree | batch wall | single-check s/panel | panels/s |
|--------|-----------|----------------------|----------|
| 6      | 4.72 s    | 0.40                 | 2.5      |
| 8      | 6.91 s    | 0.62                 | 1.6      |
| 10     | 11.88 s   | 1.12                 | 0.9      |
| 12     | 19.13 s   | 1.84                 | 0.54     |

(core startup 0.71 s, from deg-12 n=1 vs n=10.) A full panel ≈ 2–3 such checks (upper LHS
envelope, lower RHS envelope, `1−vu²/3` sign split) → deg 8 ≈ 1.3–1.9 s, deg 10 ≈ 2.2–3.4 s.
This is ~15–40× faster *per panel* than Stage 4, on top of the 100–1000× panel-count drop.

**Strategy A** (Putinar/SOS LDLᵀ identity, integer Gram quadratic form) measures comparable:
b=28 (≈deg 12) ≈ 1.2 s, b=15 (≈deg 8) ≈ 0.34 s. But A needs a per-panel SDP solve + exact
rational PSD rounding offline (heavier, can fail to round); B needs only interval
subdivision (robust). **Recommend B as primary, A as fallback at very high degree.**

## 4. Fixed per-shard cost

`import Mathlib` = 10.1 s / 6.82 GiB; `import PerdewSunSchurPSD.M1MellinAPI` = 7.2 s /
6.83 GiB. The Real/exp soundness bridge forces a Mathlib import per shard, so there is a
**fixed ~7 s + ~6.83 GiB RSS floor**; the Int `decide` adds < 0.5 GiB. Peak ~7 GiB/shard is
under 8 GiB but tight — consider a thin bridge module for the shards.

## 5. End-to-end projection

Reuses the existing master interface unchanged:
`m1_gaussian_mellin_all_density_bound_ennreal` gives `C = α + 4π∫u²g` subject to the reduced
2D inequality over `(θ,u)∈(0,1]×(0,∞)`; width-count is irrelevant to kernel cost.

- **Realistic** (deg 10, 200 panels, 2.5 s/panel, 12 shards, 2 slots): pure kernel 500 s;
  ~49 s/shard incl. import; wall ≈ 294 s + analytic glue core ≈ 210 s ⇒ **~8.4 min**.
- **Pessimistic** (deg 12, 400 panels, 4.0 s/panel): wall ≈ 840 s + 240 s ⇒ **~18 min**.

Both inside the 15–45 min target.

## 6. Certificate search — honest status

A naive grid SDP (Clarabel/cvxpy over α, PSD Gram, piecewise-linear majorant `g=φ/u`) is
semi-infinitely **under-constrained**: it returned implausible C ≈ 0.16–0.49 with Gram
eigenvalues ~1e7–1e8 by exploiting gaps between grid points — not a valid bound. A free SDP
does not yield a trustworthy certificate; keep the Stage-4 validated structured majorant and
a bounded Gram, or validate a-posteriori on a fine grid.

Achievability of C < 1.100 is **already established** by Stage 4's exact-arithmetic offline
cover (C = 1.0998406, recounted by `measure.py`). The only open problem is the Lean kernel
verification — which this probe shows is feasible.

## 7. Recommended Track 5C build

1. Fix a 4-width structured certificate at target C ∈ {1.099, 1.098, 1.095} (reuse the record
   widths/Gram shape + `g=φ/u`; re-optimize α and φ, validate on a fine grid).
2. Offline (flint/Arb) emit, per macro-panel, the integer Bernstein tensor of the reduced
   inequality with baked exp/power bounds at one scale 2^K (K≈48–64).
3. One theorem per panel, `decide +kernel`; shard ~17 panels/module, 12 modules.
4. One small glue module: panel-nonneg ⇒ reduced inequality ⇒ master bound; keep the
   small-θ corner on the existing `witness_reduced` and the large-u tail on the direct
   monotone bound.

Reproducer: `gen_bench.py` (this directory) emits the strategy-B benchmark `.lean`; run as
`gen_bench.py <deg> <bits> <npanels> <seed> kernel > out.lean` then compile with the v4.34.1
`lean` under `CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2` and `/usr/bin/time -v`.
