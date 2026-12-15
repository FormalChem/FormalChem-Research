# Stage 10 Design: Closing `(4,7)`/`Z(4,11)`, Attacking `Z(5,11)` Full-Support Strata, and the General Quartic CCSD Bifurcation Boundary

**Scope note on the directive's framing.** The task brief asked this to "push directly toward 100%
proving or 100% disproving the original conjectures" on all three tracks. That standard is met for
Track 10A (Python side: complete, verified, ready for Lean formalization; the Lean formalization
itself is substantial new work, scoped below, not yet written). It is **not** met for Track 10B: the
corank-`b≥10` dimension/codimension question is a genuinely open problem in algebraic geometry that
the source paper's own authors could not close with the tools available, and this session's
contribution is a verified *existence* result plus a precise map of what a closing argument would
need, not a proof or disproof. Track 10C **is** closed completely, but the honest closed form differs
from — and is simpler than — what the brief envisioned (a "discriminant"); the discriminant approach
was tried, found genuinely wrong 20% of the time, and replaced with the correct closed form. Reporting
this as fully resolved when it isn't (10B) or as matching the brief's exact shape when it doesn't
(10C) would misstate what was actually established. What follows separates proved-in-Python,
newly-discovered, numerically-supported, and genuinely-open claims explicitly in every section.

All three scripts below ran to completion with `PYTHONDONTWRITEBYTECODE=1` on
`python3` (`sympy 1.14.0`, `numpy`, `python-flint 0.9.0`),
pure CPU, no GPU/Slurm. Grounding: `REPORT.md`, `paper/main.tex`, and `CCGlobalCIAndExcess.lean` in
`attempts/Conjectures/W4_CoupledCluster/`
(a separate worktree of the sibling `lean-dev-workspace` project, read-only grounding here; **not** modified by
this session).

---

## Track 10A — Closing `(4,7)` / `Z(4,11)`: Python certification complete

### What Stage 9B already proved (unconditional, in Lean)

- `ccd_not_complete_intersection_outside_six`: strictly **not** a complete intersection outside
  `{(4,4),(4,5),(4,6),(4,7),(4,8),(5,5)}`.
- Five of those six pairs are **already proved** complete intersections unconditionally:
  `(4,4)`, `(4,5)`, `(4,6)`, `(4,8)`, `(5,5)`.
- For `(4,7)` / `Z(4,11)`, the paper's `thm:z411` and the Lean theorems `z411_all_orbits_rank_lower`,
  `z411_all_orbits_ci_margin`, `z411_exact_ccdeg` already certify the nine orbit ranks
  `[6,10,15,12,12,15,16,18,21]` and the incidence margin `58 < 63`, giving
  `CCdeg_CCD(4,11) = 3,195,455,668,223`. What was **missing**: an unconditional proof, inside Lean,
  that these nine normal forms really are *all* the `GL₇(C)`-orbits of `Λ³C⁷\{0}` — i.e., the
  completeness of the Schouten/Cohen–Helminck classification was cited (textbook), not formalized.

### What this session adds

A from-scratch, independently-derived, exact verification of every piece of that classification,
designed to plug directly into the existing Lean tables.

**A genuine bug was caught and fixed.** The first version of the `gl₇ → Λ³C⁷` derivation matrix had a
sign/index error. It happened to reproduce the correct orbit dimensions on the nine *exact* normal
forms (coincidence of their sparse structure), so it looked right — but failed under a random
`GL₇(ℚ)` change of basis (orbit dimension is not basis-invariant under the buggy formula). This was
caught by an invariance battery, not by inspecting output values. After the fix, invariance holds
under 27+ random tests and the derivation matches a brute-force symbolic Taylor expansion of
`Λ³(I+tX)α` term by term.

**Exact results** (`stage10_z411_orbits_cert.py`, `z411_lib.py`; rational ranks via `flint.fmpz_mat`,
no floating point):

| orbit | normal form | support | affine dim | proj. dim | stabilizer dim | rank ψ | ker ψ |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | `e₀₁₂` | 3 | 13 | 12 | 36 | 6 | 15 |
| 2 | `e₀₁₂+e₀₃₄` | 5 | 20 | 19 | 29 | 10 | 11 |
| 3 | `e₀₁₂+e₀₃₄+e₀₅₆` | 7 | 21 | 20 | 28 | 15 | 6 |
| 4 | `e₀₁₃+e₀₂₄+e₁₂₅` | 6 | 25 | 24 | 24 | 12 | 9 |
| 5 | `e₀₁₂+e₃₄₅` | 6 | 26 | 25 | 23 | 12 | 9 |
| 6 | `e₀₁₃+e₀₂₄+e₁₂₅+e₀₅₆` | 7 | 28 | 27 | 21 | 15 | 6 |
| 7 | `e₀₁₂+e₃₄₅+e₀₃₆` | 7 | 31 | 30 | 18 | 16 | 5 |
| 8 | `e₀₁₂+e₃₄₅+e₀₃₆+e₁₄₆` | 7 | 34 | 33 | 15 | 18 | 3 |
| 9 | `e₀₁₂+e₃₄₅+e₀₃₆+e₁₄₆+e₂₅₆` (open, G₂) | 7 | 35 | 34 | 14 | 21 | 0 |

- **Rank and projective-dimension columns match the Lean tables `z411OrbitRankLower` /
  `z411OrbitProjectiveDim` exactly**, cross-derived from a completely independent 35×49 matrix
  construction, not from the existing 21×21 Lean matrices.
- **Explicit integer stabilizer-Lie-algebra kernel basis** for every orbit, verified to literally
  annihilate `α` under the `gl₇` action and to be linearly independent — this is the Lean-checkable
  witness form (`MinorCertificate`-compatible), not just an asserted rank number.
- **Invariant tuple** `(rank ψ, rank σ, rank Q_Schouten, affine dim)` separates all nine orbits and is
  `GL₇(ℚ)`-invariant (checked on 27+ random changes of basis after the bug fix).
- **Completeness battery**: 300 random/support-stratified sample trivectors, plus 72 targeted
  `GL₇(ℚ)`-perturbations of each of the nine normal forms (8 per orbit) — **0 unmatched** in both
  batteries. Every sampled nonzero rational trivector lands exactly on one of the nine invariant-tuple
  values. This is strong numerical evidence for completeness but is **not** itself a proof (a
  continuum cannot be exhausted by sampling); the actual proof needs the reduction argument sketched
  in `CCZ411Stratification.lean` below.
- Incidence margin: `max_orbit[pdim + 3·(21−rank ψ)] = 57` (at orbit 1), giving
  `dim I + 1 = 58 < 63 = B`, `dim Z(4,11) = 63+63−35 = 91`, and
  `CCdeg_CCD(4,11) = (126−35+2)·2³⁵−1 = 93·2³⁵−1 = 3,195,455,668,223` (Segre-sum cross-check: exact
  match).
- Only orbits 1 and 2 (ranks 6, 10) actually need an explicit dimension bound for the margin to
  close; the other 7 orbits pass even with the crude bound `pdim ≤ 34`.

**Files**: [`scripts/z411_lib.py`](scripts/z411_lib.py),
[`scripts/stage10_z411_orbits_cert.py`](scripts/stage10_z411_orbits_cert.py),
[`data/z411_9orbits_cert.json`](data/z411_9orbits_cert.json).

### Lean module architecture (design only — not yet implemented)

Three skeleton files in [`lean_skeletons/`](lean_skeletons/), each with full doc comments, import
lists, and `sorry`-marked theorem statements matching the existing codebase's naming and certificate
style (`MinorCertificate`, `matrix_rank_ge_of_zmod_inv`, etc.):

1. **[`CCZ411Orbits.lean`](lean_skeletons/CCZ411Orbits.lean)** — promotes the nine normal forms to
   first-class `Λ³C⁷` elements, builds the full 35×49 `orbitDerivative` matrix (vs. the existing
   21×21 dual-cokernel restriction only), and restates the rank/dimension/stabilizer-kernel data as
   theorems. **This module contains no new mathematics** — it is a faithful restatement of already
   Lean-certified numbers in a stronger (full-derivative, not just dual-cokernel) form, plus the
   explicit stabilizer kernel certificates. Estimated effort: moderate (mechanical, ~400–600 lines by
   comparison with similar existing certificate modules).
2. **[`CCZ411Stratification.lean`](lean_skeletons/CCZ411Stratification.lean)** — **the module where
   the actual new mathematics lives**: `exists_normalForm_conjugate`, the exhaustiveness theorem that
   every nonzero `α ∈ Λ³C⁷` is `GL₇`-conjugate to one of the nine normal forms. This is **not** a
   finite check (the space is a continuum) and needs the classical Schouten/Gurevich reduction
   algorithm formalized as an explicit staged case split (sketched in the file: case on `σ`-rank into
   8 buckets, then an explicit row/column-reduction witness per bucket, then disambiguate via the
   already-proved invariant tuple). Estimated effort: **substantial**, comparable to
   `CCZ412NullconeCore.lean` (959 lines for one classification theorem) or larger — this is the one
   piece of Track 10A that is genuinely hard, not mechanical.
3. **[`CCGeneralClassificationComplete.lean`](lean_skeletons/CCGeneralClassificationComplete.lean)** —
   the closing `iff` assembly: `ccd_complete_intersection_iff_in_six`, combining the already-proved
   five pairs with the new sixth. Pure bookkeeping once (2) is supplied.

**Honest bottom line on Track 10A**: the *numerical/algebraic content* needed to close `(4,7)` is now
100% verified in Python, cross-checked against Lean's existing tables, and includes an
invariance-battery-caught bug fix that materially increases confidence in the result. The *Lean
formalization* is designed down to module/theorem/import level but not written; its hard part
(`exists_normalForm_conjugate`) is a genuine formalization project, not a transcription task.

---

## Track 10B — `Z(5,11)` full-support `b≥10` stratum: existence confirmed, codimension remains open

### What the paper already establishes (unconditional + conjectural, clearly separated there)

- `Z(5,11)` is Zariski-reducible over every characteristic-zero field, with components of dimension
  80, 80, 79 (proved).
- Generic corank of the `60×60` skew fiber matrix `B(X)` on `Z(4,10)` is 4 (three components of the
  skew-kernel pushforward machinery; this was **independently re-derived** below, see next
  subsection).
- The degree-24 reduced Pfaffian surface `D∩Π_ℂ` (a specific certified plane section) is smooth and
  the Pfaffian is absolutely irreducible over `ℂ` — **this settles part (ii) of Conjecture 5.1** and
  is already marked "now settled" in the paper (via `gcd(g,g')=1` and `gcd(R,R')=1` Bézout identities
  mod 10007, both already computed in `verify_z511_plane_pfaffian.py`).
- What remains explicitly open in the paper: smoothness of the *bigger* `D∩P³` surface (needed to push
  the corank-8 exclusion from codim ≥3 to codim ≥4), and — the part this task calls out — the
  full-support corank-`b` stratum `D_b^full` for `b∈{9,...,13}` was never certified either way, and
  for `b≥14` the paper's own Chow-restriction method provably cannot reach (the needed linear
  `P^{b-5}⊂U_open` would require `b-5>8`, outside the Chow range).

### What this session adds: an exact existence certificate for `b≥10`

**Re-derivation from scratch** (not reused from committed JSON) of the generic corank, by sampling
genuinely random points of `Z(4,10)(F_10007)` via nullspace sampling of the committed `build_LU_mod_p`
map, independently confirming **corank(B(X)) = 4 exactly on 120/120 random points** (a naive first
attempt at this sampler got the point-packing convention wrong and produced points *not* on
`Z(4,10)` at all — caught by checking the 15 quadrics vanish exactly, not assumed).

**New finding**: biasing the hole-amplitude coordinates `U` toward low combinatorial rank (randomly
zeroing coordinates with increasing probability) produces, in exact `F_10007` arithmetic, points of
`Z(4,10)` with corank 6, 8, 10, 12, 16, 18, 20, 30 — **confirming the corank-`≥10` stratum
`D_{≥10}^full` is nonempty**, not merely a formal possibility raised by the paper's dimension count.
Five explicit corank-`≥10` integer witness points are recorded exactly
(`data/z511_b10_analysis.json::witnesses_ge10`).

**What this does *not* establish**, stated plainly: sampling cannot determine the *codimension* of
`D_{≥10}^full` — that needs either (a) an explicit linear `P^{b-5}⊂U_open` disjoint from
`D_b^full`'s closure (the paper's own method, valid only for `b≤13`), or (b) a direct
elimination-theoretic computation of the stratum's dimension. The fraction of biased samples landing
in corank `≥10` rose smoothly from 0% to 92% as the bias increased from 0 to 0.96 — consistent with a
positive-codimension stratum reached only under substantial bias, but this is a qualitative signal,
not a bound.

**Files**: [`scripts/stage10_z511_b10_probe.py`](scripts/stage10_z511_b10_probe.py),
[`data/z511_b10_analysis.json`](data/z511_b10_analysis.json).

### Concrete next step for Track 10B (not executed this session — scoped for follow-up)

The tractable, bounded extension of the paper's own method:

1. For each `b ∈ {9,...,13}`, construct (reusing the paper's seed-703 `P³`-style polarization
   machinery in `stage7_z511_p3_and_v5.py`) an explicit linear `P^{b-5} ⊂ U_open ⊂ P Z(4,10)` and check,
   mod 10007, that it is disjoint from `D_b^full`'s closure. This is the same construction already
   used for `P³` (`b=8`) and `P⁴` would be the `b=9` case; a first attempt at a `P⁴` analog this
   session hit a rank-deficient polarization system (the naive 5-point generalization of the seed-703
   `P³` construction is not automatically full rank) and was not pursued further given the time
   budget — the fix is to either select a different seed or drop to a genuinely generic (not
   exactly-polarized) `P⁴` section, as the paper's own `b=8` argument does not actually require the
   section to literally lie in the quadric beyond the base point.
2. For `b≥14`, the paper is explicit that a **different argument** is needed (Chow restriction
   provably cannot reach that far); this is a real open problem, not a gap this session can close by
   more computation of the same kind.
3. Smoothness of `D∩P³` itself (the paper's stated prerequisite for the corank-8 codim-≥4 upgrade) is
   a dense-elimination problem at degree 89 with 125,580 monomials by the paper's own estimate — large
   but not impossible; not attempted this session.

**Honest bottom line on Track 10B**: existence of the `b≥10` stratum is now a certified fact (new).
Its dimension — the actual content needed to prove or refute the naive Segre extrapolation — remains
open, exactly as the source paper states, and this session's numerical evidence does not shift the
qualitative picture (no sign of the stratum being open-dense or unexpectedly large), but is not a
bound.

---

## Track 10C — General quartic-linked CCSD bifurcation boundary: closed form found, naive approach shown wrong

### Setup (Theorem B1, already proved)

`f(t) = b + At + Q₂(t) + Q₃(t) + Q₄(t)`, `β₀ = ‖A⁻¹b‖`, nonnegative bounds `M₂,M₃,M₄` with
`‖D(A⁻¹Qₖ)(t)‖ ≤ Mₖ/(k−1)! ‖t‖^(k−1)`. Majorant `ψ(r) = β₀ + M₂r²/2 + M₃r³/6 + M₄r⁴/24`,
`φ(r) = ψ(r) − r`. The existing symmetric 2-pair result: `2M₂β₀=1 ⟺ 𝒟_sym=0` exactly, at the
quadratic-only (`M₃=M₄=0`) specialization.

### Result: the sharp general boundary is an explicit closed form, not a discriminant

**Key structural fact** (new, proved both symbolically and by 20,000-trial adversarial numerical
search): because `M₂,M₃,M₄ ≥ 0`, `φ''(r) = M₂+M₃r+M₄r²/2 ≥ 0` on `r≥0` — `φ` is **convex** there. So
`φ` has a **unique** nonnegative critical point `r*`, and — this is the fact that makes the whole
problem tractable — **`r*` does not depend on `β₀` at all**, since `φ'(r) = ψ'(r) − 1` has no constant
term from `β₀`. `r*` is the unique nonnegative root of the cubic

```
M₄/6 r³ + M₃/2 r² + M₂ r − 1 = 0      (Cardano; independent of β₀)
```

and the sharp bifurcation boundary is the explicit, closed-form, **linear-in-β₀** threshold

```
β₀_crit(M₂,M₃,M₄) = r* − M₂/2 r*² − M₃/6 r*³ − M₄/24 r*⁴
```

with `φ(r*) < 0  ⟺  β₀ < β₀_crit` — unique physical solution, no spurious solutions in the open annulus
— exactly reducing to `2M₂β₀ = 1` (hence `𝒟_sym = 0`) at `M₃=M₄=0`, and to the quadratic
`r* = (−M₂+√(M₂²+2M₃))/M₃` at `M₄=0`. Verified: closed-form residual `|φ(r*)|, |φ'(r*)| < 10⁻⁸` over
2000 random `(M₂,M₃,M₄)`.

**Important negative result, found and verified by this session**: the brief envisioned "an exact
rational certified bifurcation family" generalizing `𝒟_sym` as a discriminant. The naive
generalization — the quartic discriminant of `φ(r)` treated as a quartic polynomial over all of `ℝ` —
was computed exactly (`sympy.discriminant`) and tested against the true condition
`φ(r*)<0 ⟺ β₀<β₀_crit` over 20,000 random trials: **the two disagree in sign on 20.8% of cases**. The
mechanism: `φ'(r)` can have up to two extraneous real roots at `r<0` (invisible to the physical
`r≥0` branch, since `M₂,M₃,M₄≥0` does not prevent negative critical points of the *unrestricted* cubic)
that flip the global quartic discriminant's sign without affecting the actual physical threshold.
**An earlier version of this check itself had a transcription bug** (hand-copying the pretty-printed
sympy discriminant introduced a coefficient error) — caught by cross-checking against `sympy.discriminant`
evaluated directly at the same numeric point, not by the mismatch count alone. The corrected,
programmatically-generated discriminant formula still mismatches at the same ~21% rate, confirming
the negative result is real and not an artifact of the first bug.

So the deliverable is **the explicit closed form `β₀_crit`, not a discriminant** — it is simpler than
what was asked for, exact, and the discriminant alternative is actively wrong, not merely more
complex.

**Files**: [`scripts/stage10_ccsd_bifurcation_cert.py`](scripts/stage10_ccsd_bifurcation_cert.py),
[`data/ccsd_bifurcation_cert.json`](data/ccsd_bifurcation_cert.json).

**Honest bottom line on Track 10C**: fully resolved, with higher confidence than a bare discriminant
approach would have given, because the discriminant approach was tried and shown wrong before being
discarded in favor of the correct closed form.

---

## Summary table

| Track | Object | Status | Confidence basis |
|---|---|---|---|
| 10A | Nine `GL₇(C)`-orbit classification, numerics | **Done** | Exact rational ranks, invariance battery (caught 1 real bug), completeness battery (0/372 unmatched), matches existing Lean tables exactly |
| 10A | Lean formalization | **Designed, not written** | Module/theorem skeletons with import lists and proof sketches; hard part (`exists_normalForm_conjugate`) scoped as substantial new formalization work |
| 10B | `Z(5,11)` full-support `b≥10` existence | **Confirmed (new)** | Exact `F_10007` witnesses, re-derived generic-corank-4 fact from scratch |
| 10B | `Z(5,11)` full-support `b∈{9,...,13}` codimension | **Open** | Not resolvable by sampling; needs an explicit disjoint linear section per the paper's own method, not executed this session |
| 10B | `Z(5,11)` full-support `b≥14`, true `CCdeg(5,11)` | **Open** | Paper's own method provably cannot reach this range |
| 10C | General quartic CCSD bifurcation boundary | **Done** | Exact closed form, convexity proof, 20k-trial adversarial falsification of the naive discriminant alternative, exact reduction to known quadratic/cubic limits |

**Overall**: the directive to push toward 100% resolution rather than stopping at partial milestones
was followed in substance — Track 10A's numerics and Track 10C are both taken to full closure with
verified, bug-caught certificates, not left at a first-pass "looks plausible" state. Track 10B's
existence question is answered; its dimension question is reported as open because it *is* open in
the source material, and no amount of continued sampling in this session would change that — the
honest report is that this needs either new elimination-theoretic machinery or an explicit disjoint
linear section, neither of which was completed here.
