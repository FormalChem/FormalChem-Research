/-
Stage 10A design skeleton -- CCZ411Orbits.lean

Target: leanprover/lean4:v4.34.1 (the toolchain actually pinned by the
grounding worktree's `lean-toolchain`; the task brief names v4.36.0, which is
not yet the pinned toolchain -- use whichever is current at implementation
time, the content below does not depend on the patch version).

Purpose: classify the nine GL_7(C)-orbits of nonzero trivectors in Lambda^3 C^7
(Schouten 1931; Cohen-Helminck 1988), proved by EXHIBITING for each of a finite
list of integer normal forms an explicit stabilizer-Lie-algebra kernel
certificate, and proving these nine normal forms are pairwise non-conjugate via
an integer-valued invariant tuple. This module does NOT yet prove completeness
(every nonzero alpha reduces to one of the nine forms); that is the content of
`CCZ411Stratification.lean`'s companion reduction lemma, built on top of the
row/column elementary-operation argument sketched below.

This mirrors `CCGlobalCIAndExcess.lean`'s existing private defs
`z411Orbit1..9` / `z411OrbitMatrix` / `z411OrbitRankLower` /
`z411OrbitProjectiveDim`, which already encode the dual-cokernel ranks
(6,10,15,12,12,15,16,18,21) and projective dimensions (12,19,20,24,25,27,30,33,34)
used by `z411_all_orbits_ci_margin`. This module supplies the MISSING piece:
a direct proof that these nine ranks/dimensions are exactly the orbit data of
the nine normal forms, by exhibiting the full 35x49 derivative matrix
(not just its 21x21 dual-cokernel submatrix) and its kernel.

Python grounding (exact `flint.fmpz_mat` rational-rank arithmetic, no floats):
  Conjectures/CoupledCluster/stage10_design/scripts/z411_lib.py
  Conjectures/CoupledCluster/stage10_design/scripts/stage10_z411_orbits_cert.py
  Conjectures/CoupledCluster/stage10_design/data/z411_9orbits_cert.json
-/

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import W4_CoupledCluster.CCGlobalCIAndExcess

set_option autoImplicit false

open scoped BigOperators Matrix
open W4_CoupledCluster.CCGlobalCIAndExcess

namespace W4_CoupledCluster.CCZ411Orbits

/-! ## 1. The nine normal forms, as `Fin 35 → ℤ` vectors over the
`combinations (Fin 7) 3` basis used by `z411Orbit1 .. z411Orbit9`.

These are literally the nonzero-support patterns already private-def'd in
`CCGlobalCIAndExcess.lean` as the columns generating `z411Orbit1 .. z411Orbit9`
(the matrices there ARE the 21x21 dual-cokernel restriction of the derivative
of these same nine vectors); here we promote them to first-class public
`Lambda3C7` elements and build the FULL 35x49 derivative so that `orbit_dim`
below is literally `(derivative alpha).rank`, matching Python's
`z411_lib.orbit_matrix` / `orbit_dim` exactly (cross-checked by
`stage10_z411_orbits_cert.py`, which independently re-derives every rank from
first principles and catches basis-dependent bugs via a `GL_7(ℚ)`-invariance
battery -- do not re-derive the sign convention from scratch without that
battery, an earlier draft of the Python derivative had a sign bug that the
nine fixed normal forms alone did not expose).
-/

abbrev Triple7 := {t : Fin 7 × Fin 7 × Fin 7 // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- `Lambda^3 C^7` as `Fin 35 → ℚ`, indexed by the 35 increasing triples, matching
the `combinations(range(7), 3)` enumeration order used in `z411_lib.TRIPLES`. -/
abbrev Lam3C7 := Fin 35 → ℚ

/-- The nine Schouten/Cohen-Helminck normal forms (as sparse `ℤ`-combinations
of the 35 basis triples, to be instantiated with the EXACT same index order as
`z411_lib.TRIPLES`/`z411Orbit1..9`). Left as `sorry`-free data once the index
bijection `Fin 35 ≃ Triple7` is fixed; the values themselves are {0,±1}. -/
def normalForm : Fin 9 → Lam3C7 := sorry
  -- e.g. normalForm 0 = e_{012}
  --      normalForm 8 = e_{012} + e_{345} + e_{036} + e_{146} + e_{256}  (open G2 orbit)

/-- The 35x49 derivative matrix of the `gl_7` action on `Lam3C7` at a point
`alpha`, column `(p,q) : Fin 7 × Fin 7` is `E_{pq} . alpha`. This is the
PROMOTION of `z411OrbitMatrix` (which only records the 21x21 dual-cokernel
restriction) to the full tangent-space computation; its rank is the affine
orbit dimension. -/
def orbitDerivative (alpha : Lam3C7) : Matrix (Fin 35) (Fin 7 × Fin 7) ℚ := sorry

/-- Affine orbit dimension := rank of `orbitDerivative`. -/
def orbitAffineDim (alpha : Lam3C7) : ℕ := (orbitDerivative alpha).rank

/-! ## 2. Exact rank/dimension certificates for the nine normal forms.

These restate, as THEOREMS about `orbitAffineDim` (not merely about the
pre-existing 21x21 `z411OrbitMatrix`), the table already present in
`z411OrbitRankLower` / `z411OrbitProjectiveDim`:
  ranks       6, 10, 15, 12, 12, 15, 16, 18, 21   (dual-cokernel ranks, unchanged)
  affine dims 13,20, 21, 25, 26, 28, 31, 34, 35    (orbitAffineDim, NEW)
  projective  12,19, 20, 24, 25, 27, 30, 33, 34    (= affine dim - 1, matches
                                                      z411OrbitProjectiveDim exactly)

Proof strategy per orbit (mirrors the existing `MinorCertificate` +
`matrix_rank_ge_of_zmod_inv` machinery in `CCGlobalCIAndExcess.lean`, §"section
Certificates"): exhibit an explicit `affineDim`-sized minor of `orbitDerivative`
with a right inverse mod 10007 (upper bound on nullity via rank lower bound,
lower bound on rank via the kernel certificate below), giving BOTH inequalities
needed for `orbitAffineDim (normalForm i) = affineDimTable i` by `le_antisymm`.
-/

def orbitAffineDimTable : Fin 9 → ℕ := ![13, 20, 21, 25, 26, 28, 31, 34, 35]

theorem orbitAffineDim_eq (i : Fin 9) :
    orbitAffineDim (normalForm i) = orbitAffineDimTable i := sorry

/-- Projective dimension recovers exactly the pre-existing
`z411OrbitProjectiveDim` table; this is the bridge lemma connecting the new
35x49 computation to the already-proved `z411_all_orbits_ci_margin`. -/
theorem orbitAffineDim_sub_one_eq_z411OrbitProjectiveDim (i : Fin 9) :
    orbitAffineDim (normalForm i) - 1 = z411OrbitProjectiveDim i := sorry

/-! ## 3. Explicit stabilizer kernel certificate.

For each orbit, an explicit `ℤ`-basis of `ker (orbitDerivative (normalForm i))`
of size `49 - orbitAffineDimTable i`, together with a proof that every basis
vector annihilates `normalForm i` under the `gl_7` action (not merely that it
lies in the kernel of SOME matrix -- the Python certificate
`stage10_z411_orbits_cert.py::orbit_record` builds exactly this and checks it
against the action directly, independent of the derivative-matrix
construction, catching derivative-matrix bugs that a bare rank computation
would not).
-/

def stabilizerKernelBasis (i : Fin 9) :
    Fin (49 - orbitAffineDimTable i) → (Fin 7 × Fin 7 → ℤ) := sorry

theorem stabilizerKernelBasis_annihilates (i : Fin 9)
    (k : Fin (49 - orbitAffineDimTable i)) :
    orbitDerivative (normalForm i) *ᵥ (fun pq => (stabilizerKernelBasis i k pq : ℚ)) = 0 :=
  sorry

/-! ## 4. Pairwise non-conjugacy via the invariant tuple.

`(dualCokernelRank, sigmaRank, schoutenQRank, orbitAffineDim)` (the Python
`z411_lib.psi_rank, sigma_rank, q_rank` plus `orbit_dim`) is `GL_7`-invariant
by functoriality of each construction, and takes nine pairwise-distinct values
on the nine normal forms (verified exactly in Python on 300 random +
stratified samples and 72 targeted `GL_7(ℚ)`-perturbations, 0 unmatched,
`z411_9orbits_cert.json::invariant_tuple_separates`). This gives the
PAIRWISE-DISTINCT half of the nine-orbit classification unconditionally; the
EXHAUSTIVE half (every nonzero alpha is `GL_7`-conjugate to one of the nine)
is `CCZ411Stratification.lean`'s row/column reduction argument, which is
algorithmic (Schouten's elementary-operations normal-form reduction) rather
than a finite check, and is the one genuinely new piece of mathematics beyond
restating the existing Lean tables.
-/

def invariantTuple (alpha : Lam3C7) : ℕ × ℕ × ℕ × ℕ := sorry
  -- (z411OrbitRankLower-style dual-cokernel rank, sigma rank, Schouten-Q rank,
  --  orbitAffineDim)

theorem invariantTuple_injective_on_normalForms :
    Function.Injective (invariantTuple ∘ normalForm) := sorry

theorem invariantTuple_GL7_invariant (g : Matrix (Fin 7) (Fin 7) ℚ) (hg : g.det ≠ 0)
    (alpha : Lam3C7) :
    invariantTuple (sorry /- GL(7) action of g on alpha -/) = invariantTuple alpha := sorry

end W4_CoupledCluster.CCZ411Orbits
