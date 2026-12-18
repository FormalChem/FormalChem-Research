import Conjectures.CoupledCluster.CCN2ERIData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 25000

namespace W4_CoupledCluster.CCN2Integrals
open CCH4PolyEnvelope CCBeH2Integrals.Packed
open CCBeH2Integrals (boysF boysF_smooth boysF_zero_arg K PolyEnv)
open CCBeH2Integrals.Bank (readRow unpack zeroEnv)
open Set MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

namespace Chol
open _root_.W4_CoupledCluster.CCN2Integrals.Sym _root_.W4_CoupledCluster.CCN2Integrals.Bank

/-- Real LDLᵀ Cholesky quantities for a 3×3 block `(i0, i1, i2)`. -/
structure Block3 (i0 i1 i2 : AO) where
  d0 : ℝ → ℝ
  l10 : ℝ → ℝ
  l20 : ℝ → ℝ
  d1 : ℝ → ℝ
  u21 : ℝ → ℝ
  l21 : ℝ → ℝ
  d2 : ℝ → ℝ

def block3Of (i0 i1 i2 : AO) : Block3 i0 i1 i2 where
  d0 R := n2SAOOverlap R i0 i0
  l10 R := n2SAOOverlap R i0 i1 / n2SAOOverlap R i0 i0
  l20 R := n2SAOOverlap R i0 i2 / n2SAOOverlap R i0 i0
  d1 R := n2SAOOverlap R i1 i1 - n2SAOOverlap R i0 i1 * (n2SAOOverlap R i0 i1 / n2SAOOverlap R i0 i0)
  u21 R := n2SAOOverlap R i1 i2 - n2SAOOverlap R i0 i2 * (n2SAOOverlap R i0 i1 / n2SAOOverlap R i0 i0)
  l21 R := (n2SAOOverlap R i1 i2 - n2SAOOverlap R i0 i2 * (n2SAOOverlap R i0 i1 / n2SAOOverlap R i0 i0)) /
    (n2SAOOverlap R i1 i1 - n2SAOOverlap R i0 i1 * (n2SAOOverlap R i0 i1 / n2SAOOverlap R i0 i0))
  d2 R := n2SAOOverlap R i2 i2 -
    n2SAOOverlap R i0 i2 * (n2SAOOverlap R i0 i2 / n2SAOOverlap R i0 i0) -
    (n2SAOOverlap R i1 i2 - n2SAOOverlap R i0 i2 * (n2SAOOverlap R i0 i1 / n2SAOOverlap R i0 i0)) *
      ((n2SAOOverlap R i1 i2 - n2SAOOverlap R i0 i2 * (n2SAOOverlap R i0 i1 / n2SAOOverlap R i0 i0)) /
       (n2SAOOverlap R i1 i1 - n2SAOOverlap R i0 i1 * (n2SAOOverlap R i0 i1 / n2SAOOverlap R i0 i0)))

def agB : Block3 0 1 2 := block3Of 0 1 2
def b1uB : Block3 3 4 5 := block3Of 3 4 5

def pivot (i : AO) (R : ℝ) : ℝ :=
  match i with
  | 0 => agB.d0 R
  | 1 => agB.d1 R
  | 2 => agB.d2 R
  | 3 => b1uB.d0 R
  | 4 => b1uB.d1 R
  | 5 => b1uB.d2 R
  | 6 => n2SAOOverlap R 6 6
  | 7 => n2SAOOverlap R 7 7
  | 8 => n2SAOOverlap R 8 8
  | 9 => n2SAOOverlap R 9 9

/-- Unit lower-triangular matrix `L_0` with `L_0 * diag(pivot) * L_0ᵀ = n2SAOOverlap`. -/
def unitL (R : ℝ) : Mat := fun i j =>
  if i = j then 1
  else if i = 1 ∧ j = 0 then agB.l10 R
  else if i = 2 ∧ j = 0 then agB.l20 R
  else if i = 2 ∧ j = 1 then agB.l21 R
  else if i = 4 ∧ j = 3 then b1uB.l10 R
  else if i = 5 ∧ j = 3 then b1uB.l20 R
  else if i = 5 ∧ j = 4 then b1uB.l21 R
  else 0

/-- Unit upper-triangular matrix `U_0 = L_0^{-T}` with `U_0ᵀ * n2SAOOverlap * U_0 = diag(pivot)`. -/
def unitU (R : ℝ) : Mat := fun i j =>
  if i = j then 1
  else if i = 0 ∧ j = 1 then -(agB.l10 R)
  else if i = 0 ∧ j = 2 then agB.l10 R * agB.l21 R - agB.l20 R
  else if i = 1 ∧ j = 2 then -(agB.l21 R)
  else if i = 3 ∧ j = 4 then -(b1uB.l10 R)
  else if i = 3 ∧ j = 5 then b1uB.l10 R * b1uB.l21 R - b1uB.l20 R
  else if i = 4 ∧ j = 5 then -(b1uB.l21 R)
  else 0

/-- Taylor models for a 3×3 Cholesky block on subinterval `s`. -/
structure Block3TM where
  d0 : TM
  invD0 : TM
  l10 : TM
  l20 : TM
  d1 : TM
  invD1 : TM
  u21 : TM
  l21 : TM
  d2 : TM

/-- Build a 3×3 Cholesky `Block3TM` from pre-evaluated upper-triangle overlap TMs (degree-18 fit). -/
def block3TMOf (s00 s01 s02 s11 s12 s22 : TM) (h0 h1 : List ℤ) : Block3TM :=
  let s00 := N2TM.fitN 18 s00
  let s01 := N2TM.fitN 18 s01
  let s02 := N2TM.fitN 18 s02
  let s11 := N2TM.fitN 18 s11
  let s12 := N2TM.fitN 18 s12
  let s22 := N2TM.fitN 18 s22
  let invD0 := N2TM.invTM s00 h0
  let l10 := N2TM.fitN 18 (s01.mul invD0)
  let l20 := N2TM.fitN 18 (s02.mul invD0)
  let d1 := N2TM.fitN 18 (s11.sub (s01.mul l10))
  let invD1 := N2TM.invTM d1 h1
  let u21 := N2TM.fitN 18 (s12.sub (s02.mul l10))
  let l21 := N2TM.fitN 18 (u21.mul invD1)
  let d2 := N2TM.fitN 18 ((s22.sub (s02.mul l20)).sub (u21.mul l21))
  ⟨s00, invD0, l10, l20, d1, invD1, u21, l21, d2⟩

/-- Strict call-by-value variant of `block3TMOf` for single-pass `decide +kernel`. -/
def forceBlock3TMOf (s00 s01 s02 s11 s12 s22 : TM) (h0 h1 : List ℤ) : Block3TM :=
  N2TM.forceTM (N2TM.fitN 18 s00) fun s00 =>
  N2TM.forceTM (N2TM.fitN 18 s01) fun s01 =>
  N2TM.forceTM (N2TM.fitN 18 s02) fun s02 =>
  N2TM.forceTM (N2TM.fitN 18 s11) fun s11 =>
  N2TM.forceTM (N2TM.fitN 18 s12) fun s12 =>
  N2TM.forceTM (N2TM.fitN 18 s22) fun s22 =>
  N2TM.forceTM (N2TM.invTM s00 h0) fun invD0 =>
  N2TM.forceTM (N2TM.fitN 18 (s01.mul invD0)) fun l10 =>
  N2TM.forceTM (N2TM.fitN 18 (s02.mul invD0)) fun l20 =>
  N2TM.forceTM (N2TM.fitN 18 (s11.sub (s01.mul l10))) fun d1 =>
  N2TM.forceTM (N2TM.invTM d1 h1) fun invD1 =>
  N2TM.forceTM (N2TM.fitN 18 (s12.sub (s02.mul l10))) fun u21 =>
  N2TM.forceTM (N2TM.fitN 18 (u21.mul invD1)) fun l21 =>
  N2TM.forceTM (N2TM.fitN 18 ((s22.sub (s02.mul l20)).sub (u21.mul l21))) fun d2 =>
  ⟨s00, invD0, l10, l20, d1, invD1, u21, l21, d2⟩

theorem forceBlock3TMOf_eq (s00 s01 s02 s11 s12 s22 : TM) (h0 h1 : List ℤ) :
    forceBlock3TMOf s00 s01 s02 s11 s12 s22 h0 h1 = block3TMOf s00 s01 s02 s11 s12 s22 h0 h1 := by
  simp only [forceBlock3TMOf, block3TMOf, N2TM.forceTM_eq]

def forceBlock3TM {α : Type} (B : Block3TM) (f : Block3TM → α) : α :=
  match B with
  | ⟨d0, invD0, l10, l20, d1, invD1, u21, l21, d2⟩ =>
    N2TM.forceTM d0 fun d0 => N2TM.forceTM invD0 fun invD0 =>
    N2TM.forceTM l10 fun l10 => N2TM.forceTM l20 fun l20 =>
    N2TM.forceTM d1 fun d1 => N2TM.forceTM invD1 fun invD1 =>
    N2TM.forceTM u21 fun u21 => N2TM.forceTM l21 fun l21 =>
    N2TM.forceTM d2 fun d2 => f ⟨d0, invD0, l10, l20, d1, invD1, u21, l21, d2⟩

theorem forceBlock3TM_eq {α : Type} (B : Block3TM) (f : Block3TM → α) : forceBlock3TM B f = f B := by
  cases B; simp [forceBlock3TM, N2TM.forceTM_eq]

def block3TM (s : SubInt) (i0 i1 i2 : AO) (h0 h1 : List ℤ) : Block3TM :=
  block3TMOf
    (FastTM.toTM (FastTM.fastOverlap s i0 i0))
    (FastTM.toTM (FastTM.fastOverlap s i0 i1))
    (FastTM.toTM (FastTM.fastOverlap s i0 i2))
    (FastTM.toTM (FastTM.fastOverlap s i1 i1))
    (FastTM.toTM (FastTM.fastOverlap s i1 i2))
    (FastTM.toTM (FastTM.fastOverlap s i2 i2)) h0 h1

def agTM (s : SubInt) : Block3TM := block3TM s 0 1 2 (cholInvHints s 0) (cholInvHints s 1)
def b1uTM (s : SubInt) : Block3TM := block3TM s 3 4 5 (cholInvHints s 2) (cholInvHints s 3)

def pivotTM (s : SubInt) (i : AO) : TM :=
  match i with
  | 0 => (agTM s).d0
  | 1 => (agTM s).d1
  | 2 => (agTM s).d2
  | 3 => (b1uTM s).d0
  | 4 => (b1uTM s).d1
  | 5 => (b1uTM s).d2
  | 6 => N2TM.fitN 18 (FastTM.toTM (FastTM.fastOverlap s 6 6))
  | 7 => N2TM.fitN 18 (FastTM.toTM (FastTM.fastOverlap s 7 7))
  | 8 => N2TM.fitN 18 (FastTM.toTM (FastTM.fastOverlap s 8 8))
  | 9 => N2TM.fitN 18 (FastTM.toTM (FastTM.fastOverlap s 9 9))

def sqrtPivotTM (s : SubInt) (i : AO) : TM :=
  N2TM.sqrtTM (pivotTM s i) (cholSqrtHints s i)

def invRootPivotTM (s : SubInt) (i : AO) : TM :=
  N2TM.invRootTM (pivotTM s i) (cholInvRootHints s i)

def cholLTM (s : SubInt) (i j : AO) : TM :=
  if i = j then sqrtPivotTM s j
  else if i = 1 ∧ j = 0 then (agTM s).l10.mul (sqrtPivotTM s 0)
  else if i = 2 ∧ j = 0 then (agTM s).l20.mul (sqrtPivotTM s 0)
  else if i = 2 ∧ j = 1 then (agTM s).l21.mul (sqrtPivotTM s 1)
  else if i = 4 ∧ j = 3 then (b1uTM s).l10.mul (sqrtPivotTM s 3)
  else if i = 5 ∧ j = 3 then (b1uTM s).l20.mul (sqrtPivotTM s 3)
  else if i = 5 ∧ j = 4 then (b1uTM s).l21.mul (sqrtPivotTM s 4)
  else TM.exact 0

def cholInvTTM (s : SubInt) (i j : AO) : TM :=
  if i = j then invRootPivotTM s j
  else if i = 0 ∧ j = 1 then ((agTM s).l10.neg).mul (invRootPivotTM s 1)
  else if i = 0 ∧ j = 2 then (((agTM s).l10.mul (agTM s).l21).sub (agTM s).l20).mul (invRootPivotTM s 2)
  else if i = 1 ∧ j = 2 then ((agTM s).l21.neg).mul (invRootPivotTM s 2)
  else if i = 3 ∧ j = 4 then ((b1uTM s).l10.neg).mul (invRootPivotTM s 4)
  else if i = 3 ∧ j = 5 then (((b1uTM s).l10.mul (b1uTM s).l21).sub (b1uTM s).l20).mul (invRootPivotTM s 5)
  else if i = 4 ∧ j = 5 then ((b1uTM s).l21.neg).mul (invRootPivotTM s 5)
  else TM.exact 0

def checkOvOk
    (o00 o01 o02 o11 o12 o22 o33 o34 o35 o44 o45 o55 o66 o77 o88 o99 : FastTM.NatTM) : Bool :=
  o00.ok && o01.ok && o02.ok && o11.ok && o12.ok && o22.ok &&
  o33.ok && o34.ok && o35.ok && o44.ok && o45.ok && o55.ok &&
  o66.ok && o77.ok && o88.ok && o99.ok

def checkOvEnv (s : SubInt)
    (t00 t01 t02 t11 t12 t22 t33 t34 t35 t44 t45 t55 t66 t77 t88 t99 : TM) : Bool :=
  checkTol epsSAO (overlapEnv s 0 0) t00 && checkTol epsSAO (overlapEnv s 0 1) t01 &&
  checkTol epsSAO (overlapEnv s 0 2) t02 && checkTol epsSAO (overlapEnv s 1 1) t11 &&
  checkTol epsSAO (overlapEnv s 1 2) t12 && checkTol epsSAO (overlapEnv s 2 2) t22 &&
  checkTol epsSAO (overlapEnv s 3 3) t33 && checkTol epsSAO (overlapEnv s 3 4) t34 &&
  checkTol epsSAO (overlapEnv s 3 5) t35 && checkTol epsSAO (overlapEnv s 4 4) t44 &&
  checkTol epsSAO (overlapEnv s 4 5) t45 && checkTol epsSAO (overlapEnv s 5 5) t55 &&
  checkTol epsSAO (overlapEnv s 6 6) t66 && checkTol epsSAO (overlapEnv s 7 7) t77 &&
  checkTol epsSAO (overlapEnv s 8 8) t88 && checkTol epsSAO (overlapEnv s 9 9) t99

def checkPiv (ag b1 : Block3TM) (d6 d7 d8 d9 : TM) : Bool :=
  N2TM.safeHalf ag.d0 && N2TM.safeHalf ag.d1 && N2TM.safeHalf ag.d2 &&
  N2TM.safeHalf b1.d0 && N2TM.safeHalf b1.d1 && N2TM.safeHalf b1.d2 &&
  N2TM.safeHalf d6 && N2TM.safeHalf d7 && N2TM.safeHalf d8 && N2TM.safeHalf d9

def checkCholL (s : SubInt) (ag b1 : Block3TM)
    (sq0 sq1 sq2 sq3 sq4 sq5 sq6 sq7 sq8 sq9 : TM) : Bool :=
  checkTol epsSAO (cholLEnv s 0 0) sq0 &&
  checkTol epsSAO (cholLEnv s 1 0) (ag.l10.mul sq0) &&
  checkTol epsSAO (cholLEnv s 1 1) sq1 &&
  checkTol epsSAO (cholLEnv s 2 0) (ag.l20.mul sq0) &&
  checkTol epsSAO (cholLEnv s 2 1) (ag.l21.mul sq1) &&
  checkTol epsSAO (cholLEnv s 2 2) sq2 &&
  checkTol epsSAO (cholLEnv s 3 3) sq3 &&
  checkTol epsSAO (cholLEnv s 4 3) (b1.l10.mul sq3) &&
  checkTol epsSAO (cholLEnv s 4 4) sq4 &&
  checkTol epsSAO (cholLEnv s 5 3) (b1.l20.mul sq3) &&
  checkTol epsSAO (cholLEnv s 5 4) (b1.l21.mul sq4) &&
  checkTol epsSAO (cholLEnv s 5 5) sq5 &&
  checkTol epsSAO (cholLEnv s 6 6) sq6 &&
  checkTol epsSAO (cholLEnv s 7 7) sq7 &&
  checkTol epsSAO (cholLEnv s 8 8) sq8 &&
  checkTol epsSAO (cholLEnv s 9 9) sq9

def checkCholX (s : SubInt) (ag b1 : Block3TM)
    (ir0 ir1 ir2 ir3 ir4 ir5 ir6 ir7 ir8 ir9 : TM) : Bool :=
  checkTol epsSAO (cholInvTEnv s 0 0) ir0 &&
  checkTol epsSAO (cholInvTEnv s 0 1) ((ag.l10.neg).mul ir1) &&
  checkTol epsSAO (cholInvTEnv s 0 2) (((ag.l10.mul ag.l21).sub ag.l20).mul ir2) &&
  checkTol epsSAO (cholInvTEnv s 1 1) ir1 &&
  checkTol epsSAO (cholInvTEnv s 1 2) ((ag.l21.neg).mul ir2) &&
  checkTol epsSAO (cholInvTEnv s 2 2) ir2 &&
  checkTol epsSAO (cholInvTEnv s 3 3) ir3 &&
  checkTol epsSAO (cholInvTEnv s 3 4) ((b1.l10.neg).mul ir4) &&
  checkTol epsSAO (cholInvTEnv s 3 5) (((b1.l10.mul b1.l21).sub b1.l20).mul ir5) &&
  checkTol epsSAO (cholInvTEnv s 4 4) ir4 &&
  checkTol epsSAO (cholInvTEnv s 4 5) ((b1.l21.neg).mul ir5) &&
  checkTol epsSAO (cholInvTEnv s 5 5) ir5 &&
  checkTol epsSAO (cholInvTEnv s 6 6) ir6 &&
  checkTol epsSAO (cholInvTEnv s 7 7) ir7 &&
  checkTol epsSAO (cholInvTEnv s 8 8) ir8 &&
  checkTol epsSAO (cholInvTEnv s 9 9) ir9

/-- Single-pass strict check of all 16 overlap TMs (ok + envelope), all 10 Cholesky pivots (`≥ 1/2`),
and all 16 nonzero `L` and `L^{-T}` envelopes, forcing every intermediate TM ONCE per `s`. -/
def overlapCholCheck (s : SubInt) : Bool :=
  FastTM.forceNatTM (FastTM.fastOverlap s 0 0) fun o00 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 0 1) fun o01 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 0 2) fun o02 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 1 1) fun o11 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 1 2) fun o12 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 2 2) fun o22 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 3 3) fun o33 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 3 4) fun o34 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 3 5) fun o35 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 4 4) fun o44 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 4 5) fun o45 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 5 5) fun o55 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 6 6) fun o66 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 7 7) fun o77 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 8 8) fun o88 =>
  FastTM.forceNatTM (FastTM.fastOverlap s 9 9) fun o99 =>
  N2TM.forceTM (FastTM.toTM o00) fun t00 => N2TM.forceTM (FastTM.toTM o01) fun t01 =>
  N2TM.forceTM (FastTM.toTM o02) fun t02 => N2TM.forceTM (FastTM.toTM o11) fun t11 =>
  N2TM.forceTM (FastTM.toTM o12) fun t12 => N2TM.forceTM (FastTM.toTM o22) fun t22 =>
  N2TM.forceTM (FastTM.toTM o33) fun t33 => N2TM.forceTM (FastTM.toTM o34) fun t34 =>
  N2TM.forceTM (FastTM.toTM o35) fun t35 => N2TM.forceTM (FastTM.toTM o44) fun t44 =>
  N2TM.forceTM (FastTM.toTM o45) fun t45 => N2TM.forceTM (FastTM.toTM o55) fun t55 =>
  N2TM.forceTM (FastTM.toTM o66) fun t66 => N2TM.forceTM (FastTM.toTM o77) fun t77 =>
  N2TM.forceTM (FastTM.toTM o88) fun t88 => N2TM.forceTM (FastTM.toTM o99) fun t99 =>
  forceBlock3TM (forceBlock3TMOf t00 t01 t02 t11 t12 t22 (cholInvHints s 0) (cholInvHints s 1)) fun ag =>
  forceBlock3TM (forceBlock3TMOf t33 t34 t35 t44 t45 t55 (cholInvHints s 2) (cholInvHints s 3)) fun b1 =>
  N2TM.forceTM (N2TM.fitN 18 t66) fun d6 => N2TM.forceTM (N2TM.fitN 18 t77) fun d7 =>
  N2TM.forceTM (N2TM.fitN 18 t88) fun d8 => N2TM.forceTM (N2TM.fitN 18 t99) fun d9 =>
  N2TM.forceTM (N2TM.sqrtTM ag.d0 (cholSqrtHints s 0)) fun sq0 =>
  N2TM.forceTM (N2TM.sqrtTM ag.d1 (cholSqrtHints s 1)) fun sq1 =>
  N2TM.forceTM (N2TM.sqrtTM ag.d2 (cholSqrtHints s 2)) fun sq2 =>
  N2TM.forceTM (N2TM.sqrtTM b1.d0 (cholSqrtHints s 3)) fun sq3 =>
  N2TM.forceTM (N2TM.sqrtTM b1.d1 (cholSqrtHints s 4)) fun sq4 =>
  N2TM.forceTM (N2TM.sqrtTM b1.d2 (cholSqrtHints s 5)) fun sq5 =>
  N2TM.forceTM (N2TM.sqrtTM d6 (cholSqrtHints s 6)) fun sq6 =>
  N2TM.forceTM (N2TM.sqrtTM d7 (cholSqrtHints s 7)) fun sq7 =>
  N2TM.forceTM (N2TM.sqrtTM d8 (cholSqrtHints s 8)) fun sq8 =>
  N2TM.forceTM (N2TM.sqrtTM d9 (cholSqrtHints s 9)) fun sq9 =>
  N2TM.forceTM (N2TM.invRootTM ag.d0 (cholInvRootHints s 0)) fun ir0 =>
  N2TM.forceTM (N2TM.invRootTM ag.d1 (cholInvRootHints s 1)) fun ir1 =>
  N2TM.forceTM (N2TM.invRootTM ag.d2 (cholInvRootHints s 2)) fun ir2 =>
  N2TM.forceTM (N2TM.invRootTM b1.d0 (cholInvRootHints s 3)) fun ir3 =>
  N2TM.forceTM (N2TM.invRootTM b1.d1 (cholInvRootHints s 4)) fun ir4 =>
  N2TM.forceTM (N2TM.invRootTM b1.d2 (cholInvRootHints s 5)) fun ir5 =>
  N2TM.forceTM (N2TM.invRootTM d6 (cholInvRootHints s 6)) fun ir6 =>
  N2TM.forceTM (N2TM.invRootTM d7 (cholInvRootHints s 7)) fun ir7 =>
  N2TM.forceTM (N2TM.invRootTM d8 (cholInvRootHints s 8)) fun ir8 =>
  N2TM.forceTM (N2TM.invRootTM d9 (cholInvRootHints s 9)) fun ir9 =>
  checkOvOk o00 o01 o02 o11 o12 o22 o33 o34 o35 o44 o45 o55 o66 o77 o88 o99 &&
  checkOvEnv s t00 t01 t02 t11 t12 t22 t33 t34 t35 t44 t45 t55 t66 t77 t88 t99 &&
  checkPiv ag b1 d6 d7 d8 d9 &&
  checkCholL s ag b1 sq0 sq1 sq2 sq3 sq4 sq5 sq6 sq7 sq8 sq9 &&
  checkCholX s ag b1 ir0 ir1 ir2 ir3 ir4 ir5 ir6 ir7 ir8 ir9

def eqPolyEnv (a b : PolyEnv) : Bool :=
  decide (a.coeff = b.coeff ∧ a.quotient = b.quotient)

theorem eqPolyEnv_eq {a b : PolyEnv} (h : eqPolyEnv a b = true) : a = b := by
  cases a; cases b
  simp only [eqPolyEnv, decide_eq_true_eq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

-- Check the first chart alongside the one-center representatives to keep
-- the two kernel reductions in separate modules.
set_option maxHeartbeats 15000000 in
theorem overlap_chol_left : overlapCholCheck 0 = true := by decide +kernel

end Chol

namespace Bank
open FastTM CCN2ERIData.FastERI

def coreFastCheck (s : SubInt) (i j : AO) : Bool :=
  checkTol epsSAO (coreEnv s i j) (FastTM.toTM (FastTM.fastCore s i j))

-- The same two-center AO entries occur in both sigma blocks. Evaluate them
-- with the canonical Fin indices before applying the SAO signs.
private def sharedCore (s : SubInt) (i j : AO) : NatTM :=
  if Sym.irrep i = Sym.irrep j then
    fastSelect (min i j) fun a => fastSelect (max i j) fun b =>
      canonicalAO a fun a => canonicalAO b fun b =>
        fastAdd (collect fun p => collect fun q => fastPrimKinetic s a b p q)
          (collect fun p => collect fun q => fastPrimNuclear s a b p q)
  else scalar 0

def sharedCoreCheck (s : SubInt) (i j : AO) : Bool :=
  checkTol epsSAO (coreEnv s i j) (toTM (sharedCore s i j))

theorem sharedCoreCheck_eq (s : SubInt) (i j : AO) :
    sharedCoreCheck s i j = coreFastCheck s i j := by
  have key (a : AO) (f : AO → NatTM) : canonicalAO a f = f a := by
    rw [canonicalAO, Series.bindNat_eq, show Fin.ofNat 10 a.val = a from Fin.ext (Nat.mod_eq_of_lt a.isLt)]
  simp only [sharedCoreCheck, coreFastCheck, sharedCore, fastCore, key]

set_option maxHeartbeats 20000000 in
private theorem shared_core_left : ∀ i j : AO, i ≤ j → sharedCoreCheck 0 i j = true := by
  decide +kernel

theorem core_upper_0 (i j : AO) (h : i ≤ j) : coreFastCheck 0 i j = true :=
  (sharedCoreCheck_eq 0 i j).symm.trans (shared_core_left i j h)

end Bank

end
end W4_CoupledCluster.CCN2Integrals

set_option Elab.async false
set_option maxHeartbeats 15000000

/-!
# N2 STO-3G 1-Center AO ERI Verification Shard 0 (24 constant representatives)
-/

namespace W4_CoupledCluster.CCN2ERI0

open CCN2Integrals
open CCN2ERIData
open CCN2ERIData.FastERI (aoEriCheck checkBatch checkBatch_sound oneCenterIdxs)

private def b1 : List (Fin 199) := [0, 1, 5, 9, 11]
private def b2 : List (Fin 199) := [22, 42, 53]
private def b3 : List (Fin 199) := [26, 30, 32, 44, 57]
private def b4 : List (Fin 199) := [123, 126, 128, 135, 142]
private def b5 : List (Fin 199) := [171, 173, 175, 180, 183]
private def b6 : List (Fin 199) := [195]

private theorem part1 : checkBatch 0 b1 = true := by decide +kernel
private theorem part2 : checkBatch 0 b2 = true := by decide +kernel
private theorem part3 : checkBatch 0 b3 = true := by decide +kernel
private theorem part4 : checkBatch 0 b4 = true := by decide +kernel
private theorem part5 : checkBatch 0 b5 = true := by decide +kernel
private theorem part6 : checkBatch 0 b6 = true := by decide +kernel

theorem oneCenter_sub0_ok : checkBatch 0 oneCenterIdxs = true := by
  rw [checkBatch, List.all_eq_true]
  intro idx hi
  have cover : ∀ j ∈ oneCenterIdxs,
      j ∈ b1 ∨ j ∈ b2 ∨ j ∈ b3 ∨ j ∈ b4 ∨ j ∈ b5 ∨ j ∈ b6 := by decide +kernel
  rcases cover idx hi with h | h | h | h | h | h
  · exact List.all_eq_true.mp part1 idx h
  · exact List.all_eq_true.mp part2 idx h
  · exact List.all_eq_true.mp part3 idx h
  · exact List.all_eq_true.mp part4 idx h
  · exact List.all_eq_true.mp part5 idx h
  · exact List.all_eq_true.mp part6 idx h

private def polyRConst (r : Atom.PolyR) : Prop :=
  r.r1 = 0 ∧ r.r2 = 0 ∧ r.r3 = 0 ∧ r.r4 = 0

private def polyUConst (P : Atom.PolyU) : Prop :=
  polyRConst P.c0 ∧ polyRConst P.c1 ∧ polyRConst P.c2 ∧ polyRConst P.c3 ∧ polyRConst P.c4

private theorem polyRConst_zero : polyRConst Atom.PolyR.zero := by simp [polyRConst, Atom.PolyR.zero]
private theorem polyRConst_ofRat (q : ℚ) : polyRConst (Atom.PolyR.ofRat q) := by
  simp [polyRConst, Atom.PolyR.ofRat]

private theorem polyRConst_add {a b : Atom.PolyR} (ha : polyRConst a) (hb : polyRConst b) :
    polyRConst (a.add b) := by
  simp [polyRConst, Atom.PolyR.add, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

private theorem polyRConst_mul {a b : Atom.PolyR} (ha : polyRConst a) (hb : polyRConst b) :
    polyRConst (a.mul b) := by
  simp [polyRConst, Atom.PolyR.mul, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

private theorem polyUConst_zero : polyUConst Atom.PolyU.zero :=
  ⟨polyRConst_zero, polyRConst_zero, polyRConst_zero, polyRConst_zero, polyRConst_zero⟩

private theorem polyUConst_one : polyUConst Atom.PolyU.one :=
  ⟨polyRConst_ofRat 1, polyRConst_zero, polyRConst_zero, polyRConst_zero, polyRConst_zero⟩

private theorem polyUConst_ofLinU (a b : ℚ) : polyUConst (Atom.PolyU.ofLinU a b) :=
  ⟨polyRConst_ofRat a, polyRConst_ofRat b, polyRConst_zero, polyRConst_zero, polyRConst_zero⟩

private theorem polyUConst_ofLinUR_zero : polyUConst (Atom.PolyU.ofLinUR 0 0) := by
  simp [polyUConst, polyRConst, Atom.PolyU.ofLinUR, Atom.PolyR.linR, Atom.PolyR.zero]

private theorem polyUConst_add {a b : Atom.PolyU} (ha : polyUConst a) (hb : polyUConst b) :
    polyUConst (a.add b) :=
  ⟨polyRConst_add ha.1 hb.1, polyRConst_add ha.2.1 hb.2.1, polyRConst_add ha.2.2.1 hb.2.2.1,
   polyRConst_add ha.2.2.2.1 hb.2.2.2.1, polyRConst_add ha.2.2.2.2 hb.2.2.2.2⟩

private theorem polyUConst_mul {a b : Atom.PolyU} (ha : polyUConst a) (hb : polyUConst b) :
    polyUConst (a.mul b) := by
  refine ⟨polyRConst_mul ha.1 hb.1,
    polyRConst_add (polyRConst_mul ha.1 hb.2.1) (polyRConst_mul ha.2.1 hb.1),
    polyRConst_add (polyRConst_add (polyRConst_mul ha.1 hb.2.2.1) (polyRConst_mul ha.2.1 hb.2.1))
      (polyRConst_mul ha.2.2.1 hb.1),
    polyRConst_add (polyRConst_add (polyRConst_add (polyRConst_mul ha.1 hb.2.2.2.1)
      (polyRConst_mul ha.2.1 hb.2.2.1)) (polyRConst_mul ha.2.2.1 hb.2.1))
      (polyRConst_mul ha.2.2.2.1 hb.1),
    polyRConst_add (polyRConst_add (polyRConst_add (polyRConst_add (polyRConst_mul ha.1 hb.2.2.2.2)
      (polyRConst_mul ha.2.1 hb.2.2.2.1)) (polyRConst_mul ha.2.2.1 hb.2.2.1))
      (polyRConst_mul ha.2.2.2.1 hb.2.1)) (polyRConst_mul ha.2.2.2.2 hb.1)⟩

private theorem polyUConst_wickZero (n1 n2 : ℕ) {s11 s22 s12 : Atom.PolyU}
    (h11 : polyUConst s11) (h22 : polyUConst s22) (h12 : polyUConst s12) :
    polyUConst (Atom.wickZero n1 n2 s11 s22 s12) := by
  unfold Atom.wickZero
  split
  · exact polyUConst_one
  · exact h11
  · exact h22
  · exact h12
  · exact polyUConst_add (polyUConst_mul h11 h22)
      (polyUConst_mul (polyUConst_ofLinU 2 0) (polyUConst_mul h12 h12))
  · exact polyUConst_zero

private theorem polyUConst_wickLegs (l : List (Bool × Atom.PolyU))
    (hl : ∀ x ∈ l, polyUConst x.2) {s11 s22 s12 : Atom.PolyU}
    (h11 : polyUConst s11) (h22 : polyUConst s22) (h12 : polyUConst s12) :
    polyUConst (Atom.wickLegs l s11 s22 s12) := by
  have hcov : ∀ b1 b2 : Bool,
      polyUConst (if b1 = false ∧ b2 = false then s11 else if b1 = true ∧ b2 = true then s22 else s12) := by
    intro b1 b2; split_ifs <;> assumption
  rcases l with _ | ⟨⟨b0, m0⟩, _ | ⟨⟨b1, m1⟩, _ | ⟨⟨b2, m2⟩, _ | ⟨⟨b3, m3⟩, _ | _⟩⟩⟩⟩
  · exact polyUConst_one
  · exact hl (b0, m0) (by simp)
  · exact polyUConst_add (polyUConst_mul (hl (b0, m0) (by simp)) (hl (b1, m1) (by simp))) (hcov b0 b1)
  · have hm0 : polyUConst m0 := hl (b0, m0) (by simp)
    have hm1 : polyUConst m1 := hl (b1, m1) (by simp)
    have hm2 : polyUConst m2 := hl (b2, m2) (by simp)
    exact polyUConst_add (polyUConst_add (polyUConst_add (polyUConst_mul (polyUConst_mul hm0 hm1) hm2)
      (polyUConst_mul hm0 (hcov b1 b2))) (polyUConst_mul hm1 (hcov b0 b2)))
      (polyUConst_mul hm2 (hcov b0 b1))
  · have hm0 : polyUConst m0 := hl (b0, m0) (by simp)
    have hm1 : polyUConst m1 := hl (b1, m1) (by simp)
    have hm2 : polyUConst m2 := hl (b2, m2) (by simp)
    have hm3 : polyUConst m3 := hl (b3, m3) (by simp)
    exact polyUConst_add (polyUConst_add (polyUConst_add
      (polyUConst_mul (polyUConst_mul hm0 hm1) (polyUConst_mul hm2 hm3))
      (polyUConst_add (polyUConst_mul (polyUConst_mul hm0 hm1) (hcov b2 b3))
        (polyUConst_add (polyUConst_mul (polyUConst_mul hm2 hm3) (hcov b0 b1))
          (polyUConst_mul (hcov b0 b1) (hcov b2 b3)))))
      (polyUConst_add (polyUConst_mul (polyUConst_mul hm0 hm2) (hcov b1 b3))
        (polyUConst_add (polyUConst_mul (polyUConst_mul hm1 hm3) (hcov b0 b2))
          (polyUConst_mul (hcov b0 b2) (hcov b1 b3)))))
      (polyUConst_add (polyUConst_mul (polyUConst_mul hm0 hm3) (hcov b1 b2))
        (polyUConst_add (polyUConst_mul (polyUConst_mul hm1 hm2) (hcov b0 b3))
          (polyUConst_mul (hcov b0 b3) (hcov b1 b2))))
  · exact polyUConst_zero

private theorem eriPoly_zero_const (xa xb xc xd : ℕ) (p q : ℚ) :
    polyUConst (Atom.eriPoly xa xb xc xd p q 0 0 0 0 0) := by
  unfold Atom.eriPoly
  dsimp only
  simp only [mul_zero, neg_zero]
  refine polyUConst_mul (polyUConst_mul
    (polyUConst_wickZero _ _ (polyUConst_ofLinU _ _) (polyUConst_ofLinU _ _) (polyUConst_ofLinU _ _))
    (polyUConst_wickZero _ _ (polyUConst_ofLinU _ _) (polyUConst_ofLinU _ _) (polyUConst_ofLinU _ _)))
    (polyUConst_wickLegs _ ?_ (polyUConst_ofLinU _ _) (polyUConst_ofLinU _ _) (polyUConst_ofLinU _ _))
  intro x hx
  split_ifs at hx <;> simp at hx <;> rcases hx with rfl | rfl | rfl | rfl <;> exact polyUConst_ofLinUR_zero

private theorem evalF_tm_const {r : Atom.PolyR} (hr : polyRConst r) (s : SubInt) :
    r.evalF.tm s = r.evalF.tm 0 := by
  simp only [Atom.PolyR.evalF, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_true]
  split_ifs <;> rfl

private theorem auxC_zero_tm (m : Option ℕ) (s : SubInt) :
    (F.auxC m 0).tm s = (F.auxC m 0).tm 0 := by
  cases m <;> simp [F.auxC, N2TM.auxCTM]

private theorem evalBoys_zero_tm {P : Atom.PolyU} (hP : polyUConst P) (s : SubInt) :
    (P.evalBoys 0).tm s = (P.evalBoys 0).tm 0 := by
  unfold Atom.PolyU.evalBoys
  dsimp only
  have h0 : (if P.c0.isZero = true then F.rat 0 else P.c0.evalF * F.auxC (some 0) 0).tm s =
      (if P.c0.isZero = true then F.rat 0 else P.c0.evalF * F.auxC (some 0) 0).tm 0 := by
    split_ifs
    · rfl
    · change (P.c0.evalF.tm s).mul ((F.auxC (some 0) 0).tm s) =
        (P.c0.evalF.tm 0).mul ((F.auxC (some 0) 0).tm 0)
      rw [evalF_tm_const hP.1 s, auxC_zero_tm]
  have hstep : ∀ {f : F} (hf : f.tm s = f.tm 0) {r : Atom.PolyR} (hr : polyRConst r) (k : ℕ),
      (if r.isZero = true then f else f + r.evalF * F.auxC (some k) 0).tm s =
      (if r.isZero = true then f else f + r.evalF * F.auxC (some k) 0).tm 0 := by
    intro f hf r hr k
    split_ifs
    · exact hf
    · change (f.tm s).add ((r.evalF.tm s).mul ((F.auxC (some k) 0).tm s)) =
        (f.tm 0).add ((r.evalF.tm 0).mul ((F.auxC (some k) 0).tm 0))
      rw [hf, evalF_tm_const hr s, auxC_zero_tm]
  exact hstep (hstep (hstep (hstep h0 hP.2.1 1) hP.2.2.1 2) hP.2.2.2.1 3) hP.2.2.2.2 4

private theorem total_tm_congr {f : Prim → F} {s : SubInt}
    (h : ∀ i : Prim, (f i).tm s = (f i).tm 0) :
    (F.total f).tm s = (F.total f).tm 0 := by
  change (((f 0).tm s).add ((f 1).tm s)).add ((f 2).tm s) =
    (((f 0).tm 0).add ((f 1).tm 0)).add ((f 2).tm 0)
  rw [h 0, h 1, h 2]

private theorem two_oneCenter_tm {a b c d : AO}
    (hs : Atom.site a = Atom.site b ∧ Atom.site a = Atom.site c ∧ Atom.site a = Atom.site d)
    (s : SubInt) : (Atom.two a b c d).tm s = (Atom.two a b c d).tm 0 := by
  have hexp_pos : ∀ sh : Shell, ∀ i : Prim, 0 < Atom.exponent sh i := by decide +kernel
  have hp (i j k l : Prim) : (Atom.primERI a b c d i j k l).tm s =
      (Atom.primERI a b c d i j k l).tm 0 := by
    unfold Atom.primERI
    dsimp only
    obtain ⟨hab, hac, had⟩ := hs
    have hp_ne : Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j ≠ 0 := by
      have h1 := hexp_pos (Atom.shell a) i; have h2 := hexp_pos (Atom.shell b) j; linarith
    have hq_ne : Atom.exponent (Atom.shell c) k + Atom.exponent (Atom.shell d) l ≠ 0 := by
      have h1 := hexp_pos (Atom.shell c) k; have h2 := hexp_pos (Atom.shell d) l; linarith
    have hzp : (Atom.exponent (Atom.shell a) i * Atom.site a +
        Atom.exponent (Atom.shell b) j * Atom.site b) /
        (Atom.exponent (Atom.shell a) i + Atom.exponent (Atom.shell b) j) = Atom.site a := by
      rw [← hab]; field_simp [hp_ne]
    have hzq : (Atom.exponent (Atom.shell c) k * Atom.site c +
        Atom.exponent (Atom.shell d) l * Atom.site d) /
        (Atom.exponent (Atom.shell c) k + Atom.exponent (Atom.shell d) l) = Atom.site a := by
      rw [← hac, ← had]; field_simp [hq_ne]
    rw [hzp, hzq, ← hab, ← hac, ← had]
    have hz2 : Atom.site a - Atom.site a = 0 := sub_self _
    have hsq0 : (0 : ℚ) ^ 2 = 0 := by norm_num
    simp only [hz2, hsq0, mul_zero, add_zero]
    change (((F.const _).tm s).mul ((F.auxC none 0).tm s)).mul
        (((Atom.eriPoly _ _ _ _ _ _ 0 0 0 0 0).evalBoys 0).tm s) =
      (((F.const _).tm 0).mul ((F.auxC none 0).tm 0)).mul
        (((Atom.eriPoly _ _ _ _ _ _ 0 0 0 0 0).evalBoys 0).tm 0)
    rw [auxC_zero_tm, evalBoys_zero_tm (eriPoly_zero_const _ _ _ _ _ _) s]
    rfl
  exact total_tm_congr fun i => total_tm_congr fun j => total_tm_congr fun k =>
    total_tm_congr fun l => hp i j k l

private theorem oneCenter_env_eq_ok :
    ∀ idx : Fin 199, idx ∈ oneCenterIdxs →
      Chol.eqPolyEnv (aoEriEnv 1 idx) (aoEriEnv 0 idx) = true := by
  decide +kernel

private theorem oneCenter_sites_ok :
    ∀ idx : Fin 199, idx ∈ oneCenterIdxs →
      let r := aoRep idx
      Atom.site r.1.1 = Atom.site r.1.2 ∧
      Atom.site r.1.1 = Atom.site r.2.1 ∧
      Atom.site r.1.1 = Atom.site r.2.2 := by
  decide +kernel

theorem oneCenter_ok (s : SubInt) {idx : Fin 199} (hmem : idx ∈ oneCenterIdxs) :
    aoEriCheck s idx = true := by
  have hs01 : s = 0 ∨ s = 1 := by decide +revert
  rcases hs01 with rfl | rfl
  · exact checkBatch_sound oneCenter_sub0_ok hmem
  · have h0 := checkBatch_sound oneCenter_sub0_ok hmem
    have henv := Chol.eqPolyEnv_eq (oneCenter_env_eq_ok idx hmem)
    have hs := oneCenter_sites_ok idx hmem
    unfold aoEriCheck at h0 ⊢
    dsimp only at h0 ⊢
    rw [henv, two_oneCenter_tm hs 1]
    exact h0

end W4_CoupledCluster.CCN2ERI0
