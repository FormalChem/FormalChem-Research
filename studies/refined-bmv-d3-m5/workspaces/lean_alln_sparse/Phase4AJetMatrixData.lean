import Phase4AJetNumbers
import Phase4AStripBudget
import Mathlib.Data.List.Forall2

namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets

structure Segment where
  axis : Nat
  ids : List Nat
  weight : Int
  mass : Nat

def rawMass (w : Nat) : Nat := (phase4aWordCoefficient w).natAbs*22^(14-phase4aWordDigit w 6)

def rawCoefficient (w : Nat) : Int := phase4aWordCoefficient w*22^(14-phase4aWordDigit w 6)

def segmentedShape (rev : Bool) (s : Nat) (b : Basis) (id : Nat) : Bool :=
  let w := rawWord rev id
  let (m,u,d) := (fields rev w).1
  decide (3*(s:Int)+m=(b.rate:Int) ∧ u=b.step ∧ d=b.degree ∧ phase4aWordDigit w 6 ≤ 14)

def Segment.check (seg : Segment) (rev : Bool) (shift n : Nat) (bases : Nat→Basis) : Bool :=
  decide (seg.axis < n) && seg.ids.all (segmentedShape rev shift (bases seg.axis)) &&
    decide ((seg.ids.map fun i => let w := rawWord rev i; rawCoefficient w*hWeight 14 (phase4aWordDigit w 6)).sum=seg.weight ∧
      (seg.ids.map (fun i => rawMass (rawWord rev i))).sum=seg.mass)

structure Group where
  segments : List Segment

def Group.check (g : Group) (target : Target) (rev : Bool) (shift n : Nat) (bases : Nat→Basis) : Bool :=
  decide (g.segments.flatMap Segment.ids=target.ids) && g.segments.all (fun seg => seg.check rev shift n bases)

theorem paired_append {α β : Type} {R : α → β → Prop} {xs us : List α} {ys vs : List β}
    (h : List.Forall₂ R xs ys) (q : List.Forall₂ R us vs) : List.Forall₂ R (xs++us) (ys++vs) := by
  induction h with
  | nil => exact q
  | cons h _ ih => exact .cons h ih

def matrixMass (gs : List Segment) (jets : Nat→Jet) :=
  (gs.map fun seg => seg.mass*(jets seg.axis).mass).sum

def matrixError (gs : List Segment) (jets : Nat→Jet) :=
  (gs.map fun seg => seg.mass*(jets seg.axis).error).sum

def matrixWord (gs : List Segment) (jets : Nat→Jet) :=
  (gs.map fun seg => seg.weight*(jets seg.axis).homogeneous).sum

def matrixCheck (gs : List Segment) (jets : Nat→Jet) (r : Phase4AChargeRow) (code : Nat) : Bool :=
  let d := r.controls-1
  let m := matrixMass gs jets
  let err := matrixError gs jets
  let model := (modelExpr d (tagControl r code)).integer homBase
  let z := matrixWord gs jets - (err:Int)*(1+homBase)^46 - 2*(1+homBase)^(46-d)*model
  decide (d ≤ 46 ∧ 2*(((m+err)*2^46 + 2*2^(46-d)*modelBudget d r.bits : Nat):Int) < homBase) &&
    smallDigits homBase 47 z

def rowCheck (bases : Nat→Basis) (snap : Nat→Snapshot) (k peak : Nat) (r : Phase4AChargeRow)
    (place : Placement) (i : Nat) (g : Group) :=
  matrixCheck g.segments (fun a => (snap a).jet (bases a) k peak) r (place.tag i)

end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets
