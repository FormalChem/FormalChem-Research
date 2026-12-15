import Phase4AProjectionBase
import Phase4AStripAtlasCore
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip

abbrev AxisLabel := Int × Nat × Nat

structure AxisTable where
  size : Nat
  get : Nat → AxisLabel

def AxisTable.asArray (a : AxisTable) := Array.ofFn fun i : Fin a.size => a.get i.val

def axisOfWord (w : Nat) : AxisLabel :=
  (-((w%32:Nat):Int),(w >>> 5)%32,(w >>> 10)%32)

structure Placement where
  leader : Nat
  costCount : Nat
  tag : Nat → Nat
  neg : Nat → Nat

def tagControl (r : Phase4AChargeRow) : Nat → Nat → Int
  | 0,_ => 0
  | 1,j => (r.digit r.leader j:Nat)
  | i+2,j => -(r.digit (r.costs[i]?.getD (0,0)).1 j:Int)

def Placement.header (p : Placement) (r : Phase4AChargeRow) (anchor : AxisLabel) (axes : AxisTable) :=
  decide (r.axes.length=r.costs.length ∧ r.costs.length=p.costCount ∧ p.leader<axes.size ∧
    axes.get p.leader=anchor ∧ p.tag p.leader=1 ∧ 0<r.controls)

def Placement.costOK (p : Placement) (r : Phase4AChargeRow) (axes : AxisTable) (i : Nat) :=
  decide (p.neg i<axes.size ∧ axes.get (p.neg i) = r.axes[i]?.getD (0,0,0) ∧ p.tag (p.neg i)=i+2)

def Placement.tagOK (p : Placement) (g : Nat) :=
  match p.tag g with
  | 0 => true
  | 1 => decide (g=p.leader)
  | i+2 => decide (i<p.costCount ∧ p.neg i=g)

def Placement.valid (p : Placement) (r : Phase4AChargeRow) (anchor : AxisLabel) (axes : AxisTable) : Bool :=
  p.header r anchor axes && (List.range r.costs.length).all (p.costOK r axes) &&
    (List.range axes.size).all p.tagOK

abbrev RangeCheck (f : Nat→Bool) (s n : Nat) : Prop := (List.range' s n).all f=true

theorem RangeCheck.join {f : Nat→Bool} {s n m : Nat} (a : RangeCheck f s n) (b : RangeCheck f (s+n) m) :
    RangeCheck f s (n+m) := by
  unfold RangeCheck at *
  rw [← List.range'_append_1,List.all_append,a,b]; rfl

theorem Placement.valid_of_checks (p : Placement) (r : Phase4AChargeRow) (anchor : AxisLabel) (axes : AxisTable)
    (header : p.header r anchor axes=true) (costs : RangeCheck (p.costOK r axes) 0 r.costs.length)
    (tags : RangeCheck p.tagOK 0 axes.size) : p.valid r anchor axes=true := by
  simpa only [valid,header,List.range_eq_range',costs,tags,Bool.and_self]

def lowerCheck (r : Phase4AChargeRow) (p : Placement) (idx k shift peak : Nat) (g : Target) :=
  projectionDigits g k shift peak (r.controls-1) (tagControl r (p.tag idx))

def Target.ids (g : Target) := g.blocks.flatMap Block.ids
def Target.Positive (g : Target) (shift : Nat) : Bool :=
  let (m,u,d) := g.axis
  decide (3*((u:Int)+d) ≤ 22*(3*(shift:Int)+m))

end RefinedBMV.AllNCubic.Interior.Phase4AStrip
