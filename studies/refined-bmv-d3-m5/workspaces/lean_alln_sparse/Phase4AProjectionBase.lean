import Mathlib.Data.Nat.Choose.Basic
import Phase4AQZeroCheck
import Phase4AWordRun
import Phase4AIntegerExpression
import Phase4AStripCharges
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip

structure Kernel where
  step : Nat
  weights : List (Nat × Int)

structure Block where
  rate : Int
  ids : List Nat
  kernels : List Kernel

structure Target where
  axis : Int × Nat × Nat
  blocks : List Block

def rawWord (reverse : Bool) (i : Nat) :=
  if reverse then phase4aOrigWord i else phase4aQWord i

def fields (reverse : Bool) (w : Nat) : (Int × Nat × Nat) × (Int × Nat × Nat) :=
  let d := phase4aWordDigit w
  let b := (-(d 0 : Int),d 2,d 4)
  let q := (-(d 1 : Int),d 3,d 5)
  if reverse then (q,b) else (b,q)

def idx (degree eps : Nat) := 18+eps-degree
def smallBase : Int := 2^80

def inputAt (reverse : Bool) (w : Nat) : Int :=
  let z := (fields reverse w).1
  let h := idx z.2.2 (phase4aWordDigit w 6)
  Phase4A.shift (phase4aWordCoefficient w*(1-smallBase)^z.2.2) (80*(z.2.1+35*h))

def kernelAt (u : Kernel) : Int :=
  (u.weights.map fun h => Phase4A.shift h.2 (80*(u.step+35*h.1))).sum

def shape (reverse : Bool) (remaining : Int × Nat × Nat) (rate : Int) (i : Nat) : Bool :=
  let w := rawWord reverse i
  let a := fields reverse w
  decide (i < (if reverse then 149732 else 146747) ∧ a.2=remaining ∧ a.1.1=rate ∧
    a.1.2.1+a.1.2.2<35 ∧ a.1.2.2 ≤ 18 ∧ phase4aWordDigit w 6 ≤ 14)

def validKernel (k : Kernel) :=
  decide (k.step < 35) && k.weights.all (fun h => decide (h.1 ≤ 32))

def costKernel (k : Kernel) := (k.weights.map fun c => c.2.natAbs).sum

structure Block.Valid (b : Block) (reverse : Bool) (remaining : Int × Nat × Nat) : Prop where
  atoms : b.ids.all (shape reverse remaining b.rate) = true
  kernels : b.kernels.all validKernel = true
  sourceCost : (b.ids.map (fun i => (phase4aWordCoefficient (rawWord reverse i)).natAbs)).sum < 2^45
  kernelCost : (b.kernels.map costKernel).sum < 2^60
  exactValue : (b.ids.map (fun i => inputAt reverse (rawWord reverse i))).sum = (b.kernels.map kernelAt).sum

def stripBase (k : Nat) : Int := 2^(12*k+600)
open Expression in
def weightExpr (a : Nat) : Expression :=
  .mul (.pow .coord a) (.pow (.mul (.constant 22) (.add (.constant 1) .coord)) (32-a))

open Expression in
def powerExpr (k shift : Nat) (rate : Int) (step : Nat) : Expression :=
  let a := 22*(3*(shift:Int)+rate)
  .pow (.add (.constant a) (.mul (.constant (a-3*(step:Int))) .coord)) k

def kernelExpr (k shift : Nat) (rate : Int) (u : Kernel) : Expression :=
  .mul (Expression.listSum (u.weights.map fun v => .mul (.constant v.2) (weightExpr v.1)))
    (powerExpr k shift rate u.step)

def targetExpr (k shift : Nat) (g : Target) : Expression :=
  Expression.listSum (g.blocks.map fun b => Expression.listSum (b.kernels.map (kernelExpr k shift b.rate)))

def modelExpr (d : Nat) (c : Nat → Int) : Expression :=
  Expression.listSum ((List.range (d+1)).map fun j => .mul (.constant (c j*(Nat.fast_choose d j:Int)))
    (.pow .coord j))

def differenceExpr (g : Target) (k shift peak d : Nat) (c : Nat → Int) : Expression :=
  let top := max (k+14) d
  let oneX := Expression.add (.constant 1) .coord
  let actual := Expression.mul (.mul (.constant ((2:Int)^192)) (targetExpr k shift g)) (.pow oneX (top-(k+14)))
  let model := Expression.mul (.mul (.mul (.constant (2*(22*(peak:Int))^k)) (.pow .coord 18))
    (.pow oneX (top-d))) (modelExpr d c)
  .sub actual model

/-- The variable is T with 22 epsilon = T/(1+T). A factor (22 epsilon)^18
clears every geometric-gap denominator in the fixed-axis projection. -/
def projectionDigits (g : Target) (k shift peak d : Nat) (controls : Nat → Int) : Bool :=
  (differenceExpr g k shift peak d controls).check (stripBase k)

end RefinedBMV.AllNCubic.Interior.Phase4AStrip
