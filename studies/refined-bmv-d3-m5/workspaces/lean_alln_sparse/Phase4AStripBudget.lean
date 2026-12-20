import Phase4APlacement
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip

def Kernel.weightMass (u : Kernel) :=
  (u.weights.map fun a => a.2.natAbs * 44^(32-a.1)).sum

def Block.weightMass (b : Block) := (b.kernels.map Kernel.weightMass).sum

def allowedPower (s peak : Nat) (m : Int) (u : Kernel) : Bool :=
  let a := 22*(3*(s:Int)+m)
  decide (a.natAbs+(a-3*(u.step:Int)).natAbs ≤ 44*peak) &&
    u.weights.all fun x => decide (x.1≤32)

def Target.budget (g : Target) (s peak : Nat) : Bool :=
  decide ((g.blocks.map Block.weightMass).sum ≤ 2^200) &&
    g.blocks.all fun b => b.kernels.all (allowedPower s peak b.rate)

def modelBudget (d bits : Nat) : Nat := (d+1)*(2^bits*2^d)

def numericBudget (k peak d bits : Nat) : Nat :=
  let top := max (k+14) d
  (2^192 * (2^200*(44*peak)^k)) * 2^(top-(k+14)) +
    (2*(22*peak)^k)*2^(top-d)*modelBudget d bits

def rowFits (r : Phase4AChargeRow) (k peak : Nat) : Bool :=
  decide (2*(numericBudget k peak (r.controls-1) r.bits : Int)<stripBase k)

def fixedDigits (r : Phase4AChargeRow) (p : Placement) (i k shift peak : Nat) (g : Target) : Bool :=
  let d := r.controls-1
  let expr := differenceExpr g k shift peak d (tagControl r (p.tag i))
  smallDigits (stripBase k) (max (k+14) d + 19) (expr.integer (stripBase k))

end RefinedBMV.AllNCubic.Interior.Phase4AStrip
