import Conjectures.CoupledCluster.CCN2RHFBranchCayley
import Conjectures.CoupledCluster.CCN2ActiveMOEnvelopesModel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

namespace W4_CoupledCluster.CCN2RHFBranch
open CCN2Integrals CCBeH2Integrals.Packed Matrix
noncomputable section

def rotation (b : Pair) (i j : Three) : Expr :=
  if j = 2 then Expr.zero - axis b i else
    let a := axis b (if j = 0 then 0 else 1)
    if i = 2 then a else
    (if i = j then Expr.unit else Expr.zero) - a * Expr.var b (if i = 0 then 0 else 1)

def level (b : Pair) (i j : Three) : Expr :=
  sum3 fun k => rotation b k i * (sum3 fun l =>
    field (sigma b k) (sigma b l) * rotation b l j).keep

def rotatedFock (R : ℝ) (z : Pair → V) (b : Pair) : M3 :=
  (cayley (z b))ᵀ * blockFock R z b * cayley (z b)

def gapCheck (s b : Pair) : Bool :=
  let t := fun i j => approx s (level b i j)
  bounded (((t 2 2).sub (t 0 0)).sub (TM.exact (16*D))) 4 1 &&
  bounded (((t 2 2).sub (t 1 1)).sub (TM.exact (2*D))) 3 2 &&
  bounded (t 0 1) 1 1 && bounded (t 1 0) 1 1

end
end W4_CoupledCluster.CCN2RHFBranch
