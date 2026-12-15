import Conjectures.CoupledCluster.CCBeH2RHFCoreRadii
import Conjectures.CoupledCluster.CCBeH2RHFReference

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace W4_CoupledCluster.CCBeH2RHFBranch

open CCBeH2Integrals CCBeH2Integrals.Packed CCIntervalNorm CCLocalTopologyAndBranches
open Function Set Metric Matrix
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace Precise
open CCBeH2Integrals.Sym

set_option exponentiation.threshold 100000
set_option maxHeartbeats 20000000

def restricted (q : Quartet) :=
  q.1.1 != 6 && q.1.2 != 6 && q.2.1 != 6 && q.2.2 != 6

def restore (p : PolyEnv) (a : ℕ) :=
  enlarge ((TM.row p.coeff).add ((TM.row p.quotient).mul (TM.row PolyEnv.t8))) (limit a)

def ht (i j : AO) :=
  if irrep i = irrep j then restore (Bank.coreEnv i j) (coreBudget i j) else TM.exact 0
def gt (i j k l : AO) :=
  let a := sort4 i j k l
  if Bank.allowedQ a then
    if restricted a then restore (Bank.integralEnv (Bank.address a)) (eriLimit (Bank.address a))
    else { TM.row (Bank.eriEnv i j k l).coeff with e := (D:ℤ)/10000000+1 }
  else TM.exact 0

def cm (i j : AO) := if irrep i = irrep j then ref i j else TM.exact 0

def dens (i j : AO) : TM :=
  let v := fun a => (cm i (occupied a)).mul (cm j (occupied a))
  Series.memo ((TM.rat 2).mul (((v 0).add (v 1)).add (v 2))).tighten id

def ft (i j : AO) : TM :=
  Series.memo ((ht i j).add (total fun k => total fun l => (dens k l).mul
    ((gt i j k l).sub ((gt i k l j).mul (TM.rat (1/2)))))).tighten id

def residual (a : AO) :=
  let p := rotationPair a
  Series.memo (total fun j => if irrep j = irrep p.2 then
    (total fun i => if irrep i = irrep p.1 then (cm i p.1).mul (ft i j)
      else TM.exact 0).mul (cm j p.2) else TM.exact 0) id

def innerModel (m : Fin 8) (i : AO) :=
  total fun j => (pt m i j).mul (residual j)

def innerRem (m : Fin 8) (i : AO) :=
  (innerModel m i).sub ((TM.row (innerQuot m i)).mul (TM.row PolyEnv.t8))

def innerRad (m : Fin 8) (i : AO) := (innerRem m i).rad + TM.mass (innerQuot m i)

def sum7 (f : AO → ℤ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem inner_ok : ∀ m, (∀ i, (innerRem m i).tighten.ok = true) ∧
    sum7 (fun i => (innerRad m i)^2) * 4000000000^2 ≤ (315*(D:ℤ))^2 := by decide +kernel

end Precise

end
end W4_CoupledCluster.CCBeH2RHFBranch
