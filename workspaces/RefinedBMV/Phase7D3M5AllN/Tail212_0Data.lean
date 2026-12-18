import TailElab
import TailRange
import Rates212_0

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_0

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 0 212
def recd := selectRecord rates212_0 51
def fmt : Format := ⟨162,1,1919⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0xffffffffffffffffffffffff0

elab "bands212_0 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R212_0
