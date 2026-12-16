import TailElab
import TailRange
import Rates212_201

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 201 212
def recd := selectRecord rates212_201 51
def fmt : Format := ⟨96,1,1023⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0

elab "bands212_201 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R212_201
