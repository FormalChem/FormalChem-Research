import TailElab
import TailRange
import Rates122_201

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 201 122
def recd := selectRecord rates122_201 51
def fmt : Format := ⟨106,1,1087⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0

elab "bands122_201 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R122_201
