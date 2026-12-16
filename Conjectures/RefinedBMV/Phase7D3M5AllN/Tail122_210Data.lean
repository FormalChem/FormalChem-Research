import TailElab
import TailRange
import Rates122_210

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 210 122
def recd := selectRecord rates122_210 51
def fmt : Format := ⟨106,1,1087⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0

elab "bands122_210 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R122_210
