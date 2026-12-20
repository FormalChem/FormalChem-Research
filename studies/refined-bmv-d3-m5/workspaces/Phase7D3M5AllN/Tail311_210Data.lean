import TailElab
import TailRange
import Rates311_210

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 210 311
def recd := selectRecord rates311_210 51
def fmt : Format := ⟨96,1,1023⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0

elab "bands311_210 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R311_210
