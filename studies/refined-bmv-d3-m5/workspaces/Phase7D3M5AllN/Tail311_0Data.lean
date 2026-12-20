import TailElab
import TailRange
import Rates311_0

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_0

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 0 311
def recd := selectRecord rates311_0 51
def fmt : Format := ⟨147,1,1791⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0x7fffffffffffffffffffffff0

elab "bands311_0 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R311_0
