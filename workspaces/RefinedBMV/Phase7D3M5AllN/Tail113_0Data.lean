import TailElab
import TailRange
import Rates113_0

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_0

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 0 113
def recd := selectRecord rates113_0 51
def fmt : Format := ⟨177,1,2047⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0xffffffffffffffffffffffff0

elab "bands113_0 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R113_0
