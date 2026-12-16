import TailElab
import TailRange
import Rates221_1

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_1

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 1 221
def recd := selectRecord rates221_1 51
def fmt : Format := ⟨161,1,1919⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0x7fffffffffffffffffffffff0

elab "bands221_1 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R221_1
