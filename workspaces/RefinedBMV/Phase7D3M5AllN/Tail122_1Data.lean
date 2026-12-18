import TailElab
import TailRange
import Rates122_1

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_1

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 1 122
def recd := selectRecord rates122_1 51
def fmt : Format := ⟨177,1,2047⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0xffffffffffffffffffffffff0

elab "bands122_1 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R122_1
