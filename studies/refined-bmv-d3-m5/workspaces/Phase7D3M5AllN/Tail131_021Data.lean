import TailElab
import TailRange
import Rates131_021

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 21 131
def recd := selectRecord rates131_021 51
def fmt : Format := ⟨116,1,1215⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0

elab "bands131_021 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R131_021
