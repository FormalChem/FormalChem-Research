import TailElab
import TailRange
import Rates212_021

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 21 212
def recd := selectRecord rates212_021 51
def fmt : Format := ⟨96,1,1023⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY (_ : Nat) : Nat := 0

elab "bands212_021 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R212_021
