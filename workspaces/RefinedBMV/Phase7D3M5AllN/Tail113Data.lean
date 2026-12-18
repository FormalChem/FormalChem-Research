import TailElab
import TailRange
import Rates113_102

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 102 113
def recd := selectRecord rates113_102 51
def fmt : Format := ⟨245,1,2431⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY : Nat → Nat
  | 4 => 15 * 2^15
  | 5 => 15 * 2^14
  | 6 => 15 * 2^13
  | 7 => 2^12
  | 8 | 9 => 0
  | 10 => 2^9
  | 11 => 2^8
  | 12 | 13 => 3 * 2^7
  | i => if i < 24 then 7 * 2^6 else 3 * 2^6

elab "bands113 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R113
