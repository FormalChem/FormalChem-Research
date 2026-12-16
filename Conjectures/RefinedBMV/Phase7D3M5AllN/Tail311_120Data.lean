import TailElab
import TailRange
import Rates311_120

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 120 311
def recd := selectRecord rates311_120 51
def fmt : Format := ⟨134,1,1663⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY : Nat → Nat
  | 9 => 0x400
  | 10 => 0x600
  | 11 => 0x700
  | 12 => 0x780
  | 13 => 0x7c0
  | 14 | 15 | 16 | 17 | 18 | 19 => 0x3c0
  | 20 | 21 | 22 | 23 | 24 | 25 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 => 0x1c0
  | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 => 0xc0
  | _ => 0

elab "bands311_120 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
