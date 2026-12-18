import TailElab
import TailRange
import Rates311_102

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 102 311
def recd := selectRecord rates311_102 51
def fmt : Format := ⟨217,1,2495⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY : Nat → Nat
  | 4 => 0xf8000
  | 5 => 0x7c000
  | 6 => 0x7ffe000
  | 7 => 0x3fff000
  | 8 | 9 => 0x1fff800
  | 10 => 0xfffc00
  | 11 => 0x7ffc00
  | 12 => 0x3ffe00
  | 13 => 0x3fff00
  | 14 => 0x1fff00
  | 15 => 0xfff80
  | 16 => 0x7ff80
  | 17 => 0x7ffc0
  | 18 => 0x3ffc0
  | 19 | 20 => 0x1ffc0
  | 21 => 0xffc0
  | 22 | 23 => 0x7fc0
  | 24 | 25 => 0x3fc0
  | 26 | 27 | 28 => 0x1fc0
  | 29 | 30 | 31 | 32 | 33 => 0xfc0
  | 34 | 35 | 36 | 37 | 38 | 39 | 40 => 0x7c0
  | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 => 0x3c0
  | _ => 0

elab "bands311_102 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
