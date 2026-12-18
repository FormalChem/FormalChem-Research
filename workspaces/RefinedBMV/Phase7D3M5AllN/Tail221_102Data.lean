import TailElab
import TailRange
import Rates221_102

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 102 221
def recd := selectRecord rates221_102 51
def fmt : Format := ⟨232,1,2623⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY : Nat → Nat
  | 4 => 0xf8000
  | 5 => 0x7c000
  | 6 => 0x7ffe000
  | 7 => 0x3fff000
  | 8 | 9 => 0x1fff800
  | 10 => 0xfffc00
  | 11 => 0x7ffe00
  | 12 | 13 => 0x3fff00
  | 14 => 0x1fff80
  | 15 => 0xfff80
  | 16 => 0xfffc0
  | 17 => 0x7ffc0
  | 18 | 19 => 0x3ffc0
  | 20 => 0x1ffc0
  | 21 | 22 => 0xffc0
  | 23 | 24 => 0x7fc0
  | 25 | 26 => 0x3fc0
  | 27 | 28 | 29 => 0x1fc0
  | 30 | 31 | 32 | 33 => 0xfc0
  | 34 | 35 | 36 | 37 | 38 => 0x7c0
  | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 => 0x3c0
  | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 => 0x1c0
  | 56 => 0x140
  | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 => 0x40
  | _ => 0

elab "bands221_102 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
