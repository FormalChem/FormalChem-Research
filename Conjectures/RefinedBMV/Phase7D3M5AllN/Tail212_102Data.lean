import TailElab
import TailRange
import Rates212_102

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 102 212
def recd := selectRecord rates212_102 51
def fmt : Format := ⟨231,1,2623⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY : Nat → Nat
  | 4 => 0x78000
  | 5 => 0x3c000
  | 6 => 0x7fe000
  | 7 => 0x3ff000
  | 8 => 0x1f9800
  | 9 => 0x1fdc00
  | 10 => 0xfde00
  | 11 => 0x7ee00
  | 12 => 0x7ef00
  | 13 => 0x3ff80
  | 14 => 0x1ff80
  | 15 => 0x1ffc0
  | 16 => 0xffc0
  | 17 | 18 => 0x7fc0
  | 19 | 20 => 0x3fc0
  | 21 | 22 => 0x1bc0
  | 23 | 24 => 0xbc0
  | 25 | 26 | 27 | 28 => 0x3c0
  | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 => 0x1c0
  | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 => 0xc0
  | _ => 0

elab "bands212_102 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
