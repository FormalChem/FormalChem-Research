import TailElab
import TailRange
import Rates122_102

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 102 122
def recd := selectRecord rates122_102 51
def fmt : Format := ⟨246,1,2751⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY : Nat → Nat
  | 4 => 0x78000
  | 5 => 0x3c000
  | 6 => 0x7fe000
  | 7 => 0x3ff000
  | 8 => 0x1f8800
  | 9 => 0xfc000
  | 10 => 0x7c200
  | 11 => 0x7e300
  | 12 => 0x3e100
  | 13 => 0x1f180
  | 14 => 0xf3c0
  | 15 => 0x73c0
  | 16 => 0x23c0
  | 17 | 18 | 19 | 20 => 0x3c0
  | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => 0x1c0
  | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 => 0xc0
  | _ => 0

elab "bands122_102 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
