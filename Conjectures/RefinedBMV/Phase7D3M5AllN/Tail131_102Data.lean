import TailElab
import TailRange
import Rates131_102

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 102 131
def recd := selectRecord rates131_102 51
def fmt : Format := ⟨247,1,2751⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY : Nat → Nat
  | 4 => 0xf8000
  | 5 => 0x7c000
  | 6 => 0x7ffe000
  | 7 => 0x3fff000
  | 8 => 0x1fff800
  | 9 => 0xfffc00
  | 10 => 0xfffe00
  | 11 => 0x7ffe00
  | 12 => 0x3fff00
  | 13 => 0x3fff80
  | 14 => 0x1fff80
  | 15 | 16 => 0xfffc0
  | 17 => 0x7ffc0
  | 18 | 19 => 0x3ffc0
  | 20 => 0x1ffc0
  | 21 | 22 => 0xffc0
  | 23 | 24 => 0x7fc0
  | 25 | 26 => 0x3ec0
  | 27 | 28 | 29 => 0x1ec0
  | 30 | 31 | 32 => 0xec0
  | 33 | 34 => 0x6c0
  | 35 | 36 | 37 | 38 | 39 => 0xc0
  | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 => 0x40
  | _ => 0

elab "bands131_102 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R131_102
