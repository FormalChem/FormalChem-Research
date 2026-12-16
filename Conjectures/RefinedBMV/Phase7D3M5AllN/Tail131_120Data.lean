import TailElab
import TailRange
import Rates131_120

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 120 131
def recd := selectRecord rates131_120 51
def fmt : Format := ⟨157,1,1855⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY : Nat → Nat
  | 10 => 0x200
  | 11 => 0x100
  | 12 => 0x180
  | 13 | 14 | 15 | 16 => 0x1c0
  | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => 0xc0
  | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 | 68 | 69 | 70 | 71 | 72 | 73 | 74 | 75 | 76 | 77 | 78 | 79 | 80 | 81 | 82 => 0x40
  | _ => 0

elab "bands131_120 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R131_120
