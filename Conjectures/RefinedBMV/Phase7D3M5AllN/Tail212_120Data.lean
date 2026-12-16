import TailElab
import TailRange
import Rates212_120

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def table : Table := sourceTable 120 212
def recd := selectRecord rates212_120 51
def fmt : Format := ⟨138,1,1663⟩
def xs := recd.xs.map (rate fmt.base)
def ys := recd.ys.map (rate fmt.base)

def exceptY : Nat → Nat
  | 10 => 0x200
  | 11 => 0x100
  | 12 => 0x180
  | 13 | 14 | 16 | 17 | 18 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 61 | 62 | 63 | 64 | 65 | 66 | 67 => 0x1c0
  | 15 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => 0xc0
  | _ => 0

elab "bands212_120 " i:num : term => makeBands ``table i.getNat fmt.base recd

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
