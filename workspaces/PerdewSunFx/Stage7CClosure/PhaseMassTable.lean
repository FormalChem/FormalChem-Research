import Stage7CClosure.PhaseMassRow0
import Stage7CClosure.PhaseMassRow1
import Stage7CClosure.PhaseMassRow2
import Stage7CClosure.PhaseMassRow3
import Stage7CClosure.PhaseMassRow4
import Stage7CClosure.PhaseMassRow5
import Stage7CClosure.PhaseMassRow6
import Stage7CClosure.PhaseMassRow7

namespace Stage7C.Phase.Mass
set_option maxHeartbeats 120000000
set_option maxRecDepth 16384

def ecWord := massWord% 8
def gyWord := massWord% 9
def ec (i : Nat) := limb ecWord 448 i
def gy (i j : Nat) := limb gyWord 448 (15*i+j)
def ep (i j : Nat) := limb (match i with
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | _ => row7) 448 j

theorem columns : each (fun i => decide (contact i ≤ ec i)) 8 = true := by decide +kernel
theorem screened : each (fun i => each (fun j =>
    decide (gram blocksY i j ≤ gy i j)) 15) 15 = true := by decide +kernel

theorem pairs : each (fun i => each (fun j => decide (terms i j ≤ ep i j)) 8) 8 = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,ok0⟩,ok1⟩,ok2⟩,ok3⟩,ok4⟩,ok5⟩,ok6⟩,ok7⟩

theorem posE : pos blocksE = true := by decide +kernel
theorem posY : pos blocksY = true := by decide +kernel

end Stage7C.Phase.Mass
