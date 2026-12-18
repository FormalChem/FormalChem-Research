import BoxBlockData
import BoxSeedSound

namespace RefinedBMV.AllNCubic.Interior

theorem box_block_digit_eq_lane (w slots start d j : ℕ) (hj : j≤d) (z : ℤ) :
    boxBlockDigit w j (boxLaneBlock w slots start (d+1) z) =
      boxLane w slots (start+j) z := by
  have hb : (0:ℤ) < ((1 <<< w:ℕ):ℤ) := by
    exact_mod_cast (show 0 < (1 <<< w : ℕ) by simp [Nat.shiftLeft_eq])
  simp only [boxBlockDigit,boxLaneBlock,boxLane,box_shift_as_power]
  rw [box_cell_digit _ _ hb start d j hj]

end RefinedBMV.AllNCubic.Interior
