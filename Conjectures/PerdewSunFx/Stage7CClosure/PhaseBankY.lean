import Stage7CClosure.PhaseStore

namespace Stage7C.Phase.Vector
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

private def entriesY : Nat → Int
  | 0 => gramWord% 15 0
  | 1 => gramWord% 15 1
  | 2 => gramWord% 15 2
  | 3 => gramWord% 15 3
  | 4 => gramWord% 15 4
  | 5 => gramWord% 15 5
  | 6 => gramWord% 15 6
  | 7 => gramWord% 15 7
  | 8 => gramWord% 15 8
  | 9 => gramWord% 15 9
  | 10 => gramWord% 15 10
  | 11 => gramWord% 15 11
  | 12 => gramWord% 15 12
  | 13 => gramWord% 15 13
  | _ => 0

def storeY : Bank := fun i s => entriesY (2*i + s.toNat)

private theorem blockY00 : validBlock 15 blocksY storeY 0 = true := by decide +kernel
private theorem blockY01 : validBlock 15 blocksY storeY 1 = true := by decide +kernel
private theorem blockY02 : validBlock 15 blocksY storeY 2 = true := by decide +kernel
private theorem blockY03 : validBlock 15 blocksY storeY 3 = true := by decide +kernel
private theorem blockY04 : validBlock 15 blocksY storeY 4 = true := by decide +kernel
private theorem blockY05 : validBlock 15 blocksY storeY 5 = true := by decide +kernel
private theorem blockY06 : validBlock 15 blocksY storeY 6 = true := by decide +kernel

theorem validY : each (validBlock 15 blocksY storeY) blocksY.length = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,blockY00⟩,blockY01⟩,blockY02⟩,blockY03⟩,blockY04⟩,blockY05⟩,blockY06⟩

end Stage7C.Phase.Vector
