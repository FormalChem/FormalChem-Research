import Stage7CClosure.PhaseChunks

namespace Stage7C.Phase.Vector.Band075.Row13
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

def frozen : Frame := freeze% 4812216 5991864 13
def packedData : Matrices := matrices% 4812216 5991864 13
def clockBox := argT 4812216 5991864 13
def reference := restore clockBox packedData

theorem matrices_ok : agrees clockBox packedData = true := by decide +kernel
private theorem screen : sameY frozen reference = true := by decide +kernel
private theorem g0 : sameRow frozen reference 0 = true := by decide +kernel
private theorem g1 : sameRow frozen reference 1 = true := by decide +kernel
private theorem g2 : sameRow frozen reference 2 = true := by decide +kernel
private theorem g3 : sameRow frozen reference 3 = true := by decide +kernel
private theorem g4 : sameRow frozen reference 4 = true := by decide +kernel
private theorem g5 : sameRow frozen reference 5 = true := by decide +kernel
private theorem g6 : sameRow frozen reference 6 = true := by decide +kernel
private theorem g7 : sameRow frozen reference 7 = true := by decide +kernel

theorem frozen_ok : sameFrame frozen reference = true :=
  Bool.and_eq_true_iff.mpr ⟨screen,eight g0 g1 g2 g3 g4 g5 g6 g7⟩

theorem admissible_ok : admissible frozen.t = true := by decide +kernel

end Stage7C.Phase.Vector.Band075.Row13
