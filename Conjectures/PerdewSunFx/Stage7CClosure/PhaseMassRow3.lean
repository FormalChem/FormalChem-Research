import Stage7CClosure.PhaseMass
namespace Stage7C.Phase.Mass
set_option maxRecDepth 16384
set_option maxHeartbeats 120000000

def row3 := massWord% 3
theorem ok3 : each (fun j => decide (terms 3 j ≤ limb row3 448 j)) 8 = true := by decide +kernel

end Stage7C.Phase.Mass
