import Stage7CClosure.PhaseMass
namespace Stage7C.Phase.Mass
set_option maxRecDepth 16384
set_option maxHeartbeats 120000000

def row1 := massWord% 1
theorem ok1 : each (fun j => decide (terms 1 j ≤ limb row1 448 j)) 8 = true := by decide +kernel

end Stage7C.Phase.Mass
