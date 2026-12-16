import Stage7CClosure.PhaseMass
namespace Stage7C.Phase.Mass
set_option maxRecDepth 16384
set_option maxHeartbeats 120000000

def row2 := massWord% 2
theorem ok2 : each (fun j => decide (terms 2 j ≤ limb row2 448 j)) 8 = true := by decide +kernel

end Stage7C.Phase.Mass
