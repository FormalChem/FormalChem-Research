import Stage7CClosure.PhaseMass
namespace Stage7C.Phase.Mass
set_option maxRecDepth 16384
set_option maxHeartbeats 120000000

def row5 := massWord% 5
theorem ok5 : each (fun j => decide (terms 5 j ≤ limb row5 448 j)) 8 = true := by decide +kernel

end Stage7C.Phase.Mass
