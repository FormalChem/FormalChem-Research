import Stage7CClosure.PhaseMass
namespace Stage7C.Phase.Mass
set_option maxRecDepth 16384
set_option maxHeartbeats 120000000

def row0 := massWord% 0
theorem ok0 : each (fun j => decide (terms 0 j ≤ limb row0 448 j)) 8 = true := by decide +kernel

end Stage7C.Phase.Mass
