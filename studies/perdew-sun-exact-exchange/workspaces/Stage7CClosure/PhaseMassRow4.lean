import Stage7CClosure.PhaseMass
namespace Stage7C.Phase.Mass
set_option maxRecDepth 16384
set_option maxHeartbeats 120000000

def row4 := massWord% 4
theorem ok4 : each (fun j => decide (terms 4 j ≤ limb row4 448 j)) 8 = true := by decide +kernel

end Stage7C.Phase.Mass
