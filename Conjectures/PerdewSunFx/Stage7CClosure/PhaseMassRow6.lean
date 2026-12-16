import Stage7CClosure.PhaseMass
namespace Stage7C.Phase.Mass
set_option maxRecDepth 16384
set_option maxHeartbeats 120000000

def row6 := massWord% 6
theorem ok6 : each (fun j => decide (terms 6 j ≤ limb row6 448 j)) 8 = true := by decide +kernel

end Stage7C.Phase.Mass
