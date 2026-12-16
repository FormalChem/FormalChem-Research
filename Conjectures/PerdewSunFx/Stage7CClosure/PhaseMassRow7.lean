import Stage7CClosure.PhaseMass
namespace Stage7C.Phase.Mass
set_option maxRecDepth 16384
set_option maxHeartbeats 120000000

def row7 := massWord% 7
theorem ok7 : each (fun j => decide (terms 7 j ≤ limb row7 448 j)) 8 = true := by decide +kernel

end Stage7C.Phase.Mass
