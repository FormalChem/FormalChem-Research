import Stage7CClosure.InteriorLeaves

namespace Stage7C.Dyad

def leafCount (done : Bool) : ℕ :=
  (checkedRows.map fun r => (selected done r).length).sum

set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

theorem coverage : checkedRows.length = 133 ∧ leafCount true = 3307 ∧ leafCount false = 14750 :=
  by decide +kernel

end Stage7C.Dyad
