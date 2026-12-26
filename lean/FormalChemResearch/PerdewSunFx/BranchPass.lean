module

public import FormalChemResearch.PerdewSunFx.PlanCheck


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

theorem fork_pass {v a : Bool} {l h : Plan} {c : Cell} {w x y : ℕ}
    (he : bisectible c a = true) (hx : splitWord a false w = x) (hy : splitWord a true w = y)
    (hl : check v l (c.child a false) x = true) (hr : check v h (c.child a true) y = true) :
    check v (.branch a l h) c w = true := by
  rw [check,he,hx,hy,hl,hr]
  rfl

end Replay

end FormalChemResearch.PerdewSunFx.D128
