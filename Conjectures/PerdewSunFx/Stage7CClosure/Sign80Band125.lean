import Stage7CClosure.PhaseClaims
import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks125
import Stage7CClosure.Sign80Nodes12500
import Stage7CClosure.Sign80Nodes12501
import Stage7CClosure.Sign80Nodes12502
import Stage7CClosure.Sign80Nodes12503
import Stage7CClosure.Sign80Nodes12504
import Stage7CClosure.Sign80Nodes12505
import Stage7CClosure.Sign80Nodes12506
import Stage7CClosure.Sign80Nodes12507
import Stage7CClosure.Sign80Nodes12508
import Stage7CClosure.Sign80Nodes12509
import Stage7CClosure.Sign80Nodes12510
import Stage7CClosure.Sign80Nodes12511
import Stage7CClosure.Sign80Nodes12512
import Stage7CClosure.Sign80Nodes12513
import Stage7CClosure.Sign80Nodes12514
import Stage7CClosure.Sign80Nodes12515
import Stage7CClosure.Sign80Nodes12516

namespace Stage7C.Sign80.Packed.Band125
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Solved region125 ((band region125.plan.1.1.1).boxes.take 15) := by
  refine Packed.complete (ds := cells) outer125 (by rfl) budget checked ?_
  intro i
  fin_cases i
  · exact At00.valid
  · exact At01.valid
  · exact At02.valid
  · exact At03.valid
  · exact At04.valid
  · exact At05.valid
  · exact At06.valid
  · exact At07.valid
  · exact At08.valid
  · exact At09.valid
  · exact At10.valid
  · exact At11.valid
  · exact At12.valid
  · exact At13.valid
  · exact At14.valid
  · exact At15.valid
  · exact At16.valid

theorem certified : Complete region125.plan := by
  apply solved
  have h : (band region125.plan.1.1.1).boxes.take 15 = Phase.Vector.completed.drop 2 := by rfl
  rw [h]
  exact fun z hz => Phase.Vector.certified z (List.mem_of_mem_drop hz)

end Stage7C.Sign80.Packed.Band125
