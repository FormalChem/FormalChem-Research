import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks075
import Stage7CClosure.Sign80Nodes07500
import Stage7CClosure.Sign80Nodes07501
import Stage7CClosure.Sign80Nodes07502
import Stage7CClosure.Sign80Nodes07503
import Stage7CClosure.Sign80Nodes07504
import Stage7CClosure.Sign80Nodes07505
import Stage7CClosure.Sign80Nodes07506
import Stage7CClosure.Sign80Nodes07507
import Stage7CClosure.Sign80Nodes07508
import Stage7CClosure.Sign80Nodes07509
import Stage7CClosure.Sign80Nodes07510
import Stage7CClosure.Sign80Nodes07511
import Stage7CClosure.Sign80Nodes07512
import Stage7CClosure.Sign80Nodes07513
import Stage7CClosure.Sign80Nodes07514
import Stage7CClosure.Sign80Nodes07515
import Stage7CClosure.Sign80Nodes07516

namespace Stage7C.Sign80.Packed.Band075
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Solved region075 ([]) := by
  refine Packed.complete (ds := cells) outer075 (by rfl) budget checked ?_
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

theorem certified : Complete region075.plan := solved (by simp)

end Stage7C.Sign80.Packed.Band075
