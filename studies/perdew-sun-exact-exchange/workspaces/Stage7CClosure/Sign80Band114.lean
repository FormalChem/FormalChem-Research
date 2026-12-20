import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks114
import Stage7CClosure.Sign80Nodes11400
import Stage7CClosure.Sign80Nodes11401
import Stage7CClosure.Sign80Nodes11402
import Stage7CClosure.Sign80Nodes11403
import Stage7CClosure.Sign80Nodes11404
import Stage7CClosure.Sign80Nodes11405
import Stage7CClosure.Sign80Nodes11406
import Stage7CClosure.Sign80Nodes11407
import Stage7CClosure.Sign80Nodes11408
import Stage7CClosure.Sign80Nodes11409
import Stage7CClosure.Sign80Nodes11410
import Stage7CClosure.Sign80Nodes11411
import Stage7CClosure.Sign80Nodes11412

namespace Stage7C.Sign80.Lobatto.Band114
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region114.plan := by
  refine Lobatto.complete (m := 12) (ps := cells) outer114 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band114
