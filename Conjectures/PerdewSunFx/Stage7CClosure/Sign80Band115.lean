import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks115
import Stage7CClosure.Sign80Nodes11500
import Stage7CClosure.Sign80Nodes11501
import Stage7CClosure.Sign80Nodes11502
import Stage7CClosure.Sign80Nodes11503
import Stage7CClosure.Sign80Nodes11504
import Stage7CClosure.Sign80Nodes11505
import Stage7CClosure.Sign80Nodes11506
import Stage7CClosure.Sign80Nodes11507
import Stage7CClosure.Sign80Nodes11508
import Stage7CClosure.Sign80Nodes11509
import Stage7CClosure.Sign80Nodes11510
import Stage7CClosure.Sign80Nodes11511
import Stage7CClosure.Sign80Nodes11512

namespace Stage7C.Sign80.Lobatto.Band115
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region115.plan := by
  refine Lobatto.complete (m := 12) (ps := cells) outer115 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band115
