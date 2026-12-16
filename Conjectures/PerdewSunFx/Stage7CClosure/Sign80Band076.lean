import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks076
import Stage7CClosure.Sign80Nodes07600
import Stage7CClosure.Sign80Nodes07601
import Stage7CClosure.Sign80Nodes07602
import Stage7CClosure.Sign80Nodes07603
import Stage7CClosure.Sign80Nodes07604
import Stage7CClosure.Sign80Nodes07605
import Stage7CClosure.Sign80Nodes07606
import Stage7CClosure.Sign80Nodes07607
import Stage7CClosure.Sign80Nodes07608
import Stage7CClosure.Sign80Nodes07609
import Stage7CClosure.Sign80Nodes07610
import Stage7CClosure.Sign80Nodes07611
import Stage7CClosure.Sign80Nodes07612
import Stage7CClosure.Sign80Nodes07613
import Stage7CClosure.Sign80Nodes07614

namespace Stage7C.Sign80.Lobatto.Band076
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region076.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer076 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band076
