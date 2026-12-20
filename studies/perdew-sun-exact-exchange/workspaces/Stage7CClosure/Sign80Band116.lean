import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks116
import Stage7CClosure.Sign80Nodes11600
import Stage7CClosure.Sign80Nodes11601
import Stage7CClosure.Sign80Nodes11602
import Stage7CClosure.Sign80Nodes11603
import Stage7CClosure.Sign80Nodes11604
import Stage7CClosure.Sign80Nodes11605
import Stage7CClosure.Sign80Nodes11606
import Stage7CClosure.Sign80Nodes11607
import Stage7CClosure.Sign80Nodes11608
import Stage7CClosure.Sign80Nodes11609
import Stage7CClosure.Sign80Nodes11610
import Stage7CClosure.Sign80Nodes11611
import Stage7CClosure.Sign80Nodes11612
import Stage7CClosure.Sign80Nodes11613
import Stage7CClosure.Sign80Nodes11614

namespace Stage7C.Sign80.Lobatto.Band116
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region116.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer116 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band116
