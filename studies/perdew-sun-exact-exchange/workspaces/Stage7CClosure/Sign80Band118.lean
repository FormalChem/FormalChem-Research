import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks118
import Stage7CClosure.Sign80Nodes11800
import Stage7CClosure.Sign80Nodes11801
import Stage7CClosure.Sign80Nodes11802
import Stage7CClosure.Sign80Nodes11803
import Stage7CClosure.Sign80Nodes11804
import Stage7CClosure.Sign80Nodes11805
import Stage7CClosure.Sign80Nodes11806
import Stage7CClosure.Sign80Nodes11807
import Stage7CClosure.Sign80Nodes11808
import Stage7CClosure.Sign80Nodes11809
import Stage7CClosure.Sign80Nodes11810
import Stage7CClosure.Sign80Nodes11811
import Stage7CClosure.Sign80Nodes11812
import Stage7CClosure.Sign80Nodes11813
import Stage7CClosure.Sign80Nodes11814

namespace Stage7C.Sign80.Lobatto.Band118
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region118.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer118 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band118
