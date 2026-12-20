import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks117
import Stage7CClosure.Sign80Nodes11700
import Stage7CClosure.Sign80Nodes11701
import Stage7CClosure.Sign80Nodes11702
import Stage7CClosure.Sign80Nodes11703
import Stage7CClosure.Sign80Nodes11704
import Stage7CClosure.Sign80Nodes11705
import Stage7CClosure.Sign80Nodes11706
import Stage7CClosure.Sign80Nodes11707
import Stage7CClosure.Sign80Nodes11708
import Stage7CClosure.Sign80Nodes11709
import Stage7CClosure.Sign80Nodes11710
import Stage7CClosure.Sign80Nodes11711
import Stage7CClosure.Sign80Nodes11712
import Stage7CClosure.Sign80Nodes11713
import Stage7CClosure.Sign80Nodes11714

namespace Stage7C.Sign80.Lobatto.Band117
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region117.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer117 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band117
