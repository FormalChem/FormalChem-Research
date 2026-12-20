import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks126
import Stage7CClosure.Sign80Nodes12600
import Stage7CClosure.Sign80Nodes12601
import Stage7CClosure.Sign80Nodes12602
import Stage7CClosure.Sign80Nodes12603
import Stage7CClosure.Sign80Nodes12604
import Stage7CClosure.Sign80Nodes12605
import Stage7CClosure.Sign80Nodes12606
import Stage7CClosure.Sign80Nodes12607
import Stage7CClosure.Sign80Nodes12608
import Stage7CClosure.Sign80Nodes12609
import Stage7CClosure.Sign80Nodes12610
import Stage7CClosure.Sign80Nodes12611
import Stage7CClosure.Sign80Nodes12612

namespace Stage7C.Sign80.Lobatto.Band126
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region126.plan := by
  refine Lobatto.complete (m := 12) (ps := cells) outer126 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band126
