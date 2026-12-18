import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks086
import Stage7CClosure.Sign80Nodes08600
import Stage7CClosure.Sign80Nodes08601
import Stage7CClosure.Sign80Nodes08602
import Stage7CClosure.Sign80Nodes08603
import Stage7CClosure.Sign80Nodes08604
import Stage7CClosure.Sign80Nodes08605
import Stage7CClosure.Sign80Nodes08606
import Stage7CClosure.Sign80Nodes08607
import Stage7CClosure.Sign80Nodes08608
import Stage7CClosure.Sign80Nodes08609
import Stage7CClosure.Sign80Nodes08610
import Stage7CClosure.Sign80Nodes08611
import Stage7CClosure.Sign80Nodes08612
import Stage7CClosure.Sign80Nodes08613
import Stage7CClosure.Sign80Nodes08614
import Stage7CClosure.Sign80Nodes08615
import Stage7CClosure.Sign80Nodes08616

namespace Stage7C.Sign80.Lobatto.Band086
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region086.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer086 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band086
