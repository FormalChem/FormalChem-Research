import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks097
import Stage7CClosure.Sign80Nodes09700
import Stage7CClosure.Sign80Nodes09701
import Stage7CClosure.Sign80Nodes09702
import Stage7CClosure.Sign80Nodes09703
import Stage7CClosure.Sign80Nodes09704
import Stage7CClosure.Sign80Nodes09705
import Stage7CClosure.Sign80Nodes09706
import Stage7CClosure.Sign80Nodes09707
import Stage7CClosure.Sign80Nodes09708
import Stage7CClosure.Sign80Nodes09709
import Stage7CClosure.Sign80Nodes09710
import Stage7CClosure.Sign80Nodes09711
import Stage7CClosure.Sign80Nodes09712
import Stage7CClosure.Sign80Nodes09713
import Stage7CClosure.Sign80Nodes09714
import Stage7CClosure.Sign80Nodes09715
import Stage7CClosure.Sign80Nodes09716

namespace Stage7C.Sign80.Lobatto.Band097
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region097.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer097 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band097
