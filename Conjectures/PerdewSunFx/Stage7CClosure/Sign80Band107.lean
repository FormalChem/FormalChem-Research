import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks107
import Stage7CClosure.Sign80Nodes10700
import Stage7CClosure.Sign80Nodes10701
import Stage7CClosure.Sign80Nodes10702
import Stage7CClosure.Sign80Nodes10703
import Stage7CClosure.Sign80Nodes10704
import Stage7CClosure.Sign80Nodes10705
import Stage7CClosure.Sign80Nodes10706
import Stage7CClosure.Sign80Nodes10707
import Stage7CClosure.Sign80Nodes10708
import Stage7CClosure.Sign80Nodes10709
import Stage7CClosure.Sign80Nodes10710
import Stage7CClosure.Sign80Nodes10711
import Stage7CClosure.Sign80Nodes10712
import Stage7CClosure.Sign80Nodes10713
import Stage7CClosure.Sign80Nodes10714

namespace Stage7C.Sign80.Lobatto.Band107
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region107.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer107 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band107
