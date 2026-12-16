import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks129
import Stage7CClosure.Sign80Nodes12900
import Stage7CClosure.Sign80Nodes12901
import Stage7CClosure.Sign80Nodes12902
import Stage7CClosure.Sign80Nodes12903
import Stage7CClosure.Sign80Nodes12904
import Stage7CClosure.Sign80Nodes12905
import Stage7CClosure.Sign80Nodes12906
import Stage7CClosure.Sign80Nodes12907
import Stage7CClosure.Sign80Nodes12908
import Stage7CClosure.Sign80Nodes12909
import Stage7CClosure.Sign80Nodes12910
import Stage7CClosure.Sign80Nodes12911
import Stage7CClosure.Sign80Nodes12912
import Stage7CClosure.Sign80Nodes12913
import Stage7CClosure.Sign80Nodes12914

namespace Stage7C.Sign80.Lobatto.Band129
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region129.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer129 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band129
