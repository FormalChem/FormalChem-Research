import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks127
import Stage7CClosure.Sign80Nodes12700
import Stage7CClosure.Sign80Nodes12701
import Stage7CClosure.Sign80Nodes12702
import Stage7CClosure.Sign80Nodes12703
import Stage7CClosure.Sign80Nodes12704
import Stage7CClosure.Sign80Nodes12705
import Stage7CClosure.Sign80Nodes12706
import Stage7CClosure.Sign80Nodes12707
import Stage7CClosure.Sign80Nodes12708
import Stage7CClosure.Sign80Nodes12709
import Stage7CClosure.Sign80Nodes12710
import Stage7CClosure.Sign80Nodes12711
import Stage7CClosure.Sign80Nodes12712

namespace Stage7C.Sign80.Lobatto.Band127
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region127.plan := by
  refine Lobatto.complete (m := 12) (ps := cells) outer127 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band127
