import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks077
import Stage7CClosure.Sign80Nodes07700
import Stage7CClosure.Sign80Nodes07701
import Stage7CClosure.Sign80Nodes07702
import Stage7CClosure.Sign80Nodes07703
import Stage7CClosure.Sign80Nodes07704
import Stage7CClosure.Sign80Nodes07705
import Stage7CClosure.Sign80Nodes07706
import Stage7CClosure.Sign80Nodes07707
import Stage7CClosure.Sign80Nodes07708
import Stage7CClosure.Sign80Nodes07709
import Stage7CClosure.Sign80Nodes07710
import Stage7CClosure.Sign80Nodes07711
import Stage7CClosure.Sign80Nodes07712
import Stage7CClosure.Sign80Nodes07713
import Stage7CClosure.Sign80Nodes07714

namespace Stage7C.Sign80.Lobatto.Band077
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region077.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer077 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band077
