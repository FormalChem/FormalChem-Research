import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks099
import Stage7CClosure.Sign80Nodes09900
import Stage7CClosure.Sign80Nodes09901
import Stage7CClosure.Sign80Nodes09902
import Stage7CClosure.Sign80Nodes09903
import Stage7CClosure.Sign80Nodes09904
import Stage7CClosure.Sign80Nodes09905
import Stage7CClosure.Sign80Nodes09906
import Stage7CClosure.Sign80Nodes09907
import Stage7CClosure.Sign80Nodes09908
import Stage7CClosure.Sign80Nodes09909
import Stage7CClosure.Sign80Nodes09910
import Stage7CClosure.Sign80Nodes09911
import Stage7CClosure.Sign80Nodes09912
import Stage7CClosure.Sign80Nodes09913
import Stage7CClosure.Sign80Nodes09914
import Stage7CClosure.Sign80Nodes09915
import Stage7CClosure.Sign80Nodes09916

namespace Stage7C.Sign80.Lobatto.Band099
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region099.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer099 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band099
