import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks094
import Stage7CClosure.Sign80Nodes09400
import Stage7CClosure.Sign80Nodes09401
import Stage7CClosure.Sign80Nodes09402
import Stage7CClosure.Sign80Nodes09403
import Stage7CClosure.Sign80Nodes09404
import Stage7CClosure.Sign80Nodes09405
import Stage7CClosure.Sign80Nodes09406
import Stage7CClosure.Sign80Nodes09407
import Stage7CClosure.Sign80Nodes09408
import Stage7CClosure.Sign80Nodes09409
import Stage7CClosure.Sign80Nodes09410
import Stage7CClosure.Sign80Nodes09411
import Stage7CClosure.Sign80Nodes09412
import Stage7CClosure.Sign80Nodes09413
import Stage7CClosure.Sign80Nodes09414
import Stage7CClosure.Sign80Nodes09415
import Stage7CClosure.Sign80Nodes09416

namespace Stage7C.Sign80.Lobatto.Band094
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region094.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer094 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band094
