import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks104
import Stage7CClosure.Sign80Nodes10400
import Stage7CClosure.Sign80Nodes10401
import Stage7CClosure.Sign80Nodes10402
import Stage7CClosure.Sign80Nodes10403
import Stage7CClosure.Sign80Nodes10404
import Stage7CClosure.Sign80Nodes10405
import Stage7CClosure.Sign80Nodes10406
import Stage7CClosure.Sign80Nodes10407
import Stage7CClosure.Sign80Nodes10408
import Stage7CClosure.Sign80Nodes10409
import Stage7CClosure.Sign80Nodes10410
import Stage7CClosure.Sign80Nodes10411
import Stage7CClosure.Sign80Nodes10412
import Stage7CClosure.Sign80Nodes10413
import Stage7CClosure.Sign80Nodes10414
import Stage7CClosure.Sign80Nodes10415
import Stage7CClosure.Sign80Nodes10416

namespace Stage7C.Sign80.Lobatto.Band104
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region104.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer104 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band104
