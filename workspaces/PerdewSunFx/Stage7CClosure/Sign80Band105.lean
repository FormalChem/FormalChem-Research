import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks105
import Stage7CClosure.Sign80Nodes10500
import Stage7CClosure.Sign80Nodes10501
import Stage7CClosure.Sign80Nodes10502
import Stage7CClosure.Sign80Nodes10503
import Stage7CClosure.Sign80Nodes10504
import Stage7CClosure.Sign80Nodes10505
import Stage7CClosure.Sign80Nodes10506
import Stage7CClosure.Sign80Nodes10507
import Stage7CClosure.Sign80Nodes10508
import Stage7CClosure.Sign80Nodes10509
import Stage7CClosure.Sign80Nodes10510
import Stage7CClosure.Sign80Nodes10511
import Stage7CClosure.Sign80Nodes10512
import Stage7CClosure.Sign80Nodes10513
import Stage7CClosure.Sign80Nodes10514
import Stage7CClosure.Sign80Nodes10515
import Stage7CClosure.Sign80Nodes10516

namespace Stage7C.Sign80.Lobatto.Band105
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region105.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer105 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band105
