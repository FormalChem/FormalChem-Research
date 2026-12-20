import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks095
import Stage7CClosure.Sign80Nodes09500
import Stage7CClosure.Sign80Nodes09501
import Stage7CClosure.Sign80Nodes09502
import Stage7CClosure.Sign80Nodes09503
import Stage7CClosure.Sign80Nodes09504
import Stage7CClosure.Sign80Nodes09505
import Stage7CClosure.Sign80Nodes09506
import Stage7CClosure.Sign80Nodes09507
import Stage7CClosure.Sign80Nodes09508
import Stage7CClosure.Sign80Nodes09509
import Stage7CClosure.Sign80Nodes09510
import Stage7CClosure.Sign80Nodes09511
import Stage7CClosure.Sign80Nodes09512
import Stage7CClosure.Sign80Nodes09513
import Stage7CClosure.Sign80Nodes09514
import Stage7CClosure.Sign80Nodes09515
import Stage7CClosure.Sign80Nodes09516

namespace Stage7C.Sign80.Lobatto.Band095
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region095.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer095 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band095
