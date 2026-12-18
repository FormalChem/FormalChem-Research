import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks106
import Stage7CClosure.Sign80Nodes10600
import Stage7CClosure.Sign80Nodes10601
import Stage7CClosure.Sign80Nodes10602
import Stage7CClosure.Sign80Nodes10603
import Stage7CClosure.Sign80Nodes10604
import Stage7CClosure.Sign80Nodes10605
import Stage7CClosure.Sign80Nodes10606
import Stage7CClosure.Sign80Nodes10607
import Stage7CClosure.Sign80Nodes10608
import Stage7CClosure.Sign80Nodes10609
import Stage7CClosure.Sign80Nodes10610
import Stage7CClosure.Sign80Nodes10611
import Stage7CClosure.Sign80Nodes10612
import Stage7CClosure.Sign80Nodes10613
import Stage7CClosure.Sign80Nodes10614
import Stage7CClosure.Sign80Nodes10615
import Stage7CClosure.Sign80Nodes10616

namespace Stage7C.Sign80.Lobatto.Band106
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region106.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer106 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band106
