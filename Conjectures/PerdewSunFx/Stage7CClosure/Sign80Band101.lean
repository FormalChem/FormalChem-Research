import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks101
import Stage7CClosure.Sign80Nodes10100
import Stage7CClosure.Sign80Nodes10101
import Stage7CClosure.Sign80Nodes10102
import Stage7CClosure.Sign80Nodes10103
import Stage7CClosure.Sign80Nodes10104
import Stage7CClosure.Sign80Nodes10105
import Stage7CClosure.Sign80Nodes10106
import Stage7CClosure.Sign80Nodes10107
import Stage7CClosure.Sign80Nodes10108
import Stage7CClosure.Sign80Nodes10109
import Stage7CClosure.Sign80Nodes10110
import Stage7CClosure.Sign80Nodes10111
import Stage7CClosure.Sign80Nodes10112
import Stage7CClosure.Sign80Nodes10113
import Stage7CClosure.Sign80Nodes10114

namespace Stage7C.Sign80.Lobatto.Band101
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region101.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer101 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band101
