import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks108
import Stage7CClosure.Sign80Nodes10800
import Stage7CClosure.Sign80Nodes10801
import Stage7CClosure.Sign80Nodes10802
import Stage7CClosure.Sign80Nodes10803
import Stage7CClosure.Sign80Nodes10804
import Stage7CClosure.Sign80Nodes10805
import Stage7CClosure.Sign80Nodes10806
import Stage7CClosure.Sign80Nodes10807
import Stage7CClosure.Sign80Nodes10808
import Stage7CClosure.Sign80Nodes10809
import Stage7CClosure.Sign80Nodes10810
import Stage7CClosure.Sign80Nodes10811
import Stage7CClosure.Sign80Nodes10812
import Stage7CClosure.Sign80Nodes10813
import Stage7CClosure.Sign80Nodes10814

namespace Stage7C.Sign80.Lobatto.Band108
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region108.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer108 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band108
