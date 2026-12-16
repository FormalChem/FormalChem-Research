import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks109
import Stage7CClosure.Sign80Nodes10900
import Stage7CClosure.Sign80Nodes10901
import Stage7CClosure.Sign80Nodes10902
import Stage7CClosure.Sign80Nodes10903
import Stage7CClosure.Sign80Nodes10904
import Stage7CClosure.Sign80Nodes10905
import Stage7CClosure.Sign80Nodes10906
import Stage7CClosure.Sign80Nodes10907
import Stage7CClosure.Sign80Nodes10908
import Stage7CClosure.Sign80Nodes10909
import Stage7CClosure.Sign80Nodes10910
import Stage7CClosure.Sign80Nodes10911
import Stage7CClosure.Sign80Nodes10912
import Stage7CClosure.Sign80Nodes10913
import Stage7CClosure.Sign80Nodes10914

namespace Stage7C.Sign80.Lobatto.Band109
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region109.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer109 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band109
