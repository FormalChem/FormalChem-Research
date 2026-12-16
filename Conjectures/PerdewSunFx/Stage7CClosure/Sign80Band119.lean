import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks119
import Stage7CClosure.Sign80Nodes11900
import Stage7CClosure.Sign80Nodes11901
import Stage7CClosure.Sign80Nodes11902
import Stage7CClosure.Sign80Nodes11903
import Stage7CClosure.Sign80Nodes11904
import Stage7CClosure.Sign80Nodes11905
import Stage7CClosure.Sign80Nodes11906
import Stage7CClosure.Sign80Nodes11907
import Stage7CClosure.Sign80Nodes11908
import Stage7CClosure.Sign80Nodes11909
import Stage7CClosure.Sign80Nodes11910
import Stage7CClosure.Sign80Nodes11911
import Stage7CClosure.Sign80Nodes11912
import Stage7CClosure.Sign80Nodes11913
import Stage7CClosure.Sign80Nodes11914

namespace Stage7C.Sign80.Lobatto.Band119
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region119.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer119 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band119
