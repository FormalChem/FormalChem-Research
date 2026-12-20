import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks089
import Stage7CClosure.Sign80Nodes08900
import Stage7CClosure.Sign80Nodes08901
import Stage7CClosure.Sign80Nodes08902
import Stage7CClosure.Sign80Nodes08903
import Stage7CClosure.Sign80Nodes08904
import Stage7CClosure.Sign80Nodes08905
import Stage7CClosure.Sign80Nodes08906
import Stage7CClosure.Sign80Nodes08907
import Stage7CClosure.Sign80Nodes08908
import Stage7CClosure.Sign80Nodes08909
import Stage7CClosure.Sign80Nodes08910
import Stage7CClosure.Sign80Nodes08911
import Stage7CClosure.Sign80Nodes08912
import Stage7CClosure.Sign80Nodes08913
import Stage7CClosure.Sign80Nodes08914
import Stage7CClosure.Sign80Nodes08915
import Stage7CClosure.Sign80Nodes08916

namespace Stage7C.Sign80.Lobatto.Band089
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region089.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer089 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band089
