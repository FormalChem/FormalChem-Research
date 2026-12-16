import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks080
import Stage7CClosure.Sign80Nodes08000
import Stage7CClosure.Sign80Nodes08001
import Stage7CClosure.Sign80Nodes08002
import Stage7CClosure.Sign80Nodes08003
import Stage7CClosure.Sign80Nodes08004
import Stage7CClosure.Sign80Nodes08005
import Stage7CClosure.Sign80Nodes08006
import Stage7CClosure.Sign80Nodes08007
import Stage7CClosure.Sign80Nodes08008
import Stage7CClosure.Sign80Nodes08009
import Stage7CClosure.Sign80Nodes08010
import Stage7CClosure.Sign80Nodes08011
import Stage7CClosure.Sign80Nodes08012
import Stage7CClosure.Sign80Nodes08013
import Stage7CClosure.Sign80Nodes08014
import Stage7CClosure.Sign80Nodes08015
import Stage7CClosure.Sign80Nodes08016

namespace Stage7C.Sign80.Lobatto.Band080
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region080.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer080 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band080
