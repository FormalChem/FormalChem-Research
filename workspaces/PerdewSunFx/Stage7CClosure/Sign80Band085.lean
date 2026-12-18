import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks085
import Stage7CClosure.Sign80Nodes08500
import Stage7CClosure.Sign80Nodes08501
import Stage7CClosure.Sign80Nodes08502
import Stage7CClosure.Sign80Nodes08503
import Stage7CClosure.Sign80Nodes08504
import Stage7CClosure.Sign80Nodes08505
import Stage7CClosure.Sign80Nodes08506
import Stage7CClosure.Sign80Nodes08507
import Stage7CClosure.Sign80Nodes08508
import Stage7CClosure.Sign80Nodes08509
import Stage7CClosure.Sign80Nodes08510
import Stage7CClosure.Sign80Nodes08511
import Stage7CClosure.Sign80Nodes08512
import Stage7CClosure.Sign80Nodes08513
import Stage7CClosure.Sign80Nodes08514
import Stage7CClosure.Sign80Nodes08515
import Stage7CClosure.Sign80Nodes08516

namespace Stage7C.Sign80.Lobatto.Band085
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region085.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer085 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band085
