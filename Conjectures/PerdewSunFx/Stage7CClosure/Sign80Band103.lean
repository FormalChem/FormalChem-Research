import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks103
import Stage7CClosure.Sign80Nodes10300
import Stage7CClosure.Sign80Nodes10301
import Stage7CClosure.Sign80Nodes10302
import Stage7CClosure.Sign80Nodes10303
import Stage7CClosure.Sign80Nodes10304
import Stage7CClosure.Sign80Nodes10305
import Stage7CClosure.Sign80Nodes10306
import Stage7CClosure.Sign80Nodes10307
import Stage7CClosure.Sign80Nodes10308
import Stage7CClosure.Sign80Nodes10309
import Stage7CClosure.Sign80Nodes10310
import Stage7CClosure.Sign80Nodes10311
import Stage7CClosure.Sign80Nodes10312
import Stage7CClosure.Sign80Nodes10313
import Stage7CClosure.Sign80Nodes10314
import Stage7CClosure.Sign80Nodes10315
import Stage7CClosure.Sign80Nodes10316

namespace Stage7C.Sign80.Lobatto.Band103
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region103.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer103 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band103
