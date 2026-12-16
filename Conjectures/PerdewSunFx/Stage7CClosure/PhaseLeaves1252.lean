import Stage7CClosure.PhasePanelProof
import Stage7CClosure.PhaseBound125
import Stage7CClosure.PhaseWindow125200
import Stage7CClosure.PhaseWindow125201
import Stage7CClosure.PhaseWindow125202
import Stage7CClosure.PhaseWindow125203
import Stage7CClosure.PhaseWindow125204
import Stage7CClosure.PhaseWindow125205
import Stage7CClosure.PhaseWindow125206
import Stage7CClosure.PhaseWindow125207
import Stage7CClosure.PhaseWindow125208
import Stage7CClosure.PhaseWindow125209
import Stage7CClosure.PhaseWindow125210
import Stage7CClosure.PhaseWindow125211
import Stage7CClosure.PhaseWindow125212
import Stage7CClosure.PhaseWindow125213
import Stage7CClosure.PhaseWindow125214
import Stage7CClosure.PhaseWindow125215
import Stage7CClosure.PhaseWindow125216
import Stage7CClosure.PhaseLine12509
import Stage7CClosure.PhaseLine12510
import Stage7CClosure.PhaseLine12511

namespace Stage7C.Phase.Vector.Band125
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

theorem leaf09 : LeafBound (target cell09) := by
  refine leaf (d := cell09) ?_ lines09 controls09 ?_
  · iterate 9 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell09) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked09
  · exact checked_row (d := cell09) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked09
  · exact checked_row (d := cell09) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked09
  · exact checked_row (d := cell09) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked09
  · exact checked_row (d := cell09) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked09
  · exact checked_row (d := cell09) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked09
  · exact checked_row (d := cell09) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked09
  · exact checked_row (d := cell09) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked09
  · exact checked_row (d := cell09) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked09
  · exact checked_row (d := cell09) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked09
  · exact checked_row (d := cell09) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked09
  · exact checked_row (d := cell09) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked09
  · exact checked_row (d := cell09) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked09
  · exact checked_row (d := cell09) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked09
  · exact checked_row (d := cell09) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked09
  · exact checked_row (d := cell09) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked09
  · exact checked_row (d := cell09) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked09

theorem leaf10 : LeafBound (target cell10) := by
  refine leaf (d := cell10) ?_ lines10 controls10 ?_
  · iterate 10 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell10) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked10
  · exact checked_row (d := cell10) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked10
  · exact checked_row (d := cell10) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked10
  · exact checked_row (d := cell10) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked10
  · exact checked_row (d := cell10) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked10
  · exact checked_row (d := cell10) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked10
  · exact checked_row (d := cell10) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked10
  · exact checked_row (d := cell10) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked10
  · exact checked_row (d := cell10) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked10
  · exact checked_row (d := cell10) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked10
  · exact checked_row (d := cell10) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked10
  · exact checked_row (d := cell10) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked10
  · exact checked_row (d := cell10) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked10
  · exact checked_row (d := cell10) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked10
  · exact checked_row (d := cell10) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked10
  · exact checked_row (d := cell10) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked10
  · exact checked_row (d := cell10) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked10

theorem leaf11 : LeafBound (target cell11) := by
  refine leaf (d := cell11) ?_ lines11 controls11 ?_
  · iterate 11 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell11) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked11
  · exact checked_row (d := cell11) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked11
  · exact checked_row (d := cell11) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked11
  · exact checked_row (d := cell11) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked11
  · exact checked_row (d := cell11) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked11
  · exact checked_row (d := cell11) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked11
  · exact checked_row (d := cell11) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked11
  · exact checked_row (d := cell11) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked11
  · exact checked_row (d := cell11) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked11
  · exact checked_row (d := cell11) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked11
  · exact checked_row (d := cell11) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked11
  · exact checked_row (d := cell11) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked11
  · exact checked_row (d := cell11) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked11
  · exact checked_row (d := cell11) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked11
  · exact checked_row (d := cell11) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked11
  · exact checked_row (d := cell11) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked11
  · exact checked_row (d := cell11) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked11

end Stage7C.Phase.Vector.Band125
