import Stage7CClosure.PhasePanelProof
import Stage7CClosure.PhaseWindow075000
import Stage7CClosure.PhaseWindow075001
import Stage7CClosure.PhaseWindow075002
import Stage7CClosure.PhaseWindow075003
import Stage7CClosure.PhaseWindow075004
import Stage7CClosure.PhaseWindow075005
import Stage7CClosure.PhaseWindow075006
import Stage7CClosure.PhaseWindow075007
import Stage7CClosure.PhaseWindow075008
import Stage7CClosure.PhaseWindow075009
import Stage7CClosure.PhaseWindow075010
import Stage7CClosure.PhaseWindow075011
import Stage7CClosure.PhaseWindow075012
import Stage7CClosure.PhaseWindow075013
import Stage7CClosure.PhaseWindow075014
import Stage7CClosure.PhaseWindow075015
import Stage7CClosure.PhaseWindow075016
import Stage7CClosure.PhaseLine07509

namespace Stage7C.Phase.Vector.Band075
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

abbrev target (d : Data) := d.box 4812216 5991864

theorem leaf09 : LeafBound (target cell09) := by
  refine leaf_of_panel (d := cell09) (a := 4812216) (b := 5991864)
    (at_index 75 (by decide +kernel)) Mass.strip075 ?_ lines09 controls09 ?_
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

end Stage7C.Phase.Vector.Band075
