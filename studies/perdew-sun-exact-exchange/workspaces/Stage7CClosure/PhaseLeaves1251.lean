import Stage7CClosure.PhasePanelProof
import Stage7CClosure.PhaseBound125
import Stage7CClosure.PhaseWindow125100
import Stage7CClosure.PhaseWindow125101
import Stage7CClosure.PhaseWindow125102
import Stage7CClosure.PhaseWindow125103
import Stage7CClosure.PhaseWindow125104
import Stage7CClosure.PhaseWindow125105
import Stage7CClosure.PhaseWindow125106
import Stage7CClosure.PhaseWindow125107
import Stage7CClosure.PhaseWindow125108
import Stage7CClosure.PhaseWindow125109
import Stage7CClosure.PhaseWindow125110
import Stage7CClosure.PhaseWindow125111
import Stage7CClosure.PhaseWindow125112
import Stage7CClosure.PhaseWindow125113
import Stage7CClosure.PhaseWindow125114
import Stage7CClosure.PhaseWindow125115
import Stage7CClosure.PhaseWindow125116
import Stage7CClosure.PhaseLine12505
import Stage7CClosure.PhaseLine12506
import Stage7CClosure.PhaseLine12507
import Stage7CClosure.PhaseLine12508

namespace Stage7C.Phase.Vector.Band125
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

theorem leaf05 : LeafBound (target cell05) := by
  refine leaf (d := cell05) ?_ lines05 controls05 ?_
  · iterate 5 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell05) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked05
  · exact checked_row (d := cell05) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked05
  · exact checked_row (d := cell05) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked05
  · exact checked_row (d := cell05) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked05
  · exact checked_row (d := cell05) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked05
  · exact checked_row (d := cell05) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked05
  · exact checked_row (d := cell05) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked05
  · exact checked_row (d := cell05) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked05
  · exact checked_row (d := cell05) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked05
  · exact checked_row (d := cell05) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked05
  · exact checked_row (d := cell05) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked05
  · exact checked_row (d := cell05) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked05
  · exact checked_row (d := cell05) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked05
  · exact checked_row (d := cell05) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked05
  · exact checked_row (d := cell05) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked05
  · exact checked_row (d := cell05) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked05
  · exact checked_row (d := cell05) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked05

theorem leaf06 : LeafBound (target cell06) := by
  refine leaf (d := cell06) ?_ lines06 controls06 ?_
  · iterate 6 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell06) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked06
  · exact checked_row (d := cell06) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked06
  · exact checked_row (d := cell06) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked06
  · exact checked_row (d := cell06) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked06
  · exact checked_row (d := cell06) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked06
  · exact checked_row (d := cell06) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked06
  · exact checked_row (d := cell06) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked06
  · exact checked_row (d := cell06) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked06
  · exact checked_row (d := cell06) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked06
  · exact checked_row (d := cell06) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked06
  · exact checked_row (d := cell06) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked06
  · exact checked_row (d := cell06) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked06
  · exact checked_row (d := cell06) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked06
  · exact checked_row (d := cell06) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked06
  · exact checked_row (d := cell06) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked06
  · exact checked_row (d := cell06) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked06
  · exact checked_row (d := cell06) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked06

theorem leaf07 : LeafBound (target cell07) := by
  refine leaf (d := cell07) ?_ lines07 controls07 ?_
  · iterate 7 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell07) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked07
  · exact checked_row (d := cell07) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked07
  · exact checked_row (d := cell07) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked07
  · exact checked_row (d := cell07) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked07
  · exact checked_row (d := cell07) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked07
  · exact checked_row (d := cell07) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked07
  · exact checked_row (d := cell07) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked07
  · exact checked_row (d := cell07) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked07
  · exact checked_row (d := cell07) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked07
  · exact checked_row (d := cell07) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked07
  · exact checked_row (d := cell07) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked07
  · exact checked_row (d := cell07) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked07
  · exact checked_row (d := cell07) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked07
  · exact checked_row (d := cell07) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked07
  · exact checked_row (d := cell07) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked07
  · exact checked_row (d := cell07) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked07
  · exact checked_row (d := cell07) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked07

theorem leaf08 : LeafBound (target cell08) := by
  refine leaf (d := cell08) ?_ lines08 controls08 ?_
  · iterate 8 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell08) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked08
  · exact checked_row (d := cell08) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked08
  · exact checked_row (d := cell08) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked08
  · exact checked_row (d := cell08) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked08
  · exact checked_row (d := cell08) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked08
  · exact checked_row (d := cell08) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked08
  · exact checked_row (d := cell08) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked08
  · exact checked_row (d := cell08) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked08
  · exact checked_row (d := cell08) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked08
  · exact checked_row (d := cell08) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked08
  · exact checked_row (d := cell08) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked08
  · exact checked_row (d := cell08) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked08
  · exact checked_row (d := cell08) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked08
  · exact checked_row (d := cell08) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked08
  · exact checked_row (d := cell08) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked08
  · exact checked_row (d := cell08) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked08
  · exact checked_row (d := cell08) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked08

end Stage7C.Phase.Vector.Band125
