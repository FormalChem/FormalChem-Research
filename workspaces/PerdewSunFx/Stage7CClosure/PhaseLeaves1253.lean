import Stage7CClosure.PhasePanelProof
import Stage7CClosure.PhaseBound125
import Stage7CClosure.PhaseWindow125300
import Stage7CClosure.PhaseWindow125301
import Stage7CClosure.PhaseWindow125302
import Stage7CClosure.PhaseWindow125303
import Stage7CClosure.PhaseWindow125304
import Stage7CClosure.PhaseWindow125305
import Stage7CClosure.PhaseWindow125306
import Stage7CClosure.PhaseWindow125307
import Stage7CClosure.PhaseWindow125308
import Stage7CClosure.PhaseWindow125309
import Stage7CClosure.PhaseWindow125310
import Stage7CClosure.PhaseWindow125311
import Stage7CClosure.PhaseWindow125312
import Stage7CClosure.PhaseWindow125313
import Stage7CClosure.PhaseWindow125314
import Stage7CClosure.PhaseWindow125315
import Stage7CClosure.PhaseWindow125316
import Stage7CClosure.PhaseLine12512
import Stage7CClosure.PhaseLine12513
import Stage7CClosure.PhaseLine12514

namespace Stage7C.Phase.Vector.Band125
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

theorem leaf12 : LeafBound (target cell12) := by
  refine leaf (d := cell12) ?_ lines12 controls12 ?_
  · iterate 12 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell12) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked12
  · exact checked_row (d := cell12) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked12
  · exact checked_row (d := cell12) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked12
  · exact checked_row (d := cell12) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked12
  · exact checked_row (d := cell12) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked12
  · exact checked_row (d := cell12) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked12
  · exact checked_row (d := cell12) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked12
  · exact checked_row (d := cell12) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked12
  · exact checked_row (d := cell12) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked12
  · exact checked_row (d := cell12) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked12
  · exact checked_row (d := cell12) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked12
  · exact checked_row (d := cell12) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked12
  · exact checked_row (d := cell12) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked12
  · exact checked_row (d := cell12) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked12
  · exact checked_row (d := cell12) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked12
  · exact checked_row (d := cell12) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked12
  · exact checked_row (d := cell12) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked12

theorem leaf13 : LeafBound (target cell13) := by
  refine leaf (d := cell13) ?_ lines13 controls13 ?_
  · iterate 13 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell13) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked13
  · exact checked_row (d := cell13) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked13
  · exact checked_row (d := cell13) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked13
  · exact checked_row (d := cell13) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked13
  · exact checked_row (d := cell13) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked13
  · exact checked_row (d := cell13) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked13
  · exact checked_row (d := cell13) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked13
  · exact checked_row (d := cell13) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked13
  · exact checked_row (d := cell13) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked13
  · exact checked_row (d := cell13) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked13
  · exact checked_row (d := cell13) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked13
  · exact checked_row (d := cell13) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked13
  · exact checked_row (d := cell13) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked13
  · exact checked_row (d := cell13) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked13
  · exact checked_row (d := cell13) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked13
  · exact checked_row (d := cell13) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked13
  · exact checked_row (d := cell13) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked13

theorem leaf14 : LeafBound (target cell14) := by
  refine leaf (d := cell14) ?_ lines14 controls14 ?_
  · iterate 14 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell14) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked14
  · exact checked_row (d := cell14) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked14
  · exact checked_row (d := cell14) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked14
  · exact checked_row (d := cell14) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked14
  · exact checked_row (d := cell14) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked14
  · exact checked_row (d := cell14) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked14
  · exact checked_row (d := cell14) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked14
  · exact checked_row (d := cell14) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked14
  · exact checked_row (d := cell14) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked14
  · exact checked_row (d := cell14) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked14
  · exact checked_row (d := cell14) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked14
  · exact checked_row (d := cell14) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked14
  · exact checked_row (d := cell14) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked14
  · exact checked_row (d := cell14) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked14
  · exact checked_row (d := cell14) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked14
  · exact checked_row (d := cell14) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked14
  · exact checked_row (d := cell14) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked14

end Stage7C.Phase.Vector.Band125
