import Stage7CClosure.PhasePanelProof
import Stage7CClosure.PhaseBound125
import Stage7CClosure.PhaseWindow125000
import Stage7CClosure.PhaseWindow125001
import Stage7CClosure.PhaseWindow125002
import Stage7CClosure.PhaseWindow125003
import Stage7CClosure.PhaseWindow125004
import Stage7CClosure.PhaseWindow125005
import Stage7CClosure.PhaseWindow125006
import Stage7CClosure.PhaseWindow125007
import Stage7CClosure.PhaseWindow125008
import Stage7CClosure.PhaseWindow125009
import Stage7CClosure.PhaseWindow125010
import Stage7CClosure.PhaseWindow125011
import Stage7CClosure.PhaseWindow125012
import Stage7CClosure.PhaseWindow125013
import Stage7CClosure.PhaseWindow125014
import Stage7CClosure.PhaseWindow125015
import Stage7CClosure.PhaseWindow125016
import Stage7CClosure.PhaseLine12501
import Stage7CClosure.PhaseLine12502
import Stage7CClosure.PhaseLine12503
import Stage7CClosure.PhaseLine12504

namespace Stage7C.Phase.Vector.Band125
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

theorem leaf01 : LeafBound (target cell01) := by
  refine leaf (d := cell01) ?_ lines01 controls01 ?_
  · iterate 1 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell01) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked01
  · exact checked_row (d := cell01) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked01
  · exact checked_row (d := cell01) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked01
  · exact checked_row (d := cell01) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked01
  · exact checked_row (d := cell01) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked01
  · exact checked_row (d := cell01) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked01
  · exact checked_row (d := cell01) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked01
  · exact checked_row (d := cell01) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked01
  · exact checked_row (d := cell01) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked01
  · exact checked_row (d := cell01) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked01
  · exact checked_row (d := cell01) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked01
  · exact checked_row (d := cell01) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked01
  · exact checked_row (d := cell01) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked01
  · exact checked_row (d := cell01) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked01
  · exact checked_row (d := cell01) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked01
  · exact checked_row (d := cell01) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked01
  · exact checked_row (d := cell01) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked01

theorem leaf02 : LeafBound (target cell02) := by
  refine leaf (d := cell02) ?_ lines02 controls02 ?_
  · iterate 2 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell02) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked02
  · exact checked_row (d := cell02) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked02
  · exact checked_row (d := cell02) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked02
  · exact checked_row (d := cell02) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked02
  · exact checked_row (d := cell02) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked02
  · exact checked_row (d := cell02) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked02
  · exact checked_row (d := cell02) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked02
  · exact checked_row (d := cell02) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked02
  · exact checked_row (d := cell02) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked02
  · exact checked_row (d := cell02) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked02
  · exact checked_row (d := cell02) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked02
  · exact checked_row (d := cell02) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked02
  · exact checked_row (d := cell02) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked02
  · exact checked_row (d := cell02) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked02
  · exact checked_row (d := cell02) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked02
  · exact checked_row (d := cell02) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked02
  · exact checked_row (d := cell02) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked02

theorem leaf03 : LeafBound (target cell03) := by
  refine leaf (d := cell03) ?_ lines03 controls03 ?_
  · iterate 3 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell03) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked03
  · exact checked_row (d := cell03) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked03
  · exact checked_row (d := cell03) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked03
  · exact checked_row (d := cell03) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked03
  · exact checked_row (d := cell03) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked03
  · exact checked_row (d := cell03) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked03
  · exact checked_row (d := cell03) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked03
  · exact checked_row (d := cell03) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked03
  · exact checked_row (d := cell03) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked03
  · exact checked_row (d := cell03) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked03
  · exact checked_row (d := cell03) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked03
  · exact checked_row (d := cell03) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked03
  · exact checked_row (d := cell03) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked03
  · exact checked_row (d := cell03) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked03
  · exact checked_row (d := cell03) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked03
  · exact checked_row (d := cell03) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked03
  · exact checked_row (d := cell03) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked03

theorem leaf04 : LeafBound (target cell04) := by
  refine leaf (d := cell04) ?_ lines04 controls04 ?_
  · iterate 4 apply List.mem_cons_of_mem
    exact List.mem_cons_self
  intro hu i
  fin_cases i
  · exact checked_row (d := cell04) 0 hu Row00.matrices_ok Row00.frozen_ok
      Row00.admissible_ok Row00.checked04
  · exact checked_row (d := cell04) 1 hu Row01.matrices_ok Row01.frozen_ok
      Row01.admissible_ok Row01.checked04
  · exact checked_row (d := cell04) 2 hu Row02.matrices_ok Row02.frozen_ok
      Row02.admissible_ok Row02.checked04
  · exact checked_row (d := cell04) 3 hu Row03.matrices_ok Row03.frozen_ok
      Row03.admissible_ok Row03.checked04
  · exact checked_row (d := cell04) 4 hu Row04.matrices_ok Row04.frozen_ok
      Row04.admissible_ok Row04.checked04
  · exact checked_row (d := cell04) 5 hu Row05.matrices_ok Row05.frozen_ok
      Row05.admissible_ok Row05.checked04
  · exact checked_row (d := cell04) 6 hu Row06.matrices_ok Row06.frozen_ok
      Row06.admissible_ok Row06.checked04
  · exact checked_row (d := cell04) 7 hu Row07.matrices_ok Row07.frozen_ok
      Row07.admissible_ok Row07.checked04
  · exact checked_row (d := cell04) 8 hu Row08.matrices_ok Row08.frozen_ok
      Row08.admissible_ok Row08.checked04
  · exact checked_row (d := cell04) 9 hu Row09.matrices_ok Row09.frozen_ok
      Row09.admissible_ok Row09.checked04
  · exact checked_row (d := cell04) 10 hu Row10.matrices_ok Row10.frozen_ok
      Row10.admissible_ok Row10.checked04
  · exact checked_row (d := cell04) 11 hu Row11.matrices_ok Row11.frozen_ok
      Row11.admissible_ok Row11.checked04
  · exact checked_row (d := cell04) 12 hu Row12.matrices_ok Row12.frozen_ok
      Row12.admissible_ok Row12.checked04
  · exact checked_row (d := cell04) 13 hu Row13.matrices_ok Row13.frozen_ok
      Row13.admissible_ok Row13.checked04
  · exact checked_row (d := cell04) 14 hu Row14.matrices_ok Row14.frozen_ok
      Row14.admissible_ok Row14.checked04
  · exact checked_row (d := cell04) 15 hu Row15.matrices_ok Row15.frozen_ok
      Row15.admissible_ok Row15.checked04
  · exact checked_row (d := cell04) 16 hu Row16.matrices_ok Row16.frozen_ok
      Row16.admissible_ok Row16.checked04

end Stage7C.Phase.Vector.Band125
