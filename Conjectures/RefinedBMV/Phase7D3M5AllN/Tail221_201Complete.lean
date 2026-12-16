import Tail221_201Facts
import TailBatch
import Tail221_201Y0_4
import Tail221_201Y1_4
import Tail221_201Y2_4
import Tail221_201Y3_4
import Tail221_201Y4_4
import Tail221_201Y5_4
import Tail221_201Y6_4
import Tail221_201Y7_4
import Tail221_201Y8_4
import Tail221_201Y9_4
import Tail221_201Y10_4
import Tail221_201Y11_4
import Tail221_201Y12_4
import Tail221_201Y13_4
import Tail221_201Y14_4
import Tail221_201Y15_4
import Tail221_201Y16_4
import Tail221_201Y17_4
import Tail221_201Y18_4
import Tail221_201Y19_4
import Tail221_201Join

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem stripes : ∀ m ∈ table, Stripe fmt recd exceptY m.2 :=
  join_rows
    ⟨p0,row0,col0_4⟩
    ⟨p1,row1,col1_4⟩
    ⟨p2,row2,col2_4⟩
    ⟨p3,row3,col3_4⟩
    ⟨p4,row4,col4_4⟩
    ⟨p5,row5,col5_4⟩
    ⟨p6,row6,col6_4⟩
    ⟨p7,row7,col7_4⟩
    ⟨p8,row8,col8_4⟩
    ⟨p9,row9,col9_4⟩
    ⟨p10,row10,col10_4⟩
    ⟨p11,row11,col11_4⟩
    ⟨p12,row12,col12_4⟩
    ⟨p13,row13,col13_4⟩
    ⟨p14,row14,col14_4⟩
    ⟨p15,row15,col15_4⟩
    ⟨p16,row16,col16_4⟩
    ⟨p17,row17,col17_4⟩
    ⟨p18,row18,col18_4⟩
    ⟨p19,row19,col19_4⟩

theorem complete : Closed .c201 .r221 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_simple rfl row_eq hw.2 grid_ok moves_ok stripes

end RefinedBMV.Phase7H.Newton.Sweep.R221_201
