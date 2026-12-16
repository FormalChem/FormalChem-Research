import Tail311_120Facts
import TailBatch
import Tail311_120E4
import Tail311_120E5
import Tail311_120E6
import Tail311_120E7
import Tail311_120E8
import Tail311_120E9
import Tail311_120E10
import Tail311_120E11
import Tail311_120E12
import Tail311_120E13
import Tail311_120E14
import Tail311_120E15
import Tail311_120E16
import Tail311_120E17
import Tail311_120E18
import Tail311_120E19
import Tail311_120E20
import Tail311_120E21
import Tail311_120E22
import Tail311_120E23
import Tail311_120E24
import Tail311_120E25
import Tail311_120E26
import Tail311_120E27
import Tail311_120E28
import Tail311_120E29
import Tail311_120E30
import Tail311_120E31
import Tail311_120E32
import Tail311_120E33
import Tail311_120E34
import Tail311_120E35
import Tail311_120E36
import Tail311_120E37
import Tail311_120E38
import Tail311_120E39
import Tail311_120E40
import Tail311_120E41
import Tail311_120E42
import Tail311_120E43
import Tail311_120E44
import Tail311_120E45
import Tail311_120E46
import Tail311_120E47
import Tail311_120E48
import Tail311_120E49
import Tail311_120E50
import Tail311_120E51
import Tail311_120E52
import Tail311_120Y0_4
import Tail311_120Y0_34
import Tail311_120Y1_4
import Tail311_120Y1_34
import Tail311_120Y2_4
import Tail311_120Y2_34
import Tail311_120Y3_4
import Tail311_120Y3_34
import Tail311_120Y4_4
import Tail311_120Y4_34
import Tail311_120Y5_4
import Tail311_120Y5_34
import Tail311_120Y6_4
import Tail311_120Y6_34
import Tail311_120Y7_4
import Tail311_120Y7_34
import Tail311_120Y8_4
import Tail311_120Y8_34
import Tail311_120Y9_4
import Tail311_120Y9_34
import Tail311_120Y10_4
import Tail311_120Y10_34
import Tail311_120Y11_4
import Tail311_120Y11_34
import Tail311_120Y12_4
import Tail311_120Y12_34
import Tail311_120Y13_4
import Tail311_120Y13_34
import Tail311_120Y14_4
import Tail311_120Y14_34
import Tail311_120Y15_4
import Tail311_120Y15_34
import Tail311_120Y16_4
import Tail311_120Y16_34
import Tail311_120Y17_4
import Tail311_120Y17_34
import Tail311_120Y18_4
import Tail311_120Y18_34
import Tail311_120Y19_4
import Tail311_120Y19_34
import Tail311_120Join

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem stripes : ∀ m ∈ table, Stripe fmt recd exceptY m.2 :=
  join_rows
    ⟨p0,row0,(Range.join col0_4 col0_34)⟩
    ⟨p1,row1,(Range.join col1_4 col1_34)⟩
    ⟨p2,row2,(Range.join col2_4 col2_34)⟩
    ⟨p3,row3,(Range.join col3_4 col3_34)⟩
    ⟨p4,row4,(Range.join col4_4 col4_34)⟩
    ⟨p5,row5,(Range.join col5_4 col5_34)⟩
    ⟨p6,row6,(Range.join col6_4 col6_34)⟩
    ⟨p7,row7,(Range.join col7_4 col7_34)⟩
    ⟨p8,row8,(Range.join col8_4 col8_34)⟩
    ⟨p9,row9,(Range.join col9_4 col9_34)⟩
    ⟨p10,row10,(Range.join col10_4 col10_34)⟩
    ⟨p11,row11,(Range.join col11_4 col11_34)⟩
    ⟨p12,row12,(Range.join col12_4 col12_34)⟩
    ⟨p13,row13,(Range.join col13_4 col13_34)⟩
    ⟨p14,row14,(Range.join col14_4 col14_34)⟩
    ⟨p15,row15,(Range.join col15_4 col15_34)⟩
    ⟨p16,row16,(Range.join col16_4 col16_34)⟩
    ⟨p17,row17,(Range.join col17_4 col17_34)⟩
    ⟨p18,row18,(Range.join col18_4 col18_34)⟩
    ⟨p19,row19,(Range.join col19_4 col19_34)⟩

theorem complete : Closed .c120 .r311 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_chart rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join done4 (Range.join done5 done6)) (Range.join done7 (Range.join done8 done9))) (Range.join (Range.join done10 (Range.join done11 done12)) (Range.join done13 (Range.join done14 done15)))) (Range.join (Range.join (Range.join done16 (Range.join done17 done18)) (Range.join done19 (Range.join done20 done21))) (Range.join (Range.join done22 (Range.join done23 done24)) (Range.join done25 (Range.join done26 done27))))) (Range.join (Range.join (Range.join (Range.join done28 (Range.join done29 done30)) (Range.join done31 (Range.join done32 done33))) (Range.join (Range.join done34 (Range.join done35 done36)) (Range.join done37 (Range.join done38 done39)))) (Range.join (Range.join (Range.join done40 (Range.join done41 done42)) (Range.join done43 (Range.join done44 done45))) (Range.join (Range.join done46 (Range.join done47 done48)) (Range.join (Range.join done49 done50) (Range.join done51 done52))))))
    (regular_nonneg (q:=.c120) (k:=.r311) row_eq hw.2 grid_ok moves_ok stripes)

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
