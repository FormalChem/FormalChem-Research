import Tail212_102Facts
import TailBatch
import Tail212_102E4
import Tail212_102E5
import Tail212_102E6
import Tail212_102E7
import Tail212_102E8
import Tail212_102E9
import Tail212_102E10
import Tail212_102E11
import Tail212_102E12
import Tail212_102E13
import Tail212_102E14
import Tail212_102E15
import Tail212_102E16
import Tail212_102E17
import Tail212_102E18
import Tail212_102E19
import Tail212_102E20
import Tail212_102E21
import Tail212_102E22
import Tail212_102E23
import Tail212_102E24
import Tail212_102E25
import Tail212_102E26
import Tail212_102E27
import Tail212_102E28
import Tail212_102E29
import Tail212_102E30
import Tail212_102E31
import Tail212_102E32
import Tail212_102E33
import Tail212_102E34
import Tail212_102E35
import Tail212_102E36
import Tail212_102E37
import Tail212_102E38
import Tail212_102E39
import Tail212_102E40
import Tail212_102E41
import Tail212_102E42
import Tail212_102E43
import Tail212_102E44
import Tail212_102E45
import Tail212_102E46
import Tail212_102E47
import Tail212_102E48
import Tail212_102E49
import Tail212_102E50
import Tail212_102E51
import Tail212_102E52
import Tail212_102E53
import Tail212_102E54
import Tail212_102E55
import Tail212_102E56
import Tail212_102E57
import Tail212_102E58
import Tail212_102E59
import Tail212_102E60
import Tail212_102E61
import Tail212_102E62
import Tail212_102E63
import Tail212_102E64
import Tail212_102E65
import Tail212_102E66
import Tail212_102E67
import Tail212_102Y0_4
import Tail212_102Y0_20
import Tail212_102Y0_36
import Tail212_102Y0_52
import Tail212_102Y1_4
import Tail212_102Y1_20
import Tail212_102Y1_36
import Tail212_102Y1_52
import Tail212_102Y2_4
import Tail212_102Y2_20
import Tail212_102Y2_36
import Tail212_102Y2_52
import Tail212_102Y3_4
import Tail212_102Y3_20
import Tail212_102Y3_36
import Tail212_102Y3_52
import Tail212_102Y4_4
import Tail212_102Y4_20
import Tail212_102Y4_36
import Tail212_102Y4_52
import Tail212_102Y5_4
import Tail212_102Y5_20
import Tail212_102Y5_36
import Tail212_102Y5_52
import Tail212_102Y6_4
import Tail212_102Y6_20
import Tail212_102Y6_36
import Tail212_102Y6_52
import Tail212_102Y7_4
import Tail212_102Y7_20
import Tail212_102Y7_36
import Tail212_102Y7_52
import Tail212_102Y8_4
import Tail212_102Y8_20
import Tail212_102Y8_36
import Tail212_102Y8_52
import Tail212_102Y9_4
import Tail212_102Y9_20
import Tail212_102Y9_36
import Tail212_102Y9_52
import Tail212_102Y10_4
import Tail212_102Y10_20
import Tail212_102Y10_36
import Tail212_102Y10_52
import Tail212_102Y11_4
import Tail212_102Y11_20
import Tail212_102Y11_36
import Tail212_102Y11_52
import Tail212_102Y12_4
import Tail212_102Y12_20
import Tail212_102Y12_36
import Tail212_102Y12_52
import Tail212_102Y13_4
import Tail212_102Y13_20
import Tail212_102Y13_36
import Tail212_102Y13_52
import Tail212_102Y14_4
import Tail212_102Y14_20
import Tail212_102Y14_36
import Tail212_102Y14_52
import Tail212_102Y15_4
import Tail212_102Y15_20
import Tail212_102Y15_36
import Tail212_102Y15_52
import Tail212_102Y16_4
import Tail212_102Y16_20
import Tail212_102Y16_36
import Tail212_102Y16_52
import Tail212_102Y17_4
import Tail212_102Y17_20
import Tail212_102Y17_36
import Tail212_102Y17_52
import Tail212_102Y18_4
import Tail212_102Y18_20
import Tail212_102Y18_36
import Tail212_102Y18_52
import Tail212_102Y19_4
import Tail212_102Y19_20
import Tail212_102Y19_36
import Tail212_102Y19_52
import Tail212_102Join

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem stripes : ∀ m ∈ table, Stripe fmt recd exceptY m.2 :=
  join_rows
    ⟨p0,row0,(Range.join (Range.join col0_4 col0_20) (Range.join col0_36 col0_52))⟩
    ⟨p1,row1,(Range.join (Range.join col1_4 col1_20) (Range.join col1_36 col1_52))⟩
    ⟨p2,row2,(Range.join (Range.join col2_4 col2_20) (Range.join col2_36 col2_52))⟩
    ⟨p3,row3,(Range.join (Range.join col3_4 col3_20) (Range.join col3_36 col3_52))⟩
    ⟨p4,row4,(Range.join (Range.join col4_4 col4_20) (Range.join col4_36 col4_52))⟩
    ⟨p5,row5,(Range.join (Range.join col5_4 col5_20) (Range.join col5_36 col5_52))⟩
    ⟨p6,row6,(Range.join (Range.join col6_4 col6_20) (Range.join col6_36 col6_52))⟩
    ⟨p7,row7,(Range.join (Range.join col7_4 col7_20) (Range.join col7_36 col7_52))⟩
    ⟨p8,row8,(Range.join (Range.join col8_4 col8_20) (Range.join col8_36 col8_52))⟩
    ⟨p9,row9,(Range.join (Range.join col9_4 col9_20) (Range.join col9_36 col9_52))⟩
    ⟨p10,row10,(Range.join (Range.join col10_4 col10_20) (Range.join col10_36 col10_52))⟩
    ⟨p11,row11,(Range.join (Range.join col11_4 col11_20) (Range.join col11_36 col11_52))⟩
    ⟨p12,row12,(Range.join (Range.join col12_4 col12_20) (Range.join col12_36 col12_52))⟩
    ⟨p13,row13,(Range.join (Range.join col13_4 col13_20) (Range.join col13_36 col13_52))⟩
    ⟨p14,row14,(Range.join (Range.join col14_4 col14_20) (Range.join col14_36 col14_52))⟩
    ⟨p15,row15,(Range.join (Range.join col15_4 col15_20) (Range.join col15_36 col15_52))⟩
    ⟨p16,row16,(Range.join (Range.join col16_4 col16_20) (Range.join col16_36 col16_52))⟩
    ⟨p17,row17,(Range.join (Range.join col17_4 col17_20) (Range.join col17_36 col17_52))⟩
    ⟨p18,row18,(Range.join (Range.join col18_4 col18_20) (Range.join col18_36 col18_52))⟩
    ⟨p19,row19,(Range.join (Range.join col19_4 col19_20) (Range.join col19_36 col19_52))⟩

theorem complete : Closed .c102 .r212 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_chart rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join (Range.join done4 done5) (Range.join done6 done7)) (Range.join (Range.join done8 done9) (Range.join done10 done11))) (Range.join (Range.join (Range.join done12 done13) (Range.join done14 done15)) (Range.join (Range.join done16 done17) (Range.join done18 done19)))) (Range.join (Range.join (Range.join (Range.join done20 done21) (Range.join done22 done23)) (Range.join (Range.join done24 done25) (Range.join done26 done27))) (Range.join (Range.join (Range.join done28 done29) (Range.join done30 done31)) (Range.join (Range.join done32 done33) (Range.join done34 done35))))) (Range.join (Range.join (Range.join (Range.join (Range.join done36 done37) (Range.join done38 done39)) (Range.join (Range.join done40 done41) (Range.join done42 done43))) (Range.join (Range.join (Range.join done44 done45) (Range.join done46 done47)) (Range.join (Range.join done48 done49) (Range.join done50 done51)))) (Range.join (Range.join (Range.join (Range.join done52 done53) (Range.join done54 done55)) (Range.join (Range.join done56 done57) (Range.join done58 done59))) (Range.join (Range.join (Range.join done60 done61) (Range.join done62 done63)) (Range.join (Range.join done64 done65) (Range.join done66 done67))))))
    (regular_nonneg (q:=.c102) (k:=.r212) row_eq hw.2 grid_ok moves_ok stripes)

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
