import Tail122_102Facts
import TailBatch
import Tail122_102E4
import Tail122_102E5
import Tail122_102E6
import Tail122_102E7
import Tail122_102E8
import Tail122_102E9
import Tail122_102E10
import Tail122_102E11
import Tail122_102E12
import Tail122_102E13
import Tail122_102E14
import Tail122_102E15
import Tail122_102E16
import Tail122_102E17
import Tail122_102E18
import Tail122_102E19
import Tail122_102E20
import Tail122_102E21
import Tail122_102E22
import Tail122_102E23
import Tail122_102E24
import Tail122_102E25
import Tail122_102E26
import Tail122_102E27
import Tail122_102E28
import Tail122_102E29
import Tail122_102E30
import Tail122_102E31
import Tail122_102E32
import Tail122_102E33
import Tail122_102E34
import Tail122_102E35
import Tail122_102E36
import Tail122_102E37
import Tail122_102E38
import Tail122_102E39
import Tail122_102E40
import Tail122_102E41
import Tail122_102E42
import Tail122_102E43
import Tail122_102E44
import Tail122_102E45
import Tail122_102E46
import Tail122_102E47
import Tail122_102E48
import Tail122_102E49
import Tail122_102E50
import Tail122_102E51
import Tail122_102E52
import Tail122_102E53
import Tail122_102E54
import Tail122_102E55
import Tail122_102E56
import Tail122_102E57
import Tail122_102E58
import Tail122_102E59
import Tail122_102E60
import Tail122_102E61
import Tail122_102E62
import Tail122_102E63
import Tail122_102E64
import Tail122_102E65
import Tail122_102E66
import Tail122_102E67
import Tail122_102E68
import Tail122_102E69
import Tail122_102E70
import Tail122_102E71
import Tail122_102E72
import Tail122_102E73
import Tail122_102E74
import Tail122_102E75
import Tail122_102E76
import Tail122_102E77
import Tail122_102E78
import Tail122_102E79
import Tail122_102E80
import Tail122_102E81
import Tail122_102E82
import Tail122_102Y0_4
import Tail122_102Y0_20
import Tail122_102Y0_36
import Tail122_102Y0_52
import Tail122_102Y0_68
import Tail122_102Y1_4
import Tail122_102Y1_20
import Tail122_102Y1_36
import Tail122_102Y1_52
import Tail122_102Y1_68
import Tail122_102Y2_4
import Tail122_102Y2_20
import Tail122_102Y2_36
import Tail122_102Y2_52
import Tail122_102Y2_68
import Tail122_102Y3_4
import Tail122_102Y3_20
import Tail122_102Y3_36
import Tail122_102Y3_52
import Tail122_102Y3_68
import Tail122_102Y4_4
import Tail122_102Y4_20
import Tail122_102Y4_36
import Tail122_102Y4_52
import Tail122_102Y4_68
import Tail122_102Y5_4
import Tail122_102Y5_20
import Tail122_102Y5_36
import Tail122_102Y5_52
import Tail122_102Y5_68
import Tail122_102Y6_4
import Tail122_102Y6_20
import Tail122_102Y6_36
import Tail122_102Y6_52
import Tail122_102Y6_68
import Tail122_102Y7_4
import Tail122_102Y7_20
import Tail122_102Y7_36
import Tail122_102Y7_52
import Tail122_102Y7_68
import Tail122_102Y8_4
import Tail122_102Y8_20
import Tail122_102Y8_36
import Tail122_102Y8_52
import Tail122_102Y8_68
import Tail122_102Y9_4
import Tail122_102Y9_20
import Tail122_102Y9_36
import Tail122_102Y9_52
import Tail122_102Y9_68
import Tail122_102Y10_4
import Tail122_102Y10_20
import Tail122_102Y10_36
import Tail122_102Y10_52
import Tail122_102Y10_68
import Tail122_102Y11_4
import Tail122_102Y11_20
import Tail122_102Y11_36
import Tail122_102Y11_52
import Tail122_102Y11_68
import Tail122_102Y12_4
import Tail122_102Y12_20
import Tail122_102Y12_36
import Tail122_102Y12_52
import Tail122_102Y12_68
import Tail122_102Y13_4
import Tail122_102Y13_20
import Tail122_102Y13_36
import Tail122_102Y13_52
import Tail122_102Y13_68
import Tail122_102Y14_4
import Tail122_102Y14_20
import Tail122_102Y14_36
import Tail122_102Y14_52
import Tail122_102Y14_68
import Tail122_102Y15_4
import Tail122_102Y15_20
import Tail122_102Y15_36
import Tail122_102Y15_52
import Tail122_102Y15_68
import Tail122_102Y16_4
import Tail122_102Y16_20
import Tail122_102Y16_36
import Tail122_102Y16_52
import Tail122_102Y16_68
import Tail122_102Y17_4
import Tail122_102Y17_20
import Tail122_102Y17_36
import Tail122_102Y17_52
import Tail122_102Y17_68
import Tail122_102Join

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem stripes : ∀ m ∈ table, Stripe fmt recd exceptY m.2 :=
  join_rows
    ⟨p0,row0,(Range.join (Range.join col0_4 col0_20) (Range.join col0_36 (Range.join col0_52 col0_68)))⟩
    ⟨p1,row1,(Range.join (Range.join col1_4 col1_20) (Range.join col1_36 (Range.join col1_52 col1_68)))⟩
    ⟨p2,row2,(Range.join (Range.join col2_4 col2_20) (Range.join col2_36 (Range.join col2_52 col2_68)))⟩
    ⟨p3,row3,(Range.join (Range.join col3_4 col3_20) (Range.join col3_36 (Range.join col3_52 col3_68)))⟩
    ⟨p4,row4,(Range.join (Range.join col4_4 col4_20) (Range.join col4_36 (Range.join col4_52 col4_68)))⟩
    ⟨p5,row5,(Range.join (Range.join col5_4 col5_20) (Range.join col5_36 (Range.join col5_52 col5_68)))⟩
    ⟨p6,row6,(Range.join (Range.join col6_4 col6_20) (Range.join col6_36 (Range.join col6_52 col6_68)))⟩
    ⟨p7,row7,(Range.join (Range.join col7_4 col7_20) (Range.join col7_36 (Range.join col7_52 col7_68)))⟩
    ⟨p8,row8,(Range.join (Range.join col8_4 col8_20) (Range.join col8_36 (Range.join col8_52 col8_68)))⟩
    ⟨p9,row9,(Range.join (Range.join col9_4 col9_20) (Range.join col9_36 (Range.join col9_52 col9_68)))⟩
    ⟨p10,row10,(Range.join (Range.join col10_4 col10_20) (Range.join col10_36 (Range.join col10_52 col10_68)))⟩
    ⟨p11,row11,(Range.join (Range.join col11_4 col11_20) (Range.join col11_36 (Range.join col11_52 col11_68)))⟩
    ⟨p12,row12,(Range.join (Range.join col12_4 col12_20) (Range.join col12_36 (Range.join col12_52 col12_68)))⟩
    ⟨p13,row13,(Range.join (Range.join col13_4 col13_20) (Range.join col13_36 (Range.join col13_52 col13_68)))⟩
    ⟨p14,row14,(Range.join (Range.join col14_4 col14_20) (Range.join col14_36 (Range.join col14_52 col14_68)))⟩
    ⟨p15,row15,(Range.join (Range.join col15_4 col15_20) (Range.join col15_36 (Range.join col15_52 col15_68)))⟩
    ⟨p16,row16,(Range.join (Range.join col16_4 col16_20) (Range.join col16_36 (Range.join col16_52 col16_68)))⟩
    ⟨p17,row17,(Range.join (Range.join col17_4 col17_20) (Range.join col17_36 (Range.join col17_52 col17_68)))⟩

theorem complete : Closed .c102 .r122 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_chart rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join (Range.join done4 done5) (Range.join done6 done7)) (Range.join (Range.join done8 done9) (Range.join done10 (Range.join done11 done12)))) (Range.join (Range.join (Range.join done13 done14) (Range.join done15 (Range.join done16 done17))) (Range.join (Range.join done18 done19) (Range.join done20 (Range.join done21 done22))))) (Range.join (Range.join (Range.join (Range.join done23 done24) (Range.join done25 (Range.join done26 done27))) (Range.join (Range.join done28 done29) (Range.join done30 (Range.join done31 done32)))) (Range.join (Range.join (Range.join done33 done34) (Range.join done35 (Range.join done36 done37))) (Range.join (Range.join done38 done39) (Range.join done40 (Range.join done41 done42)))))) (Range.join (Range.join (Range.join (Range.join (Range.join done43 done44) (Range.join done45 (Range.join done46 done47))) (Range.join (Range.join done48 done49) (Range.join done50 (Range.join done51 done52)))) (Range.join (Range.join (Range.join done53 done54) (Range.join done55 (Range.join done56 done57))) (Range.join (Range.join done58 done59) (Range.join done60 (Range.join done61 done62))))) (Range.join (Range.join (Range.join (Range.join done63 done64) (Range.join done65 (Range.join done66 done67))) (Range.join (Range.join done68 done69) (Range.join done70 (Range.join done71 done72)))) (Range.join (Range.join (Range.join done73 done74) (Range.join done75 (Range.join done76 done77))) (Range.join (Range.join done78 done79) (Range.join done80 (Range.join done81 done82)))))))
    (regular_nonneg (q:=.c102) (k:=.r122) row_eq hw.2 grid_ok moves_ok stripes)

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
