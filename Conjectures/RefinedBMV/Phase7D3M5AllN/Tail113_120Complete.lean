import Tail113_120Facts
import TailBatch
import Tail113_120E4
import Tail113_120E5
import Tail113_120E6
import Tail113_120E7
import Tail113_120E8
import Tail113_120E9
import Tail113_120E10
import Tail113_120E11
import Tail113_120E12
import Tail113_120E13
import Tail113_120E14
import Tail113_120E15
import Tail113_120E16
import Tail113_120E17
import Tail113_120E18
import Tail113_120E19
import Tail113_120E20
import Tail113_120E21
import Tail113_120E22
import Tail113_120E23
import Tail113_120E24
import Tail113_120E25
import Tail113_120E26
import Tail113_120E27
import Tail113_120E28
import Tail113_120E29
import Tail113_120E30
import Tail113_120E31
import Tail113_120E32
import Tail113_120E33
import Tail113_120E34
import Tail113_120E35
import Tail113_120E36
import Tail113_120E37
import Tail113_120E38
import Tail113_120E39
import Tail113_120E40
import Tail113_120E41
import Tail113_120E42
import Tail113_120E43
import Tail113_120E44
import Tail113_120E45
import Tail113_120E46
import Tail113_120E47
import Tail113_120E48
import Tail113_120E49
import Tail113_120E50
import Tail113_120E51
import Tail113_120E52
import Tail113_120E53
import Tail113_120E54
import Tail113_120E55
import Tail113_120E56
import Tail113_120E57
import Tail113_120E58
import Tail113_120E59
import Tail113_120E60
import Tail113_120E61
import Tail113_120E62
import Tail113_120E63
import Tail113_120E64
import Tail113_120E65
import Tail113_120E66
import Tail113_120E67
import Tail113_120E68
import Tail113_120E69
import Tail113_120E70
import Tail113_120E71
import Tail113_120E72
import Tail113_120E73
import Tail113_120E74
import Tail113_120E75
import Tail113_120E76
import Tail113_120E77
import Tail113_120E78
import Tail113_120E79
import Tail113_120E80
import Tail113_120E81
import Tail113_120E82
import Tail113_120Y0_4
import Tail113_120Y0_34
import Tail113_120Y0_64
import Tail113_120Y1_4
import Tail113_120Y1_34
import Tail113_120Y1_64
import Tail113_120Y2_4
import Tail113_120Y2_34
import Tail113_120Y2_64
import Tail113_120Y3_4
import Tail113_120Y3_34
import Tail113_120Y3_64
import Tail113_120Y4_4
import Tail113_120Y4_34
import Tail113_120Y4_64
import Tail113_120Y5_4
import Tail113_120Y5_34
import Tail113_120Y5_64
import Tail113_120Y6_4
import Tail113_120Y6_34
import Tail113_120Y6_64
import Tail113_120Y7_4
import Tail113_120Y7_34
import Tail113_120Y7_64
import Tail113_120Y8_4
import Tail113_120Y8_34
import Tail113_120Y8_64
import Tail113_120Y9_4
import Tail113_120Y9_34
import Tail113_120Y9_64
import Tail113_120Y10_4
import Tail113_120Y10_34
import Tail113_120Y10_64
import Tail113_120Y11_4
import Tail113_120Y11_34
import Tail113_120Y11_64
import Tail113_120Y12_4
import Tail113_120Y12_34
import Tail113_120Y12_64
import Tail113_120Y13_4
import Tail113_120Y13_34
import Tail113_120Y13_64
import Tail113_120Y14_4
import Tail113_120Y14_34
import Tail113_120Y14_64
import Tail113_120Y15_4
import Tail113_120Y15_34
import Tail113_120Y15_64
import Tail113_120Y16_4
import Tail113_120Y16_34
import Tail113_120Y16_64
import Tail113_120Y17_4
import Tail113_120Y17_34
import Tail113_120Y17_64
import Tail113_120Y18_4
import Tail113_120Y18_34
import Tail113_120Y18_64
import Tail113_120Y19_4
import Tail113_120Y19_34
import Tail113_120Y19_64
import Tail113_120Join

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem stripes : ∀ m ∈ table, Stripe fmt recd exceptY m.2 :=
  join_rows
    ⟨p0,row0,(Range.join col0_4 (Range.join col0_34 col0_64))⟩
    ⟨p1,row1,(Range.join col1_4 (Range.join col1_34 col1_64))⟩
    ⟨p2,row2,(Range.join col2_4 (Range.join col2_34 col2_64))⟩
    ⟨p3,row3,(Range.join col3_4 (Range.join col3_34 col3_64))⟩
    ⟨p4,row4,(Range.join col4_4 (Range.join col4_34 col4_64))⟩
    ⟨p5,row5,(Range.join col5_4 (Range.join col5_34 col5_64))⟩
    ⟨p6,row6,(Range.join col6_4 (Range.join col6_34 col6_64))⟩
    ⟨p7,row7,(Range.join col7_4 (Range.join col7_34 col7_64))⟩
    ⟨p8,row8,(Range.join col8_4 (Range.join col8_34 col8_64))⟩
    ⟨p9,row9,(Range.join col9_4 (Range.join col9_34 col9_64))⟩
    ⟨p10,row10,(Range.join col10_4 (Range.join col10_34 col10_64))⟩
    ⟨p11,row11,(Range.join col11_4 (Range.join col11_34 col11_64))⟩
    ⟨p12,row12,(Range.join col12_4 (Range.join col12_34 col12_64))⟩
    ⟨p13,row13,(Range.join col13_4 (Range.join col13_34 col13_64))⟩
    ⟨p14,row14,(Range.join col14_4 (Range.join col14_34 col14_64))⟩
    ⟨p15,row15,(Range.join col15_4 (Range.join col15_34 col15_64))⟩
    ⟨p16,row16,(Range.join col16_4 (Range.join col16_34 col16_64))⟩
    ⟨p17,row17,(Range.join col17_4 (Range.join col17_34 col17_64))⟩
    ⟨p18,row18,(Range.join col18_4 (Range.join col18_34 col18_64))⟩
    ⟨p19,row19,(Range.join col19_4 (Range.join col19_34 col19_64))⟩

theorem complete : Closed .c120 .r113 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_chart rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join (Range.join done4 done5) (Range.join done6 done7)) (Range.join (Range.join done8 done9) (Range.join done10 (Range.join done11 done12)))) (Range.join (Range.join (Range.join done13 done14) (Range.join done15 (Range.join done16 done17))) (Range.join (Range.join done18 done19) (Range.join done20 (Range.join done21 done22))))) (Range.join (Range.join (Range.join (Range.join done23 done24) (Range.join done25 (Range.join done26 done27))) (Range.join (Range.join done28 done29) (Range.join done30 (Range.join done31 done32)))) (Range.join (Range.join (Range.join done33 done34) (Range.join done35 (Range.join done36 done37))) (Range.join (Range.join done38 done39) (Range.join done40 (Range.join done41 done42)))))) (Range.join (Range.join (Range.join (Range.join (Range.join done43 done44) (Range.join done45 (Range.join done46 done47))) (Range.join (Range.join done48 done49) (Range.join done50 (Range.join done51 done52)))) (Range.join (Range.join (Range.join done53 done54) (Range.join done55 (Range.join done56 done57))) (Range.join (Range.join done58 done59) (Range.join done60 (Range.join done61 done62))))) (Range.join (Range.join (Range.join (Range.join done63 done64) (Range.join done65 (Range.join done66 done67))) (Range.join (Range.join done68 done69) (Range.join done70 (Range.join done71 done72)))) (Range.join (Range.join (Range.join done73 done74) (Range.join done75 (Range.join done76 done77))) (Range.join (Range.join done78 done79) (Range.join done80 (Range.join done81 done82)))))))
    (regular_nonneg (q:=.c120) (k:=.r113) row_eq hw.2 grid_ok moves_ok stripes)

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
