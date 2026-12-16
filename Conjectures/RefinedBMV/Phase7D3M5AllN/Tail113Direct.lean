import Tail113Join
import Tail113Y0_0
import Tail113Y0_1
import Tail113Y0_2
import Tail113Y0_3
import Tail113Y1_0
import Tail113Y1_1
import Tail113Y1_2
import Tail113Y1_3
import Tail113Y2_0
import Tail113Y2_1
import Tail113Y2_2
import Tail113Y2_3
import Tail113Y3_0
import Tail113Y3_1
import Tail113Y3_2
import Tail113Y3_3
import Tail113Y4_0
import Tail113Y4_1
import Tail113Y4_2
import Tail113Y4_3
import Tail113Y5_0
import Tail113Y5_1
import Tail113Y5_2
import Tail113Y5_3
import Tail113Y6_0
import Tail113Y6_1
import Tail113Y6_2
import Tail113Y6_3
import Tail113Y7_0
import Tail113Y7_1
import Tail113Y7_2
import Tail113Y7_3
import Tail113Y8_0
import Tail113Y8_1
import Tail113Y8_2
import Tail113Y8_3
import Tail113Y9_0
import Tail113Y9_1
import Tail113Y9_2
import Tail113Y9_3
import Tail113Y10_0
import Tail113Y10_1
import Tail113Y10_2
import Tail113Y10_3
import Tail113Y11_0
import Tail113Y11_1
import Tail113Y11_2
import Tail113Y11_3
import Tail113Y12_0
import Tail113Y12_1
import Tail113Y12_2
import Tail113Y12_3
import Tail113Y13_0
import Tail113Y13_1
import Tail113Y13_2
import Tail113Y13_3
import Tail113Y14_0
import Tail113Y14_1
import Tail113Y14_2
import Tail113Y14_3
import Tail113Y15_0
import Tail113Y15_1
import Tail113Y15_2
import Tail113Y15_3
import Tail113Y16_0
import Tail113Y16_1
import Tail113Y16_2
import Tail113Y16_3
import Tail113Y17_0
import Tail113Y17_1
import Tail113Y17_2
import Tail113Y17_3
import Tail113Y18_0
import Tail113Y18_1
import Tail113Y18_2
import Tail113Y18_3
import Tail113Y19_0
import Tail113Y19_1
import Tail113Y19_2
import Tail113Y19_3

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem stripes : ∀ m ∈ table, Stripe fmt recd exceptY m.2 :=
  from_twenty
     ⟨p0,row0,Range.join (Range.join col0_0 col0_1) (Range.join col0_2 col0_3)⟩
     ⟨p1,row1,Range.join (Range.join col1_0 col1_1) (Range.join col1_2 col1_3)⟩
     ⟨p2,row2,Range.join (Range.join col2_0 col2_1) (Range.join col2_2 col2_3)⟩
     ⟨p3,row3,Range.join (Range.join col3_0 col3_1) (Range.join col3_2 col3_3)⟩
     ⟨p4,row4,Range.join (Range.join col4_0 col4_1) (Range.join col4_2 col4_3)⟩
     ⟨p5,row5,Range.join (Range.join col5_0 col5_1) (Range.join col5_2 col5_3)⟩
     ⟨p6,row6,Range.join (Range.join col6_0 col6_1) (Range.join col6_2 col6_3)⟩
     ⟨p7,row7,Range.join (Range.join col7_0 col7_1) (Range.join col7_2 col7_3)⟩
     ⟨p8,row8,Range.join (Range.join col8_0 col8_1) (Range.join col8_2 col8_3)⟩
     ⟨p9,row9,Range.join (Range.join col9_0 col9_1) (Range.join col9_2 col9_3)⟩
     ⟨p10,row10,Range.join (Range.join col10_0 col10_1) (Range.join col10_2 col10_3)⟩
     ⟨p11,row11,Range.join (Range.join col11_0 col11_1) (Range.join col11_2 col11_3)⟩
     ⟨p12,row12,Range.join (Range.join col12_0 col12_1) (Range.join col12_2 col12_3)⟩
     ⟨p13,row13,Range.join (Range.join col13_0 col13_1) (Range.join col13_2 col13_3)⟩
     ⟨p14,row14,Range.join (Range.join col14_0 col14_1) (Range.join col14_2 col14_3)⟩
     ⟨p15,row15,Range.join (Range.join col15_0 col15_1) (Range.join col15_2 col15_3)⟩
     ⟨p16,row16,Range.join (Range.join col16_0 col16_1) (Range.join col16_2 col16_3)⟩
     ⟨p17,row17,Range.join (Range.join col17_0 col17_1) (Range.join col17_2 col17_3)⟩
     ⟨p18,row18,Range.join (Range.join col18_0 col18_1) (Range.join col18_2 col18_3)⟩
     ⟨p19,row19,Range.join (Range.join col19_0 col19_1) (Range.join col19_2 col19_3)⟩

theorem residual_nonneg {i j : ℕ} (hi : i < recd.xs.length) (hj : j < recd.ys.length)
    (hl : 4 ≤ i) (hn : ¬flagged exceptY i j)
    {M a b c : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ residual (recd.xs.map (rateValue M)) (recd.ys.map (rateValue M))
      (atomList (source .c102 .r113 (51+M) a b c)) recd.moves M a b c i j :=
  direct_of_stripes stripes hi hj hl hn hM ha hb hc

#print axioms residual_nonneg

end RefinedBMV.Phase7H.Newton.Sweep.R113
