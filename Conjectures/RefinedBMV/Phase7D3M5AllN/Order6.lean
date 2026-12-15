import Grid113_0
import Grid113_021
import Grid113_1
import Grid113_102
import Grid113_120
import Grid113_201
import Grid113_210
import Grid122_0
import Grid122_021
import Grid122_1
import Grid122_102
import Grid122_120
import Grid122_201
import Grid122_210
import Grid131_0
import Grid131_021
import Grid131_1
import Grid131_102
import Grid131_120
import Grid131_201
import Grid131_210
import Grid212_0
import Grid212_021
import Grid212_1
import Grid212_102
import Grid212_120
import Grid212_201
import Grid212_210
import Grid221_0
import Grid221_021
import Grid221_1
import Grid221_102
import Grid221_120
import Grid221_201
import Grid221_210
import Grid311_0
import Grid311_021
import Grid311_1
import Grid311_102
import Grid311_120
import Grid311_201
import Grid311_210
import DirectReduction
import Check6_113_0
import Check6_122_0
import Check6_131_0
import Check6_212_0
import Check6_221_0
import Check6_311_0
import Check6_113_1
import Check6_122_1
import Check6_131_1
import Check6_212_1
import Check6_221_1
import Check6_311_1
import Check6_113_102
import Check6_122_102
import Check6_131_102
import Check6_212_102
import Check6_221_102
import Check6_311_102
import Check6_113_120
import Check6_122_120
import Check6_131_120
import Check6_212_120
import Check6_221_120
import Check6_311_120
import Check6_113_201
import Check6_122_201
import Check6_131_201
import Check6_212_201
import Check6_221_201
import Check6_311_201
import Check6_113_210
import Check6_122_210
import Check6_131_210
import Check6_212_210
import Check6_221_210
import Check6_311_210
import Check6_113_021
import Check6_122_021
import Check6_131_021
import Check6_212_021
import Check6_221_021
import Check6_311_021

namespace RefinedBMV.Phase7H

theorem checkedRows6 : CheckedRows 6 := by
  intro q
  cases q
  · exact ⟨sound113_0 check6_113_0, sound122_0 check6_122_0, sound131_0 check6_131_0, sound212_0 check6_212_0, sound221_0 check6_221_0, sound311_0 check6_311_0⟩
  · exact ⟨sound113_1 check6_113_1, sound122_1 check6_122_1, sound131_1 check6_131_1, sound212_1 check6_212_1, sound221_1 check6_221_1, sound311_1 check6_311_1⟩
  · exact ⟨sound113_102 check6_113_102, sound122_102 check6_122_102, sound131_102 check6_131_102, sound212_102 check6_212_102, sound221_102 check6_221_102, sound311_102 check6_311_102⟩
  · exact ⟨sound113_120 check6_113_120, sound122_120 check6_122_120, sound131_120 check6_131_120, sound212_120 check6_212_120, sound221_120 check6_221_120, sound311_120 check6_311_120⟩
  · exact ⟨sound113_201 check6_113_201, sound122_201 check6_122_201, sound131_201 check6_131_201, sound212_201 check6_212_201, sound221_201 check6_221_201, sound311_201 check6_311_201⟩
  · exact ⟨sound113_210 check6_113_210, sound122_210 check6_122_210, sound131_210 check6_131_210, sound212_210 check6_212_210, sound221_210 check6_221_210, sound311_210 check6_311_210⟩
  · exact ⟨sound113_021 check6_113_021, sound122_021 check6_122_021, sound131_021 check6_131_021, sound212_021 check6_212_021, sound221_021 check6_221_021, sound311_021 check6_311_021⟩

theorem conjectureE_d3_6_5 : RefinedBMV.ConjectureE 3 6 5 :=
  conjectureE_of_checked (by decide) checkedRows6

theorem conjectureL_d3_6_5 : RefinedBMV.ConjectureL 3 6 5 :=
  conjectureE_implies_conjectureL (by decide) conjectureE_d3_6_5

theorem conjectureL_d3_5_6 : RefinedBMV.ConjectureL 3 5 6 :=
  conjectureL_symm conjectureL_d3_6_5

#print axioms conjectureE_d3_6_5
#print axioms conjectureL_d3_6_5
#print axioms conjectureL_d3_5_6

end RefinedBMV.Phase7H
