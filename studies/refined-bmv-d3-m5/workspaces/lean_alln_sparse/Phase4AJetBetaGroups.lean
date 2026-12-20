import Phase4AJetBetaGroup0
import Phase4AJetBetaGroup1
import Phase4AJetBetaGroup2
import Phase4AJetBetaGroup3
import Phase4AJetBetaGroup4
import Phase4AJetBetaGroup5
import Phase4AJetBetaGroup6
import Phase4AJetBetaGroup7
import Phase4AJetBetaGroup8
import Phase4AJetBetaGroup9
import Phase4AJetBetaGroup10
import Phase4AJetBetaGroup11
import Phase4AJetBetaGroup12
import Phase4AJetBetaGroup13
import Phase4AJetBetaGroup14
import Phase4AJetBetaGroup15
import Phase4AJetBetaGroup16
import Phase4AJetBetaGroup17
import Phase4AJetBetaGroup18
import Phase4AJetBetaGroup19
import Phase4AJetBetaGroup20
import Phase4AJetBetaGroup21
import Phase4AJetBetaGroup22
import Phase4AJetBetaGroup23
import Phase4AJetBetaGroup24
import Phase4AJetBetaGroup25
import Phase4AJetBetaGroup26
import Phase4ABetaTargetLayout
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets.Beta
set_option maxRecDepth 30000
set_option maxHeartbeats 0
open RefinedBMV.AllNCubic.Interior.Phase4AStrip.Beta
def matrixGroups := matrixPart0 ++ (matrixPart1 ++ (matrixPart2 ++ (matrixPart3 ++ (matrixPart4 ++ (matrixPart5 ++ (matrixPart6 ++ (matrixPart7 ++ (matrixPart8 ++ (matrixPart9 ++ (matrixPart10 ++ (matrixPart11 ++ (matrixPart12 ++ (matrixPart13 ++ (matrixPart14 ++ (matrixPart15 ++ (matrixPart16 ++ (matrixPart17 ++ (matrixPart18 ++ (matrixPart19 ++ (matrixPart20 ++ (matrixPart21 ++ (matrixPart22 ++ (matrixPart23 ++ (matrixPart24 ++ (matrixPart25 ++ (matrixPart26))))))))))))))))))))))))))
theorem groups_linked : List.Forall₂ (fun g t => g.check t false 20 781 basisBank.get=true) matrixGroups targets := (paired_append matrixPart0_linked (paired_append matrixPart1_linked (paired_append matrixPart2_linked (paired_append matrixPart3_linked (paired_append matrixPart4_linked (paired_append matrixPart5_linked (paired_append matrixPart6_linked (paired_append matrixPart7_linked (paired_append matrixPart8_linked (paired_append matrixPart9_linked (paired_append matrixPart10_linked (paired_append matrixPart11_linked (paired_append matrixPart12_linked (paired_append matrixPart13_linked (paired_append matrixPart14_linked (paired_append matrixPart15_linked (paired_append matrixPart16_linked (paired_append matrixPart17_linked (paired_append matrixPart18_linked (paired_append matrixPart19_linked (paired_append matrixPart20_linked (paired_append matrixPart21_linked (paired_append matrixPart22_linked (paired_append matrixPart23_linked (paired_append matrixPart24_linked (paired_append matrixPart25_linked matrixPart26_linked))))))))))))))))))))))))))
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets.Beta
