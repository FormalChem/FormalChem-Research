import Phase4AJetBetaBasis0
import Phase4AJetBetaBasis1
import Phase4AJetBetaBasis2
import Phase4AJetBetaBasis3
import Phase4AJetBetaBasis4
import Phase4AJetBetaBasis5
import Phase4AJetBetaBasis6
import Phase4AJetBetaBasis7
import Phase4AJetBetaBasis8
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets.Beta
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def basisBank : TableSlice (fun _ (b : Basis) => b.valid) 0 781 := (TableSlice.join (TableSlice.join (TableSlice.join basisPart0 basisPart1) (TableSlice.join basisPart2 basisPart3)) (TableSlice.join (TableSlice.join basisPart4 basisPart5) (TableSlice.join basisPart6 (TableSlice.join basisPart7 basisPart8))))
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets.Beta
