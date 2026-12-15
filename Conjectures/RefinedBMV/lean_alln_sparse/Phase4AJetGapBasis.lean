import Phase4AJetGapBasis0
import Phase4AJetGapBasis1
import Phase4AJetGapBasis2
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets.Gap
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def basisBank : TableSlice (fun _ (b : Basis) => b.valid) 0 218 := (TableSlice.join basisPart0 (TableSlice.join basisPart1 basisPart2))
end RefinedBMV.AllNCubic.Interior.Phase4AStrip.Jets.Gap
