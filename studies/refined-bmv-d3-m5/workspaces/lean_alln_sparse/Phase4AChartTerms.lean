import Phase4AOriginalTerms
namespace RefinedBMV.AllNCubic.Interior
def phase4aZeroSector (chart : Bool) : List (Phase4AGroup × Phase4AAtom) :=
  phase4aGroups.flatMap fun g => (if chart then g.chart else g.raw).map fun a => (g,a)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem phase4aZeroSize_false : (phase4aZeroSector false).length = 10459 := by decide +kernel
theorem phase4aZeroSize_true : (phase4aZeroSector true).length = 7474 := by decide +kernel
end RefinedBMV.AllNCubic.Interior
