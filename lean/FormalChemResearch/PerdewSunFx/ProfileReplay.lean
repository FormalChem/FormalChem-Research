module

public import FormalChemResearch.PerdewSunFx.SpanBounds

public section
namespace FormalChemResearch.PerdewSunFx.D128

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem domains_checked : addresses.all profileCheck = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128
