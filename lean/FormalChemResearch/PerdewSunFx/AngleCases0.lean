module

public import FormalChemResearch.PerdewSunFx.AngleTable

public section
namespace FormalChemResearch.PerdewSunFx.D128.Axis
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem angle_0 : angleOK (0,35769024512) = true := by decide +kernel
theorem angle_5 : angleOK (180388626432,217298501632) = true := by decide +kernel
theorem angle_10 : angleOK (370776473600,411041792000) = true := by decide +kernel
theorem angle_15 : angleOK (583511572480,630152232960) = true := by decide +kernel
theorem angle_20 : angleOK (836914642944,894896701440) = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Axis
