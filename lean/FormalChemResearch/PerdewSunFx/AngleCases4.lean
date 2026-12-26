module

public import FormalChemResearch.PerdewSunFx.AngleTable

public section
namespace FormalChemResearch.PerdewSunFx.D128.Axis
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem angle_4 : angleOK (143814295552,180388626432) = true := by decide +kernel
theorem angle_9 : angleOK (331383570432,370776473600) = true := by decide +kernel
theorem angle_14 : angleOK (538414415872,583511572480) = true := by decide +kernel
theorem angle_19 : angleOK (781751156736,836914642944) = true := by decide +kernel
theorem angle_24 : angleOK (1089445298176,1099511627776) = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Axis
