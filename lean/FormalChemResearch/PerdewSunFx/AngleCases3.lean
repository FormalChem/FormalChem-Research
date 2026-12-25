module

public import FormalChemResearch.PerdewSunFx.AngleTable

public section
namespace FormalChemResearch.PerdewSunFx.D128.Axis
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem angle_3 : angleOK (107575508992,143814295552) = true := by decide +kernel
theorem angle_8 : angleOK (292728864768,331383570432) = true := by decide +kernel
theorem angle_13 : angleOK (494726545408,538414415872) = true := by decide +kernel
theorem angle_18 : angleOK (729070698496,781751156736) = true := by decide +kernel
theorem angle_23 : angleOK (1020725821440,1089445298176) = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Axis
