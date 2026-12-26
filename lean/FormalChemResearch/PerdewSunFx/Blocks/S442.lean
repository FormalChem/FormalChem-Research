module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M119
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_22_44 : under 2417851640045948026670802 dataR22 dataM119 = true := by decide +kernel
theorem s_23_44 : under 2417851642537170257897928 dataR23 dataM119 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
