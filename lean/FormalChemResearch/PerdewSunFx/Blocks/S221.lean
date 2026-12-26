module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M022
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_20_22 : under 2417851639357308810138555 dataR20 dataM022 = true := by decide +kernel
theorem s_21_22 : under 2417851639464359884186378 dataR21 dataM022 = true := by decide +kernel
theorem s_22_22 : under 2417851639763828961878145 dataR22 dataM022 = true := by decide +kernel
theorem s_23_22 : under 2417851641412624530152459 dataR23 dataM022 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
