module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M024
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21
public import FormalChemResearch.PerdewSunFx.Blocks.R22
public import FormalChemResearch.PerdewSunFx.Blocks.R23

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_19_24 : under 2417851639320310741963888 dataR19 dataM024 = true := by decide +kernel
theorem s_20_24 : under 2417851639377632941949620 dataR20 dataM024 = true := by decide +kernel
theorem s_21_24 : under 2417851639499622773206981 dataR21 dataM024 = true := by decide +kernel
theorem s_22_24 : under 2417851639840882144767288 dataR22 dataM024 = true := by decide +kernel
theorem s_23_24 : under 2417851641719763743487295 dataR23 dataM024 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
