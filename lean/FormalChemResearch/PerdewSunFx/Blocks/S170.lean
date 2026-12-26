module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M017
public import FormalChemResearch.PerdewSunFx.Blocks.R16
public import FormalChemResearch.PerdewSunFx.Blocks.R17
public import FormalChemResearch.PerdewSunFx.Blocks.R18
public import FormalChemResearch.PerdewSunFx.Blocks.R19
public import FormalChemResearch.PerdewSunFx.Blocks.R20
public import FormalChemResearch.PerdewSunFx.Blocks.R21

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_16_17 : under 2417851639240080608456047 dataR16 dataM017 = true := by decide +kernel
theorem s_17_17 : under 2417851639247832851922325 dataR17 dataM017 = true := by decide +kernel
theorem s_18_17 : under 2417851639259731348889203 dataR18 dataM017 = true := by decide +kernel
theorem s_19_17 : under 2417851639279339809959097 dataR19 dataM017 = true := by decide +kernel
theorem s_20_17 : under 2417851639315045248314138 dataR20 dataM017 = true := by decide +kernel
theorem s_21_17 : under 2417851639391031522410136 dataR21 dataM017 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
