module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M107
public import FormalChemResearch.PerdewSunFx.Blocks.R18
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

theorem s_18_32 : under 2417851639504180919537975 dataR18 dataM107 = true := by decide +kernel
theorem s_19_32 : under 2417851639623513949183100 dataR19 dataM107 = true := by decide +kernel
theorem s_20_32 : under 2417851639840809846016945 dataR20 dataM107 = true := by decide +kernel
theorem s_21_32 : under 2417851640303246559790589 dataR21 dataM107 = true := by decide +kernel
theorem s_22_32 : under 2417851641596886043526539 dataR22 dataM107 = true := by decide +kernel
theorem s_23_32 : under 2417851648719314389613996 dataR23 dataM107 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
