module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M111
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

theorem s_18_36 : under 2417851639400976158384729 dataR18 dataM111 = true := by decide +kernel
theorem s_19_36 : under 2417851639478206228905803 dataR19 dataM111 = true := by decide +kernel
theorem s_20_36 : under 2417851639618836006649012 dataR20 dataM111 = true := by decide +kernel
theorem s_21_36 : under 2417851639918116265622400 dataR21 dataM111 = true := by decide +kernel
theorem s_22_36 : under 2417851640755335171862195 dataR22 dataM111 = true := by decide +kernel
theorem s_23_36 : under 2417851645364835534715828 dataR23 dataM111 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
