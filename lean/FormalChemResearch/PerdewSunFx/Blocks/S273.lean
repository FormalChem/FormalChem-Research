module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M102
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

theorem s_18_27 : under 2417851640007642062565889 dataR18 dataM102 = true := by decide +kernel
theorem s_19_27 : under 2417851640332364879354432 dataR19 dataM102 = true := by decide +kernel
theorem s_20_27 : under 2417851640923659141356448 dataR20 dataM102 = true := by decide +kernel
theorem s_21_27 : under 2417851642182017809778555 dataR21 dataM102 = true := by decide +kernel
theorem s_22_27 : under 2417851645702202106756854 dataR22 dataM102 = true := by decide +kernel
theorem s_23_27 : under 2417851665083382671718481 dataR23 dataM102 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
