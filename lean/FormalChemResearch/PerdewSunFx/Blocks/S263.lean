module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M101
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

theorem s_18_26 : under 2417851640407494997870688 dataR18 dataM101 = true := by decide +kernel
theorem s_19_26 : under 2417851640895340054395557 dataR19 dataM101 = true := by decide +kernel
theorem s_20_26 : under 2417851641783666860383589 dataR20 dataM101 = true := by decide +kernel
theorem s_21_26 : under 2417851643674153219784375 dataR21 dataM101 = true := by decide +kernel
theorem s_22_26 : under 2417851648962677519743338 dataR22 dataM101 = true := by decide +kernel
theorem s_23_26 : under 2417851678079858818368912 dataR23 dataM101 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
