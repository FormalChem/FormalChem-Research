module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M011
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

theorem s_18_11 : under 2417851639240780014368419 dataR18 dataM011 = true := by decide +kernel
theorem s_19_11 : under 2417851639252657172601518 dataR19 dataM011 = true := by decide +kernel
theorem s_20_11 : under 2417851639274284527222229 dataR20 dataM011 = true := by decide +kernel
theorem s_21_11 : under 2417851639320310627779783 dataR21 dataM011 = true := by decide +kernel
theorem s_22_11 : under 2417851639449065934593069 dataR22 dataM011 = true := by decide +kernel
theorem s_23_11 : under 2417851640157957753747931 dataR23 dataM011 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
