module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M100
public import FormalChemResearch.PerdewSunFx.Blocks.R12
public import FormalChemResearch.PerdewSunFx.Blocks.R13
public import FormalChemResearch.PerdewSunFx.Blocks.R14
public import FormalChemResearch.PerdewSunFx.Blocks.R15
public import FormalChemResearch.PerdewSunFx.Blocks.R16
public import FormalChemResearch.PerdewSunFx.Blocks.R17

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_12_25 : under 2417851639926628449995155 dataR12 dataM100 = true := by decide +kernel
theorem s_13_25 : under 2417851640032435682476888 dataR13 dataM100 = true := by decide +kernel
theorem s_14_25 : under 2417851640172370122682773 dataR14 dataM100 = true := by decide +kernel
theorem s_15_25 : under 2417851640361995634746333 dataR15 dataM100 = true := by decide +kernel
theorem s_16_25 : under 2417851640626856282490054 dataR16 dataM100 = true := by decide +kernel
theorem s_17_25 : under 2417851641012959136879856 dataR17 dataM100 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
