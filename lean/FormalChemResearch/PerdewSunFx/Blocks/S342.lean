module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M109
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

theorem s_12_34 : under 2417851639280638995724716 dataR12 dataM109 = true := by decide +kernel
theorem s_13_34 : under 2417851639290846281681777 dataR13 dataM109 = true := by decide +kernel
theorem s_14_34 : under 2417851639304345839442815 dataR14 dataM109 = true := by decide +kernel
theorem s_15_34 : under 2417851639322639124136006 dataR15 dataM109 = true := by decide +kernel
theorem s_16_34 : under 2417851639348190386624223 dataR16 dataM109 = true := by decide +kernel
theorem s_17_34 : under 2417851639385437956106534 dataR17 dataM109 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
