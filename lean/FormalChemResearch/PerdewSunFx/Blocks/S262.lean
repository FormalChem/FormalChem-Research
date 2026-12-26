module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M101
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

theorem s_12_26 : under 2417851639568812272807664 dataR12 dataM101 = true := by decide +kernel
theorem s_13_26 : under 2417851639621666307402569 dataR13 dataM101 = true := by decide +kernel
theorem s_14_26 : under 2417851639691567953728471 dataR14 dataM101 = true := by decide +kernel
theorem s_15_26 : under 2417851639786291850569968 dataR15 dataM101 = true := by decide +kernel
theorem s_16_26 : under 2417851639918598059799024 dataR16 dataM101 = true := by decide +kernel
theorem s_17_26 : under 2417851640111468557821297 dataR17 dataM101 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
