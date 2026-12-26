module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M018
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

theorem s_16_18 : under 2417851639242193708011666 dataR16 dataM018 = true := by decide +kernel
theorem s_17_18 : under 2417851639250522463254709 dataR17 dataM018 = true := by decide +kernel
theorem s_18_18 : under 2417851639263305816799820 dataR18 dataM018 = true := by decide +kernel
theorem s_19_18 : under 2417851639284372502031558 dataR19 dataM018 = true := by decide +kernel
theorem s_20_18 : under 2417851639322733249884520 dataR20 dataM018 = true := by decide +kernel
theorem s_21_18 : under 2417851639404370401959176 dataR21 dataM018 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
