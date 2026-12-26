module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M115
public import FormalChemResearch.PerdewSunFx.Blocks.R02
public import FormalChemResearch.PerdewSunFx.Blocks.R03
public import FormalChemResearch.PerdewSunFx.Blocks.R04
public import FormalChemResearch.PerdewSunFx.Blocks.R05
public import FormalChemResearch.PerdewSunFx.Blocks.R06
public import FormalChemResearch.PerdewSunFx.Blocks.R07

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_2_40 : under 2417851639232480604058606 dataR02 dataM115 = true := by decide +kernel
theorem s_3_40 : under 2417851639232930356852982 dataR03 dataM115 = true := by decide +kernel
theorem s_4_40 : under 2417851639233582379809355 dataR04 dataM115 = true := by decide +kernel
theorem s_5_40 : under 2417851639234460489339948 dataR05 dataM115 = true := by decide +kernel
theorem s_6_40 : under 2417851639235599151185483 dataR06 dataM115 = true := by decide +kernel
theorem s_7_40 : under 2417851639237044459743441 dataR07 dataM115 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
