module

public import FormalChemResearch.PerdewSunFx.NaturalDot
public import FormalChemResearch.PerdewSunFx.Blocks.M112
public import FormalChemResearch.PerdewSunFx.Blocks.R00
public import FormalChemResearch.PerdewSunFx.Blocks.R01
public import FormalChemResearch.PerdewSunFx.Blocks.R02
public import FormalChemResearch.PerdewSunFx.Blocks.R03
public import FormalChemResearch.PerdewSunFx.Blocks.R04
public import FormalChemResearch.PerdewSunFx.Blocks.R05

public section
namespace FormalChemResearch.PerdewSunFx.D128.Blocks
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false

theorem s_0_37 : under 2417851639237731489480187 dataR00 dataM112 = true := by decide +kernel
theorem s_1_37 : under 2417851639237842299766192 dataR01 dataM112 = true := by decide +kernel
theorem s_2_37 : under 2417851639238178317204864 dataR02 dataM112 = true := by decide +kernel
theorem s_3_37 : under 2417851639238751184641000 dataR03 dataM112 = true := by decide +kernel
theorem s_4_37 : under 2417851639239581691363781 dataR04 dataM112 = true := by decide +kernel
theorem s_5_37 : under 2417851639240700173253671 dataR05 dataM112 = true := by decide +kernel

end FormalChemResearch.PerdewSunFx.D128.Blocks
