module

public import FormalChemResearch.RefinedBMV.Certificates.Batch

public section
namespace FormalChemResearch.RefinedBMV.Radix
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

theorem batch21 : batch 21 = true := by decide +kernel
theorem batch22 : batch 22 = true := by decide +kernel
theorem batch23 : batch 23 = true := by decide +kernel
theorem batch24 : batch 24 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
