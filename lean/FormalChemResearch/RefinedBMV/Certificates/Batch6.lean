module

public import FormalChemResearch.RefinedBMV.Certificates.Batch

public section
namespace FormalChemResearch.RefinedBMV.Radix
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

theorem batch6 : batch 6 = true := by decide +kernel
theorem batch7 : batch 7 = true := by decide +kernel
theorem batch8 : batch 8 = true := by decide +kernel
theorem batch9 : batch 9 = true := by decide +kernel
theorem batch10 : batch 10 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
