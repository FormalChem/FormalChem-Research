module

public import FormalChemResearch.RefinedBMV.Certificates.Batch

public section
namespace FormalChemResearch.RefinedBMV.Radix
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

theorem batch16 : batch 16 = true := by decide +kernel
theorem batch17 : batch 17 = true := by decide +kernel
theorem batch18 : batch 18 = true := by decide +kernel
theorem batch19 : batch 19 = true := by decide +kernel
theorem batch20 : batch 20 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
