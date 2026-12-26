module

public import FormalChemResearch.RefinedBMV.Certificates.Batch

public section
namespace FormalChemResearch.RefinedBMV.Radix
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

theorem batch11 : batch 11 = true := by decide +kernel
theorem batch12 : batch 12 = true := by decide +kernel
theorem batch13 : batch 13 = true := by decide +kernel
theorem batch14 : batch 14 = true := by decide +kernel
theorem batch15 : batch 15 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
