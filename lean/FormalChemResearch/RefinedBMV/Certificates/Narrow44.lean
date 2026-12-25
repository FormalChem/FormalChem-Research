module

public import FormalChemResearch.RefinedBMV.Certificates.Narrow

public import FormalChemResearch.RefinedBMV.Certificates.Batch

public section
namespace FormalChemResearch.RefinedBMV.Radix
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

theorem batch44 : batch 44 = true := by decide +kernel
theorem intervalBatch45 : intervalBatch 45 = true := by decide +kernel
theorem batch46 : batch 46 = true := by decide +kernel
theorem batch47 : batch 47 = true := by decide +kernel
theorem batch48 : batch 48 = true := by decide +kernel
theorem batch49 : batch 49 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
