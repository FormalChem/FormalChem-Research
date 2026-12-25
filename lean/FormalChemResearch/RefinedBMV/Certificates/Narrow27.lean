module

public import FormalChemResearch.RefinedBMV.Certificates.Narrow

public import FormalChemResearch.RefinedBMV.Certificates.Batch

public section
namespace FormalChemResearch.RefinedBMV.Radix
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

theorem batch26 : batch 26 = true := by decide +kernel
theorem batch27 : batch 27 = true := by decide +kernel
theorem batch28 : batch 28 = true := by decide +kernel
theorem batch29 : batch 29 = true := by decide +kernel
theorem intervalBatch30 : intervalBatch 30 = true := by decide +kernel
theorem batch31 : batch 31 = true := by decide +kernel
theorem batch32 : batch 32 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
