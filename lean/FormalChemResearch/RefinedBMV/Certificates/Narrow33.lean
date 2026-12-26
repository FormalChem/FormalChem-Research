module

public import FormalChemResearch.RefinedBMV.Certificates.Narrow

public import FormalChemResearch.RefinedBMV.Certificates.Batch

public section
namespace FormalChemResearch.RefinedBMV.Radix
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

theorem batch33 : batch 33 = true := by decide +kernel
theorem batch34 : batch 34 = true := by decide +kernel
theorem intervalBatch35 : intervalBatch 35 = true := by decide +kernel
theorem batch36 : batch 36 = true := by decide +kernel
theorem batch37 : batch 37 = true := by decide +kernel
theorem batch38 : batch 38 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
