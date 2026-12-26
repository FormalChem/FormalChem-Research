module

public import FormalChemResearch.RefinedBMV.Certificates.Narrow27
public import FormalChemResearch.RefinedBMV.Certificates.Narrow33
public import FormalChemResearch.RefinedBMV.Certificates.Narrow44

public section
namespace FormalChemResearch.RefinedBMV.Radix
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

theorem batch39 : batch 39 = true := by decide +kernel
theorem intervalBatch40 : intervalBatch 40 = true := by decide +kernel

end FormalChemResearch.RefinedBMV.Radix
