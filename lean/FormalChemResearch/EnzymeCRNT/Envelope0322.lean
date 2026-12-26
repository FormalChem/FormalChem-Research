module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem env0101000010 : envelope.low.high.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
