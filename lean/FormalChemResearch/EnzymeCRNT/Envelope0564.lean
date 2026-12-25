module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem env1000110100 : envelope.high.low.low.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
