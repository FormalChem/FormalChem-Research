module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10010101100 : envelope.high.low.low.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10010101101 : envelope.high.low.low.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1001010110 : envelope.high.low.low.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.high.high.low env10010101100 env10010101101
private theorem env10010101110 : envelope.high.low.low.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10010101111 : envelope.high.low.low.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1001010111 : envelope.high.low.low.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.high.high.high env10010101110 env10010101111
theorem env100101011 : envelope.high.low.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.high.high env1001010110 env1001010111
