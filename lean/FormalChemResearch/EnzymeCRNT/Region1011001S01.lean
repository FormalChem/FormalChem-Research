module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10110010100 : envelope.high.low.high.high.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10110010101 : envelope.high.low.high.high.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1011001010 : envelope.high.low.high.high.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.low.high.low env10110010100 env10110010101
private theorem env10110010110 : envelope.high.low.high.high.low.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10110010111 : envelope.high.low.high.high.low.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1011001011 : envelope.high.low.high.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.low.high.high env10110010110 env10110010111
theorem env101100101 : envelope.high.low.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.low.high env1011001010 env1011001011
