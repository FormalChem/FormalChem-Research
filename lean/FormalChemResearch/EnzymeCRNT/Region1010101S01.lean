module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10101010100 : envelope.high.low.high.low.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10101010101 : envelope.high.low.high.low.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1010101010 : envelope.high.low.high.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.low.high.low env10101010100 env10101010101
private theorem env10101010110 : envelope.high.low.high.low.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10101010111 : envelope.high.low.high.low.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1010101011 : envelope.high.low.high.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.low.high.high env10101010110 env10101010111
theorem env101010101 : envelope.high.low.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.low.high env1010101010 env1010101011
