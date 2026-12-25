module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10011010100 : envelope.high.low.low.high.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10011010101 : envelope.high.low.low.high.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1001101010 : envelope.high.low.low.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.low.high.low env10011010100 env10011010101
private theorem env10011010110 : envelope.high.low.low.high.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10011010111 : envelope.high.low.low.high.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1001101011 : envelope.high.low.low.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.low.high.high env10011010110 env10011010111
theorem env100110101 : envelope.high.low.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.low.high env1001101010 env1001101011
