module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10101011000 : envelope.high.low.high.low.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env10101011001 : envelope.high.low.high.low.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1010101100 : envelope.high.low.high.low.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.high.low.low env10101011000 env10101011001
private theorem env10101011010 : envelope.high.low.high.low.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10101011011 : envelope.high.low.high.low.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1010101101 : envelope.high.low.high.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.high.low.high env10101011010 env10101011011
theorem env101010110 : envelope.high.low.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.high.low env1010101100 env1010101101
