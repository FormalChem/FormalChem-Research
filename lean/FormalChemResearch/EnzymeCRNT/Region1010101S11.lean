module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10101011100 : envelope.high.low.high.low.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10101011101 : envelope.high.low.high.low.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1010101110 : envelope.high.low.high.low.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.high.high.low env10101011100 env10101011101
private theorem env10101011110 : envelope.high.low.high.low.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10101011111 : envelope.high.low.high.low.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1010101111 : envelope.high.low.high.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.high.high.high env10101011110 env10101011111
theorem env101010111 : envelope.high.low.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.high.high env1010101110 env1010101111
