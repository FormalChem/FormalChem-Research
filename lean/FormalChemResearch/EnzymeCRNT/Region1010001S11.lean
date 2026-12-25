module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10100011100 : envelope.high.low.high.low.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10100011101 : envelope.high.low.high.low.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1010001110 : envelope.high.low.high.low.low.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.high.high.low env10100011100 env10100011101
private theorem env10100011110 : envelope.high.low.high.low.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10100011111 : envelope.high.low.high.low.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1010001111 : envelope.high.low.high.low.low.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.high.high.high env10100011110 env10100011111
theorem env101000111 : envelope.high.low.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.high.high env1010001110 env1010001111
