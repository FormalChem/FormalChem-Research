module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10110011100 : envelope.high.low.high.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10110011101 : envelope.high.low.high.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1011001110 : envelope.high.low.high.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.high.high.low env10110011100 env10110011101
private theorem env10110011110 : envelope.high.low.high.high.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10110011111 : envelope.high.low.high.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1011001111 : envelope.high.low.high.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.high.high.high env10110011110 env10110011111
theorem env101100111 : envelope.high.low.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.high.high env1011001110 env1011001111
