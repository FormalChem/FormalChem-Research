module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10100111100 : envelope.high.low.high.low.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10100111101 : envelope.high.low.high.low.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1010011110 : envelope.high.low.high.low.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.high.high.low env10100111100 env10100111101
private theorem env10100111110 : envelope.high.low.high.low.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10100111111 : envelope.high.low.high.low.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1010011111 : envelope.high.low.high.low.low.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.high.high.high env10100111110 env10100111111
theorem env101001111 : envelope.high.low.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.high.high env1010011110 env1010011111
