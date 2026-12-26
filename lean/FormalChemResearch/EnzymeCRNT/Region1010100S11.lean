module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10101001100 : envelope.high.low.high.low.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10101001101 : envelope.high.low.high.low.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1010100110 : envelope.high.low.high.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.high.high.low env10101001100 env10101001101
private theorem env10101001110 : envelope.high.low.high.low.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10101001111 : envelope.high.low.high.low.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1010100111 : envelope.high.low.high.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.high.high.high env10101001110 env10101001111
theorem env101010011 : envelope.high.low.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.high.high env1010100110 env1010100111
