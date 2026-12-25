module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env011001100 : envelope.low.high.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env011001101 : envelope.low.high.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env01100110 : envelope.low.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.high.high.low env011001100 env011001101
private theorem env011001110 : envelope.low.high.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env011001111 : envelope.low.high.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env01100111 : envelope.low.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.high.high.high env011001110 env011001111
theorem env0110011 : envelope.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.high.high env01100110 env01100111
