module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env010011100 : envelope.low.high.low.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env010011101 : envelope.low.high.low.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env01001110 : envelope.low.high.low.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.high.high.low env010011100 env010011101
private theorem env010011110 : envelope.low.high.low.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env010011111 : envelope.low.high.low.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env01001111 : envelope.low.high.low.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.high.high.high env010011110 env010011111
theorem env0100111 : envelope.low.high.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.high.high env01001110 env01001111
