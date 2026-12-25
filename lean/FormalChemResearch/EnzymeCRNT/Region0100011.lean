module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0100011000 : envelope.low.high.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0100011001 : envelope.low.high.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env010001100 : envelope.low.high.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.high.low.low env0100011000 env0100011001
private theorem env010001101 : envelope.low.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env01000110 : envelope.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.high.low env010001100 env010001101
private theorem env010001110 : envelope.low.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env010001111 : envelope.low.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env01000111 : envelope.low.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.high.high env010001110 env010001111
theorem env0100011 : envelope.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.high env01000110 env01000111
