module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0100110000 : envelope.low.high.low.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0100110001 : envelope.low.high.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env010011000 : envelope.low.high.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.high.low.low.low env0100110000 env0100110001
private theorem env010011001 : envelope.low.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env01001100 : envelope.low.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.high.low.low env010011000 env010011001
private theorem env010011010 : envelope.low.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env010011011 : envelope.low.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env01001101 : envelope.low.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.high.low.high env010011010 env010011011
theorem env0100110 : envelope.low.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.high.low env01001100 env01001101
