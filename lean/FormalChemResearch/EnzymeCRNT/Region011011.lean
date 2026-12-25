module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env011011000 : envelope.low.high.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env011011001 : envelope.low.high.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env01101100 : envelope.low.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.high.low.low env011011000 env011011001
private theorem env011011010 : envelope.low.high.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env011011011 : envelope.low.high.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env01101101 : envelope.low.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.high.low.high env011011010 env011011011
private theorem env0110110 : envelope.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.high.low env01101100 env01101101
private theorem env011011100 : envelope.low.high.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env011011101 : envelope.low.high.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env01101110 : envelope.low.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.high.high.low env011011100 env011011101
private theorem env01101111 : envelope.low.high.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env0110111 : envelope.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.high.high env01101110 env01101111
theorem env011011 : envelope.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.high env0110110 env0110111
