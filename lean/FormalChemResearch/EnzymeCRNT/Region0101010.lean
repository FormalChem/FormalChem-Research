module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0101010000 : envelope.low.high.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0101010001 : envelope.low.high.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env010101000 : envelope.low.high.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.high.low.low.low env0101010000 env0101010001
private theorem env010101001 : envelope.low.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env01010100 : envelope.low.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.high.low.low env010101000 env010101001
private theorem env010101010 : envelope.low.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env010101011 : envelope.low.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env01010101 : envelope.low.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.high.low.high env010101010 env010101011
theorem env0101010 : envelope.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.high.low env01010100 env01010101
