module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0101001000 : envelope.low.high.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0101001001 : envelope.low.high.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env010100100 : envelope.low.high.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.high.low.low env0101001000 env0101001001
private theorem env010100101 : envelope.low.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env01010010 : envelope.low.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.high.low env010100100 env010100101
private theorem env010100110 : envelope.low.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env010100111 : envelope.low.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env01010011 : envelope.low.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.high.high env010100110 env010100111
theorem env0101001 : envelope.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.high env01010010 env01010011
