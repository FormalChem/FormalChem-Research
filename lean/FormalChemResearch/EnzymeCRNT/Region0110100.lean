module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0110100000 : envelope.low.high.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0110100001 : envelope.low.high.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env011010000 : envelope.low.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.low.low.low.low env0110100000 env0110100001
private theorem env011010001 : envelope.low.high.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env01101000 : envelope.low.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.low.low.low env011010000 env011010001
private theorem env011010010 : envelope.low.high.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env011010011 : envelope.low.high.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env01101001 : envelope.low.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.low.low.high env011010010 env011010011
theorem env0110100 : envelope.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.low.low env01101000 env01101001
