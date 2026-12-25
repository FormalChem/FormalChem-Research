module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0110010000 : envelope.low.high.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env0110010001 : envelope.low.high.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env011001000 : envelope.low.high.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.high.low.low.low env0110010000 env0110010001
private theorem env011001001 : envelope.low.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env01100100 : envelope.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.high.low.low env011001000 env011001001
private theorem env011001010 : envelope.low.high.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env011001011 : envelope.low.high.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env01100101 : envelope.low.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.high.low.high env011001010 env011001011
theorem env0110010 : envelope.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.high.low env01100100 env01100101
