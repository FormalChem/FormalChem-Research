module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env0110001000 : envelope.low.high.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env0110001001 : envelope.low.high.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env011000100 : envelope.low.high.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.high.low.low env0110001000 env0110001001
private theorem env011000101 : envelope.low.high.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env01100010 : envelope.low.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.high.low env011000100 env011000101
private theorem env011000110 : envelope.low.high.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env011000111 : envelope.low.high.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env01100011 : envelope.low.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.high.high env011000110 env011000111
theorem env0110001 : envelope.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.high env01100010 env01100011
