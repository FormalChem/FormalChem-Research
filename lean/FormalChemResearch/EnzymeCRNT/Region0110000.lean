module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env01100000000 : envelope.low.high.high.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env01100000001 : envelope.low.high.high.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0110000000 : envelope.low.high.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.low.low.low.low env01100000000 env01100000001
private theorem env0110000001 : envelope.low.high.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env011000000 : envelope.low.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.low.low.low env0110000000 env0110000001
private theorem env0110000010 : envelope.low.high.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env0110000011 : envelope.low.high.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env011000001 : envelope.low.high.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.low.low.high env0110000010 env0110000011
private theorem env01100000 : envelope.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.low.low env011000000 env011000001
private theorem env0110000100 : envelope.low.high.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0110000101 : envelope.low.high.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env011000010 : envelope.low.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.low.high.low env0110000100 env0110000101
private theorem env011000011 : envelope.low.high.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env01100001 : envelope.low.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.low.high env011000010 env011000011
theorem env0110000 : envelope.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.low.low.low env01100000 env01100001
