module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env01000100000 : envelope.low.high.low.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env01000100001 : envelope.low.high.low.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0100010000 : envelope.low.high.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.low.low.low.low env01000100000 env01000100001
private theorem env0100010001 : envelope.low.high.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env010001000 : envelope.low.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.low.low.low env0100010000 env0100010001
private theorem env0100010010 : envelope.low.high.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env0100010011 : envelope.low.high.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env010001001 : envelope.low.high.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.low.low.high env0100010010 env0100010011
private theorem env01000100 : envelope.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.low.low env010001000 env010001001
private theorem env0100010100 : envelope.low.high.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0100010101 : envelope.low.high.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env010001010 : envelope.low.high.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.low.high.low env0100010100 env0100010101
private theorem env010001011 : envelope.low.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env01000101 : envelope.low.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.low.high env010001010 env010001011
theorem env0100010 : envelope.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.high.low env01000100 env01000101
