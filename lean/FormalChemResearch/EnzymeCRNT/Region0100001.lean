module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env01000010000 : envelope.low.high.low.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env01000010001 : envelope.low.high.low.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0100001000 : envelope.low.high.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.high.low.low.low env01000010000 env01000010001
private theorem env0100001001 : envelope.low.high.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env010000100 : envelope.low.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.high.low.low env0100001000 env0100001001
private theorem env0100001010 : envelope.low.high.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env0100001011 : envelope.low.high.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env010000101 : envelope.low.high.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.high.low.high env0100001010 env0100001011
private theorem env01000010 : envelope.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.high.low env010000100 env010000101
private theorem env0100001100 : envelope.low.high.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env0100001101 : envelope.low.high.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env010000110 : envelope.low.high.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.high.high.low env0100001100 env0100001101
private theorem env010000111 : envelope.low.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env01000011 : envelope.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.high.high env010000110 env010000111
theorem env0100001 : envelope.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.high env01000010 env01000011
