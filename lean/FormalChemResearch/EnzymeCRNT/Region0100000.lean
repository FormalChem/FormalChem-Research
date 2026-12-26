module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env01000000000 : envelope.low.high.low.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env01000000001 : envelope.low.high.low.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0100000000 : envelope.low.high.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.low.low.low env01000000000 env01000000001
private theorem env01000000010 : envelope.low.high.low.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env01000000011 : envelope.low.high.low.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env0100000001 : envelope.low.high.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.low.low.high env01000000010 env01000000011
private theorem env010000000 : envelope.low.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.low.low env0100000000 env0100000001
private theorem env01000000100 : envelope.low.high.low.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env01000000101 : envelope.low.high.low.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env0100000010 : envelope.low.high.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.low.high.low env01000000100 env01000000101
private theorem env0100000011 : envelope.low.high.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env010000001 : envelope.low.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.low.high env0100000010 env0100000011
private theorem env01000000 : envelope.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.low env010000000 env010000001
private theorem env01000001000 : envelope.low.high.low.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env01000001001 : envelope.low.high.low.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env0100000100 : envelope.low.high.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.high.low.low env01000001000 env01000001001
private theorem env0100000101 : envelope.low.high.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env010000010 : envelope.low.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.high.low env0100000100 env0100000101
private theorem env0100000110 : envelope.low.high.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env0100000111 : envelope.low.high.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env010000011 : envelope.low.high.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.high.high env0100000110 env0100000111
private theorem env01000001 : envelope.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low.high env010000010 env010000011
theorem env0100000 : envelope.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.low.low.low env01000000 env01000001
