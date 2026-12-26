module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env01001000000 : envelope.low.high.low.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env01001000001 : envelope.low.high.low.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0100100000 : envelope.low.high.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.low.low.low.low env01001000000 env01001000001
private theorem env0100100001 : envelope.low.high.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env010010000 : envelope.low.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.low.low.low env0100100000 env0100100001
private theorem env0100100010 : envelope.low.high.low.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env0100100011 : envelope.low.high.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env010010001 : envelope.low.high.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.low.low.high env0100100010 env0100100011
private theorem env01001000 : envelope.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.low.low env010010000 env010010001
private theorem env0100100100 : envelope.low.high.low.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0100100101 : envelope.low.high.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env010010010 : envelope.low.high.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.low.high.low env0100100100 env0100100101
private theorem env010010011 : envelope.low.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env01001001 : envelope.low.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.low.high env010010010 env010010011
theorem env0100100 : envelope.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.low.high.low.low env01001000 env01001001
