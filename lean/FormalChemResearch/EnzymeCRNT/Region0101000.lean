module

public import FormalChemResearch.EnzymeCRNT.Product
public import FormalChemResearch.EnzymeCRNT.Envelope0322

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env01010000000 : envelope.low.high.low.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env01010000001 : envelope.low.high.low.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env0101000000 : envelope.low.high.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.low.low.low.low env01010000000 env01010000001
private theorem env0101000001 : envelope.low.high.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env010100000 : envelope.low.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.low.low.low env0101000000 env0101000001
private theorem env0101000011 : envelope.low.high.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env010100001 : envelope.low.high.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.low.low.high env0101000010 env0101000011
private theorem env01010000 : envelope.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.low.low env010100000 env010100001
private theorem env0101000100 : envelope.low.high.low.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env0101000101 : envelope.low.high.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env010100010 : envelope.low.high.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.low.high.low env0101000100 env0101000101
private theorem env010100011 : envelope.low.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env01010001 : envelope.low.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.low.high env010100010 env010100011
theorem env0101000 : envelope.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.low.low env01010000 env01010001
