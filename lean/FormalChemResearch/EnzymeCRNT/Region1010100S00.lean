module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101010000000 : envelope.high.low.high.low.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101010000001 : envelope.high.low.high.low.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10101000000 : envelope.high.low.high.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.low.low.low env101010000000 env101010000001
private theorem env101010000010 : envelope.high.low.high.low.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env101010000011 : envelope.high.low.high.low.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10101000001 : envelope.high.low.high.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.low.low.high env101010000010 env101010000011
private theorem env1010100000 : envelope.high.low.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.low.low env10101000000 env10101000001
private theorem env101010000100 : envelope.high.low.high.low.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env101010000101 : envelope.high.low.high.low.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10101000010 : envelope.high.low.high.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.low.high.low env101010000100 env101010000101
private theorem env10101000011 : envelope.high.low.high.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1010100001 : envelope.high.low.high.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.low.high env10101000010 env10101000011
theorem env101010000 : envelope.high.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.low env1010100000 env1010100001
