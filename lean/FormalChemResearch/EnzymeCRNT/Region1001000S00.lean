module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100100000000 : envelope.high.low.low.high.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env100100000001 : envelope.high.low.low.high.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10010000000 : envelope.high.low.low.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.low.low.low env100100000000 env100100000001
private theorem env100100000010 : envelope.high.low.low.high.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env100100000011 : envelope.high.low.low.high.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10010000001 : envelope.high.low.low.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.low.low.high env100100000010 env100100000011
private theorem env1001000000 : envelope.high.low.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.low.low env10010000000 env10010000001
private theorem env100100000100 : envelope.high.low.low.high.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env100100000101 : envelope.high.low.low.high.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10010000010 : envelope.high.low.low.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.low.high.low env100100000100 env100100000101
private theorem env100100000110 : envelope.high.low.low.high.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env100100000111 : envelope.high.low.low.high.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env10010000011 : envelope.high.low.low.high.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.low.high.high env100100000110 env100100000111
private theorem env1001000001 : envelope.high.low.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.low.high env10010000010 env10010000011
theorem env100100000 : envelope.high.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.low.low env1001000000 env1001000001
