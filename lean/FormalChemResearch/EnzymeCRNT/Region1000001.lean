module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10000010000 : envelope.high.low.low.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env10000010001 : envelope.high.low.low.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1000001000 : envelope.high.low.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.high.low.low.low env10000010000 env10000010001
private theorem env1000001001 : envelope.high.low.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env100000100 : envelope.high.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.high.low.low env1000001000 env1000001001
private theorem env1000001010 : envelope.high.low.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env1000001011 : envelope.high.low.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env100000101 : envelope.high.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.high.low.high env1000001010 env1000001011
private theorem env10000010 : envelope.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.high.low env100000100 env100000101
private theorem env1000001100 : envelope.high.low.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env1000001101 : envelope.high.low.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env100000110 : envelope.high.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.high.high.low env1000001100 env1000001101
private theorem env100000111 : envelope.high.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env10000011 : envelope.high.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.high.high env100000110 env100000111
theorem env1000001 : envelope.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.high env10000010 env10000011
