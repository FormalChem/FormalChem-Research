module

public import FormalChemResearch.EnzymeCRNT.Product
public import FormalChemResearch.EnzymeCRNT.Envelope0512

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10000000010 : envelope.high.low.low.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10000000011 : envelope.high.low.low.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1000000001 : envelope.high.low.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low.low.low.high env10000000010 env10000000011
private theorem env100000000 : envelope.high.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low.low.low env1000000000 env1000000001
private theorem env10000000100 : envelope.high.low.low.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10000000101 : envelope.high.low.low.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1000000010 : envelope.high.low.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low.low.high.low env10000000100 env10000000101
private theorem env1000000011 : envelope.high.low.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env100000001 : envelope.high.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low.low.high env1000000010 env1000000011
private theorem env10000000 : envelope.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low.low env100000000 env100000001
private theorem env10000001000 : envelope.high.low.low.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env10000001001 : envelope.high.low.low.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1000000100 : envelope.high.low.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low.high.low.low env10000001000 env10000001001
private theorem env1000000101 : envelope.high.low.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env100000010 : envelope.high.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low.high.low env1000000100 env1000000101
private theorem env1000000110 : envelope.high.low.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env1000000111 : envelope.high.low.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env100000011 : envelope.high.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low.high.high env1000000110 env1000000111
private theorem env10000001 : envelope.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low.high env100000010 env100000011
theorem env1000000 : envelope.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.low.low env10000000 env10000001
