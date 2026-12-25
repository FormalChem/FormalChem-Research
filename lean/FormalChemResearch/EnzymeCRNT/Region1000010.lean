module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10000100000 : envelope.high.low.low.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env10000100001 : envelope.high.low.low.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1000010000 : envelope.high.low.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.low.low.low.low env10000100000 env10000100001
private theorem env1000010001 : envelope.high.low.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env100001000 : envelope.high.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.low.low.low env1000010000 env1000010001
private theorem env1000010010 : envelope.high.low.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env1000010011 : envelope.high.low.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env100001001 : envelope.high.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.low.low.high env1000010010 env1000010011
private theorem env10000100 : envelope.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.low.low env100001000 env100001001
private theorem env1000010100 : envelope.high.low.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env1000010101 : envelope.high.low.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env100001010 : envelope.high.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.low.high.low env1000010100 env1000010101
private theorem env100001011 : envelope.high.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env10000101 : envelope.high.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.low.high env100001010 env100001011
theorem env1000010 : envelope.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.low env10000100 env10000101
