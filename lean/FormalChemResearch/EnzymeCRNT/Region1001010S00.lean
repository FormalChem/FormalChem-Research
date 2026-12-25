module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100101000000 : envelope.high.low.low.high.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env100101000001 : envelope.high.low.low.high.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10010100000 : envelope.high.low.low.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.low.low.low env100101000000 env100101000001
private theorem env100101000010 : envelope.high.low.low.high.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env100101000011 : envelope.high.low.low.high.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10010100001 : envelope.high.low.low.high.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.low.low.high env100101000010 env100101000011
private theorem env1001010000 : envelope.high.low.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.low.low env10010100000 env10010100001
private theorem env100101000100 : envelope.high.low.low.high.low.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env100101000101 : envelope.high.low.low.high.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10010100010 : envelope.high.low.low.high.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.low.high.low env100101000100 env100101000101
private theorem env10010100011 : envelope.high.low.low.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1001010001 : envelope.high.low.low.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.low.high env10010100010 env10010100011
theorem env100101000 : envelope.high.low.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.low env1001010000 env1001010001
