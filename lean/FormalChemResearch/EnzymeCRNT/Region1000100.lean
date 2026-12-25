module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10001000000 : envelope.high.low.low.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env10001000001 : envelope.high.low.low.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1000100000 : envelope.high.low.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.low.low.low.low.low env10001000000 env10001000001
private theorem env1000100001 : envelope.high.low.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env100010000 : envelope.high.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.low.low.low.low env1000100000 env1000100001
private theorem env1000100010 : envelope.high.low.low.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env1000100011 : envelope.high.low.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env100010001 : envelope.high.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.low.low.low.high env1000100010 env1000100011
private theorem env10001000 : envelope.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.low.low.low env100010000 env100010001
private theorem env1000100100 : envelope.high.low.low.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env1000100101 : envelope.high.low.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env100010010 : envelope.high.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.low.low.high.low env1000100100 env1000100101
private theorem env100010011 : envelope.high.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10001001 : envelope.high.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.low.low.high env100010010 env100010011
theorem env1000100 : envelope.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.high.low.low env10001000 env10001001
