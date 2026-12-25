module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100110100000 : envelope.high.low.low.high.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env100110100001 : envelope.high.low.low.high.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10011010000 : envelope.high.low.low.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.low.low.low.low env100110100000 env100110100001
private theorem env10011010001 : envelope.high.low.low.high.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1001101000 : envelope.high.low.low.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.low.low.low env10011010000 env10011010001
private theorem env10011010010 : envelope.high.low.low.high.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10011010011 : envelope.high.low.low.high.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1001101001 : envelope.high.low.low.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.low.low.high env10011010010 env10011010011
theorem env100110100 : envelope.high.low.low.high.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.low.low env1001101000 env1001101001
