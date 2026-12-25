module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100110010000 : envelope.high.low.low.high.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env100110010001 : envelope.high.low.low.high.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10011001000 : envelope.high.low.low.high.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.high.low.low.low env100110010000 env100110010001
private theorem env10011001001 : envelope.high.low.low.high.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1001100100 : envelope.high.low.low.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.high.low.low env10011001000 env10011001001
private theorem env10011001010 : envelope.high.low.low.high.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10011001011 : envelope.high.low.low.high.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1001100101 : envelope.high.low.low.high.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.high.low.high env10011001010 env10011001011
theorem env100110010 : envelope.high.low.low.high.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.high.low env1001100100 env1001100101
