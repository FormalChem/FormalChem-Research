module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100101010000 : envelope.high.low.low.high.low.high.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env100101010001 : envelope.high.low.low.high.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10010101000 : envelope.high.low.low.high.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.high.low.low.low env100101010000 env100101010001
private theorem env10010101001 : envelope.high.low.low.high.low.high.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1001010100 : envelope.high.low.low.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.high.low.low env10010101000 env10010101001
private theorem env10010101010 : envelope.high.low.low.high.low.high.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10010101011 : envelope.high.low.low.high.low.high.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1001010101 : envelope.high.low.low.high.low.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.high.low.high env10010101010 env10010101011
theorem env100101010 : envelope.high.low.low.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.high.low env1001010100 env1001010101
