module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100101001000 : envelope.high.low.low.high.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env100101001001 : envelope.high.low.low.high.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10010100100 : envelope.high.low.low.high.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.high.low.low env100101001000 env100101001001
private theorem env10010100101 : envelope.high.low.low.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1001010010 : envelope.high.low.low.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.high.low env10010100100 env10010100101
private theorem env10010100110 : envelope.high.low.low.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10010100111 : envelope.high.low.low.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1001010011 : envelope.high.low.low.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.high.high env10010100110 env10010100111
theorem env100101001 : envelope.high.low.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.low.low.high env1001010010 env1001010011
