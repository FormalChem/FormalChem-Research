module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101010100000 : envelope.high.low.high.low.high.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101010100001 : envelope.high.low.high.low.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10101010000 : envelope.high.low.high.low.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.low.low.low.low env101010100000 env101010100001
private theorem env10101010001 : envelope.high.low.high.low.high.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1010101000 : envelope.high.low.high.low.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.low.low.low env10101010000 env10101010001
private theorem env10101010010 : envelope.high.low.high.low.high.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env10101010011 : envelope.high.low.high.low.high.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1010101001 : envelope.high.low.high.low.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.low.low.high env10101010010 env10101010011
theorem env101010100 : envelope.high.low.high.low.high.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.high.low.low env1010101000 env1010101001
