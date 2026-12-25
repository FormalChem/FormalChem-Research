module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101010010000 : envelope.high.low.high.low.high.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101010010001 : envelope.high.low.high.low.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10101001000 : envelope.high.low.high.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.high.low.low.low env101010010000 env101010010001
private theorem env10101001001 : envelope.high.low.high.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1010100100 : envelope.high.low.high.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.high.low.low env10101001000 env10101001001
private theorem env10101001010 : envelope.high.low.high.low.high.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10101001011 : envelope.high.low.high.low.high.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1010100101 : envelope.high.low.high.low.high.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.high.low.high env10101001010 env10101001011
theorem env101010010 : envelope.high.low.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.high.low env1010100100 env1010100101
